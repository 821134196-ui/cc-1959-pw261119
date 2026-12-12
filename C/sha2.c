/*
 * Recon SHA-256 core.
 *
 * Deliberately self-contained: no system headers are available in this
 * toolchain image, so only the freestanding <stdint.h>/<stddef.h> and the
 * Lean runtime header are used. The implementation below is a straight
 * FIPS 180-4 SHA-256; it is what backs leaf/node hashing in the verifier.
 *
 * Domain separation (RFC 6962 style):
 *   leaf hash  = SHA256(0x00 || data)
 *   node hash  = SHA256(0x01 || left || right)
 */
#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>

typedef struct {
  uint32_t h[8];
  uint64_t len;      /* bytes hashed so far */
  uint8_t  buf[64];
  size_t   fill;
} sha256_ctx;

static const uint32_t K256[64] = {
  0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
  0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
  0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
  0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
  0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
  0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
  0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
  0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32 - n));
}

static void sha256_compress(sha256_ctx *c, const uint8_t *p) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) {
    w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16) |
           ((uint32_t)p[4*i+2] << 8) | (uint32_t)p[4*i+3];
  }
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
    uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
    w[i] = w[i-16] + s0 + w[i-7] + s1;
  }
  uint32_t a = c->h[0], b = c->h[1], cc = c->h[2], d = c->h[3];
  uint32_t e = c->h[4], f = c->h[5], g = c->h[6], h = c->h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + S1 + ch + K256[i] + w[i];
    uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & b) ^ (a & cc) ^ (b & cc);
    uint32_t t2 = S0 + maj;
    h = g; g = f; f = e; e = d + t1;
    d = cc; cc = b; b = a; a = t1 + t2;
  }
  c->h[0] += a; c->h[1] += b; c->h[2] += cc; c->h[3] += d;
  c->h[4] += e; c->h[5] += f; c->h[6] += g; c->h[7] += h;
}

static void sha256_init(sha256_ctx *c) {
  c->h[0] = 0x6a09e667u; c->h[1] = 0xbb67ae85u;
  c->h[2] = 0x3c6ef372u; c->h[3] = 0xa54ff53au;
  c->h[4] = 0x510e527fu; c->h[5] = 0x9b05688cu;
  c->h[6] = 0x1f83d9abu; c->h[7] = 0x5be0cd19u;
  c->len = 0; c->fill = 0;
}

static void sha256_update(sha256_ctx *c, const uint8_t *p, size_t n) {
  c->len += (uint64_t)n;
  while (n > 0) {
    if (c->fill == 0 && n >= 64) {
      sha256_compress(c, p);
      p += 64; n -= 64;
      continue;
    }
    size_t take = 64 - c->fill;
    if (take > n) take = n;
    for (size_t i = 0; i < take; i++) c->buf[c->fill + i] = p[i];
    c->fill += take; p += take; n -= take;
    if (c->fill == 64) { sha256_compress(c, c->buf); c->fill = 0; }
  }
}

static void sha256_final(sha256_ctx *c, uint8_t out[32]) {
  uint64_t bits = c->len * 8u;
  uint8_t pad = 0x80;
  sha256_update(c, &pad, 1);
  uint8_t zero = 0;
  while (c->fill != 56) sha256_update(c, &zero, 1);
  uint8_t lenb[8];
  for (int i = 0; i < 8; i++) lenb[i] = (uint8_t)(bits >> (56 - 8*i));
  /* careful: sha256_update bumps c->len, but bits was captured above */
  sha256_update(c, lenb, 8);
  for (int i = 0; i < 8; i++) {
    out[4*i]   = (uint8_t)(c->h[i] >> 24);
    out[4*i+1] = (uint8_t)(c->h[i] >> 16);
    out[4*i+2] = (uint8_t)(c->h[i] >> 8);
    out[4*i+3] = (uint8_t)(c->h[i]);
  }
}

/* -------- Lean entry points -------------------------------------------------
 * Arguments are *owned* ByteArrays (Lean passes ownership); the result is a
 * fresh 32-byte ByteArray. Do not lean_dec the arguments here: the generated
 * wrapper already releases them after the call.
 */

LEAN_EXPORT lean_obj_res recon_sha_leaf(lean_obj_arg data) {
  sha256_ctx c;
  sha256_init(&c);
  uint8_t tag = 0x00;
  sha256_update(&c, &tag, 1);
  sha256_update(&c, lean_sarray_cptr(data), lean_sarray_size(data));
  lean_obj_res out = lean_alloc_sarray(1, 32, 32);
  sha256_final(&c, lean_sarray_cptr(out));
  return out;
}

LEAN_EXPORT lean_obj_res recon_sha_node(lean_obj_arg l, lean_obj_arg r) {
  sha256_ctx c;
  sha256_init(&c);
  uint8_t tag = 0x01;
  sha256_update(&c, &tag, 1);
  sha256_update(&c, lean_sarray_cptr(l), 32);
  sha256_update(&c, lean_sarray_cptr(r), 32);
  lean_obj_res out = lean_alloc_sarray(1, 32, 32);
  sha256_final(&c, lean_sarray_cptr(out));
  return out;
}

/* Raw SHA-256 over an arbitrary byte string (used by tooling/tests). */
LEAN_EXPORT lean_obj_res recon_sha_plain(lean_obj_arg data) {
  sha256_ctx c;
  sha256_init(&c);
  sha256_update(&c, lean_sarray_cptr(data), lean_sarray_size(data));
  lean_obj_res out = lean_alloc_sarray(1, 32, 32);
  sha256_final(&c, lean_sarray_cptr(out));
  return out;
}
