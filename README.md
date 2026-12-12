# Recon — point-of-sale settlement reconciliation verifier

Verify that a payment receipt is entry *i* of a *published* settlement batch,
where the same receipt/serial may appear in several settlements and the
contents must not be interchangeable. The verifier is an executable Lean 4
program (`recon`) with a C SHA-256 core. The service keeps migrating batches'
old roots, answers every in-flight request against exactly one version, and
runs the whole index + verification budget under 256 MiB.

## Quick start

```sh
lake build                     # builds the Lean verifier + the C SHA-256 core
./.lake/build/bin/recon selftest                    # FIPS + tree-spec vectors
./.lake/build/bin/recon gen --out data/bundle.jsonl # publishable proof bundle
./.lake/build/bin/recon test                        # interleaved cases, 56 checks
./.lake/build/bin/recon serve --bundle data/bundle.jsonl --port 18090
./.lake/build/bin/recon bench --bundle data/bundle.jsonl --offline
scripts/bench.sh                                    # two-core, pinned benchmark
```

Toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`); no
external Lean packages are needed.

## The build specification

A batch version is `(batchId, leafCount, ordered leaves)`. Leaves are hashed
domain-separated, and the tree is the RFC 6962 split:

```
leaf(x)      = SHA256(0x00 || x)
node(l, r)   = SHA256(0x01 || l || r)
MTH([])      = SHA256(0x04)                     -- domain-separated empty top
MTH([d])     = leaf(d)
MTH(D)       = node(MTH(D[0:k]), MTH(D[k:n]))   -- k = largest power of two < n
```

There is **no** "pad the last layer to a power of two with empty leaves" rule;
that is why the tree is ordered and why the path for index `i` is unique. The
verifier recomputes `MTH` branch-for-branch from the path (`Recon/Tree.lean`,
`computeTop?`), so a path whose length does not match the expected shape for
`(leafCount, index)` is rejected (`path-shape-mismatch`) rather than padded or
truncated.

The published root binds the batch identity and the leaf count as well as the
top hash:

```
root = SHA256(0x05 || u64be(len(batchId)) || batchId || u64be(leafCount) || MTH(D))
```

so a path that verifies for batch A at index *i* with count *n* cannot verify
for batch B, or for a version of A with a different leaf count.

The path proves all four facts at once: the leaf content at `index`, the
`batchId`, the `leafCount`, and the tree shape. `recon test` exercises empty
(no index can verify), single-leaf (empty path), and every last-layer shape
`n = 2..129` with all indices (several thousand paths), plus a padded-tree
non-collision case.

## Service semantics: one version per response, never two

`Recon.Catalog` keeps every published version as an immutable *generation*
`(batchId, version, leafCount, root)` with mutable bookkeeping
(`status`, `refs`). Publishing a new root retires the old one; withdrawing
marks it withdrawn and keeps the record.

A request **pins exactly one generation** on admission and verifies against
that snapshot only (`Catalog.acquire` → `verifyLeaf` → `Catalog.release`).
Consequences:

- a request in flight across a swap finishes with the **old version number**
  and the old root (its `Response` carries version, leafCount and root);
- a request that arrives after a version was withdrawn gets an explicit
  rejection whose `reason` is `withdrawn` and which **names that old version,
  its leaf count and its root**;
- an unversioned request follows the current version at admission;
- no response can mix fields from two versions, because the root, leaf count
  and version all come from one immutable `Snapshot`.

Added to the 256 MiB index budget: publishing stops with
`index-budget-exceeded` rather than overshoot; the oldest retired generations
go first, then withdrawn ones, and a pinned generation is never evicted
underneath its request. Concurrency is bounded by `--backlog`; past it, requests
get `overloaded` (still tagged with a version). All catalog reads/writes are
under one mutex, whose critical section is pure pin/verify/release (microseconds,
no I/O).

## Interleaved cases (`recon test`, 56 checks)

- **same leaf content, different indices**: one receipt appears twice in
  `DUP-A` (indices 2 and 5) and once in `DUP-B`. Swapped paths and moved paths
  are rejected (`root-mismatch`), and so is a valid `DUP-B` path against a
  `DUP-A` root.
- **root just withdrawn**: pin v1, publish v2, withdraw v1. The pin still
  verifies against v1; a fresh v1 request is rejected `withdrawn` naming v1
  (version, leafCount, root); a fresh unversioned request gets v2; v1's path
  does not verify v2.
- **invalid hash lengths**: 31-byte and 33-byte siblings, a path with a
  missing sibling, and odd-length hex — all rejected as
  `invalid-hash-length` / `path-shape-mismatch` / `invalid-hex-content` before
  any hashing decides anything.
- **shapes**: empty, single-leaf, last-layer `n = 2..129` every index,
  out-of-range index, content/index mismatch, padded non-collision.
- **budget**: refuses instead of overshooting, retired evicted, current kept,
  pinned survives a zero budget and is evicted only after release + retirement.

## Measured results (two pinned cores)

Method: `scripts/bench.sh`; server `taskset -c 0,1`, load generator
`taskset -c 2-11`. The load generator is a small C client (`C/load.c`) because
Lean's own async client tops out at ~4–6k req/s on this machine and would
measure the client rather than the server. Latency samples are per pipelined
round of `depth` requests; per-query service time is the round time divided by
`depth`. Bundle: 59 queries over 12 batch versions, generated deterministically
by `recon gen`.

Offline replay (verification + root index, no sockets): **p50 2 µs, p99 3 µs**.

Saturated throughput (rounds of 32), two server cores:

| conns | queries/s | ok | rejected |
|---|---|---|---|
| 4  | 58,890 | 209,696 | 84,864 |
| 8  | 71,489 | 255,050 | 103,222 |
| 16 | 78,025 | 278,162 | 112,558 |

That is **4.3×** the 18,000 q/s target at 16 connections.

At exactly 18,000 q/s (`--rate 18000`, rounds of 16), per-query latency at the
target (round p50/p99 divided by 16; the script prints round values):

| swaps | conns | achieved | steady p50 | steady p99 | in-swap p50 | in-swap p99 |
|---|---|---|---|---|---|---|
| none | 4  | 18,003 | 59 µs | 129 µs | — | — |
| none | 8  | 18,009 | 100 µs | 211 µs | — | — |
| none | 16 | 18,020 | 161 µs | 356 µs | — | — |
| 100 ms | 8  | 17,874 | 104 µs | 228 µs | 119 µs | 303 µs |
| 20 ms | 8 | 17,996 | 191 µs | 322 µs | 212 µs | 347 µs |
| 20 ms | 16 | 18,002 | 398 µs | 651 µs | 459 µs | 709 µs |

Root swaps at 50/s (`--swap-ms 20`) cost roughly **+12–20 µs per query** on
average and do not degrade throughput materially. Swap rounds are tagged by
overlap with the admin-publish window, so "in-swap" excludes steady traffic.
(The worst single round in some saturated runs is a scheduling outlier from the
shared CI machine, not a swap effect; those are visible in the raw output.)

## Layout

```
Recon/Hash.lean      domain-separated hashing, hex, batch commitment
Recon/Tree.lean      build spec, mth, computeTop?, verifyLeaf, buildPath
Recon/Catalog.lean   immutable generations, pins, retention, eviction, budget
Recon/Service.lean   request/response semantics, the decide procedure
Recon/Tests.lean     the interleaved cases
Recon/Bundle.lean    JSONL proof-bundle format + deterministic scenarios
Recon/Server.lean    raw HTTP/1.1 transport over TCP
Recon/Bench.lean     offline replay + C-client load driver
Recon/Main.lean      CLI: gen | test | verify | serve | bench | selftest
C/sha2.c             FIPS 180-4 SHA-256 + leaf/node/plain FFI
C/load.c             pipelined C load generator + admin swapper
scripts/bench.sh     reproducible two-core benchmark
data/bundle.jsonl    generated proof bundle (replayable)
```

## Protocol

`POST /verify` with
`{"batch","version"(optional,0=current),"index","content"(hex),"path":[hex,...],"root"(hex)}`
returns
`{"status","reason","batch","version","index","leafCount","root"}`.
`POST /admin` accepts `{"op":"publish"|"withdraw"|"withdrawVersion"|"state",...}`.
