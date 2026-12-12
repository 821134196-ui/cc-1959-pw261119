import Std
import Std.Async
import Std.Async.TCP
import Recon.Bundle
namespace Recon
/-- Probe pipelined latency: depth requests sent at once, then read depth responses. -/
def probe (addr : Std.Net.SocketAddress) (payloads : Array ByteArray) (depth : Nat) : IO Nat := do
  let c ← Std.Async.TCP.Socket.Client.mk
  Std.Async.Async.block (c.connect addr)
  c.noDelay
  let stop ← IO.mkRef false
  let samples ← IO.mkRef (#[] : Array Nat)
  let _ ← IO.asTask (Std.Async.Async.block (do
    let mut i := 0
    let mut go := true
    while go do
      if (← stop.get) then go := false
      else
        let t0 ← IO.monoNanosNow
        for _ in [0:depth] do
          c.send payloads[i % payloads.size]!
          i := i + 1
        let mut got := 0
        while got < depth do
          match ← c.recv? 65536 with
          | none => got := depth
          | some d =>
            let txt := String.fromUTF8! d
            let n := (txt.splitOn "\"status\":\"").length - 1
            got := got + n
        samples.modify (·.push (← IO.monoNanosNow - t0)))
  )
  Std.Async.Async.block (Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 3000))
  stop.set true
  IO.sleep 50
  return (← samples.get).size
end Recon
