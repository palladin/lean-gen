import LeanGen.Kraken.Runtime

/-! The isolated native test process. Each linked test batch supplies two
Kraken-generated entry points. All parsing, layout and result adaptation live here. -/

set_option autoImplicit false

namespace LeanGenRunner

/-- One byte per parameter, least-significant first. The low nibble is the width,
followed by flags for a buffer, writable cells and a pointer table. -/
@[extern "lean_gen_layout"]
private opaque layout (unit : UInt64) : UInt64

/-- Consume an owned frame and return it with the result in its first word. -/
@[extern "lean_gen_apply"]
private opaque invoke (selector : UInt64) (frame : ByteArray) : ByteArray

private def appendBits (a : ByteArray) (n width : Nat) : ByteArray := Id.run do
  let mut a := a
  for i in [0:width] do a := a.push (n >>> (8 * i)).toUInt8
  return a

private def bits (a : ByteArray) (off width : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [0:width] do v := v + (a[off + i]!.toNat <<< (8 * i))
  return v

private structure Buffer where
  start : Nat
  count : Nat
  width : Nat
  writable : Bool
  saved : ByteArray

private def call (schema : Nat) (line : String) : Option String := do
  let selector :: fields ← (line.splitOn " ").mapM String.toNat? | failure
  guard (selector < 2 ^ 64)
  let mut fields := fields
  let mut header := ByteArray.empty
  let mut data := ByteArray.empty
  let mut buffers : Array Buffer := #[]
  for i in [0:8] do
    let field := (schema >>> (8 * i)) % 256
    if field == 0 then break
    let width := field % 16
    let value :: rest := fields | failure
    fields := rest
    if field < 16 then
      guard (value < 2 ^ (8 * width))
      header := appendBits header value 8
    else
      guard (value ≤ fields.length)
      while data.size % 8 != 0 do data := data.push 0
      let start := 64 + data.size
      header := appendBits (appendBits header value 8) (if value == 0 then 0 else start) 8
      let pointers := field &&& 64 != 0
      let writable := field &&& 32 != 0
      if pointers then
        for j in [0:value] do data := appendBits data (start + 8 * value + width * j) 8
      let mut cells := ByteArray.empty
      for _ in [0:value] do
        let v :: tail := fields | failure
        fields := tail
        guard (v < 2 ^ (8 * width))
        cells := appendBits cells v width
      -- Pointer tables are read-only but their pointees are writable. The
      -- bridge converts the table entries back to offsets before returning.
      let saved := if pointers then data.extract (start - 64) data.size else cells
      buffers := buffers.push ⟨start, value, if pointers then 8 else width, writable, saved⟩
      data := data ++ cells
  guard (fields.isEmpty && header.size ≤ 64)
  while header.size < 64 do header := header.push 0
  -- The final push ensures a fresh, writable payload even for nullary calls.
  let frame := invoke selector.toUInt64 ((header ++ data).push 0)
  let mut result := toString (bits frame 0 8)
  for b in buffers do
    if b.writable then
      result := result ++ " " ++ toString b.count
      for i in [0:b.count] do
        result := result ++ " " ++ toString (bits frame (b.start + i * b.width) b.width)
    else
      guard (frame.extract b.start (b.start + b.count * b.width) == b.saved)
  return result

end LeanGenRunner

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let schema := (LeanGenRunner.layout 0).toNat
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let some result := LeanGenRunner.call schema line | return 7
    IO.println result
  return 0
