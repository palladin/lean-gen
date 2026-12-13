import LeanGen.Kraken.Memory
import LeanGenX64.SysV

/-! System V stack frames use the common word and byte representation. -/

namespace LeanGen.X64

export LeanGen.Native (Words Words.set Words.bytes wordAddr cells cells_congr cells_focus
  cells_owned cells_of_owned cells_load_store bufferStart Borrow Borrow.empty Borrow.part
  Borrow.attach Borrow.separate Borrow.kept)
export LeanGen.Native (Storage Storage.holds Storage.write)

end LeanGen.X64
