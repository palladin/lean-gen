module

public import Kraken.AArch64.AAPCS64
public import LeanGen.Kraken.Arm
public import LeanGen.Kraken.Memory

/-! AArch64 stack frames use the common word and byte representation. -/

@[expose] public section
set_option autoImplicit false
namespace LeanGen.AArch64

export LeanGen.Native (Words Words.set Words.bytes wordAddr cells cells_congr cells_focus
  cells_owned cells_of_owned cells_load_store bufferStart Borrow Borrow.empty Borrow.part
  Borrow.attach Borrow.separate Borrow.kept Storage Storage.holds Storage.write)

abbrev Frame := Storage

end LeanGen.AArch64
