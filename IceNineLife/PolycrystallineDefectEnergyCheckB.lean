/-
  IceNineLife/PolycrystallineDefectEnergyCheckB.lean
  4-权分母-2 普遍静物 2 步脆弱度锐下界并行分片 B：
  覆盖 `m = 56 (a ∈ 4..7, need = 2)`、`m = 21 (need = 3)`、`m = 23 (need = 3)`、`m = 27 (need = 2)`、`m = 30 (need = 2)`。
-/
import IceNineLife.PolycrystallineDefectEnergyCert

namespace IceNineLife

theorem pdeCheck_56_hi : pdeCheckMaskRange 56 2 4 4 = true := rfl
theorem pdeCheck_21    : pdeCheckMask 21 3 = true := rfl
theorem pdeCheck_23    : pdeCheckMask 23 3 = true := rfl
theorem pdeCheck_27    : pdeCheckMask 27 2 = true := rfl
theorem pdeCheck_30    : pdeCheckMask 30 2 = true := rfl

end IceNineLife
