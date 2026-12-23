/-
  IceNineLife/PolycrystallineDefectEnergyCheckA.lean
  4-权分母-2 普遍静物 2 步脆弱度锐下界并行分片 A：
  覆盖 `m = 56 (a ∈ 0..3, need = 2)`、`m = 84 (need = 2)`、`m = 85 (need = 4)`、`m = 86 (need = 2)`。
-/
import IceNineLife.PolycrystallineDefectEnergyCert

namespace IceNineLife

theorem pdeCheck_56_lo : pdeCheckMaskRange 56 2 0 4 = true := rfl
theorem pdeCheck_84    : pdeCheckMask 84 2 = true := rfl
theorem pdeCheck_85    : pdeCheckMask 85 4 = true := rfl
theorem pdeCheck_86    : pdeCheckMask 86 2 = true := rfl

end IceNineLife
