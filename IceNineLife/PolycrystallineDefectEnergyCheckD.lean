/-
  IceNineLife/PolycrystallineDefectEnergyCheckD.lean
  4-权分母-2 普遍静物 2 步脆弱度锐下界并行分片 D：
  覆盖 `m = 57 (need = 2)`、`m = 29 (need = 3)`、`m = 26 (need = 2)`、`m = 114 (need = 2)`、`m = 58 (need = 1)`。
-/
import IceNineLife.PolycrystallineDefectEnergyCert

namespace IceNineLife

theorem pdeCheck_57  : pdeCheckMask 57  2 = true := rfl
theorem pdeCheck_29  : pdeCheckMask 29  3 = true := rfl
theorem pdeCheck_26  : pdeCheckMask 26  2 = true := rfl
theorem pdeCheck_114 : pdeCheckMask 114 2 = true := rfl
theorem pdeCheck_58  : pdeCheckMask 58  1 = true := rfl

end IceNineLife
