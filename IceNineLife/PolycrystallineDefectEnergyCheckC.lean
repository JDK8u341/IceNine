/-
  IceNineLife/PolycrystallineDefectEnergyCheckC.lean
  4-权分母-2 普遍静物 2 步脆弱度锐下界并行分片 C：
  覆盖 `m = 28 (need = 2)`、`m = 113 (need = 3)`、`m = 19 (need = 2)`。
-/
import IceNineLife.PolycrystallineDefectEnergyCert

namespace IceNineLife

theorem pdeCheck_28  : pdeCheckMask 28  2 = true := rfl
theorem pdeCheck_113 : pdeCheckMask 113 3 = true := rfl
theorem pdeCheck_19  : pdeCheckMask 19  2 = true := rfl

end IceNineLife
