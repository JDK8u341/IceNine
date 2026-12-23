/-
  FiniteCornerCheckC.lean

  有限角点零元组打包 240-位三值 SWAR 并行核验分片 C（`sl T=1..4` + `p2 T=4` 左半子树）。
-/

import IceNineLife.FiniteCornerEngine

namespace IceNineLife

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem slCorner_T1_ok : checkCornerTreePacked 0 1 slCornerTree_T1 fcInitLivePacked 0 0 = true := rfl
theorem slCorner_T2_ok : checkCornerTreePacked 0 2 slCornerTree_T2 fcInitLivePacked 0 0 = true := rfl
theorem slCorner_T3_ok : checkCornerTreePacked 0 3 slCornerTree_T3 fcInitLivePacked 0 0 = true := rfl
theorem slCorner_T4_ok : checkCornerTreePacked 0 4 slCornerTree_T4 fcInitLivePacked 0 0 = true := rfl
theorem p2Corner_T4_left_ok :
    checkCornerTreePacked 1 4 (fcCornerLeft p2CornerTree_T4) (fcInitLivePacked ||| (1 <<< (256 + fcCornerSwarIdx 7))) fcHalfPlanePacked 0 = true := rfl

end IceNineLife
