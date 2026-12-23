/-
  FiniteCornerCheckA.lean

  有限角点零元组打包 240-位三值 SWAR 并行核验分片 A（`p2 T=1..3` + `sl T=5` 右半子树）。
-/

import IceNineLife.FiniteCornerEngine

namespace IceNineLife

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem p2Corner_T1_ok : checkCornerTreePacked 1 1 p2CornerTree_T1 fcInitLivePacked fcHalfPlanePacked 0 = true := rfl
theorem p2Corner_T2_ok : checkCornerTreePacked 1 2 p2CornerTree_T2 fcInitLivePacked fcHalfPlanePacked 0 = true := rfl
theorem p2Corner_T3_ok : checkCornerTreePacked 1 3 p2CornerTree_T3 fcInitLivePacked fcHalfPlanePacked 0 = true := rfl
theorem slCorner_T5_right_ok :
    checkCornerTreePacked 0 5 (fcCornerRight slCornerTree_T5) (fcInitLivePacked ||| (1 <<< fcCornerSwarIdx 7)) 0 0 = true := rfl

end IceNineLife
