/-
  FiniteCornerCheckD.lean

  有限角点零元组打包 240-位三值 SWAR 并行核验分片 D（`p2 T=4` 右半子树）。
-/

import IceNineLife.FiniteCornerEngine

namespace IceNineLife

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem p2Corner_T4_right_ok :
    checkCornerTreePacked 1 4 (fcCornerRight p2CornerTree_T4) (fcInitLivePacked ||| (1 <<< fcCornerSwarIdx 7)) fcHalfPlanePacked 0 = true := rfl

end IceNineLife
