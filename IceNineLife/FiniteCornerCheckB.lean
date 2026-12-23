/-
  FiniteCornerCheckB.lean

  有限角点零元组打包 240-位三值 SWAR 并行核验分片 B（无周期持久角 `T=2` + 偶中心 `D₄` `T=3` + `sl T=5` 左半子树）。
-/

import IceNineLife.FiniteCornerEngine

namespace IceNineLife

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem persCorner_T2_ok :
    checkCornerTreePacked 2 2 persCornerTree_T2 fcInitLivePacked fcInitLivePacked fcInitLivePacked = true := rfl
theorem ed4T3R2_ok : checkED4TreePacked ed4T3R2Tree 0 = true := rfl
theorem slCorner_T5_left_ok :
    checkCornerTreePacked 0 5 (fcCornerLeft slCornerTree_T5) (fcInitLivePacked ||| (1 <<< (256 + fcCornerSwarIdx 7))) 0 0 = true := rfl

end IceNineLife
