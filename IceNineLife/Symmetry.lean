/-
  IceNineLife/Symmetry.lean

  二维方格 ℤ² 上的 8 元二面体对称群 D₄ 的形式化定义，
  以及其线性性质、坐标轴映照性质、3×3 邻域保持性与 B3/S23 等变性证明。
-/

import IceNineLife.GameOfLife

namespace IceNineLife

/-- 二维正方形格点 ℤ² 的 8 个刚体对称变换（二面体群 D₄）。 -/
inductive D4 where
  | id
  | rot90
  | rot180
  | rot270
  | flipX
  | flipY
  | flipDiag
  | flipAntiDiag
  deriving DecidableEq, Repr

namespace D4

/-- D₄ 对称变换在 ℤ² 格点坐标上的线性作用。 -/
def apply : D4 → Coord → Coord
  | id,           (x, y) => (x, y)
  | rot90,        (x, y) => (-y, x)
  | rot180,       (x, y) => (-x, -y)
  | rot270,       (x, y) => (y, -x)
  | flipX,        (x, y) => (-x, y)
  | flipY,        (x, y) => (x, -y)
  | flipDiag,     (x, y) => (y, x)
  | flipAntiDiag, (x, y) => (-y, -x)

/-- D₄ 中的群逆元。 -/
def inv : D4 → D4
  | id           => id
  | rot90        => rot270
  | rot180       => rot180
  | rot270       => rot90
  | flipX        => flipX
  | flipY        => flipY
  | flipDiag     => flipDiag
  | flipAntiDiag => flipAntiDiag

/-- 左逆性质：`s⁻¹(s(p)) = p`。 -/
theorem apply_inv_left (s : D4) (p : Coord) :
    s.inv.apply (s.apply p) = p := by
  rcases p with ⟨x, y⟩
  cases s <;> apply Prod.ext <;> dsimp only [apply, inv] <;> omega

/-- 右逆性质：`s(s⁻¹(p)) = p`。 -/
theorem apply_inv_right (s : D4) (p : Coord) :
    s.apply (s.inv.apply p) = p := by
  rcases p with ⟨x, y⟩
  cases s <;> apply Prod.ext <;> dsimp only [apply, inv] <;> omega

/-- 加法保持性（线性性）：`s(p + q) = s(p) + s(q)`。 -/
theorem apply_add (s : D4) (p q : Coord) :
    s.apply (coordAdd p q) = coordAdd (s.apply p) (s.apply q) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  cases s <;> apply Prod.ext <;> dsimp only [apply, coordAdd] <;> omega

/-- 任意 D₄ 对称变换均将水平向量 `(m, 0)` 映为四个带符号轴向向量 `(±m, 0)`、`(0, ±m)` 之一。 -/
theorem apply_axis_x (s : D4) (m : Int) :
    s.apply (m, 0) = (m, 0) ∨
    s.apply (m, 0) = (-m, 0) ∨
    s.apply (m, 0) = (0, m) ∨
    s.apply (m, 0) = (0, -m) := by
  cases s <;> simp [apply]

/-- 任意 D₄ 对称变换均将垂直向量 `(0, m)` 映为四个带符号轴向向量 `(±m, 0)`、`(0, ±m)` 之一。 -/
theorem apply_axis_y (s : D4) (m : Int) :
    s.apply (0, m) = (m, 0) ∨
    s.apply (0, m) = (-m, 0) ∨
    s.apply (0, m) = (0, m) ∨
    s.apply (0, m) = (0, -m) := by
  cases s <;> simp [apply]

/-- 任意 D₄ 对称变换均保持 3×3 Moore 邻域方框 `[-1, 1] × [-1, 1]` 不变。 -/
theorem apply_unit_box (s : D4) (dx dy : Int)
    (hx1 : -1 ≤ dx) (hx2 : dx ≤ 1) (hy1 : -1 ≤ dy) (hy2 : dy ≤ 1) :
    -1 ≤ (s.apply (dx, dy)).1 ∧ (s.apply (dx, dy)).1 ≤ 1 ∧
    -1 ≤ (s.apply (dx, dy)).2 ∧ (s.apply (dx, dy)).2 ≤ 1 := by
  cases s <;> simp only [apply] <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- 标准康威生命游戏单步演化在 D₄ 对称群下严格等变（各向同性）。 -/
theorem step_d4_equivariant (s : D4) (g : Grid) (p : Coord) :
    step (fun q => g (s.apply q)) p = step g (s.apply p) := by
  simp only [step, liveNeighbors, apply_add]
  cases s <;> simp only [apply, Int.neg_neg, Int.neg_zero] <;> congr 1 <;> omega

end D4
end IceNineLife
