/-
  IceNineLife/GameOfLife.lean

  标准康威生命游戏（规则 B3/S23，定义在无限二维格点 ℤ² 上）的 Lean 4 形式化模型。
  本模块仅使用 Lean 4 标准核心库，不包含未完成证明或任何自定义公理。
-/

namespace IceNineLife

/-- 二维整数格点 ℤ² 上的细胞坐标。 -/
abbrev Coord := Int × Int

/-- 无限二维平面上的生命游戏格局：`true` 表示活细胞，`false` 表示死细胞。 -/
abbrev Grid := Coord → Bool

/-- 时空演化轨迹（代次 `t : Nat` 映射到该代的全局格局）。 -/
abbrev Trajectory := Nat → Grid

/-- ℤ² 上坐标的分量加法。 -/
def coordAdd (p q : Coord) : Coord :=
  (p.1 + q.1, p.2 + q.2)

/-- ℤ² 上坐标的分量减法。 -/
def coordSub (p q : Coord) : Coord :=
  (p.1 - q.1, p.2 - q.2)

/-- ℤ² 上坐标的分量取反。 -/
def coordNeg (p : Coord) : Coord :=
  (-p.1, -p.2)

theorem coordAdd_zero (p : Coord) : coordAdd p (0, 0) = p := by
  rcases p with ⟨x, y⟩
  simp [coordAdd]

theorem coordAdd_comm (p q : Coord) : coordAdd p q = coordAdd q p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  simp only [coordAdd, Prod.mk.injEq]
  omega

theorem coordAdd_assoc (p q r : Coord) :
    coordAdd (coordAdd p q) r = coordAdd p (coordAdd q r) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  simp only [coordAdd, Prod.mk.injEq]
  omega

theorem coordAdd_right_comm (p q r : Coord) :
    coordAdd (coordAdd p q) r = coordAdd (coordAdd p r) q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  simp only [coordAdd, Prod.mk.injEq]
  omega

theorem coordAdd_sub_cancel (p q : Coord) :
    coordAdd (coordSub p q) q = p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  simp only [coordAdd, coordSub, Prod.mk.injEq]
  omega

/-- 将布尔状态转换为计数指示值（`true ↦ 1`，`false ↦ 0`）。 -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 计算格局 `g` 中坐标 `p` 周围 8 个 Moore 邻居里的活细胞总数。 -/
def liveNeighbors (g : Grid) (p : Coord) : Nat :=
  boolToNat (g (coordAdd p (-1, -1))) +
  boolToNat (g (coordAdd p (-1, 0))) +
  boolToNat (g (coordAdd p (-1, 1))) +
  boolToNat (g (coordAdd p (0, -1))) +
  boolToNat (g (coordAdd p (0, 1))) +
  boolToNat (g (coordAdd p (1, -1))) +
  boolToNat (g (coordAdd p (1, 0))) +
  boolToNat (g (coordAdd p (1, 1)))

/-- 标准康威生命游戏局部转移规则 B3/S23：
    活细胞当且仅当有 2 或 3 个活邻居时存活；
    死细胞当且仅当有恰好 3 个活邻居时诞生。 -/
def lifeRule (alive : Bool) (neighbors : Nat) : Bool :=
  if alive then
    neighbors == 2 || neighbors == 3
  else
    neighbors == 3

/-- 康威生命游戏的单步全局同步演化算子。 -/
def step (g : Grid) : Grid :=
  fun p => lifeRule (g p) (liveNeighbors g p)

/-- 初始格局 `g` 经过 `t` 代演化后的格局。 -/
def evolve (g : Grid) : Nat → Grid
  | 0 => g
  | t + 1 => step (evolve g t)

/-- 按位移向量 `v` 对格局进行空间平移：`(translate v g) p = g (p + v)`。 -/
def translate (v : Coord) (g : Grid) : Grid :=
  fun p => g (coordAdd p v)

/-- 活邻居计数的逐点外延一致性。 -/
theorem liveNeighbors_congr {g₁ g₂ : Grid} (h : ∀ q, g₁ q = g₂ q) (p : Coord) :
    liveNeighbors g₁ p = liveNeighbors g₂ p := by
  simp only [liveNeighbors, h]

/-- 单步演化算子的逐点外延一致性。 -/
theorem step_congr {g₁ g₂ : Grid} (h : ∀ q, g₁ q = g₂ q) (p : Coord) :
    step g₁ p = step g₂ p := by
  simp only [step, h, liveNeighbors_congr h]

/-- 活邻居计数与空间平移交换。 -/
theorem liveNeighbors_translate (v : Coord) (g : Grid) (p : Coord) :
    liveNeighbors (translate v g) p = liveNeighbors g (coordAdd p v) := by
  simp only [liveNeighbors, translate, coordAdd_right_comm]

/-- 单步演化与空间平移交换。 -/
theorem step_translate (v : Coord) (g : Grid) (p : Coord) :
    step (translate v g) p = step g (coordAdd p v) := by
  simp only [step, translate, liveNeighbors_translate]

/-- 任意代次 `t` 的演化均与空间平移交换（平移等变性）。 -/
theorem evolve_translate (v : Coord) (g : Grid) (t : Nat) :
    ∀ p : Coord, evolve (translate v g) t p = evolve g t (coordAdd p v) := by
  induction t with
  | zero =>
    intro p
    rfl
  | succ t ih =>
    intro p
    change step (evolve (translate v g) t) p = step (evolve g t) (coordAdd p v)
    rw [step_congr (g₂ := translate v (evolve g t)) ih p]
    exact step_translate v (evolve g t) p

/-- 格局 `g` 具有空间周期向量 `v`。 -/
def IsSpatiallyPeriodic (v : Coord) (g : Grid) : Prop :=
  ∀ p : Coord, g (coordAdd p v) = g p

/-- 空间周期性在康威生命游戏的全部演化代次中保持不变。 -/
theorem evolve_preserves_period {v : Coord} {g : Grid}
    (hper : IsSpatiallyPeriodic v g) (t : Nat) :
    IsSpatiallyPeriodic v (evolve g t) := by
  induction t with
  | zero =>
    exact hper
  | succ t ih =>
    intro p
    change step (evolve g t) (coordAdd p v) = step (evolve g t) p
    rw [← step_translate v (evolve g t) p]
    exact step_congr (fun q => ih q) p

/-- 空间周期 `v` 蕴含反向周期 `-v`。 -/
theorem isSpatiallyPeriodic_neg {v : Coord} {g : Grid}
    (hper : IsSpatiallyPeriodic v g) :
    IsSpatiallyPeriodic (coordNeg v) g := by
  intro p
  have h1 := hper (coordAdd p (coordNeg v))
  have h2 : coordAdd (coordAdd p (coordNeg v)) v = p := by
    rcases p with ⟨px, py⟩
    rcases v with ⟨vx, vy⟩
    simp only [coordAdd, coordNeg, Prod.mk.injEq]
    omega
  rw [h2] at h1
  exact h1.symm

/-- B3/S23 关键性质（全一致 3×3 邻域必灭引理）：
    若格局 `g` 在坐标 `p` 的整个 3×3 闭邻域（中心加全部 8 个邻居）取相同布尔值 `b`
    （全死则 0 个活邻居无法诞生，全活则 8 个活邻居过度拥挤死亡），
    则下一步 `step g p` 必为死细胞 `false`。 -/
theorem step_uniform_neighborhood (g : Grid) (p : Coord) (b : Bool)
    (hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      g (coordAdd p (dx, dy)) = b) :
    step g p = false := by
  have hcenter : g p = b := by
    have h0 := hunif 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [coordAdd_zero] at h0
    exact h0
  have hnn : g (coordAdd p (-1, -1)) = b := hunif (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have hn0 : g (coordAdd p (-1, 0)) = b := hunif (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have hnp : g (coordAdd p (-1, 1)) = b := hunif (-1) 1 (by omega) (by omega) (by omega) (by omega)
  have h0n : g (coordAdd p (0, -1)) = b := hunif 0 (-1) (by omega) (by omega) (by omega) (by omega)
  have h0p : g (coordAdd p (0, 1)) = b := hunif 0 1 (by omega) (by omega) (by omega) (by omega)
  have hpn : g (coordAdd p (1, -1)) = b := hunif 1 (-1) (by omega) (by omega) (by omega) (by omega)
  have hp0 : g (coordAdd p (1, 0)) = b := hunif 1 0 (by omega) (by omega) (by omega) (by omega)
  have hpp : g (coordAdd p (1, 1)) = b := hunif 1 1 (by omega) (by omega) (by omega) (by omega)
  simp only [step, liveNeighbors, hcenter, hnn, hn0, hnp, h0n, h0p, hpn, hp0, hpp]
  cases b <;> rfl

end IceNineLife
