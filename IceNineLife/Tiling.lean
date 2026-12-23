/-
  IceNineLife/Tiling.lean

  有限种子 `FiniteSeed`、对抗性 IceNine 定义以及 M × M 周期平铺构造的形式化。
  利用周期平铺格局强制迫使任意对抗性 IceNine 的目标轨迹呈现空间周期性。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry

namespace IceNineLife

/-- 有限种子：在任意有限坐标列表 `domain ⊆ ℤ²` 上指定细胞初始状态 `state`。
    该定义同时涵盖任意形状的有限局部格局（同时规定活细胞与死细胞），
    以及纯活细胞种子集合（取 `state := fun _ => true`）。 -/
structure FiniteSeed where
  domain : List Coord
  state : Coord → Bool

/-- 格局 `g` 匹配有限种子 `seed`，当且仅当在 `seed.domain` 内每一点均与 `seed.state` 一致。 -/
def MatchesSeed (seed : FiniteSeed) (g : Grid) : Prop :=
  ∀ p ∈ seed.domain, g p = seed.state p

/-- ℤ² 中以原点为中心、L∞ 半径为 `R` 的闭正方形区域 `[-R, R] × [-R, R]`。 -/
def InBox (R : Nat) (p : Coord) : Prop :=
  -(R : Int) ≤ p.1 ∧ p.1 ≤ (R : Int) ∧ -(R : Int) ≤ p.2 ∧ p.2 ≤ (R : Int)

/-- 有限坐标列表的 L∞ 包围半径。 -/
def domainRadius : List Coord → Nat
  | [] => 0
  | p :: ps => max (max p.1.natAbs p.2.natAbs) (domainRadius ps)

/-- 有限列表中的所有坐标均落在其 L∞ 半径对应的闭方框内。 -/
theorem mem_domain_inBox (domain : List Coord) :
    ∀ p ∈ domain, InBox (domainRadius domain) p := by
  induction domain with
  | nil =>
    intro p hp
    cases hp
  | cons q qs ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [InBox, domainRadius]
      have h1 : (p.1.natAbs : Int) ≤ (max (max p.1.natAbs p.2.natAbs) (domainRadius qs) : Int) := by
        omega
      have h2 : (p.2.natAbs : Int) ≤ (max (max p.1.natAbs p.2.natAbs) (domainRadius qs) : Int) := by
        omega
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hq := ih p hp
      simp only [InBox, domainRadius] at hq ⊢
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- 任意有限点集均存在有限正方形包围盒 `[-R, R]²`。 -/
theorem exists_box_bound (domain : List Coord) :
    ∃ R : Nat, ∀ p ∈ domain, InBox R p :=
  ⟨domainRadius domain, mem_domain_inBox domain⟩

/-- 轨迹 `A` 最终处处消亡（每个坐标在某个有限代次之后永久死亡）。 -/
def EventuallyDeadEverywhere (A : Trajectory) : Prop :=
  ∀ y : Coord, ∃ S : Nat, ∀ s : Nat, s ≥ S → A s y = false

/-- 轨迹 `A` 非消亡（至少存在一个坐标无限次处于存活状态）。 -/
def IsNonVanishing (A : Trajectory) : Prop :=
  ∃ y : Coord, ∀ S : Nat, ∃ s : Nat, s ≥ S ∧ A s y = true

/-- 广义对抗性晶格化 IceNine（允许随外部背景任意变化的 D₄ 对称、空间平移与双向整数时间偏移 `φ₂ - φ₁ ∈ ℤ`）：
    对任意匹配 `seed` 的初始格局 `c`，均存在时间偏移 `φ₁, φ₂ : Nat`、D₄ 对称 `g` 与平移向量 `v`，
    使得 `evolve c` 逐点收敛到经该变换后的目标轨迹 `A`。 -/
def IsAdversarialIceNine (seed : FiniteSeed) (A : Trajectory) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∃ (φ₁ φ₂ : Nat) (g : D4) (v : Coord),
      ∀ x : Coord, ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve c (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v)

/-- 严格固定目标型对抗性 IceNine（不允许对称、空间平移或时间相位偏移）。 -/
def IsStrictAdversarialIceNine (seed : FiniteSeed) (A : Trajectory) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∀ x : Coord, ∃ T : Nat, ∀ t : Nat, t ≥ T → evolve c t x = A t x

/-- 严格固定目标型 IceNine 是广义对抗性 IceNine 的特例。 -/
theorem isStrictAdversarialIceNine_to_general {seed : FiniteSeed} {A : Trajectory}
    (h : IsStrictAdversarialIceNine seed A) :
    IsAdversarialIceNine seed A := by
  intro c hc
  refine ⟨0, 0, D4.id, (0, 0), ?_⟩
  intro x
  rcases h c hc x with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  intro t ht
  simp only [Nat.add_zero, D4.apply, coordAdd_zero]
  exact hT t ht

/-- 坐标模 `M` 折叠函数：将整数 `z` 映入 `[-R, M - R - 1]`。
    只要 `2 * R + 1 ≤ M`，该函数在 `[-R, R]` 上为恒等映射，且全局具有周期 `M`。 -/
def wrapCoord (R M : Nat) (z : Int) : Int :=
  (z + (R : Int)) % (M : Int) - (R : Int)

/-- 当 `2 * R + 1 ≤ M` 时，`wrapCoord R M` 在区间 `[-R, R]` 上保持原值不变。 -/
theorem wrapCoord_eq_self (R M : Nat) (hM : 2 * R + 1 ≤ M) (z : Int)
    (hlo : -(R : Int) ≤ z) (hhi : z ≤ (R : Int)) :
    wrapCoord R M z = z := by
  unfold wrapCoord
  have hnonneg : 0 ≤ z + (R : Int) := by omega
  have hlt : z + (R : Int) < (M : Int) := by omega
  rw [Int.emod_eq_of_lt hnonneg hlt]
  omega

/-- `wrapCoord R M` 具有周期 `M`。 -/
theorem wrapCoord_periodic (R M : Nat) (z : Int) :
    wrapCoord R M (z + (M : Int)) = wrapCoord R M z := by
  unfold wrapCoord
  have hrearr : z + (M : Int) + (R : Int) = (z + (R : Int)) + (M : Int) := by omega
  rw [hrearr]
  simp [Int.add_emod]

/-- 将种子状态函数 `state` 按周期 M × M 平铺到整个 ℤ² 上得到的周期格局。 -/
def tiledGrid (state : Coord → Bool) (R M : Nat) : Grid :=
  fun p => state (wrapCoord R M p.1, wrapCoord R M p.2)

/-- 当 `R` 包围 `seed.domain` 且 `2 * R + 1 ≤ M` 时，周期平铺格局匹配原种子 `seed`。 -/
theorem tiledGrid_matches_seed (seed : FiniteSeed) (R M : Nat)
    (hbound : ∀ p ∈ seed.domain, InBox R p) (hM : 2 * R + 1 ≤ M) :
    MatchesSeed seed (tiledGrid seed.state R M) := by
  intro p hp
  rcases hbound p hp with ⟨hx1, hx2, hy1, hy2⟩
  simp only [tiledGrid]
  rw [wrapCoord_eq_self R M hM p.1 hx1 hx2, wrapCoord_eq_self R M hM p.2 hy1 hy2]

/-- 周期平铺格局具有水平周期 `(M, 0)`。 -/
theorem tiledGrid_periodic_x (state : Coord → Bool) (R M : Nat) :
    IsSpatiallyPeriodic ((M : Int), 0) (tiledGrid state R M) := by
  intro p
  simp only [tiledGrid, coordAdd, Int.add_zero]
  rw [wrapCoord_periodic]

/-- 周期平铺格局具有垂直周期 `(0, M)`。 -/
theorem tiledGrid_periodic_y (state : Coord → Bool) (R M : Nat) :
    IsSpatiallyPeriodic (0, (M : Int)) (tiledGrid state R M) := by
  intro p
  simp only [tiledGrid, coordAdd, Int.add_zero]
  rw [wrapCoord_periodic]

/-- 周期平铺格局的任意代演化均在 `s.apply (M, 0)` 移位下不变（对任意 `s : D4`）。 -/
theorem tiledGrid_evolve_d4_shift_x (state : Coord → Bool) (R M : Nat)
    (s : D4) (t : Nat) (p : Coord) :
    evolve (tiledGrid state R M) t (coordAdd p (s.apply ((M : Int), 0))) =
      evolve (tiledGrid state R M) t p := by
  have hx : IsSpatiallyPeriodic ((M : Int), 0) (evolve (tiledGrid state R M) t) :=
    evolve_preserves_period (tiledGrid_periodic_x state R M) t
  have hy : IsSpatiallyPeriodic (0, (M : Int)) (evolve (tiledGrid state R M) t) :=
    evolve_preserves_period (tiledGrid_periodic_y state R M) t
  have hnx : IsSpatiallyPeriodic (-(M : Int), 0) (evolve (tiledGrid state R M) t) := by
    have h := isSpatiallyPeriodic_neg hx
    simpa [coordNeg] using h
  have hny : IsSpatiallyPeriodic (0, -(M : Int)) (evolve (tiledGrid state R M) t) := by
    have h := isSpatiallyPeriodic_neg hy
    simpa [coordNeg] using h
  rcases D4.apply_axis_x s (M : Int) with h | h | h | h
  · rw [h]; exact hx p
  · rw [h]; exact hnx p
  · rw [h]; exact hy p
  · rw [h]; exact hny p

/-- 周期平铺格局的任意代演化均在 `s.apply (0, M)` 移位下不变（对任意 `s : D4`）。 -/
theorem tiledGrid_evolve_d4_shift_y (state : Coord → Bool) (R M : Nat)
    (s : D4) (t : Nat) (p : Coord) :
    evolve (tiledGrid state R M) t (coordAdd p (s.apply (0, (M : Int)))) =
      evolve (tiledGrid state R M) t p := by
  have hx : IsSpatiallyPeriodic ((M : Int), 0) (evolve (tiledGrid state R M) t) :=
    evolve_preserves_period (tiledGrid_periodic_x state R M) t
  have hy : IsSpatiallyPeriodic (0, (M : Int)) (evolve (tiledGrid state R M) t) :=
    evolve_preserves_period (tiledGrid_periodic_y state R M) t
  have hnx : IsSpatiallyPeriodic (-(M : Int), 0) (evolve (tiledGrid state R M) t) := by
    have h := isSpatiallyPeriodic_neg hx
    simpa [coordNeg] using h
  have hny : IsSpatiallyPeriodic (0, -(M : Int)) (evolve (tiledGrid state R M) t) := by
    have h := isSpatiallyPeriodic_neg hy
    simpa [coordNeg] using h
  rcases D4.apply_axis_y s (M : Int) with h | h | h | h
  · rw [h]; exact hx p
  · rw [h]; exact hnx p
  · rw [h]; exact hy p
  · rw [h]; exact hny p

end IceNineLife
