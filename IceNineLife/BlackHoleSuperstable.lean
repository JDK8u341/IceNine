/-
  IceNineLife/BlackHoleSuperstable.lean

  形式化证明：
  1. 对抗性黑洞模式（真空型 IceNine）的定义，及其与全死真空目标 IceNine 的严格等价性；
  2. 任意目标轨迹 `A` 的对抗性 IceNine 均自动退化为对抗性黑洞模式；
  3. 各类超稳定构型定义（广义无限次存活型、定点保护型，以及 Hamkins / Elkies 经典的有限窗口型）；
  4. 互斥定理：在标准康威生命游戏（B3/S23）中，黑洞模式（以及任意对抗性 IceNine）
     与超稳定构型不可能同时存在。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.IceNine

namespace IceNineLife

/-- 全死真空轨迹（所有时空点均为 `false`）。 -/
def vacuumTrajectory : Trajectory :=
  fun _ _ => false

/-- 对抗性黑洞模式（全平面清道夫）：
    对任意匹配 `seed` 的初始格局 `c`，每个坐标最终均永久死亡。 -/
def IsBlackHolePattern (seed : FiniteSeed) : Prop :=
  ∀ c : Grid, MatchesSeed seed c → EventuallyDeadEverywhere (evolve c)

/-- 一个有限种子是对抗性黑洞模式，当且仅当它是以全死真空轨迹为目标的对抗性 IceNine。 -/
theorem isBlackHolePattern_iff_vacuum_iceNine (seed : FiniteSeed) :
    IsBlackHolePattern seed ↔ IsAdversarialIceNine seed vacuumTrajectory := by
  constructor
  · intro hbh c hc
    refine ⟨0, 0, D4.id, (0, 0), ?_⟩
    intro x
    rcases hbh c hc x with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro t ht
    simpa [vacuumTrajectory, D4.apply, coordAdd_zero] using hT t ht
  · intro hice c hc
    rcases hice c hc with ⟨φ₁, φ₂, g, v, hconv⟩
    intro x
    rcases hconv x with ⟨T, hT⟩
    refine ⟨T + φ₁, ?_⟩
    intro s hs
    have ht : s - φ₁ ≥ T := by omega
    have hts : (s - φ₁) + φ₁ = s := by omega
    have h := hT (s - φ₁) ht
    rw [hts] at h
    exact h

/-- 任意目标轨迹 `A` 的对抗性 IceNine 都必然自动退化为对抗性黑洞模式。 -/
theorem adversarial_iceNine_is_blackHole {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) :
    IsBlackHolePattern seed := by
  have hdead : EventuallyDeadEverywhere A := adversarial_iceNine_eventually_dead hice
  intro c hc
  rcases hice c hc with ⟨φ₁, φ₂, g, v, hconv⟩
  intro x
  rcases hconv x with ⟨T₁, hT₁⟩
  rcases hdead (coordAdd (g.apply x) v) with ⟨S₂, hS₂⟩
  refine ⟨max T₁ S₂ + φ₁, ?_⟩
  intro s hs
  let t : Nat := s - φ₁
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t + φ₂ ≥ S₂ := by omega
  have hts : t + φ₁ = s := by omega
  have h1 := hT₁ t ht1
  rw [hts] at h1
  have h2 := hS₂ (t + φ₂) ht2
  rw [h1, h2]

/-- 广义超稳定构型：对任意匹配 `seed` 的初始格局 `c`，
    均至少存在一个坐标无限次保持存活（最弱也最普适的超稳定定义）。 -/
def IsSuperstablePattern (seed : FiniteSeed) : Prop :=
  ∀ c : Grid, MatchesSeed seed c → IsNonVanishing (evolve c)

/-- 定点保护型超稳定构型：对任意匹配 `seed` 的初始格局 `c`，
    指定坐标 `p₀` 在每一代 `t` 均保持存活。 -/
def IsProtectedCellSuperstable (seed : FiniteSeed) (p₀ : Coord) : Prop :=
  ∀ c : Grid, MatchesSeed seed c → ∀ t : Nat, evolve c t p₀ = true

/-- 有限窗口型超稳定构型（Hamkins / Elkies 经典定义）：
    对任意匹配 `seed` 的初始格局 `c`，有限窗口 `W` 在每一代 `t` 内都至少包含一个活细胞。 -/
def IsWindowSuperstable (seed : FiniteSeed) (W : List Coord) : Prop :=
  ∀ c : Grid, MatchesSeed seed c → ∀ t : Nat, ∃ w ∈ W, evolve c t w = true

/-- 定点保护型超稳定性蕴含广义超稳定性。 -/
theorem isProtectedCellSuperstable_to_general {seed : FiniteSeed} {p₀ : Coord}
    (h : IsProtectedCellSuperstable seed p₀) :
    IsSuperstablePattern seed := by
  intro c hc
  exact ⟨p₀, fun S => ⟨S, Nat.le_refl S, h c hc S⟩⟩

/-- 两个有限种子的半平面不相交拼接：
    在左半平面 `x ≤ R₁` 放置 `s₁`，在右半平面 `x > R₁` 放置整体右移 `(R₁ + R₂ + 1, 0)` 后的 `s₂`。 -/
def combineSeeds (s₁ s₂ : FiniteSeed) (R₁ R₂ : Nat) : Grid :=
  fun p =>
    if p.1 ≤ (R₁ : Int) then
      s₁.state p
    else
      s₂.state (p.1 - ((R₁ : Int) + (R₂ : Int) + 1), p.2)

/-- 拼接格局在左侧区域匹配种子 `s₁`。 -/
theorem combineSeeds_matches_left (s₁ s₂ : FiniteSeed) (R₁ R₂ : Nat)
    (h1 : ∀ p ∈ s₁.domain, InBox R₁ p) :
    MatchesSeed s₁ (combineSeeds s₁ s₂ R₁ R₂) := by
  intro p hp
  have hle : p.1 ≤ (R₁ : Int) := (h1 p hp).2.1
  simp only [combineSeeds, hle, ↓reduceIte]

/-- 拼接格局经平移 `(R₁ + R₂ + 1, 0)` 后匹配种子 `s₂`。 -/
theorem combineSeeds_matches_right (s₁ s₂ : FiniteSeed) (R₁ R₂ : Nat)
    (h2 : ∀ q ∈ s₂.domain, InBox R₂ q) :
    MatchesSeed s₂ (translate ((R₁ : Int) + (R₂ : Int) + 1, 0) (combineSeeds s₁ s₂ R₁ R₂)) := by
  intro q hq
  have hge : -(R₂ : Int) ≤ q.1 := (h2 q hq).1
  have hnotle : ¬ (q.1 + ((R₁ : Int) + (R₂ : Int) + 1) ≤ (R₁ : Int)) := by omega
  have hcancel : q.1 + ((R₁ : Int) + (R₂ : Int) + 1) - ((R₁ : Int) + (R₂ : Int) + 1) = q.1 := by
    omega
  simp only [translate, coordAdd, combineSeeds, hnotle, ↓reduceIte, hcancel, Int.add_zero]

/-- **互斥定理 1（黑洞模式 vs 广义超稳定构型）**：
    在标准康威生命游戏（B3/S23）中，对抗性黑洞模式与广义超稳定构型不可能同时存在。 -/
theorem blackHole_and_superstable_mutually_exclusive :
    ¬ ((∃ s₁ : FiniteSeed, IsBlackHolePattern s₁) ∧
       (∃ s₂ : FiniteSeed, IsSuperstablePattern s₂)) := by
  rintro ⟨⟨s₁, hbh⟩, ⟨s₂, hss⟩⟩
  rcases exists_box_bound s₁.domain with ⟨R₁, hR₁⟩
  rcases exists_box_bound s₂.domain with ⟨R₂, hR₂⟩
  let shift : Coord := ((R₁ : Int) + (R₂ : Int) + 1, 0)
  let c : Grid := combineSeeds s₁ s₂ R₁ R₂
  have hc1 : MatchesSeed s₁ c := combineSeeds_matches_left s₁ s₂ R₁ R₂ hR₁
  have hc2 : MatchesSeed s₂ (translate shift c) := combineSeeds_matches_right s₁ s₂ R₁ R₂ hR₂
  have hdead : EventuallyDeadEverywhere (evolve c) := hbh c hc1
  have hlive : IsNonVanishing (evolve (translate shift c)) := hss (translate shift c) hc2
  rcases hlive with ⟨y, hy⟩
  rcases hdead (coordAdd y shift) with ⟨S, hS⟩
  rcases hy S with ⟨t, ht, htrue⟩
  rw [evolve_translate shift c t y] at htrue
  have hfalse : evolve c t (coordAdd y shift) = false := hS t ht
  rw [hfalse] at htrue
  cases htrue

/-- **互斥定理 2（黑洞模式 vs 定点保护型超稳定构型）**：
    对抗性黑洞模式与定点保护型超稳定构型不可能同时存在。 -/
theorem blackHole_and_protectedCellSuperstable_mutually_exclusive :
    ¬ ((∃ s₁ : FiniteSeed, IsBlackHolePattern s₁) ∧
       (∃ (s₂ : FiniteSeed) (p₀ : Coord), IsProtectedCellSuperstable s₂ p₀)) := by
  rintro ⟨h1, ⟨s₂, p₀, h2⟩⟩
  exact blackHole_and_superstable_mutually_exclusive
    ⟨h1, ⟨s₂, isProtectedCellSuperstable_to_general h2⟩⟩

/-- 构造性有限列表引理：若有限列表 `W` 中每个细胞在轨迹 `A` 中均最终死亡，
    则存在统一有限时刻 `T`，此后 `W` 内所有细胞同时保持死亡。 -/
private theorem eventually_dead_on_list {A : Trajectory}
    (hdead : EventuallyDeadEverywhere A) (W : List Coord) :
    ∃ T : Nat, ∀ t : Nat, t ≥ T → ∀ w ∈ W, A t w = false := by
  induction W with
  | nil =>
    refine ⟨0, ?_⟩
    intro t _ w hw
    cases hw
  | cons u us ih =>
    rcases hdead u with ⟨Tu, hTu⟩
    rcases ih with ⟨Tus, hTus⟩
    refine ⟨max Tu Tus, ?_⟩
    intro t ht w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact hTu t (by omega)
    · exact hTus t (by omega) w hmem

/-- **互斥定理 3（黑洞模式 vs 有限窗口型超稳定构型）**：
    对抗性黑洞模式与有限窗口型超稳定构型不可能同时存在（纯构造性证明，无需经典鸽巢原理）。 -/
theorem blackHole_and_windowSuperstable_mutually_exclusive :
    ¬ ((∃ s₁ : FiniteSeed, IsBlackHolePattern s₁) ∧
       (∃ (s₂ : FiniteSeed) (W : List Coord), IsWindowSuperstable s₂ W)) := by
  rintro ⟨⟨s₁, hbh⟩, ⟨s₂, W, hws⟩⟩
  rcases exists_box_bound s₁.domain with ⟨R₁, hR₁⟩
  rcases exists_box_bound s₂.domain with ⟨R₂, hR₂⟩
  let shift : Coord := ((R₁ : Int) + (R₂ : Int) + 1, 0)
  let c : Grid := combineSeeds s₁ s₂ R₁ R₂
  have hc1 : MatchesSeed s₁ c := combineSeeds_matches_left s₁ s₂ R₁ R₂ hR₁
  have hc2 : MatchesSeed s₂ (translate shift c) := combineSeeds_matches_right s₁ s₂ R₁ R₂ hR₂
  have hdead_c : EventuallyDeadEverywhere (evolve c) := hbh c hc1
  have hdead_shifted : EventuallyDeadEverywhere (evolve (translate shift c)) := by
    intro y
    rcases hdead_c (coordAdd y shift) with ⟨S, hS⟩
    refine ⟨S, ?_⟩
    intro t ht
    rw [evolve_translate shift c t y]
    exact hS t ht
  rcases eventually_dead_on_list hdead_shifted W with ⟨T, hT⟩
  rcases hws (translate shift c) hc2 T with ⟨w, hw, htrue⟩
  have hfalse : evolve (translate shift c) T w = false := hT T (Nat.le_refl T) w hw
  rw [hfalse] at htrue
  cases htrue

/-- **统一互斥定理（任意对抗性 IceNine vs 超稳定构型）**：
    在标准康威生命游戏（B3/S23）中，任意目标轨迹的对抗性 IceNine 都不能与超稳定构型共存。 -/
theorem adversarial_iceNine_and_superstable_mutually_exclusive :
    ¬ ((∃ (s₁ : FiniteSeed) (A : Trajectory), IsAdversarialIceNine s₁ A) ∧
       (∃ s₂ : FiniteSeed, IsSuperstablePattern s₂)) := by
  rintro ⟨⟨s₁, A, hice⟩, hss⟩
  exact blackHole_and_superstable_mutually_exclusive
    ⟨⟨s₁, adversarial_iceNine_is_blackHole hice⟩, hss⟩

end IceNineLife
