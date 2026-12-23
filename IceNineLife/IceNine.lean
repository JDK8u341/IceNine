/-
  IceNineLife/IceNine.lean

  标准康威生命游戏（B3/S23）中对抗性晶格化 IceNine 不存在的核心主定理及推论：
  任何对抗性 IceNine 的目标轨迹 `A : ℕ → ℤ² → Bool`（即便允许随外部背景任意变化的
  D₄ 对称、空间平移和双向整数时间偏移）必然在每一个坐标上最终永久死亡。

  主要推论：
  - 任何非消亡轨迹都不存在对抗性 IceNine；
  - 任何非空静态格局 / 非空静物都不存在对抗性 IceNine；
  - 任何非空时间周期琼脂 / 振荡子都不存在对抗性 IceNine；
  - 严格固定目标型 IceNine 同样不存在。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling

namespace IceNineLife

/-- 辅助坐标恒等式：`g(g⁻¹(y - v)) + v = y`。 -/
private theorem d4_preimage_eq (g : D4) (v y : Coord) :
    coordAdd (g.apply (g.inv.apply (coordSub y v))) v = y := by
  rw [D4.apply_inv_right, coordAdd_sub_cancel]

/-- 辅助坐标恒等式：`g(g⁻¹(y - v) + d) + v = y + g(d)`。 -/
private theorem d4_preimage_shift (g : D4) (v y d : Coord) :
    coordAdd (g.apply (coordAdd (g.inv.apply (coordSub y v)) d)) v =
      coordAdd y (g.apply d) := by
  rw [D4.apply_add, coordAdd_right_comm, d4_preimage_eq]

/-- 对任意满足 `M ≥ 2 * R + 1` 的周期 `M`（其中 `R` 包围种子区域），
    对抗性 IceNine 的目标轨迹必然最终满足水平 `M`-周期性。 -/
theorem eventually_periodic_x_of_tiling {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A)
    (R M : Nat) (hbound : ∀ p ∈ seed.domain, InBox R p) (hM : 2 * R + 1 ≤ M) :
    ∀ y : Coord, ∃ S : Nat, ∀ s : Nat, s ≥ S →
      A s (coordAdd y ((M : Int), 0)) = A s y := by
  have hc : MatchesSeed seed (tiledGrid seed.state R M) :=
    tiledGrid_matches_seed seed R M hbound hM
  rcases hice (tiledGrid seed.state R M) hc with ⟨φ₁, φ₂, g, v, hconv⟩
  intro y
  let x : Coord := g.inv.apply (coordSub y v)
  let x' : Coord := coordAdd x (g.inv.apply ((M : Int), 0))
  rcases hconv x with ⟨T₁, hT₁⟩
  rcases hconv x' with ⟨T₂, hT₂⟩
  refine ⟨max T₁ T₂ + φ₂, ?_⟩
  intro s hs
  let t : Nat := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 : evolve (tiledGrid seed.state R M) (t + φ₁) x = A s y := by
    have h := hT₁ t ht1
    rw [hts] at h
    have hx : coordAdd (g.apply x) v = y := d4_preimage_eq g v y
    rw [hx] at h
    exact h
  have h2 : evolve (tiledGrid seed.state R M) (t + φ₁) x' =
      A s (coordAdd y ((M : Int), 0)) := by
    have h := hT₂ t ht2
    rw [hts] at h
    have hx' : coordAdd (g.apply x') v = coordAdd y ((M : Int), 0) := by
      dsimp only [x', x]
      rw [d4_preimage_shift, D4.apply_inv_right]
    rw [hx'] at h
    exact h
  have hper : evolve (tiledGrid seed.state R M) (t + φ₁) x' =
      evolve (tiledGrid seed.state R M) (t + φ₁) x :=
    tiledGrid_evolve_d4_shift_x seed.state R M g.inv (t + φ₁) x
  rw [← h2, hper, h1]

/-- 对任意满足 `M ≥ 2 * R + 1` 的周期 `M`（其中 `R` 包围种子区域），
    对抗性 IceNine 的目标轨迹必然最终满足垂直 `M`-周期性。 -/
theorem eventually_periodic_y_of_tiling {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A)
    (R M : Nat) (hbound : ∀ p ∈ seed.domain, InBox R p) (hM : 2 * R + 1 ≤ M) :
    ∀ y : Coord, ∃ S : Nat, ∀ s : Nat, s ≥ S →
      A s (coordAdd y (0, (M : Int))) = A s y := by
  have hc : MatchesSeed seed (tiledGrid seed.state R M) :=
    tiledGrid_matches_seed seed R M hbound hM
  rcases hice (tiledGrid seed.state R M) hc with ⟨φ₁, φ₂, g, v, hconv⟩
  intro y
  let x : Coord := g.inv.apply (coordSub y v)
  let x' : Coord := coordAdd x (g.inv.apply (0, (M : Int)))
  rcases hconv x with ⟨T₁, hT₁⟩
  rcases hconv x' with ⟨T₂, hT₂⟩
  refine ⟨max T₁ T₂ + φ₂, ?_⟩
  intro s hs
  let t : Nat := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 : evolve (tiledGrid seed.state R M) (t + φ₁) x = A s y := by
    have h := hT₁ t ht1
    rw [hts] at h
    have hx : coordAdd (g.apply x) v = y := d4_preimage_eq g v y
    rw [hx] at h
    exact h
  have h2 : evolve (tiledGrid seed.state R M) (t + φ₁) x' =
      A s (coordAdd y (0, (M : Int))) := by
    have h := hT₂ t ht2
    rw [hts] at h
    have hx' : coordAdd (g.apply x') v = coordAdd y (0, (M : Int)) := by
      dsimp only [x', x]
      rw [d4_preimage_shift, D4.apply_inv_right]
    rw [hx'] at h
    exact h
  have hper : evolve (tiledGrid seed.state R M) (t + φ₁) x' =
      evolve (tiledGrid seed.state R M) (t + φ₁) x :=
    tiledGrid_evolve_d4_shift_y seed.state R M g.inv (t + φ₁) x
  rw [← h2, hper, h1]

/-- 比较互质周期 `M = 2R + 1` 与 `M + 1 = 2R + 2`，迫使目标轨迹最终满足水平单位移位不变：
    `A s (y + (1, 0)) = A s y`。 -/
theorem eventually_unit_shift_x {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) :
    ∀ y : Coord, ∃ S : Nat, ∀ s : Nat, s ≥ S →
      A s (coordAdd y (1, 0)) = A s y := by
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  intro y
  rcases eventually_periodic_x_of_tiling hice R (2 * R + 1) hbound (by omega)
      (coordAdd y (1, 0)) with ⟨S₁, hS₁⟩
  rcases eventually_periodic_x_of_tiling hice R (2 * R + 2) hbound (by omega)
      y with ⟨S₂, hS₂⟩
  refine ⟨max S₁ S₂, ?_⟩
  intro s hs
  have h1 := hS₁ s (by omega)
  have h2 := hS₂ s (by omega)
  have heq : coordAdd (coordAdd y (1, 0)) (((2 * R + 1 : Nat) : Int), 0) =
      coordAdd y (((2 * R + 2 : Nat) : Int), 0) := by
    rcases y with ⟨yx, yy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h1
  rw [← h1, h2]

/-- 比较互质周期 `M = 2R + 1` 与 `M + 1 = 2R + 2`，迫使目标轨迹最终满足垂直单位移位不变：
    `A s (y + (0, 1)) = A s y`。 -/
theorem eventually_unit_shift_y {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) :
    ∀ y : Coord, ∃ S : Nat, ∀ s : Nat, s ≥ S →
      A s (coordAdd y (0, 1)) = A s y := by
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  intro y
  rcases eventually_periodic_y_of_tiling hice R (2 * R + 1) hbound (by omega)
      (coordAdd y (0, 1)) with ⟨S₁, hS₁⟩
  rcases eventually_periodic_y_of_tiling hice R (2 * R + 2) hbound (by omega)
      y with ⟨S₂, hS₂⟩
  refine ⟨max S₁ S₂, ?_⟩
  intro s hs
  have h1 := hS₁ s (by omega)
  have h2 := hS₂ s (by omega)
  have heq : coordAdd (coordAdd y (0, 1)) (0, ((2 * R + 1 : Nat) : Int)) =
      coordAdd y (0, ((2 * R + 2 : Nat) : Int)) := by
    rcases y with ⟨yx, yy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h1
  rw [← h1, h2]

/-- 最终在 `(-1, 0)` 移位下不变。 -/
private theorem eventually_unit_shift_neg_x {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (-1, 0)) = A s y := by
  rcases eventually_unit_shift_x hice (coordAdd y (-1, 0)) with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro s hs
  have h := hS s hs
  have heq : coordAdd (coordAdd y (-1, 0)) (1, 0) = y := by
    rcases y with ⟨yx, yy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h
  exact h.symm

/-- 最终在 `(0, -1)` 移位下不变。 -/
private theorem eventually_unit_shift_neg_y {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (0, -1)) = A s y := by
  rcases eventually_unit_shift_y hice (coordAdd y (0, -1)) with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro s hs
  have h := hS s hs
  have heq : coordAdd (coordAdd y (0, -1)) (0, 1) = y := by
    rcases y with ⟨yx, yy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h
  exact h.symm

/-- 最终在任意单步水平偏移 `dx ∈ {-1, 0, 1}` 下不变。 -/
private theorem eventually_shift_dx {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) (dx : Int)
    (hlo : -1 ≤ dx) (hhi : dx ≤ 1) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (dx, 0)) = A s y := by
  have hcases : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact eventually_unit_shift_neg_x hice y
  · exact ⟨0, fun s _ => by rw [coordAdd_zero]⟩
  · exact eventually_unit_shift_x hice y

/-- 最终在任意单步垂直偏移 `dy ∈ {-1, 0, 1}` 下不变。 -/
private theorem eventually_shift_dy {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) (dy : Int)
    (hlo : -1 ≤ dy) (hhi : dy ≤ 1) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (0, dy)) = A s y := by
  have hcases : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact eventually_unit_shift_neg_y hice y
  · exact ⟨0, fun s _ => by rw [coordAdd_zero]⟩
  · exact eventually_unit_shift_y hice y

/-- 最终在 3×3 Moore 邻域 `[-1, 1]²` 内的任意偏移 `(dx, dy)` 下不变。 -/
private theorem eventually_shift_offset {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) (dx dy : Int)
    (hx1 : -1 ≤ dx) (hx2 : dx ≤ 1) (hy1 : -1 ≤ dy) (hy2 : dy ≤ 1) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (dx, dy)) = A s y := by
  rcases eventually_shift_dx hice y dx hx1 hx2 with ⟨S₁, hS₁⟩
  rcases eventually_shift_dy hice (coordAdd y (dx, 0)) dy hy1 hy2 with ⟨S₂, hS₂⟩
  refine ⟨max S₁ S₂, ?_⟩
  intro s hs
  have h1 := hS₁ s (by omega)
  have h2 := hS₂ s (by omega)
  have heq : coordAdd (coordAdd y (dx, 0)) (0, dy) = coordAdd y (dx, dy) := by
    rcases y with ⟨yx, yy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h2
  rw [h2, h1]

/-- 对任意细胞 `y`，存在统一有限阈值 `S`，使得在所有 `s ≥ S` 时，
    `y` 的整个 3×3 Moore 邻域在 `A s` 中都取相同状态 `A s y`。 -/
theorem eventually_uniform_moore_neighborhood {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) (y : Coord) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S →
      ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        A s (coordAdd y (dx, dy)) = A s y := by
  rcases eventually_shift_offset hice y (-1) (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Snn, hnn⟩
  rcases eventually_shift_offset hice y (-1) 0    (by omega) (by omega) (by omega) (by omega) with ⟨Sn0, hn0⟩
  rcases eventually_shift_offset hice y (-1) 1    (by omega) (by omega) (by omega) (by omega) with ⟨Snp, hnp⟩
  rcases eventually_shift_offset hice y 0    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨S0n, h0n⟩
  rcases eventually_shift_offset hice y 0    0    (by omega) (by omega) (by omega) (by omega) with ⟨S00, h00⟩
  rcases eventually_shift_offset hice y 0    1    (by omega) (by omega) (by omega) (by omega) with ⟨S0p, h0p⟩
  rcases eventually_shift_offset hice y 1    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Spn, hpn⟩
  rcases eventually_shift_offset hice y 1    0    (by omega) (by omega) (by omega) (by omega) with ⟨Sp0, hp0⟩
  rcases eventually_shift_offset hice y 1    1    (by omega) (by omega) (by omega) (by omega) with ⟨Spp, hpp⟩
  let S := Snn + Sn0 + Snp + S0n + S00 + S0p + Spn + Sp0 + Spp
  refine ⟨S, ?_⟩
  intro s hs dx dy hx1 hx2 hy1 hy2
  have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
  have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
  rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
  · exact hnn s (by omega)
  · exact hn0 s (by omega)
  · exact hnp s (by omega)
  · exact h0n s (by omega)
  · exact h00 s (by omega)
  · exact h0p s (by omega)
  · exact hpn s (by omega)
  · exact hp0 s (by omega)
  · exact hpp s (by omega)

/-- **主定理（对抗性 IceNine 目标必然退化为全死真空）**：
    在标准康威生命游戏（B3/S23）中，若有限种子对目标轨迹 `A` 构成对抗性 IceNine
    （即便允许随外部背景任意变化的 D₄ 对称、空间平移与双向整数时间偏移），
    则 `A` 必然在每一个坐标上最终永久死亡。 -/
theorem adversarial_iceNine_eventually_dead {seed : FiniteSeed} {A : Trajectory}
    (hice : IsAdversarialIceNine seed A) :
    EventuallyDeadEverywhere A := by
  rcases hice seed.state (fun _ _ => rfl) with ⟨φ₁, φ₂, g, v, hconv⟩
  intro y
  let x : Coord := g.inv.apply (coordSub y v)
  rcases eventually_uniform_moore_neighborhood hice y with ⟨Su, hSu⟩
  rcases hconv (coordAdd x (-1, -1)) with ⟨Tnn, hnn⟩
  rcases hconv (coordAdd x (-1, 0))  with ⟨Tn0, hn0⟩
  rcases hconv (coordAdd x (-1, 1))  with ⟨Tnp, hnp⟩
  rcases hconv (coordAdd x (0, -1))  with ⟨T0n, h0n⟩
  rcases hconv (coordAdd x (0, 0))   with ⟨T00, h00⟩
  rcases hconv (coordAdd x (0, 1))   with ⟨T0p, h0p⟩
  rcases hconv (coordAdd x (1, -1))  with ⟨Tpn, hpn⟩
  rcases hconv (coordAdd x (1, 0))   with ⟨Tp0, hp0⟩
  rcases hconv (coordAdd x (1, 1))   with ⟨Tpp, hpp⟩
  let T := Su + Tnn + Tn0 + Tnp + T0n + T00 + T0p + Tpn + Tp0 + Tpp
  refine ⟨T + φ₂ + 1, ?_⟩
  intro s hs
  let t : Nat := s - φ₂ - 1
  have htT : t ≥ T := by omega
  have htSu : t + φ₂ ≥ Su := by omega
  have hts : (t + 1) + φ₂ = s := by omega
  have hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      evolve seed.state (t + φ₁) (coordAdd x (dx, dy)) = A (t + φ₂) y := by
    intro dx dy hx1 hx2 hy1 hy2
    have hconv_d : evolve seed.state (t + φ₁) (coordAdd x (dx, dy)) =
        A (t + φ₂) (coordAdd (g.apply (coordAdd x (dx, dy))) v) := by
      have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
      have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
      rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
      · exact hnn t (by omega)
      · exact hn0 t (by omega)
      · exact hnp t (by omega)
      · exact h0n t (by omega)
      · exact h00 t (by omega)
      · exact h0p t (by omega)
      · exact hpn t (by omega)
      · exact hp0 t (by omega)
      · exact hpp t (by omega)
    rw [hconv_d]
    have hcoord : coordAdd (g.apply (coordAdd x (dx, dy))) v =
        coordAdd y (g.apply (dx, dy)) := by
      dsimp only [x]
      exact d4_preimage_shift g v y (dx, dy)
    rw [hcoord]
    have hbox := D4.apply_unit_box g dx dy hx1 hx2 hy1 hy2
    exact hSu (t + φ₂) htSu (g.apply (dx, dy)).1 (g.apply (dx, dy)).2
      hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  have hstep_dead : step (evolve seed.state (t + φ₁)) x = false :=
    step_uniform_neighborhood (evolve seed.state (t + φ₁)) x (A (t + φ₂) y) hunif
  have hnext : evolve seed.state ((t + 1) + φ₁) x = A s y := by
    have h := h00 (t + 1) (by omega)
    rw [coordAdd_zero, hts] at h
    have hx : coordAdd (g.apply x) v = y := d4_preimage_eq g v y
    rw [hx] at h
    exact h
  have htime : (t + 1) + φ₁ = (t + φ₁) + 1 := by omega
  rw [htime] at hnext
  change step (evolve seed.state (t + φ₁)) x = A s y at hnext
  rw [← hnext, hstep_dead]

/-- **推论 1（不存在非消亡目标的对抗性 IceNine）**：
    任何至少存在一个细胞无限次存活的轨迹，在标准 B3/S23 生命游戏中均不存在对抗性 IceNine。 -/
theorem no_nonvanishing_adversarial_iceNine (A : Trajectory) (hA : IsNonVanishing A) :
    ¬ ∃ seed : FiniteSeed, IsAdversarialIceNine seed A := by
  rintro ⟨seed, hice⟩
  have hdead : EventuallyDeadEverywhere A := adversarial_iceNine_eventually_dead hice
  rcases hA with ⟨y, hy⟩
  rcases hdead y with ⟨S, hS⟩
  rcases hy S with ⟨s, hs, htrue⟩
  have hfalse : A s y = false := hS s hs
  rw [hfalse] at htrue
  cases htrue

/-- 格局 `G` 非空（至少包含一个活细胞）。 -/
def IsNonEmptyGrid (G : Grid) : Prop :=
  ∃ y : Coord, G y = true

/-- 格局 `G` 是静物（B3/S23 单步演化的不动点）。 -/
def IsStillLife (G : Grid) : Prop :=
  ∀ p : Coord, step G p = G p

/-- **推论 2（不存在非空静态晶格 / 非空静物的对抗性 IceNine）**：
    任何非空静态格局（特别是任意非空静物）都不存在对抗性 IceNine，
    即便允许随背景变化的 D₄ 对称与空间平移。 -/
theorem no_nonempty_constant_iceNine (G : Grid) (hne : IsNonEmptyGrid G) :
    ¬ ∃ seed : FiniteSeed, IsAdversarialIceNine seed (fun _ => G) := by
  apply no_nonvanishing_adversarial_iceNine
  rcases hne with ⟨y, hy⟩
  exact ⟨y, fun S => ⟨S, Nat.le_refl S, hy⟩⟩

/-- 非空静物不存在对抗性 IceNine。 -/
theorem no_nonempty_stillLife_iceNine (G : Grid) (_hstill : IsStillLife G) (hne : IsNonEmptyGrid G) :
    ¬ ∃ seed : FiniteSeed, IsAdversarialIceNine seed (fun _ => G) :=
  no_nonempty_constant_iceNine G hne

/-- 轨迹 `A` 具有正时间周期 `p`。 -/
def IsPeriodicTrajectory (p : Nat) (A : Trajectory) : Prop :=
  p > 0 ∧ ∀ t : Nat, ∀ y : Coord, A (t + p) y = A t y

/-- 轨迹 `A` 在某个时空坐标 `(t, y)` 存在至少一个活细胞。 -/
def HasLiveCell (A : Trajectory) : Prop :=
  ∃ t : Nat, ∃ y : Coord, A t y = true

private theorem periodic_shift_mul {p : Nat} {A : Trajectory}
    (hper : ∀ t y, A (t + p) y = A t y) (t : Nat) (y : Coord) (k : Nat) :
    A (t + k * p) y = A t y := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul : t + (k + 1) * p = (t + k * p) + p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hmul, hper, ih]

/-- 任何带有活细胞的正周期轨迹必然是非消亡轨迹。 -/
theorem periodic_hasLiveCell_isNonVanishing {p : Nat} {A : Trajectory}
    (hper : IsPeriodicTrajectory p A) (hlive : HasLiveCell A) :
    IsNonVanishing A := by
  rcases hper with ⟨hp, hstep⟩
  rcases hlive with ⟨t₀, y, hty⟩
  refine ⟨y, ?_⟩
  intro S
  refine ⟨t₀ + S * p, ?_, ?_⟩
  · have hge : S ≤ S * p := Nat.le_mul_of_pos_right S hp
    omega
  · rw [periodic_shift_mul hstep t₀ y S]
    exact hty

/-- **推论 3（不存在非空周期琼脂 / 振荡子的对抗性 IceNine）**：
    任何非空时间周期琼脂或振荡子（例如斑马纹琼脂等周期晶格）在 B3/S23 中均不存在对抗性 IceNine。 -/
theorem no_nonempty_periodic_agar_iceNine (p : Nat) (A : Trajectory)
    (hper : IsPeriodicTrajectory p A) (hlive : HasLiveCell A) :
    ¬ ∃ seed : FiniteSeed, IsAdversarialIceNine seed A :=
  no_nonvanishing_adversarial_iceNine A (periodic_hasLiveCell_isNonVanishing hper hlive)

/-- **推论 4（严格固定目标型 IceNine 不存在）**：
    即使不允许对称、空间平移或时间偏移，任何非消亡轨迹同样不存在严格对抗性 IceNine。 -/
theorem no_nonvanishing_strict_iceNine (A : Trajectory) (hA : IsNonVanishing A) :
    ¬ ∃ seed : FiniteSeed, IsStrictAdversarialIceNine seed A := by
  rintro ⟨seed, hstrict⟩
  exact no_nonvanishing_adversarial_iceNine A hA ⟨seed, isStrictAdversarialIceNine_to_general hstrict⟩

end IceNineLife
