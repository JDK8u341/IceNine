/-
  IceNineLife/DefectIceNine.lean

  允许局部永久缺陷与零密度稀疏缺陷（包含任意有限缺陷、一维裂纹/位错线等）时，
  单晶型对抗性 IceNine 的不存在性证明：
  1. 有限缺陷型（`IsFiniteDefectIceNine`）：目标轨迹只能在某个有限方框内非消亡，
     故不存在任何无限非消亡晶体、周期琼脂或准晶体目标；
  2. 零密度缺陷型（`IsZeroDensityDefectIceNine`）：目标轨迹的非消亡细胞集渐近密度必为 0，
     故不存在任何正下密度晶体或准晶体目标。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.Density

namespace IceNineLife

/-- 目标轨迹 `A` 中无限次存活的细胞集合（非消亡支撑集）。 -/
def NonVanishingCells (A : Trajectory) : Coord → Prop :=
  fun y => ∀ S : Nat, ∃ s : Nat, s ≥ S ∧ A s y = true

/-- 目标轨迹 `A` 在有限方框 `[-B, B]²` 之外处处最终消亡。 -/
def EventuallyDeadOutsideBox (B : Nat) (A : Trajectory) : Prop :=
  ∀ y : Coord, ¬ InBox B y → ∃ S : Nat, ∀ s : Nat, s ≥ S → A s y = false

/-- 目标轨迹 `A` 具有无限多个非消亡细胞（无法被任何有限方框包围；
    任何无限晶体、周期琼脂与准晶体均满足此条件）。 -/
def IsInfinitelyNonVanishing (A : Trajectory) : Prop :=
  ∀ B : Nat, ∃ y : Coord, ¬ InBox B y ∧ NonVanishingCells A y

/-- 有限缺陷型对抗性 IceNine：
    对任意匹配 `seed` 的初始格局 `c`，允许存在随 `c` 变化的有限缺陷区域 `[-K, K]²`，
    在该有限方框之外全部细胞逐点收敛到经 `(φ₁, φ₂, g, v)` 变换后的目标轨迹 `A`。 -/
def IsFiniteDefectIceNine (seed : FiniteSeed) (A : Trajectory) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∃ (φ₁ φ₂ : Nat) (g : D4) (v : Coord) (K : Nat),
      ∀ x : Coord, ¬ InBox K x →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve c (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v)

/-- 零密度缺陷型对抗性 IceNine：
    对任意匹配 `seed` 的初始格局 `c`，允许存在渐近密度为 0 的无穷缺陷集合 `E`
    （例如任意有限缺陷、稀疏孤立缺陷、有限条一维晶界/位错带等），
    在 `E` 之外全部细胞逐点收敛到经 `(φ₁, φ₂, g, v)` 变换后的目标轨迹 `A`。 -/
def IsZeroDensityDefectIceNine (seed : FiniteSeed) (A : Trajectory) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∃ (φ₁ φ₂ : Nat) (g : D4) (v : Coord) (E : Coord → Prop),
      HasZeroDensity E ∧
      ∀ x : Coord, ¬ E x →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve c (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v)

/-- 辅助坐标恒等式：`g(g⁻¹(y - v)) + v = y`。 -/
private theorem preimage_eq (g : D4) (v y : Coord) :
    coordAdd (g.apply (g.inv.apply (coordSub y v))) v = y := by
  rw [D4.apply_inv_right, coordAdd_sub_cancel]

/-- 辅助坐标恒等式：`g(g⁻¹(y - v) + d) + v = y + g(d)`。 -/
private theorem preimage_shift (g : D4) (v y d : Coord) :
    coordAdd (g.apply (coordAdd (g.inv.apply (coordSub y v)) d)) v =
      coordAdd y (g.apply d) := by
  rw [D4.apply_add, coordAdd_right_comm, preimage_eq]

/-- 辅助引理：`g⁻¹((y + d) - v) = g⁻¹(y - v) + g⁻¹(d)`。 -/
private theorem inv_sub_add (g : D4) (v y d : Coord) :
    g.inv.apply (coordSub (coordAdd y d) v) =
      coordAdd (g.inv.apply (coordSub y v)) (g.inv.apply d) := by
  have h : coordSub (coordAdd y d) v = coordAdd (coordSub y v) d := by
    rcases y with ⟨yx, yy⟩; rcases d with ⟨dx, dy⟩; rcases v with ⟨vx, vy⟩
    apply Prod.ext <;> dsimp only [coordAdd, coordSub] <;> omega
  rw [h, D4.apply_add]

/-- 局部水平周期引理：若 `y` 与 `y + (M, 0)` 的原像均避开 `tiledGrid R M` 的缺陷集 `E`，
    则目标轨迹 `A` 在 `y` 处最终满足 `A s (y + (M, 0)) = A s y`。 -/
private theorem local_periodic_x {A : Trajectory} {state : Coord → Bool} {R M : Nat}
    {φ₁ φ₂ : Nat} {g : D4} {v : Coord} {E : Coord → Prop}
    (hconv : ∀ x, ¬ E x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R M) (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v))
    {y : Coord}
    (hy1 : ¬ E (g.inv.apply (coordSub y v)))
    (hy2 : ¬ E (g.inv.apply (coordSub (coordAdd y ((M : Int), 0)) v))) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y ((M : Int), 0)) = A s y := by
  let x := g.inv.apply (coordSub y v)
  let x' := g.inv.apply (coordSub (coordAdd y ((M : Int), 0)) v)
  rcases hconv x hy1 with ⟨T₁, hT₁⟩
  rcases hconv x' hy2 with ⟨T₂, hT₂⟩
  refine ⟨T₁ + T₂ + φ₂, ?_⟩
  intro s hs
  let t := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 : evolve (tiledGrid state R M) (t + φ₁) x = A s y := by
    have h := hT₁ t ht1
    rw [hts, preimage_eq] at h
    exact h
  have h2 : evolve (tiledGrid state R M) (t + φ₁) x' = A s (coordAdd y ((M : Int), 0)) := by
    have h := hT₂ t ht2
    rw [hts, preimage_eq] at h
    exact h
  have hx'eq : x' = coordAdd x (g.inv.apply ((M : Int), 0)) := inv_sub_add g v y ((M : Int), 0)
  have hper : evolve (tiledGrid state R M) (t + φ₁) x' =
      evolve (tiledGrid state R M) (t + φ₁) x := by
    rw [hx'eq]
    exact tiledGrid_evolve_d4_shift_x state R M g.inv (t + φ₁) x
  rw [← h2, hper, h1]

/-- 局部垂直周期引理：若 `y` 与 `y + (0, M)` 的原像均避开 `tiledGrid R M` 的缺陷集 `E`，
    则目标轨迹 `A` 在 `y` 处最终满足 `A s (y + (0, M)) = A s y`。 -/
private theorem local_periodic_y {A : Trajectory} {state : Coord → Bool} {R M : Nat}
    {φ₁ φ₂ : Nat} {g : D4} {v : Coord} {E : Coord → Prop}
    (hconv : ∀ x, ¬ E x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R M) (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v))
    {y : Coord}
    (hy1 : ¬ E (g.inv.apply (coordSub y v)))
    (hy2 : ¬ E (g.inv.apply (coordSub (coordAdd y (0, (M : Int))) v))) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd y (0, (M : Int))) = A s y := by
  let x := g.inv.apply (coordSub y v)
  let x' := g.inv.apply (coordSub (coordAdd y (0, (M : Int))) v)
  rcases hconv x hy1 with ⟨T₁, hT₁⟩
  rcases hconv x' hy2 with ⟨T₂, hT₂⟩
  refine ⟨T₁ + T₂ + φ₂, ?_⟩
  intro s hs
  let t := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 : evolve (tiledGrid state R M) (t + φ₁) x = A s y := by
    have h := hT₁ t ht1
    rw [hts, preimage_eq] at h
    exact h
  have h2 : evolve (tiledGrid state R M) (t + φ₁) x' = A s (coordAdd y (0, (M : Int))) := by
    have h := hT₂ t ht2
    rw [hts, preimage_eq] at h
    exact h
  have hx'eq : x' = coordAdd x (g.inv.apply (0, (M : Int))) := inv_sub_add g v y (0, (M : Int))
  have hper : evolve (tiledGrid state R M) (t + φ₁) x' =
      evolve (tiledGrid state R M) (t + φ₁) x := by
    rw [hx'eq]
    exact tiledGrid_evolve_d4_shift_y state R M g.inv (t + φ₁) x
  rw [← h2, hper, h1]

/-- 局部水平单位步不变引理：合并 `M₁ = 2R + 1` 与 `M₂ = 2R + 2` 的局部周期性。 -/
private theorem local_unit_x {A : Trajectory} {state : Coord → Bool} {R : Nat}
    {φ₁₁ φ₂₁ φ₁₂ φ₂₂ : Nat} {g₁ g₂ : D4} {v₁ v₂ : Coord} {E₁ E₂ : Coord → Prop}
    (h1 : ∀ x, ¬ E₁ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 1)) (t + φ₁₁) x = A (t + φ₂₁) (coordAdd (g₁.apply x) v₁))
    (h2 : ∀ x, ¬ E₂ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 2)) (t + φ₁₂) x = A (t + φ₂₂) (coordAdd (g₂.apply x) v₂))
    {u : Coord}
    (ha1 : ¬ E₁ (g₁.inv.apply (coordSub (coordAdd u (1, 0)) v₁)))
    (ha2 : ¬ E₁ (g₁.inv.apply (coordSub (coordAdd (coordAdd u (1, 0)) (((2 * R + 1 : Nat) : Int), 0)) v₁)))
    (hb1 : ¬ E₂ (g₂.inv.apply (coordSub u v₂)))
    (hb2 : ¬ E₂ (g₂.inv.apply (coordSub (coordAdd u (((2 * R + 2 : Nat) : Int), 0)) v₂))) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd u (1, 0)) = A s u := by
  rcases local_periodic_x h1 ha1 ha2 with ⟨S₁, hS₁⟩
  rcases local_periodic_x h2 hb1 hb2 with ⟨S₂, hS₂⟩
  refine ⟨S₁ + S₂, ?_⟩
  intro s hs
  have hp1 := hS₁ s (by omega)
  have hp2 := hS₂ s (by omega)
  have heq : coordAdd (coordAdd u (1, 0)) (((2 * R + 1 : Nat) : Int), 0) =
      coordAdd u (((2 * R + 2 : Nat) : Int), 0) := by
    rcases u with ⟨ux, uy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at hp1
  rw [← hp1, hp2]

/-- 局部垂直单位步不变引理：合并 `M₁ = 2R + 1` 与 `M₂ = 2R + 2` 的局部周期性。 -/
private theorem local_unit_y {A : Trajectory} {state : Coord → Bool} {R : Nat}
    {φ₁₁ φ₂₁ φ₁₂ φ₂₂ : Nat} {g₁ g₂ : D4} {v₁ v₂ : Coord} {E₁ E₂ : Coord → Prop}
    (h1 : ∀ x, ¬ E₁ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 1)) (t + φ₁₁) x = A (t + φ₂₁) (coordAdd (g₁.apply x) v₁))
    (h2 : ∀ x, ¬ E₂ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 2)) (t + φ₁₂) x = A (t + φ₂₂) (coordAdd (g₂.apply x) v₂))
    {u : Coord}
    (ha1 : ¬ E₁ (g₁.inv.apply (coordSub (coordAdd u (0, 1)) v₁)))
    (ha2 : ¬ E₁ (g₁.inv.apply (coordSub (coordAdd (coordAdd u (0, 1)) (0, ((2 * R + 1 : Nat) : Int))) v₁)))
    (hb1 : ¬ E₂ (g₂.inv.apply (coordSub u v₂)))
    (hb2 : ¬ E₂ (g₂.inv.apply (coordSub (coordAdd u (0, ((2 * R + 2 : Nat) : Int))) v₂))) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s (coordAdd u (0, 1)) = A s u := by
  rcases local_periodic_y h1 ha1 ha2 with ⟨S₁, hS₁⟩
  rcases local_periodic_y h2 hb1 hb2 with ⟨S₂, hS₂⟩
  refine ⟨S₁ + S₂, ?_⟩
  intro s hs
  have hp1 := hS₁ s (by omega)
  have hp2 := hS₂ s (by omega)
  have heq : coordAdd (coordAdd u (0, 1)) (0, ((2 * R + 1 : Nat) : Int)) =
      coordAdd u (0, ((2 * R + 2 : Nat) : Int)) := by
    rcases u with ⟨ux, uy⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at hp1
  rw [← hp1, hp2]

/-- 判定坐标 `y` 附近的 3×3 生成树是否全部避开三个演化背景的缺陷集拉回 `F₀, F₁, F₂`。 -/
private def IsCleanTriple (F₀ F₁ F₂ : Coord → Prop) (M₁ M₂ : Nat) (y : Coord) : Prop :=
  (∀ δ : Coord, InBox 1 δ → ¬ F₀ (coordAdd y δ)) ∧
  (∀ δ : Coord, InBox 1 δ →
    ¬ F₁ (coordAdd y δ) ∧
    ¬ F₁ (coordAdd (coordAdd y δ) ((M₁ : Int), 0)) ∧
    ¬ F₁ (coordAdd (coordAdd y δ) (0, (M₁ : Int)))) ∧
  (∀ δ : Coord, InBox 1 δ →
    ¬ F₂ (coordAdd y δ) ∧
    ¬ F₂ (coordAdd (coordAdd y δ) ((M₂ : Int), 0)) ∧
    ¬ F₂ (coordAdd (coordAdd y δ) (0, (M₂ : Int))))

/-- 辅助坐标算术：合并两次偏移。 -/
private theorem coordAdd_pair (y a b : Coord) :
    coordAdd (coordAdd y a) b = coordAdd y (a.1 + b.1, a.2 + b.2) := by
  rcases y with ⟨yx, yy⟩; rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  apply Prod.ext <;> dsimp only [coordAdd] <;> omega

/-- **统一局部消亡主引理**：
    只要坐标 `y` 满足 `IsCleanTriple`（其 3×3 邻域及其 `M₁, M₂` 移位避开三个背景的缺陷集），
    则 `A` 在 `y` 处必然最终永久死亡！ -/
private theorem local_dead_of_clean_triple {A : Trajectory} {state : Coord → Bool} {R : Nat}
    {φ₁₀ φ₂₀ φ₁₁ φ₂₁ φ₁₂ φ₂₂ : Nat} {g₀ g₁ g₂ : D4} {v₀ v₁ v₂ : Coord}
    {E₀ E₁ E₂ : Coord → Prop}
    (h0 : ∀ x, ¬ E₀ x → ∃ T, ∀ t ≥ T,
      evolve state (t + φ₁₀) x = A (t + φ₂₀) (coordAdd (g₀.apply x) v₀))
    (h1 : ∀ x, ¬ E₁ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 1)) (t + φ₁₁) x = A (t + φ₂₁) (coordAdd (g₁.apply x) v₁))
    (h2 : ∀ x, ¬ E₂ x → ∃ T, ∀ t ≥ T,
      evolve (tiledGrid state R (2 * R + 2)) (t + φ₁₂) x = A (t + φ₂₂) (coordAdd (g₂.apply x) v₂))
    {y : Coord}
    (hclean : IsCleanTriple
      (fun z => E₀ (g₀.inv.apply (coordSub z v₀)))
      (fun z => E₁ (g₁.inv.apply (coordSub z v₁)))
      (fun z => E₂ (g₂.inv.apply (coordSub z v₂)))
      (2 * R + 1) (2 * R + 2) y) :
    ∃ S : Nat, ∀ s : Nat, s ≥ S → A s y = false := by
  rcases hclean with ⟨hF0, hF1, hF2⟩
  -- 1. 构造 3×3 网格生成树的 8 条边（2 条垂直边 + 6 条水平边）
  have edge_x : ∀ (dx dy : Int), -1 ≤ dx → dx ≤ 0 → -1 ≤ dy → dy ≤ 1 →
      ∃ S, ∀ s ≥ S, A s (coordAdd y (dx + 1, dy)) = A s (coordAdd y (dx, dy)) := by
    intro dx dy hdx1 hdx2 hdy1 hdy2
    have hbox_u : InBox 1 (dx, dy) := ⟨by omega, by omega, by omega, by omega⟩
    have hbox_u1 : InBox 1 (dx + 1, dy) := ⟨by omega, by omega, by omega, by omega⟩
    have ha1 := (hF1 (dx + 1, dy) hbox_u1).1
    have ha2 := (hF1 (dx + 1, dy) hbox_u1).2.1
    have hb1 := (hF2 (dx, dy) hbox_u).1
    have hb2 := (hF2 (dx, dy) hbox_u).2.1
    have hstep : coordAdd (coordAdd y (dx, dy)) (1, 0) = coordAdd y (dx + 1, dy) := by
      rcases y with ⟨yx, yy⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [← hstep] at ha1 ha2
    rcases local_unit_x h1 h2 ha1 ha2 hb1 hb2 with ⟨S, hS⟩
    refine ⟨S, fun s hs => ?_⟩
    have := hS s hs
    rwa [hstep] at this
  have edge_y : ∀ (dy : Int), -1 ≤ dy → dy ≤ 0 →
      ∃ S, ∀ s ≥ S, A s (coordAdd y (0, dy + 1)) = A s (coordAdd y (0, dy)) := by
    intro dy hdy1 hdy2
    have hbox_u : InBox 1 (0, dy) := ⟨by omega, by omega, by omega, by omega⟩
    have hbox_u1 : InBox 1 (0, dy + 1) := ⟨by omega, by omega, by omega, by omega⟩
    have ha1 := (hF1 (0, dy + 1) hbox_u1).1
    have ha2 := (hF1 (0, dy + 1) hbox_u1).2.2
    have hb1 := (hF2 (0, dy) hbox_u).1
    have hb2 := (hF2 (0, dy) hbox_u).2.2
    have hstep : coordAdd (coordAdd y (0, dy)) (0, 1) = coordAdd y (0, dy + 1) := by
      rcases y with ⟨yx, yy⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [← hstep] at ha1 ha2
    rcases local_unit_y h1 h2 ha1 ha2 hb1 hb2 with ⟨S, hS⟩
    refine ⟨S, fun s hs => ?_⟩
    have := hS s hs
    rwa [hstep] at this
  -- 提取 8 条边的阈值
  rcases edge_y (-1) (by omega) (by omega) with ⟨Sv1, hSv1⟩
  rcases edge_y 0    (by omega) (by omega) with ⟨Sv2, hSv2⟩
  rcases edge_x (-1) (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Sh1, hSh1⟩
  rcases edge_x 0    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Sh2, hSh2⟩
  rcases edge_x (-1) 0    (by omega) (by omega) (by omega) (by omega) with ⟨Sh3, hSh3⟩
  rcases edge_x 0    0    (by omega) (by omega) (by omega) (by omega) with ⟨Sh4, hSh4⟩
  rcases edge_x (-1) 1    (by omega) (by omega) (by omega) (by omega) with ⟨Sh5, hSh5⟩
  rcases edge_x 0    1    (by omega) (by omega) (by omega) (by omega) with ⟨Sh6, hSh6⟩
  let Su := Sv1 + Sv2 + Sh1 + Sh2 + Sh3 + Sh4 + Sh5 + Sh6
  have hSu : ∀ s ≥ Su, ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      A s (coordAdd y (dx, dy)) = A s y := by
    intro s hs dx dy hx1 hx2 hy1 hy2
    have e_v1 : A s (coordAdd y (0, 0)) = A s (coordAdd y (0, -1)) := by
      simpa using hSv1 s (by omega)
    have e_v2 : A s (coordAdd y (0, 1)) = A s (coordAdd y (0, 0)) := by
      simpa using hSv2 s (by omega)
    have e_h1 : A s (coordAdd y (0, -1)) = A s (coordAdd y (-1, -1)) := by
      simpa using hSh1 s (by omega)
    have e_h2 : A s (coordAdd y (1, -1)) = A s (coordAdd y (0, -1)) := by
      simpa using hSh2 s (by omega)
    have e_h3 : A s (coordAdd y (0, 0)) = A s (coordAdd y (-1, 0)) := by
      simpa using hSh3 s (by omega)
    have e_h4 : A s (coordAdd y (1, 0)) = A s (coordAdd y (0, 0)) := by
      simpa using hSh4 s (by omega)
    have e_h5 : A s (coordAdd y (0, 1)) = A s (coordAdd y (-1, 1)) := by
      simpa using hSh5 s (by omega)
    have e_h6 : A s (coordAdd y (1, 1)) = A s (coordAdd y (0, 1)) := by
      simpa using hSh6 s (by omega)
    rw [coordAdd_zero] at e_v1 e_v2 e_h3 e_h4
    have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
    · rw [← e_h1, ← e_v1]
    · rw [← e_h3]
    · rw [← e_h5, e_v2]
    · rw [← e_v1]
    · rw [coordAdd_zero]
    · exact e_v2
    · rw [e_h2, ← e_v1]
    · exact e_h4
    · rw [e_h6, e_v2]
  -- 2. 在 `seed.state` 的对应点 `x = g₀⁻¹(y - v₀)` 处应用 B3/S23 一致邻域必灭引理
  let x : Coord := g₀.inv.apply (coordSub y v₀)
  have hconv_d : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      ∃ T, ∀ t ≥ T, evolve state (t + φ₁₀) (coordAdd x (dx, dy)) =
        A (t + φ₂₀) (coordAdd y (g₀.apply (dx, dy))) := by
    intro dx dy hx1 hx2 hy1 hy2
    have hbox := D4.apply_unit_box g₀ dx dy hx1 hx2 hy1 hy2
    have hnotE : ¬ E₀ (coordAdd x (dx, dy)) := by
      have hclean_d := hF0 (g₀.apply (dx, dy)) ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
      have heq : g₀.inv.apply (coordSub (coordAdd y (g₀.apply (dx, dy))) v₀) =
          coordAdd x (dx, dy) := by
        dsimp only [x]
        rw [inv_sub_add, D4.apply_inv_left]
      dsimp only at hclean_d
      rwa [heq] at hclean_d
    rcases h0 (coordAdd x (dx, dy)) hnotE with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have h := hT t ht
    have hcoord : coordAdd (g₀.apply (coordAdd x (dx, dy))) v₀ =
        coordAdd y (g₀.apply (dx, dy)) := by
      dsimp only [x]
      exact preimage_shift g₀ v₀ y (dx, dy)
    rwa [hcoord] at h
  rcases hconv_d (-1) (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Tnn, hnn⟩
  rcases hconv_d (-1) 0    (by omega) (by omega) (by omega) (by omega) with ⟨Tn0, hn0⟩
  rcases hconv_d (-1) 1    (by omega) (by omega) (by omega) (by omega) with ⟨Tnp, hnp⟩
  rcases hconv_d 0    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨T0n, h0n⟩
  rcases hconv_d 0    0    (by omega) (by omega) (by omega) (by omega) with ⟨T00, h00⟩
  rcases hconv_d 0    1    (by omega) (by omega) (by omega) (by omega) with ⟨T0p, h0p⟩
  rcases hconv_d 1    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Tpn, hpn⟩
  rcases hconv_d 1    0    (by omega) (by omega) (by omega) (by omega) with ⟨Tp0, hp0⟩
  rcases hconv_d 1    1    (by omega) (by omega) (by omega) (by omega) with ⟨Tpp, hpp⟩
  let T := Su + Tnn + Tn0 + Tnp + T0n + T00 + T0p + Tpn + Tp0 + Tpp
  refine ⟨T + φ₂₀ + 1, ?_⟩
  intro s hs
  let t : Nat := s - φ₂₀ - 1
  have htT : t ≥ T := by omega
  have htSu : t + φ₂₀ ≥ Su := by omega
  have hts : (t + 1) + φ₂₀ = s := by omega
  have hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      evolve state (t + φ₁₀) (coordAdd x (dx, dy)) = A (t + φ₂₀) y := by
    intro dx dy hx1 hx2 hy1 hy2
    have hstep1 : evolve state (t + φ₁₀) (coordAdd x (dx, dy)) =
        A (t + φ₂₀) (coordAdd y (g₀.apply (dx, dy))) := by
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
    rw [hstep1]
    have hbox := D4.apply_unit_box g₀ dx dy hx1 hx2 hy1 hy2
    exact hSu (t + φ₂₀) htSu (g₀.apply (dx, dy)).1 (g₀.apply (dx, dy)).2
      hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  have hstep_dead : step (evolve state (t + φ₁₀)) x = false :=
    step_uniform_neighborhood (evolve state (t + φ₁₀)) x (A (t + φ₂₀) y) hunif
  have hnext : evolve state ((t + 1) + φ₁₀) x = A s y := by
    have h := h00 (t + 1) (by omega)
    have hg0 : g₀.apply (0, 0) = (0, 0) := by cases g₀ <;> rfl
    rw [coordAdd_zero, hg0, coordAdd_zero, hts] at h
    exact h
  have htime : (t + 1) + φ₁₀ = (t + φ₁₀) + 1 := by omega
  rw [htime] at hnext
  change step (evolve state (t + φ₁₀)) x = A s y at hnext
  rw [← hnext, hstep_dead]

/-- 若 `g⁻¹(z - v) ∈ [-K, K]²`，则 `z ∈ [-(K + |v|), K + |v|]²`。 -/
private theorem inBox_of_preimage_inBox (g : D4) (v z : Coord) (K : Nat)
    (h : InBox K (g.inv.apply (coordSub z v))) :
    InBox (K + max v.1.natAbs v.2.natAbs) z := by
  have heq : z = coordAdd (g.apply (g.inv.apply (coordSub z v))) v := (preimage_eq g v z).symm
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  have hrot : InBox K (g.apply (g.inv.apply (coordSub z v))) := by
    cases g <;> simp only [D4.apply, InBox] at * <;> refine ⟨by omega, by omega, by omega, by omega⟩
  rcases hrot with ⟨rx1, rx2, ry1, ry2⟩
  rw [heq]
  simp only [InBox, coordAdd]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **定理 1（有限缺陷型对抗性 IceNine 必然在某个有限方框外全部消亡）**：
    即便允许每个外部背景产生任意有限个永久缺陷，目标轨迹 `A` 在某个有限方框 `[-B, B]²`
    之外仍必然处处最终归零。 -/
theorem finiteDefect_iceNine_eventually_dead_outside_box {seed : FiniteSeed} {A : Trajectory}
    (hice : IsFiniteDefectIceNine seed A) :
    ∃ B : Nat, EventuallyDeadOutsideBox B A := by
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  let M₁ := 2 * R + 1
  let M₂ := 2 * R + 2
  rcases hice seed.state (fun _ _ => rfl) with ⟨φ₁₀, φ₂₀, g₀, v₀, K₀, h0⟩
  rcases hice (tiledGrid seed.state R M₁) (tiledGrid_matches_seed seed R M₁ hbound (by omega))
    with ⟨φ₁₁, φ₂₁, g₁, v₁, K₁, h1⟩
  rcases hice (tiledGrid seed.state R M₂) (tiledGrid_matches_seed seed R M₂ hbound (by omega))
    with ⟨φ₁₂, φ₂₂, g₂, v₂, K₂, h2⟩
  let B₀ := K₀ + max v₀.1.natAbs v₀.2.natAbs
  let B₁ := K₁ + max v₁.1.natAbs v₁.2.natAbs
  let B₂ := K₂ + max v₂.1.natAbs v₂.2.natAbs
  let B := B₀ + B₁ + B₂ + M₂ + 2
  refine ⟨B, ?_⟩
  intro y hy
  have notInBox_of_far : ∀ z : Coord, ∀ B' : Nat, B' ≤ B₀ + B₁ + B₂ →
      InBox (M₂ + 1) (coordSub z y) → ¬ InBox B' z := by
    intro z B' hB' hdiff hzin
    apply hy
    rcases hdiff with ⟨dx1, dx2, dy1, dy2⟩
    rcases hzin with ⟨zx1, zx2, zy1, zy2⟩
    simp only [coordSub] at dx1 dx2 dy1 dy2
    simp only [InBox, B]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hclean : IsCleanTriple
      (fun z => InBox K₀ (g₀.inv.apply (coordSub z v₀)))
      (fun z => InBox K₁ (g₁.inv.apply (coordSub z v₁)))
      (fun z => InBox K₂ (g₂.inv.apply (coordSub z v₂)))
      M₁ M₂ y := by
    refine ⟨?_, ?_, ?_⟩
    · intro δ hδ hin
      have hz := inBox_of_preimage_inBox g₀ v₀ (coordAdd y δ) K₀ hin
      exact notInBox_of_far (coordAdd y δ) B₀ (by omega) (by
        rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
    · intro δ hδ
      refine ⟨?_, ?_, ?_⟩
      · intro hin
        have hz := inBox_of_preimage_inBox g₁ v₁ (coordAdd y δ) K₁ hin
        exact notInBox_of_far (coordAdd y δ) B₁ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
      · intro hin
        have hz := inBox_of_preimage_inBox g₁ v₁ (coordAdd (coordAdd y δ) ((M₁ : Int), 0)) K₁ hin
        exact notInBox_of_far (coordAdd (coordAdd y δ) ((M₁ : Int), 0)) B₁ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd, M₁, M₂]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
      · intro hin
        have hz := inBox_of_preimage_inBox g₁ v₁ (coordAdd (coordAdd y δ) (0, (M₁ : Int))) K₁ hin
        exact notInBox_of_far (coordAdd (coordAdd y δ) (0, (M₁ : Int))) B₁ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd, M₁, M₂]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
    · intro δ hδ
      refine ⟨?_, ?_, ?_⟩
      · intro hin
        have hz := inBox_of_preimage_inBox g₂ v₂ (coordAdd y δ) K₂ hin
        exact notInBox_of_far (coordAdd y δ) B₂ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
      · intro hin
        have hz := inBox_of_preimage_inBox g₂ v₂ (coordAdd (coordAdd y δ) ((M₂ : Int), 0)) K₂ hin
        exact notInBox_of_far (coordAdd (coordAdd y δ) ((M₂ : Int), 0)) B₂ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd, M₂]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
      · intro hin
        have hz := inBox_of_preimage_inBox g₂ v₂ (coordAdd (coordAdd y δ) (0, (M₂ : Int))) K₂ hin
        exact notInBox_of_far (coordAdd (coordAdd y δ) (0, (M₂ : Int))) B₂ (by omega) (by
          rcases hδ with ⟨a, b, c, d⟩; simp only [InBox, coordSub, coordAdd, M₂]; refine ⟨by omega, by omega, by omega, by omega⟩) hz
  exact local_dead_of_clean_triple h0 h1 h2 hclean

/-- **推论（任何无限非消亡晶体/琼脂/准晶体均不存在有限缺陷型对抗性 IceNine）**。 -/
theorem no_infinitelyNonVanishing_finiteDefect_iceNine (A : Trajectory)
    (hinf : IsInfinitelyNonVanishing A) :
    ¬ ∃ seed : FiniteSeed, IsFiniteDefectIceNine seed A := by
  rintro ⟨seed, hice⟩
  rcases finiteDefect_iceNine_eventually_dead_outside_box hice with ⟨B, hdead⟩
  rcases hinf B with ⟨y, hy_out, hy_live⟩
  rcases hdead y hy_out with ⟨S, hS⟩
  rcases hy_live S with ⟨s, hs, htrue⟩
  rw [hS s hs] at htrue
  cases htrue

/-- **定理 2（零密度缺陷型对抗性 IceNine 迫使目标轨迹非消亡细胞集渐近密度为 0）**：
    即便允许每个外部背景产生渐近密度为 0 的无穷缺陷集合（含任意稀疏缺陷与一维裂纹位错），
    目标轨迹 `A` 中无限次存活的细胞集合密度也必然为 0。 -/
theorem zeroDensityDefect_iceNine_forces_zeroDensity_target {seed : FiniteSeed} {A : Trajectory}
    (hice : IsZeroDensityDefectIceNine seed A) :
    HasZeroDensity (NonVanishingCells A) := by
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  let M₁ := 2 * R + 1
  let M₂ := 2 * R + 2
  rcases hice seed.state (fun _ _ => rfl) with ⟨φ₁₀, φ₂₀, g₀, v₀, E₀, hE₀, h0⟩
  rcases hice (tiledGrid seed.state R M₁) (tiledGrid_matches_seed seed R M₁ hbound (by omega))
    with ⟨φ₁₁, φ₂₁, g₁, v₁, E₁, hE₁, h1⟩
  rcases hice (tiledGrid seed.state R M₂) (tiledGrid_matches_seed seed R M₂ hbound (by omega))
    with ⟨φ₁₂, φ₂₂, g₂, v₂, E₂, hE₂, h2⟩
  let F₀ : Coord → Prop := fun z => E₀ (g₀.inv.apply (coordSub z v₀))
  let F₁ : Coord → Prop := fun z => E₁ (g₁.inv.apply (coordSub z v₁))
  let F₂ : Coord → Prop := fun z => E₂ (g₂.inv.apply (coordSub z v₂))
  have hF0 : HasZeroDensity F₀ := hasZeroDensity_affine_preimage g₀ v₀ hE₀
  have hF1 : HasZeroDensity F₁ := hasZeroDensity_affine_preimage g₁ v₁ hE₁
  have hF2 : HasZeroDensity F₂ := hasZeroDensity_affine_preimage g₂ v₂ hE₂
  let BadF1 : Coord → Prop := fun z =>
    F₁ z ∨ F₁ (coordAdd z ((M₁ : Int), 0)) ∨ F₁ (coordAdd z (0, (M₁ : Int)))
  let BadF2 : Coord → Prop := fun z =>
    F₂ z ∨ F₂ (coordAdd z ((M₂ : Int), 0)) ∨ F₂ (coordAdd z (0, (M₂ : Int)))
  have hBadF1 : HasZeroDensity BadF1 :=
    hasZeroDensity_union hF1 (hasZeroDensity_union (hasZeroDensity_translate ((M₁ : Int), 0) hF1)
      (hasZeroDensity_translate (0, (M₁ : Int)) hF1))
  have hBadF2 : HasZeroDensity BadF2 :=
    hasZeroDensity_union hF2 (hasZeroDensity_union (hasZeroDensity_translate ((M₂ : Int), 0) hF2)
      (hasZeroDensity_translate (0, (M₂ : Int)) hF2))
  let BadAtom : Coord → Prop := fun z => F₀ z ∨ BadF1 z ∨ BadF2 z
  have hBadAtom : HasZeroDensity BadAtom :=
    hasZeroDensity_union hF0 (hasZeroDensity_union hBadF1 hBadF2)
  let BadY : Coord → Prop := fun y => ∃ δ ∈ boxCoords 1, BadAtom (coordAdd y δ)
  have hBadY : HasZeroDensity BadY := hasZeroDensity_finTranslateUnion hBadAtom (boxCoords 1)
  apply hasZeroDensity_mono _ hBadY
  intro y hy_live
  by_cases hbad : BadY y
  · exact hbad
  · exfalso
    have hclean : IsCleanTriple F₀ F₁ F₂ M₁ M₂ y := by
      refine ⟨?_, ?_, ?_⟩
      · intro δ hδ hF
        exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inl hF⟩
      · intro δ hδ
        refine ⟨?_, ?_, ?_⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inl (Or.inl hF))⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inl (Or.inr (Or.inl hF)))⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inl (Or.inr (Or.inr hF)))⟩
      · intro δ hδ
        refine ⟨?_, ?_, ?_⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inr (Or.inl hF))⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inr (Or.inr (Or.inl hF)))⟩
        · intro hF; exact hbad ⟨δ, (mem_boxCoords_iff 1 δ).mpr hδ, Or.inr (Or.inr (Or.inr (Or.inr hF)))⟩
    rcases local_dead_of_clean_triple h0 h1 h2 hclean with ⟨S, hS⟩
    rcases hy_live S with ⟨s, hs, htrue⟩
    rw [hS s hs] at htrue
    cases htrue

/-- **推论（任何正下密度晶体、琼脂或准晶体均不存在零密度缺陷型对抗性 IceNine）**。 -/
theorem no_positiveDensity_zeroDensityDefect_iceNine (A : Trajectory)
    (hpos : HasPositiveLowerDensity (NonVanishingCells A)) :
    ¬ ∃ seed : FiniteSeed, IsZeroDensityDefectIceNine seed A := by
  rintro ⟨seed, hice⟩
  exact not_hasZeroDensity_of_positiveLowerDensity hpos
    (zeroDensityDefect_iceNine_forces_zeroDensity_target hice)

end IceNineLife
