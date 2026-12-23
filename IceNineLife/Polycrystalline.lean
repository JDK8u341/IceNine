/-
  IceNineLife/Polycrystalline.lean

  多晶畴（允许无穷多个不同旋转/平移/相位偏移的晶畴）与永久性晶界、错位和缺陷的形式化分析：
  1. 定量晶粒半径上界定理（`quasicrystal_tiling_grain_radius_bound`）：
     即便允许正密度 Voronoi 晶界网，在周期平铺 `tiledGrid R M` 上，
     任何无缺陷单晶块的半径都不可能达到 `M + L`（其中 `L` 是准晶体在移位 `(M, 0)` 下的失配半径）；
  2. 严格非周期准晶体不存在零密度晶界多晶 IceNine（`no_quasicrystal_polycrystalline_iceNine`）；
  3. 任意非空空间周期晶体/琼脂不存在零密度晶界多晶 IceNine（`no_nonempty_spatialPeriodic_polycrystalline_iceNine`）；
  4. 即使放宽到允许正密度晶界的 Voronoi 多晶泡沫（只要保留正下密度非消亡晶格细胞），
     依然与对抗性黑洞模式严格互斥（`blackHole_and_positiveDensityCrystal_mutually_exclusive`）。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.Density
import IceNineLife.DefectIceNine
import IceNineLife.BlackHoleSuperstable

namespace IceNineLife

/-- 多晶畴分解：将 ℤ² 划分为由任意指标集 `ι`（可为无穷集！）标记的晶畴，
    每个晶畴 `i : ι` 拥有各自独立的时间偏移 `(phi1 i, phi2 i)`、D₄ 取向 `sym i` 与平移/错位 `shift i`。 -/
structure PolycrystallineDecomposition (ι : Type) where
  grain : Coord → ι
  phi1  : ι → Nat
  phi2  : ι → Nat
  sym   : ι → D4
  shift : ι → Coord

/-- 晶界点：坐标 `x` 与其四个正交邻居之一属于不同的晶畴。 -/
def IsGrainBoundary {ι : Type} (grain : Coord → ι) (x : Coord) : Prop :=
  grain (coordAdd x (1, 0)) ≠ grain x ∨
  grain (coordAdd x (-1, 0)) ≠ grain x ∨
  grain (coordAdd x (0, 1)) ≠ grain x ∨
  grain (coordAdd x (0, -1)) ≠ grain x

/-- 零密度晶界与缺陷的多晶型对抗性 IceNine：
    对任意匹配 `seed` 的格局 `c`，允许分解为任意多（甚至无穷多）晶畴与内部缺陷 `E`，
    只要缺陷与晶界并集 `E ∪ IsGrainBoundary D.grain` 具有渐近密度 0，
    且每个非缺陷点收敛到其所属晶畴对应的目标轨迹 `A` 拷贝。 -/
def IsZeroDensityPolycrystallineIceNine (seed : FiniteSeed) (A : Trajectory) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∃ (ι : Type) (D : PolycrystallineDecomposition ι) (E : Coord → Prop),
      HasZeroDensity (fun x => E x ∨ IsGrainBoundary D.grain x) ∧
      ∀ x : Coord, ¬ E x →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve c (t + D.phi1 (D.grain x)) x =
            A (t + D.phi2 (D.grain x))
              (coordAdd ((D.sym (D.grain x)).apply x) (D.shift (D.grain x)))

/-- 连通性引理（水平步进）：若 `x₀ + [-K, K]²` 内无晶界，则水平方向上所有点与 `x₀` 属于同一晶畴。 -/
private theorem clean_box_same_grain_x {ι : Type} {grain : Coord → ι} {x₀ : Coord} {K : Nat}
    (hclean : ∀ δ : Coord, InBox K δ → ¬ IsGrainBoundary grain (coordAdd x₀ δ)) :
    ∀ n : Nat, n ≤ K →
      grain (coordAdd x₀ ((n : Int), 0)) = grain x₀ ∧
      grain (coordAdd x₀ (-(n : Int), 0)) = grain x₀ := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [coordAdd_zero]
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hpos, hneg⟩
    constructor
    · have hnb := hclean ((m : Int), 0) ⟨by omega, by omega, by omega, by omega⟩
      have hstep : grain (coordAdd (coordAdd x₀ ((m : Int), 0)) (1, 0)) =
          grain (coordAdd x₀ ((m : Int), 0)) := by
        exact Classical.byContradiction (fun hne => hnb (Or.inl hne))
      have heq : coordAdd (coordAdd x₀ ((m : Int), 0)) (1, 0) =
          coordAdd x₀ (((m + 1 : Nat) : Int), 0) := by
        rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at hstep
      rw [hstep, hpos]
    · have hnb := hclean (-(m : Int), 0) ⟨by omega, by omega, by omega, by omega⟩
      have hstep : grain (coordAdd (coordAdd x₀ (-(m : Int), 0)) (-1, 0)) =
          grain (coordAdd x₀ (-(m : Int), 0)) := by
        exact Classical.byContradiction (fun hne => hnb (Or.inr (Or.inl hne)))
      have heq : coordAdd (coordAdd x₀ (-(m : Int), 0)) (-1, 0) =
          coordAdd x₀ (-((m + 1 : Nat) : Int), 0) := by
        rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at hstep
      rw [hstep, hneg]

/-- 连通性引理（垂直步进）：从 `(dx, 0)` 沿垂直方向步进不跨越晶界。 -/
private theorem clean_box_same_grain_y {ι : Type} {grain : Coord → ι} {x₀ : Coord} {K : Nat}
    (hclean : ∀ δ : Coord, InBox K δ → ¬ IsGrainBoundary grain (coordAdd x₀ δ))
    (dx : Int) (hdx1 : -(K : Int) ≤ dx) (hdx2 : dx ≤ (K : Int)) :
    ∀ n : Nat, n ≤ K →
      grain (coordAdd x₀ (dx, (n : Int))) = grain (coordAdd x₀ (dx, 0)) ∧
      grain (coordAdd x₀ (dx, -(n : Int))) = grain (coordAdd x₀ (dx, 0)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hpos, hneg⟩
    constructor
    · have hnb := hclean (dx, (m : Int)) ⟨hdx1, hdx2, by omega, by omega⟩
      have hstep : grain (coordAdd (coordAdd x₀ (dx, (m : Int))) (0, 1)) =
          grain (coordAdd x₀ (dx, (m : Int))) := by
        exact Classical.byContradiction (fun hne => hnb (Or.inr (Or.inr (Or.inl hne))))
      have heq : coordAdd (coordAdd x₀ (dx, (m : Int))) (0, 1) =
          coordAdd x₀ (dx, ((m + 1 : Nat) : Int)) := by
        rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at hstep
      rw [hstep, hpos]
    · have hnb := hclean (dx, -(m : Int)) ⟨hdx1, hdx2, by omega, by omega⟩
      have hstep : grain (coordAdd (coordAdd x₀ (dx, -(m : Int))) (0, -1)) =
          grain (coordAdd x₀ (dx, -(m : Int))) := by
        exact Classical.byContradiction (fun hne => hnb (Or.inr (Or.inr (Or.inr hne))))
      have heq : coordAdd (coordAdd x₀ (dx, -(m : Int))) (0, -1) =
          coordAdd x₀ (dx, -((m + 1 : Nat) : Int)) := by
        rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at hstep
      rw [hstep, hneg]

/-- **单晶块连通性引理**：若正方形 `x₀ + [-K, K]²` 内无晶界点，
    则该正方形内全部格点必然属于同一个晶畴 `grain x₀`。 -/
theorem clean_box_single_grain {ι : Type} {grain : Coord → ι} {x₀ : Coord} {K : Nat}
    (hclean : ∀ δ : Coord, InBox K δ → ¬ IsGrainBoundary grain (coordAdd x₀ δ)) :
    ∀ δ : Coord, InBox K δ → grain (coordAdd x₀ δ) = grain x₀ := by
  intro δ hδ
  rcases δ with ⟨dx, dy⟩
  rcases hδ with ⟨hx1, hx2, hy1, hy2⟩
  have hgx : grain (coordAdd x₀ (dx, 0)) = grain x₀ := by
    by_cases hnonneg : 0 ≤ dx
    · have h := (clean_box_same_grain_x hclean dx.toNat (by omega)).1
      have heq : (dx.toNat : Int) = dx := by omega
      rwa [heq] at h
    · have h := (clean_box_same_grain_x hclean (-dx).toNat (by omega)).2
      have heq : -((-dx).toNat : Int) = dx := by omega
      rwa [heq] at h
  have hgy : grain (coordAdd x₀ (dx, dy)) = grain (coordAdd x₀ (dx, 0)) := by
    by_cases hnonneg : 0 ≤ dy
    · have h := (clean_box_same_grain_y hclean dx hx1 hx2 dy.toNat (by omega)).1
      have heq : (dy.toNat : Int) = dy := by omega
      rwa [heq] at h
    · have h := (clean_box_same_grain_y hclean dx hx1 hx2 (-dy).toNat (by omega)).2
      have heq : -((-dy).toNat : Int) = dy := by omega
      rwa [heq] at h
  rw [hgy, hgx]

/-- 一致失配移位：移位向量 `u` 在轨迹 `A` 中以半径 `L` 一致失配，
    即每个 `(2L+1) × (2L+1)` 方框内均存在坐标使 `A s (z + u) ≠ A s z` 无限次发生。 -/
def UniformlyDisagreed (A : Trajectory) (u : Coord) (L : Nat) : Prop :=
  ∀ y : Coord, ∃ δ : Coord, InBox L δ ∧
    ∀ S : Nat, ∃ s : Nat, s ≥ S ∧ A s (coordAdd (coordAdd y δ) u) ≠ A s (coordAdd y δ)

/-- 严格非周期准晶体（数学晶体学标准定义：平移闭包的自由非周期性）：
    每个非零移位向量 `u ≠ (0, 0)` 均存在有限一致失配半径 `L`
    （涵盖 Sturmian / Fibonacci、Penrose、Ammann-Beenker 及所有 Cut-and-Project 准晶体）。 -/
def IsStrictlyAperiodicQuasicrystal (A : Trajectory) : Prop :=
  ∀ u : Coord, u ≠ (0, 0) → ∃ L : Nat, UniformlyDisagreed A u L

/-- 辅助引理：D₄ 保持任意半径 `L` 的闭正方形 `InBox L`。 -/
private theorem d4_preserves_inBox (g : D4) (L : Nat) (p : Coord) (hp : InBox L p) :
    InBox L (g.apply p) := by
  rcases p with ⟨px, py⟩
  rcases hp with ⟨h1, h2, h3, h4⟩
  cases g <;> simp only [D4.apply, InBox] <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- **定量晶粒半径上界定理（甚至适用于正密度 Voronoi 多晶泡沫！）**：
    在周期平铺 `tiledGrid state R M` 上，如果目标轨迹 `A` 在移位 `(M, 0)` 下具有一致失配半径 `L`，
    则 `tiledGrid state R M` 的演化中**不可能存在任何半径达到 `M + L` 的无缺陷单晶块**！ -/
theorem quasicrystal_tiling_grain_radius_bound_x {state : Coord → Bool} {A : Trajectory}
    {R M L : Nat}
    (hdis : UniformlyDisagreed A ((M : Int), 0) L)
    (x₀ : Coord) (φ₁ φ₂ : Nat) (g : D4) (v : Coord)
    (hgrain : ∀ δ : Coord, InBox (M + L) δ →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ) =
          A (t + φ₂) (coordAdd (g.apply (coordAdd x₀ δ)) v)) :
    False := by
  let y₀ : Coord := coordAdd (g.apply x₀) v
  rcases hdis y₀ with ⟨δ, hδL, hinf⟩
  let δ₁ : Coord := g.inv.apply δ
  let δ₂ : Coord := coordAdd δ₁ (g.inv.apply ((M : Int), 0))
  have hδ₁_box : InBox L δ₁ := d4_preserves_inBox g.inv L δ hδL
  have hM_box : InBox M (g.inv.apply ((M : Int), 0)) :=
    d4_preserves_inBox g.inv M ((M : Int), 0) ⟨by omega, by omega, by omega, by omega⟩
  have hδ₁_ML : InBox (M + L) δ₁ := by
    rcases hδ₁_box with ⟨a, b, c, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
  have hδ₂_ML : InBox (M + L) δ₂ := by
    rcases hδ₁_box with ⟨a1, b1, c1, d1⟩
    rcases hM_box with ⟨a2, b2, c2, d2⟩
    simp only [InBox, δ₂, coordAdd]
    refine ⟨by omega, by omega, by omega, by omega⟩
  rcases hgrain δ₁ hδ₁_ML with ⟨T₁, hT₁⟩
  rcases hgrain δ₂ hδ₂_ML with ⟨T₂, hT₂⟩
  rcases hinf (T₁ + T₂ + φ₂) with ⟨s, hs, hneq⟩
  let t : Nat := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 := hT₁ t ht1
  have h2 := hT₂ t ht2
  rw [hts] at h1 h2
  have hp1 : coordAdd (g.apply (coordAdd x₀ δ₁)) v = coordAdd y₀ δ := by
    dsimp only [y₀, δ₁]
    rw [D4.apply_add, D4.apply_inv_right, coordAdd_right_comm]
  have hp2 : coordAdd (g.apply (coordAdd x₀ δ₂)) v = coordAdd (coordAdd y₀ δ) ((M : Int), 0) := by
    dsimp only [y₀, δ₂, δ₁]
    rw [D4.apply_add, D4.apply_add, D4.apply_inv_right, D4.apply_inv_right]
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [hp1] at h1
  rw [hp2] at h2
  have hper : evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ₂) =
      evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ₁) := by
    have heq : coordAdd x₀ δ₂ = coordAdd (coordAdd x₀ δ₁) (g.inv.apply ((M : Int), 0)) := by
      dsimp only [δ₂]
      rw [coordAdd_assoc]
    rw [heq]
    exact tiledGrid_evolve_d4_shift_x state R M g.inv (t + φ₁) (coordAdd x₀ δ₁)
  apply hneq
  rw [← h2, hper, h1]

/-- 垂直方向的定量晶粒半径上界定理。 -/
theorem quasicrystal_tiling_grain_radius_bound_y {state : Coord → Bool} {A : Trajectory}
    {R M L : Nat}
    (hdis : UniformlyDisagreed A (0, (M : Int)) L)
    (x₀ : Coord) (φ₁ φ₂ : Nat) (g : D4) (v : Coord)
    (hgrain : ∀ δ : Coord, InBox (M + L) δ →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ) =
          A (t + φ₂) (coordAdd (g.apply (coordAdd x₀ δ)) v)) :
    False := by
  let y₀ : Coord := coordAdd (g.apply x₀) v
  rcases hdis y₀ with ⟨δ, hδL, hinf⟩
  let δ₁ : Coord := g.inv.apply δ
  let δ₂ : Coord := coordAdd δ₁ (g.inv.apply (0, (M : Int)))
  have hδ₁_box : InBox L δ₁ := d4_preserves_inBox g.inv L δ hδL
  have hM_box : InBox M (g.inv.apply (0, (M : Int))) :=
    d4_preserves_inBox g.inv M (0, (M : Int)) ⟨by omega, by omega, by omega, by omega⟩
  have hδ₁_ML : InBox (M + L) δ₁ := by
    rcases hδ₁_box with ⟨a, b, c, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
  have hδ₂_ML : InBox (M + L) δ₂ := by
    rcases hδ₁_box with ⟨a1, b1, c1, d1⟩
    rcases hM_box with ⟨a2, b2, c2, d2⟩
    simp only [InBox, δ₂, coordAdd]
    refine ⟨by omega, by omega, by omega, by omega⟩
  rcases hgrain δ₁ hδ₁_ML with ⟨T₁, hT₁⟩
  rcases hgrain δ₂ hδ₂_ML with ⟨T₂, hT₂⟩
  rcases hinf (T₁ + T₂ + φ₂) with ⟨s, hs, hneq⟩
  let t : Nat := s - φ₂
  have ht1 : t ≥ T₁ := by omega
  have ht2 : t ≥ T₂ := by omega
  have hts : t + φ₂ = s := by omega
  have h1 := hT₁ t ht1
  have h2 := hT₂ t ht2
  rw [hts] at h1 h2
  have hp1 : coordAdd (g.apply (coordAdd x₀ δ₁)) v = coordAdd y₀ δ := by
    dsimp only [y₀, δ₁]
    rw [D4.apply_add, D4.apply_inv_right, coordAdd_right_comm]
  have hp2 : coordAdd (g.apply (coordAdd x₀ δ₂)) v = coordAdd (coordAdd y₀ δ) (0, (M : Int)) := by
    dsimp only [y₀, δ₂, δ₁]
    rw [D4.apply_add, D4.apply_add, D4.apply_inv_right, D4.apply_inv_right]
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [hp1] at h1
  rw [hp2] at h2
  have hper : evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ₂) =
      evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ δ₁) := by
    have heq : coordAdd x₀ δ₂ = coordAdd (coordAdd x₀ δ₁) (g.inv.apply (0, (M : Int))) := by
      dsimp only [δ₂]
      rw [coordAdd_assoc]
    rw [heq]
    exact tiledGrid_evolve_d4_shift_y state R M g.inv (t + φ₁) (coordAdd x₀ δ₁)
  apply hneq
  rw [← h2, hper, h1]

/-- 辅助引理：从零密度晶界与缺陷条件提取任意半径 `K` 的单晶洁净方框。 -/
private theorem extract_clean_single_grain_box {seed : FiniteSeed} {A : Trajectory}
    (hpoly : IsZeroDensityPolycrystallineIceNine seed A)
    (c : Grid) (hc : MatchesSeed seed c) (K : Nat) :
    ∃ (x₀ : Coord) (φ₁ φ₂ : Nat) (g : D4) (v : Coord),
      ∀ δ : Coord, InBox K δ →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve c (t + φ₁) (coordAdd x₀ δ) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd x₀ δ)) v) := by
  rcases hpoly c hc with ⟨ι, D, E, hzero, hconv⟩
  rcases zeroDensity_has_clean_box hzero K with ⟨x₀, hclean⟩
  have hno_gb : ∀ δ : Coord, InBox K δ → ¬ IsGrainBoundary D.grain (coordAdd x₀ δ) :=
    fun δ hδ hgb => hclean δ hδ (Or.inr hgb)
  have hsame := clean_box_single_grain hno_gb
  let i₀ := D.grain x₀
  refine ⟨x₀, D.phi1 i₀, D.phi2 i₀, D.sym i₀, D.shift i₀, ?_⟩
  intro δ hδ
  have hnoE : ¬ E (coordAdd x₀ δ) := fun hE => hclean δ hδ (Or.inl hE)
  rcases hconv (coordAdd x₀ δ) hnoE with ⟨T, hT⟩
  have hgi : D.grain (coordAdd x₀ δ) = i₀ := hsame δ hδ
  rw [hgi] at hT
  exact ⟨T, hT⟩

/-- **核心定理 1（严格非周期准晶体不存在零密度晶界多晶 IceNine）**：
    即便允许不同种子相遇形成无穷多个不同取向/平移/相位的晶畴与永久性晶界、错位和缺陷，
    只要缺陷与晶界总渐近密度为 0，标准 `B3/S23` 生命游戏中就不存在任何面向严格非周期准晶体的 IceNine！ -/
theorem no_quasicrystal_polycrystalline_iceNine (A : Trajectory)
    (hqc : IsStrictlyAperiodicQuasicrystal A) :
    ¬ ∃ seed : FiniteSeed, IsZeroDensityPolycrystallineIceNine seed A := by
  rintro ⟨seed, hpoly⟩
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  let M := 2 * R + 1
  have hne : ((M : Int), (0 : Int)) ≠ ((0 : Int), (0 : Int)) := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    omega
  rcases hqc ((M : Int), (0 : Int)) hne with ⟨L, hdis⟩
  have hc : MatchesSeed seed (tiledGrid seed.state R M) :=
    tiledGrid_matches_seed seed R M hbound (by omega)
  rcases extract_clean_single_grain_box hpoly (tiledGrid seed.state R M) hc (M + L) with
    ⟨x₀, φ₁, φ₂, g, v, hgrain⟩
  exact quasicrystal_tiling_grain_radius_bound_x hdis x₀ φ₁ φ₂ g v hgrain

/-- 辅助引理：空间周期在任意整数倍步长下保持不变。 -/
private theorem spatial_period_mul_x {Px : Nat} {A : Trajectory}
    (hperX : ∀ s y, A s (coordAdd y ((Px : Int), 0)) = A s y) (s : Nat) (y : Coord) (k : Int) :
    A s (coordAdd y (k * (Px : Int), 0)) = A s y := by
  have hnat : ∀ n : Nat, ∀ z : Coord, A s (coordAdd z ((n : Int) * (Px : Int), 0)) = A s z := by
    intro n
    induction n with
    | zero =>
      intro z
      simp [coordAdd_zero]
    | succ m ih =>
      intro z
      have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      have heq : coordAdd z (((m + 1 : Nat) : Int) * (Px : Int), 0) =
          coordAdd (coordAdd z ((m : Int) * (Px : Int), 0)) ((Px : Int), 0) := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext <;> dsimp only [coordAdd]
        · rw [hcast, Int.add_mul, Int.one_mul]; omega
        · omega
      rw [heq, hperX, ih]
  by_cases hk : 0 ≤ k
  · have h := hnat k.toNat y
    have hk_eq : (k.toNat : Int) = k := by omega
    rwa [hk_eq] at h
  · have h := hnat (-k).toNat (coordAdd y (k * (Px : Int), 0))
    have hk_eq : ((-k).toNat : Int) = -k := by omega
    rw [hk_eq] at h
    have heq : coordAdd (coordAdd y (k * (Px : Int), 0)) (-k * (Px : Int), 0) = y := by
      rcases y with ⟨yx, yy⟩
      apply Prod.ext <;> dsimp only [coordAdd]
      · rw [Int.neg_mul]; omega
      · omega
    rw [heq] at h
    exact h.symm

private theorem spatial_period_mul_y {Py : Nat} {A : Trajectory}
    (hperY : ∀ s y, A s (coordAdd y (0, (Py : Int))) = A s y) (s : Nat) (y : Coord) (k : Int) :
    A s (coordAdd y (0, k * (Py : Int))) = A s y := by
  have hnat : ∀ n : Nat, ∀ z : Coord, A s (coordAdd z (0, (n : Int) * (Py : Int))) = A s z := by
    intro n
    induction n with
    | zero =>
      intro z
      simp [coordAdd_zero]
    | succ m ih =>
      intro z
      have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      have heq : coordAdd z (0, ((m + 1 : Nat) : Int) * (Py : Int)) =
          coordAdd (coordAdd z (0, (m : Int) * (Py : Int))) (0, (Py : Int)) := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext <;> dsimp only [coordAdd]
        · omega
        · rw [hcast, Int.add_mul, Int.one_mul]; omega
      rw [heq, hperY, ih]
  by_cases hk : 0 ≤ k
  · have h := hnat k.toNat y
    have hk_eq : (k.toNat : Int) = k := by omega
    rwa [hk_eq] at h
  · have h := hnat (-k).toNat (coordAdd y (0, k * (Py : Int)))
    have hk_eq : ((-k).toNat : Int) = -k := by omega
    rw [hk_eq] at h
    have heq : coordAdd (coordAdd y (0, k * (Py : Int))) (0, -k * (Py : Int)) = y := by
      rcases y with ⟨yx, yy⟩
      apply Prod.ext <;> dsimp only [coordAdd]
      · omega
      · rw [Int.neg_mul]; omega
    rw [heq] at h
    exact h.symm

/-- 空间 `(Px, Py)`-周期轨迹若在某点 `z₀` 对移位 `u` 无限次失配，则必然以半径 `max Px Py` 一致失配。 -/
private theorem spatialPeriodic_uniformlyDisagreed {Px Py : Nat} {A : Trajectory}
    (hPx : Px > 0) (hPy : Py > 0)
    (hperX : ∀ s y, A s (coordAdd y ((Px : Int), 0)) = A s y)
    (hperY : ∀ s y, A s (coordAdd y (0, (Py : Int))) = A s y)
    {u z₀ : Coord}
    (hinf : ∀ S : Nat, ∃ s : Nat, s ≥ S ∧ A s (coordAdd z₀ u) ≠ A s z₀) :
    UniformlyDisagreed A u (max Px Py) := by
  rcases z₀ with ⟨zx, zy⟩
  intro y
  rcases y with ⟨yx, yy⟩
  let dx : Int := (zx - yx) % (Px : Int)
  let dy : Int := (zy - yy) % (Py : Int)
  have hdx_lo : 0 ≤ dx := Int.emod_nonneg _ (by omega)
  have hdx_hi : dx < (Px : Int) := Int.emod_lt_of_pos _ (by omega)
  have hdy_lo : 0 ≤ dy := Int.emod_nonneg _ (by omega)
  have hdy_hi : dy < (Py : Int) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨(dx, dy), ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  intro S
  rcases hinf S with ⟨s, hs, hneq⟩
  refine ⟨s, hs, ?_⟩
  let qx : Int := -((zx - yx) / (Px : Int))
  let qy : Int := -((zy - yy) / (Py : Int))
  have hdivx : (Px : Int) * ((zx - yx) / (Px : Int)) + dx = zx - yx :=
    Int.mul_ediv_add_emod (zx - yx) (Px : Int)
  have hdivy : (Py : Int) * ((zy - yy) / (Py : Int)) + dy = zy - yy :=
    Int.mul_ediv_add_emod (zy - yy) (Py : Int)
  have hshift : ∀ w : Coord, A s (coordAdd (coordAdd (yx, yy) (dx, dy)) w) = A s (coordAdd (zx, zy) w) := by
    intro w
    have hcoord : coordAdd (coordAdd (yx, yy) (dx, dy)) w =
        coordAdd (coordAdd (coordAdd (zx, zy) w) (qx * (Px : Int), 0)) (0, qy * (Py : Int)) := by
      rcases w with ⟨wx, wy⟩
      apply Prod.ext <;> dsimp only [coordAdd, qx, qy]
      · rw [Int.neg_mul, Int.mul_comm]; omega
      · rw [Int.neg_mul, Int.mul_comm]; omega
    rw [hcoord, spatial_period_mul_y hperY, spatial_period_mul_x hperX]
  have hleft := hshift u
  have hright := hshift (0, 0)
  rw [coordAdd_zero, coordAdd_zero] at hright
  rw [hleft, hright]
  exact hneq

/-- 辅助引理：全局单位移位最终不变蕴含任意两点最终相等。 -/
private theorem eventually_eq_of_unit_shifts {A : Trajectory}
    (hx : ∀ y : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd y (1, 0)) = A s y)
    (hy : ∀ y : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd y (0, 1)) = A s y) :
    ∀ y₁ y₂ : Coord, ∃ S : Nat, ∀ s ≥ S, A s y₂ = A s y₁ := by
  have hxneg : ∀ y : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd y (-1, 0)) = A s y := by
    intro y
    rcases hx (coordAdd y (-1, 0)) with ⟨S, hS⟩
    refine ⟨S, fun s hs => ?_⟩
    have h := hS s hs
    have heq : coordAdd (coordAdd y (-1, 0)) (1, 0) = y := by
      rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [heq] at h; exact h.symm
  have hyneg : ∀ y : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd y (0, -1)) = A s y := by
    intro y
    rcases hy (coordAdd y (0, -1)) with ⟨S, hS⟩
    refine ⟨S, fun s hs => ?_⟩
    have h := hS s hs
    have heq : coordAdd (coordAdd y (0, -1)) (0, 1) = y := by
      rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [heq] at h; exact h.symm
  have step_x : ∀ (n : Nat) (y : Coord),
      (∃ S, ∀ s ≥ S, A s (coordAdd y ((n : Int), 0)) = A s y) ∧
      (∃ S, ∀ s ≥ S, A s (coordAdd y (-(n : Int), 0)) = A s y) := by
    intro n
    induction n with
    | zero =>
      intro y; exact ⟨⟨0, fun _ _ => by simp [coordAdd_zero]⟩, ⟨0, fun _ _ => by simp [coordAdd_zero]⟩⟩
    | succ m ih =>
      intro y
      rcases ih y with ⟨⟨S1, hS1⟩, ⟨S2, hS2⟩⟩
      constructor
      · rcases hx (coordAdd y ((m : Int), 0)) with ⟨S3, hS3⟩
        refine ⟨S1 + S3, fun s hs => ?_⟩
        have heq : coordAdd (coordAdd y ((m : Int), 0)) (1, 0) =
            coordAdd y (((m + 1 : Nat) : Int), 0) := by
          rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        have h3 := hS3 s (by omega)
        rw [heq] at h3
        rw [h3, hS1 s (by omega)]
      · rcases hxneg (coordAdd y (-(m : Int), 0)) with ⟨S3, hS3⟩
        refine ⟨S2 + S3, fun s hs => ?_⟩
        have heq : coordAdd (coordAdd y (-(m : Int), 0)) (-1, 0) =
            coordAdd y (-((m + 1 : Nat) : Int), 0) := by
          rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        have h3 := hS3 s (by omega)
        rw [heq] at h3
        rw [h3, hS2 s (by omega)]
  have step_y : ∀ (n : Nat) (y : Coord),
      (∃ S, ∀ s ≥ S, A s (coordAdd y (0, (n : Int))) = A s y) ∧
      (∃ S, ∀ s ≥ S, A s (coordAdd y (0, -(n : Int))) = A s y) := by
    intro n
    induction n with
    | zero =>
      intro y; exact ⟨⟨0, fun _ _ => by simp [coordAdd_zero]⟩, ⟨0, fun _ _ => by simp [coordAdd_zero]⟩⟩
    | succ m ih =>
      intro y
      rcases ih y with ⟨⟨S1, hS1⟩, ⟨S2, hS2⟩⟩
      constructor
      · rcases hy (coordAdd y (0, (m : Int))) with ⟨S3, hS3⟩
        refine ⟨S1 + S3, fun s hs => ?_⟩
        have heq : coordAdd (coordAdd y (0, (m : Int))) (0, 1) =
            coordAdd y (0, ((m + 1 : Nat) : Int)) := by
          rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        have h3 := hS3 s (by omega)
        rw [heq] at h3
        rw [h3, hS1 s (by omega)]
      · rcases hyneg (coordAdd y (0, -(m : Int))) with ⟨S3, hS3⟩
        refine ⟨S2 + S3, fun s hs => ?_⟩
        have heq : coordAdd (coordAdd y (0, -(m : Int))) (0, -1) =
            coordAdd y (0, -((m + 1 : Nat) : Int)) := by
          rcases y with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        have h3 := hS3 s (by omega)
        rw [heq] at h3
        rw [h3, hS2 s (by omega)]
  intro y₁ y₂
  let dx : Int := y₂.1 - y₁.1
  let dy : Int := y₂.2 - y₁.2
  have hdx : ∃ S, ∀ s ≥ S, A s (coordAdd y₁ (dx, 0)) = A s y₁ := by
    by_cases h : 0 ≤ dx
    · have h1 := (step_x dx.toNat y₁).1
      have heq : (dx.toNat : Int) = dx := by omega
      rwa [heq] at h1
    · have h1 := (step_x (-dx).toNat y₁).2
      have heq : -((-dx).toNat : Int) = dx := by omega
      rwa [heq] at h1
  have hdy : ∃ S, ∀ s ≥ S, A s (coordAdd (coordAdd y₁ (dx, 0)) (0, dy)) =
      A s (coordAdd y₁ (dx, 0)) := by
    by_cases h : 0 ≤ dy
    · have h1 := (step_y dy.toNat (coordAdd y₁ (dx, 0))).1
      have heq : (dy.toNat : Int) = dy := by omega
      rwa [heq] at h1
    · have h1 := (step_y (-dy).toNat (coordAdd y₁ (dx, 0))).2
      have heq : -((-dy).toNat : Int) = dy := by omega
      rwa [heq] at h1
  rcases hdx with ⟨S1, hS1⟩
  rcases hdy with ⟨S2, hS2⟩
  refine ⟨S1 + S2, fun s hs => ?_⟩
  have h2 := hS2 s (by omega)
  have heq : coordAdd (coordAdd y₁ (dx, 0)) (0, dy) = y₂ := by
    rcases y₁ with ⟨a, b⟩; rcases y₂ with ⟨c, d⟩
    apply Prod.ext <;> dsimp only [coordAdd, dx, dy] <;> omega
  rw [heq] at h2
  rw [h2, hS1 s (by omega)]

/-- **核心定理 2（任意非空空间周期晶体/琼脂不存在零密度晶界多晶 IceNine）**：
    对任意非空空间周期轨迹（如任意非空周期静物琼脂或斑马纹周期振荡琼脂），
    即便允许无穷多晶畴、永久晶界、错位和零密度缺陷，在标准 `B3/S23` 中均不存在多晶 IceNine。 -/
theorem no_nonempty_spatialPeriodic_polycrystalline_iceNine (Px Py : Nat) (A : Trajectory)
    (hPx : Px > 0) (hPy : Py > 0)
    (hperX : ∀ s y, A s (coordAdd y ((Px : Int), 0)) = A s y)
    (hperY : ∀ s y, A s (coordAdd y (0, (Py : Int))) = A s y)
    (hnonvan : IsNonVanishing A) :
    ¬ ∃ seed : FiniteSeed, IsZeroDensityPolycrystallineIceNine seed A := by
  rintro ⟨seed, hpoly⟩
  rcases exists_box_bound seed.domain with ⟨R, hbound⟩
  let M₁ := 2 * R + 1
  let M₂ := 2 * R + 2
  let L := max Px Py
  -- 若四个轴向移位之一不是最终周期，则立即与周期平铺上的单晶块矛盾
  have no_dis_x : ∀ M : Nat, 2 * R + 1 ≤ M →
      ∀ z : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd z ((M : Int), 0)) = A s z := by
    intro M hM z
    exact Classical.byContradiction fun hnot => by
      have hinf : ∀ S : Nat, ∃ s ≥ S, A s (coordAdd z ((M : Int), 0)) ≠ A s z := by
        intro S
        exact Classical.byContradiction fun hno =>
          hnot ⟨S, fun s hs => Classical.byContradiction fun hne => hno ⟨s, hs, hne⟩⟩
      have hdis := spatialPeriodic_uniformlyDisagreed hPx hPy hperX hperY hinf
      have hc := tiledGrid_matches_seed seed R M hbound hM
      rcases extract_clean_single_grain_box hpoly (tiledGrid seed.state R M) hc (M + L) with
        ⟨x₀, φ₁, φ₂, g, v, hgrain⟩
      exact quasicrystal_tiling_grain_radius_bound_x hdis x₀ φ₁ φ₂ g v hgrain
  have no_dis_y : ∀ M : Nat, 2 * R + 1 ≤ M →
      ∀ z : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd z (0, (M : Int))) = A s z := by
    intro M hM z
    exact Classical.byContradiction fun hnot => by
      have hinf : ∀ S : Nat, ∃ s ≥ S, A s (coordAdd z (0, (M : Int))) ≠ A s z := by
        intro S
        exact Classical.byContradiction fun hno =>
          hnot ⟨S, fun s hs => Classical.byContradiction fun hne => hno ⟨s, hs, hne⟩⟩
      have hdis := spatialPeriodic_uniformlyDisagreed hPx hPy hperX hperY hinf
      have hc := tiledGrid_matches_seed seed R M hbound hM
      rcases extract_clean_single_grain_box hpoly (tiledGrid seed.state R M) hc (M + L) with
        ⟨x₀, φ₁, φ₂, g, v, hgrain⟩
      exact quasicrystal_tiling_grain_radius_bound_y hdis x₀ φ₁ φ₂ g v hgrain
  -- 由此推出全局单位移位 `(1, 0)` 与 `(0, 1)` 最终不变
  have hunit_x : ∀ z : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd z (1, 0)) = A s z := by
    intro z
    rcases no_dis_x M₁ (by omega) (coordAdd z (1, 0)) with ⟨S1, hS1⟩
    rcases no_dis_x M₂ (by omega) z with ⟨S2, hS2⟩
    refine ⟨S1 + S2, fun s hs => ?_⟩
    have h1 := hS1 s (by omega)
    have h2 := hS2 s (by omega)
    have heq : coordAdd (coordAdd z (1, 0)) ((M₁ : Int), 0) = coordAdd z ((M₂ : Int), 0) := by
      rcases z with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd, M₁, M₂] <;> omega
    rw [heq] at h1; rw [← h1, h2]
  have hunit_y : ∀ z : Coord, ∃ S : Nat, ∀ s ≥ S, A s (coordAdd z (0, 1)) = A s z := by
    intro z
    rcases no_dis_y M₁ (by omega) (coordAdd z (0, 1)) with ⟨S1, hS1⟩
    rcases no_dis_y M₂ (by omega) z with ⟨S2, hS2⟩
    refine ⟨S1 + S2, fun s hs => ?_⟩
    have h1 := hS1 s (by omega)
    have h2 := hS2 s (by omega)
    have heq : coordAdd (coordAdd z (0, 1)) (0, (M₁ : Int)) = coordAdd z (0, (M₂ : Int)) := by
      rcases z with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd, M₁, M₂] <;> omega
    rw [heq] at h1; rw [← h1, h2]
  have hall_eq := eventually_eq_of_unit_shifts hunit_x hunit_y
  -- 取 `seed.state` 上的一个半径 1（3×3）洁净单晶块，应用 B3/S23 一致邻域必灭引理！
  rcases extract_clean_single_grain_box hpoly seed.state (fun _ _ => rfl) 1 with
    ⟨x₀, φ₁, φ₂, g, v, hgrain⟩
  let y₀ : Coord := coordAdd (g.apply x₀) v
  -- 获取 3×3 邻域的 9 个收敛阈值和 9 个一致阈值
  have hconv_d : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      ∃ T, ∀ t ≥ T, evolve seed.state (t + φ₁) (coordAdd x₀ (dx, dy)) = A (t + φ₂) y₀ := by
    intro dx dy hx1 hx2 hy1 hy2
    rcases hgrain (dx, dy) ⟨hx1, hx2, hy1, hy2⟩ with ⟨T1, hT1⟩
    rcases hall_eq y₀ (coordAdd (g.apply (coordAdd x₀ (dx, dy))) v) with ⟨S2, hS2⟩
    refine ⟨T1 + S2, fun t ht => ?_⟩
    rw [hT1 t (by omega), hS2 (t + φ₂) (by omega)]
  rcases hconv_d (-1) (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Tnn, hnn⟩
  rcases hconv_d (-1) 0    (by omega) (by omega) (by omega) (by omega) with ⟨Tn0, hn0⟩
  rcases hconv_d (-1) 1    (by omega) (by omega) (by omega) (by omega) with ⟨Tnp, hnp⟩
  rcases hconv_d 0    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨T0n, h0n⟩
  rcases hconv_d 0    0    (by omega) (by omega) (by omega) (by omega) with ⟨T00, h00⟩
  rcases hconv_d 0    1    (by omega) (by omega) (by omega) (by omega) with ⟨T0p, h0p⟩
  rcases hconv_d 1    (-1) (by omega) (by omega) (by omega) (by omega) with ⟨Tpn, hpn⟩
  rcases hconv_d 1    0    (by omega) (by omega) (by omega) (by omega) with ⟨Tp0, hp0⟩
  rcases hconv_d 1    1    (by omega) (by omega) (by omega) (by omega) with ⟨Tpp, hpp⟩
  let T := Tnn + Tn0 + Tnp + T0n + T00 + T0p + Tpn + Tp0 + Tpp
  have hy0_dead : ∃ S, ∀ s ≥ S, A s y₀ = false := by
    refine ⟨T + φ₂ + 1, fun s hs => ?_⟩
    let t := s - φ₂ - 1
    have hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        evolve seed.state (t + φ₁) (coordAdd x₀ (dx, dy)) = A (t + φ₂) y₀ := by
      intro dx dy hx1 hx2 hy1 hy2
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
    have hdead := step_uniform_neighborhood (evolve seed.state (t + φ₁)) x₀ (A (t + φ₂) y₀) hunif
    have hnext := h00 (t + 1) (by omega)
    rw [coordAdd_zero] at hnext
    have hts : (t + 1) + φ₂ = s := by omega
    have htime : (t + 1) + φ₁ = (t + φ₁) + 1 := by omega
    rw [hts, htime] at hnext
    change step (evolve seed.state (t + φ₁)) x₀ = A s y₀ at hnext
    rw [← hnext, hdead]
  rcases hnonvan with ⟨z, hz⟩
  rcases hy0_dead with ⟨S1, hS1⟩
  rcases hall_eq y₀ z with ⟨S2, hS2⟩
  rcases hz (S1 + S2) with ⟨s, hs, htrue⟩
  rw [hS2 s (by omega), hS1 s (by omega)] at htrue
  cases htrue

/-- 最宽泛的 Voronoi 多晶泡沫 / 正密度结晶型 IceNine：
    允许无穷多晶畴、任意永久性晶界与正密度缺陷，仅要求每个匹配背景的演化结果
    仍保留严格正下密度的非消亡晶格细胞。 -/
def IsPositiveDensityCrystalIceNine (seed : FiniteSeed) : Prop :=
  ∀ c : Grid, MatchesSeed seed c → HasPositiveLowerDensity (NonVanishingCells (evolve c))

/-- **核心定理 3（Voronoi 正密度多晶泡沫型 IceNine 与黑洞模式互斥）**：
    即便完全允许正密度晶界网与任意多晶畴，只要留下的晶体/准晶结构具有正下密度，
    就不可能与对抗性黑洞模式共存于标准 `B3/S23` 生命游戏中。 -/
theorem blackHole_and_positiveDensityCrystal_mutually_exclusive :
    ¬ ((∃ s₁ : FiniteSeed, IsBlackHolePattern s₁) ∧
       (∃ s₂ : FiniteSeed, IsPositiveDensityCrystalIceNine s₂)) := by
  rintro ⟨h1, ⟨s₂, h2⟩⟩
  apply blackHole_and_superstable_mutually_exclusive
  refine ⟨h1, ⟨s₂, ?_⟩⟩
  intro c hc
  exact positiveLowerDensity_nonempty (h2 c hc)

/-! ### 第四部分：正密度 Voronoi 多晶泡沫的紧致 Ω(1/(M·L)) 缺陷/晶界密度下界 -/

/-- 矩形连通性引理：若非负闭矩形 `x₀ + [0, W] × [0, H]` 内无晶界点，则整个矩形属于同一晶畴。 -/
private theorem clean_rect_single_grain {ι : Type} {grain : Coord → ι} {x₀ : Coord} {W H : Nat}
    (hclean : ∀ dx dy : Nat, dx ≤ W → dy ≤ H →
      ¬ IsGrainBoundary grain (coordAdd x₀ ((dx : Int), (dy : Int)))) :
    ∀ dx dy : Nat, dx ≤ W → dy ≤ H →
      grain (coordAdd x₀ ((dx : Int), (dy : Int))) = grain x₀ := by
  have hx : ∀ dx : Nat, dx ≤ W → grain (coordAdd x₀ ((dx : Int), 0)) = grain x₀ := by
    intro dx
    induction dx with
    | zero => intro _; simp [coordAdd_zero]
    | succ m ih =>
      intro hm
      have hnb := hclean m 0 (by omega) (by omega)
      have hstep : grain (coordAdd (coordAdd x₀ ((m : Int), 0)) (1, 0)) =
          grain (coordAdd x₀ ((m : Int), 0)) :=
        Classical.byContradiction (fun hne => hnb (Or.inl hne))
      have heq : coordAdd (coordAdd x₀ ((m : Int), 0)) (1, 0) =
          coordAdd x₀ (((m + 1 : Nat) : Int), 0) := by
        rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at hstep
      rw [hstep, ih (by omega)]
  intro dx dy hdx
  induction dy with
  | zero => intro _; exact hx dx hdx
  | succ m ih =>
    intro hm
    have hnb := hclean dx m hdx (by omega)
    have hstep : grain (coordAdd (coordAdd x₀ ((dx : Int), (m : Int))) (0, 1)) =
        grain (coordAdd x₀ ((dx : Int), (m : Int))) :=
      Classical.byContradiction (fun hne => hnb (Or.inr (Or.inr (Or.inl hne))))
    have heq : coordAdd (coordAdd x₀ ((dx : Int), (m : Int))) (0, 1) =
        coordAdd x₀ ((dx : Int), ((m + 1 : Nat) : Int)) := by
      rcases x₀ with ⟨a, b⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [heq] at hstep
    rw [hstep, ih (by omega)]

/-- 扁矩形失配引理：在周期平铺 `tiledGrid state R M` 上，若目标轨迹 `A` 在 `(M, 0)` 与 `(0, M)`
    两个方向均具有一致失配半径 `L`，则**任意一个 `(M + 2L + 1) × (2L + 1)` 水平矩形**
    中都必至少包含一个缺陷点或晶界点（即使允许任意正密度 Voronoi 多晶泡沫！）。 -/
theorem quasicrystal_tiling_rect_hits_bad {ι : Type} {state : Coord → Bool} {A : Trajectory}
    {R M L : Nat} {D : PolycrystallineDecomposition ι} {E : Coord → Prop}
    (hdisX : UniformlyDisagreed A ((M : Int), 0) L)
    (hdisY : UniformlyDisagreed A (0, (M : Int)) L)
    (hconv : ∀ x : Coord, ¬ E x →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve (tiledGrid state R M) (t + D.phi1 (D.grain x)) x =
          A (t + D.phi2 (D.grain x))
            (coordAdd ((D.sym (D.grain x)).apply x) (D.shift (D.grain x))))
    (x₀ : Coord) :
    ∃ dx dy : Nat, dx ≤ M + 2 * L ∧ dy ≤ 2 * L ∧
      (E (coordAdd x₀ ((dx : Int), (dy : Int))) ∨
       IsGrainBoundary D.grain (coordAdd x₀ ((dx : Int), (dy : Int)))) := by
  exact Classical.byContradiction fun hnone => by
    have hclean : ∀ dx dy : Nat, dx ≤ M + 2 * L → dy ≤ 2 * L →
        ¬ E (coordAdd x₀ ((dx : Int), (dy : Int))) ∧
        ¬ IsGrainBoundary D.grain (coordAdd x₀ ((dx : Int), (dy : Int))) := by
      intro dx dy hdx hdy
      exact ⟨fun hE => hnone ⟨dx, dy, hdx, hdy, Or.inl hE⟩,
             fun hgb => hnone ⟨dx, dy, hdx, hdy, Or.inr hgb⟩⟩
    have hsame := clean_rect_single_grain (fun dx dy hdx hdy => (hclean dx dy hdx hdy).2)
    let i₀ : ι := D.grain x₀
    let φ₁ := D.phi1 i₀
    let φ₂ := D.phi2 i₀
    let g  := D.sym i₀
    let v  := D.shift i₀
    have hrect_conv : ∀ dx dy : Nat, dx ≤ M + 2 * L → dy ≤ 2 * L →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve (tiledGrid state R M) (t + φ₁) (coordAdd x₀ ((dx : Int), (dy : Int))) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd x₀ ((dx : Int), (dy : Int)))) v) := by
      intro dx dy hdx hdy
      have hgi := hsame dx dy hdx hdy
      rcases hconv (coordAdd x₀ ((dx : Int), (dy : Int))) (hclean dx dy hdx hdy).1 with ⟨T, hT⟩
      rw [hgi] at hT
      exact ⟨T, hT⟩
    let xm1 : Coord := coordAdd x₀ ((L : Int), (L : Int))
    let xm2 : Coord := coordAdd xm1 ((M : Int), 0)
    have hin1 : ∀ δ : Coord, InBox L δ →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve (tiledGrid state R M) (t + φ₁) (coordAdd xm1 δ) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd xm1 δ)) v) := by
      intro δ hδ
      rcases δ with ⟨a, b⟩; rcases hδ with ⟨h1, h2, h3, h4⟩
      have h := hrect_conv ((L : Int) + a).toNat ((L : Int) + b).toNat (by omega) (by omega)
      have heq : coordAdd x₀ ((((L : Int) + a).toNat : Int), (((L : Int) + b).toNat : Int)) =
          coordAdd xm1 (a, b) := by
        rcases x₀ with ⟨zx, zy⟩; apply Prod.ext <;> dsimp only [xm1, coordAdd] <;> omega
      rwa [heq] at h
    have hin2 : ∀ δ : Coord, InBox L δ →
        ∃ T : Nat, ∀ t : Nat, t ≥ T →
          evolve (tiledGrid state R M) (t + φ₁) (coordAdd xm2 δ) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd xm2 δ)) v) := by
      intro δ hδ
      rcases δ with ⟨a, b⟩; rcases hδ with ⟨h1, h2, h3, h4⟩
      have h := hrect_conv ((L : Int) + (M : Int) + a).toNat ((L : Int) + b).toNat (by omega) (by omega)
      have heq : coordAdd x₀ ((((L : Int) + (M : Int) + a).toNat : Int), (((L : Int) + b).toNat : Int)) =
          coordAdd xm2 (a, b) := by
        rcases x₀ with ⟨zx, zy⟩; apply Prod.ext <;> dsimp only [xm2, xm1, coordAdd] <;> omega
      rwa [heq] at h
    have hperM : ∀ (t : Nat) (z : Coord),
        evolve (tiledGrid state R M) t (coordAdd z ((M : Int), 0)) =
          evolve (tiledGrid state R M) t z :=
      fun t z => evolve_preserves_period (tiledGrid_periodic_x state R M) t z
    have hcontra : ∀ (u : Coord) (hdis : UniformlyDisagreed A u L) (base1 base2 : Coord),
        (∀ δ, InBox L δ → ∃ T, ∀ t ≥ T,
          evolve (tiledGrid state R M) (t + φ₁) (coordAdd base1 δ) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd base1 δ)) v)) →
        (∀ δ, InBox L δ → ∃ T, ∀ t ≥ T,
          evolve (tiledGrid state R M) (t + φ₁) (coordAdd base2 δ) =
            A (t + φ₂) (coordAdd (g.apply (coordAdd base2 δ)) v)) →
        (∀ t δ, evolve (tiledGrid state R M) t (coordAdd base2 δ) =
          evolve (tiledGrid state R M) t (coordAdd base1 δ)) →
        (g.apply (coordSub base2 base1) = u) →
        False := by
      intro u hdis b1 b2 hb1 hb2 hev hgu
      let y₀ : Coord := coordAdd (g.apply b1) v
      rcases hdis y₀ with ⟨δ, hδL, hinf⟩
      let δ' : Coord := g.inv.apply δ
      have hδ'L : InBox L δ' := d4_preserves_inBox g.inv L δ hδL
      rcases hb1 δ' hδ'L with ⟨T₁, hT₁⟩
      rcases hb2 δ' hδ'L with ⟨T₂, hT₂⟩
      rcases hinf (T₁ + T₂ + φ₂) with ⟨s, hs, hneq⟩
      let t : Nat := s - φ₂
      have hts : t + φ₂ = s := by omega
      have h1 := hT₁ t (by omega)
      have h2 := hT₂ t (by omega)
      rw [hts] at h1 h2
      have hp1 : coordAdd (g.apply (coordAdd b1 δ')) v = coordAdd y₀ δ := by
        dsimp only [y₀, δ']
        rw [D4.apply_add, D4.apply_inv_right, coordAdd_right_comm]
      have hp2 : coordAdd (g.apply (coordAdd b2 δ')) v = coordAdd (coordAdd y₀ δ) u := by
        have hb2_eq : b2 = coordAdd b1 (coordSub b2 b1) := by
          rcases b1 with ⟨a1, b1'⟩; rcases b2 with ⟨a2, b2'⟩
          apply Prod.ext <;> dsimp only [coordAdd, coordSub] <;> omega
        rw [hb2_eq]
        dsimp only [y₀, δ']
        rw [D4.apply_add, D4.apply_add, hgu, D4.apply_inv_right]
        rcases g.apply b1 with ⟨gx, gy⟩; rcases v with ⟨vx, vy⟩
        rcases δ with ⟨dx, dy⟩; rcases u with ⟨ux, uy⟩
        apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [hp1] at h1; rw [hp2] at h2
      apply hneq
      rw [← h2, hev (t + φ₁) δ', h1]
    have hshift12 : ∀ t δ, evolve (tiledGrid state R M) t (coordAdd xm2 δ) =
        evolve (tiledGrid state R M) t (coordAdd xm1 δ) := by
      intro t δ
      have heq : coordAdd xm2 δ = coordAdd (coordAdd xm1 δ) ((M : Int), 0) := by
        rcases xm1 with ⟨ax, ay⟩; rcases δ with ⟨dx, dy⟩
        apply Prod.ext <;> dsimp only [xm2, coordAdd] <;> omega
      rw [heq]; exact hperM t (coordAdd xm1 δ)
    have hsub12 : coordSub xm2 xm1 = ((M : Int), 0) := by
      rcases xm1 with ⟨ax, ay⟩; apply Prod.ext <;> dsimp only [xm2, coordAdd, coordSub] <;> omega
    have hsub21 : coordSub xm1 xm2 = (-(M : Int), 0) := by
      rcases xm1 with ⟨ax, ay⟩; apply Prod.ext <;> dsimp only [xm2, coordAdd, coordSub] <;> omega
    have hgneg : g.apply (-(M : Int), 0) = coordNeg (g.apply ((M : Int), 0)) := by
      cases g <;> simp only [D4.apply, coordNeg] <;> apply Prod.ext <;> omega
    rcases D4.apply_axis_x g (M : Int) with h | h | h | h
    · exact hcontra ((M : Int), 0) hdisX xm1 xm2 hin1 hin2 hshift12 (by rw [hsub12, h])
    · exact hcontra ((M : Int), 0) hdisX xm2 xm1 hin2 hin1 (fun t δ => (hshift12 t δ).symm)
        (by rw [hsub21, hgneg, h]; apply Prod.ext <;> dsimp only [coordNeg] <;> omega)
    · exact hcontra (0, (M : Int)) hdisY xm1 xm2 hin1 hin2 hshift12 (by rw [hsub12, h])
    · exact hcontra (0, (M : Int)) hdisY xm2 xm1 hin2 hin1 (fun t δ => (hshift12 t δ).symm)
        (by rw [hsub21, hgneg, h]; apply Prod.ext <;> dsimp only [coordNeg] <;> omega)

/-- 辅助引理：无重复列表上每点满足 `P` 时，`countList P L = L.length`。 -/
private theorem countList_eq_length_of_all {P : Coord → Prop} {L : List Coord}
    (hall : ∀ p ∈ L, P p) :
    countList P L = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have ha : P a := hall a (List.mem_cons_self ..)
    have has := ih (fun q hq => hall q (List.mem_cons_of_mem a hq))
    simp only [countList, ha, ↓reduceIte, has, List.length_cons]
    omega

/-- **定理 4（正密度 Voronoi 多晶泡沫的紧致 Ω(1/(M·L)) 缺陷/晶界密度下界定理）**：
    在周期平铺 `tiledGrid state R M` 上，若目标轨迹 `A` 在 `(M, 0)` 与 `(0, M)` 两个方向均具有
    一致失配半径 `L`（对任意严格非周期准晶体及 `P_x, P_y ∤ M` 的周期晶体自动成立），
    则对**任意多晶分解 `(ι, D, E)`**（哪怕允许无穷多晶畴与正密度 Voronoi 晶界！），
    缺陷与晶界并集 `Bad := E ∪ IsGrainBoundary D.grain` 必然满足显式**线性 `Ω(1/(M·L))` 正下密度**：
    对一切 `N ≥ max (M + 2*L + 1) (2*L + 1)`，
    $$4 (M + 2L + 1)(2L + 1) \cdot \mathrm{countInBox}(\mathrm{Bad},\, N) \ge (2N + 1)^2。$$
    这一 `Θ(1/M)` 标度与二维 Voronoi 晶界网的一维晶界壁密度同阶紧致！ -/
theorem quasicrystal_tiling_linear_defect_density_lower_bound {ι : Type}
    {state : Coord → Bool} {A : Trajectory} {R M L : Nat}
    {D : PolycrystallineDecomposition ι} {E : Coord → Prop}
    (hdisX : UniformlyDisagreed A ((M : Int), 0) L)
    (hdisY : UniformlyDisagreed A (0, (M : Int)) L)
    (hconv : ∀ x : Coord, ¬ E x →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve (tiledGrid state R M) (t + D.phi1 (D.grain x)) x =
          A (t + D.phi2 (D.grain x))
            (coordAdd ((D.sym (D.grain x)).apply x) (D.shift (D.grain x)))) :
    let Bad : Coord → Prop := fun x => E x ∨ IsGrainBoundary D.grain x
    let W : Nat := M + 2 * L + 1
    let H : Nat := 2 * L + 1
    (∀ N : Nat, N ≥ max W H →
      (2 * N + 1) * (2 * N + 1) ≤ 4 * W * H * countInBox Bad N) ∧
    HasPositiveLowerDensity Bad := by
  intro Bad W H
  have hmain : ∀ N : Nat, N ≥ max W H →
      (2 * N + 1) * (2 * N + 1) ≤ 4 * W * H * countInBox Bad N := by
    intro N hN
    have hWpos : 0 < W := by dsimp only [W]; omega
    have hHpos : 0 < H := by dsimp only [H]; omega
    let qx : Nat := (2 * N + 1) / W
    let qy : Nat := (2 * N + 1) / H
    have hqx_pos : 1 ≤ qx := (Nat.le_div_iff_mul_le hWpos).mpr (by dsimp only [W]; omega)
    have hqy_pos : 1 ≤ qy := (Nat.le_div_iff_mul_le hHpos).mpr (by dsimp only [H]; omega)
    have hqx_ub : 2 * N + 1 ≤ 2 * (qx * W) := by
      have hdiv : qx * W + (2 * N + 1) % W = 2 * N + 1 := by
        have := Nat.div_add_mod (2 * N + 1) W; rw [Nat.mul_comm] at this; exact this
      have hmod : (2 * N + 1) % W < W := Nat.mod_lt _ hWpos
      have h1 : W ≤ qx * W := Nat.le_mul_of_pos_left W hqx_pos
      omega
    have hqy_ub : 2 * N + 1 ≤ 2 * (qy * H) := by
      have hdiv : qy * H + (2 * N + 1) % H = 2 * N + 1 := by
        have := Nat.div_add_mod (2 * N + 1) H; rw [Nat.mul_comm] at this; exact this
      have hmod : (2 * N + 1) % H < H := Nat.mod_lt _ hHpos
      have h1 : H ≤ qy * H := Nat.le_mul_of_pos_left H hqy_pos
      omega
    -- 为每个不相交矩形块 (i, j) 选取一个 Bad 见证点
    let cellBase : Nat × Nat → Coord := fun ij =>
      (-(N : Int) + (ij.1 : Int) * (W : Int), -(N : Int) + (ij.2 : Int) * (H : Int))
    let pick : Nat × Nat → Coord := fun ij =>
      let hex := quasicrystal_tiling_rect_hits_bad hdisX hdisY hconv (cellBase ij)
      let dx := Classical.choose hex
      let dy := Classical.choose (Classical.choose_spec hex)
      coordAdd (cellBase ij) ((dx : Int), (dy : Int))
    have hpick_spec : ∀ ij : Nat × Nat,
        let p := pick ij
        (cellBase ij).1 ≤ p.1 ∧ p.1 < (cellBase ij).1 + (W : Int) ∧
        (cellBase ij).2 ≤ p.2 ∧ p.2 < (cellBase ij).2 + (H : Int) ∧
        Bad p := by
      intro ij
      let hex := quasicrystal_tiling_rect_hits_bad hdisX hdisY hconv (cellBase ij)
      let dx := Classical.choose hex
      let hex1 := Classical.choose_spec hex
      let dy := Classical.choose hex1
      have h2 := Classical.choose_spec hex1
      rcases h2 with ⟨hdx, hdy, hbad⟩
      change (cellBase ij).1 ≤ (coordAdd (cellBase ij) ((dx : Int), (dy : Int))).1 ∧
        (coordAdd (cellBase ij) ((dx : Int), (dy : Int))).1 < (cellBase ij).1 + (W : Int) ∧
        (cellBase ij).2 ≤ (coordAdd (cellBase ij) ((dx : Int), (dy : Int))).2 ∧
        (coordAdd (cellBase ij) ((dx : Int), (dy : Int))).2 < (cellBase ij).2 + (H : Int) ∧
        Bad (coordAdd (cellBase ij) ((dx : Int), (dy : Int)))
      dsimp only [coordAdd, W, H]
      exact ⟨by omega, by omega, by omega, by omega, hbad⟩
    let pairs : List (Nat × Nat) :=
      (List.range qx).flatMap (fun i => (List.range qy).map (fun j => (i, j)))
    have hpairs_len : pairs.length = qx * qy := by
      have hlen : ∀ (xs : List Nat),
          (xs.flatMap (fun i => (List.range qy).map (fun j => (i, j)))).length = xs.length * qy := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
            List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      rw [hlen, List.length_range]
    have hpairs_nodup : pairs.Nodup := by
      have hnd : ∀ (xs : List Nat), xs.Nodup →
          (xs.flatMap (fun i => (List.range qy).map (fun j => (i, j)))).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hxs
          rcases hxs with ⟨hnotmem, has⟩
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨?_, ih has, ?_⟩
          · have hmap : ∀ (ys : List Nat), ys.Nodup → (ys.map (fun j => (a, j))).Nodup := by
              intro ys hys
              induction ys with
              | nil => simp
              | cons b bs ihb =>
                rw [List.nodup_cons] at hys
                simp only [List.map_cons, List.nodup_cons, List.mem_map]
                refine ⟨?_, ihb hys.2⟩
                rintro ⟨c, hc, heq⟩
                cases heq
                exact hys.1 hc
            exact hmap (List.range qy) List.nodup_range
          · intro p hp1 q hp2 heq
            subst heq
            simp only [List.mem_map] at hp1
            simp only [List.mem_flatMap, List.mem_map] at hp2
            rcases hp1 with ⟨j1, _, rfl⟩
            rcases hp2 with ⟨i2, hi2, j2, _, hp⟩
            cases hp
            exact hnotmem hi2
      exact hnd (List.range qx) List.nodup_range
    have hpick_inj : ∀ a b : Nat × Nat, pick a = pick b → a = b := by
      intro a b hab
      have ha := hpick_spec a
      have hb := hpick_spec b
      rw [hab] at ha
      rcases a with ⟨i1, j1⟩; rcases b with ⟨i2, j2⟩
      dsimp only [cellBase] at ha hb
      have hi : i1 = i2 := by
        have hlt1 : (i1 : Int) * (W : Int) < ((i2 : Int) + 1) * (W : Int) := by
          rw [Int.add_mul, Int.one_mul]; omega
        have hlt2 : (i2 : Int) * (W : Int) < ((i1 : Int) + 1) * (W : Int) := by
          rw [Int.add_mul, Int.one_mul]; omega
        have h1 : (i1 : Int) < (i2 : Int) + 1 :=
          Classical.byContradiction fun hge => by
            have : ((i2 : Int) + 1) * (W : Int) ≤ (i1 : Int) * (W : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        have h2 : (i2 : Int) < (i1 : Int) + 1 :=
          Classical.byContradiction fun hge => by
            have : ((i1 : Int) + 1) * (W : Int) ≤ (i2 : Int) * (W : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        omega
      have hj : j1 = j2 := by
        have hlt1 : (j1 : Int) * (H : Int) < ((j2 : Int) + 1) * (H : Int) := by
          rw [Int.add_mul, Int.one_mul]; omega
        have hlt2 : (j2 : Int) * (H : Int) < ((j1 : Int) + 1) * (H : Int) := by
          rw [Int.add_mul, Int.one_mul]; omega
        have h1 : (j1 : Int) < (j2 : Int) + 1 :=
          Classical.byContradiction fun hge => by
            have : ((j2 : Int) + 1) * (H : Int) ≤ (j1 : Int) * (H : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        have h2 : (j2 : Int) < (j1 : Int) + 1 :=
          Classical.byContradiction fun hge => by
            have : ((j1 : Int) + 1) * (H : Int) ≤ (j2 : Int) * (H : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        omega
      subst hi; subst hj; rfl
    let Lbad : List Coord := pairs.map pick
    have hLbad_nodup : Lbad.Nodup := by
      have hmap : ∀ (xs : List (Nat × Nat)), xs.Nodup → (xs.map pick).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hxs
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ih hxs.2⟩
          rintro ⟨b, hb, hpb⟩
          have heq := hpick_inj b a hpb
          subst heq
          exact hxs.1 hb
      exact hmap pairs hpairs_nodup
    have hLbad_sub : ∀ p ∈ Lbad, p ∈ boxCoords N := by
      intro p hp
      simp only [Lbad, List.mem_map] at hp
      rcases hp with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range] at hij
      rcases hij with ⟨i', hi', j', hj', hpair⟩
      cases hpair
      have hsp := hpick_spec (i, j)
      rw [mem_boxCoords_iff]
      have hiW : (i + 1) * W ≤ 2 * N + 1 := by
        have h1 : (i + 1) * W ≤ qx * W := Nat.mul_le_mul_right W (by omega)
        have h2 : qx * W ≤ 2 * N + 1 := by
          have hdiv : qx * W + (2 * N + 1) % W = 2 * N + 1 := by
            have := Nat.div_add_mod (2 * N + 1) W; rw [Nat.mul_comm] at this; exact this
          omega
        omega
      have hjH : (j + 1) * H ≤ 2 * N + 1 := by
        have h1 : (j + 1) * H ≤ qy * H := Nat.mul_le_mul_right H (by omega)
        have h2 : qy * H ≤ 2 * N + 1 := by
          have hdiv : qy * H + (2 * N + 1) % H = 2 * N + 1 := by
            have := Nat.div_add_mod (2 * N + 1) H; rw [Nat.mul_comm] at this; exact this
          omega
        omega
      have hiW_int : ((i : Int) + 1) * (W : Int) ≤ 2 * (N : Int) + 1 := by
        have : (((i + 1) * W : Nat) : Int) ≤ ((2 * N + 1 : Nat) : Int) := Int.ofNat_le.mpr hiW
        rw [Int.natCast_mul] at this
        have hc : (((i + 1 : Nat) : Int)) = (i : Int) + 1 := by omega
        rw [hc] at this; omega
      have hjH_int : ((j : Int) + 1) * (H : Int) ≤ 2 * (N : Int) + 1 := by
        have : (((j + 1) * H : Nat) : Int) ≤ ((2 * N + 1 : Nat) : Int) := Int.ofNat_le.mpr hjH
        rw [Int.natCast_mul] at this
        have hc : (((j + 1 : Nat) : Int)) = (j : Int) + 1 := by omega
        rw [hc] at this; omega
      have h1 : (0 : Int) ≤ (i : Int) * (W : Int) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (0 : Int) ≤ (j : Int) * (H : Int) := Int.mul_nonneg (by omega) (by omega)
      have h3 : (i : Int) * (W : Int) + (W : Int) = ((i : Int) + 1) * (W : Int) := by
        rw [Int.add_mul, Int.one_mul]
      have h4 : (j : Int) * (H : Int) + (H : Int) = ((j : Int) + 1) * (H : Int) := by
        rw [Int.add_mul, Int.one_mul]
      dsimp only [cellBase] at hsp
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hLbad_all : ∀ p ∈ Lbad, Bad p := by
      intro p hp
      simp only [Lbad, List.mem_map] at hp
      rcases hp with ⟨ij, _, rfl⟩
      exact (hpick_spec ij).2.2.2.2
    have hcnt_ge : qx * qy ≤ countInBox Bad N := by
      have hsub := countList_le_of_subset Bad Lbad (boxCoords N) hLbad_nodup hLbad_sub
      rw [countList_eq_length_of_all hLbad_all] at hsub
      have hlen : Lbad.length = qx * qy := by simp [Lbad, hpairs_len]
      rw [hlen] at hsub
      exact hsub
    calc (2 * N + 1) * (2 * N + 1)
        ≤ (2 * (qx * W)) * (2 * (qy * H)) := Nat.mul_le_mul hqx_ub hqy_ub
      _ = 4 * W * H * (qx * qy) := by
          have h1 : (2 * (qx * W)) * (2 * (qy * H)) = (2 * 2) * W * H * (qx * qy) := by
            ac_rfl
          rw [h1]
      _ ≤ 4 * W * H * countInBox Bad N := Nat.mul_le_mul_left (4 * W * H) hcnt_ge
  refine ⟨hmain, ?_⟩
  refine ⟨4 * W * H, max W H, ?_, hmain⟩
  have hWpos : 0 < W := by dsimp only [W]; omega
  have hHpos : 0 < H := by dsimp only [H]; omega
  exact Nat.mul_pos (Nat.mul_pos (by omega) hWpos) hHpos

end IceNineLife

