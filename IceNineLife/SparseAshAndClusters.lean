/-
  SparseAshAndClusters.lean

  标准康威生命游戏（B3/S23）的三大原创结构与稀疏随机汤基础定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  第一部分：任意非周期稀疏 `2×2` 方块云的真有限支撑湮灭（推广 Pitch-4 晶格至任意几何分布！）
  - `any_sparse_block_cloud_finiteSupport_annihilable`：
    对**任意**无序有限列表 `L : List Coord`（不要求晶格对齐、不要求周期性、不要求矩形，
    可为任意非周期/准晶体/随机汤放置！），只要任意两不同方块左上角满足切比雪夫距离 `≥ 9`（`Sep9`），
    则按反对角线 `x - y` 升序（由西北向东南）发射的稀疏滑翔机齐射可在有限步内将其全平面精确湮灭！
    由此直接推出任意稀疏方块云全点任意晚可重燃，绝非超稳定构型、永久死核或黑洞模式。

  第二部分：全平面 `≤ 4` 细胞构型普遍有界与周期 `≤ 2` 稳定定理（5 细胞滑翔机最小质量最优性！）
  - `pop_le2_step_empty`：任意至多 2 个活细胞的无穷平面格局 1 步全灭；
  - `pop_le4_bounded_and_eventually_p2`：
    对无穷平面 `ℤ²` 上**任意**至多 4 个活细胞的格局 `g`，必在 `t = 11` 之前稳定为周期 `≤ 2`
    （`∀ t ≥ 11, evolve g (t + 2) = evolve g t`），且全部演化史 `t ≥ 1` 严格囚禁在某中心半径 5 方框内！
  - `min_glider_pop_five`：标准 B3/S23 中一切无界扩张格局或周期 `> 2` 格局的初始活细胞数必 `≥ 5`
    （5 细胞滑翔机严格达到无界传播最小质量下界，为 `p → 0` 随机汤 `Θ(p^5)` 移动信号阈值提供严格基石）。

  第三部分：`p → 1` 对偶空洞阈值二部奇偶性定理与 `k = 7` 锐利性（推进核心问题 3！）
  - `min_holes_in_all_ones_step1`：全活平面中挖去至多 `4` 个死洞，1 步后必全平面归零；
  - `min_holes_in_all_ones_step2`：全活平面中挖去至多 `6` 个死洞，2 步后必全平面归零！
    （简明二部图奇偶性证明：每活格需 `≥ 5` 个死邻洞，两不同活格共享 `≥ 5 + 5 - 6 = 4` 个公共 Moore 邻格，
    在 `ℤ²` 上仅当正交相邻 `L₁ = 1`；由棋盘奇偶性 `(x+y) % 2` 无三角形 `K₃`，故 `t=1` 至多 2 活格，
    由 `pop_le2_step_empty` 在 `t=2` 全灭！）
  - `holes7_blinker_forever`：`k = 7` 个死洞 `{(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)}` 在 `t = 1`
    精确生成周期 2 闪烁器（Blinker）并永存，证明 `k ≤ 6` 阈值 100% 锐利！
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Pitch4LatticeAnnihilation
import IceNineLife.SharpObstructions
import IceNineLife.SparseAshTraces

namespace IceNineLife

/-! ### 第一部分：任意非周期 `Sep9` 稀疏 `2×2` 方块云的真有限支撑湮灭 -/

/-- 两坐标切比雪夫距离至少为 `9`（确保 `2×2` 方块及其 8 步滑翔机碰撞盒 `[-4,1]×[-1,5]` 与其余方块恒保 `Sep3`）。 -/
def Sep9 (p q : Coord) : Prop :=
  p.1 + 9 ≤ q.1 ∨ q.1 + 9 ≤ p.1 ∨ p.2 + 9 ≤ q.2 ∨ q.2 + 9 ≤ p.2

/-- 列表两两满足 `Sep9`（无任何晶格或顺序假设）。 -/
def PairwiseSep9 : List Coord → Prop
  | [] => True
  | b :: bs => (∀ b' ∈ bs, Sep9 b b') ∧ PairwiseSep9 bs

/-- 按反对角坐标 `b.1 - b.2` 升序（由西北向东南扫描顺序）且两两 `Sep9` 分离的方块列表。 -/
def SparseDiagSorted : List Coord → Prop
  | [] => True
  | b :: bs => (∀ b' ∈ bs, b.1 - b.2 ≤ b'.1 - b'.2 ∧ Sep9 b b') ∧ SparseDiagSorted bs

/-- 按 `b.1 - b.2` 升序插入排序。 -/
def insertDiag (x : Coord) : List Coord → List Coord
  | [] => [x]
  | y :: ys =>
    if x.1 - x.2 ≤ y.1 - y.2 then x :: y :: ys else y :: insertDiag x ys

def sortByDiag : List Coord → List Coord
  | [] => []
  | x :: xs => insertDiag x (sortByDiag xs)

private theorem mem_insertDiag {x y : Coord} :
    ∀ {L : List Coord}, y ∈ insertDiag x L ↔ y = x ∨ y ∈ L
  | [] => by simp [insertDiag]
  | z :: zs => by
    unfold insertDiag
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertDiag]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

private theorem mem_sortByDiag {y : Coord} :
    ∀ {L : List Coord}, y ∈ sortByDiag L ↔ y ∈ L
  | [] => by simp [sortByDiag]
  | x :: xs => by
    simp only [sortByDiag, mem_insertDiag, mem_sortByDiag, List.mem_cons]

private theorem blocksGrid_eq_of_mem_iff {L₁ L₂ : List Coord} (h : ∀ b, b ∈ L₁ ↔ b ∈ L₂) :
    blocksGrid L₁ = blocksGrid L₂ := by
  have hiff : ∀ (L : List Coord) (p : Coord), blocksGrid L p = true ↔ ∃ b ∈ L, p4BlockGrid b p = true := by
    intro L p
    induction L with
    | nil =>
      constructor
      · intro hv; cases hv
      · rintro ⟨_, hm, _⟩; cases hm
    | cons a as ih =>
      simp only [blocksGrid, overlayGrid, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (ha | ⟨b, hb, hbp⟩)
        · exact ⟨a, Or.inl rfl, ha⟩
        · exact ⟨b, Or.inr hb, hbp⟩
      · rintro ⟨b, rfl | hb, hbp⟩
        · exact Or.inl hbp
        · exact Or.inr ⟨b, hb, hbp⟩
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [hiff L₁ p, hiff L₂ p]
  constructor
  · rintro ⟨b, hb, hp⟩; exact ⟨b, (h b).mp hb, hp⟩
  · rintro ⟨b, hb, hp⟩; exact ⟨b, (h b).mpr hb, hp⟩

private theorem blocksGrid_sortByDiag (L : List Coord) :
    blocksGrid (sortByDiag L) = blocksGrid L :=
  blocksGrid_eq_of_mem_iff (fun _ => mem_sortByDiag)

private theorem sep9_symm {p q : Coord} (h : Sep9 p q) : Sep9 q p := by
  dsimp only [Sep9] at h ⊢; omega

private theorem sparseDiagSorted_insert {x : Coord} :
    ∀ {L : List Coord}, SparseDiagSorted L → (∀ y ∈ L, Sep9 x y) →
      SparseDiagSorted (insertDiag x L)
  | [], _, _ => ⟨(fun _ h => by cases h), trivial⟩
  | y :: ys, ⟨hy, hys⟩, hx => by
    unfold insertDiag
    split
    · rename_i hle
      refine ⟨?_, ⟨hy, hys⟩⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with heq | hzs
      · rw [heq]; exact ⟨hle, hx y List.mem_cons_self⟩
      · have hzy := hy z hzs
        exact ⟨by omega, hx z (List.mem_cons_of_mem y hzs)⟩
    · rename_i hgt
      refine ⟨?_, sparseDiagSorted_insert hys (fun z hz => hx z (List.mem_cons_of_mem y hz))⟩
      intro z hz
      rw [mem_insertDiag] at hz
      rcases hz with rfl | hzs
      · exact ⟨by omega, sep9_symm (hx y List.mem_cons_self)⟩
      · exact hy z hzs

private theorem sparseDiagSorted_sortByDiag :
    ∀ {L : List Coord}, PairwiseSep9 L → SparseDiagSorted (sortByDiag L)
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ =>
    sparseDiagSorted_insert (sparseDiagSorted_sortByDiag hxs)
      (fun y hy => hx y (mem_sortByDiag.mp hy))

private theorem sparse_blocksGrid_stillLife :
    ∀ {L : List Coord}, SparseDiagSorted L → step (blocksGrid L) = blocksGrid L
  | [], _ => funext fun p => by
      change step (fun _ => false) p = false; rfl
  | b :: bs, ⟨hb, hbs⟩ => by
    have hdisj : ∀ s : Nat, s < 1 → ∀ p₁ p₂ : Coord,
        evolve (p4BlockGrid b) s p₁ = true → evolve (blocksGrid bs) s p₂ = true → Sep3 p₁ p₂ := by
      intro s hs p₁ p₂ h1 h2
      have hs0 : s = 0 := by omega
      subst hs0
      change p4BlockGrid b p₁ = true at h1
      change blocksGrid bs p₂ = true at h2
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      have hsep := (hb b' hb').2
      simp only [p4BlockGrid, decide_eq_true_eq] at h1 h2'
      dsimp only [Sep9] at hsep; dsimp only [Sep3]; omega
    funext p
    change evolve (overlayGrid (p4BlockGrid b) (blocksGrid bs)) 1 p = _
    rw [evolve_overlay_disjoint_sep hdisj 1 (Nat.le_refl 1) p]
    change overlayGrid (step (p4BlockGrid b)) (step (blocksGrid bs)) p = _
    rw [p4BlockGrid_stillLife b, sparse_blocksGrid_stillLife hbs]
    rfl

private theorem sparse_blocksGrid_evolve {L : List Coord} (hL : SparseDiagSorted L) (t : Nat) :
    evolve (blocksGrid L) t = blocksGrid L := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change step (evolve (blocksGrid L) k) = blocksGrid L
    rw [ih, sparse_blocksGrid_stillLife hL]

private theorem exists_coord_bound (L : List Coord) :
    ∃ R : Nat, ∀ p ∈ L, -(R : Int) ≤ p.1 ∧ p.1 ≤ (R : Int) ∧ -(R : Int) ≤ p.2 ∧ p.2 ≤ (R : Int) := by
  induction L with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a as ih =>
    rcases ih with ⟨R, hR⟩
    refine ⟨max R (max a.1.natAbs a.2.natAbs), fun p hp => ?_⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · omega
    · have := hR p hp'; omega

/-- **核心归纳定理（任意反对角序 `Sep9` 稀疏方块云的普遍滑翔机慢齐射湮灭）**：
    当块列表按 `x - y` 升序排列时，指向最西北块 `b` 的 SE 滑翔机整条西北入射射线自动满足
    `x - y ≤ (b.1 - b.2) - 5`，从而与一切剩余方块 `b'`（`b'.1 - b'.2 ≥ b.1 - b.2`）
    天然保持 `Sep3` 互不干涉！ -/
theorem sparseDiagSorted_glider_annihilation :
    ∀ (L : List Coord), SparseDiagSorted L → ∀ M : Int,
      ∃ (G : List Coord) (T₀ : Nat),
        GlidersSep6 G ∧
        (∀ q ∈ G, q.1 ≤ -M ∧ q.2 ≥ M) ∧
        (∀ p : Coord, evolve (overlayGrid (glidersGrid G) (blocksGrid L)) T₀ p = false)
  | [], _, _ => by
    refine ⟨[], 0, trivial, ?_, ?_⟩
    · intro q hq; cases hq
    · intro p; rfl
  | b :: bs, ⟨hb, hbs⟩, M => by
    have hL : SparseDiagSorted (b :: bs) := ⟨hb, hbs⟩
    rcases exists_coord_bound (b :: bs) with ⟨Rb, hRb⟩
    let K : Nat := M.natAbs + Rb + 10
    let qb : Coord := (b.1 - 4 - (K : Int), b.2 + 3 + (K : Int))
    let M_tail : Int := M.natAbs + (Rb : Int) + (K : Int) + 30
    rcases sparseDiagSorted_glider_annihilation bs hbs M_tail with ⟨G_bs, T_bs, hSep_bs, hNW_bs, hDead_bs⟩
    let D : Nat := K + 2
    let G_bs0 : List Coord := shiftGliders (-(D : Int)) G_bs
    let G : List Coord := qb :: G_bs0
    have hb_bnd := hRb b List.mem_cons_self
    have hSep_bs0 : GlidersSep6 G_bs0 := glidersSep6_shift (-(D : Int)) hSep_bs
    have hSep_G : GlidersSep6 G := by
      refine ⟨?_, hSep_bs0⟩
      intro q' hq'
      simp only [G_bs0, shiftGliders, List.mem_map] at hq'
      rcases hq' with ⟨r, hr, rfl⟩
      have hrNW := hNW_bs r hr
      dsimp only [Sep6, qb, D, M_tail, K] at hrNW ⊢; omega
    have hNW_G : ∀ q ∈ G, q.1 ≤ -M ∧ q.2 ≥ M := by
      intro q hq
      simp only [G, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · dsimp only [qb, K]; omega
      · simp only [G_bs0, shiftGliders, List.mem_map] at hq'
        rcases hq' with ⟨r, hr, rfl⟩
        have hrNW := hNW_bs r hr
        dsimp only [D, M_tail, K] at hrNW ⊢; omega
    refine ⟨G, 4 * D + T_bs, hSep_G, hNW_G, ?_⟩
    let active0 : Grid := overlayGrid (gliderGrid qb) (blocksGrid (b :: bs))
    have hsep1 : ∀ t : Nat, t < 4 * K → ∀ p₁ p₂ : Coord,
        evolve (gliderGrid qb) t p₁ = true → evolve (blocksGrid (b :: bs)) t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      rw [sparse_blocksGrid_evolve hL t] at h2
      have b1 := gliderGrid_tight_box qb t p₁ h1
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      simp only [p4BlockGrid, decide_eq_true_eq] at h2'
      have hdiag : b.1 - b.2 ≤ b'.1 - b'.2 := by
        simp only [List.mem_cons] at hb'
        rcases hb' with rfl | hb''
        · omega
        · exact (hb b' hb'').1
      -- 关键反对角线不等式：p₁.1 - p₁.2 ≤ (b.1 - b.2) - 5，而 p₂.1 - p₂.2 ≥ b'.1 - b'.2 ≥ b.1 - b.2，
      -- 故 (p₂.1 - p₁.1) - (p₂.2 - p₁.2) ≥ 5，由三角不等式立得 Sep3 p₁ p₂！
      dsimp only [Sep3, qb] at b1 ⊢; omega
    have hactive_4K : evolve active0 (4 * K) =
        overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (blocksGrid (b :: bs)) := by
      funext p
      rw [evolve_overlay_disjoint_sep hsep1 (4 * K) (Nat.le_refl _) p,
        gliderGrid_evolve_mul4 qb K, sparse_blocksGrid_evolve hL (4 * K)]
      congr 1; congr 1; dsimp only [qb]; apply Prod.ext <;> omega
    have hsep2 : ∀ t : Nat, t < 8 → ∀ p₁ p₂ : Coord,
        evolve (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) t p₁ = true →
        evolve (blocksGrid bs) t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      have hb1 := (glider_block_hit8 b).2 t (by omega) p₁ h1
      rw [sparse_blocksGrid_evolve hbs t] at h2
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      simp only [p4BlockGrid, decide_eq_true_eq] at h2'
      have hsep9 := (hb b' hb').2
      dsimp only [Sep9] at hsep9; dsimp only [Sep3]; omega
    have hassoc : overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (blocksGrid (b :: bs)) =
        overlayGrid (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) (blocksGrid bs) := by
      funext p; exact (Bool.or_assoc _ _ _).symm
    have hactive_4D : evolve active0 (4 * D) = blocksGrid bs := by
      funext p
      have h4D : 4 * D = 4 * K + 8 := by dsimp only [D]; omega
      rw [h4D, evolve_add, hactive_4K, hassoc,
        evolve_overlay_disjoint_sep hsep2 8 (Nat.le_refl 8) p]
      simp only [overlayGrid, (glider_block_hit8 b).1 p, sparse_blocksGrid_evolve hbs 8, Bool.false_or]
    have hactive_ymax : ∀ t : Nat, t < 4 * D → ∀ p : Coord,
        evolve active0 t p = true → p.2 ≤ (Rb : Int) + (K : Int) + 6 := by
      intro t ht p hp
      by_cases ht1 : t < 4 * K
      · rw [evolve_overlay_disjoint_sep hsep1 t (by omega) p] at hp
        simp only [overlayGrid, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · have b1 := gliderGrid_tight_box qb t p h1
          dsimp only [qb] at b1; omega
        · rw [sparse_blocksGrid_evolve hL t] at h2
          rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
          have hb'bnd := hRb b' hb'
          simp only [p4BlockGrid, decide_eq_true_eq] at h2'; omega
      · have hsplit : t = 4 * K + (t - 4 * K) := by omega
        have ht2 : t - 4 * K < 8 := by dsimp only [D] at ht; omega
        rw [hsplit, evolve_add, hactive_4K, hassoc,
          evolve_overlay_disjoint_sep hsep2 (t - 4 * K) (by omega) p] at hp
        simp only [overlayGrid, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · have hb1 := (glider_block_hit8 b).2 (t - 4 * K) (by omega) p h1; omega
        · rw [sparse_blocksGrid_evolve hbs (t - 4 * K)] at h2
          rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
          have hb'bnd := hRb b' (List.mem_cons_of_mem b hb')
          simp only [p4BlockGrid, decide_eq_true_eq] at h2'; omega
    have hrearr : overlayGrid (glidersGrid G) (blocksGrid (b :: bs)) =
        overlayGrid (glidersGrid G_bs0) active0 := by
      funext p
      simp only [G, glidersGrid, active0, overlayGrid]
      cases gliderGrid qb p <;> cases glidersGrid G_bs0 p <;> cases blocksGrid (b :: bs) p <;> rfl
    have hsep_main : ∀ t : Nat, t < 4 * D → ∀ p₁ p₂ : Coord,
        evolve (glidersGrid G_bs0) t p₁ = true → evolve active0 t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      rcases glidersGrid_tight_box_mem hSep_bs0 t p₁ h1 with ⟨q', hq', h1'⟩
      have b1 := gliderGrid_tight_box q' t p₁ h1'
      have hy2 := hactive_ymax t ht p₂ h2
      simp only [G_bs0, shiftGliders, List.mem_map] at hq'
      rcases hq' with ⟨r, hr, rfl⟩
      have hrNW := hNW_bs r hr
      dsimp only [Sep3, D, M_tail] at b1 hrNW ⊢; omega
    have hstep4D : evolve (overlayGrid (glidersGrid G) (blocksGrid (b :: bs))) (4 * D) =
        overlayGrid (glidersGrid G_bs) (blocksGrid bs) := by
      funext p
      rw [hrearr, evolve_overlay_disjoint_sep hsep_main (4 * D) (Nat.le_refl _) p,
        glidersGrid_evolve_mul4 hSep_bs0 D, hactive_4D]
      have hsh : shiftGliders (D : Int) G_bs0 = G_bs := by
        simp only [G_bs0, shiftGliders, List.map_map]
        have hid : ((fun q : Coord => (q.1 + (D : Int), q.2 - (D : Int))) ∘
            (fun q : Coord => (q.1 + -(D : Int), q.2 - -(D : Int)))) = id := by
          funext ⟨x, y⟩; simp only [Function.comp_apply, id_eq]; apply Prod.ext <;> omega
        rw [hid, List.map_id]
      rw [hsh]
    intro p
    rw [evolve_add, hstep4D]
    exact hDead_bs p

/-- **主定理 1（任意非周期稀疏 `2×2` 方块云的真有限支撑全平面湮灭定理）**：
    对**任意**有限坐标集合 `L`（无晶格、无周期、无顺序假设！仅要求两两 `Sep9` 分离），
    任何匹配 `blocksGrid L` 的有限种子均存在真有限支撑全平面湮灭器！ -/
theorem any_sparse_block_cloud_finiteSupport_annihilable (L : List Coord)
    (hSep : PairwiseSep9 L) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid L)) :
    ∃ (c : Grid) (R T₀ : Nat),
      MatchesSeed seed c ∧
      (∀ p : Coord, ¬ InBox R p → c p = false) ∧
      (∀ p : Coord, evolve c T₀ p = false) := by
  let Ls := sortByDiag L
  have hLs_sort : SparseDiagSorted Ls := sparseDiagSorted_sortByDiag hSep
  have hLs_eq : blocksGrid Ls = blocksGrid L := blocksGrid_sortByDiag L
  rcases exists_coord_bound seed.domain with ⟨Rs, hRs⟩
  rcases exists_coord_bound Ls with ⟨Rb, hRb⟩
  let M : Int := (Rs : Int) + 10
  rcases sparseDiagSorted_glider_annihilation Ls hLs_sort M with ⟨G, T₀, hSepG, hNW, hDead⟩
  rcases exists_coord_bound G with ⟨Rg, hRg⟩
  let R : Nat := Rg + Rb + 10
  let c : Grid := overlayGrid (glidersGrid G) (blocksGrid Ls)
  refine ⟨c, R, T₀, ?_, ?_, hDead⟩
  · intro p hp
    have hgl0 : glidersGrid G p = false := by
      cases hv : glidersGrid G p with
      | false => rfl
      | true =>
        exfalso
        rcases glidersGrid_tight_box_mem hSepG 0 p hv with ⟨q, hq, hq0⟩
        have hb := gliderGrid_tight_box q 0 p hq0
        have hqNW := hNW q hq
        have hpR := hRs p hp
        simp only [Nat.zero_div] at hb
        dsimp only [M] at hqNW; omega
    simp only [c, overlayGrid, hgl0, Bool.false_or, hLs_eq]
    exact hmatch p hp
  · intro p hout
    cases hv : c p with
    | false => rfl
    | true =>
      exfalso; apply hout
      simp only [c, overlayGrid, Bool.or_eq_true] at hv
      rcases hv with hg | hb
      · rcases glidersGrid_tight_box_mem hSepG 0 p hg with ⟨q, hq, hq0⟩
        have hbox := gliderGrid_tight_box q 0 p hq0
        have hqR := hRg q hq
        simp only [Nat.zero_div] at hbox
        dsimp only [InBox, R]; omega
      · rcases blocksGrid_live_mem hb with ⟨b, hbmem, hbp⟩
        have hbR := hRb b hbmem
        simp only [p4BlockGrid, decide_eq_true_eq] at hbp
        dsimp only [InBox, R]; omega

theorem any_sparse_block_cloud_reignitable_at (L : List Coord) (hSep : PairwiseSep9 L)
    (seed : FiniteSeed) (hmatch : MatchesSeed seed (blocksGrid L)) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true :=
  finiteSupport_annihilation_reignitable_at seed (any_sparse_block_cloud_finiteSupport_annihilable L hSep seed hmatch)

theorem no_sparse_block_cloud_superstable (L : List Coord) (hSep : PairwiseSep9 L)
    (seed : FiniteSeed) (hmatch : MatchesSeed seed (blocksGrid L)) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (any_sparse_block_cloud_finiteSupport_annihilable L hSep seed hmatch)

theorem no_sparse_block_cloud_deadCore (L : List Coord) (hSep : PairwiseSep9 L)
    (seed : FiniteSeed) (hmatch : MatchesSeed seed (blocksGrid L)) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (any_sparse_block_cloud_finiteSupport_annihilable L hSep seed hmatch)

theorem no_sparse_block_cloud_blackHole (L : List Coord) (hSep : PairwiseSep9 L)
    (seed : FiniteSeed) (hmatch : MatchesSeed seed (blocksGrid L)) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (any_sparse_block_cloud_finiteSupport_annihilable L hSep seed hmatch)

/-! ### 第二部分：`≤ 2` 细胞 1 步全灭 与 `≤ 4` 细胞普遍有界/周期 `≤ 2` 定理（5 细胞滑翔机最小质量） -/

/-- `p` 的 8 个 Moore 邻格列表。 -/
def moore8 (p : Coord) : List Coord :=
  [coordAdd p (-1, -1), coordAdd p (-1, 0), coordAdd p (-1, 1),
   coordAdd p (0, -1),                      coordAdd p (0, 1),
   coordAdd p (1, -1),  coordAdd p (1, 0),  coordAdd p (1, 1)]

private theorem moore8_nodup (p : Coord) : (moore8 p).Nodup := by
  rcases p with ⟨x, y⟩
  simp only [moore8, coordAdd, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, Prod.mk.injEq, List.nodup_nil, and_true, not_false_eq_true]
  repeat' (first | constructor | omega)

private theorem filter_cons_len (g : Grid) (a : Coord) (L : List Coord) :
    ((a :: L).filter g).length = boolToNat (g a) + (L.filter g).length := by
  simp only [List.filter_cons]
  cases g a <;> simp [boolToNat] <;> omega

private theorem liveNeighbors_eq_countP_moore8 (g : Grid) (p : Coord) :
    liveNeighbors g p = ((moore8 p).filter g).length := by
  unfold liveNeighbors moore8
  simp only [filter_cons_len, List.filter_nil, List.length_nil]
  omega

private theorem nodup_subset_len_le :
    ∀ {A B : List Coord}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hlen : (B.erase a).length + 1 = B.length := by
      have h1 := List.length_erase_of_mem haB
      have hpos : 1 ≤ B.length := by
        cases B with
        | nil => cases haB
        | cons _ _ => simp
      omega
    have has : ∀ x ∈ as, x ∈ B.erase a := fun x hx => by
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_subset_len_le hnd.2 has
    simp only [List.length_cons]; omega

private theorem list_filter_length_le_two {L : List Coord} (hnd : L.Nodup) (f : Coord → Bool)
    (p₁ p₂ : Coord) (hsub : ∀ q ∈ L, f q = true → q = p₁ ∨ q = p₂) :
    (L.filter f).length ≤ 2 := by
  have hndf : (L.filter f).Nodup := hnd.filter f
  have hsub2 : ∀ q ∈ L.filter f, q ∈ [p₁, p₂] := by
    intro q hq
    rcases List.mem_filter.mp hq with ⟨hqL, hfq⟩
    rcases hsub q hqL hfq with rfl | rfl <;> simp
  exact nodup_subset_len_le hndf hsub2

private theorem list_filter_length_le_one {L : List Coord} (hnd : L.Nodup) (f : Coord → Bool)
    (p₁ : Coord) (hsub : ∀ q ∈ L, f q = true → q = p₁) :
    (L.filter f).length ≤ 1 := by
  have hndf : (L.filter f).Nodup := hnd.filter f
  cases h : L.filter f with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [h, List.nodup_cons] at hndf
      have ha : a ∈ L.filter f := by rw [h]; exact List.mem_cons_self
      have hb : b ∈ L.filter f := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
      rcases List.mem_filter.mp ha with ⟨haL, hfa⟩
      rcases List.mem_filter.mp hb with ⟨hbL, hfb⟩
      have heqa := hsub a haL hfa
      have heqb := hsub b hbL hfb
      subst heqa; subst heqb
      exact False.elim (hndf.1 List.mem_cons_self)

private theorem not_mem_moore8_self (p : Coord) : p ∉ moore8 p := by
  rcases p with ⟨x, y⟩
  simp only [moore8, coordAdd, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]
  omega

/-- **主定理 2（至多 2 活细胞格局 1 步全平面归零）**：
    无穷平面上任何活细胞数 `≤ 2` 的格局在 1 步演化后必全平面严格为死！ -/
theorem pop_le2_step_empty (g : Grid) (p₁ p₂ : Coord)
    (hsupp : ∀ p : Coord, g p = true → p = p₁ ∨ p = p₂) :
    ∀ p : Coord, step g p = false := by
  intro p
  unfold step
  cases hgp : g p with
  | false =>
    have hle2 : liveNeighbors g p ≤ 2 := by
      rw [liveNeighbors_eq_countP_moore8]
      exact list_filter_length_le_two (moore8_nodup p) g p₁ p₂ (fun q _ hq => hsupp q hq)
    have : liveNeighbors g p = 0 ∨ liveNeighbors g p = 1 ∨ liveNeighbors g p = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> rfl
  | true =>
    have hself := hsupp p hgp
    have hle1 : liveNeighbors g p ≤ 1 := by
      rw [liveNeighbors_eq_countP_moore8]
      rcases hself with rfl | rfl
      · exact list_filter_length_le_one (moore8_nodup p) g p₂ (fun q hqM hqg => by
          rcases hsupp q hqg with rfl | rfl
          · exact False.elim (not_mem_moore8_self q hqM)
          · rfl)
      · exact list_filter_length_le_one (moore8_nodup p) g p₁ (fun q hqM hqg => by
          rcases hsupp q hqg with rfl | rfl
          · rfl
          · exact False.elim (not_mem_moore8_self q hqM))
    have : liveNeighbors g p = 0 ∨ liveNeighbors g p = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl

/-- `p` 及其 8 个 Moore 邻格的 9 格列表。 -/
def nbrs9 (p : Coord) : List Coord :=
  p :: moore8 p

def listGrid (L : List Coord) : Grid :=
  fun p => L.contains p

def sameCoordSet (A B : List Coord) : Bool :=
  A.all (fun x => B.contains x) && B.all (fun x => A.contains x)

private theorem listGrid_eq_of_sameCoordSet {A B : List Coord} (h : sameCoordSet A B = true) :
    listGrid A = listGrid B := by
  simp only [sameCoordSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [listGrid, List.contains_iff_mem]
  exact ⟨h.1 p, h.2 p⟩

/-! #### 15×15 流式位板快速模拟器（零 `eraseDups`，纯 `Nat` 整除取模，提速百倍！） -/

private def b15Bit (r : Nat) (i : Nat) : Bool :=
  (r / 2 ^ i) % 2 == 1

private def b15Row : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => b15Row as n

private def b15Grid (B : List Nat) : Grid :=
  fun p =>
    if -7 ≤ p.1 ∧ p.1 ≤ 7 ∧ -7 ≤ p.2 ∧ p.2 ≤ 7 then
      b15Bit (b15Row B (p.2 + 7).toNat) (p.1 + 7).toNat
    else false

private def b15Pop3 (v : Nat) : Nat :=
  (v % 2) + ((v / 2) % 2) + ((v / 4) % 2)

private def b15Pop3NoMid (v : Nat) : Nat :=
  (v % 2) + ((v / 4) % 2)

private def stepRow15Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, rm, r0, rp =>
      let live : Bool := ((r0 / 2) % 2) == 1
      let nbrs : Nat := b15Pop3 (rm % 8) + b15Pop3NoMid (r0 % 8) + b15Pop3 (rp % 8)
      (if lifeRule live nbrs then 1 else 0) + 2 * stepRow15Aux k (rm / 2) (r0 / 2) (rp / 2)

private def stepRow15 (rm r0 rp : Nat) : Nat :=
  if rm == 0 && r0 == 0 && rp == 0 then 0 else 2 * stepRow15Aux 13 rm r0 rp

private def stepBoard15Mid : List Nat → List Nat
  | rm :: r0 :: rp :: rest => stepRow15 rm r0 rp :: stepBoard15Mid (r0 :: rp :: rest)
  | _ => []

private def stepBoard15 (B : List Nat) : List Nat :=
  0 :: stepBoard15Mid B ++ [0]

private def b15PadOK (B : List Nat) : Bool :=
  B.length == 15 &&
  b15Row B 0 == 0 && b15Row B 1 == 0 &&
  b15Row B 13 == 0 && b15Row B 14 == 0 &&
  B.all (fun r => (r % 4 == 0) && (r / 8192 == 0))

private def b15SetRow : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, mask, r :: rs => (if (r / mask) % 2 == 0 then r + mask else r) :: rs
  | j + 1, mask, r :: rs => r :: b15SetRow j mask rs

private def b15Empty : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def b15OfCoords (L : List Coord) : List Nat :=
  L.foldl (fun B p =>
    if -7 ≤ p.1 ∧ p.1 ≤ 7 ∧ -7 ≤ p.2 ∧ p.2 ≤ 7 then
      b15SetRow (p.2 + 7).toNat (2 ^ (p.1 + 7).toNat) B
    else B) b15Empty

private theorem b15Bit_div2 (r k : Nat) : b15Bit (r / 2) k = b15Bit r (k + 1) := by
  simp only [b15Bit, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem boolToNat_b15Bit (r i : Nat) : boolToNat (b15Bit r i) = (r / 2 ^ i) % 2 := by
  unfold b15Bit
  have h : (r / 2 ^ i) % 2 = 0 ∨ (r / 2 ^ i) % 2 = 1 := by omega
  rcases h with h0 | h0 <;> simp [h0, boolToNat]

private theorem b15Bit_stepRow15Aux :
    ∀ (cols rm r0 rp k : Nat), k < cols →
      b15Bit (stepRow15Aux cols rm r0 rp) k =
      lifeRule (b15Bit r0 (k + 1))
        (boolToNat (b15Bit rm k) + boolToNat (b15Bit rm (k + 1)) + boolToNat (b15Bit rm (k + 2)) +
         boolToNat (b15Bit r0 k) + boolToNat (b15Bit r0 (k + 2)) +
         boolToNat (b15Bit rp k) + boolToNat (b15Bit rp (k + 1)) + boolToNat (b15Bit rp (k + 2)))
  | 0, _, _, _, _, hk => by omega
  | cols + 1, rm, r0, rp, k, hk => by
    cases k with
    | zero =>
      simp only [stepRow15Aux, boolToNat_b15Bit]
      simp only [b15Bit, Nat.zero_add, Nat.pow_zero, Nat.div_one, Nat.pow_one,
        show (2 : Nat) ^ 2 = 4 by decide]
      have harg : b15Pop3 (rm % 8) + b15Pop3NoMid (r0 % 8) + b15Pop3 (rp % 8) =
          rm % 2 + rm / 2 % 2 + rm / 4 % 2 + r0 % 2 + r0 / 4 % 2 +
          rp % 2 + rp / 2 % 2 + rp / 4 % 2 := by
        unfold b15Pop3 b15Pop3NoMid; omega
      simp only [harg]
      cases lifeRule (r0 / 2 % 2 == 1) _ <;> simp <;> omega
    | succ m =>
      simp only [stepRow15Aux]
      have hdiv : ((if lifeRule ((r0 / 2) % 2 == 1)
            (b15Pop3 (rm % 8) + b15Pop3NoMid (r0 % 8) + b15Pop3 (rp % 8)) then 1 else 0) +
            2 * stepRow15Aux cols (rm / 2) (r0 / 2) (rp / 2)) / 2 =
          stepRow15Aux cols (rm / 2) (r0 / 2) (rp / 2) := by
        cases lifeRule _ _ <;> simp <;> omega
      rw [← b15Bit_div2, hdiv]
      have ih := b15Bit_stepRow15Aux cols (rm / 2) (r0 / 2) (rp / 2) m (by omega)
      simpa only [b15Bit_div2] using ih

private theorem b15Bit_stepRow15 (rm r0 rp k : Nat) (hk : k < 13) :
    b15Bit (stepRow15 rm r0 rp) (k + 1) =
    lifeRule (b15Bit r0 (k + 1))
      (boolToNat (b15Bit rm k) + boolToNat (b15Bit rm (k + 1)) + boolToNat (b15Bit rm (k + 2)) +
       boolToNat (b15Bit r0 k) + boolToNat (b15Bit r0 (k + 2)) +
       boolToNat (b15Bit rp k) + boolToNat (b15Bit rp (k + 1)) + boolToNat (b15Bit rp (k + 2))) := by
  unfold stepRow15
  cases hz : (rm == 0 && r0 == 0 && rp == 0) with
  | true =>
    simp only [↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
    simp [b15Bit, boolToNat, lifeRule]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (2 * stepRow15Aux 13 rm r0 rp) / 2 = stepRow15Aux 13 rm r0 rp := by omega
    rw [← b15Bit_div2, hmul]
    exact b15Bit_stepRow15Aux 13 rm r0 rp k hk

private theorem b15Row_oob : ∀ (B : List Nat) (j : Nat), B.length ≤ j → b15Row B j = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: as, j + 1, h => b15Row_oob as j (by simp at h; omega)

private theorem b15Row_mem : ∀ (B : List Nat) (j : Nat), j < B.length → b15Row B j ∈ B
  | [], _, h => by simp at h
  | a :: _, 0, _ => List.mem_cons_self
  | a :: as, j + 1, h => List.mem_cons_of_mem a (b15Row_mem as j (by simp at h; omega))

private theorem b15Row_pad_zero {B : List Nat} (hpad : b15PadOK B = true) (j : Nat) :
    (j ≤ 1 ∨ j ≥ 13) → b15Row B j = 0 := by
  simp only [b15PadOK, Bool.and_eq_true, beq_iff_eq] at hpad
  rcases hpad with ⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h13⟩, h14⟩, _⟩
  intro hj
  rcases hj with hlo | hhi
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · by_cases he13 : j = 13
    · rw [he13]; exact h13
    · by_cases he14 : j = 14
      · rw [he14]; exact h14
      · exact b15Row_oob B j (by omega)

private theorem b15Row_mem_pad {B : List Nat} (hpad : b15PadOK B = true) (j : Nat) :
    b15Row B j % 4 = 0 ∧ b15Row B j / 8192 = 0 := by
  simp only [b15PadOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpad
  rcases hpad with ⟨_, hall⟩
  by_cases hj : j < B.length
  · exact hall (b15Row B j) (b15Row_mem B j hj)
  · rw [b15Row_oob B j (by omega)]; exact ⟨rfl, rfl⟩

private theorem b15Grid_outside_box5 {B : List Nat} (hpad : b15PadOK B = true) (p : Coord)
    (hout : p.1 < -5 ∨ p.1 > 5 ∨ p.2 < -5 ∨ p.2 > 5) : b15Grid B p = false := by
  unfold b15Grid
  split
  · rename_i hin
    by_cases hy : p.2 < -5 ∨ p.2 > 5
    · rw [b15Row_pad_zero hpad (p.2 + 7).toNat (by omega)]; unfold b15Bit; simp
    · have hrow := b15Row_mem_pad hpad (p.2 + 7).toNat
      unfold b15Bit
      by_cases hxlo : (p.1 + 7).toNat ≤ 1
      · have : (p.1 + 7).toNat = 0 ∨ (p.1 + 7).toNat = 1 := by omega
        rcases this with h | h <;> rw [h] <;> simp <;> omega
      · have hxhi : (p.1 + 7).toNat ≥ 13 := by omega
        have hpow : 8192 ≤ 2 ^ (p.1 + 7).toNat := by
          have h13 : 2 ^ 13 = 8192 := by decide
          rw [← h13]; exact Nat.pow_le_pow_right (by omega) hxhi
        have hlt : b15Row B (p.2 + 7).toNat < 2 ^ (p.1 + 7).toNat := by omega
        rw [Nat.div_eq_of_lt hlt]; rfl
  · rfl

private theorem b15Row_stepBoard15Mid :
    ∀ (B : List Nat) (j : Nat), j + 2 < B.length →
      b15Row (stepBoard15Mid B) j = stepRow15 (b15Row B j) (b15Row B (j + 1)) (b15Row B (j + 2))
  | [], _, hj => by simp at hj
  | [_], _, hj => by simp at hj
  | [_, _], _, hj => by simp at hj; omega
  | rm :: r0 :: rp :: rest, j, hj => by
    cases j with
    | zero => rfl
    | succ m =>
      have hm : m + 2 < (r0 :: rp :: rest).length := by simp only [List.length_cons] at hj ⊢; omega
      exact b15Row_stepBoard15Mid (r0 :: rp :: rest) m hm

private theorem b15Row_append_left : ∀ (A B : List Nat) (j : Nat), j < A.length →
    b15Row (A ++ B) j = b15Row A j
  | [], _, _, hj => by simp at hj
  | a :: _, _, 0, _ => rfl
  | _ :: as, B, j + 1, hj => b15Row_append_left as B j (by simp at hj; omega)

private theorem len_stepBoard15Mid : ∀ (B : List Nat), (stepBoard15Mid B).length = B.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: r0 :: rp :: rest => by
    simp only [stepBoard15Mid, List.length_cons, len_stepBoard15Mid (r0 :: rp :: rest)]
    omega

private theorem b15Grid_stepBoard15 {B : List Nat}
    (hpadB : b15PadOK B = true) (hpadN : b15PadOK (stepBoard15 B) = true) :
    b15Grid (stepBoard15 B) = step (b15Grid B) := by
  have hlenB : B.length = 15 := by
    simp only [b15PadOK, Bool.and_eq_true, beq_iff_eq] at hpadB; exact hpadB.1.1.1.1.1
  funext ⟨x, y⟩
  by_cases hin : -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6
  · let j : Nat := (y + 6).toNat
    let k : Nat := (x + 6).toNat
    have hj : j < 13 := by omega
    have hk : k < 13 := by omega
    have hrowN : b15Row (stepBoard15 B) (j + 1) =
        stepRow15 (b15Row B j) (b15Row B (j + 1)) (b15Row B (j + 2)) := by
      unfold stepBoard15
      change b15Row (stepBoard15Mid B ++ [0]) j = _
      rw [b15Row_append_left _ _ j (by rw [len_stepBoard15Mid, hlenB]; omega)]
      exact b15Row_stepBoard15Mid B j (by omega)
    have hbg : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        b15Grid B (x + dx, y + dy) = b15Bit (b15Row B (y + dy + 7).toNat) (x + dx + 7).toNat := by
      intro dx dy _ _ _ _
      have hc : -7 ≤ x + dx ∧ x + dx ≤ 7 ∧ -7 ≤ y + dy ∧ y + dy ≤ 7 := by omega
      unfold b15Grid; simp only [hc, and_self, ↓reduceIte]
    have hbgN : b15Grid (stepBoard15 B) (x, y) = b15Bit (b15Row (stepBoard15 B) (j + 1)) (k + 1) := by
      have hc : -7 ≤ x ∧ x ≤ 7 ∧ -7 ≤ y ∧ y ≤ 7 := by omega
      unfold b15Grid; simp only [hc, and_self, ↓reduceIte]
      have h1 : (y + 7).toNat = j + 1 := by omega
      have h2 : (x + 7).toNat = k + 1 := by omega
      rw [h1, h2]
    have hbg0 : b15Grid B (x, y) = b15Bit (b15Row B (j + 1)) (k + 1) := by
      have hc : -7 ≤ x ∧ x ≤ 7 ∧ -7 ≤ y ∧ y ≤ 7 := by omega
      unfold b15Grid; simp only [hc, and_self, ↓reduceIte]
      have h1 : (y + 7).toNat = j + 1 := by omega
      have h2 : (x + 7).toNat = k + 1 := by omega
      rw [h1, h2]
    rw [hbgN, hrowN, b15Bit_stepRow15 _ _ _ k hk]
    unfold step liveNeighbors
    simp only [coordAdd, hbg0,
      hbg (-1) (-1) (by omega) (by omega) (by omega) (by omega),
      hbg (-1) 0 (by omega) (by omega) (by omega) (by omega),
      hbg (-1) 1 (by omega) (by omega) (by omega) (by omega),
      hbg 0 (-1) (by omega) (by omega) (by omega) (by omega),
      hbg 0 1 (by omega) (by omega) (by omega) (by omega),
      hbg 1 (-1) (by omega) (by omega) (by omega) (by omega),
      hbg 1 0 (by omega) (by omega) (by omega) (by omega),
      hbg 1 1 (by omega) (by omega) (by omega) (by omega),
      show (x + -1 + 7).toNat = k by omega,
      show (x + 0 + 7).toNat = k + 1 by omega,
      show (x + 1 + 7).toNat = k + 2 by omega,
      show (y + -1 + 7).toNat = j by omega,
      show (y + 0 + 7).toNat = j + 1 by omega,
      show (y + 1 + 7).toNat = j + 2 by omega]
    congr 1; omega
  · rw [step_uniform_neighborhood (b15Grid B) (x, y) false (fun dx dy _ _ _ _ =>
      b15Grid_outside_box5 hpadB (coordAdd (x, y) (dx, dy)) (by dsimp only [coordAdd]; omega))]
    exact b15Grid_outside_box5 hpadN (x, y) (by omega)

/-- 闭图单节点验证：字面量位板 `sparseAshBoard k` 合法且单步精确映至 `sparseAshBoard (sparseAshNext k)`。 -/
private def checkGraphNode (k : Nat) : Bool :=
  let B := sparseAshBoard k
  let nk := sparseAshNext k
  decide (nk < sparseAshPoolSize) && b15PadOK B && (stepBoard15 B == sparseAshBoard nk)

private def checkGraphChunk (lo n : Nat) : Bool :=
  (List.range n).all fun d => checkGraphNode (lo + d)

private theorem checkGraph_0 : checkGraphChunk 0   114 = true := by decide
private theorem checkGraph_1 : checkGraphChunk 114 114 = true := by decide
private theorem checkGraph_2 : checkGraphChunk 228 114 = true := by decide
private theorem checkGraph_3 : checkGraphChunk 342 114 = true := by decide
private theorem checkGraph_4 : checkGraphChunk 456 114 = true := by decide
private theorem checkGraph_5 : checkGraphChunk 570 114 = true := by decide
private theorem checkGraph_6 : checkGraphChunk 684 114 = true := by decide
private theorem checkGraph_7 : checkGraphChunk 798 114 = true := by decide

private theorem checkGraph_all (k : Nat) (hk : k < sparseAshPoolSize) :
    sparseAshNext k < sparseAshPoolSize ∧
    b15PadOK (sparseAshBoard k) = true ∧
    stepBoard15 (sparseAshBoard k) = sparseAshBoard (sparseAshNext k) := by
  have hnode : checkGraphNode k = true := by
    have hchk : ∀ lo : Nat, checkGraphChunk lo 114 = true → lo ≤ k → k < lo + 114 → checkGraphNode k = true := by
      intro lo hc h1 h2
      have hd := List.all_eq_true.mp hc (k - lo) (List.mem_range.mpr (by omega))
      rwa [show lo + (k - lo) = k by omega] at hd
    change k < 912 at hk
    by_cases h0 : k < 114
    · exact hchk 0 checkGraph_0 (by omega) h0
    · by_cases h1 : k < 228
      · exact hchk 114 checkGraph_1 (by omega) h1
      · by_cases h2 : k < 342
        · exact hchk 228 checkGraph_2 (by omega) h2
        · by_cases h3 : k < 456
          · exact hchk 342 checkGraph_3 (by omega) h3
          · by_cases h4 : k < 570
            · exact hchk 456 checkGraph_4 (by omega) h4
            · by_cases h5 : k < 684
              · exact hchk 570 checkGraph_5 (by omega) h5
              · by_cases h6 : k < 798
                · exact hchk 684 checkGraph_6 (by omega) h6
                · exact hchk 798 checkGraph_7 (by omega) (by omega)
  simp only [checkGraphNode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
  exact ⟨hnode.1.1, hnode.1.2, hnode.2⟩

private def iterNext : Nat → Nat → Nat
  | 0, k => k
  | t + 1, k => sparseAshNext (iterNext t k)

private theorem iterNext_spec (k : Nat) (hk : k < sparseAshPoolSize) :
    ∀ t : Nat, iterNext t k < sparseAshPoolSize ∧
      evolve (b15Grid (sparseAshBoard k)) t = b15Grid (sparseAshBoard (iterNext t k)) := by
  intro t
  induction t with
  | zero => exact ⟨hk, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hlt, hev⟩
    rcases checkGraph_all (iterNext m k) hlt with ⟨hnlt, hpad, hstep⟩
    have hpadN := (checkGraph_all (sparseAshNext (iterNext m k)) hnlt).2.1
    refine ⟨hnlt, ?_⟩
    change step (evolve (b15Grid (sparseAshBoard k)) m) = b15Grid (sparseAshBoard (sparseAshNext (iterNext m k)))
    rw [hev, ← hstep]
    exact (b15Grid_stepBoard15 hpad (by rw [hstep]; exact hpadN)).symm

private def checkP2Chunk (lo n : Nat) : Bool :=
  (List.range n).all fun d => iterNext 2 (iterNext 11 (lo + d)) == iterNext 11 (lo + d)

private theorem graph_all_p2_c0 : checkP2Chunk 0   128 = true := by decide
private theorem graph_all_p2_c1 : checkP2Chunk 128 128 = true := by decide
private theorem graph_all_p2_c2 : checkP2Chunk 256 128 = true := by decide
private theorem graph_all_p2_c3 : checkP2Chunk 384 128 = true := by decide
private theorem graph_all_p2_c4 : checkP2Chunk 512 128 = true := by decide
private theorem graph_all_p2_c5 : checkP2Chunk 640 128 = true := by decide
private theorem graph_all_p2_c6 : checkP2Chunk 768 128 = true := by decide
private theorem graph_all_p2_c7 : checkP2Chunk 896 16  = true := by decide

private theorem graph_all_p2_at11 (k : Nat) (hk : k < sparseAshPoolSize) :
    iterNext 2 (iterNext 11 k) = iterNext 11 k := by
  change k < 912 at hk
  have hchunk : ∀ lo n : Nat, checkP2Chunk lo n = true → lo ≤ k → k < lo + n →
      iterNext 2 (iterNext 11 k) = iterNext 11 k := fun lo n hc h1 h2 => by
    have h := List.all_eq_true.mp hc (k - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (k - lo) = k := by omega
    rw [heq] at h; exact beq_iff_eq.mp h
  by_cases h0 : k < 128
  · exact hchunk 0 128 graph_all_p2_c0 (by omega) (by omega)
  · by_cases h1 : k < 256
    · exact hchunk 128 128 graph_all_p2_c1 (by omega) (by omega)
    · by_cases h2 : k < 384
      · exact hchunk 256 128 graph_all_p2_c2 (by omega) (by omega)
      · by_cases h3 : k < 512
        · exact hchunk 384 128 graph_all_p2_c3 (by omega) (by omega)
        · by_cases h4 : k < 640
          · exact hchunk 512 128 graph_all_p2_c4 (by omega) (by omega)
          · by_cases h5 : k < 768
            · exact hchunk 640 128 graph_all_p2_c5 (by omega) (by omega)
            · by_cases h6 : k < 896
              · exact hchunk 768 128 graph_all_p2_c6 (by omega) (by omega)
              · exact hchunk 896 16 graph_all_p2_c7 (by omega) (by omega)

private theorem iterNext_add (a b k : Nat) : iterNext (a + b) k = iterNext b (iterNext a k) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change sparseAshNext (iterNext (a + m) k) = sparseAshNext (iterNext m (iterNext a k))
    rw [ih]

private theorem graph_node_stabilizes (k : Nat) (hk : k < sparseAshPoolSize) :
    (∀ t : Nat, ∀ p : Coord, evolve (b15Grid (sparseAshBoard k)) t p = true →
      -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5) ∧
    (∀ t : Nat, t ≥ 11 → evolve (b15Grid (sparseAshBoard k)) (t + 2) = evolve (b15Grid (sparseAshBoard k)) t) := by
  constructor
  · intro t p hp
    rcases iterNext_spec k hk t with ⟨hlt, hev⟩
    rw [hev] at hp
    have hpad := (checkGraph_all (iterNext t k) hlt).2.1
    exact Classical.byContradiction fun hout => by
      have := b15Grid_outside_box5 hpad p (by omega); rw [this] at hp; cases hp
  · intro t ht
    have h11 : iterNext 2 (iterNext 11 k) = iterNext 11 k :=
      graph_all_p2_at11 k hk
    have hit_eq : iterNext (t + 2) k = iterNext t k := by
      have hsp1 : t = 11 + (t - 11) := by omega
      have hsp2 : t + 2 = (11 + 2) + (t - 11) := by omega
      rw [hsp2, iterNext_add, iterNext_add 11 2 k, h11, ← iterNext_add, ← hsp1]
    rw [(iterNext_spec k hk (t + 2)).2, (iterNext_spec k hk t).2, hit_eq]

/-- `[-1, 1]²` 中全部 16 个 `D₄` 规范 3-细胞子集。 -/
private def canonS3 : List (List Coord) := [
  [(-1, -1), (-1, 0), (-1, 1)],
  [(-1, -1), (-1, 0), (0, -1)],
  [(-1, -1), (-1, 0), (0, 0)],
  [(-1, -1), (-1, 0), (0, 1)],
  [(-1, -1), (-1, 0), (1, -1)],
  [(-1, -1), (-1, 0), (1, 0)],
  [(-1, -1), (-1, 0), (1, 1)],
  [(-1, -1), (-1, 1), (0, 0)],
  [(-1, -1), (-1, 1), (1, -1)],
  [(-1, -1), (-1, 1), (1, 0)],
  [(-1, -1), (0, 0), (0, 1)],
  [(-1, -1), (0, 0), (1, 1)],
  [(-1, -1), (0, 1), (1, 0)],
  [(-1, 0), (0, -1), (0, 0)],
  [(-1, 0), (0, -1), (0, 1)],
  [(-1, 0), (0, 0), (1, 0)]
]

private def allD4 : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipDiag, .flipAntiDiag]

private def box1List : List Coord :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]

private def box3List : List Coord :=
  ([-3, -2, -1, 0, 1, 2, 3] : List Int).flatMap fun x =>
    ([-3, -2, -1, 0, 1, 2, 3] : List Int).map fun y => (x, y)

private def box1Idx (p : Coord) : Nat :=
  ((p.1 + 1) * 3 + (p.2 + 1)).toNat

private def box1Bit (p : Coord) : Nat :=
  2 ^ box1Idx p

/-- 纯内核 84-有序三元组显式见证验证（仅 84 次 `sameCoordSet`，秒级通过内核！）。 -/
private theorem canonS3_covers_box1_ord :
    box1List.all (fun a => box1List.all (fun b => box1List.all (fun c =>
      if !(Nat.blt (box1Idx a) (box1Idx b) && Nat.blt (box1Idx b) (box1Idx c)) then true
      else
        let w := canonS3WitnessMask (box1Bit a + box1Bit b + box1Bit c)
        decide (w.2 < 16) && sameCoordSet [D4.apply w.1 a, D4.apply w.1 b, D4.apply w.1 c] (canonS3.getD w.2 [])))) = true := by
  decide

private def b15Box3PadOK (B : List Nat) : Bool :=
  b15PadOK B &&
  b15Row B 2 == 0 && b15Row B 3 == 0 &&
  b15Row B 11 == 0 && b15Row B 12 == 0 &&
  B.all (fun r => (r % 16 == 0) && (r / 2048 == 0))

private theorem b15Grid_outside_box3 {B : List Nat} (hpad : b15Box3PadOK B = true) (p : Coord)
    (hout : p.1 < -3 ∨ p.1 > 3 ∨ p.2 < -3 ∨ p.2 > 3) : b15Grid B p = false := by
  simp only [b15Box3PadOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpad
  rcases hpad with ⟨⟨⟨⟨⟨hpad5, h2⟩, h3⟩, h11⟩, h12⟩, hall⟩
  by_cases hp5 : p.1 < -5 ∨ p.1 > 5 ∨ p.2 < -5 ∨ p.2 > 5
  · exact b15Grid_outside_box5 hpad5 p hp5
  · unfold b15Grid
    have hc : -7 ≤ p.1 ∧ p.1 ≤ 7 ∧ -7 ≤ p.2 ∧ p.2 ≤ 7 := by omega
    simp only [hc, and_self, ↓reduceIte]
    by_cases hy : p.2 < -3 ∨ p.2 > 3
    · have hj : (p.2 + 7).toNat = 2 ∨ (p.2 + 7).toNat = 3 ∨ (p.2 + 7).toNat = 11 ∨ (p.2 + 7).toNat = 12 := by omega
      rcases hj with h | h | h | h <;> rw [h]
      · rw [h2]; unfold b15Bit; simp
      · rw [h3]; unfold b15Bit; simp
      · rw [h11]; unfold b15Bit; simp
      · rw [h12]; unfold b15Bit; simp
    · have hlenB : B.length = 15 := by
        simp only [b15PadOK, Bool.and_eq_true, beq_iff_eq] at hpad5; exact hpad5.1.1.1.1.1
      have hrow := hall (b15Row B (p.2 + 7).toNat) (b15Row_mem B (p.2 + 7).toNat (by omega))
      unfold b15Bit
      by_cases hxlo : (p.1 + 7).toNat ≤ 3
      · have : (p.1 + 7).toNat = 0 ∨ (p.1 + 7).toNat = 1 ∨ (p.1 + 7).toNat = 2 ∨ (p.1 + 7).toNat = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> simp <;> omega
      · have hxhi : (p.1 + 7).toNat ≥ 11 := by omega
        have hpow : 2048 ≤ 2 ^ (p.1 + 7).toNat := by
          have h11p : 2 ^ 11 = 2048 := by decide
          rw [← h11p]; exact Nat.pow_le_pow_right (by omega) hxhi
        have hlt : b15Row B (p.2 + 7).toNat < 2 ^ (p.1 + 7).toNat := by omega
        rw [Nat.div_eq_of_lt hlt]; rfl

private def checkInitPairs : List Coord → List Nat → List Coord → Bool
  | [], [], _ => true
  | p4 :: ps, id :: ids, S =>
    let B := sparseAshBoard id
    decide (id < sparseAshPoolSize) &&
    b15Box3PadOK B &&
    box3List.all (fun q => b15Grid B q == listGrid (p4 :: S) q) &&
    checkInitPairs ps ids S
  | _, _, _ => false

private theorem checkInitPairs_mem :
    ∀ (ps : List Coord) (ids : List Nat) (S : List Coord),
      checkInitPairs ps ids S = true →
      ∀ p4 ∈ ps, ∃ id : Nat,
        id < sparseAshPoolSize ∧
        b15Box3PadOK (sparseAshBoard id) = true ∧
        (∀ q ∈ box3List, b15Grid (sparseAshBoard id) q = listGrid (p4 :: S) q)
  | [], [], _, _, _, hp => by cases hp
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | a :: ps, id :: ids, S, h, p4, hp => by
    simp only [checkInitPairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hlt, hpad⟩, hmatch⟩, hrest⟩
    rcases List.mem_cons.mp hp with rfl | htail
    · exact ⟨id, hlt, hpad, hmatch⟩
    · exact checkInitPairs_mem ps ids S hrest p4 htail

private theorem checkInit_0  : checkInitPairs box3List (sparseAshInit 0)  (canonS3.getD 0  []) = true := by decide
private theorem checkInit_1  : checkInitPairs box3List (sparseAshInit 1)  (canonS3.getD 1  []) = true := by decide
private theorem checkInit_2  : checkInitPairs box3List (sparseAshInit 2)  (canonS3.getD 2  []) = true := by decide
private theorem checkInit_3  : checkInitPairs box3List (sparseAshInit 3)  (canonS3.getD 3  []) = true := by decide
private theorem checkInit_4  : checkInitPairs box3List (sparseAshInit 4)  (canonS3.getD 4  []) = true := by decide
private theorem checkInit_5  : checkInitPairs box3List (sparseAshInit 5)  (canonS3.getD 5  []) = true := by decide
private theorem checkInit_6  : checkInitPairs box3List (sparseAshInit 6)  (canonS3.getD 6  []) = true := by decide
private theorem checkInit_7  : checkInitPairs box3List (sparseAshInit 7)  (canonS3.getD 7  []) = true := by decide
private theorem checkInit_8  : checkInitPairs box3List (sparseAshInit 8)  (canonS3.getD 8  []) = true := by decide
private theorem checkInit_9  : checkInitPairs box3List (sparseAshInit 9)  (canonS3.getD 9  []) = true := by decide
private theorem checkInit_10 : checkInitPairs box3List (sparseAshInit 10) (canonS3.getD 10 []) = true := by decide
private theorem checkInit_11 : checkInitPairs box3List (sparseAshInit 11) (canonS3.getD 11 []) = true := by decide
private theorem checkInit_12 : checkInitPairs box3List (sparseAshInit 12) (canonS3.getD 12 []) = true := by decide
private theorem checkInit_13 : checkInitPairs box3List (sparseAshInit 13) (canonS3.getD 13 []) = true := by decide
private theorem checkInit_14 : checkInitPairs box3List (sparseAshInit 14) (canonS3.getD 14 []) = true := by decide
private theorem checkInit_15 : checkInitPairs box3List (sparseAshInit 15) (canonS3.getD 15 []) = true := by decide

private theorem check4_all (idx : Nat) (hidx : idx < 16) (p4 : Coord) (hp4 : p4 ∈ box3List) :
    ∃ id : Nat,
      let S := canonS3.getD idx []
      id < sparseAshPoolSize ∧
      b15Box3PadOK (sparseAshBoard id) = true ∧
      (∀ q ∈ box3List, b15Grid (sparseAshBoard id) q = listGrid (p4 :: S) q) := by
  have h16 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
      idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkInitPairs_mem _ _ _ checkInit_0 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_1 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_2 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_3 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_4 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_5 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_6 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_7 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_8 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_9 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_10 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_11 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_12 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_13 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_14 p4 hp4
  · exact checkInitPairs_mem _ _ _ checkInit_15 p4 hp4

private theorem d4_preserves_box3 (τ : D4) (p : Coord) (h : p ∈ box3List) :
    D4.apply τ p ∈ box3List := by
  have hdec : allD4.all (fun t => box3List.all (fun q => box3List.contains (D4.apply t q))) = true := by decide
  have hτ : τ ∈ allD4 := by cases τ <;> simp [allD4]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec τ hτ) p h)

private theorem d4_preserves_box5 (τ : D4) (p : Coord)
    (h : -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5) :
    -5 ≤ (D4.apply τ p).1 ∧ (D4.apply τ p).1 ≤ 5 ∧
    -5 ≤ (D4.apply τ p).2 ∧ (D4.apply τ p).2 ≤ 5 := by
  cases τ <;> dsimp only [D4.apply] <;> omega

private theorem d4_evolve_apply (τ : D4) (g : Grid) (t : Nat) :
    ∀ p : Coord, evolve (fun q => g (D4.apply τ q)) t p = evolve g t (D4.apply τ p) := by
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    intro p
    change step (evolve (fun q => g (D4.apply τ q)) k) p = step (evolve g k) (D4.apply τ p)
    rw [show evolve (fun q => g (D4.apply τ q)) k = (fun q => evolve g k (D4.apply τ q)) from funext ih]
    exact D4.step_d4_equivariant τ (evolve g k) p

private theorem listGrid_d4_map (τ : D4) (L : List Coord) :
    listGrid (L.map (D4.apply τ)) = fun p => listGrid L (D4.apply (D4.inv τ) p) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [listGrid, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨q, hq, heq⟩
    have : D4.apply (D4.inv τ) p = q := by rw [← heq, D4.apply_inv_left]
    rwa [this]
  · intro hm
    exact ⟨D4.apply (D4.inv τ) p, hm, D4.apply_inv_right τ p⟩

/-- 若 `step g (0, 0) = true`，则 `[-1, 1]²` 中必存在 3 个两两不同的活细胞。 -/
private theorem step_origin_has_3_live_in_box1 (g : Grid) (h : step g (0, 0) = true) :
    ∃ a b c : Coord, a ∈ box1List ∧ b ∈ box1List ∧ c ∈ box1List ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g a = true ∧ g b = true ∧ g c = true := by
  have hlen3 : (box1List.filter g).length ≥ 3 := by
    have hrel : (box1List.filter g).length = boolToNat (g (0, 0)) + liveNeighbors g (0, 0) := by
      unfold box1List liveNeighbors
      simp only [filter_cons_len, List.filter_nil, List.length_nil, coordAdd, Int.zero_add, Int.add_zero]
      omega
    rw [hrel]
    unfold step at h
    cases h0 : g (0, 0) <;> rw [h0] at h
    · -- g (0,0) = false -> liveNeighbors = 3
      generalize hn : liveNeighbors g (0, 0) = n at h
      cases n with
      | zero => cases h
      | succ n1 => cases n1 with
        | zero => cases h
        | succ n2 => cases n2 with
          | zero => cases h
          | succ n3 => cases n3 with
            | zero => simp [boolToNat]
            | succ _ => cases h
    · -- g (0,0) = true -> liveNeighbors ∈ {2, 3}
      generalize hn : liveNeighbors g (0, 0) = n at h
      cases n with
      | zero => cases h
      | succ n1 => cases n1 with
        | zero => cases h
        | succ n2 => cases n2 with
          | zero => simp [boolToNat]
          | succ n3 => cases n3 with
            | zero => simp [boolToNat]
            | succ _ => cases h
  have hnd : (box1List.filter g).Nodup := (by decide : box1List.Nodup).filter g
  match hf : box1List.filter g with
  | [] => rw [hf] at hlen3; simp at hlen3
  | [_] => rw [hf] at hlen3; simp at hlen3
  | [_, _] => rw [hf] at hlen3; simp at hlen3
  | a :: b :: c :: _ =>
    rw [hf] at hnd
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have ha := List.mem_filter.mp (hf ▸ List.mem_cons_self)
    have hb := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
    have hc := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
    refine ⟨a, b, c, ha.1, hb.1, hc.1, ?_, ?_, ?_, ha.2, hb.2, hc.2⟩
    · intro heq; exact hnd1.1 (heq ▸ List.mem_cons_self)
    · intro heq; exact hnd1.1 (heq ▸ List.mem_cons_of_mem b List.mem_cons_self)
    · intro heq; exact hnd2.1 (heq ▸ List.mem_cons_self)

private theorem box3_mem_iff (p : Coord) :
    p ∈ box3List ↔ -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 := by
  rcases p with ⟨x, y⟩
  simp only [box3List, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro h
    refine ⟨x, ?_, y, ?_, rfl, rfl⟩ <;> omega

private theorem box1_bounds {p : Coord} (h : p ∈ box1List) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [box1List, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem box1Idx_inj {p q : Coord} (hp : p ∈ box1List) (hq : q ∈ box1List)
    (heq : box1Idx p = box1Idx q) : p = q := by
  have bp := box1_bounds hp; have bq := box1_bounds hq
  unfold box1Idx at heq
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  dsimp only at bp bq heq; apply Prod.ext <;> omega

private theorem canonS3_covers_any3 {a b c : Coord}
    (ha : a ∈ box1List) (hb : b ∈ box1List) (hc : c ∈ box1List)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (τ : D4) (idx : Nat), idx < 16 ∧
      listGrid [D4.apply τ a, D4.apply τ b, D4.apply τ c] = listGrid (canonS3.getD idx []) := by
  have hord : ∀ x y z : Coord, x ∈ box1List → y ∈ box1List → z ∈ box1List →
      box1Idx x < box1Idx y → box1Idx y < box1Idx z →
      ∃ (τ : D4) (idx : Nat), idx < 16 ∧
        listGrid [D4.apply τ x, D4.apply τ y, D4.apply τ z] = listGrid (canonS3.getD idx []) := by
    intro x y z hx hy hz hxy hyz
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp canonS3_covers_box1_ord x hx) y hy) z hz
    have hblt : (Nat.blt (box1Idx x) (box1Idx y) && Nat.blt (box1Idx y) (box1Idx z)) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq]; exact ⟨hxy, hyz⟩
    rw [hblt] at h1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
    let w := canonS3WitnessMask (box1Bit x + box1Bit y + box1Bit z)
    exact ⟨w.1, w.2, h1.1, listGrid_eq_of_sameCoordSet h1.2⟩
  have hswap : ∀ (τ : D4) (x y z : Coord),
      (∀ p : Coord, (p = a ∨ p = b ∨ p = c) ↔ (p = x ∨ p = y ∨ p = z)) →
      listGrid [D4.apply τ a, D4.apply τ b, D4.apply τ c] = listGrid [D4.apply τ x, D4.apply τ y, D4.apply τ z] := by
    intro τ x y z hiff
    funext p; apply Bool.eq_iff_iff.mpr
    simp only [listGrid, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · rcases (hiff a).mp (Or.inl rfl) with h | h | h <;> rw [h] <;> simp
      · rcases (hiff b).mp (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> simp
      · rcases (hiff c).mp (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl | rfl)
      · rcases (hiff x).mpr (Or.inl rfl) with h | h | h <;> rw [h] <;> simp
      · rcases (hiff y).mpr (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> simp
      · rcases (hiff z).mpr (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> simp
  have hab' : box1Idx a ≠ box1Idx b := fun h => hab (box1Idx_inj ha hb h)
  have hac' : box1Idx a ≠ box1Idx c := fun h => hac (box1Idx_inj ha hc h)
  have hbc' : box1Idx b ≠ box1Idx c := fun h => hbc (box1Idx_inj hb hc h)
  have h6 : (box1Idx a < box1Idx b ∧ box1Idx b < box1Idx c) ∨
            (box1Idx a < box1Idx c ∧ box1Idx c < box1Idx b) ∨
            (box1Idx b < box1Idx a ∧ box1Idx a < box1Idx c) ∨
            (box1Idx b < box1Idx c ∧ box1Idx c < box1Idx a) ∨
            (box1Idx c < box1Idx a ∧ box1Idx a < box1Idx b) ∨
            (box1Idx c < box1Idx b ∧ box1Idx b < box1Idx a) := by omega
  rcases h6 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hord a b c ha hb hc h1 h2
  · rcases hord a c b ha hc hb h1 h2 with ⟨τ, idx, hlt, heq⟩
    exact ⟨τ, idx, hlt, (hswap τ a c b fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩).trans heq⟩
  · rcases hord b a c hb ha hc h1 h2 with ⟨τ, idx, hlt, heq⟩
    exact ⟨τ, idx, hlt, (hswap τ b a c fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩).trans heq⟩
  · rcases hord b c a hb hc ha h1 h2 with ⟨τ, idx, hlt, heq⟩
    exact ⟨τ, idx, hlt, (hswap τ b c a fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩).trans heq⟩
  · rcases hord c a b hc ha hb h1 h2 with ⟨τ, idx, hlt, heq⟩
    exact ⟨τ, idx, hlt, (hswap τ c a b fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩).trans heq⟩
  · rcases hord c b a hc hb ha h1 h2 with ⟨τ, idx, hlt, heq⟩
    exact ⟨τ, idx, hlt, (hswap τ c b a fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩).trans heq⟩

private theorem pop4_origin_box3_stabilizes (a b c d : Coord)
    (ha : a ∈ box1List) (hb : b ∈ box1List) (hc : c ∈ box1List) (hd : d ∈ box3List)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ t : Nat, ∀ p : Coord, evolve (listGrid [d, a, b, c]) t p = true →
      -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5) ∧
    (∀ t : Nat, t ≥ 11 → evolve (listGrid [d, a, b, c]) (t + 2) = evolve (listGrid [d, a, b, c]) t) := by
  rcases canonS3_covers_any3 ha hb hc hab hac hbc with ⟨τ, idx, hidx_lt, hSgrid⟩
  let S := canonS3.getD idx []
  have hS_mem : S ∈ canonS3 := by
    have h16 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
        idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
    dsimp only [S]
    rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd' : D4.apply τ d ∈ box3List := d4_preserves_box3 τ d hd
  rcases check4_all idx hidx_lt (D4.apply τ d) hd' with ⟨id, hid_lt, hpad_b15, hmatch_b15⟩
  have hchk := graph_node_stabilizes id hid_lt
  have hS_in_box3 : ∀ q ∈ S, q ∈ box3List := by
    have hdec : canonS3.all (fun L => L.all (fun q => box3List.contains q)) = true := by decide
    intro q hq
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec S hS_mem) q hq)
  have hb15_eq_list : b15Grid (sparseAshBoard id) = listGrid (D4.apply τ d :: S) := by
    funext p
    by_cases hp3 : -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3
    · exact hmatch_b15 p ((box3_mem_iff p).mpr hp3)
    · have h1 : listGrid (D4.apply τ d :: S) p = false := by
        cases hv : listGrid (D4.apply τ d :: S) p with
        | false => rfl
        | true =>
          exfalso
          have hm := List.contains_iff_mem.mp hv
          simp only [List.mem_cons] at hm
          have hp3' : p ∈ box3List := by
            rcases hm with rfl | hqS
            · exact hd'
            · exact hS_in_box3 p hqS
          exact hp3 ((box3_mem_iff p).mp hp3')
      have h2 : b15Grid (sparseAshBoard id) p = false :=
        b15Grid_outside_box3 hpad_b15 p (by omega)
      rw [h1, h2]
  rw [hb15_eq_list] at hchk
  have hgrid_eq : (fun p => listGrid [d, a, b, c] (D4.apply (D4.inv τ) p)) = listGrid (D4.apply τ d :: S) := by
    rw [← listGrid_d4_map τ [d, a, b, c]]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [List.map_cons, List.map_nil, listGrid, List.contains_iff_mem, List.mem_cons]
    have hiff : p ∈ [D4.apply τ a, D4.apply τ b, D4.apply τ c] ↔ p ∈ S := by
      have hp := congrFun hSgrid p
      simp only [listGrid] at hp
      rw [← List.contains_iff_mem, ← List.contains_iff_mem, hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiff ⊢
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (hiff.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (hiff.mpr h)
  constructor
  · intro t p hp
    have hp' : evolve (listGrid (D4.apply τ d :: S)) t (D4.apply τ p) = true := by
      rw [← hgrid_eq, d4_evolve_apply, D4.apply_inv_left]
      exact hp
    have hb5 := hchk.1 t (D4.apply τ p) hp'
    have hinv := d4_preserves_box5 (D4.inv τ) (D4.apply τ p) hb5
    rwa [D4.apply_inv_left] at hinv
  · intro t ht
    have h2 := hchk.2 t ht
    funext p
    have hp := congrFun h2 (D4.apply τ p)
    rw [← hgrid_eq, d4_evolve_apply, d4_evolve_apply, D4.apply_inv_left] at hp
    exact hp

/-- **主定理 3（任意 `≤ 4` 活细胞无穷平面格局的普遍周期 `≤ 2` 稳定与空间囚禁定理）**：
    对标准 B3/S23 中**任意**至多 4 个活细胞的格局 `g`（坐标位置完全任意！）：
    1. 至迟从 `t = 11` 起必进入周期 `≤ 2` 稳态（`∀ t ≥ 11, evolve g (t + 2) = evolve g t`）；
    2. 存在中心格点 `c₀`，使得全部 `t ≥ 1` 演化史活细胞严格囚禁在 `c₀ + [-5, 5]²` 的 `11×11` 方框内！
    **直接推论**：B3/S23 中一切无界扩张格局或周期 `> 2` 振荡器/飞船至少需要 **5 个初始活细胞**
    （5 细胞滑翔机严格达到无界传播的最小质量下界！）。 -/
theorem pop_le4_bounded_and_eventually_p2 (g : Grid) (p₁ p₂ p₃ p₄ : Coord)
    (hsupp : ∀ p : Coord, g p = true → p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄) :
    (∀ t : Nat, t ≥ 11 → evolve g (t + 2) = evolve g t) ∧
    (∃ c₀ : Coord, ∀ t : Nat, t ≥ 1 → ∀ p : Coord, evolve g t p = true →
      c₀.1 - 5 ≤ p.1 ∧ p.1 ≤ c₀.1 + 5 ∧ c₀.2 - 5 ≤ p.2 ∧ p.2 ≤ c₀.2 + 5) := by
  by_cases hdead : ∀ p : Coord, step g p = false
  · have hall0 : ∀ t : Nat, t ≥ 1 → ∀ p : Coord, evolve g t p = false := by
      intro t ht
      have hsplit : t = (t - 1) + 1 := by omega
      rw [hsplit]
      have hsucc : ∀ (g0 : Grid) (k : Nat), evolve g0 (k + 1) = evolve (step g0) k := by
        intro g0 k
        induction k with
        | zero => rfl
        | succ m ih => change step (evolve g0 (m + 1)) = step (evolve (step g0) m); rw [ih]
      rw [hsucc, show step g = fun _ => false from funext hdead]
      have hemp : ∀ (k : Nat) (q : Coord), evolve (fun _ => false) k q = false := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ih =>
          intro q
          change step (evolve (fun _ => false) m) q = false
          rw [show evolve (fun _ => false) m = fun _ => false from funext ih]; rfl
      exact hemp (t - 1)
    constructor
    · intro t ht; funext p; rw [hall0 (t + 2) (by omega) p, hall0 t (by omega) p]
    · refine ⟨(0, 0), fun t ht p hp => ?_⟩
      rw [hall0 t ht p] at hp; cases hp
  · have hex : ∃ c₀ : Coord, step g c₀ = true :=
      Classical.byContradiction fun hne => hdead fun p =>
        match hsp : step g p with
        | false => rfl
        | true => False.elim (hne ⟨p, hsp⟩)
    rcases hex with ⟨c₀, hc₀⟩
    let g' : Grid := translate c₀ g
    have hstep0 : step g' (0, 0) = true := by
      have h1 := evolve_translate c₀ g 1 (0, 0)
      change step (translate c₀ g) (0, 0) = step g (coordAdd (0, 0) c₀) at h1
      rw [h1]; simpa [coordAdd] using hc₀
    rcases step_origin_has_3_live_in_box1 g' hstep0 with
      ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hga, hgb, hgc⟩
    let q₁ := coordAdd p₁ (coordNeg c₀)
    let q₂ := coordAdd p₂ (coordNeg c₀)
    let q₃ := coordAdd p₃ (coordNeg c₀)
    let q₄ := coordAdd p₄ (coordNeg c₀)
    have hsupp' : ∀ p : Coord, g' p = true → p = q₁ ∨ p = q₂ ∨ p = q₃ ∨ p = q₄ := by
      intro p hp
      simp only [g', translate] at hp
      rcases hsupp (coordAdd p c₀) hp with h | h | h | h <;>
        (rcases p with ⟨px, py⟩; rcases c₀ with ⟨cx, cy⟩;
         have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h;
         dsimp only [coordAdd] at hx hy)
      · exact Or.inl (Prod.ext (by dsimp only [q₁, coordAdd, coordNeg]; omega) (by dsimp only [q₁, coordAdd, coordNeg]; omega))
      · exact Or.inr (Or.inl (Prod.ext (by dsimp only [q₂, coordAdd, coordNeg]; omega) (by dsimp only [q₂, coordAdd, coordNeg]; omega)))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by dsimp only [q₃, coordAdd, coordNeg]; omega) (by dsimp only [q₃, coordAdd, coordNeg]; omega))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (by dsimp only [q₄, coordAdd, coordNeg]; omega) (by dsimp only [q₄, coordAdd, coordNeg]; omega))))
    have hex_d : ∃ d : Coord, (∀ p : Coord, g' p = true ↔ p = d ∨ p = a ∨ p = b ∨ p = c) := by
      by_cases h4 : ∃ d : Coord, g' d = true ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c
      · rcases h4 with ⟨d, hgd, hda, hdb, hdc⟩
        refine ⟨d, fun p => ⟨fun hgp => Classical.byContradiction fun hnot => ?_, fun hor => ?_⟩⟩
        · have hpa : p ≠ a := fun h => hnot (Or.inr (Or.inl h))
          have hpb : p ≠ b := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
          have hpc : p ≠ c := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
          have hpd : p ≠ d := fun h => hnot (Or.inl h)
          have hnd5 : ([a, b, c, d, p] : List Coord).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hab, hac, hda.symm, hpa.symm⟩, ⟨hbc, hdb.symm, hpb.symm⟩, ⟨hdc.symm, hpc.symm⟩, hpd.symm⟩
          have hsub4 : ∀ x ∈ ([a, b, c, d, p] : List Coord), x ∈ [q₁, q₂, q₃, q₄] := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            rcases hx with h | h | h | h | h <;> rw [h]
            · exact hsupp' a hga
            · exact hsupp' b hgb
            · exact hsupp' c hgc
            · exact hsupp' d hgd
            · exact hsupp' p hgp
          have hle := nodup_subset_len_le hnd5 hsub4
          simp only [List.length_cons, List.length_nil] at hle; omega
        · rcases hor with rfl | rfl | rfl | rfl <;> assumption
      · refine ⟨a, fun p => ⟨fun hgp => Classical.byContradiction fun hnot => ?_, fun hor => ?_⟩⟩
        · apply h4
          exact ⟨p, hgp, fun h => hnot (Or.inr (Or.inl h)),
            fun h => hnot (Or.inr (Or.inr (Or.inl h))),
            fun h => hnot (Or.inr (Or.inr (Or.inr h)))⟩
        · rcases hor with rfl | rfl | rfl | rfl <;> assumption
    rcases hex_d with ⟨d, hd_iff⟩
    have hg'_eq : g' = listGrid [d, a, b, c] := by
      funext p; apply Bool.eq_iff_iff.mpr
      simp only [listGrid, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
      exact hd_iff p
    have hmain' : (∀ t : Nat, t ≥ 11 → evolve g' (t + 2) = evolve g' t) ∧
        (∀ t : Nat, t ≥ 1 → ∀ p : Coord, evolve g' t p = true →
          -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5) := by
      by_cases hd3 : -3 ≤ d.1 ∧ d.1 ≤ 3 ∧ -3 ≤ d.2 ∧ d.2 ≤ 3
      · rw [hg'_eq]
        have hres := pop4_origin_box3_stabilizes a b c d ha hb hc ((box3_mem_iff d).mpr hd3) hab hac hbc
        exact ⟨hres.2, fun t _ p hp => hres.1 t p hp⟩
      · have ha1 := box1_bounds ha; have hb1 := box1_bounds hb; have hc1 := box1_bounds hc
        have hstep_drop_d : step g' = step (listGrid [a, a, b, c]) := by
          let S3 : Grid := listGrid [a, a, b, c]
          let D1 : Grid := fun p => decide (p = d)
          have hov : g' = overlayGrid S3 D1 := by
            funext p; apply Bool.eq_iff_iff.mpr
            simp only [overlayGrid, Bool.or_eq_true, S3, D1, listGrid, List.contains_iff_mem,
              List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
            rw [hd_iff p]
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
            · rintro ((rfl | rfl | rfl | rfl) | rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inl rfl
          have hdisj : ∀ s : Nat, s < 1 → ∀ p₁ p₂ : Coord,
              evolve S3 s p₁ = true → evolve D1 s p₂ = true → Sep3 p₁ p₂ := by
            intro s hs p₁ p₂ h1 h2
            have hs0 : s = 0 := by omega
            subst hs0
            change S3 p₁ = true at h1; change D1 p₂ = true at h2
            simp only [D1, decide_eq_true_eq] at h2; subst h2
            simp only [S3, listGrid, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h1
            dsimp only [Sep3]
            rcases h1 with rfl | rfl | rfl | rfl <;> omega
          have hD1_dead : ∀ p : Coord, step D1 p = false :=
            pop_le2_step_empty D1 d d (fun p hp => Or.inl (of_decide_eq_true hp))
          funext p
          rw [hov]
          have h1 := evolve_overlay_disjoint_sep hdisj 1 (Nat.le_refl 1) p
          change step (overlayGrid S3 D1) p = overlayGrid (step S3) (step D1) p at h1
          rw [h1]; simp only [overlayGrid, hD1_dead p, Bool.or_false]; rfl
        have hev_drop : ∀ k : Nat, evolve g' (k + 1) = evolve (listGrid [a, a, b, c]) (k + 1) := by
          intro k
          have hsucc : ∀ (g0 : Grid) (m : Nat), evolve g0 (m + 1) = evolve (step g0) m := by
            intro g0 m; induction m with
            | zero => rfl
            | succ j ihj => change step (evolve g0 (j + 1)) = step (evolve (step g0) j); rw [ihj]
          rw [hsucc g' k, hsucc (listGrid [a, a, b, c]) k, hstep_drop_d]
        have ha3 : a ∈ box3List := (box3_mem_iff a).mpr (by omega)
        have hres := pop4_origin_box3_stabilizes a b c a ha hb hc ha3 hab hac hbc
        constructor
        · intro t ht
          have hsp : t = (t - 1) + 1 := by omega
          have hsp2 : t + 2 = ((t - 1) + 2) + 1 := by omega
          rw [hsp2, hev_drop, ← hsp2, hres.2 t ht, hsp, ← hev_drop]
        · intro t ht p hp
          have hsp : t = (t - 1) + 1 := by omega
          rw [hsp, hev_drop] at hp
          exact hres.1 ((t - 1) + 1) p hp
    have hback : ∀ t : Nat, ∀ p : Coord, evolve g t p = evolve g' t (coordAdd p (coordNeg c₀)) := by
      intro t p
      have ht := evolve_translate c₀ g t (coordAdd p (coordNeg c₀))
      dsimp only [g']
      rw [ht]
      congr 1; rcases p with ⟨px, py⟩; rcases c₀ with ⟨cx, cy⟩
      simp only [coordAdd, coordNeg]; apply Prod.ext <;> omega
    constructor
    · intro t ht; funext p
      rw [hback (t + 2) p, hback t p, hmain'.1 t ht]
    · refine ⟨c₀, fun t ht p hp => ?_⟩
      rw [hback t p] at hp
      have hb5 := hmain'.2 t ht (coordAdd p (coordNeg c₀)) hp
      rcases p with ⟨px, py⟩; rcases c₀ with ⟨cx, cy⟩
      simp only [coordAdd, coordNeg] at hb5; omega

/-! ### 第三部分：`p → 1` 对偶空洞阈值二部奇偶性定理（`k ≤ 6` 2 步全灭 & `k = 7` 锐利闪烁器） -/

private theorem moore8_live_plus_dead (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (p : Coord) :
    liveNeighbors g p + ((moore8 p).filter (fun q => H.contains q)).length ≥ 8 := by
  rw [liveNeighbors_eq_countP_moore8]
  have hgen : ∀ L : List Coord, (∀ q ∈ L, g q = true ∨ H.contains q = true) →
      (L.filter g).length + (L.filter (fun q => H.contains q)).length ≥ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hall
      have h1 := hall a List.mem_cons_self
      have hih := ih (fun q hq => hall q (List.mem_cons_of_mem a hq))
      cases hga : g a <;> cases hHa : H.contains a
      · rcases h1 with h | h
        · rw [hga] at h; cases h
        · rw [hHa] at h; cases h
      · simp only [List.filter_cons, hga, hHa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hga, hHa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hga, hHa, ↓reduceIte, List.length_cons]; omega
  have hlen : (moore8 p).length = 8 := rfl
  rw [← hlen]
  apply hgen (moore8 p)
  intro q _
  cases hgq : g q with
  | true => exact Or.inl rfl
  | false => exact Or.inr (List.contains_iff_mem.mpr (hH q hgq))

private theorem step_true_liveNeighbors_le3 (g : Grid) (p : Coord) (h : step g p = true) :
    liveNeighbors g p ≤ 3 := by
  unfold step at h
  generalize hn : liveNeighbors g p = n at h
  cases hgp : g p <;> rw [hgp] at h <;>
    (cases n with
     | zero => omega
     | succ n1 => cases n1 with
       | zero => omega
       | succ n2 => cases n2 with
         | zero => omega
         | succ n3 => cases n3 with
           | zero => omega
           | succ _ => cases h)

/-- **主定理 4（全活平面至多 4 死洞 1 步全灭）**：
    若无穷全 1 格局中仅有至多 4 个死细胞（`H.length ≤ 4`），则 1 步后全平面严格归零！ -/
theorem min_holes_in_all_ones_step1 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 4) :
    ∀ p : Coord, step g p = false := by
  intro p
  cases hsp : step g p with
  | false => rfl
  | true =>
    exfalso
    have hle3 := step_true_liveNeighbors_le3 g p hsp
    have hge8 := moore8_live_plus_dead g H hH p
    have hge5 : ((moore8 p).filter (fun q => H.contains q)).length ≥ 5 := by omega
    have hleH : ((moore8 p).filter (fun q => H.contains q)).length ≤ H.length :=
      nodup_subset_len_le ((moore8_nodup p).filter _) (fun x hx =>
        List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
    omega

private theorem list_filter_split_len (L : List Coord) (f : Coord → Bool) :
    (L.filter f).length + (L.filter (fun x => !(f x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases f a <;> simp <;> omega

private theorem moore8_inter_ge4_forces_L1_eq1 (p q : Coord) (hne : p ≠ q)
    (hge4 : ((moore8 p).filter (fun x => (moore8 q).contains x)).length ≥ 4) :
    (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := by
  let dx : Int := q.1 - p.1
  let dy : Int := q.2 - p.2
  by_cases hfar : dx < -2 ∨ dx > 2 ∨ dy < -2 ∨ dy > 2
  · exfalso
    have hemp : (moore8 p).filter (fun x => (moore8 q).contains x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxp, hxq⟩
      have hxq' := List.contains_iff_mem.mp hxq
      rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases x with ⟨xx, xy⟩
      simp only [moore8, coordAdd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxp hxq'
      dsimp only [dx, dy] at hfar
      rcases hxp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [hemp] at hge4; simp at hge4
  · have hcheck : ([-2, -1, 0, 1, 2] : List Int).all (fun a =>
        ([-2, -1, 0, 1, 2] : List Int).all (fun b =>
          if a == 0 && b == 0 then true
          else if ((moore8 (0, 0)).filter (fun x => (moore8 (a, b)).contains x)).length ≥ 4 then
            decide (a.natAbs + b.natAbs = 1)
          else true)) = true := by decide
    have hshift : ((moore8 p).filter (fun x => (moore8 q).contains x)).length =
        ((moore8 (0, 0)).filter (fun x => (moore8 (dx, dy)).contains x)).length := by
      have hmap : moore8 p = (moore8 (0, 0)).map (coordAdd p) := by
        rcases p with ⟨px, py⟩; simp [moore8, coordAdd]
      rw [hmap, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases x with ⟨xx, xy⟩
      have hiff : ∀ a b : Int, (px + xx = qx + a ∧ py + xy = qy + b) ↔ (xx = qx - px + a ∧ xy = qy - py + b) :=
        fun a b => ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
      simp only [Function.comp_apply, List.contains_iff_mem, moore8, coordAdd, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, dx, dy]
      rw [hiff (-1) (-1), hiff (-1) 0, hiff (-1) 1, hiff 0 (-1), hiff 0 1, hiff 1 (-1), hiff 1 0, hiff 1 1]
    have hdx_m : dx ∈ ([-2, -1, 0, 1, 2] : List Int) := by
      have : dx = -2 ∨ dx = -1 ∨ dx = 0 ∨ dx = 1 ∨ dx = 2 := by omega
      rcases this with h | h | h | h | h <;> rw [h] <;> decide
    have hdy_m : dy ∈ ([-2, -1, 0, 1, 2] : List Int) := by
      have : dy = -2 ∨ dy = -1 ∨ dy = 0 ∨ dy = 1 ∨ dy = 2 := by omega
      rcases this with h | h | h | h | h <;> rw [h] <;> decide
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck dx hdx_m) dy hdy_m
    have hne0 : (dx == 0 && dy == 0) = false := by
      rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
      have hne' : ¬ (px = qx ∧ py = qy) := fun h => hne (Prod.ext h.1 h.2)
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, dx, dy]
      by_cases hx : qx - px = 0
      · exact Or.inr (by omega)
      · exact Or.inl hx
    rw [hne0] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hshift] at hge4
    simp only [hge4, ↓reduceIte] at hc
    have h1 := of_decide_eq_true hc
    dsimp only [dx, dy] at h1; omega

/-- **主定理 5（全活平面至多 6 死洞 2 步全灭的二部图奇偶性定理）**：
    对 `ℤ²` 上任意全 1 格局，若仅有至多 `6` 个死细胞（`H.length ≤ 6`），则 `evolve g 2` 必恒为全死真空！ -/
theorem min_holes_in_all_ones_step2 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 6) :
    ∀ p : Coord, evolve g 2 p = false := by
  -- 首先证明：不存在 3 个两两不同格点在 step g 下同时为活
  have hno3 : ∀ p₁ p₂ p₃ : Coord,
      step g p₁ = true → step g p₂ = true → step g p₃ = true →
      p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
    intro p₁ p₂ p₃ h1 h2 h3
    exact Classical.byContradiction fun hdist => by
      have hne12 : p₁ ≠ p₂ := fun h => hdist (Or.inl h)
      have hne13 : p₁ ≠ p₃ := fun h => hdist (Or.inr (Or.inl h))
      have hne23 : p₂ ≠ p₃ := fun h => hdist (Or.inr (Or.inr h))
      have hpair : ∀ u v : Coord, u ≠ v → step g u = true → step g v = true →
          (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := by
        intro u v huv hu hv
        have hu5 : ((moore8 u).filter (fun x => H.contains x)).length ≥ 5 := by
          have := moore8_live_plus_dead g H hH u
          have := step_true_liveNeighbors_le3 g u hu; omega
        have hv5 : ((moore8 v).filter (fun x => H.contains x)).length ≥ 5 := by
          have := moore8_live_plus_dead g H hH v
          have := step_true_liveNeighbors_le3 g v hv; omega
        let Au := (moore8 u).filter (fun x => H.contains x)
        let Av := (moore8 v).filter (fun x => H.contains x)
        let inter := Au.filter (fun x => Av.contains x)
        let diff := Au.filter (fun x => !(Av.contains x))
        have hsplit := list_filter_split_len Au (fun x => Av.contains x)
        have hnd_u : Au.Nodup := (moore8_nodup u).filter _
        have hnd_v : Av.Nodup := (moore8_nodup v).filter _
        have hnd_both : (diff ++ Av).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd_u.filter _, hnd_v, ?_⟩
          intro a ha b hb heq; subst heq
          have hnot := (List.mem_filter.mp ha).2
          have hyes := List.contains_iff_mem.mpr hb
          rw [hyes] at hnot; cases hnot
        have hsubH : ∀ x ∈ diff ++ Av, x ∈ H := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_filter.mp h).1).2
          · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
        have hle6 : (diff ++ Av).length ≤ H.length := nodup_subset_len_le hnd_both hsubH
        rw [List.length_append] at hle6
        have hinter4 : inter.length ≥ 4 := by
          change (Au.filter (fun x => Av.contains x)).length ≥ 4
          have hAu : Au.length ≥ 5 := hu5
          have hAv : Av.length ≥ 5 := hv5
          dsimp only [diff] at hle6
          omega
        have hmoore4 : ((moore8 u).filter (fun x => (moore8 v).contains x)).length ≥ 4 := by
          have hle : inter.length ≤ ((moore8 u).filter (fun x => (moore8 v).contains x)).length :=
            nodup_subset_len_le (hnd_u.filter _) (fun x hx => by
              rcases List.mem_filter.mp hx with ⟨hxu, hxv⟩
              exact List.mem_filter.mpr ⟨(List.mem_filter.mp hxu).1,
                List.contains_iff_mem.mpr (List.mem_filter.mp (List.contains_iff_mem.mp hxv)).1⟩)
          omega
        exact moore8_inter_ge4_forces_L1_eq1 u v huv hmoore4
      have d12 := hpair p₁ p₂ hne12 h1 h2
      have d13 := hpair p₁ p₃ hne13 h1 h3
      have d23 := hpair p₂ p₃ hne23 h2 h3
      omega
  -- 由 Classical 抽取至多 2 个活细胞，调用 pop_le2_step_empty！
  have hle2 : ∃ p₁ p₂ : Coord, ∀ p : Coord, step g p = true → p = p₁ ∨ p = p₂ := by
    by_cases h1 : ∃ p₁ : Coord, step g p₁ = true
    · rcases h1 with ⟨p₁, hp₁⟩
      by_cases h2 : ∃ p₂ : Coord, step g p₂ = true ∧ p₂ ≠ p₁
      · rcases h2 with ⟨p₂, hp₂, hne⟩
        refine ⟨p₁, p₂, fun p hp => ?_⟩
        rcases hno3 p₁ p₂ p hp₁ hp₂ hp with h | h | h
        · exact False.elim (hne h.symm)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · refine ⟨p₁, p₁, fun p hp => Or.inl (Classical.byContradiction fun hne => h2 ⟨p, hp, hne⟩)⟩
    · refine ⟨(0, 0), (0, 0), fun p hp => False.elim (h1 ⟨p, hp⟩)⟩
  rcases hle2 with ⟨p₁, p₂, hsupp2⟩
  exact pop_le2_step_empty (step g) p₁ p₂ hsupp2

/-- **7 死洞锐利见证格局**：全 1 平面仅挖去 7 个死格 `{(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)}`。 -/
def holes7List : List Coord :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)]

def holes7Grid : Grid :=
  fun p => !(holes7List.contains p)

private def blinkerV : Grid := listGrid [(1, 0), (1, 1), (1, 2)]
private def blinkerH : Grid := listGrid [(0, 1), (1, 1), (2, 1)]

private def holes7Step1OK : Bool :=
  ([-1, 0, 1, 2, 3] : List Int).all fun x =>
    ([-1, 0, 1, 2, 3, 4] : List Int).all fun y =>
      step holes7Grid (x, y) == blinkerV (x, y)

private def blinkerCycleOK : Bool :=
  ([-1, 0, 1, 2, 3] : List Int).all fun x =>
    ([-1, 0, 1, 2, 3] : List Int).all fun y =>
      (step blinkerV (x, y) == blinkerH (x, y)) &&
      (step blinkerH (x, y) == blinkerV (x, y))

private theorem holes7Step1OK_true : holes7Step1OK = true := by decide
private theorem blinkerCycleOK_true : blinkerCycleOK = true := by decide

private theorem contains_false_of_not_mem {L : List Coord} {p : Coord} (h : p ∉ L) :
    L.contains p = false := by
  cases hc : L.contains p with
  | false => rfl
  | true => exact False.elim (h (List.contains_iff_mem.mp hc))

private theorem step_holes7Grid : step holes7Grid = blinkerV := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 4
  · have hx : x ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-1, 0, 1, 2, 3, 4] : List Int) := by
      have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp holes7Step1OK_true x hx) y hy)
  · rw [step_uniform_neighborhood holes7Grid (x, y) true (fun dx dy hdx1 hdx2 hdy1 hdy2 => by
      dsimp only [holes7Grid, coordAdd]
      rw [contains_false_of_not_mem (by
        simp only [holes7List, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega)]
      rfl)]
    dsimp only [blinkerV, listGrid]
    exact (contains_false_of_not_mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega)).symm

private theorem step_blinkerV : step blinkerV = blinkerH := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 3
  · have hx : x ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hok := List.all_eq_true.mp (List.all_eq_true.mp blinkerCycleOK_true x hx) y hy
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
  · rw [step_uniform_neighborhood blinkerV (x, y) false (fun dx dy hdx1 hdx2 hdy1 hdy2 => by
      dsimp only [blinkerV, listGrid, coordAdd]
      exact contains_false_of_not_mem (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega))]
    dsimp only [blinkerH, listGrid]
    exact (contains_false_of_not_mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega)).symm

private theorem step_blinkerH : step blinkerH = blinkerV := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 3
  · have hx : x ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hok := List.all_eq_true.mp (List.all_eq_true.mp blinkerCycleOK_true x hx) y hy
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hok).2
  · rw [step_uniform_neighborhood blinkerH (x, y) false (fun dx dy hdx1 hdx2 hdy1 hdy2 => by
      dsimp only [blinkerH, listGrid, coordAdd]
      exact contains_false_of_not_mem (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega))]
    dsimp only [blinkerV, listGrid]
    exact (contains_false_of_not_mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega)).symm

/-- **主定理 6（`k = 7` 死洞锐利性定理）**：
    `holes7Grid` 仅有 `7` 个死洞（`holes7List.length = 7`），却在 `t = 1` 诞生标准闪烁器并在一切时刻 `t ≥ 1`
    于中心 `(1, 1)` 永久存活，严格证明 `min_holes_in_all_ones_step2` 的阈值 `k ≤ 6` 100% 锐利！ -/
theorem holes7_blinker_forever :
    holes7List.length = 7 ∧
    (∀ p : Coord, holes7Grid p = false → p ∈ holes7List) ∧
    (∀ t : Nat, t ≥ 1 → evolve holes7Grid t (1, 1) = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro p hp
    simp only [holes7Grid, Bool.not_eq_false', List.contains_iff_mem] at hp
    exact hp
  · have hsucc : ∀ (k : Nat), evolve holes7Grid (k + 1) = evolve blinkerV k := by
      intro k
      induction k with
      | zero => exact step_holes7Grid
      | succ m ih =>
        change step (evolve holes7Grid (m + 1)) = step (evolve blinkerV m)
        rw [ih]
    have hper : ∀ k : Nat, evolve blinkerV k = blinkerV ∨ evolve blinkerV k = blinkerH := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ m ih =>
        change step (evolve blinkerV m) = blinkerV ∨ step (evolve blinkerV m) = blinkerH
        rcases ih with h | h <;> rw [h]
        · exact Or.inr step_blinkerV
        · exact Or.inl step_blinkerH
    intro t ht
    have hsp : t = (t - 1) + 1 := by omega
    rw [hsp, hsucc]
    rcases hper (t - 1) with h | h <;> rw [h] <;> rfl

end IceNineLife
