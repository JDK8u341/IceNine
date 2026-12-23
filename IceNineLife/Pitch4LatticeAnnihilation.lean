/-
  Pitch4LatticeAnnihilation.lean

  标准康威生命游戏（B3/S23）中**任意尺寸 `n × m`（高宽均任意无界！）Pitch-4 `2×2` 方块晶格**的
  真有限支撑全平面湮灭、无超稳定、无永久死核、非黑洞与全点任意晚可重燃定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  核心几何机制：
  1. **Chebyshev 距离 ≥ 3 叠加解耦定理（`evolve_overlay_disjoint_sep`）**：
     只要前 `T` 代内两个格局的所有活细胞始终保持切比雪夫距离 `≥ 3`，叠加演化严格等于各自演化的并。
  2. **滑翔机紧致 `3×3` 飞行盒与多滑翔机齐射无干涉定理（`gliderGrid_tight_box`, `glidersGrid_evolve_mul4`）**：
     任意时刻 `t`（记 `k = t / 4`），从 `q` 发射的 5 细胞滑翔机严格落在 `[q.1 + k, q.1 + k + 3] × [q.2 - k - 1, q.2 - k + 2]` 内；
     故任意组初始坐标两两切比雪夫距离 `≥ 6` 的滑翔机在任意 `4 * D` 代内互不干涉地同步平移 `(+D, -D)`。
  3. **8 步单滑翔机精确清零方块（`glider_block_hit8`）**：
     位于 `(-4, 3)` 的单枚滑翔机与位于 `[0, 1] × [-1, 0]` 的 `2×2` 方块在恰好 `8` 代内共同化为全零，
     且全过程所有活细胞严格落在 `[-4, 1] × [-1, 5]` 内（右界 `x ≤ 1`、下界 `y ≥ -1`），
     与所有按 `(-y, x)` 字典序排在其后的 Pitch-4 方块（满足 `y' ≤ -4` 或 `x' ≥ 4`）始终保持切比雪夫距离 `≥ 3`！
  4. **归纳慢齐射清剥定理（`pitch4Sorted_glider_annihilation`）**：
     对**任意** Pitch-4 字典序分离的有限方块列表 `L`（特别是**任意 `n × m` 二维 Pitch-4 方块阵列**，
     宽度与高度均可任意大！），在 `t = 0` 时于西北象限一次部署 `|L|` 枚互不干涉的 5 细胞滑翔机，
     即可在有限步内将整个 `n × m` 阵列彻底清零！
  5. **通用有限支撑湮灭 ⇒ 非黑洞定理（`finiteSupport_annihilation_not_blackHole`）**：
     若任意有限种子存在有限支撑湮灭器，则在远端叠加单个静物 `2×2` 方块即可直接否定 `IsBlackHolePattern`！
-/

import IceNineLife.SharpObstructions

namespace IceNineLife

/-! ### 第一部分：Chebyshev 距离 ≥ 3 通用叠加解耦定理 -/

/-- 两坐标切比雪夫距离 ≥ 3（即 `|p.1 - q.1| ≥ 3 ∨ |p.2 - q.2| ≥ 3`）。 -/
def Sep3 (p q : Coord) : Prop :=
  p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3

/-- 两滑翔机基准点切比雪夫距离 ≥ 6（保证飞行全过程始终满足 `Sep3`）。 -/
def Sep6 (p q : Coord) : Prop :=
  p.1 - q.1 ≥ 6 ∨ q.1 - p.1 ≥ 6 ∨ p.2 - q.2 ≥ 6 ∨ q.2 - p.2 ≥ 6

/-- **通用切比雪夫-3 叠加解耦定理**：
    若在前 `T` 代内 `g₁` 与 `g₂` 的任意一对活细胞始终保持切比雪夫距离 `≥ 3`，
    则叠加格局 `g₁ ∨ g₂` 在所有 `t ≤ T` 代精确等于 `evolve g₁ t ∨ evolve g₂ t`！ -/
theorem evolve_overlay_disjoint_sep {g₁ g₂ : Grid} {T : Nat}
    (hsep : ∀ t : Nat, t < T → ∀ p q : Coord,
      evolve g₁ t p = true → evolve g₂ t q = true → Sep3 p q) :
    ∀ t : Nat, t ≤ T → ∀ p : Coord,
      evolve (overlayGrid g₁ g₂) t p = overlayGrid (evolve g₁ t) (evolve g₂ t) p := by
  intro t
  induction t with
  | zero => intro _ p; rfl
  | succ k ih =>
    intro hle p
    have hk : k < T := by omega
    change step (evolve (overlayGrid g₁ g₂) k) p =
      overlayGrid (step (evolve g₁ k)) (step (evolve g₂ k)) p
    rw [step_congr (ih (by omega)) p]
    by_cases h1 : ∃ δ : Coord, InBox 1 δ ∧ evolve g₁ k (coordAdd p δ) = true
    · rcases h1 with ⟨δ₀, hδ₀, hg1⟩
      have hg2_zero : ∀ δ : Coord, InBox 1 δ → evolve g₂ k (coordAdd p δ) = false := by
        intro δ hδ
        cases hv : evolve g₂ k (coordAdd p δ) with
        | false => rfl
        | true =>
          exfalso
          have hs := hsep k hk (coordAdd p δ₀) (coordAdd p δ) hg1 hv
          rcases hδ₀ with ⟨a1, b1, c1, d1⟩
          rcases hδ with ⟨a2, b2, c2, d2⟩
          dsimp only [Sep3, coordAdd] at hs; omega
      have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₁ k (coordAdd p δ) := by
        intro δ hδ
        simp only [overlayGrid, hg2_zero δ hδ, Bool.or_false]
      rw [step_local_agree hloc]
      have hs2 : step (evolve g₂ k) p = false :=
        step_uniform_neighborhood (evolve g₂ k) p false (fun dx dy hx1 hx2 hy1 hy2 =>
          hg2_zero (dx, dy) ⟨hx1, hx2, hy1, hy2⟩)
      simp only [overlayGrid, hs2, Bool.or_false]
    · have hg1_zero : ∀ δ : Coord, InBox 1 δ → evolve g₁ k (coordAdd p δ) = false := by
        intro δ hδ
        cases hv : evolve g₁ k (coordAdd p δ) with
        | false => rfl
        | true => exact False.elim (h1 ⟨δ, hδ, hv⟩)
      have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₂ k (coordAdd p δ) := by
        intro δ hδ
        simp only [overlayGrid, hg1_zero δ hδ, Bool.false_or]
      rw [step_local_agree hloc]
      have hs1 : step (evolve g₁ k) p = false :=
        step_uniform_neighborhood (evolve g₁ k) p false (fun dx dy hx1 hx2 hy1 hy2 =>
          hg1_zero (dx, dy) ⟨hx1, hx2, hy1, hy2⟩)
      simp only [overlayGrid, hs1, Bool.false_or]

/-! ### 第二部分：滑翔机紧致 `3×3` 飞行盒与多滑翔机齐射引理 -/

private theorem coord_beq_false_p4 {a b c d : Int} (h : a ≠ c ∨ b ≠ d) :
    ((a, b) == (c, d)) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]; omega

private theorem glider0_step1 (p : Coord) : step glider0 p = glider1 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -1 ∨ y > 3
  · rw [step_uniform_neighborhood glider0 (x, y) false (fun dx dy _ _ _ _ => by
      unfold glider0 coordAdd
      rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
        coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl)]
    unfold glider1
    rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
      coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem glider0_step2 (p : Coord) : step glider1 p = glider2 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -2 ∨ y > 2
  · rw [step_uniform_neighborhood glider1 (x, y) false (fun dx dy _ _ _ _ => by
      unfold glider1 coordAdd
      rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
        coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl)]
    unfold glider2
    rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
      coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem glider0_step3 (p : Coord) : step glider2 p = glider3 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -2 ∨ y > 2
  · rw [step_uniform_neighborhood glider2 (x, y) false (fun dx dy _ _ _ _ => by
      unfold glider2 coordAdd
      rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
        coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl)]
    unfold glider3
    rw [coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega),
      coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega), coord_beq_false_p4 (by omega)]; rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem glider0_rem_box (r : Nat) (hr : r < 4) (p : Coord) (h : evolve glider0 r p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 3 ∧ -1 ≤ p.2 ∧ p.2 ≤ 2 := by
  rcases p with ⟨x, y⟩
  have hcs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcs with rfl | rfl | rfl | rfl
  · unfold evolve glider0 at h
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h; omega
  · change step glider0 (x, y) = true at h
    rw [glider0_step1] at h; unfold glider1 at h
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h; omega
  · change step (step glider0) (x, y) = true at h
    rw [show step glider0 = glider1 from funext glider0_step1, glider0_step2] at h
    unfold glider2 at h
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h; omega
  · change step (step (step glider0)) (x, y) = true at h
    rw [show step glider0 = glider1 from funext glider0_step1,
      show step glider1 = glider2 from funext glider0_step2, glider0_step3] at h
    unfold glider3 at h
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h; omega

/-- **滑翔机紧致飞行盒定理**：任意时刻 `t`，`gliderGrid q` 的所有活细胞严格落在宽 3 高 3 的移动盒内！ -/
theorem gliderGrid_tight_box (q : Coord) (t : Nat) (p : Coord) (h : evolve (gliderGrid q) t p = true) :
    q.1 + ((t / 4 : Nat) : Int) ≤ p.1 ∧ p.1 ≤ q.1 + ((t / 4 : Nat) : Int) + 3 ∧
    q.2 - ((t / 4 : Nat) : Int) - 1 ≤ p.2 ∧ p.2 ≤ q.2 - ((t / 4 : Nat) : Int) + 2 := by
  have hdiv : t = 4 * (t / 4) + (t % 4) := by omega
  rw [hdiv] at h
  unfold gliderGrid at h
  rw [evolve_translate, evolve_add] at h
  have hmul : evolve glider0 (4 * (t / 4)) = translate (-((t / 4 : Nat) : Int), ((t / 4 : Nat) : Int)) glider0 := by
    funext z; rw [evolve_glider0_mul4]; rcases z with ⟨zx, zy⟩
    simp only [translate, coordAdd]; exact congrArg glider0 (Prod.ext (by omega) (by omega))
  rw [hmul, evolve_translate] at h
  have hb := glider0_rem_box (t % 4) (by omega) _ h
  rcases q with ⟨qx, qy⟩; rcases p with ⟨px, py⟩
  simp only [coordAdd, coordNeg] at hb
  omega

/-- 单枚滑翔机演化 `4 * D` 代精确移位 `(+D, -D)`。 -/
theorem gliderGrid_evolve_mul4 (q : Coord) (D : Nat) :
    evolve (gliderGrid q) (4 * D) = gliderGrid (q.1 + (D : Int), q.2 - (D : Int)) := by
  funext p
  unfold gliderGrid
  rw [evolve_translate, evolve_glider0_mul4]
  rcases q with ⟨qx, qy⟩; rcases p with ⟨px, py⟩
  simp only [translate, coordAdd, coordNeg]
  exact congrArg glider0 (Prod.ext (by omega) (by omega))

/-- 由一组滑翔机基准点叠加构成的格局。 -/
def glidersGrid : List Coord → Grid
  | [] => fun _ => false
  | q :: qs => overlayGrid (gliderGrid q) (glidersGrid qs)

/-- 滑翔机列表满足两两 `Sep6`（从而全时域飞行互不干涉）。 -/
def GlidersSep6 : List Coord → Prop
  | [] => True
  | q :: qs => (∀ q' ∈ qs, Sep6 q q') ∧ GlidersSep6 qs

def shiftGliders (D : Int) (G : List Coord) : List Coord :=
  G.map (fun q => (q.1 + D, q.2 - D))

theorem glidersSep6_shift (D : Int) : ∀ {G : List Coord}, GlidersSep6 G → GlidersSep6 (shiftGliders D G)
  | [], _ => trivial
  | q :: qs, ⟨hq, hqs⟩ => by
    refine ⟨?_, glidersSep6_shift D hqs⟩
    intro q' hq'
    simp only [List.mem_map] at hq'
    rcases hq' with ⟨r, hr, rfl⟩
    have hs := hq r hr
    dsimp only [Sep6] at hs ⊢; omega

theorem glidersGrid_tight_box_mem :
    ∀ {G : List Coord}, GlidersSep6 G → ∀ (t : Nat) (p : Coord),
      evolve (glidersGrid G) t p = true → ∃ q ∈ G, evolve (gliderGrid q) t p = true
  | [], _, t, p, h => by
    change evolve (fun _ => false) t p = true at h
    rw [evolve_empty] at h; cases h
  | q :: qs, ⟨hq, hqs⟩, t, p, h => by
    have hdisj : ∀ s : Nat, s < t → ∀ p₁ p₂ : Coord,
        evolve (gliderGrid q) s p₁ = true → evolve (glidersGrid qs) s p₂ = true → Sep3 p₁ p₂ := by
      intro s _ p₁ p₂ h1 h2
      rcases glidersGrid_tight_box_mem hqs s p₂ h2 with ⟨q', hq', h2'⟩
      have b1 := gliderGrid_tight_box q s p₁ h1
      have b2 := gliderGrid_tight_box q' s p₂ h2'
      have hs6 := hq q' hq'
      dsimp only [Sep6] at hs6; dsimp only [Sep3]; omega
    change evolve (overlayGrid (gliderGrid q) (glidersGrid qs)) t p = true at h
    rw [evolve_overlay_disjoint_sep hdisj t (Nat.le_refl t) p] at h
    simp only [overlayGrid, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨q, List.mem_cons_self, h1⟩
    · rcases glidersGrid_tight_box_mem hqs t p h2 with ⟨q', hq', h2'⟩
      exact ⟨q', List.mem_cons_of_mem q hq', h2'⟩

theorem glidersGrid_evolve_mul4 :
    ∀ {G : List Coord}, GlidersSep6 G → ∀ D : Nat,
      evolve (glidersGrid G) (4 * D) = glidersGrid (shiftGliders (D : Int) G)
  | [], _, D => funext fun p => evolve_empty (4 * D) p
  | q :: qs, ⟨hq, hqs⟩, D => by
    have hdisj : ∀ s : Nat, s < 4 * D → ∀ p₁ p₂ : Coord,
        evolve (gliderGrid q) s p₁ = true → evolve (glidersGrid qs) s p₂ = true → Sep3 p₁ p₂ := by
      intro s _ p₁ p₂ h1 h2
      rcases glidersGrid_tight_box_mem hqs s p₂ h2 with ⟨q', hq', h2'⟩
      have b1 := gliderGrid_tight_box q s p₁ h1
      have b2 := gliderGrid_tight_box q' s p₂ h2'
      have hs6 := hq q' hq'
      dsimp only [Sep6] at hs6; dsimp only [Sep3]; omega
    funext p
    change evolve (overlayGrid (gliderGrid q) (glidersGrid qs)) (4 * D) p = _
    rw [evolve_overlay_disjoint_sep hdisj (4 * D) (Nat.le_refl _) p]
    rw [gliderGrid_evolve_mul4 q D, glidersGrid_evolve_mul4 hqs D]
    rfl

/-! ### 第三部分：`2×2` 方块静物与 8 步单滑翔机精确湮灭碰撞 -/

/-- 左上角在 `b = (bx, by)` 的 `2×2` 方块（占据 `[bx, bx + 1] × [by - 1, by]`）。 -/
def p4BlockGrid (b : Coord) : Grid :=
  fun p => decide (b.1 ≤ p.1 ∧ p.1 ≤ b.1 + 1 ∧ b.2 - 1 ≤ p.2 ∧ p.2 ≤ b.2)

theorem p4BlockGrid_stillLife (b : Coord) : step (p4BlockGrid b) = p4BlockGrid b := by
  funext ⟨x, y⟩
  by_cases hfar : x < b.1 - 1 ∨ x > b.1 + 2 ∨ y < b.2 - 2 ∨ y > b.2 + 1
  · rw [step_uniform_neighborhood (p4BlockGrid b) (x, y) false (fun dx dy hdx1 hdx2 hdy1 hdy2 => by
      simp only [p4BlockGrid, coordAdd]
      exact decide_eq_false (by omega))]
    simp only [p4BlockGrid]
    exact (decide_eq_false (by omega)).symm
  · have hx : x = b.1 - 1 ∨ x = b.1 ∨ x = b.1 + 1 ∨ x = b.1 + 2 := by omega
    have hy : y = b.2 - 2 ∨ y = b.2 - 1 ∨ y = b.2 ∨ y = b.2 + 1 := by omega
    have hval : ∀ ax ay : Int, p4BlockGrid b (ax, ay) =
        decide (0 ≤ ax - b.1 ∧ ax - b.1 ≤ 1 ∧ -1 ≤ ay - b.2 ∧ ay - b.2 ≤ 0) := fun ax ay => by
      simp only [p4BlockGrid]; exact decide_eq_decide.mpr (by omega)
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      (simp only [step, liveNeighbors, coordAdd, hval,
         show b.1 - 1 + -1 - b.1 = -2 by omega, show b.1 - 1 + 0 - b.1 = -1 by omega,
         show b.1 - 1 + 1 - b.1 = 0 by omega, show b.1 + -1 - b.1 = -1 by omega,
         show b.1 + 0 - b.1 = 0 by omega,
         show b.1 + 1 + -1 - b.1 = 0 by omega, show b.1 + 1 + 0 - b.1 = 1 by omega,
         show b.1 + 1 + 1 - b.1 = 2 by omega, show b.1 + 2 + -1 - b.1 = 1 by omega,
         show b.1 + 2 + 0 - b.1 = 2 by omega, show b.1 + 2 + 1 - b.1 = 3 by omega,
         show b.1 - 1 - b.1 = -1 by omega, show b.1 - b.1 = 0 by omega,
         show b.1 + 1 - b.1 = 1 by omega, show b.1 + 2 - b.1 = 2 by omega,
         show b.2 - 2 + -1 - b.2 = -3 by omega, show b.2 - 2 + 0 - b.2 = -2 by omega,
         show b.2 - 2 + 1 - b.2 = -1 by omega, show b.2 - 1 + -1 - b.2 = -2 by omega,
         show b.2 - 1 + 0 - b.2 = -1 by omega, show b.2 - 1 + 1 - b.2 = 0 by omega,
         show b.2 + -1 - b.2 = -1 by omega, show b.2 + 0 - b.2 = 0 by omega,
         show b.2 + 1 - b.2 = 1 by omega, show b.2 + 1 + -1 - b.2 = 0 by omega,
         show b.2 + 1 + 0 - b.2 = 1 by omega, show b.2 + 1 + 1 - b.2 = 2 by omega,
         show b.2 - 2 - b.2 = -2 by omega, show b.2 - 1 - b.2 = -1 by omega,
         show b.2 - b.2 = 0 by omega]; decide)

theorem p4BlockGrid_evolve (b : Coord) (t : Nat) : evolve (p4BlockGrid b) t = p4BlockGrid b := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change step (evolve (p4BlockGrid b) k) = p4BlockGrid b
    rw [ih, p4BlockGrid_stillLife]

/-- 8 步碰撞的 8 帧显式有限坐标列表（全部活细胞严格落在 `[-4, 1] × [-1, 5]` 内！）。 -/
private def hitFrames : Nat → List Coord
  | 0 => [(-4, 3), (-3, 3), (-3, 5), (-2, 3), (-2, 4), (0, -1), (0, 0), (1, -1), (1, 0)]
  | 1 => [(-4, 4), (-3, 2), (-3, 3), (-2, 3), (-2, 4), (0, -1), (0, 0), (1, -1), (1, 0)]
  | 2 => [(-4, 3), (-3, 2), (-2, 2), (-2, 3), (-2, 4), (0, -1), (0, 0), (1, -1), (1, 0)]
  | 3 => [(-3, 2), (-3, 4), (-2, 2), (-2, 3), (-1, 3), (0, -1), (0, 0), (1, -1), (1, 0)]
  | 4 => [(-3, 2), (-2, 2), (-2, 4), (-1, 2), (-1, 3), (0, -1), (0, 0), (1, -1), (1, 0)]
  | 5 => [(-3, 3), (-2, 1), (-2, 2), (-1, 1), (-1, 2), (-1, 3), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)]
  | 6 => [(-3, 2), (-2, 1), (-1, 3), (0, -1), (1, -1), (1, 1)]
  | 7 => [(-2, 2), (0, 0), (1, 0)]
  | _ => []

private def hitGrid (k : Nat) : Grid :=
  fun p => (hitFrames k).contains p

private def hitStepCheck (k : Nat) (x y : Int) : Bool :=
  let g := hitGrid k
  let c := g (x, y)
  let n :=
    boolToNat (g (x - 1, y - 1)) + boolToNat (g (x - 1, y)) + boolToNat (g (x - 1, y + 1)) +
    boolToNat (g (x, y - 1)) + boolToNat (g (x, y + 1)) +
    boolToNat (g (x + 1, y - 1)) + boolToNat (g (x + 1, y)) + boolToNat (g (x + 1, y + 1))
  lifeRule c n == hitGrid (k + 1) (x, y)

private theorem hitFrames_in_box :
    (List.range 9).all (fun k =>
      (hitFrames k).all (fun p => decide (-4 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 5))) = true := by
  decide

private theorem hitFrames_step_box :
    (List.range 8).all (fun k =>
      (List.range 8).all (fun ix =>
        (List.range 9).all (fun iy =>
          hitStepCheck k ((ix : Int) - 5) ((iy : Int) - 2)))) = true := by
  decide

private theorem hitGrid_far_false (k : Nat) (hk : k ≤ 8) (p : Coord)
    (hout : p.1 < -4 ∨ p.1 > 1 ∨ p.2 < -1 ∨ p.2 > 5) :
    hitGrid k p = false := by
  cases hv : hitGrid k p with
  | false => rfl
  | true =>
    exfalso
    have hmem : p ∈ hitFrames k := List.contains_iff_mem.mp hv
    have hall1 := List.all_eq_true.mp hitFrames_in_box k (List.mem_range.mpr (by omega))
    have hall2 := List.all_eq_true.mp hall1 p hmem
    simp only [decide_eq_true_eq] at hall2; omega

private theorem step_hitGrid (k : Nat) (hk : k < 8) (p : Coord) :
    step (hitGrid k) p = hitGrid (k + 1) p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -5 ∨ x > 2 ∨ y < -2 ∨ y > 6
  · rw [step_uniform_neighborhood (hitGrid k) (x, y) false (fun dx dy _ _ _ _ =>
      hitGrid_far_false k (by omega) (coordAdd (x, y) (dx, dy)) (by dsimp only [coordAdd]; omega))]
    exact (hitGrid_far_false (k + 1) (by omega) (x, y) (by omega)).symm
  · have hix : (x + 5).toNat < 8 := by omega
    have hiy : (y + 2).toNat < 9 := by omega
    have h1 := List.all_eq_true.mp hitFrames_step_box k (List.mem_range.mpr hk)
    have h2 := List.all_eq_true.mp h1 (x + 5).toNat (List.mem_range.mpr hix)
    have h3 := List.all_eq_true.mp h2 (y + 2).toNat (List.mem_range.mpr hiy)
    have ex : (((x + 5).toNat : Int) - 5) = x := by omega
    have ey : (((y + 2).toNat : Int) - 2) = y := by omega
    rw [ex, ey] at h3
    have heq := eq_of_beq h3
    rw [← heq]
    simp only [step, liveNeighbors, coordAdd,
      show x + -1 = x - 1 by omega, show x + 0 = x by omega,
      show y + -1 = y - 1 by omega, show y + 0 = y by omega]

private theorem hitGrid0_eq_overlay :
    hitGrid 0 = overlayGrid (gliderGrid (-4, 3)) (p4BlockGrid (0, 0)) := by
  funext ⟨x, y⟩
  by_cases hfar : x < -4 ∨ x > 1 ∨ y < -1 ∨ y > 5
  · have hl := hitGrid_far_false 0 (by omega) (x, y) hfar
    have hg : gliderGrid (-4, 3) (x, y) = false := by
      cases hv : gliderGrid (-4, 3) (x, y) with
      | false => rfl
      | true =>
        exfalso
        have hb := gliderGrid_tight_box (-4, 3) 0 (x, y) hv
        simp only [Nat.zero_div] at hb; omega
    have hb : p4BlockGrid (0, 0) (x, y) = false := by
      simp only [p4BlockGrid, decide_eq_false_iff_not]; omega
    simp [hl, overlayGrid, hg, hb]
  · have hx : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem evolve_hitGrid (k : Nat) (hk : k ≤ 8) :
    evolve (overlayGrid (gliderGrid (-4, 3)) (p4BlockGrid (0, 0))) k = hitGrid k := by
  rw [← hitGrid0_eq_overlay]
  induction k with
  | zero => rfl
  | succ m ih =>
    funext p
    change step (evolve (hitGrid 0) m) p = hitGrid (m + 1) p
    rw [ih (by omega)]
    exact step_hitGrid m (by omega) p

/-- **平移版 8 步清零引理**：对任意方块坐标 `b`，位于 `(b.1 - 4, b.2 + 3)` 的单枚滑翔机
    在恰好 8 步后将其化为全零，且全过程所有活细胞严格落在 `[b.1 - 4, b.1 + 1] × [b.2 - 1, b.2 + 5]` 内！ -/
theorem glider_block_hit8 (b : Coord) :
    (∀ p : Coord, evolve (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) 8 p = false) ∧
    (∀ t : Nat, t ≤ 8 → ∀ p : Coord,
      evolve (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) t p = true →
      b.1 - 4 ≤ p.1 ∧ p.1 ≤ b.1 + 1 ∧ b.2 - 1 ≤ p.2 ∧ p.2 ≤ b.2 + 5) := by
  have htr : overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b) =
      translate (coordNeg b) (overlayGrid (gliderGrid (-4, 3)) (p4BlockGrid (0, 0))) := by
    funext ⟨x, y⟩
    simp only [overlayGrid, gliderGrid, p4BlockGrid, translate, coordAdd, coordNeg]
    congr 1
    · exact congrArg glider0 (Prod.ext (by omega) (by omega))
    · exact decide_eq_decide.mpr (by omega)
  constructor
  · intro p
    rw [htr, evolve_translate, evolve_hitGrid 8 (Nat.le_refl 8)]
    rfl
  · intro t ht p hp
    rw [htr, evolve_translate, evolve_hitGrid t ht] at hp
    have hmem : coordAdd p (coordNeg b) ∈ hitFrames t := List.contains_iff_mem.mp hp
    have hall1 := List.all_eq_true.mp hitFrames_in_box t (List.mem_range.mpr (by omega))
    have hall2 := List.all_eq_true.mp hall1 (coordAdd p (coordNeg b)) hmem
    rcases p with ⟨px, py⟩; rcases b with ⟨bx, by_⟩
    have hdec := of_decide_eq_true hall2
    simp only [coordAdd, coordNeg] at hdec; omega

/-! ### 第四部分：Pitch-4 字典序方块晶格的普遍有限支撑慢齐射湮灭定理（任意 `n × m`！） -/

/-- 由一组方块左上角坐标叠加构成的格局。 -/
def blocksGrid : List Coord → Grid
  | [] => fun _ => false
  | b :: bs => overlayGrid (p4BlockGrid b) (blocksGrid bs)

/-- Pitch-4 字典序分离谓词：对列表 `b :: bs`，每个后续方块 `b' ∈ bs` 要么严格位于下方至少 4 行
    （`b'.2 ≤ b.2 - 4`），要么同行且严格位于右侧至少 4 列（`b'.2 = b.2 ∧ b'.1 ≥ b.1 + 4`）。 -/
def Pitch4Sorted : List Coord → Prop
  | [] => True
  | b :: bs =>
    (∀ b' ∈ bs, b'.2 ≤ b.2 - 4 ∨ (b'.2 = b.2 ∧ b'.1 ≥ b.1 + 4)) ∧ Pitch4Sorted bs

theorem blocksGrid_live_mem : ∀ {L : List Coord} {p : Coord}, blocksGrid L p = true → ∃ b ∈ L, p4BlockGrid b p = true
  | [], _, h => by cases h
  | b :: bs, p, h => by
    simp only [blocksGrid, overlayGrid, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨b, List.mem_cons_self, h1⟩
    · rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      exact ⟨b', List.mem_cons_of_mem b hb', h2'⟩

theorem blocksGrid_stillLife : ∀ {L : List Coord}, Pitch4Sorted L → step (blocksGrid L) = blocksGrid L
  | [], _ => funext fun p => evolve_empty 1 p
  | b :: bs, ⟨hb, hbs⟩ => by
    have hdisj : ∀ s : Nat, s < 1 → ∀ p₁ p₂ : Coord,
        evolve (p4BlockGrid b) s p₁ = true → evolve (blocksGrid bs) s p₂ = true → Sep3 p₁ p₂ := by
      intro s hs p₁ p₂ h1 h2
      have hs0 : s = 0 := by omega
      subst hs0
      change p4BlockGrid b p₁ = true at h1
      change blocksGrid bs p₂ = true at h2
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      have hsep := hb b' hb'
      simp only [p4BlockGrid, decide_eq_true_eq] at h1 h2'
      dsimp only [Sep3]; omega
    funext p
    change evolve (overlayGrid (p4BlockGrid b) (blocksGrid bs)) 1 p = _
    rw [evolve_overlay_disjoint_sep hdisj 1 (Nat.le_refl 1) p]
    change overlayGrid (step (p4BlockGrid b)) (step (blocksGrid bs)) p = _
    rw [p4BlockGrid_stillLife b, blocksGrid_stillLife hbs]
    rfl

theorem blocksGrid_evolve {L : List Coord} (hL : Pitch4Sorted L) (t : Nat) :
    evolve (blocksGrid L) t = blocksGrid L := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change step (evolve (blocksGrid L) k) = blocksGrid L
    rw [ih, blocksGrid_stillLife hL]

/-- **核心归纳定理（任意 Pitch-4 字典序有限方块集合的普遍多滑翔机慢齐射湮灭）**：
    对任意 `Pitch4Sorted L` 与任意西北发射门限 `M : Int`（确保滑翔机严格落在种子包围盒外），
    存在两两 `Sep6` 分离的滑翔机列表 `G`（所有滑翔机基准点满足 `q.1 ≤ -M ∧ q.2 ≥ M`）与有限时间 `T₀`，
    使得 `overlayGrid (glidersGrid G) (blocksGrid L)` 在第 `T₀` 步全平面严格归零！ -/
theorem pitch4Sorted_glider_annihilation :
    ∀ (L : List Coord), Pitch4Sorted L → ∀ M : Int,
      ∃ (G : List Coord) (T₀ : Nat),
        GlidersSep6 G ∧
        (∀ q ∈ G, q.1 ≤ -M ∧ q.2 ≥ M) ∧
        (∀ p : Coord, evolve (overlayGrid (glidersGrid G) (blocksGrid L)) T₀ p = false)
  | [], _, _ => by
    refine ⟨[], 0, trivial, ?_, ?_⟩
    · intro q hq; cases hq
    · intro p; rfl
  | b :: bs, ⟨hb, hbs⟩, M => by
    have hL : Pitch4Sorted (b :: bs) := ⟨hb, hbs⟩
    let K : Nat := M.natAbs + b.1.natAbs + b.2.natAbs + 10
    let qb : Coord := (b.1 - 4 - (K : Int), b.2 + 3 + (K : Int))
    let M_tail : Int := M.natAbs + b.1.natAbs + b.2.natAbs + (K : Int) + 30
    rcases pitch4Sorted_glider_annihilation bs hbs M_tail with ⟨G_bs, T_bs, hSep_bs, hNW_bs, hDead_bs⟩
    let D : Nat := K + 2
    let G_bs0 : List Coord := shiftGliders (-(D : Int)) G_bs
    let G : List Coord := qb :: G_bs0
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
      rw [blocksGrid_evolve hL t] at h2
      have b1 := gliderGrid_tight_box qb t p₁ h1
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      simp only [p4BlockGrid, decide_eq_true_eq] at h2'
      have hby : b'.2 ≤ b.2 := by
        simp only [List.mem_cons] at hb'
        rcases hb' with rfl | hb''
        · omega
        · rcases hb b' hb'' with hlt | ⟨heq, _⟩ <;> omega
      dsimp only [Sep3, qb] at b1 ⊢; omega
    have hactive_4K : evolve active0 (4 * K) =
        overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (blocksGrid (b :: bs)) := by
      funext p
      rw [evolve_overlay_disjoint_sep hsep1 (4 * K) (Nat.le_refl _) p,
        gliderGrid_evolve_mul4 qb K, blocksGrid_evolve hL (4 * K)]
      congr 1; congr 1; dsimp only [qb]; apply Prod.ext <;> omega
    have hsep2 : ∀ t : Nat, t < 8 → ∀ p₁ p₂ : Coord,
        evolve (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) t p₁ = true →
        evolve (blocksGrid bs) t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      have hb1 := (glider_block_hit8 b).2 t (by omega) p₁ h1
      rw [blocksGrid_evolve hbs t] at h2
      rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
      simp only [p4BlockGrid, decide_eq_true_eq] at h2'
      have hord := hb b' hb'
      dsimp only [Sep3]; omega
    have hassoc : overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (blocksGrid (b :: bs)) =
        overlayGrid (overlayGrid (gliderGrid (b.1 - 4, b.2 + 3)) (p4BlockGrid b)) (blocksGrid bs) := by
      funext p; exact (Bool.or_assoc _ _ _).symm
    have hactive_4D : evolve active0 (4 * D) = blocksGrid bs := by
      funext p
      have h4D : 4 * D = 4 * K + 8 := by dsimp only [D]; omega
      rw [h4D, evolve_add, hactive_4K, hassoc,
        evolve_overlay_disjoint_sep hsep2 8 (Nat.le_refl 8) p]
      simp only [overlayGrid, (glider_block_hit8 b).1 p, blocksGrid_evolve hbs 8, Bool.false_or]
    have hactive_ymax : ∀ t : Nat, t < 4 * D → ∀ p : Coord,
        evolve active0 t p = true → p.2 ≤ b.2 + (K : Int) + 6 := by
      intro t ht p hp
      by_cases ht1 : t < 4 * K
      · rw [evolve_overlay_disjoint_sep hsep1 t (by omega) p] at hp
        simp only [overlayGrid, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · have b1 := gliderGrid_tight_box qb t p h1
          dsimp only [qb] at b1; omega
        · rw [blocksGrid_evolve hL t] at h2
          rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
          simp only [p4BlockGrid, decide_eq_true_eq] at h2'
          have hby : b'.2 ≤ b.2 := by
            simp only [List.mem_cons] at hb'
            rcases hb' with rfl | hb''
            · omega
            · rcases hb b' hb'' with hlt | ⟨heq, _⟩ <;> omega
          omega
      · have hsplit : t = 4 * K + (t - 4 * K) := by omega
        have ht2 : t - 4 * K < 8 := by dsimp only [D] at ht; omega
        rw [hsplit, evolve_add, hactive_4K, hassoc,
          evolve_overlay_disjoint_sep hsep2 (t - 4 * K) (by omega) p] at hp
        simp only [overlayGrid, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · have hb1 := (glider_block_hit8 b).2 (t - 4 * K) (by omega) p h1; omega
        · rw [blocksGrid_evolve hbs (t - 4 * K)] at h2
          rcases blocksGrid_live_mem h2 with ⟨b', hb', h2'⟩
          simp only [p4BlockGrid, decide_eq_true_eq] at h2'
          rcases hb b' hb' with hlt | ⟨heq, _⟩ <;> omega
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
      dsimp only [Sep3]
      have hdiv : (t / 4 : Nat) ≤ D := by omega
      dsimp only [D, M_tail] at hrNW b1 hdiv ⊢; omega
    have he4D : evolve (overlayGrid (glidersGrid G) (blocksGrid (b :: bs))) (4 * D) =
        overlayGrid (glidersGrid G_bs) (blocksGrid bs) := by
      funext p
      rw [hrearr, evolve_overlay_disjoint_sep hsep_main (4 * D) (Nat.le_refl _) p,
        glidersGrid_evolve_mul4 hSep_bs0 D, hactive_4D]
      have hback : shiftGliders (D : Int) G_bs0 = G_bs := by
        simp only [G_bs0, shiftGliders, List.map_map]
        have hcomp : ((fun q : Coord => (q.1 + (D : Int), q.2 - (D : Int))) ∘
            (fun q : Coord => (q.1 + -(D : Int), q.2 - -(D : Int)))) = id := by
          funext ⟨qx, qy⟩; simp only [Function.comp_apply, id_eq]; apply Prod.ext <;> omega
        rw [hcomp, List.map_id]
      rw [hback]
    intro p
    rw [evolve_add, he4D]
    exact hDead_bs p

/-! ### 第五部分：任意尺寸 `n × m` Pitch-4 方块阵列的显式构造与全面否定推论 -/

/-- 生成第 `j` 行（`y = -4 * j`）从 `i = 0` 到 `n - 1` 的 Pitch-4 方块中心列表。 -/
def pitch4Row (n : Nat) (j : Nat) : List Coord :=
  (List.range n).map (fun (i : Nat) => (4 * (i : Int), -(4 * (j : Int))))

/-- 生成任意尺寸 `n × m`（`n` 列 × `m` 行）的 Pitch-4 方块中心列表（按 `(-y, x)` 严格字典序排列）。 -/
def pitch4RectList (n m : Nat) : List Coord :=
  (List.range m).flatMap (fun (j : Nat) => pitch4Row n j)

private theorem pitch4Row_sorted (start len j : Nat) :
    Pitch4Sorted ((List.range len).map (fun (k : Nat) => (4 * ((start + k : Nat) : Int), -(4 * (j : Int))))) := by
  induction len generalizing start with
  | zero => trivial
  | succ l ih =>
    have hmap : (List.range (l + 1)).map (fun (k : Nat) => (4 * ((start + k : Nat) : Int), -(4 * (j : Int)))) =
        (4 * (start : Int), -(4 * (j : Int))) ::
        (List.range l).map (fun (k : Nat) => (4 * (((start + 1) + k : Nat) : Int), -(4 * (j : Int)))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hhead : (4 * ((start + 0 : Nat) : Int), -(4 * (j : Int))) = (4 * (start : Int), -(4 * (j : Int))) := by
        apply Prod.ext <;> omega
      have hfun : ((fun (k : Nat) => (4 * ((start + k : Nat) : Int), -(4 * (j : Int)))) ∘ Nat.succ) =
          (fun (k : Nat) => (4 * (((start + 1) + k : Nat) : Int), -(4 * (j : Int)))) := by
        funext k; simp only [Function.comp_apply]; apply Prod.ext <;> omega
      rw [hhead, hfun]
    rw [hmap]
    refine ⟨?_, ih (start + 1)⟩
    intro b' hb'
    simp only [List.mem_map] at hb'
    rcases hb' with ⟨k, _, rfl⟩
    exact Or.inr ⟨rfl, by omega⟩

private theorem pitch4Sorted_append :
    ∀ {L₁ L₂ : List Coord}, Pitch4Sorted L₁ → Pitch4Sorted L₂ →
      (∀ b ∈ L₁, ∀ b' ∈ L₂, b'.2 ≤ b.2 - 4 ∨ (b'.2 = b.2 ∧ b'.1 ≥ b.1 + 4)) →
      Pitch4Sorted (L₁ ++ L₂)
  | [], _, _, h2, _ => h2
  | b :: bs, L₂, ⟨hb, hbs⟩, h2, hcross => by
    refine ⟨?_, pitch4Sorted_append hbs h2 (fun x hx y hy => hcross x (List.mem_cons_of_mem b hx) y hy)⟩
    intro b' hb'
    rcases List.mem_append.mp hb' with h | h
    · exact hb b' h
    · exact hcross b List.mem_cons_self b' h

theorem pitch4RectList_sorted (n m : Nat) : Pitch4Sorted (pitch4RectList n m) := by
  have hgen : ∀ (start len : Nat),
      Pitch4Sorted ((List.range len).flatMap (fun (k : Nat) => pitch4Row n (start + k))) := by
    intro start len
    induction len generalizing start with
    | zero => trivial
    | succ l ih =>
      have hfm : (List.range (l + 1)).flatMap (fun (k : Nat) => pitch4Row n (start + k)) =
          pitch4Row n start ++ (List.range l).flatMap (fun (k : Nat) => pitch4Row n ((start + 1) + k)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        have hhead : pitch4Row n (start + 0) = pitch4Row n start := by congr 1
        have hfun : (fun (a : Nat) => pitch4Row n (start + a.succ)) =
            (fun (k : Nat) => pitch4Row n ((start + 1) + k)) := by
          funext k; congr 1; omega
        rw [hhead, hfun]
      rw [hfm]
      apply pitch4Sorted_append
      · have h0 := pitch4Row_sorted 0 n start
        have heq : (List.range n).map (fun (k : Nat) => (4 * ((0 + k : Nat) : Int), -(4 * (start : Int)))) =
            pitch4Row n start := by
          unfold pitch4Row
          have hfun : (fun (k : Nat) => (4 * ((0 + k : Nat) : Int), -(4 * (start : Int)))) =
              (fun (i : Nat) => (4 * (i : Int), -(4 * (start : Int)))) := by
            funext k; apply Prod.ext <;> omega
          rw [hfun]
        rw [← heq]; exact h0
      · exact ih (start + 1)
      · intro b hb b' hb'
        simp only [pitch4Row, List.mem_map] at hb
        rcases hb with ⟨i, _, rfl⟩
        simp only [List.mem_flatMap, pitch4Row, List.mem_map] at hb'
        rcases hb' with ⟨k, _, i', _, rfl⟩
        exact Or.inl (by omega)
  have heq : (List.range m).flatMap (fun (k : Nat) => pitch4Row n (0 + k)) = pitch4RectList n m := by
    unfold pitch4RectList
    have hfun : (fun (k : Nat) => pitch4Row n (0 + k)) = (fun (j : Nat) => pitch4Row n j) := by
      funext k; congr 1; omega
    rw [hfun]
  rw [← heq]; exact hgen 0 m

/-- **主定理（任意尺寸 `n × m` Pitch-4 `2×2` 方块阵列的真有限支撑全平面湮灭定理）**：
    对**任意**宽度 `n : Nat` 与高度 `m : Nat`（高宽均可任意大！），设 `seed` 为其任意有限窗口限制
    （即在 `seed.domain` 上等于 `blocksGrid (pitch4RectList n m)`），则存在真有限支撑格局 `c` 与时间 `T₀`
    使 `MatchesSeed seed c` 且 `evolve c T₀ = empty`！ -/
theorem pitch4_rect_array_finiteSupport_annihilable (n m : Nat) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid (pitch4RectList n m))) :
    ∃ (c : Grid) (R T₀ : Nat),
      MatchesSeed seed c ∧
      (∀ p : Coord, ¬ InBox R p → c p = false) ∧
      (∀ p : Coord, evolve c T₀ p = false) := by
  rcases exists_box_bound seed.domain with ⟨Rs, hRs⟩
  let M : Int := (Rs : Int) + 10
  rcases pitch4Sorted_glider_annihilation (pitch4RectList n m) (pitch4RectList_sorted n m) M with
    ⟨G, T₀, hSep, hNW, hDead⟩
  rcases exists_box_bound G with ⟨Rg, hRg⟩
  let R : Nat := Rg + 4 * n + 4 * m + 10
  let c : Grid := overlayGrid (glidersGrid G) (blocksGrid (pitch4RectList n m))
  refine ⟨c, R, T₀, ?_, ?_, hDead⟩
  · intro p hp
    have hgl0 : glidersGrid G p = false := by
      cases hv : glidersGrid G p with
      | false => rfl
      | true =>
        exfalso
        rcases glidersGrid_tight_box_mem hSep 0 p hv with ⟨q, hq, hq0⟩
        have hb := gliderGrid_tight_box q 0 p hq0
        have hqNW := hNW q hq
        rcases hRs p hp with ⟨hx1, _, _, _⟩
        simp only [Nat.zero_div] at hb
        dsimp only [M] at hqNW; omega
    simp only [c, overlayGrid, hgl0, Bool.false_or]
    exact hmatch p hp
  · intro p hout
    cases hv : c p with
    | false => rfl
    | true =>
      exfalso; apply hout
      simp only [c, overlayGrid, Bool.or_eq_true] at hv
      rcases hv with hg | hb
      · rcases glidersGrid_tight_box_mem hSep 0 p hg with ⟨q, hq, hq0⟩
        have hbox := gliderGrid_tight_box q 0 p hq0
        rcases hRg q hq with ⟨a, b, c1, d⟩
        simp only [Nat.zero_div] at hbox
        dsimp only [InBox, R]; omega
      · rcases blocksGrid_live_mem hb with ⟨b, hbmem, hbp⟩
        simp only [pitch4RectList, List.mem_flatMap, pitch4Row, List.mem_map, List.mem_range] at hbmem
        rcases hbmem with ⟨j, hj, i, hi, rfl⟩
        simp only [p4BlockGrid, decide_eq_true_eq] at hbp
        dsimp only [InBox, R]; omega

/-- **通用定理（有限支撑湮灭 ⇒ 严格否定黑洞模式 `¬B`）**：
    若有限种子 `seed` 存在有限支撑湮灭器 `c₀`（支撑在 `InBox R` 内、于 `T₀` 步全灭），
    则在足够远处 `(A, 0)` 放置单个 `2×2` 静物方块：前 `T₀` 步互不干涉，`T₀` 步后仅余该静物方块永久存活，
    直接否定 `IsBlackHolePattern seed`！ -/
theorem finiteSupport_annihilation_not_blackHole (seed : FiniteSeed)
    (hkill : ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false)) :
    ¬ IsBlackHolePattern seed := by
  intro hbh
  rcases hkill with ⟨c₀, R, T₀, hmatch, hsupp, hdead⟩
  rcases exists_box_bound seed.domain with ⟨Rs, hRs⟩
  let A : Int := (R : Int) + (Rs : Int) + (T₀ : Int) + 10
  let blk : Grid := p4BlockGrid (A, 0)
  let c : Grid := overlayGrid c₀ blk
  have hsep : ∀ t : Nat, t < T₀ → ∀ p₁ p₂ : Coord,
      evolve c₀ t p₁ = true → evolve blk t p₂ = true → Sep3 p₁ p₂ := by
    intro t ht p₁ p₂ h1 h2
    rw [p4BlockGrid_evolve (A, 0) t] at h2
    simp only [p4BlockGrid, decide_eq_true_eq] at h2
    have hp1 : p₁.1 ≤ (R : Int) + (t : Int) :=
      Classical.byContradiction fun hgt => by
        have hloc : ∀ δ : Coord, InBox t δ → c₀ (coordAdd p₁ δ) = (fun _ => false) (coordAdd p₁ δ) := by
          intro δ hδ
          apply hsupp
          rcases hδ with ⟨hx1, _, _, _⟩
          intro hin; rcases hin with ⟨_, hx2, _, _⟩
          dsimp only [coordAdd] at hx2; omega
        have heq := evolve_local_agree (g₂ := fun _ => false) t p₁ hloc
        rw [evolve_empty] at heq; rw [heq] at h1; cases h1
    dsimp only [Sep3, A] at h2 ⊢; omega
  have hc : MatchesSeed seed c := by
    intro p hp
    rcases hRs p hp with ⟨_, hx2, _, _⟩
    have hblk0 : blk p = false := by
      simp only [blk, p4BlockGrid, decide_eq_false_iff_not, A]; omega
    simp only [c, overlayGrid, hblk0, Bool.or_false]
    exact hmatch p hp
  have heT0 : evolve c T₀ = blk := by
    funext p
    rw [evolve_overlay_disjoint_sep hsep T₀ (Nat.le_refl T₀) p]
    simp only [overlayGrid, hdead p, Bool.false_or]
    exact congrFun (p4BlockGrid_evolve (A, 0) T₀) p
  rcases hbh c hc (A, 0) with ⟨S, hS⟩
  let Tmax : Nat := max S T₀
  have hfalse : evolve c Tmax (A, 0) = false := hS Tmax (Nat.le_max_left S T₀)
  have hsplit : Tmax = T₀ + (Tmax - T₀) := by dsimp only [Tmax]; omega
  rw [hsplit, evolve_add, heT0, p4BlockGrid_evolve (A, 0) (Tmax - T₀)] at hfalse
  have htrue : p4BlockGrid (A, 0) (A, 0) = true := by
    simp only [p4BlockGrid, decide_eq_true_eq]; omega
  rw [htrue] at hfalse; cases hfalse

/-- **推论（任意 `n × m` Pitch-4 方块阵列全点任意晚可重燃、非超稳定、非永久死核、非黑洞）**： -/
theorem pitch4_rect_array_reignitable_at (n m : Nat) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid (pitch4RectList n m))) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true :=
  finiteSupport_annihilation_reignitable_at seed (pitch4_rect_array_finiteSupport_annihilable n m seed hmatch)

theorem no_pitch4_rect_array_superstable (n m : Nat) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid (pitch4RectList n m))) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (pitch4_rect_array_finiteSupport_annihilable n m seed hmatch)

theorem no_pitch4_rect_array_deadCore (n m : Nat) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid (pitch4RectList n m))) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (pitch4_rect_array_finiteSupport_annihilable n m seed hmatch)

theorem no_pitch4_rect_array_blackHole (n m : Nat) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (blocksGrid (pitch4RectList n m))) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (pitch4_rect_array_finiteSupport_annihilable n m seed hmatch)

end IceNineLife
