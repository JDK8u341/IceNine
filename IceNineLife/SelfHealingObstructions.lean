/-
  SelfHealingObstructions.lean

  标准康威生命游戏（B3/S23）中关于 Dave Greene 自修复晶体（Self-Healing IceNine）的
  普遍无周期假设 1 步 1-比特自修复不可能定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  核心结果（**不作任何空间周期性、时间周期性或有限支撑假设**！）：
  1. `no_1step_1bit_selfHealing_any_grid`：
     对标准 B3/S23 中的**任意**无穷平面格局 `g : Grid`（无论静物、振荡器、周期晶体、准晶体、
     多晶泡沫还是非周期混沌格局），若 `g` 满足 1 步 1-比特纠错性质
     `∀ q : Coord, step (flipCell g q) = step g`，则 `step g` 必恒等于全死真空 `fun _ => false`！
  2. `no_nonempty_1step_1bit_selfHealing_stillLife`：
     B3/S23 中不存在任何非空 1 步 1-比特自修复静物（周期或非周期皆然）。
  3. `no_nonempty_1step_1bit_selfHealing_periodic`：
     B3/S23 中不存在任何非空时间周期（`P ≥ 1`）的 1 步 1-比特自修复格局。

  证明机理极其简明而本质：
  - 若 `step g p = true`，翻转 `p` 自身不改变 `liveNeighbors g p`，故 `lifeRule true n = true` 与
    `lifeRule false n = true` 须同时成立，唯一解为 `liveNeighbors g p = 3`；
  - 若 `p` 存在任一死邻 `q`，翻转 `q` 为活则使 `p` 的活邻数增至 `3 + 1 = 4`，导致 `step (flipCell g q) p = false`，矛盾！
  - 故 `p` 的全部 8 个邻格皆须为活，推出 `liveNeighbors g p = 8 ≠ 3`，矛盾！
-/

import IceNineLife.GameOfLife

namespace IceNineLife

/-- 将格局 `g` 在单个格点 `q` 处取反（1-比特单点扰动）。 -/
def flipCell (g : Grid) (q : Coord) : Grid :=
  fun p => if p = q then !(g p) else g p

private theorem liveNeighbors_flip_self (g : Grid) (p : Coord) :
    liveNeighbors (flipCell g p) p = liveNeighbors g p := by
  have hne : ∀ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) → coordAdd p (dx, dy) ≠ p := by
    intro dx dy h heq
    rcases p with ⟨px, py⟩
    simp only [coordAdd, Prod.mk.injEq] at heq; omega
  simp only [liveNeighbors, flipCell,
    hne (-1) (-1) (Or.inl (by omega)), hne (-1) 0 (Or.inl (by omega)), hne (-1) 1 (Or.inl (by omega)),
    hne 0 (-1) (Or.inr (by omega)), hne 0 1 (Or.inr (by omega)),
    hne 1 (-1) (Or.inl (by omega)), hne 1 0 (Or.inl (by omega)), hne 1 1 (Or.inl (by omega)),
    ↓reduceIte]

private theorem lifeRule_both_true_eq3 (n : Nat)
    (h1 : lifeRule true n = true) (h2 : lifeRule false n = true) : n = 3 := by
  cases n with
  | zero => cases h2
  | succ n1 => cases n1 with
    | zero => cases h2
    | succ n2 => cases n2 with
      | zero => cases h2
      | succ n3 => cases n3 with
        | zero => rfl
        | succ _ => cases h2

private theorem liveNeighbors_flip_dead_nbr (g : Grid) (p δ : Coord)
    (hδ : δ = (-1, -1) ∨ δ = (-1, 0) ∨ δ = (-1, 1) ∨ δ = (0, -1) ∨
          δ = (0, 1) ∨ δ = (1, -1) ∨ δ = (1, 0) ∨ δ = (1, 1))
    (hdead : g (coordAdd p δ) = false) :
    liveNeighbors (flipCell g (coordAdd p δ)) p = liveNeighbors g p + 1 := by
  rcases p with ⟨px, py⟩
  have hne : ∀ a b c d : Int, (a ≠ c ∨ b ≠ d) → (px + a, py + b) ≠ (px + c, py + d) := by
    intro a b c d h heq; simp only [Prod.mk.injEq] at heq; omega
  have hbt : boolToNat true = 1 := rfl
  have hbf : boolToNat false = 0 := rfl
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [liveNeighbors, flipCell, coordAdd,
       hne (-1) (-1) (-1) 0 (Or.inr (by omega)), hne (-1) (-1) (-1) 1 (Or.inr (by omega)),
       hne (-1) (-1) 0 (-1) (Or.inl (by omega)), hne (-1) (-1) 0 1 (Or.inl (by omega)),
       hne (-1) (-1) 1 (-1) (Or.inl (by omega)), hne (-1) (-1) 1 0 (Or.inl (by omega)),
       hne (-1) (-1) 1 1 (Or.inl (by omega)),
       hne (-1) 0 (-1) (-1) (Or.inr (by omega)), hne (-1) 0 (-1) 1 (Or.inr (by omega)),
       hne (-1) 0 0 (-1) (Or.inl (by omega)), hne (-1) 0 0 1 (Or.inl (by omega)),
       hne (-1) 0 1 (-1) (Or.inl (by omega)), hne (-1) 0 1 0 (Or.inl (by omega)),
       hne (-1) 0 1 1 (Or.inl (by omega)),
       hne (-1) 1 (-1) (-1) (Or.inr (by omega)), hne (-1) 1 (-1) 0 (Or.inr (by omega)),
       hne (-1) 1 0 (-1) (Or.inl (by omega)), hne (-1) 1 0 1 (Or.inl (by omega)),
       hne (-1) 1 1 (-1) (Or.inl (by omega)), hne (-1) 1 1 0 (Or.inl (by omega)),
       hne (-1) 1 1 1 (Or.inl (by omega)),
       hne 0 (-1) (-1) (-1) (Or.inl (by omega)), hne 0 (-1) (-1) 0 (Or.inl (by omega)),
       hne 0 (-1) (-1) 1 (Or.inl (by omega)), hne 0 (-1) 0 1 (Or.inr (by omega)),
       hne 0 (-1) 1 (-1) (Or.inl (by omega)), hne 0 (-1) 1 0 (Or.inl (by omega)),
       hne 0 (-1) 1 1 (Or.inl (by omega)),
       hne 0 1 (-1) (-1) (Or.inl (by omega)), hne 0 1 (-1) 0 (Or.inl (by omega)),
       hne 0 1 (-1) 1 (Or.inl (by omega)), hne 0 1 0 (-1) (Or.inr (by omega)),
       hne 0 1 1 (-1) (Or.inl (by omega)), hne 0 1 1 0 (Or.inl (by omega)),
       hne 0 1 1 1 (Or.inl (by omega)),
       hne 1 (-1) (-1) (-1) (Or.inl (by omega)), hne 1 (-1) (-1) 0 (Or.inl (by omega)),
       hne 1 (-1) (-1) 1 (Or.inl (by omega)), hne 1 (-1) 0 (-1) (Or.inl (by omega)),
       hne 1 (-1) 0 1 (Or.inl (by omega)), hne 1 (-1) 1 0 (Or.inr (by omega)),
       hne 1 (-1) 1 1 (Or.inr (by omega)),
       hne 1 0 (-1) (-1) (Or.inl (by omega)), hne 1 0 (-1) 0 (Or.inl (by omega)),
       hne 1 0 (-1) 1 (Or.inl (by omega)), hne 1 0 0 (-1) (Or.inl (by omega)),
       hne 1 0 0 1 (Or.inl (by omega)), hne 1 0 1 (-1) (Or.inr (by omega)),
       hne 1 0 1 1 (Or.inr (by omega)),
       hne 1 1 (-1) (-1) (Or.inl (by omega)), hne 1 1 (-1) 0 (Or.inl (by omega)),
       hne 1 1 (-1) 1 (Or.inl (by omega)), hne 1 1 0 (-1) (Or.inl (by omega)),
       hne 1 1 0 1 (Or.inl (by omega)), hne 1 1 1 (-1) (Or.inr (by omega)),
       hne 1 1 1 0 (Or.inr (by omega)),
       ↓reduceIte];
     simp only [coordAdd] at hdead;
     rw [hdead]; simp only [Bool.not_false, hbt, hbf]; try omega)

/-- **主定理（无任何周期假设的 1 步 1-比特自修复普遍不可能定理）**：
    对标准 B3/S23 中任意无穷格局 `g : Grid`，若任意单点翻转后 1 步演化均与原演化全同
    （`∀ q, step (flipCell g q) = step g`），则 `step g` 必恒为全死真空！ -/
theorem no_1step_1bit_selfHealing_any_grid (g : Grid)
    (hheal : ∀ q : Coord, step (flipCell g q) = step g) :
    ∀ p : Coord, step g p = false := by
  intro p
  cases hp : step g p with
  | false => rfl
  | true =>
    exfalso
    have hself_eq : step (flipCell g p) p = true := by rw [hheal p, hp]
    unfold step at hp hself_eq
    rw [liveNeighbors_flip_self] at hself_eq
    have hfp : flipCell g p p = !(g p) := by simp [flipCell]
    rw [hfp] at hself_eq
    have hn3 : liveNeighbors g p = 3 := by
      cases hgp : g p
      · rw [hgp] at hp hself_eq
        exact lifeRule_both_true_eq3 (liveNeighbors g p) hself_eq hp
      · rw [hgp] at hp hself_eq
        exact lifeRule_both_true_eq3 (liveNeighbors g p) hp hself_eq
    have hall_alive : ∀ δ : Coord,
        (δ = (-1, -1) ∨ δ = (-1, 0) ∨ δ = (-1, 1) ∨ δ = (0, -1) ∨
         δ = (0, 1) ∨ δ = (1, -1) ∨ δ = (1, 0) ∨ δ = (1, 1)) →
        g (coordAdd p δ) = true := by
      intro δ hδ
      cases hq : g (coordAdd p δ) with
      | true => rfl
      | false =>
        exfalso
        have hq_eq : step (flipCell g (coordAdd p δ)) p = true := by
          rw [hheal (coordAdd p δ)]; exact hp
        unfold step at hq_eq
        rw [liveNeighbors_flip_dead_nbr g p δ hδ hq, hn3] at hq_eq
        have hne : p ≠ coordAdd p δ := by
          rcases p with ⟨px, py⟩
          rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [coordAdd, ne_eq, Prod.mk.injEq]; omega)
        have hfself : flipCell g (coordAdd p δ) p = g p := by simp [flipCell, hne]
        rw [hfself] at hq_eq
        cases hgp : g p <;> rw [hgp] at hq_eq <;> cases hq_eq
    have hn8 : liveNeighbors g p = 8 := by
      unfold liveNeighbors
      rw [hall_alive (-1, -1) (by decide), hall_alive (-1, 0) (by decide),
        hall_alive (-1, 1) (by decide), hall_alive (0, -1) (by decide),
        hall_alive (0, 1) (by decide), hall_alive (1, -1) (by decide),
        hall_alive (1, 0) (by decide), hall_alive (1, 1) (by decide)]
      rfl
    omega

/-- **推论（无非空 1 步 1-比特自修复静物定理）**：
    标准 B3/S23 中不存在任何非空（无论周期或非周期）1 步 1-比特自修复静物。 -/
theorem no_nonempty_1step_1bit_selfHealing_stillLife (g : Grid)
    (hstill : step g = g)
    (hheal : ∀ q : Coord, step (flipCell g q) = g) :
    ∀ p : Coord, g p = false := by
  intro p
  have h0 := no_1step_1bit_selfHealing_any_grid g (fun q => (hheal q).trans hstill.symm) p
  rwa [hstill] at h0

private theorem evolve_succ_step_sh (g : Grid) (k : Nat) :
    evolve g (k + 1) = evolve (step g) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change step (evolve g (m + 1)) = step (evolve (step g) m)
    rw [ih]

private theorem evolve_empty_sh (t : Nat) : ∀ p : Coord, evolve (fun _ => false) t p = false := by
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    intro p
    change step (evolve (fun _ => false) k) p = false
    rw [show evolve (fun _ => false) k = (fun _ => false) from funext ih]
    rfl

/-- **推论（无非空时间周期 1 步 1-比特自修复格局定理）**：
    对任意时间周期 `P ≥ 1` 与格局 `g`（`evolve g P = g`），若 `g` 满足 1 步 1-比特纠错，
    则 `g` 必恒等于全死真空！ -/
theorem no_nonempty_1step_1bit_selfHealing_periodic (g : Grid) (P : Nat) (hP : P ≥ 1)
    (hper : evolve g P = g)
    (hheal : ∀ q : Coord, step (flipCell g q) = step g) :
    ∀ p : Coord, g p = false := by
  intro p
  have h1 : step g = fun _ => false := funext (no_1step_1bit_selfHealing_any_grid g hheal)
  have hsplit : P = (P - 1) + 1 := by omega
  have hdead : evolve g P p = false := by
    rw [hsplit, evolve_succ_step_sh, h1]
    exact evolve_empty_sh (P - 1) p
  rwa [hper] at hdead

/-! ### 1 步单向自修复的精确二分分类（删点自修复 vs 增点自修复） -/

/-- **特征定理（1 步增点 `0 → 1` 自修复静物的活细胞必恰有 2 个活邻）**：
    若静物 `g` 能 1 步修复任意单个死格变活扰动，则每个活细胞 `p` 必恰有 `liveNeighbors g p = 2`。 -/
theorem addOnly_1step_selfHealing_stillLife_live_eq2 (g : Grid)
    (hstill : step g = g)
    (hadd : ∀ q : Coord, g q = false → step (flipCell g q) = g)
    (p : Coord) (hp : g p = true) :
    liveNeighbors g p = 2 := by
  have hsp : step g p = true := by rw [hstill]; exact hp
  unfold step at hsp
  rw [hp] at hsp
  have h23 : liveNeighbors g p = 2 ∨ liveNeighbors g p = 3 := by
    generalize h : liveNeighbors g p = n at hsp
    cases n with
    | zero => cases hsp
    | succ n1 => cases n1 with
      | zero => cases hsp
      | succ n2 => cases n2 with
        | zero => exact Or.inl rfl
        | succ n3 => cases n3 with
          | zero => exact Or.inr rfl
          | succ _ => cases hsp
  rcases h23 with h2 | h3
  · exact h2
  · exfalso
    have hall_alive : ∀ δ : Coord,
        (δ = (-1, -1) ∨ δ = (-1, 0) ∨ δ = (-1, 1) ∨ δ = (0, -1) ∨
         δ = (0, 1) ∨ δ = (1, -1) ∨ δ = (1, 0) ∨ δ = (1, 1)) →
        g (coordAdd p δ) = true := by
      intro δ hδ
      cases hq : g (coordAdd p δ) with
      | true => rfl
      | false =>
        exfalso
        have hq_eq : step (flipCell g (coordAdd p δ)) p = true := by
          rw [hadd (coordAdd p δ) hq]; exact hp
        unfold step at hq_eq
        rw [liveNeighbors_flip_dead_nbr g p δ hδ hq, h3] at hq_eq
        have hne : p ≠ coordAdd p δ := by
          rcases p with ⟨px, py⟩
          rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [coordAdd, ne_eq, Prod.mk.injEq]; omega)
        have hfself : flipCell g (coordAdd p δ) p = true := by simp [flipCell, hne, hp]
        rw [hfself] at hq_eq; cases hq_eq
    have hn8 : liveNeighbors g p = 8 := by
      unfold liveNeighbors
      rw [hall_alive (-1, -1) (by decide), hall_alive (-1, 0) (by decide),
        hall_alive (-1, 1) (by decide), hall_alive (0, -1) (by decide),
        hall_alive (0, 1) (by decide), hall_alive (1, -1) (by decide),
        hall_alive (1, 0) (by decide), hall_alive (1, 1) (by decide)]
      rfl
    omega

/-- **特征定理（1 步删点 `1 → 0` 自修复静物的活细胞必恰有 3 个活邻）**：
    若静物 `g` 能 1 步修复任意单个活格变死扰动，则每个活细胞 `p` 必恰有 `liveNeighbors g p = 3`
    （与增点自修复所需的 `liveNeighbors g p = 2` 严格互斥，构成双向自修复不可能的根源）。 -/
theorem deleteOnly_1step_selfHealing_stillLife_live_eq3 (g : Grid)
    (hstill : step g = g)
    (hdel : ∀ q : Coord, g q = true → step (flipCell g q) = g)
    (p : Coord) (hp : g p = true) :
    liveNeighbors g p = 3 := by
  have hself : step (flipCell g p) p = true := by rw [hdel p hp]; exact hp
  unfold step at hself
  rw [liveNeighbors_flip_self] at hself
  have hfp : flipCell g p p = false := by simp [flipCell, hp]
  rw [hfp] at hself
  have hst : step g p = true := by rw [hstill]; exact hp
  unfold step at hst; rw [hp] at hst
  exact lifeRule_both_true_eq3 (liveNeighbors g p) hst hself

/-- 斑马条纹琼脂（Zebra Stripes）：偶行全活、奇行全死。 -/
def zebraGrid : Grid :=
  fun p => decide (p.2 % 2 = 0)

private theorem step_agree_3x3 (g₁ g₂ : Grid) (p : Coord)
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      g₁ (coordAdd p (dx, dy)) = g₂ (coordAdd p (dx, dy))) :
    step g₁ p = step g₂ p := by
  have h00 : g₁ p = g₂ p := by
    have := h 0 0 (by omega) (by omega) (by omega) (by omega)
    simpa [coordAdd] using this
  unfold step liveNeighbors
  rw [h00,
    h (-1) (-1) (by omega) (by omega) (by omega) (by omega),
    h (-1) 0 (by omega) (by omega) (by omega) (by omega),
    h (-1) 1 (by omega) (by omega) (by omega) (by omega),
    h 0 (-1) (by omega) (by omega) (by omega) (by omega),
    h 0 1 (by omega) (by omega) (by omega) (by omega),
    h 1 (-1) (by omega) (by omega) (by omega) (by omega),
    h 1 0 (by omega) (by omega) (by omega) (by omega),
    h 1 1 (by omega) (by omega) (by omega) (by omega)]

/-- 斑马条纹琼脂是标准 B3/S23 的无限静物。 -/
theorem zebraGrid_stillLife : step zebraGrid = zebraGrid := by
  funext ⟨x, y⟩
  have hmod : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hm1 : ∀ ax : Int, zebraGrid (ax, y + -1) = false := fun ax => by
      simp only [zebraGrid]; exact decide_eq_false (by omega)
    have hp1 : ∀ ax : Int, zebraGrid (ax, y + 1) = false := fun ax => by
      simp only [zebraGrid]; exact decide_eq_false (by omega)
    have hz : ∀ ax : Int, zebraGrid (ax, y + 0) = true := fun ax => by
      simp only [zebraGrid]; exact decide_eq_true (by omega)
    have hself : zebraGrid (x, y) = true := by
      simp only [zebraGrid]; exact decide_eq_true (by omega)
    simp only [step, liveNeighbors, coordAdd, hself, hm1, hp1, hz]; rfl
  · have hm1 : ∀ ax : Int, zebraGrid (ax, y + -1) = true := fun ax => by
      simp only [zebraGrid]; exact decide_eq_true (by omega)
    have hp1 : ∀ ax : Int, zebraGrid (ax, y + 1) = true := fun ax => by
      simp only [zebraGrid]; exact decide_eq_true (by omega)
    have hz : ∀ ax : Int, zebraGrid (ax, y + 0) = false := fun ax => by
      simp only [zebraGrid]; exact decide_eq_false (by omega)
    have hself : zebraGrid (x, y) = false := by
      simp only [zebraGrid]; exact decide_eq_false (by omega)
    simp only [step, liveNeighbors, coordAdd, hself, hm1, hp1, hz]; rfl

private def zebraAddLocal (a b : Int) : Bool :=
  if a = 0 ∧ b = 0 then true else decide (b % 2 ≠ 0)

private def zebraAddOK : Bool :=
  ([-1, 0, 1] : List Int).all fun a =>
    ([-1, 0, 1] : List Int).all fun b =>
      step (fun p => zebraAddLocal p.1 p.2) (a, b) == decide (b % 2 ≠ 0)

private theorem zebraAddOK_true : zebraAddOK = true := by decide

/-- **正例定理 1（1 步增点 `0 → 1` 自修复静物存在性）**：
    斑马条纹琼脂 `zebraGrid` 能将**任意**单格 `0 → 1` 扰动在 **1 步内**精确自修复回原静物！ -/
theorem zebraGrid_1step_addOnly_selfHealing :
    ∀ q : Coord, zebraGrid q = false → step (flipCell zebraGrid q) = zebraGrid := by
  intro ⟨qx, qy⟩ hq
  have hqy : qy % 2 = 1 := by
    simp only [zebraGrid, decide_eq_false_iff_not] at hq; omega
  funext ⟨x, y⟩
  by_cases hnear : qx - 1 ≤ x ∧ x ≤ qx + 1 ∧ qy - 1 ≤ y ∧ y ≤ qy + 1
  · let a : Int := x - qx
    let b : Int := y - qy
    have ha : a ∈ ([-1, 0, 1] : List Int) := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by dsimp only [a]; omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hb : b ∈ ([-1, 0, 1] : List Int) := by
      have : b = -1 ∨ b = 0 ∨ b = 1 := by dsimp only [b]; omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hcell : ∀ ax ay : Int,
        flipCell zebraGrid (qx, qy) (ax, ay) = zebraAddLocal (ax - qx) (ay - qy) := by
      intro ax ay
      simp only [flipCell, zebraGrid, zebraAddLocal, Prod.mk.injEq]
      by_cases he : ax = qx ∧ ay = qy
      · rw [he.1, he.2]
        have hne0 : decide (qy % 2 = 0) = false := decide_eq_false (by omega)
        simp [hne0]
      · have hne : ¬ (ax - qx = 0 ∧ ay - qy = 0) := by omega
        simp only [he, hne, ↓reduceIte]
        exact decide_eq_decide.mpr (by omega)
    have hstep_eq : step (flipCell zebraGrid (qx, qy)) (x, y) =
        step (fun p => zebraAddLocal p.1 p.2) (a, b) := by
      unfold step liveNeighbors
      simp only [coordAdd, hcell,
        show x + -1 - qx = a + -1 by omega, show x + 0 - qx = a + 0 by omega,
        show x + 1 - qx = a + 1 by omega, show y + -1 - qy = b + -1 by omega,
        show y + 0 - qy = b + 0 by omega, show y + 1 - qy = b + 1 by omega]
      rfl
    have hok := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp zebraAddOK_true a ha) b hb)
    rw [hstep_eq, hok]
    simp only [zebraGrid, b]
    exact (decide_eq_decide.mpr (by omega)).symm
  · rw [step_agree_3x3 (flipCell zebraGrid (qx, qy)) zebraGrid (x, y) (fun dx dy _ _ _ _ => by
      have hne : coordAdd (x, y) (dx, dy) ≠ (qx, qy) := by
        simp only [coordAdd, ne_eq, Prod.mk.injEq]; omega
      simp [flipCell, hne])]
    exact congrFun zebraGrid_stillLife (x, y)

/-- 单位 `2×2` 方块静物（占据 `[0, 1] × [0, 1]`）。 -/
def unitBlockGrid : Grid :=
  fun p => decide (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)

private def unitBlockDeleteOK : Bool :=
  let coords : List Int := [0, 1]
  let near : List Int := [-1, 0, 1, 2]
  coords.all fun qx => coords.all fun qy =>
    near.all fun x => near.all fun y =>
      step (flipCell unitBlockGrid (qx, qy)) (x, y) == unitBlockGrid (x, y)

private theorem unitBlockDeleteOK_true : unitBlockDeleteOK = true := by decide

/-- **正例定理 2（1 步删点 `1 → 0` 自修复静物存在性）**：
    标准 `2×2` 方块静物 `unitBlockGrid` 能将**任意**单格 `1 → 0` 扰动在 **1 步内**精确自修复回原静物！ -/
theorem unitBlockGrid_1step_deleteOnly_selfHealing :
    ∀ q : Coord, unitBlockGrid q = true → step (flipCell unitBlockGrid q) = unitBlockGrid := by
  intro ⟨qx, qy⟩ hq
  simp only [unitBlockGrid, decide_eq_true_eq] at hq
  have hqx : qx ∈ ([0, 1] : List Int) := by
    have : qx = 0 ∨ qx = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hqy : qy ∈ ([0, 1] : List Int) := by
    have : qy = 0 ∨ qy = 1 := by omega
    rcases this with rfl | rfl <;> decide
  funext ⟨x, y⟩
  by_cases hnear : -1 ≤ x ∧ x ≤ 2 ∧ -1 ≤ y ∧ y ≤ 2
  · have hx : x ∈ ([-1, 0, 1, 2] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-1, 0, 1, 2] : List Int) := by
      have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have h1 := List.all_eq_true.mp unitBlockDeleteOK_true qx hqx
    have h2 := List.all_eq_true.mp h1 qy hqy
    have h3 := List.all_eq_true.mp h2 x hx
    exact beq_iff_eq.mp (List.all_eq_true.mp h3 y hy)
  · rw [step_uniform_neighborhood (flipCell unitBlockGrid (qx, qy)) (x, y) false
      (fun dx dy hdx1 hdx2 hdy1 hdy2 => by
        have hne : (x + dx, y + dy) ≠ (qx, qy) := by
          simp only [ne_eq, Prod.mk.injEq]; omega
        simp only [flipCell, coordAdd, hne, ↓reduceIte, unitBlockGrid]
        exact decide_eq_false (by omega))]
    simp only [unitBlockGrid]; exact (decide_eq_false (by omega)).symm

end IceNineLife
