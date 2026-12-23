/-
  TwoStepSelfHealing.lean

  标准康威生命游戏（B3/S23）中**普遍无周期假设 2 步 1-比特自修复不可能定理**与
  **`T_heal = 3` 锐利相变见证**（纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  核心结果（**不作任何空间周期性、时间周期性或有限支撑假设**！对一切静物、振荡器、周期晶体、
  准晶体、多晶泡沫和非周期混沌格局一概成立！）：
  1. **`no_2step_1bit_selfHealing_any_grid`**：
     对标准 B3/S23 中的**任意**无穷平面格局 `g : Grid`，若满足 2 步 1-比特纠错性质
     `∀ e : Coord, evolve (flipCell g e) 2 = evolve g 2`，则 `evolve g 2` 必恒为全死真空 `fun _ => false`！
  2. **`no_nonempty_2step_1bit_selfHealing_stillLife`**：
     B3/S23 中不存在任何非空 2 步 1-比特自修复静物（周期或非周期皆然）。
  3. **`no_nonempty_2step_1bit_selfHealing_periodic`**：
     B3/S23 中不存在任何非空时间周期（`P ≥ 1`）的 2 步 1-比特自修复格局。
  4. **`t3_49flip_origin_witness_exists`（`T_heal = 3` 单点锐利相变见证）**：
     构造显式 `7×7` 格局 `t3WitnessGrid`，证明 `evolve t3WitnessGrid 3 (0, 0) = true`
     且对其全部 49 个 `[-3, 3]²` 单点翻转 `e` 皆满足 `evolve (flipCell t3WitnessGrid e) 3 (0, 0) = true`，
     严格表明步骤 1 的单点 `q = (0, 0)` 局部障碍在 `T_heal = 3` 处发生真实相变！
-/

import IceNineLife.SelfHealingObstructions
import IceNineLife.TwoStepSelfHealingCert
import IceNineLife.TwoStepSelfHealingEngine
import IceNineLife.TwoStepSelfHealingCheckA
import IceNineLife.TwoStepSelfHealingCheckB
import IceNineLife.TwoStepSelfHealingCheckC
import IceNineLife.TwoStepSelfHealingCheckD

namespace IceNineLife

private theorem step_local_agree {g₁ g₂ : Grid} {p : Coord}
    (h : ∀ δ : Coord, -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1 →
      g₁ (coordAdd p δ) = g₂ (coordAdd p δ)) :
    step g₁ p = step g₂ p := by
  have h0 : g₁ p = g₂ p := by
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    simpa [coordAdd_zero] using this
  unfold step liveNeighbors
  rw [h0,
      h (-1, -1) ⟨by omega, by omega, by omega, by omega⟩,
      h (-1,  0) ⟨by omega, by omega, by omega, by omega⟩,
      h (-1,  1) ⟨by omega, by omega, by omega, by omega⟩,
      h ( 0, -1) ⟨by omega, by omega, by omega, by omega⟩,
      h ( 0,  1) ⟨by omega, by omega, by omega, by omega⟩,
      h ( 1, -1) ⟨by omega, by omega, by omega, by omega⟩,
      h ( 1,  0) ⟨by omega, by omega, by omega, by omega⟩,
      h ( 1,  1) ⟨by omega, by omega, by omega, by omega⟩]

private theorem evolve_local_agree :
    ∀ (t : Nat) {g₁ g₂ : Grid} {p : Coord},
      (∀ δ : Coord, -(t : Int) ≤ δ.1 ∧ δ.1 ≤ (t : Int) ∧ -(t : Int) ≤ δ.2 ∧ δ.2 ≤ (t : Int) →
        g₁ (coordAdd p δ) = g₂ (coordAdd p δ)) →
      evolve g₁ t p = evolve g₂ t p
  | 0, _, _, p, h => by
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    simpa [evolve, coordAdd_zero] using this
  | t + 1, g₁, g₂, p, h => by
    change step (evolve g₁ t) p = step (evolve g₂ t) p
    apply step_local_agree
    intro ⟨dx, dy⟩ ⟨hx1, hx2, hy1, hy2⟩
    apply evolve_local_agree t
    intro ⟨ax, ay⟩ ⟨a1, a2, a3, a4⟩
    have hcomb : coordAdd (coordAdd p (dx, dy)) (ax, ay) = coordAdd p (dx + ax, dy + ay) := by
      rcases p with ⟨px, py⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [hcomb]
    exact h (dx + ax, dy + ay) ⟨by omega, by omega, by omega, by omega⟩

private theorem evolve_add (g : Grid) (a b : Nat) :
    evolve g (a + b) = evolve (evolve g a) b := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change step (evolve g (a + m)) = step (evolve (evolve g a) m)
    rw [ih]

private theorem evolve_empty (t : Nat) (p : Coord) :
    evolve (fun _ => false) t p = false := by
  induction t generalizing p with
  | zero => rfl
  | succ m ih =>
    change step (evolve (fun _ => false) m) p = false
    have heq : evolve (fun _ => false) m = fun _ => false := funext ih
    rw [heq]; rfl

/-! ### 第一部分：GMP 纯算术位运算、坐标索引、`D₄` 群作用与等变性 -/

private theorem bitK_eq_div_mod (n i : Nat) : t2BitK n i = ((n / 2 ^ i) % 2 == 1) := by
  unfold t2BitK Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have : k = 0 := by omega
    subst this; rfl

private theorem bitK_zero (i : Nat) : t2BitK 0 i = false := Nat.zero_testBit i

private theorem bitK_div2 (n i : Nat) : t2BitK (n / 2) i = t2BitK n (i + 1) := by
  rw [bitK_eq_div_mod, bitK_eq_div_mod]
  simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem bitK_pow2 (v i : Nat) : t2BitK (2 ^ v) i = decide (i = v) := by
  rw [bitK_eq_div_mod]
  by_cases h : i = v
  · subst h
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    simp [Nat.div_self hpos]
  · rw [decide_eq_false h]
    by_cases hlt : i < v
    · have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hsp : v = i + ((v - i - 1) + 1) := by omega
      have hpow : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
        conv => lhs; rw [hsp, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (v - i - 1)) 2]
      rw [hpow, Nat.mul_div_right _ hpos]
      have hmod : (2 * 2 ^ (v - i - 1)) % 2 = 0 := by omega
      rw [hmod]; rfl
    · have hlt2 : 2 ^ v < 2 ^ i := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hlt2]; rfl

private theorem bitK_add_disjoint :
    ∀ (i a b : Nat), (∀ k : Nat, ¬(t2BitK a k = true ∧ t2BitK b k = true)) →
      t2BitK (a + b) i = (t2BitK a i || t2BitK b i)
  | 0, a, b, h => by
    have h0 := h 0
    rw [bitK_eq_div_mod, bitK_eq_div_mod] at h0
    rw [bitK_eq_div_mod, bitK_eq_div_mod, bitK_eq_div_mod]
    simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at h0 ⊢
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h0 ⊢ <;> omega
  | i + 1, a, b, h => by
    have h0 := h 0
    rw [bitK_eq_div_mod, bitK_eq_div_mod] at h0
    simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at h0
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [← bitK_div2, ← bitK_div2, ← bitK_div2, hdiv]
    exact bitK_add_disjoint i (a / 2) (b / 2) (fun k => by
      rw [bitK_div2, bitK_div2]; exact h (k + 1))

private theorem bitK_add_pow {n v : Nat} (h0 : t2BitK n v = false) (i : Nat) :
    t2BitK (n + 2 ^ v) i = (if i = v then true else t2BitK n i) := by
  have hdisj : ∀ k : Nat, ¬(t2BitK n k = true ∧ t2BitK (2 ^ v) k = true) := by
    intro k ⟨hn, hp⟩
    rw [bitK_pow2, decide_eq_true_eq] at hp
    subst hp; rw [h0] at hn; cases hn
  rw [bitK_add_disjoint i n (2 ^ v) hdisj, bitK_pow2]
  by_cases h : i = v
  · subst h; simp
  · simp [h]

private def coord5 (i : Nat) : Coord :=
  (((i % 5 : Nat) : Int) - 2, ((i / 5 : Nat) : Int) - 2)

private def coord3 (p : Nat) : Coord :=
  (((p % 3 : Nat) : Int) - 1, ((p / 3 : Nat) : Int) - 1)

private def idx5 (x y : Int) : Nat :=
  ((y + 2) * 5 + (x + 2)).toNat

private def allD4T2 : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipDiag, .flipAntiDiag]

/-- 原点处的局部 2 步 1-比特自修复条件。 -/
private def Is2StepHealAt0 (g : Grid) : Prop :=
  evolve g 2 (0, 0) = true ∧ ∀ e : Coord, evolve (flipCell g e) 2 (0, 0) = true

/-- 全局 2 步 1-比特自修复。 -/
def Is2StepSelfHealing (g : Grid) : Prop :=
  ∀ e : Coord, evolve (flipCell g e) 2 = evolve g 2

/-- `step g` 在 `[-1, 1]²` 上与 9-比特掩码 `P` 吻合。 -/
private def MatchesG1 (g : Grid) (P : Nat) : Prop :=
  ∀ p : Nat, p < 9 → step g (coord3 p) = t2BitK P p

/-- `g` 在 `[-2, 2]²` 上与三值部分赋值 `(ones, zeros)` 吻合。 -/
private def MatchesPartial5 (g : Grid) (ones zeros : Nat) : Prop :=
  ∀ i : Nat, i < 25 →
    (t2BitK ones i = true → g (coord5 i) = true) ∧
    (t2BitK zeros i = true → g (coord5 i) = false)

/-- `g` 在 `[-2, 2]²` 上与 25-比特掩码 `m` 精确吻合。 -/
private def MatchesFull5 (g : Grid) (m : Nat) : Prop :=
  ∀ i : Nat, i < 25 → g (coord5 i) = t2BitK m i

private theorem d4_evolve_t2 (τ : D4) (g : Grid) (t : Nat) :
    ∀ p : Coord, evolve (fun q => g (D4.apply τ q)) t p = evolve g t (D4.apply τ p) := by
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    intro p
    change step (evolve (fun q => g (D4.apply τ q)) k) p = step (evolve g k) (D4.apply τ p)
    rw [show evolve (fun q => g (D4.apply τ q)) k = fun q => evolve g k (D4.apply τ q) from funext ih]
    exact D4.step_d4_equivariant τ (evolve g k) p

private theorem d4_apply_zero (τ : D4) : D4.apply τ (0, 0) = (0, 0) := by
  cases τ <;> rfl

private theorem flipCell_d4 (τ : D4) (g : Grid) (e : Coord) :
    flipCell (fun q => g (D4.apply τ q)) e = fun q => flipCell g (D4.apply τ e) (D4.apply τ q) := by
  funext q
  simp only [flipCell]
  by_cases h : q = e
  · subst h; simp
  · have hne : D4.apply τ q ≠ D4.apply τ e := fun heq => h (by
      have := congrArg (D4.apply τ.inv) heq
      rwa [D4.apply_inv_left, D4.apply_inv_left] at this)
    simp [h, hne]

private theorem flipCell_translate (v : Coord) (g : Grid) (e : Coord) :
    flipCell (translate v g) e = translate v (flipCell g (coordAdd e v)) := by
  funext q
  simp only [flipCell, translate]
  by_cases h : q = e
  · subst h; simp
  · have hne : coordAdd q v ≠ coordAdd e v := fun heq => h (by
      rcases q with ⟨qx, qy⟩; rcases e with ⟨ex, ey⟩; rcases v with ⟨vx, vy⟩
      simp only [coordAdd, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    simp [h, hne]

private theorem is2StepHealAt0_d4 {g : Grid} (h : Is2StepHealAt0 g) (τ : D4) :
    Is2StepHealAt0 (fun q => g (D4.apply τ q)) := by
  constructor
  · rw [d4_evolve_t2, d4_apply_zero]; exact h.1
  · intro e
    rw [flipCell_d4, d4_evolve_t2, d4_apply_zero]
    exact h.2 (D4.apply τ e)

private theorem is2StepSelfHealing_d4 {g : Grid} (h : Is2StepSelfHealing g) (τ : D4) :
    Is2StepSelfHealing (fun q => g (D4.apply τ q)) := by
  intro e; funext p
  rw [flipCell_d4, d4_evolve_t2, d4_evolve_t2, h (D4.apply τ e)]

private theorem is2StepSelfHealing_translate {g : Grid} (h : Is2StepSelfHealing g) (v : Coord) :
    Is2StepSelfHealing (translate v g) := by
  intro e; funext p
  rw [flipCell_translate, evolve_translate, evolve_translate, h (coordAdd e v)]

private def d4Comp (a b : D4) : D4 :=
  match a, b with
  | .id, x => x
  | x, .id => x
  | .rot90, .rot90 => .rot180
  | .rot90, .rot180 => .rot270
  | .rot90, .rot270 => .id
  | .rot90, .flipX => .flipAntiDiag
  | .rot90, .flipY => .flipDiag
  | .rot90, .flipDiag => .flipX
  | .rot90, .flipAntiDiag => .flipY
  | .rot180, .rot90 => .rot270
  | .rot180, .rot180 => .id
  | .rot180, .rot270 => .rot90
  | .rot180, .flipX => .flipY
  | .rot180, .flipY => .flipX
  | .rot180, .flipDiag => .flipAntiDiag
  | .rot180, .flipAntiDiag => .flipDiag
  | .rot270, .rot90 => .id
  | .rot270, .rot180 => .rot90
  | .rot270, .rot270 => .rot180
  | .rot270, .flipX => .flipDiag
  | .rot270, .flipY => .flipAntiDiag
  | .rot270, .flipDiag => .flipY
  | .rot270, .flipAntiDiag => .flipX
  | .flipX, .rot90 => .flipDiag
  | .flipX, .rot180 => .flipY
  | .flipX, .rot270 => .flipAntiDiag
  | .flipX, .flipX => .id
  | .flipX, .flipY => .rot180
  | .flipX, .flipDiag => .rot90
  | .flipX, .flipAntiDiag => .rot270
  | .flipY, .rot90 => .flipAntiDiag
  | .flipY, .rot180 => .flipX
  | .flipY, .rot270 => .flipDiag
  | .flipY, .flipX => .rot180
  | .flipY, .flipY => .id
  | .flipY, .flipDiag => .rot270
  | .flipY, .flipAntiDiag => .rot90
  | .flipDiag, .rot90 => .flipY
  | .flipDiag, .rot180 => .flipAntiDiag
  | .flipDiag, .rot270 => .flipX
  | .flipDiag, .flipX => .rot270
  | .flipDiag, .flipY => .rot90
  | .flipDiag, .flipDiag => .id
  | .flipDiag, .flipAntiDiag => .rot180
  | .flipAntiDiag, .rot90 => .flipX
  | .flipAntiDiag, .rot180 => .flipDiag
  | .flipAntiDiag, .rot270 => .flipY
  | .flipAntiDiag, .flipX => .rot90
  | .flipAntiDiag, .flipY => .rot270
  | .flipAntiDiag, .flipDiag => .rot180
  | .flipAntiDiag, .flipAntiDiag => .id

private theorem d4Comp_apply (a b : D4) (p : Coord) :
    D4.apply (d4Comp a b) p = D4.apply a (D4.apply b p) := by
  rcases p with ⟨x, y⟩
  cases a <;> cases b <;> dsimp only [d4Comp, D4.apply] <;> apply Prod.ext <;> omega

private theorem coord5_d4Idx5 (s : D4) (i : Nat) (hi : i < 25) :
    coord5 (t2D4Idx5 s i) = D4.apply s (coord5 i) ∧ t2D4Idx5 s i < 25 := by
  have hdec : allD4T2.all (fun τ => (List.range 25).all fun k =>
      decide (coord5 (t2D4Idx5 τ k) = D4.apply τ (coord5 k) ∧ t2D4Idx5 τ k < 25)) = true := by decide
  have hs : s ∈ allD4T2 := by cases s <;> simp [allD4T2]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec s hs) i (List.mem_range.mpr hi))

private theorem coord3_d4Idx3 (s : D4) (p : Nat) (hp : p < 9) :
    coord3 (t2D4Idx3 s p) = D4.apply s (coord3 p) ∧ t2D4Idx3 s p < 9 := by
  have hdec : allD4T2.all (fun τ => (List.range 9).all fun k =>
      decide (coord3 (t2D4Idx3 τ k) = D4.apply τ (coord3 k) ∧ t2D4Idx3 τ k < 9)) = true := by decide
  have hs : s ∈ allD4T2 := by cases s <;> simp [allD4T2]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec s hs) p (List.mem_range.mpr hp))

private theorem d4Idx3_inv_cancel (s : D4) (p : Nat) (hp : p < 9) :
    t2D4Idx3 s (t2D4Idx3 s.inv p) = p := by
  have hdec : allD4T2.all (fun τ => (List.range 9).all fun k =>
      t2D4Idx3 τ (t2D4Idx3 τ.inv k) == k) = true := by decide
  have hs : s ∈ allD4T2 := by cases s <;> simp [allD4T2]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec s hs) p (List.mem_range.mpr hp))

private theorem d4Idx3_inj (s : D4) {a b : Nat} (ha : a < 9) (hb : b < 9)
    (heq : t2D4Idx3 s a = t2D4Idx3 s b) : a = b := by
  have hinv_inv : s.inv.inv = s := by cases s <;> rfl
  have h1 := d4Idx3_inv_cancel s.inv a ha
  have h2 := d4Idx3_inv_cancel s.inv b hb
  rw [hinv_inv] at h1 h2
  rw [← h1, heq, h2]

private theorem d4Mask3_testBit (s : D4) (m p : Nat) (hp : p < 9) :
    t2BitK (t2D4Mask3 s m) (t2D4Idx3 s p) = t2BitK m p := by
  have hfold : ∀ (L : List Nat) (acc : Nat),
      L.Nodup → (∀ k ∈ L, k < 9) → (∀ k ∈ L, t2BitK acc (t2D4Idx3 s k) = false) →
      ∀ q : Nat, t2BitK (L.foldl (fun a k => if t2BitK m k then a + 2 ^ t2D4Idx3 s k else a) acc) q =
        (t2BitK acc q || L.any (fun k => t2BitK m k && decide (q = t2D4Idx3 s k))) := by
    intro L
    induction L with
    | nil => intro acc _ _ _ q; simp
    | cons a as ih =>
      intro acc hnd hlt hdisj q
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
      have ha9 : a < 9 := hlt a List.mem_cons_self
      have has9 : ∀ k ∈ as, k < 9 := fun k hk => hlt k (List.mem_cons_of_mem a hk)
      have ha0 : t2BitK acc (t2D4Idx3 s a) = false := hdisj a List.mem_cons_self
      simp only [List.foldl_cons, List.any_cons]
      cases hm : t2BitK m a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
        exact ih acc hnd_as has9 (fun k hk => hdisj k (List.mem_cons_of_mem a hk)) q
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        have hdisj' : ∀ k ∈ as, t2BitK (acc + 2 ^ t2D4Idx3 s a) (t2D4Idx3 s k) = false := by
          intro k hk
          rw [bitK_add_pow ha0]
          have hne : t2D4Idx3 s k ≠ t2D4Idx3 s a := fun heq => hnot (d4Idx3_inj s (has9 k hk) ha9 heq ▸ hk)
          simp [hne, hdisj k (List.mem_cons_of_mem a hk)]
        rw [ih (acc + 2 ^ t2D4Idx3 s a) hnd_as has9 hdisj' q, bitK_add_pow ha0 q]
        by_cases hqa : q = t2D4Idx3 s a <;> simp [hqa]
  have hr_nd : (List.range 9).Nodup := by decide
  have h1 := hfold (List.range 9) 0 hr_nd (fun k hk => List.mem_range.mp hk)
    (fun _ _ => bitK_zero _) (t2D4Idx3 s p)
  unfold t2D4Mask3
  rw [h1, bitK_zero, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hmk, heq⟩
    have hkp := d4Idx3_inj s hp hk heq
    subst hkp; exact hmk
  · intro hmp
    exact ⟨p, hp, hmp, rfl⟩

/-! ### 第二部分：三值灵敏度纯内核决策树验证器及可靠性证明 -/

private def sumBool (b : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: is => boolToNat (b i) + sumBool b is

private theorem triBounds_sound (f : Nat → Nat) (b : Nat → Bool) (L : List Nat)
    (h : ∀ i ∈ L, (f i = 1 → b i = true) ∧ (f i = 0 → b i = false)) :
    (t2TriBounds f L).1 ≤ sumBool b L ∧ sumBool b L ≤ (t2TriBounds f L).2 := by
  induction L with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have has := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    unfold t2TriBounds sumBool
    rcases htb : t2TriBounds f as with ⟨mn, mx⟩
    rw [htb] at has
    dsimp only at has ⊢
    by_cases h1 : f a = 1
    · rw [ha.1 h1]; simp only [h1, beq_self_eq_true, ↓reduceIte, boolToNat]; omega
    · by_cases h0 : f a = 0
      · rw [ha.2 h0, h0]; simp only [boolToNat, beq_self_eq_true, ↓reduceIte]
        have h01 : ((0 : Nat) == 1) = false := rfl
        simp only [h01, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have hne1 : (f a == 1) = false := by simp [beq_eq_false_iff_ne, h1]
        have hne0 : (f a == 0) = false := by simp [beq_eq_false_iff_ne, h0]
        simp only [hne1, hne0, Bool.false_eq_true, ↓reduceIte]
        cases b a <;> simp [boolToNat] <;> omega

private theorem triRuleFast_sound (c minN maxN : Nat) (cv : Bool) (n : Nat)
    (hc : (c = 1 → cv = true) ∧ (c = 0 → cv = false))
    (hn1 : minN ≤ n) (hn2 : n ≤ maxN) :
    (t2TriRuleFast c minN maxN = 1 → lifeRule cv n = true) ∧
    (t2TriRuleFast c minN maxN = 0 → lifeRule cv n = false) := by
  have hble : ∀ a b : Nat, a ≤ b → Nat.ble a b = true := fun a b h => Nat.ble_eq.mpr h
  unfold t2TriRuleFast
  constructor
  · intro h1
    cases hcv : cv with
    | true =>
      have hne0 : (c != 0) = true := bne_iff_ne.mpr fun h0 => by rw [hc.2 h0] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero =>
        have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
          simp [hne0, hble minN 1 (by omega)]
        simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1 <;> cases h1
      | succ k1 => cases k1 with
        | zero =>
          have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
            simp [hne0, hble minN 1 (by omega)]
          simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
          split at h1 <;> cases h1
        | succ k2 => cases k2 with
          | zero => rfl
          | succ k3 => cases k3 with
            | zero => rfl
            | succ _ =>
              have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
                simp [hne0, hble 4 maxN (by omega)]
              simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
              split at h1 <;> cases h1
    | false =>
      have hne1 : (c != 1) = true := bne_iff_ne.mpr fun h1' => by rw [hc.1 h1'] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero =>
        have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
          simp [hne1, hble minN 2 (by omega)]
        simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1 <;> cases h1
      | succ k1 => cases k1 with
        | zero =>
          have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
            simp [hne1, hble minN 2 (by omega)]
          simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
          split at h1 <;> cases h1
        | succ k2 => cases k2 with
          | zero =>
            have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
              simp [hne1, hble minN 2 (by omega)]
            simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
            split at h1 <;> cases h1
          | succ k3 => cases k3 with
            | zero => rfl
            | succ _ =>
              have hcanF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
                simp [hne1, hble 4 maxN (by omega)]
              simp only [hcanF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
              split at h1 <;> cases h1
  · intro h0
    cases hcv : cv with
    | true =>
      have hne0 : (c != 0) = true := bne_iff_ne.mpr fun h0' => by rw [hc.2 h0'] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero => rfl
      | succ k1 => cases k1 with
        | zero => rfl
        | succ k2 => cases k2 with
          | zero =>
            have hcanT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
              simp [hne0, hble minN 2 (by omega), hble 2 maxN (by omega)]
            simp only [hcanT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
            split at h0 <;> cases h0
          | succ k3 => cases k3 with
            | zero =>
              have hcanT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                  (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
                simp [hne0, hble minN 3 (by omega), hble 3 maxN (by omega)]
              simp only [hcanT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
              split at h0 <;> cases h0
            | succ _ => rfl
    | false =>
      have hne1 : (c != 1) = true := bne_iff_ne.mpr fun h1' => by rw [hc.1 h1'] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero => rfl
      | succ k1 => cases k1 with
        | zero => rfl
        | succ k2 => cases k2 with
          | zero => rfl
          | succ k3 => cases k3 with
            | zero =>
              have hcanT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                  (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
                simp [hne1, hble minN 3 (by omega), hble 3 maxN (by omega)]
              simp only [hcanT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
              split at h0 <;> cases h0
            | succ _ => rfl

private def evalSummary (ok val : Nat → Bool) : List Nat → Bool × Bool × Bool
  | [] => (false, false, false)
  | x :: xs =>
    let (any, cT, cF) := evalSummary ok val xs
    if ok x then (true, cT || val x, cF || !(val x)) else (any, cT, cF)

private def triEvalList (L : List Nat) (ok val : Nat → Bool) : Nat :=
  let (any, cT, cF) := evalSummary ok val L
  if !any then 3 else if cT && !cF then 1 else if !cT && cF then 0 else 2

private theorem evalSummary_sound (ok val : Nat → Bool) (L : List Nat) (x : Nat)
    (hx : x ∈ L) (hok : ok x = true) :
    (evalSummary ok val L).1 = true ∧
    (val x = true → (evalSummary ok val L).2.1 = true) ∧
    (val x = false → (evalSummary ok val L).2.2 = true) := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    unfold evalSummary
    rcases hsm : evalSummary ok val as with ⟨any, cT, cF⟩
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hok, ↓reduceIte]
      exact ⟨trivial, (fun ht => by simp [ht]), (fun hf => by simp [hf])⟩
    · have ih' := ih hmem
      rw [hsm] at ih'
      rcases ih' with ⟨hany, hT, hF⟩
      dsimp only at hany hT hF
      by_cases ha : ok a = true
      · simp only [ha, ↓reduceIte]
        exact ⟨trivial, (fun ht => by simp [hT ht]), (fun hf => by simp [hF hf])⟩
      · have haf : ok a = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hany, hT, hF⟩

private theorem triEvalList_sound (L : List Nat) (ok val : Nat → Bool) (x : Nat)
    (hx : x ∈ L) (hok : ok x = true) :
    triEvalList L ok val ≠ 3 ∧
    (triEvalList L ok val = 1 → val x = true) ∧
    (triEvalList L ok val = 0 → val x = false) := by
  have hs := evalSummary_sound ok val L x hx hok
  unfold triEvalList
  rcases hsm : evalSummary ok val L with ⟨any, cT, cF⟩
  rw [hsm] at hs
  rcases hs with ⟨hany, hT, hF⟩
  dsimp only at hany hT hF ⊢
  rw [hany]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hcT : cT <;> cases hcF : cF <;> simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  · refine ⟨by decide, (fun h => by cases h), (fun h => by cases h)⟩
  · refine ⟨by decide, (fun h => by cases h), fun _ => ?_⟩
    cases hv : val x with
    | false => rfl
    | true => rw [hT hv] at hcT; cases hcT
  · refine ⟨by decide, fun _ => ?_, (fun h => by cases h)⟩
    cases hv : val x with
    | true => rfl
    | false => rw [hF hv] at hcF; cases hcF
  · exact ⟨by decide, (fun h => by cases h), (fun h => by cases h)⟩

private theorem nbrIdx5_sumBool (g : Grid) (p : Nat) (hp : p < 9) :
    sumBool (fun i => g (coord5 i)) (t2NbrIdx5 (p % 3 + 1) (p / 3 + 1)) =
      liveNeighbors g (coord3 p) := by
  have hp9 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hp9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [sumBool, t2NbrIdx5, liveNeighbors, coord5, coord3, coordAdd]; omega)

private theorem coord5_center_of_coord3 (p : Nat) (hp : p < 9) :
    coord5 ((p / 3 + 1) * 5 + (p % 3 + 1)) = coord3 p := by
  have hp9 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hp9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem nbrIdx5_lt25 (p : Nat) (hp : p < 9) :
    ∀ i ∈ t2NbrIdx5 (p % 3 + 1) (p / 3 + 1), i < 25 := by
  have hdec : (List.range 9).all (fun k => (t2NbrIdx5 (k % 3 + 1) (k / 3 + 1)).all (fun i => decide (i < 25))) = true := by
    decide
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec p (List.mem_range.mpr hp)) i hi)

private theorem triVal_sound {g : Grid} {ones zeros : Nat}
    (hpart : MatchesPartial5 g ones zeros) {i : Nat} (hi : i < 25) :
    (t2TriVal ones zeros i = 1 → g (coord5 i) = true) ∧
    (t2TriVal ones zeros i = 0 → g (coord5 i) = false) := by
  have hp := hpart i hi
  unfold t2TriVal
  cases ho : t2BitK ones i <;> cases hz : t2BitK zeros i <;> simp
  · exact hp.2 hz
  · exact hp.1 ho
  · exact hp.1 ho

private theorem checkG1Refute_sound {g : Grid} {ones zeros P p : Nat}
    (hok : t2CheckG1Refute ones zeros P p = true)
    (hg1 : MatchesG1 g P) (hpart : MatchesPartial5 g ones zeros) : False := by
  unfold t2CheckG1Refute at hok
  by_cases hp : p < 9
  · have hnot : ¬ p ≥ 9 := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    rcases hok with ⟨hne2, hneP⟩
    have hc_lt : (p / 3 + 1) * 5 + (p % 3 + 1) < 25 := by omega
    have hcs := triVal_sound hpart hc_lt
    rw [coord5_center_of_coord3 p hp] at hcs
    have hbs := triBounds_sound (t2TriVal ones zeros) (fun i => g (coord5 i)) (t2NbrIdx5 (p % 3 + 1) (p / 3 + 1))
      (fun i hi => triVal_sound hpart (nbrIdx5_lt25 p hp i hi))
    rw [nbrIdx5_sumBool g p hp] at hbs
    have hr := triRuleFast_sound _ _ _ (g (coord3 p)) (liveNeighbors g (coord3 p)) hcs hbs.1 hbs.2
    have hstep : lifeRule (g (coord3 p)) (liveNeighbors g (coord3 p)) = t2BitK P p := hg1 p hp
    have htri_lt : ∀ a b c : Nat, t2TriRuleFast a b c = 0 ∨ t2TriRuleFast a b c = 1 ∨ t2TriRuleFast a b c = 2 := by
      intro a b c; unfold t2TriRuleFast; dsimp only
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rcases htri_lt (t2TriVal ones zeros ((p / 3 + 1) * 5 + (p % 3 + 1)))
        (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 (p % 3 + 1) (p / 3 + 1))).1
        (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 (p % 3 + 1) (p / 3 + 1))).2 with hrv | hrv | hrv
    · have hf := hr.2 hrv; rw [hstep] at hf; rw [hrv, hf] at hneP; exact hneP rfl
    · have ht := hr.1 hrv; rw [hstep] at ht; rw [hrv, ht] at hneP; exact hneP rfl
    · exact hne2 hrv
  · have hge : p ≥ 9 := by omega
    simp only [hge, ↓reduceIte] at hok; cases hok

private theorem triBounds_le_len (f : Nat → Nat) (L : List Nat) :
    (t2TriBounds f L).1 ≤ L.length ∧ (t2TriBounds f L).2 ≤ L.length := by
  induction L with
  | nil => simp [t2TriBounds]
  | cons a as ih =>
    unfold t2TriBounds
    rcases h : t2TriBounds f as with ⟨mn, mx⟩
    rw [h] at ih; dsimp only at ih ⊢
    simp only [List.length_cons]
    split <;> try omega
    split <;> omega

private theorem triVal_le2 (ones zeros i : Nat) : t2TriVal ones zeros i ≤ 2 := by
  unfold t2TriVal; split <;> try omega
  split <;> omega

private theorem flippedSelfFast_eq_all :
    (List.range 9).all (fun mn =>
      (List.range 9).all fun mx =>
        ([false, true] : List Bool).all fun origE =>
          ([false, true] : List Bool).all fun want =>
            t2FlippedSelfFast mn mx origE want ==
              triEvalList [0, 1, 2, 3, 4, 5, 6, 7, 8]
                (fun n => Nat.ble mn n && Nat.ble n mx && (lifeRule origE n == want))
                (fun n => lifeRule (!origE) n)) = true := rfl

private theorem flippedSelfFast_eq (mn mx : Nat) (hmn : mn ≤ 8) (hmx : mx ≤ 8) (origE want : Bool) :
    t2FlippedSelfFast mn mx origE want =
      triEvalList [0, 1, 2, 3, 4, 5, 6, 7, 8]
        (fun n => Nat.ble mn n && Nat.ble n mx && (lifeRule origE n == want))
        (fun n => lifeRule (!origE) n) := by
  have h1 := List.all_eq_true.mp flippedSelfFast_eq_all mn (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 mx (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 origE (by cases origE <;> decide)
  have h4 := List.all_eq_true.mp h3 want (by cases want <;> decide)
  exact beq_iff_eq.mp h4

private theorem flippedNbrFast_eq_all :
    (List.range 3).all (fun c =>
      (List.range 8).all fun mn7 =>
        (List.range 8).all fun mx7 =>
          ([false, true] : List Bool).all fun origE =>
            ([false, true] : List Bool).all fun want =>
              let oN := boolToNat origE
              let fN := boolToNat (!origE)
              t2FlippedNbrFast c mn7 mx7 origE want ==
                triEvalList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
                  (fun k =>
                    let cv := Nat.ble 8 k
                    let n7 := k % 8
                    (if c == 1 then cv else if c == 0 then !cv else true) &&
                    Nat.ble mn7 n7 && Nat.ble n7 mx7 && (lifeRule cv (n7 + oN) == want))
                  (fun k => lifeRule (Nat.ble 8 k) (k % 8 + fN))) = true := rfl

private theorem flippedNbrFast_eq (c mn7 mx7 : Nat) (hc : c ≤ 2) (hmn : mn7 ≤ 7) (hmx : mx7 ≤ 7)
    (origE want : Bool) :
    t2FlippedNbrFast c mn7 mx7 origE want =
      triEvalList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
        (fun k =>
          let cv := Nat.ble 8 k
          let n7 := k % 8
          (if c == 1 then cv else if c == 0 then !cv else true) &&
          Nat.ble mn7 n7 && Nat.ble n7 mx7 && (lifeRule cv (n7 + boolToNat origE) == want))
        (fun k => lifeRule (Nat.ble 8 k) (k % 8 + boolToNat (!origE))) := by
  have h0 := List.all_eq_true.mp flippedNbrFast_eq_all c (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 mn7 (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 mx7 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 origE (by cases origE <;> decide)
  have h4 := List.all_eq_true.mp h3 want (by cases want <;> decide)
  exact beq_iff_eq.mp h4

private theorem sumBool_split_elem (b : Nat → Bool) (L : List Nat) (e : Nat)
    (hnd : L.Nodup) (hmem : e ∈ L) :
    sumBool b L = boolToNat (b e) + sumBool b (L.filter (fun i => i != e)) := by
  induction L with
  | nil => cases hmem
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    unfold sumBool
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hfilt : (e :: as).filter (fun i => i != e) = as := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply List.filter_eq_self.mpr
        intro x hx; simp [bne_iff_ne]; intro heq; subst heq; exact hnot hx
      rw [hfilt]; cases as <;> rfl
    · have hne : a ≠ e := fun heq => hnot (heq ▸ htail)
      have hneB : (a != e) = true := by simp [bne_iff_ne, hne]
      simp only [List.filter_cons, hneB, ↓reduceIte]
      rw [ih hnd_as htail]; omega

private theorem nbrIdx5_nodup (p : Nat) (hp : p < 9) : (t2NbrIdx5 (p % 3 + 1) (p / 3 + 1)).Nodup := by
  have hdec : (List.range 9).all (fun k => decide (t2NbrIdx5 (k % 3 + 1) (k / 3 + 1)).Nodup) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hdec p (List.mem_range.mpr hp))

private theorem nbrIdx5_mem_iff (p e : Nat) (hp : p < 9) (he : e < 25) :
    let cx := p % 3 + 1; let cy := p / 3 + 1; let ex := e % 5; let ey := e / 5
    e ∈ t2NbrIdx5 cx cy ↔
      (¬ ((if ex ≥ cx then ex - cx else cx - ex) > 1 ∨ (if ey ≥ cy then ey - cy else cy - ey) > 1) ∧
       ¬ (cx = ex ∧ cy = ey)) := by
  have hdec : (List.range 9).all (fun k => (List.range 25).all fun ee =>
      let cx := k % 3 + 1; let cy := k / 3 + 1; let ex := ee % 5; let ey := ee / 5
      decide ((t2NbrIdx5 cx cy).contains ee =
        (!((if ex ≥ cx then ex - cx else cx - ex) > 1 || (if ey ≥ cy then ey - cy else cy - ey) > 1) &&
         !(cx == ex && cy == ey)))) = true := by decide
  have h1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec p (List.mem_range.mpr hp))
    e (List.mem_range.mpr he))
  dsimp only at h1 ⊢
  rw [← List.contains_iff_mem, h1]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

private theorem liveNeighbors_flip_self_local (g : Grid) (p : Coord) :
    liveNeighbors (flipCell g p) p = liveNeighbors g p := by
  rcases p with ⟨x, y⟩
  have hne : ∀ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) → flipCell g (x, y) (coordAdd (x, y) (dx, dy)) = g (coordAdd (x, y) (dx, dy)) := by
    intro dx dy h
    have hneq : coordAdd (x, y) (dx, dy) ≠ (x, y) := by
      intro heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [coordAdd] at h1 h2; rcases h with h | h <;> omega
    simp only [flipCell, hneq, ↓reduceIte]
  unfold liveNeighbors
  rw [hne (-1) (-1) (Or.inl (by omega)), hne (-1) 0 (Or.inl (by omega)), hne (-1) 1 (Or.inl (by omega)),
      hne 0 (-1) (Or.inr (by omega)), hne 0 1 (Or.inr (by omega)),
      hne 1 (-1) (Or.inl (by omega)), hne 1 0 (Or.inl (by omega)), hne 1 1 (Or.inl (by omega))]

private theorem flippedCellTri_sound {g : Grid} {ones zeros P p e : Nat}
    (hp : p < 9) (he : e < 25)
    (hg1 : MatchesG1 g P) (hpart : MatchesPartial5 g ones zeros) :
    let cx := p % 3 + 1; let cy := p / 3 + 1; let ex := e % 5; let ey := e / 5
    let v := t2FlippedCellTri ones zeros cx cy (t2BitK P p) ex ey (g (coord5 e))
    v ≠ 3 ∧
    (v = 1 → step (flipCell g (coord5 e)) (coord3 p) = true) ∧
    (v = 0 → step (flipCell g (coord5 e)) (coord3 p) = false) := by
  dsimp only
  let cx := p % 3 + 1
  let cy := p / 3 + 1
  let ex := e % 5
  let ey := e / 5
  change let v := t2FlippedCellTri ones zeros cx cy (t2BitK P p) ex ey (g (coord5 e))
    v ≠ 3 ∧ (v = 1 → step (flipCell g (coord5 e)) (coord3 p) = true) ∧
    (v = 0 → step (flipCell g (coord5 e)) (coord3 p) = false)
  dsimp only
  have he_idx : ey * 5 + ex = e := by dsimp [ex, ey]; omega
  have hwant : step g (coord3 p) = t2BitK P p := hg1 p hp
  unfold t2FlippedCellTri
  dsimp only
  by_cases hfar : (if ex ≥ cx then ex - cx else cx - ex) > 1 ∨ (if ey ≥ cy then ey - cy else cy - ey) > 1
  · have hfarB : (decide ((if ex ≥ cx then ex - cx else cx - ex) > 1) ||
        decide ((if ey ≥ cy then ey - cy else cy - ey) > 1)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hfar
    simp only [hfarB, ↓reduceIte]
    have hagree : step (flipCell g (coord5 e)) (coord3 p) = step g (coord3 p) := by
      apply step_local_agree
      intro ⟨dx, dy⟩ ⟨h1, h2, h3, h4⟩
      simp only [flipCell]
      have hne : coordAdd (coord3 p) (dx, dy) ≠ coord5 e := by
        intro heq
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp only [coordAdd, coord3, coord5] at hx hy
        dsimp only [cx, cy, ex, ey] at hfar
        rcases hfar with hf | hf <;> (split at hf <;> omega)
      simp [hne]
    rw [hagree, hwant]
    cases t2BitK P p <;> simp
  · have hfarB : (decide ((if ex ≥ cx then ex - cx else cx - ex) > 1) ||
        decide ((if ey ≥ cy then ey - cy else cy - ey) > 1)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hfar
    simp only [hfarB, Bool.false_eq_true, ↓reduceIte]
    by_cases hsame : cx = ex ∧ cy = ey
    · have hsameB : (cx == ex && cy == ey) = true := by simp [hsame.1, hsame.2]
      simp only [hsameB, ↓reduceIte]
      have hpe : coord5 e = coord3 p := by
        have : e = cy * 5 + cx := by dsimp [ex, ey] at hsame; omega
        rw [this]; exact coord5_center_of_coord3 p hp
      have hln_eq : liveNeighbors (flipCell g (coord5 e)) (coord3 p) = liveNeighbors g (coord3 p) := by
        rw [hpe]; exact liveNeighbors_flip_self_local g (coord3 p)
      have hbs := triBounds_sound (t2TriVal ones zeros) (fun i => g (coord5 i)) (t2NbrIdx5 cx cy)
        (fun i hi => triVal_sound hpart (nbrIdx5_lt25 p hp i hi))
      rw [nbrIdx5_sumBool g p hp] at hbs
      have hle8 : liveNeighbors g (coord3 p) ≤ 8 := by
        unfold liveNeighbors; cases g _ <;> cases g _ <;> cases g _ <;> cases g _ <;>
          cases g _ <;> cases g _ <;> cases g _ <;> cases g _ <;> simp [boolToNat]
      have hmem : liveNeighbors g (coord3 p) ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
        have : liveNeighbors g (coord3 p) = 0 ∨ liveNeighbors g (coord3 p) = 1 ∨
          liveNeighbors g (coord3 p) = 2 ∨ liveNeighbors g (coord3 p) = 3 ∨
          liveNeighbors g (coord3 p) = 4 ∨ liveNeighbors g (coord3 p) = 5 ∨
          liveNeighbors g (coord3 p) = 6 ∨ liveNeighbors g (coord3 p) = 7 ∨
          liveNeighbors g (coord3 p) = 8 := by omega
        rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      have hok : (Nat.ble (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)).1 (liveNeighbors g (coord3 p)) &&
          Nat.ble (liveNeighbors g (coord3 p)) (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)).2 &&
          (lifeRule (g (coord5 e)) (liveNeighbors g (coord3 p)) == t2BitK P p)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, hpe]
        exact ⟨hbs, hwant⟩
      have hres := triEvalList_sound [0, 1, 2, 3, 4, 5, 6, 7, 8]
        (fun n => Nat.ble (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)).1 n &&
          Nat.ble n (t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)).2 &&
          (lifeRule (g (coord5 e)) n == t2BitK P p))
        (fun n => lifeRule (!(g (coord5 e))) n)
        (liveNeighbors g (coord3 p)) hmem hok
      have hstep_fl : step (flipCell g (coord5 e)) (coord3 p) = lifeRule (!(g (coord5 e))) (liveNeighbors g (coord3 p)) := by
        unfold step; rw [hln_eq, hpe]; simp [flipCell]
      have hlen8 : (t2NbrIdx5 cx cy).length = 8 := rfl
      have htb_bd := triBounds_le_len (t2TriVal ones zeros) (t2NbrIdx5 cx cy)
      rw [hlen8] at htb_bd
      rw [flippedSelfFast_eq _ _ htb_bd.1 htb_bd.2, hstep_fl]; exact hres
    · have hsameB : (cx == ex && cy == ey) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact (Classical.em (cx = ex)).elim (fun hx => Or.inr (fun hy => hsame ⟨hx, hy⟩)) Or.inl
      simp only [hsameB, Bool.false_eq_true, ↓reduceIte, he_idx]
      have he_mem : e ∈ t2NbrIdx5 cx cy := (nbrIdx5_mem_iff p e hp he).mpr ⟨hfar, hsame⟩
      have hne_cp : coord3 p ≠ coord5 e := by
        intro heq
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp only [coord3, coord5] at hx hy; apply hsame; dsimp [cx, cy, ex, ey]; omega
      let n7 := sumBool (fun i => g (coord5 i)) ((t2NbrIdx5 cx cy).filter (fun i => i != e))
      have hsplit_g : liveNeighbors g (coord3 p) = n7 + boolToNat (g (coord5 e)) := by
        have hsb := nbrIdx5_sumBool g p hp
        change sumBool (fun i => g (coord5 i)) (t2NbrIdx5 cx cy) = liveNeighbors g (coord3 p) at hsb
        rw [← hsb, sumBool_split_elem _ _ e (nbrIdx5_nodup p hp) he_mem]
        dsimp only [n7, cx, cy]; omega
      have hsplit_fl : liveNeighbors (flipCell g (coord5 e)) (coord3 p) = n7 + boolToNat (!(g (coord5 e))) := by
        have hsb := nbrIdx5_sumBool (flipCell g (coord5 e)) p hp
        change sumBool (fun i => flipCell g (coord5 e) (coord5 i)) (t2NbrIdx5 cx cy) =
          liveNeighbors (flipCell g (coord5 e)) (coord3 p) at hsb
        rw [← hsb, sumBool_split_elem _ _ e (nbrIdx5_nodup p hp) he_mem]
        have hfl_e : flipCell g (coord5 e) (coord5 e) = !(g (coord5 e)) := by simp [flipCell]
        have hfl_rest : sumBool (fun i => flipCell g (coord5 e) (coord5 i)) ((t2NbrIdx5 cx cy).filter (fun i => i != e)) = n7 := by
          dsimp only [n7]
          have hcongr : ∀ L : List Nat, (∀ i ∈ L, i < 25 ∧ i ≠ e) →
              sumBool (fun i => flipCell g (coord5 e) (coord5 i)) L = sumBool (fun i => g (coord5 i)) L := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons a as ih =>
              intro hall
              have ⟨ha25, hane⟩ := hall a List.mem_cons_self
              have hne_c : coord5 a ≠ coord5 e := by
                intro heq; apply hane
                have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
                dsimp only [coord5] at hx hy; omega
              have hfa : flipCell g (coord5 e) (coord5 a) = g (coord5 a) := by
                simp only [flipCell, hne_c, ↓reduceIte]
              unfold sumBool
              rw [hfa, ih (fun i hi => hall i (List.mem_cons_of_mem a hi))]
          exact hcongr _ (fun i hi => by
            rcases List.mem_filter.mp hi with ⟨h1, h2⟩
            exact ⟨nbrIdx5_lt25 p hp i h1, by simp [bne_iff_ne] at h2; exact h2⟩)
        rw [hfl_e, hfl_rest]; dsimp only [n7, cx, cy]; omega
      have hbs7 := triBounds_sound (t2TriVal ones zeros) (fun i => g (coord5 i))
        ((t2NbrIdx5 cx cy).filter (fun i => i != e))
        (fun i hi => triVal_sound hpart (nbrIdx5_lt25 p hp i (List.mem_filter.mp hi).1))
      have hlen7 : ((t2NbrIdx5 cx cy).filter (fun i => i != e)).length = 7 := by
        have hdec : (List.range 9).all (fun k => (List.range 25).all fun ee =>
            if (t2NbrIdx5 (k % 3 + 1) (k / 3 + 1)).contains ee then
              ((t2NbrIdx5 (k % 3 + 1) (k / 3 + 1)).filter (fun i => i != ee)).length == 7
            else true) = true := by decide
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec p (List.mem_range.mpr hp)) e (List.mem_range.mpr he)
        rw [List.contains_iff_mem.mpr he_mem] at h1
        exact beq_iff_eq.mp (by simpa using h1)
      have hn7_le7 : n7 ≤ 7 := by
        have hsum7 : ∀ L : List Nat, sumBool (fun i => g (coord5 i)) L ≤ L.length := by
          intro L; induction L with
          | nil => exact Nat.le_refl 0
          | cons a as ih => unfold sumBool; simp only [List.length_cons]; cases g (coord5 a) <;> simp [boolToNat] <;> omega
        have hle := hsum7 ((t2NbrIdx5 cx cy).filter (fun i => i != e))
        omega
      let k : Nat := (if g (coord3 p) then 8 else 0) + n7
      have hk_mem : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
        have : k < 16 := by dsimp [k]; cases g (coord3 p) <;> simp <;> omega
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
               k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      have hk_ge8 : Nat.ble 8 k = g (coord3 p) := by
        dsimp [k]; cases g (coord3 p) with
        | false => exact Bool.eq_false_iff.mpr (fun h => by have := Nat.ble_eq.mp h; simp at this; omega)
        | true => exact Nat.ble_eq.mpr (by simp)
      have hk_mod8 : k % 8 = n7 := by dsimp [k]; cases g (coord3 p) <;> simp <;> omega
      have hcs := triVal_sound hpart (show cy * 5 + cx < 25 by omega)
      rw [coord5_center_of_coord3 p hp] at hcs
      have hok : ((if t2TriVal ones zeros (cy * 5 + cx) == 1 then Nat.ble 8 k
            else if t2TriVal ones zeros (cy * 5 + cx) == 0 then !Nat.ble 8 k else true) &&
          Nat.ble (t2TriBounds (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != e))).1 (k % 8) &&
          Nat.ble (k % 8) (t2TriBounds (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != e))).2 &&
          (lifeRule (Nat.ble 8 k) (k % 8 + boolToNat (g (coord5 e))) == t2BitK P p)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, hk_ge8, hk_mod8]
        refine ⟨⟨⟨?_, hbs7.1⟩, hbs7.2⟩, ?_⟩
        · by_cases h1 : t2TriVal ones zeros (cy * 5 + cx) = 1
          · simp [h1, hcs.1 h1]
          · by_cases h0 : t2TriVal ones zeros (cy * 5 + cx) = 0
            · rw [h0, hcs.2 h0]; rfl
            · simp only [h1, h0, ↓reduceIte]
        · rw [← hsplit_g]; exact hwant
      have hres := triEvalList_sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
        (fun k =>
          let cv := Nat.ble 8 k
          let n7 := k % 8
          (if t2TriVal ones zeros (cy * 5 + cx) == 1 then cv else if t2TriVal ones zeros (cy * 5 + cx) == 0 then !cv else true) &&
          Nat.ble (t2TriBounds (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != e))).1 n7 &&
          Nat.ble n7 (t2TriBounds (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != e))).2 &&
          (lifeRule cv (n7 + boolToNat (g (coord5 e))) == t2BitK P p))
        (fun k => lifeRule (Nat.ble 8 k) (k % 8 + boolToNat (!(g (coord5 e)))))
        k hk_mem hok
      have hstep_fl : step (flipCell g (coord5 e)) (coord3 p) =
          lifeRule (Nat.ble 8 k) (k % 8 + boolToNat (!(g (coord5 e)))) := by
        unfold step; rw [hk_ge8, hk_mod8, hsplit_fl]; simp [flipCell, hne_cp]
      have htb7_bd := triBounds_le_len (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != e))
      rw [hlen7] at htb7_bd
      rw [flippedNbrFast_eq _ _ _ (triVal_le2 _ _ _) htb7_bd.1 htb7_bd.2, hstep_fl]; exact hres

private theorem triBoundsOr3_sound (f : Nat → Nat) (b : Nat → Bool) (L : List Nat)
    (h : ∀ i ∈ L, f i ≠ 3 ∧ (f i = 1 → b i = true) ∧ (f i = 0 → b i = false)) :
    ∃ mn mx : Nat, t2TriBoundsOr3 f L = some (mn, mx) ∧ mn ≤ sumBool b L ∧ sumBool b L ≤ mx := by
  induction L with
  | nil => exact ⟨0, 0, rfl, Nat.le_refl 0, Nat.le_refl 0⟩
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    rcases ih (fun i hi => h i (List.mem_cons_of_mem a hi)) with ⟨mn, mx, heq, hle1, hle2⟩
    unfold t2TriBoundsOr3 sumBool
    have hne3 : (f a == 3) = false := by simp [beq_eq_false_iff_ne, ha.1]
    simp only [hne3, Bool.false_eq_true, ↓reduceIte, heq]
    by_cases h1 : f a = 1
    · rw [ha.2.1 h1]; simp only [h1, beq_self_eq_true, ↓reduceIte, boolToNat]
      exact ⟨mn + 1, mx + 1, rfl, by omega, by omega⟩
    · by_cases h0 : f a = 0
      · have hne1 : (f a == 1) = false := by simp [beq_eq_false_iff_ne, h1]
        rw [ha.2.2 h0]; simp only [hne1, Bool.false_eq_true, ↓reduceIte, boolToNat]
        have h0' : (f a == 0) = true := beq_iff_eq.mpr h0
        simp only [h0', ↓reduceIte]
        exact ⟨mn, mx, rfl, by omega, by omega⟩
      · have hne1 : (f a == 1) = false := by simp [beq_eq_false_iff_ne, h1]
        have hne0 : (f a == 0) = false := by simp [beq_eq_false_iff_ne, h0]
        simp only [hne1, hne0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨mn, mx + 1, rfl, ?_, ?_⟩ <;> (cases b a <;> simp [boolToNat] <;> omega)

private theorem checkFlipRefute_sound {g : Grid} {ones zeros P e : Nat}
    (hok : t2CheckFlipRefute ones zeros P e = true)
    (hheal : Is2StepHealAt0 g) (hg1 : MatchesG1 g P) (hpart : MatchesPartial5 g ones zeros) : False := by
  unfold t2CheckFlipRefute at hok
  by_cases he : e < 25
  · have hnot : ¬ e ≥ 25 := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hok
    have horig := triVal_sound hpart he
    have hone : t2CheckFlipOneOrig ones zeros P (e % 5) (e / 5) (g (coord5 e)) = true := by
      cases hge : g (coord5 e) with
      | false =>
        have hne1 : t2TriVal ones zeros e ≠ 1 := fun h1 => by rw [horig.1 h1] at hge; cases hge
        have hne1B : (t2TriVal ones zeros e == 1) = false := by simp [beq_eq_false_iff_ne, hne1]
        have h := hok.1; simp only [hne1B, Bool.false_eq_true, ↓reduceIte] at h; exact h
      | true =>
        have hne0 : t2TriVal ones zeros e ≠ 0 := fun h0 => by rw [horig.2 h0] at hge; cases hge
        have hne0B : (t2TriVal ones zeros e == 0) = false := by simp [beq_eq_false_iff_ne, hne0]
        have h := hok.2; simp only [hne0B, Bool.false_eq_true, ↓reduceIte] at h; exact h
    unfold t2CheckFlipOneOrig at hone
    dsimp only at hone
    let v : Nat → Nat := fun p => t2FlippedCellTri ones zeros (p % 3 + 1) (p / 3 + 1) (t2BitK P p) (e % 5) (e / 5) (g (coord5 e))
    have hc4_full := flippedCellTri_sound (p := 4) (by omega) he hg1 hpart
    have hv4_ne3 : (v 4 == 3) = false := by simp [beq_eq_false_iff_ne, v, hc4_full.1]
    rcases triBoundsOr3_sound v (fun p => step (flipCell g (coord5 e)) (coord3 p)) [0, 1, 2, 3, 5, 6, 7, 8]
      (fun p hp => by
        have hp_lt : p < 9 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact flippedCellTri_sound hp_lt he hg1 hpart) with ⟨mn, mx, htb_eq, hbs1, hbs2⟩
    change (if v 4 == 3 then true else match t2TriBoundsOr3 v [0, 1, 2, 3, 5, 6, 7, 8] with
      | none => true | some (mn, mx) => t2TriRuleFast (v 4) mn mx == 0) = true at hone
    rw [hv4_ne3, htb_eq] at hone
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hone
    have hsum_eq : sumBool (fun p => step (flipCell g (coord5 e)) (coord3 p)) [0, 1, 2, 3, 5, 6, 7, 8] =
        liveNeighbors (step (flipCell g (coord5 e))) (0, 0) := by
      simp [sumBool, liveNeighbors, coord3, coordAdd]; omega
    rw [hsum_eq] at hbs1 hbs2
    have hfalse : step (step (flipCell g (coord5 e))) (0, 0) = false :=
      (triRuleFast_sound _ _ _ _ _ hc4_full.2 hbs1 hbs2).2 hone
    have htrue : step (step (flipCell g (coord5 e))) (0, 0) = true := hheal.2 (coord5 e)
    rw [htrue] at hfalse; cases hfalse
  · have hge : e ≥ 25 := by omega
    simp only [hge, ↓reduceIte] at hok; cases hok

private def DisjointBits (ones zeros : Nat) : Prop :=
  ∀ k : Nat, ¬(t2BitK ones k = true ∧ t2BitK zeros k = true)

private theorem disjointBits_setZero {ones zeros v : Nat}
    (hd : DisjointBits ones zeros) (ho : t2BitK ones v = false) (hz : t2BitK zeros v = false) :
    DisjointBits ones (zeros + 2 ^ v) := by
  intro k ⟨h1, h2⟩
  rw [bitK_add_pow hz] at h2
  by_cases hkv : k = v
  · subst hkv; rw [ho] at h1; cases h1
  · simp only [hkv, ↓reduceIte] at h2; exact hd k ⟨h1, h2⟩

private theorem disjointBits_setOne {ones zeros v : Nat}
    (hd : DisjointBits ones zeros) (ho : t2BitK ones v = false) (hz : t2BitK zeros v = false) :
    DisjointBits (ones + 2 ^ v) zeros := by
  intro k ⟨h1, h2⟩
  rw [bitK_add_pow ho] at h1
  by_cases hkv : k = v
  · subst hkv; rw [hz] at h2; cases h2
  · simp only [hkv, ↓reduceIte] at h1; exact hd k ⟨h1, h2⟩

private theorem matchesPartial5_setZero {g : Grid} {ones zeros v : Nat}
    (hpart : MatchesPartial5 g ones zeros) (hz0 : t2BitK zeros v = false) (hv : g (coord5 v) = false) :
    MatchesPartial5 g ones (zeros + 2 ^ v) := by
  intro i hi
  refine ⟨(hpart i hi).1, fun hz => ?_⟩
  rw [bitK_add_pow hz0] at hz
  by_cases hiv : i = v
  · subst hiv; exact hv
  · simp only [hiv, ↓reduceIte] at hz; exact (hpart i hi).2 hz

private theorem matchesPartial5_setOne {g : Grid} {ones zeros v : Nat}
    (hpart : MatchesPartial5 g ones zeros) (ho0 : t2BitK ones v = false) (hv : g (coord5 v) = true) :
    MatchesPartial5 g (ones + 2 ^ v) zeros := by
  intro i hi
  refine ⟨fun ho => ?_, (hpart i hi).2⟩
  rw [bitK_add_pow ho0] at ho
  by_cases hiv : i = v
  · subst hiv; exact hv
  · simp only [hiv, ↓reduceIte] at ho; exact (hpart i hi).1 ho

private theorem mask25_full_testBit (i : Nat) (hi : i < 25) :
    t2BitK 33554431 i = true := by
  have hdec : (List.range 25).all (fun k => t2BitK 33554431 k) = true := by decide
  exact List.all_eq_true.mp hdec i (List.mem_range.mpr hi)

/-- **决策树验证器可靠性主引理**：若 `checkT2Tree P t ones zeros = true`，
    则任何在 `(ones, zeros)` 下兼容的局部 2 步自修复格局必在某 `D₄` 变换下精确落入 `t2SurvMasks` 之一！ -/
private theorem checkT2Tree_sound (P : Nat) (t : T2Tree) :
    ∀ (ones zeros : Nat), DisjointBits ones zeros → checkT2Tree P t ones zeros = true →
      ∀ g : Grid, Is2StepHealAt0 g → MatchesG1 g P → MatchesPartial5 g ones zeros →
        ∃ (τ : D4) (m : Nat), m ∈ t2SurvMasks ∧ MatchesFull5 (fun q => g (D4.apply τ q)) m := by
  induction t with
  | g1 p =>
    intro ones zeros _ hok g _ hg1 hpart
    exact False.elim (checkG1Refute_sound hok hg1 hpart)
  | fl e =>
    intro ones zeros _ hok g hheal hg1 hpart
    exact False.elim (checkFlipRefute_sound hok hheal hg1 hpart)
  | sv m =>
    intro ones zeros hdisj hok g _ _ hpart
    unfold checkT2Tree at hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨rfl, hfull⟩, hm⟩
    refine ⟨.id, ones, hm, fun i hi => ?_⟩
    dsimp only [D4.apply]
    cases hb : t2BitK ones i with
    | true => exact (hpart i hi).1 hb
    | false =>
      have hor := mask25_full_testBit i hi
      rw [← hfull, bitK_add_disjoint i ones zeros hdisj, hb, Bool.false_or] at hor
      exact (hpart i hi).2 hor
  | br v l r ihl ihr =>
    intro ones zeros hdisj hok g hheal hg1 hpart
    unfold checkT2Tree at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨_, hov⟩, hzv⟩, hl⟩, hr⟩
    cases hv : g (coord5 v) with
    | false =>
      exact ihl ones (zeros + 2 ^ v) (disjointBits_setZero hdisj hov hzv) hl g hheal hg1
        (matchesPartial5_setZero hpart hzv hv)
    | true =>
      exact ihr (ones + 2 ^ v) zeros (disjointBits_setOne hdisj hov hzv) hr g hheal hg1
        (matchesPartial5_setOne hpart hov hv)
  | sym v w s l rr ihl ihrr =>
    intro ones zeros hdisj hok g hheal hg1 hpart
    unfold checkT2Tree at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv25, hw25⟩, hne_vw⟩, _⟩, hvw⟩, hstabP⟩, hov⟩, hzv⟩, how⟩, hzw⟩, hsym⟩, hl⟩, hrr⟩
    cases hv : g (coord5 v) with
    | false =>
      exact ihl ones (zeros + 2 ^ v) (disjointBits_setZero hdisj hov hzv) hl g hheal hg1
        (matchesPartial5_setZero hpart hzv hv)
    | true =>
      cases hw : g (coord5 w) with
      | true =>
        have how' : t2BitK (ones + 2 ^ v) w = false := by
          rw [bitK_add_pow hov]; have : w ≠ v := Ne.symm hne_vw; simp [this, how]
        have hd1 := disjointBits_setOne hdisj hov hzv
        have hd2 := disjointBits_setOne hd1 how' hzw
        exact ihrr (ones + 2 ^ v + 2 ^ w) zeros hd2 hrr g hheal hg1
          (matchesPartial5_setOne (matchesPartial5_setOne hpart hov hv) how' hw)
      | false =>
        let g' : Grid := fun q => g (D4.apply s q)
        have hheal' : Is2StepHealAt0 g' := is2StepHealAt0_d4 hheal s
        have hg1' : MatchesG1 g' P := by
          intro p hp
          change step (fun q => g (D4.apply s q)) (coord3 p) = t2BitK P p
          rw [D4.step_d4_equivariant]
          have ⟨hc, hlt⟩ := coord3_d4Idx3 s p hp
          rw [← hc, hg1 (t2D4Idx3 s p) hlt]
          have htb := d4Mask3_testBit s P p hp
          rw [hstabP] at htb; exact htb
        have hpart' : MatchesPartial5 g' ones zeros := by
          intro i hi
          have hsi := List.all_eq_true.mp hsym i (List.mem_range.mpr hi)
          simp only [Bool.and_eq_true, beq_iff_eq] at hsi
          have ⟨hc, hlt⟩ := coord5_d4Idx5 s i hi
          dsimp only [g']
          rw [← hc]
          constructor
          · intro ho; rw [hsi.1] at ho; exact (hpart (t2D4Idx5 s i) hlt).1 ho
          · intro hz; rw [hsi.2] at hz; exact (hpart (t2D4Idx5 s i) hlt).2 hz
        have hv' : g' (coord5 v) = false := by
          dsimp only [g']
          have ⟨hc, _⟩ := coord5_d4Idx5 s v hv25
          rw [← hc, hvw]; exact hw
        rcases ihl ones (zeros + 2 ^ v) (disjointBits_setZero hdisj hov hzv) hl g' hheal' hg1'
            (matchesPartial5_setZero hpart' hzv hv') with ⟨τ, m, hm, hmatch⟩
        refine ⟨d4Comp s τ, m, hm, fun i hi => ?_⟩
        change g (D4.apply (d4Comp s τ) (coord5 i)) = t2BitK m i
        rw [d4Comp_apply]; exact hmatch i hi

/-! ### 第三部分：26 个 `D₄` 规范型的纯内核证书校验与步骤 1 主定理 -/

private def t2PatMasks : List Nat :=
  [t2PatMask_1, t2PatMask_2, t2PatMask_3, t2PatMask_4, t2PatMask_5, t2PatMask_6,
   t2PatMask_7, t2PatMask_8, t2PatMask_9, t2PatMask_10, t2PatMask_11, t2PatMask_12,
   t2PatMask_13, t2PatMask_14, t2PatMask_15, t2PatMask_16, t2PatMask_17, t2PatMask_18,
   t2PatMask_19, t2PatMask_20, t2PatMask_21, t2PatMask_22, t2PatMask_23, t2PatMask_24,
   t2PatMask_25, t2PatMask_26]

private def checkLiveG1One (m : Nat) : Bool :=
  let n := sumBool (fun p => t2BitK m p) [0, 1, 2, 3, 5, 6, 7, 8]
  if lifeRule (t2BitK m 4) n then
    allD4T2.any fun s => t2PatMasks.contains (t2D4Mask3 s m)
  else true

private theorem all_live_g1_all :
    (List.range 16).all (fun hi =>
      (List.range 32).all fun lo =>
        checkLiveG1One (hi * 32 + lo)) = true := rfl

private theorem all_live_g1_covered_by_26 (m : Nat) (hm : m < 512)
    (hlife : lifeRule (t2BitK m 4) (sumBool (fun p => t2BitK m p) [0, 1, 2, 3, 5, 6, 7, 8]) = true) :
    (allD4T2.any fun s => t2PatMasks.contains (t2D4Mask3 s m)) = true := by
  have h1 := List.all_eq_true.mp all_live_g1_all (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  have hm_eq : m / 32 * 32 + m % 32 = m := by omega
  rw [hm_eq] at h2
  unfold checkLiveG1One at h2
  simpa [hlife] using h2

private theorem t2PatMask_has_tree_ok {P : Nat} (hP : P ∈ t2PatMasks) :
    ∃ t : T2Tree, checkT2Tree P t 0 0 = true := by
  simp only [t2PatMasks, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t2Pat_1_ok⟩
  · exact ⟨_, t2Pat_2_ok⟩
  · exact ⟨_, t2Pat_3_ok⟩
  · exact ⟨_, t2Pat_4_ok⟩
  · exact ⟨_, t2Pat_5_ok⟩
  · exact ⟨_, t2Pat_6_ok⟩
  · exact ⟨_, t2Pat_7_ok⟩
  · exact ⟨_, t2Pat_8_ok⟩
  · exact ⟨_, t2Pat_9_ok⟩
  · exact ⟨_, t2Pat_10_ok⟩
  · exact ⟨_, t2Pat_11_ok⟩
  · exact ⟨_, t2Pat_12_ok⟩
  · exact ⟨_, t2Pat_13_ok⟩
  · exact ⟨_, t2Pat_14_ok⟩
  · exact ⟨_, t2Pat_15_ok⟩
  · exact ⟨_, t2Pat_16_ok⟩
  · exact ⟨_, t2Pat_17_ok⟩
  · exact ⟨_, t2Pat_18_ok⟩
  · exact ⟨_, t2Pat_19_ok⟩
  · exact ⟨_, t2Pat_20_ok⟩
  · exact ⟨_, t2Pat_21_ok⟩
  · exact ⟨_, t2Pat_22_ok⟩
  · exact ⟨_, t2Pat_23_ok⟩
  · exact ⟨_, t2Pat_24_ok⟩
  · exact ⟨_, t2Pat_25_ok⟩
  · exact ⟨_, t2Pat_26_ok⟩

private def pack9 (f : Nat → Bool) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => let r := go k; if f k then r + 2 ^ k else r
  go 9

private theorem pack9_bounds (f : Nat → Bool) :
    pack9 f < 512 ∧ ∀ p < 9, t2BitK (pack9 f) p = f p := by
  have hgen : ∀ w : Nat, pack9.go f w < 2 ^ w ∧
      ∀ p : Nat, t2BitK (pack9.go f w) p = (if p < w then f p else false) := by
    intro w
    induction w with
    | zero =>
      refine ⟨by simp [pack9.go], fun p => by simp [pack9.go, bitK_zero]⟩
    | succ w' ih =>
      rcases ih with ⟨hlt, htb⟩
      unfold pack9.go; dsimp only
      have hpow : 2 ^ (w' + 1) = 2 ^ w' + 2 ^ w' := by rw [Nat.pow_succ]; omega
      have h0 : t2BitK (pack9.go f w') w' = false := by rw [htb w']; simp
      constructor
      · cases f w' with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true => simp only [↓reduceIte]; omega
      · intro p
        cases hf : f w' with
        | true =>
          simp only [↓reduceIte, bitK_add_pow h0, htb]
          by_cases hpw : p = w'
          · subst hpw; simp [hf]
          · simp only [hpw, ↓reduceIte]
            by_cases h1 : p < w'
            · have h2 : p < w' + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ p < w' + 1 := by omega
              simp [h1, h2]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, htb]
          by_cases hpw : p = w'
          · subst hpw; simp [hf]
          · by_cases h1 : p < w'
            · have h2 : p < w' + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ p < w' + 1 := by omega
              simp [h1, h2]
  rcases hgen 9 with ⟨hlt, htb⟩
  exact ⟨hlt, fun p hp => by change t2BitK (pack9.go f 9) p = f p; rw [htb p]; simp [hp]⟩

/-- **步骤 1 主定理（局部 `5×5` 精确分类）**：
    任何在原点满足 2 步 1-比特自修复且 `evolve g 2 (0, 0) = true` 的格局，
    经某个 `D₄` 变换后其 `[-2, 2]²` 邻域必精确等于 `t2SurvMasks` 中 7 个掩码之一！ -/
private theorem step1_local_5x5 {g : Grid} (hheal : Is2StepHealAt0 g) :
    ∃ (τ : D4) (m : Nat), m ∈ t2SurvMasks ∧ MatchesFull5 (fun q => g (D4.apply τ q)) m := by
  let m0 : Nat := pack9 (fun p => step g (coord3 p))
  have ⟨hm0_lt, hm0_tb⟩ := pack9_bounds (fun p => step g (coord3 p))
  have hlife : lifeRule (t2BitK m0 4) (sumBool (fun p => t2BitK m0 p) [0, 1, 2, 3, 5, 6, 7, 8]) = true := by
    have h4 : t2BitK m0 4 = step g (0, 0) := hm0_tb 4 (by omega)
    have hsum : sumBool (fun p => t2BitK m0 p) [0, 1, 2, 3, 5, 6, 7, 8] = liveNeighbors (step g) (0, 0) := by
      simp only [sumBool, liveNeighbors]
      rw [hm0_tb 0 (by omega), hm0_tb 1 (by omega), hm0_tb 2 (by omega), hm0_tb 3 (by omega),
          hm0_tb 5 (by omega), hm0_tb 6 (by omega), hm0_tb 7 (by omega), hm0_tb 8 (by omega)]
      simp [coord3, coordAdd]; omega
    rw [h4, hsum]
    exact hheal.1
  have hcov := all_live_g1_covered_by_26 m0 hm0_lt hlife
  rcases List.any_eq_true.mp hcov with ⟨s, _, hmemP⟩
  let P := t2D4Mask3 s m0
  rcases t2PatMask_has_tree_ok (List.contains_iff_mem.mp hmemP) with ⟨t, htok⟩
  let g1 : Grid := fun q => g (D4.apply s.inv q)
  have hheal1 : Is2StepHealAt0 g1 := is2StepHealAt0_d4 hheal s.inv
  have hg1 : MatchesG1 g1 P := by
    intro p hp
    change step (fun q => g (D4.apply s.inv q)) (coord3 p) = t2BitK (t2D4Mask3 s m0) p
    rw [D4.step_d4_equivariant]
    have ⟨hc, hlt⟩ := coord3_d4Idx3 s.inv p hp
    rw [← hc, ← hm0_tb (t2D4Idx3 s.inv p) hlt, ← d4Mask3_testBit s m0 (t2D4Idx3 s.inv p) hlt,
        d4Idx3_inv_cancel s p hp]
  have hdisj0 : DisjointBits 0 0 := fun k ⟨h, _⟩ => by rw [bitK_zero] at h; cases h
  have hpart0 : MatchesPartial5 g1 0 0 := fun i _ =>
    ⟨(fun h => by rw [bitK_zero] at h; cases h), (fun h => by rw [bitK_zero] at h; cases h)⟩
  rcases checkT2Tree_sound P t 0 0 hdisj0 htok g1 hheal1 hg1 hpart0 with ⟨τ, m, hm, hmatch⟩
  refine ⟨d4Comp s.inv τ, m, hm, fun i hi => ?_⟩
  have h := hmatch i hi
  dsimp only [g1] at h
  rw [← d4Comp_apply] at h
  exact h

/-- **全局推论**：在任意全局 2 步 1-比特自修复格局中，凡 `evolve g 2 q = true`，必有 `g q = true ∧ step g q = true`！ -/
private theorem live_g2_forces_center_and_g1_live {g : Grid} (hheal : Is2StepSelfHealing g)
    (q : Coord) (hlive : evolve g 2 q = true) :
    g q = true ∧ step g q = true := by
  let gq : Grid := translate q g
  have hheal0 : Is2StepHealAt0 gq := by
    constructor
    · rw [evolve_translate]; simpa [coordAdd] using hlive
    · intro e
      have h1 := congrFun (is2StepSelfHealing_translate hheal q e) (0, 0)
      rw [h1, evolve_translate]; simpa [coordAdd] using hlive
  rcases step1_local_5x5 hheal0 with ⟨τ, m, hm, hmatch⟩
  have hdec : t2SurvMasks.all (fun mm =>
      t2BitK mm 12 &&
      lifeRule (t2BitK mm 12) (sumBool (fun i => t2BitK mm i) (t2NbrIdx5 2 2))) = true := by decide
  have hm_ok := List.all_eq_true.mp hdec m hm
  rcases Bool.and_eq_true _ _ |>.mp hm_ok with ⟨hc12, hg1c⟩
  have hgq0 : gq (0, 0) = true := by
    have h12 := hmatch 12 (by omega)
    change gq (D4.apply τ (0, 0)) = t2BitK m 12 at h12
    rw [d4_apply_zero, hc12] at h12; exact h12
  have hstep_gq0 : step gq (0, 0) = true := by
    have hstep_τ : step (fun p => gq (D4.apply τ p)) (0, 0) = true := by
      change lifeRule (gq (D4.apply τ (0, 0))) (liveNeighbors (fun p => gq (D4.apply τ p)) (0, 0)) = true
      have h0 := hmatch 12 (by omega)
      change gq (D4.apply τ (0, 0)) = t2BitK m 12 at h0
      have hln : liveNeighbors (fun p => gq (D4.apply τ p)) (0, 0) =
          sumBool (fun i => t2BitK m i) (t2NbrIdx5 2 2) := by
        have hsb := nbrIdx5_sumBool (fun p => gq (D4.apply τ p)) 4 (by omega)
        change sumBool (fun i => gq (D4.apply τ (coord5 i))) (t2NbrIdx5 2 2) =
          liveNeighbors (fun p => gq (D4.apply τ p)) (0, 0) at hsb
        rw [← hsb]
        have h6 := hmatch 6 (by omega); have h11 := hmatch 11 (by omega)
        have h16 := hmatch 16 (by omega); have h7 := hmatch 7 (by omega)
        have h17 := hmatch 17 (by omega); have h8 := hmatch 8 (by omega)
        have h13 := hmatch 13 (by omega); have h18 := hmatch 18 (by omega)
        dsimp only at h6 h11 h16 h7 h17 h8 h13 h18
        simp only [t2NbrIdx5, sumBool, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
        rw [h6, h11, h16, h7, h17, h8, h13, h18]
      rw [h0, hln]; exact hg1c
    rw [D4.step_d4_equivariant, d4_apply_zero] at hstep_τ
    exact hstep_τ
  constructor
  · simpa [gq, translate, coordAdd] using hgq0
  · have ht := evolve_translate q g 1 (0, 0)
    change step gq (0, 0) = step g (coordAdd (0, 0) q) at ht
    rw [ht] at hstep_gq0; simpa [coordAdd] using hstep_gq0

/-! ### 第四部分：步骤 2（纯内核枚举 `k_{±2}, r_3, k_{-3}, r_4`，彻底消灭全部 7 个幸存者） -/

/-- 在已知 `5×5` 掩码 `m` 下，对任意位于 `[-1, 1]²` 的点与任意翻转 `e`，计算 `step (flip m e)`。 -/
private def stepMask5 (m : Nat) (ex ey : Int) (px py : Int) : Bool :=
  let get (ax ay : Int) : Bool :=
    let base := t2BitK m (idx5 ax ay)
    if ax == ex && ay == ey then !base else base
  let n :=
    boolToNat (get (px - 1) (py - 1)) + boolToNat (get (px - 1) py) + boolToNat (get (px - 1) (py + 1)) +
    boolToNat (get px (py - 1)) +                                      boolToNat (get px (py + 1)) +
    boolToNat (get (px + 1) (py - 1)) + boolToNat (get (px + 1) py) + boolToNat (get (px + 1) (py + 1))
  lifeRule (get px py) n

private theorem stepMask5_eq {g : Grid} {m : Nat} (hmatch : MatchesFull5 g m)
    (ex ey px py : Int) (hpx1 : -1 ≤ px) (hpx2 : px ≤ 1) (hpy1 : -1 ≤ py) (hpy2 : py ≤ 1) :
    step (flipCell g (ex, ey)) (px, py) = stepMask5 m ex ey px py := by
  have hget : ∀ ax ay : Int, -2 ≤ ax → ax ≤ 2 → -2 ≤ ay → ay ≤ 2 →
      flipCell g (ex, ey) (ax, ay) =
        let base := t2BitK m (idx5 ax ay)
        if ax == ex && ay == ey then !base else base := by
    intro ax ay h1 h2 h3 h4
    have hlt : idx5 ax ay < 25 := by unfold idx5; omega
    have hco : coord5 (idx5 ax ay) = (ax, ay) := by
      unfold coord5 idx5; apply Prod.ext <;> omega
    have hg : g (ax, ay) = t2BitK m (idx5 ax ay) := by rw [← hco]; exact hmatch (idx5 ax ay) hlt
    unfold flipCell; dsimp only
    by_cases heq : (ax, ay) = (ex, ey)
    · have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq; dsimp only at h1' h2'
      rw [hg]; simp only [↓reduceIte, h1', h2', beq_self_eq_true, Bool.and_self]
    · have hneB : (ax == ex && ay == ey) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact (Classical.em (ax = ex)).elim (fun hx => Or.inr fun hy => heq (Prod.ext hx hy)) Or.inl
      rw [hg]; simp only [heq, ↓reduceIte, hneB, Bool.false_eq_true]
  unfold step liveNeighbors stepMask5
  simp only [coordAdd, Int.add_zero]
  have hxm : px + -1 = px - 1 := by omega
  have hym : py + -1 = py - 1 := by omega
  rw [hxm, hym,
      hget px py (by omega) (by omega) (by omega) (by omega),
      hget (px - 1) (py - 1) (by omega) (by omega) (by omega) (by omega),
      hget (px - 1) py (by omega) (by omega) (by omega) (by omega),
      hget (px - 1) (py + 1) (by omega) (by omega) (by omega) (by omega),
      hget px (py - 1) (by omega) (by omega) (by omega) (by omega),
      hget px (py + 1) (by omega) (by omega) (by omega) (by omega),
      hget (px + 1) (py - 1) (by omega) (by omega) (by omega) (by omega),
      hget (px + 1) py (by omega) (by omega) (by omega) (by omega),
      hget (px + 1) (py + 1) (by omega) (by omega) (by omega) (by omega)]

/-- 检验幸存者 `m` 在侧边 `s ∈ {-1, +1}`、未知行和 `k2 ∈ {0, 1, 2, 3}` 下，是否存在不干扰 `y = 2s` 的
    翻转 `e`（或无翻转）使 `g₂'(0, s) = true`（矛盾！）。 -/
private def sideKilled (m : Nat) (s : Int) (k2 : Nat) : Bool :=
  let noFlip :=
    let s0 := boolToNat (stepMask5 m 99 99 (-1) 0) + boolToNat (stepMask5 m 99 99 0 0) + boolToNat (stepMask5 m 99 99 1 0)
    let sm := boolToNat (stepMask5 m 99 99 (-1) s) + boolToNat (stepMask5 m 99 99 1 s)
    lifeRule (stepMask5 m 99 99 0 s) (s0 + sm + k2)
  if noFlip then true
  else
    ([0, -s, -2 * s] : List Int).any fun ey =>
      ([-2, -1, 0, 1, 2] : List Int).any fun ex =>
        let s0 := boolToNat (stepMask5 m ex ey (-1) 0) + boolToNat (stepMask5 m ex ey 0 0) + boolToNat (stepMask5 m ex ey 1 0)
        let sm := boolToNat (stepMask5 m ex ey (-1) s) + boolToNat (stepMask5 m ex ey 1 s)
        lifeRule (stepMask5 m ex ey 0 s) (s0 + sm + k2)

private theorem side_all_7_check :
    -- 1) 7 个幸存者均满足 `g₁(0, -1) = false` 且 `g₁(0, 1) = false`
    t2SurvMasks.all (fun m => !stepMask5 m 99 99 0 (-1) && !stepMask5 m 99 99 0 1) &&
    -- 2) 幸存者 10549272 在 s = -1 处全灭；22051850 在 s = 1 处全灭
    ([0, 1, 2, 3] : List Nat).all (fun k => sideKilled 10549272 (-1) k && sideKilled 22051850 1 k) &&
    -- 3) 幸存者 6323225, 7371801, 11566105 在 s = -1 处强制 k = 3
    ([6323225, 7371801, 11566105] : List Nat).all (fun m => ([0, 1, 2] : List Nat).all (fun k => sideKilled m (-1) k)) &&
    -- 4) 幸存者 26246155, 26277895 在 s = 1 处强制 k = 3
    ([26246155, 26277895] : List Nat).all (fun m => ([0, 1, 2] : List Nat).all (fun k => sideKilled m 1 k)) = true :=
  rfl

private theorem sideKilled_contradiction {g : Grid} {m : Nat}
    (hheal : Is2StepSelfHealing g) (hmatch : MatchesFull5 g m)
    {s : Int} (hs : s = -1 ∨ s = 1)
    (hg2s : evolve g 2 (0, s) = false)
    (hkilled : sideKilled m s
      (boolToNat (step g (-1, 2 * s)) + boolToNat (step g (0, 2 * s)) + boolToNat (step g (1, 2 * s))) = true) :
    False := by
  let k2 := boolToNat (step g (-1, 2 * s)) + boolToNat (step g (0, 2 * s)) + boolToNat (step g (1, 2 * s))
  have hstep_noFlip : ∀ px py : Int, -1 ≤ px → px ≤ 1 → -1 ≤ py → py ≤ 1 →
      step g (px, py) = stepMask5 m 99 99 px py := by
    intro px py h1 h2 h3 h4
    have hfl : step g (px, py) = step (flipCell g (99, 99)) (px, py) := by
      apply step_local_agree; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      simp only [flipCell, coordAdd]
      have hne : (px + dx, py + dy) ≠ (99, 99) := by intro h; have := congrArg Prod.fst h; dsimp at this; omega
      simp [hne]
    rw [hfl]; exact stepMask5_eq hmatch 99 99 px py h1 h2 h3 h4
  have hg2_eval : ∀ (ex ey : Int), (ey = 0 ∨ ey = -s ∨ ey = -2 * s ∨ (ex = 99 ∧ ey = 99)) →
      evolve (flipCell g (ex, ey)) 2 (0, s) =
        let s0 := boolToNat (stepMask5 m ex ey (-1) 0) + boolToNat (stepMask5 m ex ey 0 0) + boolToNat (stepMask5 m ex ey 1 0)
        let sm := boolToNat (stepMask5 m ex ey (-1) s) + boolToNat (stepMask5 m ex ey 1 s)
        lifeRule (stepMask5 m ex ey 0 s) (s0 + sm + k2) := by
    intro ex ey hey
    have hrow2s : ∀ px : Int, -1 ≤ px → px ≤ 1 → step (flipCell g (ex, ey)) (px, 2 * s) = step g (px, 2 * s) := by
      intro px h1 h2
      apply step_local_agree; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      simp only [flipCell, coordAdd]
      have hne : (px + dx, 2 * s + dy) ≠ (ex, ey) := by
        intro h; have hy := congrArg Prod.snd h; dsimp at hy
        rcases hs with rfl | rfl <;> rcases hey with rfl | rfl | rfl | ⟨_, rfl⟩ <;> omega
      simp [hne]
    change lifeRule (step (flipCell g (ex, ey)) (0, s)) (liveNeighbors (step (flipCell g (ex, ey))) (0, s)) = _
    rw [stepMask5_eq hmatch ex ey 0 s (by omega) (by omega) (by rcases hs with rfl | rfl <;> omega) (by rcases hs with rfl | rfl <;> omega)]
    congr 1
    unfold liveNeighbors; simp only [coordAdd, Int.zero_add, Int.add_zero]
    rcases hs with rfl | rfl
    · have hm2 : (-1 : Int) + -1 = 2 * (-1) := rfl
      have h0 : (-1 : Int) + 1 = 0 := rfl
      rw [hm2, h0, hrow2s (-1) (by omega) (by omega), hrow2s 0 (by omega) (by omega), hrow2s 1 (by omega) (by omega),
          stepMask5_eq hmatch ex ey (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 1 (-1) (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey (-1) 0 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 0 0 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 1 0 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [k2]; omega
    · have h0 : (1 : Int) + -1 = 0 := rfl
      have hp2 : (1 : Int) + 1 = 2 * 1 := rfl
      rw [h0, hp2, hrow2s (-1) (by omega) (by omega), hrow2s 0 (by omega) (by omega), hrow2s 1 (by omega) (by omega),
          stepMask5_eq hmatch ex ey (-1) 1 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 1 1 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey (-1) 0 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 0 0 (by omega) (by omega) (by omega) (by omega),
          stepMask5_eq hmatch ex ey 1 0 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [k2]; omega
  unfold sideKilled at hkilled
  dsimp only at hkilled
  split at hkilled
  · rename_i hnf
    have h1 := hg2_eval 99 99 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have h2 : evolve (flipCell g (99, 99)) 2 (0, s) = false := by rw [hheal (99, 99)]; exact hg2s
    rw [h2, hnf] at h1; cases h1
  · rcases List.any_eq_true.mp hkilled with ⟨ey, hey_mem, hex_any⟩
    rcases List.any_eq_true.mp hex_any with ⟨ex, _, htrue⟩
    have hey : ey = 0 ∨ ey = -s ∨ ey = -2 * s ∨ (ex = 99 ∧ ey = 99) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hey_mem
      rcases hey_mem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    have h1 := hg2_eval ex ey hey
    have h2 : evolve (flipCell g (ex, ey)) 2 (0, s) = false := by rw [hheal (ex, ey)]; exact hg2s
    rw [h2, htrue] at h1; cases h1

/-- 对已知上三行 `(r2, r1, r0)`（分别对应 `y = -2, -1, 0`）与未知行 `r3`（`y = -3`）及 `r4`（`y = -4`），
    构造 5×5 掩码 `packRows5 r4 r3 r2 r1 r0`（行 0..4 对应 `y = -4..0`，以 `(0, -2)` 为中心！）。 -/
private def packRows5 (r4 r3 r2 r1 r0 : Nat) : Nat :=
  r4 + 32 * (r3 + 32 * (r2 + 32 * (r1 + 32 * r0)))

private def halfKilledCheck (r2 r1 r0 : Nat) : Bool :=
  (List.range 32).all fun r3 =>
    let m3 := packRows5 0 r3 r2 r1 r0
    -- 检查 g₁(-1..1, -2) = ###（在以 (0,-2) 为中心的 5×5 坐标系中为 (px, 0)）
    if !(stepMask5 m3 99 99 (-1) 0 && stepMask5 m3 99 99 0 0 && stepMask5 m3 99 99 1 0) then true
    else
      -- 1) 检验 k3 ∈ {0, 1, 2} 均被无翻转或 y = -1（局部 y = 1）单点翻转反驳！
      let k3Forced := ([0, 1, 2] : List Nat).all fun k3 =>
        let noFl :=
          let bot := boolToNat (stepMask5 m3 99 99 (-1) 1) + boolToNat (stepMask5 m3 99 99 0 1) + boolToNat (stepMask5 m3 99 99 1 1)
          let mid := boolToNat (stepMask5 m3 99 99 (-1) 0) + boolToNat (stepMask5 m3 99 99 1 0)
          lifeRule (stepMask5 m3 99 99 0 0) (bot + mid + k3)
        if noFl then true
        else
          ([-2, -1, 0, 1, 2] : List Int).any fun ex =>
            let bot := boolToNat (stepMask5 m3 ex 1 (-1) 1) + boolToNat (stepMask5 m3 ex 1 0 1) + boolToNat (stepMask5 m3 ex 1 1 1)
            let mid := boolToNat (stepMask5 m3 ex 1 (-1) 0) + boolToNat (stepMask5 m3 ex 1 1 0)
            lifeRule (stepMask5 m3 ex 1 0 0) (bot + mid + k3)
      -- 2) 既然 k3 = 3（g₁(-1..1, -3) = ###），遍历全部 32 种 r4，每种必被某个 e ∈ [-2,2]² 翻转杀死！
      let r4Killed := (List.range 32).all fun r4 =>
        let m4 := packRows5 r4 r3 r2 r1 r0
        if !(stepMask5 m4 99 99 (-1) (-1) && stepMask5 m4 99 99 0 (-1) && stepMask5 m4 99 99 1 (-1)) then true
        else
          ([-2, -1, 0, 1, 2] : List Int).any fun ey =>
            ([-2, -1, 0, 1, 2] : List Int).any fun ex =>
              let n :=
                boolToNat (stepMask5 m4 ex ey (-1) (-1)) + boolToNat (stepMask5 m4 ex ey 0 (-1)) + boolToNat (stepMask5 m4 ex ey 1 (-1)) +
                boolToNat (stepMask5 m4 ex ey (-1) 0) +                                            boolToNat (stepMask5 m4 ex ey 1 0) +
                boolToNat (stepMask5 m4 ex ey (-1) 1) + boolToNat (stepMask5 m4 ex ey 0 1) + boolToNat (stepMask5 m4 ex ey 1 1)
              lifeRule (stepMask5 m4 ex ey 0 0) n
      k3Forced && r4Killed

private theorem half_both_killed :
    halfKilledCheck 25 0 31 && halfKilledCheck 25 1 30 = true := rfl

private def pack5Row (f : Int → Bool) : Nat :=
  (if f (-2) then 1 else 0) + (if f (-1) then 2 else 0) + (if f 0 then 4 else 0) +
  (if f 1 then 8 else 0) + (if f 2 then 16 else 0)

private theorem pack5Row_spec (f : Int → Bool) :
    pack5Row f < 32 ∧ ∀ x : Int, -2 ≤ x → x ≤ 2 → t2BitK (pack5Row f) (x + 2).toNat = f x := by
  constructor
  · unfold pack5Row; cases f (-2) <;> cases f (-1) <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> decide
  · intro x h1 h2
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    unfold pack5Row t2BitK
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      cases f (-2) <;> cases f (-1) <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl

private theorem bitK_add_mul32 {a b i : Nat} (ha : a < 32) :
    t2BitK (a + 32 * b) i = (if i < 5 then t2BitK a i else t2BitK b (i - 5)) := by
  by_cases hi : i < 5
  · simp only [hi, ↓reduceIte]
    rw [bitK_eq_div_mod, bitK_eq_div_mod]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have hsp : (5 : Nat) = i + ((4 - i) + 1) := by omega
    have h32 : (32 : Nat) = 2 ^ i * (2 * 2 ^ (4 - i)) := by
      have h25 : (32 : Nat) = 2 ^ 5 := rfl
      rw [h25, hsp, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (4 - i)) 2]
    have hmul : a + 32 * b = a + 2 ^ i * (2 * 2 ^ (4 - i) * b) := by
      rw [h32, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ hpos]
    have hmod : (a / 2 ^ i + 2 * 2 ^ (4 - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      have : 2 * 2 ^ (4 - i) * b = 2 * (2 ^ (4 - i) * b) := by rw [Nat.mul_assoc]
      omega
    rw [hmod]
  · simp only [hi, ↓reduceIte]
    rw [bitK_eq_div_mod, bitK_eq_div_mod]
    have hsp : i = 5 + (i - 5) := by omega
    have hpow : 2 ^ i = 32 * 2 ^ (i - 5) := by
      have h25 : (32 : Nat) = 2 ^ 5 := rfl
      rw [h25, ← Nat.pow_add, ← hsp]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem packRows5_testBit (r4 r3 r2 r1 r0 : Nat)
    (h4 : r4 < 32) (h3 : r3 < 32) (h2 : r2 < 32) (h1 : r1 < 32) (_ : r0 < 32) (i : Nat) (hi : i < 25) :
    t2BitK (packRows5 r4 r3 r2 r1 r0) i =
      let row := i / 5; let col := i % 5
      if row = 0 then t2BitK r4 col
      else if row = 1 then t2BitK r3 col
      else if row = 2 then t2BitK r2 col
      else if row = 3 then t2BitK r1 col
      else t2BitK r0 col := by
  dsimp only
  unfold packRows5
  have hr : i / 5 = 0 ∨ i / 5 = 1 ∨ i / 5 = 2 ∨ i / 5 = 3 ∨ i / 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · have hlt : i < 5 := by omega
    have hcol : i % 5 = i := by omega
    rw [bitK_add_mul32 h4]; simp only [h, hlt, ↓reduceIte]; rw [hcol]
  · have hge : ¬ i < 5 := by omega
    have hlt2 : i - 5 < 5 := by omega
    have hcol : i - 5 = i % 5 := by omega
    rw [bitK_add_mul32 h4]; simp only [hge, ↓reduceIte]
    rw [bitK_add_mul32 h3]; simp only [h, hlt2, ↓reduceIte, Nat.reduceEqDiff]; rw [hcol]
  · have hge1 : ¬ i < 5 := by omega
    have hge2 : ¬ i - 5 < 5 := by omega
    have hlt3 : i - 5 - 5 < 5 := by omega
    have hcol : i - 5 - 5 = i % 5 := by omega
    rw [bitK_add_mul32 h4]; simp only [hge1, ↓reduceIte]
    rw [bitK_add_mul32 h3]; simp only [hge2, ↓reduceIte]
    rw [bitK_add_mul32 h2]; simp only [h, hlt3, ↓reduceIte, Nat.reduceEqDiff]; rw [hcol]
  · have hge1 : ¬ i < 5 := by omega
    have hge2 : ¬ i - 5 < 5 := by omega
    have hge3 : ¬ i - 5 - 5 < 5 := by omega
    have hlt4 : i - 5 - 5 - 5 < 5 := by omega
    have hcol : i - 5 - 5 - 5 = i % 5 := by omega
    rw [bitK_add_mul32 h4]; simp only [hge1, ↓reduceIte]
    rw [bitK_add_mul32 h3]; simp only [hge2, ↓reduceIte]
    rw [bitK_add_mul32 h2]; simp only [hge3, ↓reduceIte]
    rw [bitK_add_mul32 h1]; simp only [h, hlt4, ↓reduceIte, Nat.reduceEqDiff]; rw [hcol]
  · have hge1 : ¬ i < 5 := by omega
    have hge2 : ¬ i - 5 < 5 := by omega
    have hge3 : ¬ i - 5 - 5 < 5 := by omega
    have hge4 : ¬ i - 5 - 5 - 5 < 5 := by omega
    have hcol : i - 5 - 5 - 5 - 5 = i % 5 := by omega
    rw [bitK_add_mul32 h4]; simp only [hge1, ↓reduceIte]
    rw [bitK_add_mul32 h3]; simp only [hge2, ↓reduceIte]
    rw [bitK_add_mul32 h2]; simp only [hge3, ↓reduceIte]
    rw [bitK_add_mul32 h1]; simp only [h, hge4, ↓reduceIte, Nat.reduceEqDiff]; rw [hcol]

/-- 公共步骤 2 核心：若全局自修复格局在 `y ∈ {-2, -1, 0}` 上匹配 `(r2, r1, r0)`、`g(0, -2) = false`、
    `g₁(-1..1, -2) = ###` 且 `halfKilledCheck r2 r1 r0 = true`，则导出矛盾！ -/
private theorem kill_half_top {g : Grid} (hheal : Is2StepSelfHealing g)
    {r2 r1 r0 : Nat} (hr2 : r2 < 32) (hr1 : r1 < 32) (hr0 : r0 < 32)
    (hmatch_top : ∀ x : Int, -2 ≤ x → x ≤ 2 →
      g (x, -2) = t2BitK r2 (x + 2).toNat ∧
      g (x, -1) = t2BitK r1 (x + 2).toNat ∧
      g (x, 0) = t2BitK r0 (x + 2).toNat)
    (hg0m2 : g (0, -2) = false)
    (hg1_m2 : step g (-1, -2) = true ∧ step g (0, -2) = true ∧ step g (1, -2) = true)
    (hchk : halfKilledCheck r2 r1 r0 = true) : False := by
  -- 平移中心至 `(0, -2)`
  let h : Grid := translate (0, -2) g
  have hheal_h : Is2StepSelfHealing h := is2StepSelfHealing_translate hheal (0, -2)
  have hh0 : h (0, 0) = false := by simpa [h, translate, coordAdd] using hg0m2
  have hg2_0 : evolve h 2 (0, 0) = false := by
    cases hv : evolve h 2 (0, 0) with
    | false => rfl
    | true => exfalso; have hc := (live_g2_forces_center_and_g1_live hheal_h (0, 0) hv).1; rw [hh0] at hc; cases hc
  let r3 : Nat := pack5Row (fun x => h (x, -1))
  let r4 : Nat := pack5Row (fun x => h (x, -2))
  have ⟨hr3_lt, hr3_tb⟩ := pack5Row_spec (fun x => h (x, -1))
  have ⟨hr4_lt, hr4_tb⟩ := pack5Row_spec (fun x => h (x, -2))
  have hmatch_m4 : MatchesFull5 h (packRows5 r4 r3 r2 r1 r0) := by
    intro i hi
    rw [packRows5_testBit r4 r3 r2 r1 r0 hr4_lt hr3_lt hr2 hr1 hr0 i hi]
    dsimp only [coord5]
    have hx1 : -2 ≤ ((i % 5 : Nat) : Int) - 2 := by omega
    have hx2 : ((i % 5 : Nat) : Int) - 2 ≤ 2 := by omega
    have hcol : (((i % 5 : Nat) : Int) - 2 + 2).toNat = i % 5 := by omega
    have hrow : i / 5 = 0 ∨ i / 5 = 1 ∨ i / 5 = 2 ∨ i / 5 = 3 ∨ i / 5 = 4 := by omega
    rcases hrow with hr | hr | hr | hr | hr
    · simp only [hr, ↓reduceIte]; have := hr4_tb (((i % 5 : Nat) : Int) - 2) hx1 hx2; rw [hcol] at this; exact this.symm
    · simp only [hr, ↓reduceIte]; have := hr3_tb (((i % 5 : Nat) : Int) - 2) hx1 hx2; rw [hcol] at this; exact this.symm
    · simp only [hr, ↓reduceIte]; have := (hmatch_top (((i % 5 : Nat) : Int) - 2) hx1 hx2).1; rw [hcol] at this
      simpa [h, translate, coordAdd] using this
    · simp only [hr, ↓reduceIte]; have := (hmatch_top (((i % 5 : Nat) : Int) - 2) hx1 hx2).2.1; rw [hcol] at this
      simpa [h, translate, coordAdd] using this
    · simp only [hr, ↓reduceIte, Nat.reduceEqDiff]; have := (hmatch_top (((i % 5 : Nat) : Int) - 2) hx1 hx2).2.2; rw [hcol] at this
      change g (((i % 5 : Nat) : Int) - 2 + 0, (4 : Int) - 2 + -2) = t2BitK r0 (i % 5)
      simpa using this
  have hstep_m3_eq_m4 : ∀ (ex ey px py : Int), -1 ≤ px → px ≤ 1 → 0 ≤ py → py ≤ 1 →
      stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey px py = stepMask5 (packRows5 r4 r3 r2 r1 r0) ex ey px py := by
    intro ex ey px py h1 h2 h3 h4
    have hbit : ∀ ax ay : Int, -2 ≤ ax → ax ≤ 2 → -1 ≤ ay → ay ≤ 2 →
        t2BitK (packRows5 0 r3 r2 r1 r0) (idx5 ax ay) = t2BitK (packRows5 r4 r3 r2 r1 r0) (idx5 ax ay) := by
      intro ax ay a1 a2 a3 a4
      have hlt : idx5 ax ay < 25 := by unfold idx5; omega
      rw [packRows5_testBit 0 r3 r2 r1 r0 (by omega) hr3_lt hr2 hr1 hr0 _ hlt,
          packRows5_testBit r4 r3 r2 r1 r0 hr4_lt hr3_lt hr2 hr1 hr0 _ hlt]
      have hne0 : idx5 ax ay / 5 ≠ 0 := by unfold idx5; omega
      simp [hne0]
    unfold stepMask5; dsimp only
    rw [hbit px py (by omega) (by omega) (by omega) (by omega),
        hbit (px - 1) (py - 1) (by omega) (by omega) (by omega) (by omega),
        hbit (px - 1) py (by omega) (by omega) (by omega) (by omega),
        hbit (px - 1) (py + 1) (by omega) (by omega) (by omega) (by omega),
        hbit px (py - 1) (by omega) (by omega) (by omega) (by omega),
        hbit px (py + 1) (by omega) (by omega) (by omega) (by omega),
        hbit (px + 1) (py - 1) (by omega) (by omega) (by omega) (by omega),
        hbit (px + 1) py (by omega) (by omega) (by omega) (by omega),
        hbit (px + 1) (py + 1) (by omega) (by omega) (by omega) (by omega)]
  have hstep_h_noFlip : ∀ px py : Int, -1 ≤ px → px ≤ 1 → -1 ≤ py → py ≤ 1 →
      step h (px, py) = stepMask5 (packRows5 r4 r3 r2 r1 r0) 99 99 px py := by
    intro px py h1 h2 h3 h4
    have hfl : step h (px, py) = step (flipCell h (99, 99)) (px, py) := by
      apply step_local_agree; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      simp only [flipCell, coordAdd]
      have hne : (px + dx, py + dy) ≠ (99, 99) := by intro heq; have := congrArg Prod.fst heq; dsimp at this; omega
      simp [hne]
    rw [hfl]; exact stepMask5_eq hmatch_m4 99 99 px py h1 h2 h3 h4
  have hh1_0 : step h (-1, 0) = true ∧ step h (0, 0) = true ∧ step h (1, 0) = true := by
    have ht : ∀ x : Int, step h (x, 0) = step g (x, -2) := fun x => by
      have hev := evolve_translate (0, -2) g 1 (x, 0)
      change step h (x, 0) = step g (coordAdd (x, 0) (0, -2)) at hev
      simpa [coordAdd] using hev
    rw [ht (-1), ht 0, ht 1]; exact hg1_m2
  have hchk_r3 := List.all_eq_true.mp hchk r3 (List.mem_range.mpr hr3_lt)
  have hm3_0_ok : (stepMask5 (packRows5 0 r3 r2 r1 r0) 99 99 (-1) 0 &&
      stepMask5 (packRows5 0 r3 r2 r1 r0) 99 99 0 0 &&
      stepMask5 (packRows5 0 r3 r2 r1 r0) 99 99 1 0) = true := by
    rw [hstep_m3_eq_m4 99 99 (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hstep_m3_eq_m4 99 99 0 0 (by omega) (by omega) (by omega) (by omega),
        hstep_m3_eq_m4 99 99 1 0 (by omega) (by omega) (by omega) (by omega),
        ← hstep_h_noFlip (-1) 0 (by omega) (by omega) (by omega) (by omega),
        ← hstep_h_noFlip 0 0 (by omega) (by omega) (by omega) (by omega),
        ← hstep_h_noFlip 1 0 (by omega) (by omega) (by omega) (by omega),
        hh1_0.1, hh1_0.2.1, hh1_0.2.2]; rfl
  simp only [hm3_0_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk_r3
  rcases hchk_r3 with ⟨hk3_forced, hr4_killed⟩
  -- 首先由 hk3_forced 证明 k3 = 3，即 step h (-1..1, -1) = ###
  let k3 : Nat := boolToNat (step h (-1, -1)) + boolToNat (step h (0, -1)) + boolToNat (step h (1, -1))
  have hk3_eq3 : k3 = 3 := by
    have hk3_le3 : k3 ≤ 3 := by
      dsimp only [k3]; cases step h (-1, -1) <;> cases step h (0, -1) <;> cases step h (1, -1) <;> simp [boolToNat]
    exact Classical.byContradiction fun hne3 => by
      have hk3_mem : k3 ∈ ([0, 1, 2] : List Nat) := by
        have : k3 = 0 ∨ k3 = 1 ∨ k3 = 2 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      have hk3_ok := List.all_eq_true.mp hk3_forced k3 hk3_mem
      have heval : ∀ ex ey : Int, (ey = 1 ∨ (ex = 99 ∧ ey = 99)) →
          evolve (flipCell h (ex, ey)) 2 (0, 0) =
            let bot := boolToNat (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey (-1) 1) +
                       boolToNat (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey 0 1) +
                       boolToNat (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey 1 1)
            let mid := boolToNat (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey (-1) 0) +
                       boolToNat (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey 1 0)
            lifeRule (stepMask5 (packRows5 0 r3 r2 r1 r0) ex ey 0 0) (bot + mid + k3) := by
        intro ex ey hey
        have htop : ∀ px : Int, -1 ≤ px → px ≤ 1 → step (flipCell h (ex, ey)) (px, -1) = step h (px, -1) := by
          intro px h1 h2
          apply step_local_agree; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
          simp only [flipCell, coordAdd]
          have hne : (px + dx, -1 + dy) ≠ (ex, ey) := by
            intro heq; have hy := congrArg Prod.snd heq; dsimp at hy
            rcases hey with rfl | ⟨_, rfl⟩ <;> omega
          simp [hne]
        change lifeRule (step (flipCell h (ex, ey)) (0, 0)) (liveNeighbors (step (flipCell h (ex, ey))) (0, 0)) = _
        rw [stepMask5_eq hmatch_m4 ex ey 0 0 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey 0 0 (by omega) (by omega) (by omega) (by omega)]
        congr 1
        unfold liveNeighbors; simp only [coordAdd, Int.zero_add, Int.add_zero]
        rw [htop (-1) (by omega) (by omega), htop 0 (by omega) (by omega), htop 1 (by omega) (by omega),
            stepMask5_eq hmatch_m4 ex ey (-1) 0 (by omega) (by omega) (by omega) (by omega),
            stepMask5_eq hmatch_m4 ex ey 1 0 (by omega) (by omega) (by omega) (by omega),
            stepMask5_eq hmatch_m4 ex ey (-1) 1 (by omega) (by omega) (by omega) (by omega),
            stepMask5_eq hmatch_m4 ex ey 0 1 (by omega) (by omega) (by omega) (by omega),
            stepMask5_eq hmatch_m4 ex ey 1 1 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey (-1) 0 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey 1 0 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey (-1) 1 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey 0 1 (by omega) (by omega) (by omega) (by omega),
            ← hstep_m3_eq_m4 ex ey 1 1 (by omega) (by omega) (by omega) (by omega)]
        dsimp only [k3]; omega
      split at hk3_ok
      · rename_i hnf
        have h1 := heval 99 99 (Or.inr ⟨rfl, rfl⟩)
        have h2 : evolve (flipCell h (99, 99)) 2 (0, 0) = false := by rw [hheal_h (99, 99)]; exact hg2_0
        rw [h2, hnf] at h1; cases h1
      · rcases List.any_eq_true.mp hk3_ok with ⟨ex, _, htrue⟩
        have h1 := heval ex 1 (Or.inl rfl)
        have h2 : evolve (flipCell h (ex, 1)) 2 (0, 0) = false := by rw [hheal_h (ex, 1)]; exact hg2_0
        rw [h2, htrue] at h1; cases h1
  -- 既得 k3 = 3，故 step h (-1..1, -1) 全为 true，调用 hr4_killed 立即矛盾！
  have hm4_top_ok : (stepMask5 (packRows5 r4 r3 r2 r1 r0) 99 99 (-1) (-1) &&
      stepMask5 (packRows5 r4 r3 r2 r1 r0) 99 99 0 (-1) &&
      stepMask5 (packRows5 r4 r3 r2 r1 r0) 99 99 1 (-1)) = true := by
    rw [← hstep_h_noFlip (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        ← hstep_h_noFlip 0 (-1) (by omega) (by omega) (by omega) (by omega),
        ← hstep_h_noFlip 1 (-1) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [k3] at hk3_eq3
    cases ha : step h (-1, -1) <;> cases hb : step h (0, -1) <;> cases hc : step h (1, -1) <;>
      rw [ha, hb, hc] at hk3_eq3 <;> simp [boolToNat] at hk3_eq3 ⊢
  have hchk_r4 := List.all_eq_true.mp hr4_killed r4 (List.mem_range.mpr hr4_lt)
  simp only [hm4_top_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk_r4
  rcases List.any_eq_true.mp hchk_r4 with ⟨ey, _, hex_any⟩
  rcases List.any_eq_true.mp hex_any with ⟨ex, _, htrue⟩
  have hev_fl : evolve (flipCell h (ex, ey)) 2 (0, 0) = true := by
    change lifeRule (step (flipCell h (ex, ey)) (0, 0)) (liveNeighbors (step (flipCell h (ex, ey))) (0, 0)) = true
    unfold liveNeighbors; simp only [coordAdd, Int.zero_add, Int.add_zero]
    rw [stepMask5_eq hmatch_m4 ex ey 0 0 (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey (-1) 0 (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey (-1) 1 (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey 0 (-1) (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey 0 1 (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey 1 (-1) (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey 1 0 (by omega) (by omega) (by omega) (by omega),
        stepMask5_eq hmatch_m4 ex ey 1 1 (by omega) (by omega) (by omega) (by omega)]
    have hadd : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : Nat,
        a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = a1 + a4 + a6 + a2 + a7 + a3 + a5 + a8 := by omega
    rw [hadd]; exact htrue
  rw [hheal_h (ex, ey), hg2_0] at hev_fl; cases hev_fl

private theorem surv_top_rows_check :
    ([6323225, 7371801, 11566105] : List Nat).all (fun m =>
      (List.range 5).all fun c =>
        t2BitK m c == t2BitK 25 c &&
        t2BitK m (5 + c) == t2BitK 0 c &&
        t2BitK m (10 + c) == t2BitK 31 c) &&
    (List.range 5).all (fun c =>
      t2BitK 26246155 (20 + c) == t2BitK 25 c &&
      t2BitK 26246155 (15 + c) == t2BitK 0 c &&
      t2BitK 26246155 (10 + c) == t2BitK 31 c &&
      t2BitK 26277895 (20 + c) == t2BitK 25 c &&
      t2BitK 26277895 (15 + c) == t2BitK 1 c &&
      t2BitK 26277895 (10 + c) == t2BitK 30 c) = true := rfl

/-! ### 第五部分：公开主定理与 `T_heal = 3` 锐利相变见证 -/

/-- **主定理 1（普遍无周期 2 步 1-比特自修复不可能定理）**：
    对标准康威生命游戏 B3/S23 中的**任意**无穷平面格局 `g : Grid`（不作任何周期性或有限支撑假设！），
    若 `∀ e : Coord, evolve (flipCell g e) 2 = evolve g 2`，则 `evolve g 2` 必恒为全死真空！ -/
theorem no_2step_1bit_selfHealing_any_grid (g : Grid)
    (hheal : ∀ e : Coord, evolve (flipCell g e) 2 = evolve g 2) :
    ∀ p : Coord, evolve g 2 p = false := by
  intro p
  cases hp : evolve g 2 p with
  | false => rfl
  | true =>
    exfalso
    -- 平移至原点并经步骤 1 归约为 7 个幸存者之一
    let g0 : Grid := translate p g
    have hheal_g0 : Is2StepSelfHealing g0 := is2StepSelfHealing_translate hheal p
    have hhealAt0 : Is2StepHealAt0 g0 := by
      constructor
      · rw [evolve_translate]; simpa [coordAdd] using hp
      · intro e; rw [hheal_g0 e, evolve_translate]; simpa [coordAdd] using hp
    rcases step1_local_5x5 hhealAt0 with ⟨τ, m, hm, hmatch⟩
    let G : Grid := fun q => g0 (D4.apply τ q)
    have hheal_G : Is2StepSelfHealing G := is2StepSelfHealing_d4 hheal_g0 τ
    have hside := side_all_7_check
    simp only [Bool.and_eq_true] at hside
    rcases hside with ⟨⟨⟨hg1_pm1, hkill_2_7⟩, hforce_top⟩, hforce_bot⟩
    have hg1_G : step G (0, -1) = false ∧ step G (0, 1) = false := by
      have hm1 := List.all_eq_true.mp hg1_pm1 m hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm1
      have hst : ∀ y : Int, -1 ≤ y → y ≤ 1 → step G (0, y) = stepMask5 m 99 99 0 y := fun y h1 h2 => by
        have hfl : step G (0, y) = step (flipCell G (99, 99)) (0, y) := by
          apply step_local_agree; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
          simp only [flipCell, coordAdd]
          have hne : (0 + dx, y + dy) ≠ (99, 99) := by intro heq; have := congrArg Prod.fst heq; dsimp at this; omega
          simp only [hne, ↓reduceIte]
        rw [hfl]; exact stepMask5_eq hmatch 99 99 0 y (by omega) (by omega) h1 h2
      rw [hst (-1) (by omega) (by omega), hst 1 (by omega) (by omega)]
      exact hm1
    have hg2_m1 : evolve G 2 (0, -1) = false := by
      cases hv : evolve G 2 (0, -1) with
      | false => rfl
      | true => exfalso; have := (live_g2_forces_center_and_g1_live hheal_G (0, -1) hv).2; rw [hg1_G.1] at this; cases this
    have hg2_p1 : evolve G 2 (0, 1) = false := by
      cases hv : evolve G 2 (0, 1) with
      | false => rfl
      | true => exfalso; have := (live_g2_forces_center_and_g1_live hheal_G (0, 1) hv).2; rw [hg1_G.2] at this; cases this
    have hhalf := half_both_killed
    rcases Bool.and_eq_true _ _ |>.mp hhalf with ⟨hhalfA, hhalfB⟩
    have hrows := surv_top_rows_check
    rcases Bool.and_eq_true _ _ |>.mp hrows with ⟨hrows_top, hrows_bot⟩
    have hksum_le : ∀ s : Int, boolToNat (step G (-1, 2 * s)) + boolToNat (step G (0, 2 * s)) + boolToNat (step G (1, 2 * s)) ≤ 3 :=
      fun s => by cases step G (-1, 2 * s) <;> cases step G (0, 2 * s) <;> cases step G (1, 2 * s) <;> simp [boolToNat]
    have hmem_lt3 : ∀ n : Nat, n ≤ 3 → n ≠ 3 → n ∈ ([0, 1, 2] : List Nat) := fun n h1 h2 => by
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hmem_le3 : ∀ n : Nat, n ≤ 3 → n ∈ ([0, 1, 2, 3] : List Nat) := fun n h1 => by
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hsum_eq3_all : ∀ (a b c : Bool), boolToNat a + boolToNat b + boolToNat c = 3 → a = true ∧ b = true ∧ c = true := by
      intro a b c h; cases a <;> cases b <;> cases c <;> simp [boolToNat] at h ⊢
    have h2m1 : (2 : Int) * (-1) = -2 := rfl
    have h2p1 : (2 : Int) * 1 = 2 := rfl
    simp only [t2SurvMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- m = 6323225 (top half 25, 0, 31)
      have hk3 : boolToNat (step G (-1, 2 * (-1))) + boolToNat (step G (0, 2 * (-1))) + boolToNat (step G (1, 2 * (-1))) = 3 :=
        Classical.byContradiction fun hne => by
          have hmem := hmem_lt3 _ (hksum_le (-1)) hne
          exact sideKilled_contradiction hheal_G hmatch (Or.inl rfl) hg2_m1
            (List.all_eq_true.mp (List.all_eq_true.mp hforce_top 6323225 (by decide)) _ hmem)
      rw [h2m1] at hk3
      have hr := List.all_eq_true.mp hrows_top 6323225 (by decide)
      apply kill_half_top hheal_G (by omega) (by omega) (by omega) ?_ ?_ (hsum_eq3_all _ _ _ hk3) hhalfA
      · intro x h1 h2
        have hc := List.all_eq_true.mp hr (x + 2).toNat (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := hmatch (x + 2).toNat (by omega)
        have h1' := hmatch (5 + (x + 2).toNat) (by omega)
        have h2' := hmatch (10 + (x + 2).toNat) (by omega)
        have hc0 : coord5 (x + 2).toNat = (x, -2) := by unfold coord5; apply Prod.ext <;> omega
        have hc1 : coord5 (5 + (x + 2).toNat) = (x, -1) := by unfold coord5; apply Prod.ext <;> omega
        have hc2 : coord5 (10 + (x + 2).toNat) = (x, 0) := by unfold coord5; apply Prod.ext <;> omega
        rw [hc0] at h0; rw [hc1] at h1'; rw [hc2] at h2'
        exact ⟨h0.trans hc.1.1, h1'.trans hc.1.2, h2'.trans hc.2⟩
      · have h0 := hmatch 2 (by omega); exact h0
    · -- m = 7371801 (top half 25, 0, 31)
      have hk3 : boolToNat (step G (-1, 2 * (-1))) + boolToNat (step G (0, 2 * (-1))) + boolToNat (step G (1, 2 * (-1))) = 3 :=
        Classical.byContradiction fun hne => by
          have hmem := hmem_lt3 _ (hksum_le (-1)) hne
          exact sideKilled_contradiction hheal_G hmatch (Or.inl rfl) hg2_m1
            (List.all_eq_true.mp (List.all_eq_true.mp hforce_top 7371801 (by decide)) _ hmem)
      rw [h2m1] at hk3
      have hr := List.all_eq_true.mp hrows_top 7371801 (by decide)
      apply kill_half_top hheal_G (by omega) (by omega) (by omega) ?_ ?_ (hsum_eq3_all _ _ _ hk3) hhalfA
      · intro x h1 h2
        have hc := List.all_eq_true.mp hr (x + 2).toNat (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := hmatch (x + 2).toNat (by omega)
        have h1' := hmatch (5 + (x + 2).toNat) (by omega)
        have h2' := hmatch (10 + (x + 2).toNat) (by omega)
        have hc0 : coord5 (x + 2).toNat = (x, -2) := by unfold coord5; apply Prod.ext <;> omega
        have hc1 : coord5 (5 + (x + 2).toNat) = (x, -1) := by unfold coord5; apply Prod.ext <;> omega
        have hc2 : coord5 (10 + (x + 2).toNat) = (x, 0) := by unfold coord5; apply Prod.ext <;> omega
        rw [hc0] at h0; rw [hc1] at h1'; rw [hc2] at h2'
        exact ⟨h0.trans hc.1.1, h1'.trans hc.1.2, h2'.trans hc.2⟩
      · have h0 := hmatch 2 (by omega); exact h0
    · -- m = 10549272 (直接被 s = -1 全灭!)
      have hmem := hmem_le3 _ (hksum_le (-1))
      exact sideKilled_contradiction hheal_G hmatch (Or.inl rfl) hg2_m1
        (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hkill_2_7 _ hmem)).1
    · -- m = 11566105 (top half 25, 0, 31)
      have hk3 : boolToNat (step G (-1, 2 * (-1))) + boolToNat (step G (0, 2 * (-1))) + boolToNat (step G (1, 2 * (-1))) = 3 :=
        Classical.byContradiction fun hne => by
          have hmem := hmem_lt3 _ (hksum_le (-1)) hne
          exact sideKilled_contradiction hheal_G hmatch (Or.inl rfl) hg2_m1
            (List.all_eq_true.mp (List.all_eq_true.mp hforce_top 11566105 (by decide)) _ hmem)
      rw [h2m1] at hk3
      have hr := List.all_eq_true.mp hrows_top 11566105 (by decide)
      apply kill_half_top hheal_G (by omega) (by omega) (by omega) ?_ ?_ (hsum_eq3_all _ _ _ hk3) hhalfA
      · intro x h1 h2
        have hc := List.all_eq_true.mp hr (x + 2).toNat (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := hmatch (x + 2).toNat (by omega)
        have h1' := hmatch (5 + (x + 2).toNat) (by omega)
        have h2' := hmatch (10 + (x + 2).toNat) (by omega)
        have hc0 : coord5 (x + 2).toNat = (x, -2) := by unfold coord5; apply Prod.ext <;> omega
        have hc1 : coord5 (5 + (x + 2).toNat) = (x, -1) := by unfold coord5; apply Prod.ext <;> omega
        have hc2 : coord5 (10 + (x + 2).toNat) = (x, 0) := by unfold coord5; apply Prod.ext <;> omega
        rw [hc0] at h0; rw [hc1] at h1'; rw [hc2] at h2'
        exact ⟨h0.trans hc.1.1, h1'.trans hc.1.2, h2'.trans hc.2⟩
      · have h0 := hmatch 2 (by omega); exact h0
    · -- m = 22051850 (直接被 s = 1 全灭!)
      have hmem := hmem_le3 _ (hksum_le 1)
      exact sideKilled_contradiction hheal_G hmatch (Or.inr rfl) hg2_p1
        (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hkill_2_7 _ hmem)).2
    · -- m = 26246155 (经 flipY 化为 top half 25, 0, 31)
      have hk3 : boolToNat (step G (-1, 2 * 1)) + boolToNat (step G (0, 2 * 1)) + boolToNat (step G (1, 2 * 1)) = 3 :=
        Classical.byContradiction fun hne => by
          have hmem := hmem_lt3 _ (hksum_le 1) hne
          exact sideKilled_contradiction hheal_G hmatch (Or.inr rfl) hg2_p1
            (List.all_eq_true.mp (List.all_eq_true.mp hforce_bot 26246155 (by decide)) _ hmem)
      rw [h2p1] at hk3
      let G' : Grid := fun q => G (D4.apply .flipY q)
      have hheal_G' : Is2StepSelfHealing G' := is2StepSelfHealing_d4 hheal_G .flipY
      have hg1_G' : step G' (-1, -2) = true ∧ step G' (0, -2) = true ∧ step G' (1, -2) = true := by
        have ht : ∀ x : Int, step G' (x, -2) = step G (x, 2) := fun x => by
          change step (fun q => G (D4.apply .flipY q)) (x, -2) = step G (x, 2)
          rw [D4.step_d4_equivariant]; rfl
        rw [ht (-1), ht 0, ht 1]; exact hsum_eq3_all _ _ _ hk3
      apply kill_half_top hheal_G' (by omega) (by omega) (by omega) ?_ ?_ hg1_G' hhalfA
      · intro x h1 h2
        have hc := List.all_eq_true.mp hrows_bot (x + 2).toNat (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := hmatch (20 + (x + 2).toNat) (by omega)
        have h1' := hmatch (15 + (x + 2).toNat) (by omega)
        have h2' := hmatch (10 + (x + 2).toNat) (by omega)
        have hc0 : coord5 (20 + (x + 2).toNat) = (x, 2) := by unfold coord5; apply Prod.ext <;> omega
        have hc1 : coord5 (15 + (x + 2).toNat) = (x, 1) := by unfold coord5; apply Prod.ext <;> omega
        have hc2 : coord5 (10 + (x + 2).toNat) = (x, 0) := by unfold coord5; apply Prod.ext <;> omega
        rw [hc0] at h0; rw [hc1] at h1'; rw [hc2] at h2'
        exact ⟨h0.trans hc.1.1.1.1.1, h1'.trans hc.1.1.1.1.2, h2'.trans hc.1.1.1.2⟩
      · have h0 := hmatch 22 (by omega); exact h0
    · -- m = 26277895 (经 flipY 化为 top half 25, 1, 30)
      have hk3 : boolToNat (step G (-1, 2 * 1)) + boolToNat (step G (0, 2 * 1)) + boolToNat (step G (1, 2 * 1)) = 3 :=
        Classical.byContradiction fun hne => by
          have hmem := hmem_lt3 _ (hksum_le 1) hne
          exact sideKilled_contradiction hheal_G hmatch (Or.inr rfl) hg2_p1
            (List.all_eq_true.mp (List.all_eq_true.mp hforce_bot 26277895 (by decide)) _ hmem)
      rw [h2p1] at hk3
      let G' : Grid := fun q => G (D4.apply .flipY q)
      have hheal_G' : Is2StepSelfHealing G' := is2StepSelfHealing_d4 hheal_G .flipY
      have hg1_G' : step G' (-1, -2) = true ∧ step G' (0, -2) = true ∧ step G' (1, -2) = true := by
        have ht : ∀ x : Int, step G' (x, -2) = step G (x, 2) := fun x => by
          change step (fun q => G (D4.apply .flipY q)) (x, -2) = step G (x, 2)
          rw [D4.step_d4_equivariant]; rfl
        rw [ht (-1), ht 0, ht 1]; exact hsum_eq3_all _ _ _ hk3
      apply kill_half_top (r2 := 25) (r1 := 1) (r0 := 30) hheal_G' (by omega) (by omega) (by omega) ?_ ?_ hg1_G' hhalfB
      · intro x h1 h2
        have hc := List.all_eq_true.mp hrows_bot (x + 2).toNat (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := hmatch (20 + (x + 2).toNat) (by omega)
        have h1' := hmatch (15 + (x + 2).toNat) (by omega)
        have h2' := hmatch (10 + (x + 2).toNat) (by omega)
        have hc0 : coord5 (20 + (x + 2).toNat) = (x, 2) := by unfold coord5; apply Prod.ext <;> omega
        have hc1 : coord5 (15 + (x + 2).toNat) = (x, 1) := by unfold coord5; apply Prod.ext <;> omega
        have hc2 : coord5 (10 + (x + 2).toNat) = (x, 0) := by unfold coord5; apply Prod.ext <;> omega
        rw [hc0] at h0; rw [hc1] at h1'; rw [hc2] at h2'
        exact ⟨h0.trans hc.1.1.2, h1'.trans hc.1.2, h2'.trans hc.2⟩
      · have h0 := hmatch 22 (by omega); exact h0

/-- **主定理 2（无非空 2 步 1-比特自修复静物，周期或非周期皆然）**。 -/
theorem no_nonempty_2step_1bit_selfHealing_stillLife (g : Grid)
    (hsl : step g = g)
    (hheal : ∀ e : Coord, evolve (flipCell g e) 2 = g) :
    ∀ p : Coord, g p = false := by
  have hev2 : evolve g 2 = g := by
    change step (step g) = g; rw [hsl, hsl]
  have h0 := no_2step_1bit_selfHealing_any_grid g (fun e => by rw [hheal e, hev2])
  intro p; rw [← hev2]; exact h0 p

/-- **主定理 3（无非空时间周期 2 步 1-比特自修复格局，空间可完全非周期）**。 -/
theorem no_nonempty_2step_1bit_selfHealing_periodic (g : Grid) (P : Nat)
    (hP : P ≥ 1) (hper : evolve g P = g)
    (hheal : ∀ e : Coord, evolve (flipCell g e) 2 = evolve g 2) :
    ∀ p : Coord, g p = false := by
  have h2 := no_2step_1bit_selfHealing_any_grid g hheal
  have h2_eq : evolve g 2 = fun _ => false := funext h2
  have hmul : ∀ k : Nat, evolve g (k * P) = g := by
    intro k; induction k with
    | zero => simp [evolve]
    | succ m ih =>
      have hsp : (m + 1) * P = m * P + P := by rw [Nat.succ_mul]
      rw [hsp, evolve_add, ih, hper]
  have hge2 : 2 * P ≥ 2 := by omega
  have hsp : 2 * P = 2 + (2 * P - 2) := by omega
  intro p
  rw [← hmul 2, hsp, evolve_add, h2_eq]
  exact evolve_empty (2 * P - 2) p

/-! ### `T_heal = 3` 单点锐利相变见证（全部 49 个 `[-3, 3]²` 单点翻转均保持 `(0, 0)` 在 `t = 3` 存活！） -/

/-- `T_heal = 3` 49-翻转原点自修复见证的 `7×7` 位板行（`y = -3..3`，位 `0..6` 对应 `x = -3..3`）。 -/
def t3WitnessRows : List Nat := [117, 11, 1, 30, 66, 90, 39]

/-- `T_heal = 3` 49-翻转原点自修复见证格局。 -/
def t3WitnessGrid : Grid :=
  fun p =>
    if -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 then
      t2BitK (t3WitnessRows.getD (p.2 + 3).toNat 0) (p.1 + 3).toNat
    else false

private def t3G0 (ex ey x y : Int) : Bool :=
  let base :=
    if -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 then
      t2BitK (t3WitnessRows.getD (y + 3).toNat 0) (x + 3).toNat
    else false
  if x == ex && y == ey then !base else base

private def t3G1 (ex ey x y : Int) : Bool :=
  let n :=
    boolToNat (t3G0 ex ey (x - 1) (y - 1)) + boolToNat (t3G0 ex ey (x - 1) y) + boolToNat (t3G0 ex ey (x - 1) (y + 1)) +
    boolToNat (t3G0 ex ey x (y - 1)) +                                          boolToNat (t3G0 ex ey x (y + 1)) +
    boolToNat (t3G0 ex ey (x + 1) (y - 1)) + boolToNat (t3G0 ex ey (x + 1) y) + boolToNat (t3G0 ex ey (x + 1) (y + 1))
  lifeRule (t3G0 ex ey x y) n

private def t3G2 (ex ey x y : Int) : Bool :=
  let n :=
    boolToNat (t3G1 ex ey (x - 1) (y - 1)) + boolToNat (t3G1 ex ey (x - 1) y) + boolToNat (t3G1 ex ey (x - 1) (y + 1)) +
    boolToNat (t3G1 ex ey x (y - 1)) +                                          boolToNat (t3G1 ex ey x (y + 1)) +
    boolToNat (t3G1 ex ey (x + 1) (y - 1)) + boolToNat (t3G1 ex ey (x + 1) y) + boolToNat (t3G1 ex ey (x + 1) (y + 1))
  lifeRule (t3G1 ex ey x y) n

private def t3EvalAt0 (ex ey : Int) : Bool :=
  let n3 :=
    boolToNat (t3G2 ex ey (-1) (-1)) + boolToNat (t3G2 ex ey (-1) 0) + boolToNat (t3G2 ex ey (-1) 1) +
    boolToNat (t3G2 ex ey 0 (-1)) +                                    boolToNat (t3G2 ex ey 0 1) +
    boolToNat (t3G2 ex ey 1 (-1)) + boolToNat (t3G2 ex ey 1 0) + boolToNat (t3G2 ex ey 1 1)
  lifeRule (t3G2 ex ey 0 0) n3

private theorem t3Witness_all49_ok :
    t3EvalAt0 99 99 &&
    ([-3, -2, -1, 0, 1, 2, 3] : List Int).all (fun ex =>
      ([-3, -2, -1, 0, 1, 2, 3] : List Int).all fun ey => t3EvalAt0 ex ey) = true := rfl

private theorem t3EvalAt0_eq (ex ey : Int) :
    evolve (flipCell t3WitnessGrid (ex, ey)) 3 (0, 0) = t3EvalAt0 ex ey := by
  have hg0 : ∀ x y : Int, flipCell t3WitnessGrid (ex, ey) (x, y) = t3G0 ex ey x y := by
    intro x y
    unfold flipCell t3WitnessGrid t3G0; dsimp only
    by_cases h : (x, y) = (ex, ey)
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
      simp only [↓reduceIte, h1, h2, beq_self_eq_true, Bool.and_self]
    · have hne : (x == ex && y == ey) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact (Classical.em (x = ex)).elim (fun hx => Or.inr fun hy => h (Prod.ext hx hy)) Or.inl
      simp only [h, ↓reduceIte, hne, Bool.false_eq_true]
  have hg1 : ∀ x y : Int, step (flipCell t3WitnessGrid (ex, ey)) (x, y) = t3G1 ex ey x y := by
    intro x y
    change lifeRule (flipCell t3WitnessGrid (ex, ey) (x, y)) (liveNeighbors (flipCell t3WitnessGrid (ex, ey)) (x, y)) = t3G1 ex ey x y
    unfold liveNeighbors t3G1; simp only [coordAdd, Int.add_zero]
    have hx : x + -1 = x - 1 := by omega
    have hy : y + -1 = y - 1 := by omega
    rw [hx, hy, hg0, hg0, hg0, hg0, hg0, hg0, hg0, hg0, hg0]
  have hg2 : ∀ x y : Int, step (step (flipCell t3WitnessGrid (ex, ey))) (x, y) = t3G2 ex ey x y := by
    intro x y
    change lifeRule (step (flipCell t3WitnessGrid (ex, ey)) (x, y)) (liveNeighbors (step (flipCell t3WitnessGrid (ex, ey))) (x, y)) = t3G2 ex ey x y
    unfold liveNeighbors t3G2; simp only [coordAdd, Int.add_zero]
    have hx : x + -1 = x - 1 := by omega
    have hy : y + -1 = y - 1 := by omega
    rw [hx, hy, hg1, hg1, hg1, hg1, hg1, hg1, hg1, hg1, hg1]
  change lifeRule (step (step (flipCell t3WitnessGrid (ex, ey))) (0, 0))
    (liveNeighbors (step (step (flipCell t3WitnessGrid (ex, ey)))) (0, 0)) = t3EvalAt0 ex ey
  unfold liveNeighbors t3EvalAt0; simp only [coordAdd, Int.zero_add, Int.add_zero]
  rw [hg2, hg2, hg2, hg2, hg2, hg2, hg2, hg2, hg2]

/-- **主定理 4（`T_heal = 3` 单点 49-翻转相变锐利性见证）**：
    存在显式 `7×7` 格局 `t3WitnessGrid`，在 `t = 3` 时 `(0, 0)` 为活，
    且对其光锥 `[-3, 3]²` 内全部 49 个单点翻转（乃至全平面 `ℤ²` 一切单点翻转 `e`！）
    均满足 `evolve (flipCell t3WitnessGrid e) 3 (0, 0) = true`！ -/
theorem t3_49flip_origin_witness_exists :
    evolve t3WitnessGrid 3 (0, 0) = true ∧
    ∀ e : Coord, evolve (flipCell t3WitnessGrid e) 3 (0, 0) = true := by
  rcases Bool.and_eq_true _ _ |>.mp t3Witness_all49_ok with ⟨h0, h49⟩
  have hbase : evolve t3WitnessGrid 3 (0, 0) = true := by
    have heq : evolve t3WitnessGrid 3 (0, 0) = evolve (flipCell t3WitnessGrid (99, 99)) 3 (0, 0) := by
      apply evolve_local_agree
      intro ⟨dx, dy⟩ ⟨h1, h2, h3, h4⟩
      simp only [flipCell, coordAdd]
      have hne : (0 + dx, 0 + dy) ≠ (99, 99) := by intro h; have := congrArg Prod.fst h; dsimp at this; omega
      simp only [hne, ↓reduceIte]
    rw [heq, t3EvalAt0_eq 99 99]; exact h0
  refine ⟨hbase, fun ⟨ex, ey⟩ => ?_⟩
  by_cases hin : -3 ≤ ex ∧ ex ≤ 3 ∧ -3 ≤ ey ∧ ey ≤ 3
  · rw [t3EvalAt0_eq ex ey]
    have hx : ex ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int) := by
      have : ex = -3 ∨ ex = -2 ∨ ex = -1 ∨ ex = 0 ∨ ex = 1 ∨ ex = 2 ∨ ex = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : ey ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int) := by
      have : ey = -3 ∨ ey = -2 ∨ ey = -1 ∨ ey = 0 ∨ ey = 1 ∨ ey = 2 ∨ ey = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact List.all_eq_true.mp (List.all_eq_true.mp h49 ex hx) ey hy
  · have heq : evolve (flipCell t3WitnessGrid (ex, ey)) 3 (0, 0) = evolve t3WitnessGrid 3 (0, 0) := by
      apply evolve_local_agree
      intro ⟨dx, dy⟩ ⟨h1, h2, h3, h4⟩
      simp only [flipCell, coordAdd]
      have hne : (0 + dx, 0 + dy) ≠ (ex, ey) := by
        intro h; have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp at hx hy; omega
      simp only [hne, ↓reduceIte]
    rw [heq]; exact hbase

end IceNineLife
