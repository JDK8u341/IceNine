/-
  FiniteCornerAndStripeHealing.lean

  标准康威生命游戏（B3/S23）中关于有限角点自修复阻碍、1D 非周期条纹相变、
  偶中心 `D₄` 3 步自修复阻碍、`7×7 → 5×5` 1 步方盒收缩上限与 `T = 3` 双格全局纠错见证的
  纯 Lean 4 核心库严格形式化证明（零占位、零自定义公理、纯内核验证）：

  核心成果一览：
  1. **任意 `T ≥ 3` 锐利半平面 1 步免疫解析定理**（零搜索纯解析证明）：
     `halfplane_1step_immune_Tstep_live_stripe`：
     对任意 `T ≥ 3`，显式非周期竖直条纹 `stripeWitness T (x, y) := (x = -(T-1) ∨ x ≥ -(T-3))`
     满足 `evolve (stripeWitness T) T (0, 0) = true`，且对**整个右半平面** `ex ≥ -(T - 2)` 内
     任意二维单点翻转 `(ex, ey)` 均有 `step (flipCell (stripeWitness T) (ex, ey)) = step (stripeWitness T)`！
  2. **1 步方盒收缩精确阈值 `N_max = 6`（纯初等证明）**：
     `no_7x7_to_5x5_T1_any_exterior`：
     显式 4 细胞构型 `{(0, 1), (0, 4), (0, 5), (0, 6)} ⊆ [0, 6]²` 无法被任何外部格局在 1 步内清空左边界。
  3. **无周期一般 1 步角点存活自修复不可能定理（纯初等证明）**：
     `no_corner_1step_heal_if_survives`：
     对任意格局 `g : Grid`（零周期性假设！），若 `g` 与 `step g` 在左上角外区全死且 `(0, 0)` 存活，
     则全部 3 个角邻单点翻转 `(-1, -1), (0, -1), (-1, 0)` 均无法在 1 步内修复！
  4. **1D 非周期竖直条纹 `T = 3, R = 2` 穷举不可能定理（纯内核 `2^11 = 2,048` 校验）**：
     `no_3step_1bit_selfHealing_1D_stripe`。
  5. **维度无关（任意尺寸！）有限静物 `T ≤ 5`、有限 `p2` 振荡器 `T ≤ 4` 与无周期持久角 `T = 2` 角点阻碍定理**：
     - `no_finite_stillLife_corner_heal_le5` / `no_nonempty_finite_stillLife_corner_heal_le5`；
     - `no_finite_p2_corner_heal_le4` / `no_nonempty_finite_p2_corner_heal_le4`；
     - `no_persistent_corner_pair_heal_2`。
  6. **非平凡偶中心 `D₄` 对称 `T = 3, R = 2` 不可能定理 + 全局 `|Q| = 2` 2D 纠错门锐利见证**：
     - `no_3step_evenD4_R2_selfHealing` 与非平凡性见证 `evenD4_live_g3_nontrivial`；
     - `t3_2cell_global_witness_exists`（显式 28 细胞 `9×9` 格局，对全平面 `ℤ²` 一切单点翻转保持 `(0,0)=1, (1,0)=0`！）。
-/

import IceNineLife.GameOfLife
import IceNineLife.SelfHealingObstructions
import IceNineLife.FiniteCornerCert
import IceNineLife.SwarBitboard
import IceNineLife.SwarTriBitboard
import IceNineLife.FiniteCornerEngine
import IceNineLife.FiniteCornerCheckA
import IceNineLife.FiniteCornerCheckB
import IceNineLife.FiniteCornerCheckC
import IceNineLife.FiniteCornerCheckD

namespace IceNineLife

/-! ### 公共位运算与光锥局部一致辅助引理 -/

private abbrev bitK := fcBitK
private abbrev setBit := fcSetBit

private theorem bitK_eq_div_mod (n i : Nat) : bitK n i = ((n / 2 ^ i) % 2 == 1) := by
  unfold bitK fcBitK Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have : k = 0 := by omega
    subst this; rfl

private theorem bitK_zero (i : Nat) : bitK 0 i = false :=
  Nat.zero_testBit i

private theorem bitK_div2 (n i : Nat) : bitK (n / 2) i = bitK n (i + 1) := by
  rw [bitK_eq_div_mod, bitK_eq_div_mod]
  simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem bitK_pow2 (v i : Nat) : bitK (2 ^ v) i = decide (i = v) := by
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
    ∀ (i a b : Nat), (∀ k : Nat, ¬(bitK a k = true ∧ bitK b k = true)) →
      bitK (a + b) i = (bitK a i || bitK b i)
  | 0, a, b, h => by
    have h0 := h 0
    rw [bitK_eq_div_mod, bitK_eq_div_mod] at h0
    rw [bitK_eq_div_mod, bitK_eq_div_mod, bitK_eq_div_mod]
    simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at h0 ⊢
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · exact False.elim (h0 ⟨ha, hb⟩)
  | i + 1, a, b, h => by
    have h0 := h 0
    rw [bitK_eq_div_mod, bitK_eq_div_mod] at h0
    simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at h0
    have hcarry : a % 2 + b % 2 < 2 := by omega
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [← bitK_div2, hdiv, ← bitK_div2 a i, ← bitK_div2 b i]
    exact bitK_add_disjoint i (a / 2) (b / 2) fun k ⟨ha, hb⟩ => by
      rw [bitK_div2] at ha hb; exact h (k + 1) ⟨ha, hb⟩

private theorem bitK_add_pow {n v : Nat} (hv : bitK n v = false) (i : Nat) :
    bitK (n + 2 ^ v) i = if i = v then true else bitK n i := by
  have hdisj : ∀ k : Nat, ¬(bitK n k = true ∧ bitK (2 ^ v) k = true) := by
    intro k ⟨h1, h2⟩
    rw [bitK_pow2, decide_eq_true_eq] at h2
    subst h2; rw [hv] at h1; cases h1
  rw [bitK_add_disjoint i n (2 ^ v) hdisj, bitK_pow2]
  by_cases h : i = v
  · subst h; simp
  · simp [h]

private theorem bitK_setBit (n i j : Nat) :
    bitK (setBit n i) j = if j = i then true else bitK n j := by
  unfold bitK setBit fcBitK fcSetBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : j = i
  · subst h; simp
  · have h1 : (decide (j ≥ i) && Nat.testBit 1 (j - i)) = false := by
      by_cases hle : j ≥ i
      · have hpos : j - i ≠ 0 := by omega
        have h10 : Nat.testBit 1 (j - i) = false := by
          cases hd : j - i with
          | zero => exact False.elim (hpos hd)
          | succ k =>
            have hpow : 2 ^ (k + 1) ≥ 2 := by
              have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (k + 1))]; rfl
        simp [hle, h10]
      · simp [hle]
    simp [h, h1]

private theorem step_local_agree' {g₁ g₂ : Grid} {p : Coord}
    (h : ∀ d : Coord, (-1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1) →
      g₁ (coordAdd p d) = g₂ (coordAdd p d)) :
    step g₁ p = step g₂ p := by
  have h0 : g₁ p = g₂ p := by
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    simpa [coordAdd] using this
  unfold step liveNeighbors
  rw [h0,
      h (-1, -1) ⟨by omega, by omega, by omega, by omega⟩,
      h (-1, 0)  ⟨by omega, by omega, by omega, by omega⟩,
      h (-1, 1)  ⟨by omega, by omega, by omega, by omega⟩,
      h (0, -1)  ⟨by omega, by omega, by omega, by omega⟩,
      h (0, 1)   ⟨by omega, by omega, by omega, by omega⟩,
      h (1, -1)  ⟨by omega, by omega, by omega, by omega⟩,
      h (1, 0)   ⟨by omega, by omega, by omega, by omega⟩,
      h (1, 1)   ⟨by omega, by omega, by omega, by omega⟩]

private theorem evolve_local_agree' :
    ∀ (t : Nat) {g₁ g₂ : Grid} {p : Coord},
      (∀ d : Coord, (-(t : Int) ≤ d.1 ∧ d.1 ≤ (t : Int) ∧ -(t : Int) ≤ d.2 ∧ d.2 ≤ (t : Int)) →
        g₁ (coordAdd p d) = g₂ (coordAdd p d)) →
      evolve g₁ t p = evolve g₂ t p
  | 0, g₁, g₂, p, h => by
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    simpa [evolve, coordAdd] using this
  | t + 1, g₁, g₂, p, h => by
    change step (evolve g₁ t) p = step (evolve g₂ t) p
    apply step_local_agree'
    intro ⟨dx, dy⟩ ⟨hx1, hx2, hy1, hy2⟩
    apply evolve_local_agree' t
    intro ⟨ex, ey⟩ ⟨h1, h2, h3, h4⟩
    have hc : coordAdd (coordAdd p (dx, dy)) (ex, ey) = coordAdd p (dx + ex, dy + ey) := by
      rcases p with ⟨px, py⟩; simp only [coordAdd]; apply Prod.ext <;> omega
    rw [hc]
    exact h (dx + ex, dy + ey) ⟨by omega, by omega, by omega, by omega⟩

private theorem evolve_add' (g : Grid) (a b : Nat) :
    evolve g (a + b) = evolve (evolve g a) b := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change step (evolve g (a + m)) = step (evolve (evolve g a) m)
    rw [ih]

private theorem liveNeighbors_flip_self_c (g : Grid) (p : Coord) :
    liveNeighbors (flipCell g p) p = liveNeighbors g p := by
  rcases p with ⟨x, y⟩
  have hne : ∀ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) →
      flipCell g (x, y) (coordAdd (x, y) (dx, dy)) = g (coordAdd (x, y) (dx, dy)) := by
    intro dx dy h
    have hneq : coordAdd (x, y) (dx, dy) ≠ (x, y) := by
      intro heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [coordAdd] at h1 h2; rcases h with h | h <;> omega
    simp only [flipCell, hneq, ↓reduceIte]
  unfold liveNeighbors
  rw [hne (-1) (-1) (Or.inl (by omega)), hne (-1) 0 (Or.inl (by omega)), hne (-1) 1 (Or.inl (by omega)),
      hne 0 (-1) (Or.inr (by omega)), hne 0 1 (Or.inr (by omega)),
      hne 1 (-1) (Or.inl (by omega)), hne 1 0 (Or.inl (by omega)), hne 1 1 (Or.inl (by omega))]

/-! ### 第一部分：三条纯解析初等定理（零搜索！） -/

/-- 对任意 `T ≥ 3` 构造的非周期竖直条纹格局：`x = -(T - 1)` 为孤立活列，`x ≥ -(T - 3)` 为实心活半平面。 -/
def stripeWitness (T : Nat) : Grid :=
  fun p => decide (p.1 = -((T : Int) - 1) ∨ p.1 ≥ -((T : Int) - 3))

private def RightFront (g : Grid) (a : Int) : Prop :=
  (∀ y : Int, g (a, y) = true) ∧ (∀ x y : Int, x > a → g (x, y) = false)

private theorem rightFront_step {g : Grid} {a : Int} (hf : RightFront g a) :
    RightFront (step g) (a + 1) := by
  rcases hf with ⟨ha, hgt⟩
  constructor
  · intro y
    unfold step liveNeighbors coordAdd
    have h0 : g (a + 1, y) = false := hgt (a + 1) y (by omega)
    have h1 : g (a + 1 + -1, y + -1) = true := by rw [show a + 1 + -1 = a by omega]; exact ha _
    have h2 : g (a + 1 + -1, y + 0) = true := by rw [show a + 1 + -1 = a by omega]; exact ha _
    have h3 : g (a + 1 + -1, y + 1) = true := by rw [show a + 1 + -1 = a by omega]; exact ha _
    have h4 : g (a + 1 + 0, y + -1) = false := hgt _ _ (by omega)
    have h5 : g (a + 1 + 0, y + 1) = false := hgt _ _ (by omega)
    have h6 : g (a + 1 + 1, y + -1) = false := hgt _ _ (by omega)
    have h7 : g (a + 1 + 1, y + 0) = false := hgt _ _ (by omega)
    have h8 : g (a + 1 + 1, y + 1) = false := hgt _ _ (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl
  · intro x y hx
    unfold step liveNeighbors coordAdd
    have h0 : g (x, y) = false := hgt _ _ (by omega)
    have h1 : g (x + -1, y + -1) = false := hgt _ _ (by omega)
    have h2 : g (x + -1, y + 0) = false := hgt _ _ (by omega)
    have h3 : g (x + -1, y + 1) = false := hgt _ _ (by omega)
    have h4 : g (x + 0, y + -1) = false := hgt _ _ (by omega)
    have h5 : g (x + 0, y + 1) = false := hgt _ _ (by omega)
    have h6 : g (x + 1, y + -1) = false := hgt _ _ (by omega)
    have h7 : g (x + 1, y + 0) = false := hgt _ _ (by omega)
    have h8 : g (x + 1, y + 1) = false := hgt _ _ (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl

private theorem rightFront_evolve {g : Grid} {a : Int} (hf : RightFront g a) :
    ∀ k : Nat, RightFront (evolve g k) (a + (k : Int))
  | 0 => by simpa [evolve] using hf
  | k + 1 => by
    have ih := rightFront_step (rightFront_evolve hf k)
    rwa [show a + (k : Int) + 1 = a + ((k + 1 : Nat) : Int) by omega] at ih

/-- **主定理 1（任意 `T ≥ 3` 的半平面 1 步免疫解析定理 — 证明翻转半径 `R ≥ T - 1` 对一切 `T ≥ 3` 锐利！）**：
    对每个 `T ≥ 3`，非周期竖直条纹格局 `stripeWitness T` 满足：
    1. `evolve (stripeWitness T) T (0, 0) = true`；
    2. 对整个右半平面 `ex ≥ -(T - 2)` 中的**一切**单点翻转 `e = (ex, ey)`，
       1 步演化已与原演化在全平面 `ℤ²` 上全同：`step (flipCell (stripeWitness T) (ex, ey)) = step (stripeWitness T)`。 -/
theorem halfplane_1step_immune_Tstep_live_stripe (T : Nat) (hT : T ≥ 3) :
    evolve (stripeWitness T) T (0, 0) = true ∧
    ∀ (ex ey : Int), ex ≥ -((T : Int) - 2) →
      step (flipCell (stripeWitness T) (ex, ey)) = step (stripeWitness T) := by
  let c : Int := -((T : Int) - 1)
  have hval : ∀ x y : Int, stripeWitness T (x, y) = decide (x = c ∨ x ≥ c + 2) := fun x y => by
    unfold stripeWitness; dsimp only [c]
    by_cases h1 : x = -((T : Int) - 1)
    · simp [h1]
    · by_cases h2 : x ≥ -((T : Int) - 3)
      · have h2' : x ≥ -((T : Int) - 1) + 2 := by omega
        simp [h1, h2, h2']
      · have h2' : ¬ x ≥ -((T : Int) - 1) + 2 := by omega
        simp [h1, h2, h2']
  have hfront1 : RightFront (step (stripeWitness T)) c := by
    constructor
    · intro y
      unfold step liveNeighbors coordAdd
      rw [hval, hval, hval, hval, hval, hval, hval, hval, hval]
      have h0 : decide (c = c ∨ c ≥ c + 2) = true := by simp
      have hm : decide (c + -1 = c ∨ c + -1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
      have h0' : decide (c + 0 = c ∨ c + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
      have hp : decide (c + 1 = c ∨ c + 1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [h0, hm, h0', hp]; rfl
    · intro x y hx
      unfold step liveNeighbors coordAdd
      rw [hval, hval, hval, hval, hval, hval, hval, hval, hval]
      by_cases hx1 : x = c + 1
      · subst hx1
        have ha : decide (c + 1 = c ∨ c + 1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
        have hb : decide (c + 1 + -1 = c ∨ c + 1 + -1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
        have hc' : decide (c + 1 + 0 = c ∨ c + 1 + 0 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
        have hd : decide (c + 1 + 1 = c ∨ c + 1 + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
        rw [ha, hb, hc', hd]; rfl
      · by_cases hx2 : x = c + 2
        · subst hx2
          have ha : decide (c + 2 = c ∨ c + 2 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hb : decide (c + 2 + -1 = c ∨ c + 2 + -1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
          have hc' : decide (c + 2 + 0 = c ∨ c + 2 + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hd : decide (c + 2 + 1 = c ∨ c + 2 + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          rw [ha, hb, hc', hd]; rfl
        · have ha : decide (x = c ∨ x ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hb : decide (x + -1 = c ∨ x + -1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hc' : decide (x + 0 = c ∨ x + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hd : decide (x + 1 = c ∨ x + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          rw [ha, hb, hc', hd]; rfl
  constructor
  · have hev : evolve (stripeWitness T) T (0, 0) = evolve (step (stripeWitness T)) (T - 1) (0, 0) := by
      have hsp : T = 1 + (T - 1) := by omega
      have h1 := congrFun (evolve_add' (stripeWitness T) 1 (T - 1)) (0, 0)
      rw [← hsp] at h1; exact h1
    rw [hev]
    have hf := rightFront_evolve hfront1 (T - 1)
    have h0 : c + ((T - 1 : Nat) : Int) = 0 := by dsimp [c]; omega
    rw [h0] at hf
    exact hf.1 0
  · intro ex ey hex
    funext ⟨px, py⟩
    have hex' : ex ≥ c + 1 := by dsimp [c]; omega
    by_cases hfar : px < ex - 1 ∨ px > ex + 1 ∨ py < ey - 1 ∨ py > ey + 1
    · apply step_local_agree'
      intro ⟨dx, dy⟩ ⟨h1, h2, h3, h4⟩
      have hne : coordAdd (px, py) (dx, dy) ≠ (ex, ey) := by
        intro heq; simp only [coordAdd, Prod.mk.injEq] at heq; omega
      simp only [flipCell, hne, ↓reduceIte]
    · have hpx_ge : px ≥ c := by omega
      have hge4_false : ∀ (b : Bool) (n : Nat), n ≥ 4 → lifeRule b n = false := by
        intro b n hn
        cases n with
        | zero => omega
        | succ n1 => cases n1 with
          | zero => omega
          | succ n2 => cases n2 with
            | zero => omega
            | succ n3 => cases n3 with
              | zero => omega
              | succ _ => cases b <;> rfl
      have hfl_diff : ∀ (g : Grid) (q p : Coord),
          liveNeighbors g p ≤ liveNeighbors (flipCell g q) p + 1 ∧
          liveNeighbors (flipCell g q) p ≤ liveNeighbors g p + 1 := by
        intro g q p
        have hcell : ∀ δ : Coord,
            boolToNat (g (coordAdd p δ)) ≤ boolToNat (flipCell g q (coordAdd p δ)) +
              (if coordAdd p δ = q then 1 else 0) ∧
            boolToNat (flipCell g q (coordAdd p δ)) ≤ boolToNat (g (coordAdd p δ)) +
              (if coordAdd p δ = q then 1 else 0) := by
          intro δ; unfold flipCell
          by_cases hq : coordAdd p δ = q
          · simp only [hq, ↓reduceIte]; cases g q <;> simp [boolToNat]
          · simp only [hq, ↓reduceIte]; omega
        have hsum1 :
            (if coordAdd p (-1, -1) = q then 1 else 0) + (if coordAdd p (-1, 0) = q then 1 else 0) +
            (if coordAdd p (-1, 1) = q then 1 else 0) + (if coordAdd p (0, -1) = q then 1 else 0) +
            (if coordAdd p (0, 1) = q then 1 else 0) + (if coordAdd p (1, -1) = q then 1 else 0) +
            (if coordAdd p (1, 0) = q then 1 else 0) + (if coordAdd p (1, 1) = q then 1 else 0) ≤ 1 := by
          have hne : ∀ a b c' d' : Int, (a ≠ c' ∨ b ≠ d') → coordAdd p (a, b) ≠ coordAdd p (c', d') := by
            intro a b c' d' h heq; rcases p with ⟨x, y⟩; simp only [coordAdd, Prod.mk.injEq] at heq; omega
          have hz : ∀ a b c' d' : Int, (a ≠ c' ∨ b ≠ d') → coordAdd p (c', d') = q →
              (if coordAdd p (a, b) = q then (1 : Nat) else 0) = 0 := by
            intro a b c' d' h hq; rw [← hq]; simp [hne a b c' d' h]
          by_cases c1 : coordAdd p (-1, -1) = q
          · rw [hz (-1) 0 (-1) (-1) (Or.inr (by omega)) c1, hz (-1) 1 (-1) (-1) (Or.inr (by omega)) c1,
                hz 0 (-1) (-1) (-1) (Or.inl (by omega)) c1, hz 0 1 (-1) (-1) (Or.inl (by omega)) c1,
                hz 1 (-1) (-1) (-1) (Or.inl (by omega)) c1, hz 1 0 (-1) (-1) (Or.inl (by omega)) c1,
                hz 1 1 (-1) (-1) (Or.inl (by omega)) c1]; simp only [c1, ↓reduceIte]; omega
          · by_cases c2 : coordAdd p (-1, 0) = q
            · rw [hz (-1) 1 (-1) 0 (Or.inr (by omega)) c2, hz 0 (-1) (-1) 0 (Or.inl (by omega)) c2,
                  hz 0 1 (-1) 0 (Or.inl (by omega)) c2, hz 1 (-1) (-1) 0 (Or.inl (by omega)) c2,
                  hz 1 0 (-1) 0 (Or.inl (by omega)) c2, hz 1 1 (-1) 0 (Or.inl (by omega)) c2]
              simp only [c1, c2, ↓reduceIte]; omega
            · by_cases c3 : coordAdd p (-1, 1) = q
              · rw [hz 0 (-1) (-1) 1 (Or.inl (by omega)) c3, hz 0 1 (-1) 1 (Or.inl (by omega)) c3,
                    hz 1 (-1) (-1) 1 (Or.inl (by omega)) c3, hz 1 0 (-1) 1 (Or.inl (by omega)) c3,
                    hz 1 1 (-1) 1 (Or.inl (by omega)) c3]; simp only [c1, c2, c3, ↓reduceIte]; omega
              · by_cases c4 : coordAdd p (0, -1) = q
                · rw [hz 0 1 0 (-1) (Or.inr (by omega)) c4, hz 1 (-1) 0 (-1) (Or.inl (by omega)) c4,
                      hz 1 0 0 (-1) (Or.inl (by omega)) c4, hz 1 1 0 (-1) (Or.inl (by omega)) c4]
                  simp only [c1, c2, c3, c4, ↓reduceIte]; omega
                · by_cases c5 : coordAdd p (0, 1) = q
                  · rw [hz 1 (-1) 0 1 (Or.inl (by omega)) c5, hz 1 0 0 1 (Or.inl (by omega)) c5,
                        hz 1 1 0 1 (Or.inl (by omega)) c5]; simp only [c1, c2, c3, c4, c5, ↓reduceIte]; omega
                  · by_cases c6 : coordAdd p (1, -1) = q
                    · rw [hz 1 0 1 (-1) (Or.inr (by omega)) c6, hz 1 1 1 (-1) (Or.inr (by omega)) c6]
                      simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]; omega
                    · by_cases c7 : coordAdd p (1, 0) = q
                      · rw [hz 1 1 1 0 (Or.inr (by omega)) c7]
                        simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; omega
                      · simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; split <;> omega
        unfold liveNeighbors
        have a1 := hcell (-1, -1); have a2 := hcell (-1, 0); have a3 := hcell (-1, 1)
        have a4 := hcell (0, -1);  have a5 := hcell (0, 1);  have a6 := hcell (1, -1)
        have a7 := hcell (1, 0);   have a8 := hcell (1, 1)
        omega
      by_cases hpc : px = c
      · subst hpc
        have hst_orig : step (stripeWitness T) (c, py) = true := hfront1.1 py
        rw [hst_orig]
        have hne_pe : (c, py) ≠ (ex, ey) := by intro heq; simp only [Prod.mk.injEq] at heq; omega
        have hln_orig : liveNeighbors (stripeWitness T) (c, py) = 2 := by
          unfold liveNeighbors coordAdd; rw [hval, hval, hval, hval, hval, hval, hval, hval]
          have hm : decide (c + -1 = c ∨ c + -1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
          have h0 : decide (c + 0 = c ∨ c + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
          have hp : decide (c + 1 = c ∨ c + 1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
          rw [hm, h0, hp]; rfl
        have hln_ge2 : liveNeighbors (flipCell (stripeWitness T) (ex, ey)) (c, py) ≥ 2 := by
          unfold liveNeighbors coordAdd
          have hne0 : (c + 0, py + -1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
          have hne1 : (c + 0, py + 1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
          have ha : flipCell (stripeWitness T) (ex, ey) (c + 0, py + -1) = true := by
            simp only [flipCell, hne0, ↓reduceIte]; rw [hval]; simp only [decide_eq_true_eq]; omega
          have hb : flipCell (stripeWitness T) (ex, ey) (c + 0, py + 1) = true := by
            simp only [flipCell, hne1, ↓reduceIte]; rw [hval]; simp only [decide_eq_true_eq]; omega
          rw [ha, hb]; simp only [boolToNat, ↓reduceIte]; omega
        have hln_le3 : liveNeighbors (flipCell (stripeWitness T) (ex, ey)) (c, py) ≤ 3 := by
          have := (hfl_diff (stripeWitness T) (ex, ey) (c, py)).2; omega
        have hc_live : flipCell (stripeWitness T) (ex, ey) (c, py) = true := by
          simp only [flipCell, hne_pe, ↓reduceIte]; rw [hval]; simp
        unfold step; rw [hc_live]
        have h23 : liveNeighbors (flipCell (stripeWitness T) (ex, ey)) (c, py) = 2 ∨
            liveNeighbors (flipCell (stripeWitness T) (ex, ey)) (c, py) = 3 := by omega
        rcases h23 with h | h <;> rw [h] <;> rfl
      · have hpx_gt : px > c := by omega
        have hst_orig : step (stripeWitness T) (px, py) = false := hfront1.2 px py hpx_gt
        rw [hst_orig]
        have hln_orig_ge5 : liveNeighbors (stripeWitness T) (px, py) ≥ 5 := by
          unfold liveNeighbors coordAdd; rw [hval, hval, hval, hval, hval, hval, hval, hval]
          by_cases hx1 : px = c + 1
          · subst hx1
            have hb : decide (c + 1 + -1 = c ∨ c + 1 + -1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
            have hc' : decide (c + 1 + 0 = c ∨ c + 1 + 0 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
            have hd : decide (c + 1 + 1 = c ∨ c + 1 + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
            rw [hb, hc', hd]; decide
          · by_cases hx2 : px = c + 2
            · subst hx2
              have hb : decide (c + 2 + -1 = c ∨ c + 2 + -1 ≥ c + 2) = false := by simp only [decide_eq_false_iff_not]; omega
              have hc' : decide (c + 2 + 0 = c ∨ c + 2 + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
              have hd : decide (c + 2 + 1 = c ∨ c + 2 + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
              rw [hb, hc', hd]; decide
            · have hb : decide (px + -1 = c ∨ px + -1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
              have hc' : decide (px + 0 = c ∨ px + 0 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
              have hd : decide (px + 1 = c ∨ px + 1 ≥ c + 2) = true := by simp only [decide_eq_true_eq]; omega
              rw [hb, hc', hd]; decide
        have hln_fl_ge4 : liveNeighbors (flipCell (stripeWitness T) (ex, ey)) (px, py) ≥ 4 := by
          have := (hfl_diff (stripeWitness T) (ex, ey) (px, py)).1; omega
        unfold step
        exact hge4_false _ _ hln_fl_ge4

/-- **主定理 2（`7×7 → 5×5` 1 步方盒收缩不可能定理 — 确立精确上限 `N_max = 6`）**：
    对 `7×7` 盒 `[0, 6]²` 内的显式 4 细胞构型 `P = {(0, 1), (0, 4), (0, 5), (0, 6)}`，
    对**任意**在 `[0, 6]²` 上与 `P` 一致的无穷平面格局 `g`（外部 `[0, 6]²` 之外任意布置！），
    不可能在 1 步后将左边 5 格 `(0, 1)..(0, 5)` 清空。 -/
theorem no_7x7_to_5x5_T1_any_exterior (g : Grid)
    (hmatch : ∀ x y : Int, 0 ≤ x → x ≤ 6 → 0 ≤ y → y ≤ 6 →
      g (x, y) = decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 4) ∨ (x = 0 ∧ y = 5) ∨ (x = 0 ∧ y = 6))) :
    ¬ (∀ y : Int, 1 ≤ y → y ≤ 5 → step g (0, y) = false) := by
  intro hdead
  have h1 := hdead 1 (by omega) (by omega)
  have h2 := hdead 2 (by omega) (by omega)
  have h3 := hdead 3 (by omega) (by omega)
  have h4 := hdead 4 (by omega) (by omega)
  have h5 := hdead 5 (by omega) (by omega)
  have g00 : g (0, 0) = false := by rw [hmatch 0 0 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g01 : g (0, 1) = true  := by rw [hmatch 0 1 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g02 : g (0, 2) = false := by rw [hmatch 0 2 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g03 : g (0, 3) = false := by rw [hmatch 0 3 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g04 : g (0, 4) = true  := by rw [hmatch 0 4 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g05 : g (0, 5) = true  := by rw [hmatch 0 5 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g06 : g (0, 6) = true  := by rw [hmatch 0 6 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g10 : g (1, 0) = false := by rw [hmatch 1 0 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g11 : g (1, 1) = false := by rw [hmatch 1 1 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g12 : g (1, 2) = false := by rw [hmatch 1 2 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g13 : g (1, 3) = false := by rw [hmatch 1 3 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g14 : g (1, 4) = false := by rw [hmatch 1 4 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g15 : g (1, 5) = false := by rw [hmatch 1 5 (by omega) (by omega) (by omega) (by omega)]; rfl
  have g16 : g (1, 6) = false := by rw [hmatch 1 6 (by omega) (by omega) (by omega) (by omega)]; rfl
  unfold step liveNeighbors coordAdd at h1 h2 h3 h4 h5
  simp only [Int.zero_add, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3 h4 h5
  rw [g00, g01, g02, g10, g11, g12] at h1
  rw [g01, g02, g03, g11, g12, g13] at h2
  rw [g02, g03, g04, g12, g13, g14] at h3
  rw [g03, g04, g05, g13, g14, g15] at h4
  rw [g04, g05, g06, g14, g15, g16] at h5
  cases h_0 : g (-1, 0) <;> cases h_1 : g (-1, 1) <;> cases h_2 : g (-1, 2) <;>
    cases h_3 : g (-1, 3) <;> cases h_4 : g (-1, 4) <;> cases h_5 : g (-1, 5) <;>
    cases h_6 : g (-1, 6) <;>
    simp [h_0, h_1, h_2, h_3, h_4, h_5, h_6, lifeRule, boolToNat] at h1 h2 h3 h4 h5

/-- **主定理 3（无周期一般 1 步角点存活自修复不可能定理）**：
    对标准 B3/S23 中**任意**格局 `g : Grid`（不作任何时间或空间周期性假设！），
    只要 `g` 与 `step g` 在左上角外区 `y < 0 ∨ (y = 0 ∧ x < 0)` 全死且 `(0, 0)` 在 `t = 0, 1` 均活，
    则全部三个角邻单点翻转 `(-1, -1), (0, -1), (-1, 0)` 均无法在 1 步内修复！ -/
theorem no_corner_1step_heal_if_survives (g : Grid)
    (hdead0 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false)
    (hdead1 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → step g (x, y) = false)
    (h00 : g (0, 0) = true) (h10 : step g (0, 0) = true) :
    step (flipCell g (-1, -1)) ≠ step g ∧
    step (flipCell g ( 0, -1)) ≠ step g ∧
    step (flipCell g (-1,  0)) ≠ step g := by
  have h00_nbrs :
      boolToNat (g (1, 0)) + boolToNat (g (-1, 1)) + boolToNat (g (0, 1)) + boolToNat (g (1, 1)) = 2 ∨
      boolToNat (g (1, 0)) + boolToNat (g (-1, 1)) + boolToNat (g (0, 1)) + boolToNat (g (1, 1)) = 3 := by
    have hs := h10
    unfold step liveNeighbors coordAdd at hs
    simp only [Int.zero_add, Int.add_zero] at hs
    rw [h00, hdead0 (-1) (-1) (Or.inl (by omega)), hdead0 (-1) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 0 (-1) (Or.inl (by omega)), hdead0 1 (-1) (Or.inl (by omega))] at hs
    simp [lifeRule, boolToNat] at hs
    simp only [boolToNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h_00 := congrFun heq (0, 0)
    have h_m10 := congrFun heq (-1, 0)
    have h_0m1 := congrFun heq (0, -1)
    have h_m20 := congrFun heq (-2, 0)
    rw [h10] at h_00
    rw [hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)] at h_m10
    rw [hdead1 0 (-1) (Or.inl (by omega))] at h_0m1
    rw [hdead1 (-2) 0 (Or.inr ⟨rfl, by omega⟩)] at h_m20
    have h1_m10 : step g (-1, 0) = false := hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)
    have h1_m20 : step g (-2, 0) = false := hdead1 (-2) 0 (Or.inr ⟨rfl, by omega⟩)
    unfold step liveNeighbors coordAdd at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    unfold flipCell at h_00 h_m10 h_0m1 h_m20
    simp only [Int.zero_add, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    simp only [h00,
        hdead0 (-3) (-1) (Or.inl (by omega)), hdead0 (-3) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 (-2) (-1) (Or.inl (by omega)), hdead0 (-2) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 (-1) (-2) (Or.inl (by omega)), hdead0 (-1) (-1) (Or.inl (by omega)),
        hdead0 (-1) 0 (Or.inr ⟨rfl, by omega⟩), hdead0 0 (-2) (Or.inl (by omega)),
        hdead0 0 (-1) (Or.inl (by omega)), hdead0 1 (-2) (Or.inl (by omega)),
        hdead0 1 (-1) (Or.inl (by omega))] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    cases a : g (1, 0) <;> cases b : g (-1, 1) <;> cases c : g (0, 1) <;>
    cases d : g (1, 1) <;> cases e : g (-2, 1) <;> cases f' : g (-3, 1) <;>
      (simp only [a, b, c, d, e, f'] at h00_nbrs h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20;
       simp [lifeRule, boolToNat] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20 h00_nbrs; try omega)
  · intro heq
    have h_00 := congrFun heq (0, 0)
    have h_m10 := congrFun heq (-1, 0)
    have h_0m1 := congrFun heq (0, -1)
    have h_10 := congrFun heq (1, 0)
    have h_1m1 := congrFun heq (1, -1)
    rw [h10] at h_00
    rw [hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)] at h_m10
    rw [hdead1 0 (-1) (Or.inl (by omega))] at h_0m1
    rw [hdead1 1 (-1) (Or.inl (by omega))] at h_1m1
    have h1_m10 : step g (-1, 0) = false := hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)
    unfold step liveNeighbors coordAdd at h_00 h_m10 h_0m1 h_10 h_1m1 h1_m10
    unfold flipCell at h_00 h_m10 h_0m1 h_10 h_1m1
    simp only [Int.zero_add, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at h_00 h_m10 h_0m1 h_10 h_1m1 h1_m10
    simp only [h00,
        hdead0 (-2) (-1) (Or.inl (by omega)), hdead0 (-2) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 (-1) (-2) (Or.inl (by omega)), hdead0 (-1) (-1) (Or.inl (by omega)),
        hdead0 (-1) 0 (Or.inr ⟨rfl, by omega⟩), hdead0 0 (-2) (Or.inl (by omega)),
        hdead0 0 (-1) (Or.inl (by omega)), hdead0 1 (-2) (Or.inl (by omega)),
        hdead0 1 (-1) (Or.inl (by omega)), hdead0 2 (-2) (Or.inl (by omega)),
        hdead0 2 (-1) (Or.inl (by omega))] at h_00 h_m10 h_0m1 h_10 h_1m1 h1_m10
    cases a : g (1, 0) <;> cases b : g (-1, 1) <;> cases c : g (0, 1) <;>
    cases d : g (1, 1) <;> cases e : g (-2, 1)
    all_goals
      simp only [a, b, c, d, e] at h00_nbrs h_00 h_m10 h_0m1 h_10 h_1m1 h1_m10
      simp [lifeRule, boolToNat] at h_00 h_m10 h_0m1 h1_m10 h00_nbrs
      try omega
    cases g20 : g (2, 0) <;> cases g21 : g (2, 1) <;>
      (simp only [g20, g21] at h_10 h_1m1; simp [lifeRule, boolToNat] at h_10 h_1m1)
  · intro heq
    have h_00 := congrFun heq (0, 0)
    have h_m10 := congrFun heq (-1, 0)
    have h_0m1 := congrFun heq (0, -1)
    have h_m20 := congrFun heq (-2, 0)
    rw [h10] at h_00
    rw [hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)] at h_m10
    rw [hdead1 0 (-1) (Or.inl (by omega))] at h_0m1
    rw [hdead1 (-2) 0 (Or.inr ⟨rfl, by omega⟩)] at h_m20
    have h1_m10 : step g (-1, 0) = false := hdead1 (-1) 0 (Or.inr ⟨rfl, by omega⟩)
    have h1_m20 : step g (-2, 0) = false := hdead1 (-2) 0 (Or.inr ⟨rfl, by omega⟩)
    unfold step liveNeighbors coordAdd at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    unfold flipCell at h_00 h_m10 h_0m1 h_m20
    simp only [Int.zero_add, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    simp only [h00,
        hdead0 (-3) (-1) (Or.inl (by omega)), hdead0 (-3) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 (-2) (-1) (Or.inl (by omega)), hdead0 (-2) 0 (Or.inr ⟨rfl, by omega⟩),
        hdead0 (-1) (-2) (Or.inl (by omega)), hdead0 (-1) (-1) (Or.inl (by omega)),
        hdead0 (-1) 0 (Or.inr ⟨rfl, by omega⟩), hdead0 0 (-2) (Or.inl (by omega)),
        hdead0 0 (-1) (Or.inl (by omega)), hdead0 1 (-2) (Or.inl (by omega)),
        hdead0 1 (-1) (Or.inl (by omega))] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20
    cases a : g (1, 0) <;> cases b : g (-1, 1) <;> cases c : g (0, 1) <;>
    cases d : g (1, 1) <;> cases e : g (-2, 1) <;> cases f' : g (-3, 1) <;>
      (simp only [a, b, c, d, e, f'] at h00_nbrs h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20;
       simp [lifeRule, boolToNat] at h_00 h_m10 h_0m1 h_m20 h1_m10 h1_m20 h00_nbrs; try omega)

/-! ### 第二部分：1D 非周期竖直条纹 `T = 3, R = 2` 纯内核穷举不可能定理（`2^7 = 128` 49-位 SWAR 验证） -/

private def stripeMask1 : Nat :=
  -- `dx ∈ 1..5, dy ∈ 1..5` on `stride = 7, H = 7` (49 bits)
  (0x3e <<< 7) ||| (0x3e <<< 14) ||| (0x3e <<< 21) ||| (0x3e <<< 28) ||| (0x3e <<< 35)

private def stripeMask2 : Nat :=
  -- `dx ∈ 2..4, dy ∈ 2..4` on `stride = 7, H = 7`
  (0x1c <<< 14) ||| (0x1c <<< 21) ||| (0x1c <<< 28)

private def stripeB0 (m : Nat) (ex : Int) : Nat :=
  let base := m ||| (m <<< 7) ||| (m <<< 14) ||| (m <<< 21) ||| (m <<< 28) ||| (m <<< 35) ||| (m <<< 42)
  if -2 ≤ ex && ex ≤ 2 then base ^^^ (1 <<< (21 + (ex + 3).toNat)) else base

private def stripeG3Swar (m : Nat) (ex : Int) : Bool :=
  let b0 := stripeB0 m ex
  let b1 := swarStepRaw 7 stripeMask1 b0
  let b2 := swarStepRaw 7 stripeMask2 b1
  let b3 := swarStepRaw 7 (1 <<< 24) b2
  b3.testBit 24

private def stripeAllPow : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => stripeAllPow d lo f && stripeAllPow d (lo + 2 ^ d) f

private theorem stripeAllPow_true : ∀ (d lo : Nat) (f : Nat → Bool),
    stripeAllPow d lo f = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f, h, k, hlo, hhi => by
      have hk : k = lo := by omega
      subst hk; exact h
  | d + 1, lo, f, h, k, hlo, hhi => by
      simp only [stripeAllPow, Bool.and_eq_true] at h
      by_cases hlt : k < lo + 2 ^ d
      · exact stripeAllPow_true d lo f h.1 k hlo hlt
      · have hge : lo + 2 ^ d ≤ k := by omega
        have hhi' : k < lo + 2 ^ d + 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
          omega
        exact stripeAllPow_true d (lo + 2 ^ d) f h.2 k hge hhi'

private theorem stripe1D_all128_ok :
    stripeAllPow 7 0 (fun m =>
      if !stripeG3Swar m 99 then true
      else ([-2, -1, 0, 1, 2] : List Int).any fun ex => !stripeG3Swar m ex) = true := rfl

private theorem stripeMask1_testBit :
    (List.range 7).all (fun y =>
      (List.range 7).all fun x =>
        stripeMask1.testBit (y * 7 + x) == decide (1 ≤ x ∧ x ≤ 5 ∧ 1 ≤ y ∧ y ≤ 5)) = true := rfl

private theorem stripeMask2_testBit :
    (List.range 7).all (fun y =>
      (List.range 7).all fun x =>
        stripeMask2.testBit (y * 7 + x) == decide (2 ≤ x ∧ x ≤ 4 ∧ 2 ≤ y ∧ y ≤ 4)) = true := rfl

private theorem stripe1D_all (m : Nat) (hm : m < 128) (hlive : stripeG3Swar m 99 = true) :
    ∃ ex : Int, -2 ≤ ex ∧ ex ≤ 2 ∧ stripeG3Swar m ex = false := by
  have h := stripeAllPow_true 7 0 _ stripe1D_all128_ok m (by omega) hm
  rw [hlive] at h
  have hany : (([-2, -1, 0, 1, 2] : List Int).any fun ex => !stripeG3Swar m ex) = true := by simpa using h
  rcases List.any_eq_true.mp hany with ⟨ex, hmem, hf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hb : -2 ≤ ex ∧ ex ≤ 2 := by
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨ex, hb.1, hb.2, Bool.not_eq_true' _ |>.mp hf⟩

private def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => let r := packBits f k; if f k then r + 2 ^ k else r

private theorem packBits_spec (f : Nat → Bool) (w : Nat) :
    packBits f w < 2 ^ w ∧ ∀ i : Nat, bitK (packBits f w) i = (if i < w then f i else false) := by
  induction w with
  | zero => exact ⟨by simp [packBits], fun i => by simp [packBits, bitK_zero]⟩
  | succ w' ih =>
    rcases ih with ⟨hlt, htb⟩
    unfold packBits; dsimp only
    have hpow : 2 ^ (w' + 1) = 2 ^ w' + 2 ^ w' := by rw [Nat.pow_succ]; omega
    have h0 : bitK (packBits f w') w' = false := by rw [htb w']; simp
    constructor
    · cases f w' <;> simp <;> omega
    · intro i
      cases hf : f w' with
      | true =>
        simp only [↓reduceIte, bitK_add_pow h0, htb]
        by_cases hiw : i = w'
        · subst hiw; simp [hf]
        · simp only [hiw, ↓reduceIte]
          by_cases h1 : i < w'
          · have h2 : i < w' + 1 := by omega
            simp [h1, h2]
          · have h2 : ¬ i < w' + 1 := by omega
            simp [h1, h2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, htb]
        by_cases hiw : i = w'
        · subst hiw; simp [hf]
        · by_cases h1 : i < w'
          · have h2 : i < w' + 1 := by omega
            simp [h1, h2]
          · have h2 : ¬ i < w' + 1 := by omega
            simp [h1, h2]

private theorem stripeBase_testBit {m : Nat} (hm : m < 128) (x y : Nat) (hx : x < 7) (hy : y < 7) :
    (m ||| (m <<< 7) ||| (m <<< 14) ||| (m <<< 21) ||| (m <<< 28) ||| (m <<< 35) ||| (m <<< 42)).testBit (y * 7 + x) =
      m.testBit x := by
  have hhi : ∀ k : Nat, k ≥ 7 → m.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2 ^ 7 from hm) (Nat.pow_le_pow_right (by omega) hk))
  have hterm : ∀ r : Nat, ((m <<< (r * 7)).testBit (y * 7 + x)) = (if r = y then m.testBit x else false) := by
    intro r
    rw [Nat.testBit_shiftLeft]
    by_cases hr : r = y
    · subst hr
      have hle : r * 7 ≤ r * 7 + x := by omega
      have hsub : r * 7 + x - r * 7 = x := by omega
      simp [hle, hsub]
    · by_cases hle : r * 7 ≤ y * 7 + x
      · have hge7 : y * 7 + x - r * 7 ≥ 7 := by omega
        simp [hle, hr, hhi _ hge7]
      · simp [hle, hr]
  simp only [Nat.testBit_or]
  have h0 : m.testBit (y * 7 + x) = (if 0 = y then m.testBit x else false) := by
    have := hterm 0; simpa using this
  rw [h0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6]
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **主定理 4（1D 非周期竖直条纹 `T = 3, R = 2` 不可能定理 — 纯内核 `2^7 = 128` 49-位 SWAR 验证）**：
    对任意 1D 竖直条纹格局 `g (x, y) = f x`（无需空间周期性！），
    若 `evolve g 3 (0, 0) = true`，则必存在 `ex ∈ [-2, 2]` 使 `evolve (flipCell g (ex, 0)) 3 (0, 0) = false`！ -/
theorem no_3step_1bit_selfHealing_1D_stripe (f : Int → Bool)
    (hlive : evolve (fun p => f p.1) 3 (0, 0) = true) :
    ∃ ex : Int, -2 ≤ ex ∧ ex ≤ 2 ∧ evolve (flipCell (fun p => f p.1) (ex, 0)) 3 (0, 0) = false := by
  let g : Grid := fun p => f p.1
  let m : Nat := packBits (fun k => f ((k : Int) - 3)) 7
  have ⟨hm_lt, hm_tb⟩ := packBits_spec (fun k => f ((k : Int) - 3)) 7
  have hm_test : ∀ x : Nat, x < 7 → m.testBit x = f ((x : Int) - 3) := by
    intro x hx
    have hb := hm_tb x
    simp only [hx, ↓reduceIte] at hb
    rw [← hb]; rfl
  have heq_eval : ∀ ex : Int, (ex = 99 ∨ (-2 ≤ ex ∧ ex ≤ 2)) →
      evolve (flipCell g (ex, 0)) 3 (0, 0) = stripeG3Swar m ex := by
    intro ex hex
    let G0 : Grid := flipCell g (ex, 0)
    have h0 : ∀ x y : Nat, x < 7 → y < 7 → G0 (-3 + (x : Int), -3 + (y : Int)) = (stripeB0 m ex).testBit (y * 7 + x) := by
      intro x y hx hy
      unfold stripeB0
      have hbase := stripeBase_testBit hm_lt x y hx hy
      have hfx : f (-3 + (x : Int)) = m.testBit x := by rw [hm_test x hx]; exact congrArg f (by omega)
      rcases hex with rfl | ⟨he1, he2⟩
      · have hcond : (decide (-2 ≤ (99 : Int)) && decide ((99 : Int) ≤ 2)) = false := rfl
        have hne : (-3 + (x : Int), -3 + (y : Int)) ≠ (99, 0) := by intro h; simp at h; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rw [hbase]
        unfold G0 flipCell g; simp only [hne, ↓reduceIte, hfx]; rfl
      · have hcond : (decide (-2 ≤ ex) && decide (ex ≤ 2)) = true := by simp [he1, he2]
        simp only [hcond, ↓reduceIte, Nat.testBit_xor]; rw [hbase]
        have htb1 : (1 <<< (21 + (ex + 3).toNat)).testBit (y * 7 + x) = decide (y * 7 + x = 21 + (ex + 3).toNat) := by
          rw [Nat.testBit_shiftLeft]
          by_cases hge : 21 + (ex + 3).toNat ≤ y * 7 + x
          · simp only [hge, decide_true, Bool.true_and]
            by_cases heq : y * 7 + x = 21 + (ex + 3).toNat
            · simp [heq]
            · have hpos : y * 7 + x - (21 + (ex + 3).toNat) ≥ 1 := by omega
              have : (1 : Nat).testBit (y * 7 + x - (21 + (ex + 3).toNat)) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
              simp [this, heq]
          · have hne : y * 7 + x ≠ 21 + (ex + 3).toNat := by omega
            simp [hge, hne]
        rw [htb1]
        have hiff : (y * 7 + x = 21 + (ex + 3).toNat) ↔ ((-3 + (x : Int), -3 + (y : Int)) = (ex, 0)) := by
          constructor
          · intro h; ext <;> omega
          · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega
        unfold G0 flipCell g; dsimp only
        by_cases hp : (-3 + (x : Int), -3 + (y : Int)) = (ex, 0)
        · have hidx : y * 7 + x = 21 + (ex + 3).toNat := hiff.mpr hp
          simp only [hp, ↓reduceIte, hidx, decide_true, hfx]; cases m.testBit x <;> rfl
        · have hidx : y * 7 + x ≠ 21 + (ex + 3).toNat := fun h => hp (hiff.mp h)
          simp only [hp, ↓reduceIte, decide_eq_false hidx, Bool.xor_false, hfx]; rfl
    let b1 := swarStepRaw 7 stripeMask1 (stripeB0 m ex)
    let G1 : Grid := fun p => if -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then step G0 p else false
    have h1 : ∀ x y : Nat, x < 7 → y < 7 → G1 (-3 + (x : Int), -3 + (y : Int)) = b1.testBit (y * 7 + x) := by
      intro x y hx hy
      have hm1 : stripeMask1.testBit (y * 7 + x) = decide (1 ≤ x ∧ x ≤ 5 ∧ 1 ≤ y ∧ y ≤ 5) :=
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp stripeMask1_testBit y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx))
      by_cases hin : 1 ≤ x ∧ x ≤ 5 ∧ 1 ≤ y ∧ y ≤ 5
      · have hsw := swarStepRaw_testBit_local (stride := 7) (H := 7) (activeMask := stripeMask1)
          (x0 := -3) (y0 := -3) (by omega) h0 x y (by omega) (by omega) (by omega) (by omega)
          (by rw [hm1]; simp [hin])
        have hbox : -2 ≤ -3 + (x : Int) ∧ -3 + (x : Int) ≤ 2 ∧ -2 ≤ -3 + (y : Int) ∧ -3 + (y : Int) ≤ 2 := by omega
        simp only [G1, hbox]; exact hsw.symm
      · have hbox : ¬ (-2 ≤ -3 + (x : Int) ∧ -3 + (x : Int) ≤ 2 ∧ -2 ≤ -3 + (y : Int) ∧ -3 + (y : Int) ≤ 2) := by omega
        have hm0 : stripeMask1.testBit (y * 7 + x) = false := by rw [hm1]; exact decide_eq_false hin
        simp only [G1, hbox, ↓reduceIte, b1, swarStepRaw, Nat.testBit_and, Nat.testBit_xor, hm0, Bool.and_false, Bool.xor_false]
    let b2 := swarStepRaw 7 stripeMask2 b1
    let G2 : Grid := fun p => if -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 then step G1 p else false
    have h2 : ∀ x y : Nat, x < 7 → y < 7 → G2 (-3 + (x : Int), -3 + (y : Int)) = b2.testBit (y * 7 + x) := by
      intro x y hx hy
      have hm2 : stripeMask2.testBit (y * 7 + x) = decide (2 ≤ x ∧ x ≤ 4 ∧ 2 ≤ y ∧ y ≤ 4) :=
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp stripeMask2_testBit y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx))
      by_cases hin : 2 ≤ x ∧ x ≤ 4 ∧ 2 ≤ y ∧ y ≤ 4
      · have hsw := swarStepRaw_testBit_local (stride := 7) (H := 7) (activeMask := stripeMask2)
          (x0 := -3) (y0 := -3) (by omega) h1 x y (by omega) (by omega) (by omega) (by omega)
          (by rw [hm2]; simp [hin])
        have hbox : -1 ≤ -3 + (x : Int) ∧ -3 + (x : Int) ≤ 1 ∧ -1 ≤ -3 + (y : Int) ∧ -3 + (y : Int) ≤ 1 := by omega
        simp only [G2, hbox]; exact hsw.symm
      · have hbox : ¬ (-1 ≤ -3 + (x : Int) ∧ -3 + (x : Int) ≤ 1 ∧ -1 ≤ -3 + (y : Int) ∧ -3 + (y : Int) ≤ 1) := by omega
        have hm0 : stripeMask2.testBit (y * 7 + x) = false := by rw [hm2]; exact decide_eq_false hin
        simp only [G2, hbox, ↓reduceIte, b2, swarStepRaw, Nat.testBit_and, Nat.testBit_xor, hm0, Bool.and_false, Bool.xor_false]
    have h3 : (swarStepRaw 7 (1 <<< 24) b2).testBit 24 = step G2 (0, 0) := by
      have hsw := swarStepRaw_testBit_local (stride := 7) (H := 7) (activeMask := 1 <<< 24)
        (x0 := -3) (y0 := -3) (by omega) h2 3 3 (by omega) (by omega) (by omega) (by omega) rfl
      exact hsw
    have hg2_eq : ∀ p : Coord, -1 ≤ p.1 → p.1 ≤ 1 → -1 ≤ p.2 → p.2 ≤ 1 → G2 p = step (step G0) p := by
      intro ⟨px, py⟩ h1' h2' h3' h4'
      have hbox : -1 ≤ px ∧ px ≤ 1 ∧ -1 ≤ py ∧ py ≤ 1 := ⟨h1', h2', h3', h4'⟩
      simp only [G2, hbox]
      apply step_local_agree'
      intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      have hbox1 : -2 ≤ (coordAdd (px, py) (dx, dy)).1 ∧ (coordAdd (px, py) (dx, dy)).1 ≤ 2 ∧
                   -2 ≤ (coordAdd (px, py) (dx, dy)).2 ∧ (coordAdd (px, py) (dx, dy)).2 ≤ 2 := by
        simp [coordAdd]; omega
      simp [G1, hbox1]
    have hstep3 : step G2 (0, 0) = evolve G0 3 (0, 0) := by
      change step G2 (0, 0) = step (step (step G0)) (0, 0)
      apply step_local_agree'
      intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      exact hg2_eq (coordAdd (0, 0) (dx, dy)) (by simp [coordAdd]; omega) (by simp [coordAdd]; omega)
        (by simp [coordAdd]; omega) (by simp [coordAdd]; omega)
    unfold stripeG3Swar; dsimp only
    rw [h3, hstep3]
  have hlive_m : stripeG3Swar m 99 = true := by
    rw [← heq_eval 99 (Or.inl rfl)]
    have hag : evolve (flipCell g (99, 0)) 3 (0, 0) = evolve g 3 (0, 0) := by
      apply evolve_local_agree'
      intro ⟨dx, dy⟩ ⟨h1, h2, h3, h4⟩
      have hne : coordAdd (0, 0) (dx, dy) ≠ (99, 0) := by
        intro h; simp only [coordAdd, Prod.mk.injEq] at h; omega
      simp only [flipCell, hne, ↓reduceIte]
    rw [hag]; exact hlive
  rcases stripe1D_all m hm_lt hlive_m with ⟨ex, h1, h2, hf⟩
  exact ⟨ex, h1, h2, by rw [heq_eval ex (Or.inr ⟨h1, h2⟩)]; exact hf⟩

/-! ### 第三部分：统一维度无关有限角点三值校验引擎（静物 `T≤5`、`p2` `T≤4`、无周期持久角 `T=2`） -/

private theorem triRuleC_sound (c minN maxN : Nat) (cv : Bool) (n : Nat)
    (hc : (c = 1 → cv = true) ∧ (c = 0 → cv = false))
    (hn1 : minN ≤ n) (hn2 : n ≤ maxN) :
    (triRuleC c minN maxN = 1 → lifeRule cv n = true) ∧
    (triRuleC c minN maxN = 0 → lifeRule cv n = false) := by
  have hble : ∀ a b : Nat, a ≤ b → Nat.ble a b = true := fun a b h => Nat.ble_eq.mpr h
  unfold triRuleC
  constructor
  · intro h1
    cases hcv : cv with
    | true =>
      have hne0 : (c != 0) = true := bne_iff_ne.mpr fun h0 => by rw [hc.2 h0] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero =>
        have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
          simp [hne0, hble minN 1 (by omega)]
        simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1 <;> cases h1
      | succ k1 => cases k1 with
        | zero =>
          have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
            simp [hne0, hble minN 1 (by omega)]
          simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
          split at h1 <;> cases h1
        | succ k2 => cases k2 with
          | zero => rfl
          | succ k3 => cases k3 with
            | zero => rfl
            | succ _ =>
              have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
                simp [hne0, hble 4 maxN (by omega)]
              simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
              split at h1 <;> cases h1
    | false =>
      have hne1 : (c != 1) = true := bne_iff_ne.mpr fun h1' => by rw [hc.1 h1'] at hcv; cases hcv
      unfold lifeRule
      cases hn : n with
      | zero =>
        have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
          simp [hne1, hble minN 2 (by omega)]
        simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1 <;> cases h1
      | succ k1 => cases k1 with
        | zero =>
          have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
            simp [hne1, hble minN 2 (by omega)]
          simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
          split at h1 <;> cases h1
        | succ k2 => cases k2 with
          | zero =>
            have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
              simp [hne1, hble minN 2 (by omega)]
            simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
            split at h1 <;> cases h1
          | succ k3 => cases k3 with
            | zero => rfl
            | succ _ =>
              have hF : ((c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) || (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))) = true := by
                simp [hne1, hble 4 maxN (by omega)]
              simp only [hF, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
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
            have hT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
              simp [hne0, hble minN 2 (by omega), hble 2 maxN (by omega)]
            simp only [hT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
            split at h0 <;> cases h0
          | succ k3 => cases k3 with
            | zero =>
              have hT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                  (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
                simp [hne0, hble minN 3 (by omega), hble 3 maxN (by omega)]
              simp only [hT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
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
              have hT : ((c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
                  (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))) = true := by
                simp [hne1, hble minN 3 (by omega), hble 3 maxN (by omega)]
              simp only [hT, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
              split at h0 <;> cases h0
            | succ _ => rfl

private def triSoundAt (v : Nat) (b : Bool) : Prop :=
  (v = 1 → b = true) ∧ (v = 0 → b = false)

private theorem triSoundAt_two (b : Bool) : triSoundAt 2 b :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-! ### 第三部分 A：240-位零元组打包三值 SWAR 掩码规格与单步可靠性 -/

private theorem fcFullMask_eq : fcFullMask = mkFullMask 16 15 := rfl

private theorem fcActiveMask_lt : fcActiveMask < 2 ^ 240 := by decide

private theorem fcActiveMask_check240 :
    (List.range 15).all (fun dy =>
      (List.range 16).all fun dx =>
        let k := dy * 16 + dx
        fcActiveMask.testBit k ==
          decide (k < 240 ∧ 1 ≤ k % 16 ∧ k % 16 + 1 < 16 ∧ 1 ≤ k / 16 ∧ k / 16 + 1 < 15)) = true := rfl

private theorem fcValidTriMasks : ValidTriMasks 16 15 fcFullMask fcActiveMask := by
  refine ⟨fun k => by rw [fcFullMask_eq]; exact mkFullMask_testBit 16 15 k, fun k => ?_⟩
  by_cases hk : k < 240
  · have h1 := List.all_eq_true.mp fcActiveMask_check240 (k / 16) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (k % 16) (List.mem_range.mpr (by omega))
    have hkeq : k / 16 * 16 + k % 16 = k := by omega
    rw [hkeq] at h2
    exact beq_iff_eq.mp h2
  · have hlt : fcActiveMask < 2 ^ k := Nat.lt_of_lt_of_le fcActiveMask_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hk]

private theorem fcHalfPlaneZeros_check :
    (List.range 15).all (fun dy =>
      (List.range 16).all fun dx =>
        fcHalfPlaneZeros.testBit (dy * 16 + dx) ==
          decide ((-8 + (dy : Int) < 0) ∨ (-8 + (dy : Int) = 0 ∧ -8 + (dx : Int) < 0))) = true := rfl

private theorem fcHalfPlaneZeros_spec (dx dy : Nat) (hdx : dx < 16) (hdy : dy < 15) :
    fcHalfPlaneZeros.testBit (dy * 16 + dx) =
      decide ((-8 + (dy : Int) < 0) ∨ (-8 + (dy : Int) = 0 ∧ -8 + (dx : Int) < 0)) :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fcHalfPlaneZeros_check dy (List.mem_range.mpr hdy))
    dx (List.mem_range.mpr hdx))

private theorem fcConeMask_check :
    ([false, true] : List Bool).all (fun ex0 =>
      ([1, 2, 3, 4, 5] : List Nat).all fun t =>
        let m := fcConeMask ex0 t
        let ex : Int := if ex0 then 0 else -1
        (List.range 15).all fun dy =>
          (List.range 16).all fun dx =>
            m.testBit (dy * 16 + dx) ==
              decide (ex - (t : Int) ≤ -8 + (dx : Int) ∧ -8 + (dx : Int) ≤ ex + (t : Int) ∧
                      -1 - (t : Int) ≤ -8 + (dy : Int) ∧ -8 + (dy : Int) ≤ -1 + (t : Int))) = true := rfl

private theorem fcConeMask_spec (ex0 : Bool) (t dx dy : Nat) (ht1 : 1 ≤ t) (ht5 : t ≤ 5)
    (hdx : dx < 16) (hdy : dy < 15) :
    (fcConeMask ex0 t).testBit (dy * 16 + dx) =
      decide ((if ex0 then (0 : Int) else -1) - (t : Int) ≤ -8 + (dx : Int) ∧
              -8 + (dx : Int) ≤ (if ex0 then (0 : Int) else -1) + (t : Int) ∧
              -1 - (t : Int) ≤ -8 + (dy : Int) ∧ -8 + (dy : Int) ≤ -1 + (t : Int)) := by
  have hex : ex0 ∈ ([false, true] : List Bool) := by cases ex0 <;> decide
  have ht : t ∈ ([1, 2, 3, 4, 5] : List Nat) := by
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp fcConeMask_check ex0 hex
  have h2 := List.all_eq_true.mp h1 t ht
  have h3 := List.all_eq_true.mp h2 dy (List.mem_range.mpr hdy)
  exact beq_iff_eq.mp (List.all_eq_true.mp h3 dx (List.mem_range.mpr hdx))

private theorem fcBit00_eq : fcBit00 = 1 <<< 136 := rfl

private theorem testBit_one_shl (a k : Nat) : (1 <<< a).testBit k = decide (k = a) := by
  have hpow : (1 : Nat) <<< a = 2 ^ a := by simp [Nat.shiftLeft_eq]
  rw [hpow]; exact bitK_pow2 a k

private theorem fcHalfPlanePacked_sound {g : Grid}
    (hdead : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false) :
    EncodesTriPacked 16 15 256 (-8) (-8) g fcHalfPlanePacked := by
  intro dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  dsimp only [fcHalfPlanePacked]
  constructor
  · intro h
    rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h
    have hnot : ¬ (256 ≤ dy * 16 + dx) := by omega
    simp [hnot] at h
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at h
    have hge : 256 ≤ 256 + (dy * 16 + dx) := by omega
    have hsub : 256 + (dy * 16 + dx) - 256 = dy * 16 + dx := by omega
    simp only [hge, decide_true, Bool.true_and, hsub] at h
    rw [fcHalfPlaneZeros_spec dx dy hdx hdy, decide_eq_true_eq] at h
    exact hdead _ _ h

private theorem fcInitLivePacked_sound {g : Grid}
    (hdead : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false)
    (h00 : g (0, 0) = true) :
    EncodesTriPacked 16 15 256 (-8) (-8) g fcInitLivePacked := by
  intro dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  dsimp only [fcInitLivePacked, fcHalfPlanePacked]
  rw [fcBit00_eq]
  constructor
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, testBit_one_shl, Nat.testBit_shiftLeft] at h
    have hlt256 : ¬ (256 ≤ dy * 16 + dx) := by omega
    simp only [hlt256, decide_false, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h
    have hx : dx = 8 := by omega
    have hy : dy = 8 := by omega
    subst hx hy; exact h00
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or,
      testBit_one_shl, Nat.testBit_shiftLeft] at h
    have hne : 256 + (dy * 16 + dx) ≠ 136 := by omega
    have hge : 256 ≤ 256 + (dy * 16 + dx) := by omega
    have hsub : 256 + (dy * 16 + dx) - 256 = dy * 16 + dx := by omega
    simp only [hne, decide_false, Bool.false_or, hge, decide_true, Bool.true_and, hsub] at h
    rw [fcHalfPlaneZeros_spec dx dy hdx hdy, decide_eq_true_eq] at h
    exact hdead _ _ h

private theorem fcReadPacked_sound {G : Grid} {st dx dy : Nat}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) G st) (hdx : dx < 16) (hdy : dy < 15) :
    triSoundAt (fcReadPacked st (dy * 16 + dx)) (G (-8 + (dx : Int), -8 + (dy : Int))) := by
  have he := henc dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  unfold fcReadPacked
  cases ho : st.testBit (dy * 16 + dx) with
  | true =>
    simp only [↓reduceIte]
    refine ⟨fun _ => he.1 ?_, fun h => (by cases h)⟩
    rw [Nat.testBit_and, ho, hfm]; rfl
  | false =>
    cases hz : st.testBit (256 + (dy * 16 + dx)) with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => (by cases h), fun _ => he.2 ?_⟩
      rw [Nat.testBit_and, Nat.testBit_shiftRight, hz, hfm]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact triSoundAt_two _

private theorem encodesTriPacked_or_one {G : Grid} {st k : Nat} {a b : Nat}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) G st)
    (ha : a < 16) (hb : b < 15) (hk : k = b * 16 + a)
    (hg : G (-8 + (a : Int), -8 + (b : Int)) = true) :
    EncodesTriPacked 16 15 256 (-8) (-8) G (st ||| (1 <<< k)) := by
  intro dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  have he := henc dx dy hdx hdy
  constructor
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, testBit_one_shl] at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact he.1 (by rw [Nat.testBit_and, h1, hfm]; rfl)
    · have heq := of_decide_eq_true h2
      have hx : dx = a := by omega
      have hy : dy = b := by omega
      subst hx hy; exact hg
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, testBit_one_shl] at h
    have hne : 256 + (dy * 16 + dx) ≠ k := by omega
    simp only [hne, decide_false, Bool.or_false] at h
    exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, h, hfm]; rfl)

private theorem encodesTriPacked_or_zero {G : Grid} {st k : Nat} {a b : Nat}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) G st)
    (ha : a < 16) (hb : b < 15) (hk : k = b * 16 + a)
    (hg : G (-8 + (a : Int), -8 + (b : Int)) = false) :
    EncodesTriPacked 16 15 256 (-8) (-8) G (st ||| (1 <<< (256 + k))) := by
  intro dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  have he := henc dx dy hdx hdy
  constructor
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, testBit_one_shl] at h
    have hne : dy * 16 + dx ≠ 256 + k := by omega
    simp only [hne, decide_false, Bool.or_false] at h
    exact he.1 (by rw [Nat.testBit_and, h, hfm]; rfl)
  · intro h
    rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, testBit_one_shl] at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, h1, hfm]; rfl)
    · have heq := of_decide_eq_true h2
      have hx : dx = a := by omega
      have hy : dy = b := by omega
      subst hx hy; exact hg

private theorem addP_step_spec {G : Grid} {st dx dy acc s : Nat}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) G st)
    (hdx : dx < 16) (hdy : dy < 15)
    (hmn : acc &&& 15 ≤ s) (hmx : s ≤ acc >>> 4) (hsmall : acc &&& 15 < 15) :
    let j := dy * 16 + dx
    let acc' := if st.testBit j then acc + 17 else if st.testBit (256 + j) then acc else acc + 16
    (acc' &&& 15 ≤ s + boolToNat (G (-8 + (dx : Int), -8 + (dy : Int)))) ∧
    (s + boolToNat (G (-8 + (dx : Int), -8 + (dy : Int))) ≤ acc' >>> 4) ∧
    (acc' &&& 15 ≤ (acc &&& 15) + 1) := by
  have he := henc dx dy hdx hdy
  have hlt : dy * 16 + dx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
  have hmod16 : ∀ n : Nat, n &&& 15 = n % 16 := fun n => by
    have : (15 : Nat) = 2 ^ 4 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv16 : ∀ n : Nat, n >>> 4 = n / 16 := fun n =>
    Nat.shiftRight_eq_div_pow n 4
  dsimp only
  simp only [hmod16, hdiv16] at hmn hmx hsmall ⊢
  cases ho : st.testBit (dy * 16 + dx) with
  | true =>
    simp only [↓reduceIte]
    have hgt : G (-8 + (dx : Int), -8 + (dy : Int)) = true := he.1 (by rw [Nat.testBit_and, ho, hfm]; rfl)
    rw [hgt]; dsimp [boolToNat]; omega
  | false =>
    cases hz : st.testBit (256 + (dy * 16 + dx)) with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgf : G (-8 + (dx : Int), -8 + (dy : Int)) = false := he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, hz, hfm]; rfl)
      rw [hgf]; dsimp [boolToNat]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases G (-8 + (dx : Int), -8 + (dy : Int)) <;> dsimp [boolToNat] <;> omega

private theorem fcTriStepAtPacked_sound {G : Grid} {st dx dy : Nat}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) G st)
    (hx1 : 1 ≤ dx) (hx2 : dx < 15) (hy1 : 1 ≤ dy) (hy2 : dy < 14) :
    triSoundAt (fcTriStepAtPacked st (dy * 16 + dx)) (step G (-8 + (dx : Int), -8 + (dy : Int))) := by
  let k := dy * 16 + dx
  have hi_nw : k - 17 = (dy - 1) * 16 + (dx - 1) := by omega
  have hi_n  : k - 16 = (dy - 1) * 16 + dx := by omega
  have hi_ne : k - 15 = (dy - 1) * 16 + (dx + 1) := by omega
  have hi_w  : k - 1  = dy * 16 + (dx - 1) := by omega
  have hi_e  : k + 1  = dy * 16 + (dx + 1) := by omega
  have hi_sw : k + 15 = (dy + 1) * 16 + (dx - 1) := by omega
  have hi_s  : k + 16 = (dy + 1) * 16 + dx := by omega
  have hi_se : k + 17 = (dy + 1) * 16 + (dx + 1) := by omega
  unfold fcTriStepAtPacked; dsimp only
  change triSoundAt (triRuleC (fcReadPacked st k) _ _) _
  rw [hi_nw, hi_n, hi_ne, hi_w, hi_e, hi_sw, hi_s, hi_se]
  have h0_and : (0 : Nat) &&& 15 = 0 := rfl
  have s0 := addP_step_spec henc (dx := dx - 1) (dy := dy - 1) (acc := 0) (s := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s1 := addP_step_spec henc (dx := dx)     (dy := dy - 1) (by omega) (by omega) s0.1 s0.2.1 (by have := s0.2.2; rw [h0_and] at this; omega)
  have s2 := addP_step_spec henc (dx := dx + 1) (dy := dy - 1) (by omega) (by omega) s1.1 s1.2.1 (by have := s0.2.2; have := s1.2.2; rw [h0_and] at *; omega)
  have s3 := addP_step_spec henc (dx := dx - 1) (dy := dy)     (by omega) (by omega) s2.1 s2.2.1 (by have := s0.2.2; have := s1.2.2; have := s2.2.2; rw [h0_and] at *; omega)
  have s4 := addP_step_spec henc (dx := dx + 1) (dy := dy)     (by omega) (by omega) s3.1 s3.2.1 (by have := s0.2.2; have := s1.2.2; have := s2.2.2; have := s3.2.2; rw [h0_and] at *; omega)
  have s5 := addP_step_spec henc (dx := dx - 1) (dy := dy + 1) (by omega) (by omega) s4.1 s4.2.1 (by have := s0.2.2; have := s1.2.2; have := s2.2.2; have := s3.2.2; have := s4.2.2; rw [h0_and] at *; omega)
  have s6 := addP_step_spec henc (dx := dx)     (dy := dy + 1) (by omega) (by omega) s5.1 s5.2.1 (by have := s0.2.2; have := s1.2.2; have := s2.2.2; have := s3.2.2; have := s4.2.2; have := s5.2.2; rw [h0_and] at *; omega)
  have s7 := addP_step_spec henc (dx := dx + 1) (dy := dy + 1) (by omega) (by omega) s6.1 s6.2.1 (by have := s0.2.2; have := s1.2.2; have := s2.2.2; have := s3.2.2; have := s4.2.2; have := s5.2.2; have := s6.2.2; rw [h0_and] at *; omega)
  have hxm : -8 + (dx : Int) + -1 = -8 + ((dx - 1 : Nat) : Int) := by omega
  have hxp : -8 + (dx : Int) + 1  = -8 + ((dx + 1 : Nat) : Int) := by omega
  have hym : -8 + (dy : Int) + -1 = -8 + ((dy - 1 : Nat) : Int) := by omega
  have hyp : -8 + (dy : Int) + 1  = -8 + ((dy + 1 : Nat) : Int) := by omega
  have hln : 0 +
      boolToNat (G (-8 + ((dx - 1 : Nat) : Int), -8 + ((dy - 1 : Nat) : Int))) +
      boolToNat (G (-8 + (dx : Int), -8 + ((dy - 1 : Nat) : Int))) +
      boolToNat (G (-8 + ((dx + 1 : Nat) : Int), -8 + ((dy - 1 : Nat) : Int))) +
      boolToNat (G (-8 + ((dx - 1 : Nat) : Int), -8 + (dy : Int))) +
      boolToNat (G (-8 + ((dx + 1 : Nat) : Int), -8 + (dy : Int))) +
      boolToNat (G (-8 + ((dx - 1 : Nat) : Int), -8 + ((dy + 1 : Nat) : Int))) +
      boolToNat (G (-8 + (dx : Int), -8 + ((dy + 1 : Nat) : Int))) +
      boolToNat (G (-8 + ((dx + 1 : Nat) : Int), -8 + ((dy + 1 : Nat) : Int))) =
      liveNeighbors G (-8 + (dx : Int), -8 + (dy : Int)) := by
    unfold liveNeighbors coordAdd; simp only [Int.add_zero, hxm, hxp, hym, hyp]; omega
  rw [hln] at s7
  exact triRuleC_sound _ _ _ _ _ (fcReadPacked_sound henc (by omega) (by omega)) s7.1 s7.2.1

/-! ### 第三部分 B：全位并行 SWAR 第 1 步灵敏度翻转引擎可靠性证明 -/

private theorem swarCount8_inline_spec (b : Nat) (dx dy : Nat)
    (hx1 : 1 ≤ dx) (_hx2 : dx < 15) (hy1 : 1 ≤ dy) (_hy2 : dy < 14)
    (b0 b1 b23 : Nat)
    (hb0 : b0 =
      let nw := b >>> 17; let n := b >>> 16; let ne := b >>> 15
      let w := b >>> 1; let e := b <<< 1
      let sw := b <<< 15; let s := b <<< 16; let se := b <<< 17
      let x1 := nw ^^^ n; let s1 := x1 ^^^ ne
      let x2 := w ^^^ e;  let s2 := x2 ^^^ sw
      let s3 := s ^^^ se
      let x4 := s1 ^^^ s2
      x4 ^^^ s3)
    (hb1 : b1 =
      let nw := b >>> 17; let n := b >>> 16; let ne := b >>> 15
      let w := b >>> 1; let e := b <<< 1
      let sw := b <<< 15; let s := b <<< 16; let se := b <<< 17
      let x1 := nw ^^^ n; let s1 := x1 ^^^ ne; let c1 := (nw &&& n) ||| (x1 &&& ne)
      let x2 := w ^^^ e;  let s2 := x2 ^^^ sw; let c2 := (w &&& e)  ||| (x2 &&& sw)
      let s3 := s ^^^ se; let c3 := s &&& se
      let x4 := s1 ^^^ s2; let ca := (s1 &&& s2) ||| (x4 &&& s3)
      let x5 := c1 ^^^ c2; let s5 := x5 ^^^ c3
      s5 ^^^ ca)
    (hb23 : b23 =
      let nw := b >>> 17; let n := b >>> 16; let ne := b >>> 15
      let w := b >>> 1; let e := b <<< 1
      let sw := b <<< 15; let s := b <<< 16; let se := b <<< 17
      let x1 := nw ^^^ n; let s1 := x1 ^^^ ne; let c1 := (nw &&& n) ||| (x1 &&& ne)
      let x2 := w ^^^ e;  let s2 := x2 ^^^ sw; let c2 := (w &&& e)  ||| (x2 &&& sw)
      let s3 := s ^^^ se; let c3 := s &&& se
      let x4 := s1 ^^^ s2; let ca := (s1 &&& s2) ||| (x4 &&& s3)
      let x5 := c1 ^^^ c2; let s5 := x5 ^^^ c3; let d1 := (c1 &&& c2) ||| (x5 &&& c3)
      let d2 := s5 &&& ca
      d1 ||| d2) :
    let idx := dy * 16 + dx
    let sum8 :=
      boolToNat (b.testBit (idx + 17)) + boolToNat (b.testBit (idx + 16)) +
      boolToNat (b.testBit (idx + 15)) + boolToNat (b.testBit (idx + 1)) +
      boolToNat (b.testBit (idx - 1))  + boolToNat (b.testBit (idx - 15)) +
      boolToNat (b.testBit (idx - 16)) + boolToNat (b.testBit (idx - 17))
    ((!(b0.testBit idx || (b1.testBit idx || b23.testBit idx))) = decide (sum8 = 0)) ∧
    ((!(b1.testBit idx || b23.testBit idx)) = decide (sum8 ≤ 1)) ∧
    ((!(b23.testBit idx || (b1.testBit idx && b0.testBit idx))) = decide (sum8 ≤ 2)) ∧
    ((!(b23.testBit idx)) = decide (sum8 ≤ 3)) ∧
    ((b0.testBit idx || (b1.testBit idx || b23.testBit idx)) = decide (1 ≤ sum8)) ∧
    ((b1.testBit idx || b23.testBit idx) = decide (2 ≤ sum8)) ∧
    ((b23.testBit idx || (b1.testBit idx && b0.testBit idx)) = decide (3 ≤ sum8)) ∧
    (b23.testBit idx = decide (4 ≤ sum8)) := by
  subst hb0 hb1 hb23
  have hge17 : 17 ≤ dy * 16 + dx := by omega
  have hge16 : 16 ≤ dy * 16 + dx := by omega
  have hge15 : 15 ≤ dy * 16 + dx := by omega
  have hge1  : 1  ≤ dy * 16 + dx := by omega
  have ha17 : 17 + (dy * 16 + dx) = dy * 16 + dx + 17 := by omega
  have ha16 : 16 + (dy * 16 + dx) = dy * 16 + dx + 16 := by omega
  have ha15 : 15 + (dy * 16 + dx) = dy * 16 + dx + 15 := by omega
  have ha1  : 1  + (dy * 16 + dx) = dy * 16 + dx + 1  := by omega
  dsimp only
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hge17, hge16, hge15, hge1, decide_true, Bool.true_and,
    ha17, ha16, ha15, ha1, Bool.or_assoc]
  generalize b.testBit (dy * 16 + dx + 17) = a0
  generalize b.testBit (dy * 16 + dx + 16) = a1
  generalize b.testBit (dy * 16 + dx + 15) = a2
  generalize b.testBit (dy * 16 + dx + 1)  = a3
  generalize b.testBit (dy * 16 + dx - 1)  = a4
  generalize b.testBit (dy * 16 + dx - 15) = a5
  generalize b.testBit (dy * 16 + dx - 16) = a6
  generalize b.testBit (dy * 16 + dx - 17) = a7
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> decide

private theorem boolToNat_le_imp {a b : Bool} (h : a = true → b = true) :
    boolToNat a ≤ boolToNat b := by
  cases a with
  | false => cases b <;> decide
  | true => rw [h rfl]; decide

private theorem flipped1_self_sound (w1 w0 : Bool) (minN maxN n : Nat)
    (hw1 : w1 = true → lifeRule false n = true)
    (hw0 : w0 = true → lifeRule false n = false)
    (hmn : minN ≤ n) (hmx : n ≤ maxN) :
    let wU := !(w1 || w0)
    let has2 := decide (minN ≤ 2) && decide (2 ≤ maxN)
    let has3 := decide (minN ≤ 3) && decide (3 ≤ maxN)
    let sCanT := (w1 && has3) || ((w0 && has2) || (wU && (has2 || has3)))
    let sCanF := (w0 || wU) && (decide (minN ≤ 1) || decide (4 ≤ maxN))
    (lifeRule true n = true → sCanT = true) ∧
    (lifeRule true n = false → sCanF = true) := by
  dsimp only
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n ≥ 4 := by omega
  constructor
  · intro ht
    rcases hn_cases with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
      cases w0 <;> simp [hw1f, show minN ≤ 2 by omega, show 2 ≤ maxN by omega]
    · have hw0f : w0 = false := by cases h : w0; rfl; have := hw0 h; cases this
      cases w1 <;> simp [hw0f, show minN ≤ 3 by omega, show 3 ≤ maxN by omega]
    · unfold lifeRule at ht
      cases hn : n with
      | zero => omega
      | succ k1 => cases k1 with
        | zero => omega
        | succ k2 => cases k2 with
          | zero => omega
          | succ k3 => cases k3 with
            | zero => omega
            | succ _ => rw [hn] at ht; cases ht
  · intro hf
    have hne2 : n ≠ 2 := fun h => by rw [h] at hf; cases hf
    have hne3 : n ≠ 3 := fun h => by rw [h] at hf; cases hf
    have hlf : lifeRule false n = false := by
      unfold lifeRule; cases hn : n with
      | zero => rfl
      | succ k1 => cases k1 with
        | zero => rfl
        | succ k2 => cases k2 with
          | zero => rfl
          | succ k3 => cases k3 with
            | zero => exact False.elim (hne3 hn)
            | succ _ => rfl
    have hw1f : w1 = false := by cases h : w1; rfl; rw [hw1 h] at hlf; cases hlf
    have hout : minN ≤ 1 ∨ 4 ≤ maxN := by omega
    rcases hout with h1 | h4
    · cases w0 <;> simp [hw1f, h1]
    · cases w0 <;> simp [hw1f, h4]

private theorem flipped1_nbr_sound (canBe1 canBe0 w1 w0 cv : Bool) (minN maxN n7 : Nat)
    (hc1 : cv = true → canBe1 = true) (hc0 : cv = false → canBe0 = true)
    (hw1 : w1 = true → lifeRule cv n7 = true)
    (hw0 : w0 = true → lifeRule cv n7 = false)
    (hmn : minN ≤ n7) (hmx : n7 ≤ maxN) :
    let wU := !(w1 || w0)
    let has1 := decide (minN ≤ 1) && decide (1 ≤ maxN)
    let has2 := decide (minN ≤ 2) && decide (2 ≤ maxN)
    let has3 := decide (minN ≤ 3) && decide (3 ≤ maxN)
    let n0CanT := (w0 || wU) && has2
    let n0CanF := (w1 && has3) || ((w0 && (decide (minN ≤ 1) || decide (4 ≤ maxN))) ||
                                   (wU && (decide (minN ≤ 1) || decide (3 ≤ maxN))))
    let n1CanT := (w1 && has2) || ((w0 && has1) || (wU && (has1 || has2)))
    let n1CanF := (w1 && has3) || ((w0 && (decide (minN = 0) || decide (4 ≤ maxN))) ||
                                   (wU && (decide (minN = 0) || decide (3 ≤ maxN))))
    let nbrCanT := (canBe0 && n0CanT) || (canBe1 && n1CanT)
    let nbrCanF := (canBe0 && n0CanF) || (canBe1 && n1CanF)
    (lifeRule cv (n7 + 1) = true → nbrCanT = true) ∧
    (lifeRule cv (n7 + 1) = false → nbrCanF = true) := by
  dsimp only
  have hn_cases : n7 = 0 ∨ n7 = 1 ∨ n7 = 2 ∨ n7 = 3 ∨ n7 ≥ 4 := by omega
  cases cv with
  | false =>
    have hcb0 : canBe0 = true := hc0 rfl
    constructor
    · intro ht
      have h2 : n7 = 2 := by
        rcases hn_cases with rfl | rfl | rfl | rfl | h4
        · cases ht
        · cases ht
        · rfl
        · cases ht
        · unfold lifeRule at ht
          cases hn : n7 with
          | zero => omega
          | succ k1 => cases k1 with
            | zero => omega
            | succ k2 => cases k2 with
              | zero => omega
              | succ _ => rw [hn] at ht; cases ht
      subst h2
      have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
      cases w0 <;> simp [hcb0, hw1f, show minN ≤ 2 by omega, show 2 ≤ maxN by omega]
    · intro hf
      have hne2 : n7 ≠ 2 := fun h => by rw [h] at hf; cases hf
      rcases hn_cases with rfl | rfl | rfl | rfl | h4
      · have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
        cases w0 <;> simp [hcb0, hw1f, show minN ≤ 1 by omega]
      · have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
        cases w0 <;> simp [hcb0, hw1f, show minN ≤ 1 by omega]
      · exact False.elim (hne2 rfl)
      · have hw0f : w0 = false := by cases h : w0; rfl; have := hw0 h; cases this
        cases w1 <;> simp [hcb0, hw0f, show minN ≤ 3 by omega, show 3 ≤ maxN by omega]
      · have hlf : lifeRule false n7 = false := by
          unfold lifeRule; cases hn : n7 with
          | zero => rfl
          | succ k1 => cases k1 with
            | zero => rfl
            | succ k2 => cases k2 with
              | zero => rfl
              | succ k3 => cases k3 with
                | zero => omega
                | succ _ => rfl
        have hw1f : w1 = false := by cases h : w1; rfl; rw [hw1 h] at hlf; cases hlf
        cases w0 <;> simp [hcb0, hw1f, show 3 ≤ maxN by omega, show 4 ≤ maxN by omega]
  | true =>
    have hcb1 : canBe1 = true := hc1 rfl
    constructor
    · intro ht
      have h12 : n7 = 1 ∨ n7 = 2 := by
        rcases hn_cases with rfl | rfl | rfl | rfl | h4
        · cases ht
        · exact Or.inl rfl
        · exact Or.inr rfl
        · cases ht
        · unfold lifeRule at ht
          cases hn : n7 with
          | zero => omega
          | succ k1 => cases k1 with
            | zero => omega
            | succ k2 => cases k2 with
              | zero => omega
              | succ _ => rw [hn] at ht; cases ht
      rcases h12 with rfl | rfl
      · have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
        cases w0 <;> simp [hcb1, hw1f, show minN ≤ 1 by omega, show 1 ≤ maxN by omega]
      · have hw0f : w0 = false := by cases h : w0; rfl; have := hw0 h; cases this
        cases w1 <;> simp [hcb1, hw0f, show minN ≤ 2 by omega, show 2 ≤ maxN by omega]
    · intro hf
      have hne1 : n7 ≠ 1 := fun h => by rw [h] at hf; cases hf
      have hne2 : n7 ≠ 2 := fun h => by rw [h] at hf; cases hf
      rcases hn_cases with rfl | rfl | rfl | rfl | h4
      · have hw1f : w1 = false := by cases h : w1; rfl; have := hw1 h; cases this
        cases w0 <;> simp [hcb1, hw1f, show minN = 0 by omega]
      · exact False.elim (hne1 rfl)
      · exact False.elim (hne2 rfl)
      · have hw0f : w0 = false := by cases h : w0; rfl; have := hw0 h; cases this
        cases w1 <;> simp [hcb1, hw0f, show minN ≤ 3 by omega, show 3 ≤ maxN by omega]
      · have hlf : lifeRule true n7 = false := by
          unfold lifeRule; cases hn : n7 with
          | zero => rfl
          | succ k1 => cases k1 with
            | zero => rfl
            | succ k2 => cases k2 with
              | zero => omega
              | succ k3 => cases k3 with
                | zero => omega
                | succ _ => rfl
        have hw1f : w1 = false := by cases h : w1; rfl; rw [hw1 h] at hlf; cases hlf
        cases w0 <;> simp [hcb1, hw1f, show 3 ≤ maxN by omega, show 4 ≤ maxN by omega]

private theorem liveNeighbors_flipDead_same {g : Grid} {ex ey : Int} :
    liveNeighbors (flipCell g (ex, ey)) (ex, ey) = liveNeighbors g (ex, ey) := by
  unfold liveNeighbors coordAdd flipCell
  have h1 : (ex + -1, ey + -1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h2 : (ex + -1, ey + 0) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h3 : (ex + -1, ey + 1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h4 : (ex + 0, ey + -1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h5 : (ex + 0, ey + 1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h6 : (ex + 1, ey + -1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h7 : (ex + 1, ey + 0) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h8 : (ex + 1, ey + 1) ≠ (ex, ey) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

private theorem liveNeighbors_flipDead_nbr {g : Grid} {ex ey x y : Int}
    (he0 : g (ex, ey) = false)
    (hnear : ex - 1 ≤ x ∧ x ≤ ex + 1 ∧ ey - 1 ≤ y ∧ y ≤ ey + 1)
    (hne : ¬(x = ex ∧ y = ey)) :
    liveNeighbors (flipCell g (ex, ey)) (x, y) = liveNeighbors g (x, y) + 1 := by
  have hcell : ∀ a b : Int,
      boolToNat (flipCell g (ex, ey) (x + a, y + b)) =
      boolToNat (g (x + a, y + b)) + (if x + a = ex ∧ y + b = ey then 1 else 0) := by
    intro a b
    unfold flipCell
    by_cases hp : (x + a, y + b) = (ex, ey)
    · have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp only at h1 h2
      simp only [h1, h2, and_self, ↓reduceIte, he0, Bool.not_false, boolToNat]; rfl
    · have hnp : ¬(x + a = ex ∧ y + b = ey) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      simp only [hp, hnp, ↓reduceIte, Nat.add_zero]
  unfold liveNeighbors coordAdd; dsimp only
  rw [hcell (-1) (-1), hcell (-1) 0, hcell (-1) 1, hcell 0 (-1),
      hcell 0 1, hcell 1 (-1), hcell 1 0, hcell 1 1]
  have hterm : ∀ a b : Int, (if x + a = ex ∧ y + b = ey then (1 : Nat) else 0) =
      if a = ex - x ∧ b = ey - y then 1 else 0 := by
    intro a b; split <;> split <;> first | rfl | omega
  have hsum :
      (if x + -1 = ex ∧ y + -1 = ey then 1 else 0) +
      (if x + -1 = ex ∧ y + 0 = ey then 1 else 0) +
      (if x + -1 = ex ∧ y + 1 = ey then 1 else 0) +
      (if x + 0 = ex ∧ y + -1 = ey then 1 else 0) +
      (if x + 0 = ex ∧ y + 1 = ey then 1 else 0) +
      (if x + 1 = ex ∧ y + -1 = ey then 1 else 0) +
      (if x + 1 = ex ∧ y + 0 = ey then 1 else 0) +
      (if x + 1 = ex ∧ y + 1 = ey then 1 else 0) = 1 := by
    rw [hterm (-1) (-1), hterm (-1) 0, hterm (-1) 1, hterm 0 (-1),
        hterm 0 1, hterm 1 (-1), hterm 1 0, hterm 1 1]
    have hdx : ex - x = -1 ∨ ex - x = 0 ∨ ex - x = 1 := by omega
    have hdy : ey - y = -1 ∨ ey - y = 0 ∨ ey - y = 1 := by omega
    rcases hdx with h1 | h1 | h1 <;> rcases hdy with h2 | h2 | h2
    all_goals rw [h1, h2]
    all_goals try exact False.elim (hne ⟨by omega, by omega⟩)
    all_goals rfl
  omega

private theorem fcBuildStep1SwarPacked_sound {g : Grid} {st0 st1 : Nat} {ex0 : Bool}
    (he0 : g (if ex0 then 0 else -1, -1) = false)
    (h0 : EncodesTriPacked 16 15 256 (-8) (-8) g st0)
    (h1 : EncodesTriPacked 16 15 256 (-8) (-8) (step g) st1) :
    ∃ p : Nat, fcBuildStep1SwarPacked st0 st1 ex0 = some p ∧
      EncodesTriPacked 16 15 256 (-8) (-8) (step (flipCell g (if ex0 then 0 else -1, -1))) p := by
  let ex : Int := if ex0 then 0 else -1
  let k0 : Nat := if ex0 then 120 else 119
  let selfM : Nat := 1 <<< k0
  let cone1 : Nat := fcConeMask ex0 1
  let nbrM : Nat := cone1 ^^^ selfM
  let o := (st0 &&& fcFullMask) &&& (fcFullMask ^^^ selfM)
  let z := ((st0 >>> 256) &&& fcFullMask) ||| selfM
  let canBe1 := fcFullMask ^^^ z
  let canBe0 := fcFullMask ^^^ o
  have hfm_tb : ∀ j : Nat, fcFullMask.testBit j = decide (j < 240) := fcValidTriMasks.1
  have hk0_coord : (-8 + ((k0 % 16 : Nat) : Int), -8 + ((k0 / 16 : Nat) : Int)) = (ex, -1) := by
    cases ex0 <;> decide
  have hk0_lt : k0 < 240 := by cases ex0 <;> decide
  have hoz_sound : ∀ a b : Nat, a < 16 → b < 15 →
      let j := b * 16 + a
      (o.testBit j = true → g (-8 + (a : Int), -8 + (b : Int)) = true) ∧
      (g (-8 + (a : Int), -8 + (b : Int)) = true → canBe1.testBit j = true) ∧
      (g (-8 + (a : Int), -8 + (b : Int)) = false → canBe0.testBit j = true) := by
    intro a b ha hb
    let j := b * 16 + a
    have hj_lt : j < 240 := by omega
    have hfj : fcFullMask.testBit j = true := by rw [hfm_tb j]; simp [hj_lt]
    have hhe := h0 a b ha hb
    rw [← fcFullMask_eq] at hhe
    refine ⟨?_, ?_, ?_⟩
    · intro ho'
      dsimp only [o] at ho'
      rw [Nat.testBit_and] at ho'
      exact hhe.1 (Bool.and_eq_true _ _ |>.mp ho').1
    · intro hgt
      dsimp only [canBe1, z, selfM]
      rw [Nat.testBit_xor, hfj, Nat.testBit_or, testBit_one_shl]
      have hne : j ≠ k0 := by
        intro heq
        have ha_eq : a = k0 % 16 := by omega
        have hb_eq : b = k0 / 16 := by omega
        subst ha_eq hb_eq
        rw [hk0_coord] at hgt; rw [he0] at hgt; cases hgt
      cases hz' : ((st0 >>> 256) &&& fcFullMask).testBit j with
      | false =>
        have hne' : b * 16 + a ≠ k0 := hne
        simp [hne']
      | true => rw [hhe.2 hz'] at hgt; cases hgt
    · intro hgf
      dsimp only [canBe0, o]
      rw [Nat.testBit_xor, hfj, Nat.testBit_and]
      cases ho' : (st0 &&& fcFullMask).testBit j with
      | false => rfl
      | true => rw [hhe.1 ho'] at hgf; cases hgf
  let nw := o >>> 17; let n := o >>> 16; let ne := o >>> 15
  let w := o >>> 1; let e := o <<< 1
  let sw := o <<< 15; let s := o <<< 16; let se := o <<< 17
  let x1 := nw ^^^ n; let s1 := x1 ^^^ ne; let c1 := (nw &&& n) ||| (x1 &&& ne)
  let x2 := w ^^^ e;  let s2 := x2 ^^^ sw; let c2 := (w &&& e)  ||| (x2 &&& sw)
  let s3 := s ^^^ se; let c3 := s &&& se
  let x4 := s1 ^^^ s2; let n0 := x4 ^^^ s3; let ca := (s1 &&& s2) ||| (x4 &&& s3)
  let x5 := c1 ^^^ c2; let s5 := x5 ^^^ c3; let d1 := (c1 &&& c2) ||| (x5 &&& c3)
  let n1 := s5 ^^^ ca; let d2 := s5 &&& ca
  let n23 := d1 ||| d2
  let nw' := canBe1 >>> 17; let n' := canBe1 >>> 16; let ne' := canBe1 >>> 15
  let w' := canBe1 >>> 1; let e' := canBe1 <<< 1
  let sw' := canBe1 <<< 15; let s' := canBe1 <<< 16; let se' := canBe1 <<< 17
  let x1' := nw' ^^^ n'; let s1' := x1' ^^^ ne'; let c1' := (nw' &&& n') ||| (x1' &&& ne')
  let x2' := w' ^^^ e';  let s2' := x2' ^^^ sw'; let c2' := (w' &&& e')  ||| (x2' &&& sw')
  let s3' := s' ^^^ se'; let c3' := s' &&& se'
  let x4' := s1' ^^^ s2'; let m0 := x4' ^^^ s3'; let ca' := (s1' &&& s2') ||| (x4' &&& s3')
  let x5' := c1' ^^^ c2'; let s5' := x5' ^^^ c3'; let d1' := (c1' &&& c2') ||| (x5' &&& c3')
  let m1 := s5' ^^^ ca'; let d2' := s5' &&& ca'
  let m23 := d1' ||| d2'
  let minEq0 := cone1 ^^^ ((n0 ||| n1 ||| n23) &&& cone1)
  let minLe1 := cone1 ^^^ ((n1 ||| n23) &&& cone1)
  let minLe2 := cone1 ^^^ ((n23 ||| (n1 &&& n0)) &&& cone1)
  let minLe3 := cone1 ^^^ (n23 &&& cone1)
  let maxGe1 := (m0 ||| m1 ||| m23) &&& cone1
  let maxGe2 := (m1 ||| m23) &&& cone1
  let maxGe3 := (m23 ||| (m1 &&& m0)) &&& cone1
  let maxGe4 := m23 &&& cone1
  let has1 := minLe1 &&& maxGe1
  let has2 := minLe2 &&& maxGe2
  let has3 := minLe3 &&& maxGe3
  let w1 := st1 &&& cone1
  let w0 := (st1 >>> 256) &&& cone1
  let wU := cone1 ^^^ (w1 ||| w0)
  let sCanT := (w1 &&& has3) ||| (w0 &&& has2) ||| (wU &&& (has2 ||| has3))
  let sCanF := (w0 ||| wU) &&& (minLe1 ||| maxGe4)
  let n0CanT := (w0 ||| wU) &&& has2
  let n0CanF := (w1 &&& has3) ||| (w0 &&& (minLe1 ||| maxGe4)) ||| (wU &&& (minLe1 ||| maxGe3))
  let n1CanT := (w1 &&& has2) ||| (w0 &&& has1) ||| (wU &&& (has1 ||| has2))
  let n1CanF := (w1 &&& has3) ||| (w0 &&& (minEq0 ||| maxGe4)) ||| (wU &&& (minEq0 ||| maxGe3))
  let nbrCanT := (canBe0 &&& n0CanT) ||| (canBe1 &&& n1CanT)
  let nbrCanF := (canBe0 &&& n0CanF) ||| (canBe1 &&& n1CanF)
  let canT := (sCanT &&& selfM) ||| (nbrCanT &&& nbrM)
  let canF := (sCanF &&& selfM) ||| (nbrCanF &&& nbrM)
  have hcone_cell : ∀ dx dy : Nat, dx < 16 → dy < 15 →
      cone1.testBit (dy * 16 + dx) = true →
      (step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) = true → canT.testBit (dy * 16 + dx) = true) ∧
      (step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) = false → canF.testBit (dy * 16 + dx) = true) := by
    intro dx dy hdx hdy hc1
    let idx := dy * 16 + dx
    have hc_spec := fcConeMask_spec ex0 1 dx dy (by omega) (by omega) hdx hdy
    dsimp only [cone1] at hc1
    rw [hc_spec, decide_eq_true_eq] at hc1
    have hx_bd : 1 ≤ dx ∧ dx < 15 := by
      cases ex0 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hc1; omega)
    have hy_bd : 1 ≤ dy ∧ dy < 14 := by omega
    have hsp_o := swarCount8_inline_spec o dx dy hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 n0 n1 n23 rfl rfl rfl
    have hsp_m := swarCount8_inline_spec canBe1 dx dy hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 m0 m1 m23 rfl rfl rfl
    have h_se : idx + 17 = (dy + 1) * 16 + (dx + 1) := by omega
    have h_s  : idx + 16 = (dy + 1) * 16 + dx := by omega
    have h_sw : idx + 15 = (dy + 1) * 16 + (dx - 1) := by omega
    have h_e  : idx + 1  = dy * 16 + (dx + 1) := by omega
    have h_w  : idx - 1  = dy * 16 + (dx - 1) := by omega
    have h_ne : idx - 15 = (dy - 1) * 16 + (dx + 1) := by omega
    have h_n  : idx - 16 = (dy - 1) * 16 + dx := by omega
    have h_nw : idx - 17 = (dy - 1) * 16 + (dx - 1) := by omega
    have hxm : -8 + (dx : Int) + -1 = -8 + ((dx - 1 : Nat) : Int) := by omega
    have hxp : -8 + (dx : Int) + 1  = -8 + ((dx + 1 : Nat) : Int) := by omega
    have hym : -8 + (dy : Int) + -1 = -8 + ((dy - 1 : Nat) : Int) := by omega
    have hyp : -8 + (dy : Int) + 1  = -8 + ((dy + 1 : Nat) : Int) := by omega
    have hln_eq : liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int)) =
        boolToNat (g (-8 + ((dx + 1 : Nat) : Int), -8 + ((dy + 1 : Nat) : Int))) +
        boolToNat (g (-8 + (dx : Int), -8 + ((dy + 1 : Nat) : Int))) +
        boolToNat (g (-8 + ((dx - 1 : Nat) : Int), -8 + ((dy + 1 : Nat) : Int))) +
        boolToNat (g (-8 + ((dx + 1 : Nat) : Int), -8 + (dy : Int))) +
        boolToNat (g (-8 + ((dx - 1 : Nat) : Int), -8 + (dy : Int))) +
        boolToNat (g (-8 + ((dx + 1 : Nat) : Int), -8 + ((dy - 1 : Nat) : Int))) +
        boolToNat (g (-8 + (dx : Int), -8 + ((dy - 1 : Nat) : Int))) +
        boolToNat (g (-8 + ((dx - 1 : Nat) : Int), -8 + ((dy - 1 : Nat) : Int))) := by
      unfold liveNeighbors coordAdd; simp only [Int.add_zero, hxm, hxp, hym, hyp]; omega
    let sumO :=
      boolToNat (o.testBit (idx + 17)) + boolToNat (o.testBit (idx + 16)) +
      boolToNat (o.testBit (idx + 15)) + boolToNat (o.testBit (idx + 1)) +
      boolToNat (o.testBit (idx - 1))  + boolToNat (o.testBit (idx - 15)) +
      boolToNat (o.testBit (idx - 16)) + boolToNat (o.testBit (idx - 17))
    let sumM :=
      boolToNat (canBe1.testBit (idx + 17)) + boolToNat (canBe1.testBit (idx + 16)) +
      boolToNat (canBe1.testBit (idx + 15)) + boolToNat (canBe1.testBit (idx + 1)) +
      boolToNat (canBe1.testBit (idx - 1))  + boolToNat (canBe1.testBit (idx - 15)) +
      boolToNat (canBe1.testBit (idx - 16)) + boolToNat (canBe1.testBit (idx - 17))
    have hmn_le : sumO ≤ liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int)) := by
      rw [hln_eq]; dsimp only [sumO]
      rw [h_se, h_s, h_sw, h_e, h_w, h_ne, h_n, h_nw]
      have p1 := boolToNat_le_imp (hoz_sound (dx + 1) (dy + 1) (by omega) (by omega)).1
      have p2 := boolToNat_le_imp (hoz_sound dx (dy + 1) (by omega) (by omega)).1
      have p3 := boolToNat_le_imp (hoz_sound (dx - 1) (dy + 1) (by omega) (by omega)).1
      have p4 := boolToNat_le_imp (hoz_sound (dx + 1) dy (by omega) (by omega)).1
      have p5 := boolToNat_le_imp (hoz_sound (dx - 1) dy (by omega) (by omega)).1
      have p6 := boolToNat_le_imp (hoz_sound (dx + 1) (dy - 1) (by omega) (by omega)).1
      have p7 := boolToNat_le_imp (hoz_sound dx (dy - 1) (by omega) (by omega)).1
      have p8 := boolToNat_le_imp (hoz_sound (dx - 1) (dy - 1) (by omega) (by omega)).1
      omega
    have hmx_ge : liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int)) ≤ sumM := by
      rw [hln_eq]; dsimp only [sumM]
      rw [h_se, h_s, h_sw, h_e, h_w, h_ne, h_n, h_nw]
      have p1 := boolToNat_le_imp (hoz_sound (dx + 1) (dy + 1) (by omega) (by omega)).2.1
      have p2 := boolToNat_le_imp (hoz_sound dx (dy + 1) (by omega) (by omega)).2.1
      have p3 := boolToNat_le_imp (hoz_sound (dx - 1) (dy + 1) (by omega) (by omega)).2.1
      have p4 := boolToNat_le_imp (hoz_sound (dx + 1) dy (by omega) (by omega)).2.1
      have p5 := boolToNat_le_imp (hoz_sound (dx - 1) dy (by omega) (by omega)).2.1
      have p6 := boolToNat_le_imp (hoz_sound (dx + 1) (dy - 1) (by omega) (by omega)).2.1
      have p7 := boolToNat_le_imp (hoz_sound dx (dy - 1) (by omega) (by omega)).2.1
      have p8 := boolToNat_le_imp (hoz_sound (dx - 1) (dy - 1) (by omega) (by omega)).2.1
      omega
    have hlt_idx : idx < 240 := by omega
    have hfm_idx : fcFullMask.testBit idx = true := by rw [hfm_tb idx]; simp [hlt_idx]
    have hcone_tb : cone1.testBit idx = true := by
      dsimp only [cone1, idx]; rw [hc_spec]; exact decide_eq_true hc1
    have h1cell := h1 dx dy hdx hdy
    rw [← fcFullMask_eq] at h1cell
    have hw1_imp : w1.testBit idx = true → step g (-8 + (dx : Int), -8 + (dy : Int)) = true := by
      intro h; dsimp only [w1] at h; rw [Nat.testBit_and, hcone_tb, Bool.and_true] at h
      exact h1cell.1 (by rw [Nat.testBit_and, h, hfm_idx]; rfl)
    have hw0_imp : w0.testBit idx = true → step g (-8 + (dx : Int), -8 + (dy : Int)) = false := by
      intro h; dsimp only [w0] at h; rw [Nat.testBit_and, hcone_tb, Bool.and_true] at h
      exact h1cell.2 (by rw [Nat.testBit_and, h, hfm_idx]; rfl)
    have hxor_t : ∀ b : Bool, xor true b = !b := fun b => by cases b <;> rfl
    have he0_ex : g (ex, -1) = false := he0
    by_cases hself : idx = k0
    · have hself_tb : selfM.testBit idx = true := by rw [testBit_one_shl]; simp [hself]
      have hcoord : (-8 + (dx : Int), -8 + (dy : Int)) = (ex, -1) := by
        have hx : dx = k0 % 16 := by omega
        have hy : dy = k0 / 16 := by omega
        subst hx hy; exact hk0_coord
      have hfl_eq : step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) =
          lifeRule true (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int))) := by
        rw [hcoord]; unfold step; rw [liveNeighbors_flipDead_same]
        simp only [flipCell, ↓reduceIte, he0_ex, Bool.not_false]
      have hw1' : w1.testBit idx = true → lifeRule false (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int))) = true := by
        intro h; have := hw1_imp h; rw [hcoord] at this ⊢; unfold step at this; rwa [he0_ex] at this
      have hw0' : w0.testBit idx = true → lifeRule false (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int))) = false := by
        intro h; have := hw0_imp h; rw [hcoord] at this ⊢; unfold step at this; rwa [he0_ex] at this
      have hsf := flipped1_self_sound (w1.testBit idx) (w0.testBit idx) sumO sumM
        (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int))) hw1' hw0' hmn_le hmx_ge
      rw [hfl_eq]
      constructor
      · intro ht
        have hst := hsf.1 ht
        dsimp only [canT, sCanT, wU, has2, has3, minLe2, minLe3, maxGe2, maxGe3]
        dsimp only [idx] at hself_tb hcone_tb hst
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hself_tb, hcone_tb,
          Bool.and_true, hxor_t]
        rw [Bool.or_eq_true]; left
        rw [hsp_o.2.2.1, hsp_o.2.2.2.1, hsp_m.2.2.2.2.2.1, hsp_m.2.2.2.2.2.2.1]
        simpa [Bool.or_assoc] using hst
      · intro hf
        have hsf' := hsf.2 hf
        dsimp only [canF, sCanF, wU, minLe1, maxGe4]
        dsimp only [idx] at hself_tb hcone_tb hsf'
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hself_tb, hcone_tb,
          Bool.and_true, hxor_t]
        rw [Bool.or_eq_true]; left
        rw [hsp_o.2.1, hsp_m.2.2.2.2.2.2.2]
        exact hsf'
    · have hnbr_tb : nbrM.testBit idx = true := by
        dsimp only [nbrM, selfM]; rw [Nat.testBit_xor, hcone_tb, testBit_one_shl]
        simp [hself]
      have hne_coord : ¬(-8 + (dx : Int) = ex ∧ -8 + (dy : Int) = -1) := by
        intro ⟨hx, hy⟩; apply hself
        dsimp only [ex, k0, idx] at hx hy ⊢
        cases ex0 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢; omega)
      have hfl_eq : step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) =
          lifeRule (g (-8 + (dx : Int), -8 + (dy : Int))) (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int)) + 1) := by
        unfold step
        have hself_fl : flipCell g (ex, -1) (-8 + (dx : Int), -8 + (dy : Int)) = g (-8 + (dx : Int), -8 + (dy : Int)) := by
          unfold flipCell
          have : (-8 + (dx : Int), -8 + (dy : Int)) ≠ (ex, -1) := fun h => hne_coord ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp [this]
        rw [hself_fl, liveNeighbors_flipDead_nbr he0_ex hc1 hne_coord]
      have hself_oz := hoz_sound dx dy hdx hdy
      have hnb := flipped1_nbr_sound (canBe1.testBit idx) (canBe0.testBit idx) (w1.testBit idx) (w0.testBit idx)
        (g (-8 + (dx : Int), -8 + (dy : Int))) sumO sumM (liveNeighbors g (-8 + (dx : Int), -8 + (dy : Int)))
        hself_oz.2.1 hself_oz.2.2 hw1_imp hw0_imp hmn_le hmx_ge
      rw [hfl_eq]
      constructor
      · intro ht
        have hnt := hnb.1 ht
        dsimp only [canT, nbrCanT, n0CanT, n1CanT, wU, has1, has2, minLe1, minLe2, maxGe1, maxGe2]
        dsimp only [idx] at hnbr_tb hcone_tb hnt
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hnbr_tb, hcone_tb,
          Bool.and_true, hxor_t]
        rw [Bool.or_eq_true]; right
        have hm_ge1 : (m0.testBit (dy * 16 + dx) || m1.testBit (dy * 16 + dx) || m23.testBit (dy * 16 + dx)) =
            decide (1 ≤ sumM) := by rw [Bool.or_assoc]; exact hsp_m.2.2.2.2.1
        rw [hsp_o.2.1, hsp_o.2.2.1, hm_ge1, hsp_m.2.2.2.2.2.1]
        simpa [Bool.or_assoc] using hnt
      · intro hf
        have hnf := hnb.2 hf
        dsimp only [canF, nbrCanF, n0CanF, n1CanF, wU, has3, minEq0, minLe1, minLe3, maxGe3, maxGe4]
        dsimp only [idx] at hnbr_tb hcone_tb hnf
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hnbr_tb, hcone_tb,
          Bool.and_true, hxor_t]
        rw [Bool.or_eq_true]; right
        have hn_eq0 : (!(n0.testBit (dy * 16 + dx) || n1.testBit (dy * 16 + dx) || n23.testBit (dy * 16 + dx))) =
            decide (sumO = 0) := by rw [Bool.or_assoc]; exact hsp_o.1
        rw [hn_eq0, hsp_o.2.1, hsp_o.2.2.2.1, hsp_m.2.2.2.2.2.2.1, hsp_m.2.2.2.2.2.2.2]
        simpa [Bool.or_assoc] using hnf
  have hcone_lt : cone1 < 2 ^ 240 := by cases ex0 <;> decide
  have hno_conf : ((canT ||| canF) &&& cone1) = cone1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or]
    cases hck : cone1.testBit k with
    | false => simp
    | true =>
      have hk_lt : k < 240 := by
        apply Classical.byContradiction; intro hge
        have hlt2 : cone1 < 2 ^ k := Nat.lt_of_lt_of_le hcone_lt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt2] at hck; cases hck
      have hkeq : k / 16 * 16 + k % 16 = k := by omega
      rw [← hkeq] at hck ⊢
      have hc := hcone_cell (k % 16) (k / 16) (by omega) (by omega) hck
      cases hv : step (flipCell g (ex, -1)) (-8 + ((k % 16 : Nat) : Int), -8 + ((k / 16 : Nat) : Int)) with
      | true => rw [hc.1 hv]; rfl
      | false => rw [hc.2 hv]; simp
  let outO := canT &&& (cone1 ^^^ (canF &&& cone1))
  let outZ := canF &&& (cone1 ^^^ (canT &&& cone1))
  let res := (st1 &&& fcNotConePacked ex0 1) ||| outO ||| (outZ <<< 256)
  have hret : fcBuildStep1SwarPacked st0 st1 ex0 = some res := by
    unfold fcBuildStep1SwarPacked
    change (if (((canT ||| canF) &&& cone1) != cone1) then none else if res == 0 then some 0 else some res) = some res
    rw [hno_conf]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h0r : res = 0
    · simp [h0r]
    · have h0B : (res == 0) = false := beq_eq_false_iff_ne.mpr h0r
      simp [h0B]
  refine ⟨res, hret, ?_⟩
  intro dx dy hdx hdy
  let idx := dy * 16 + dx
  have hlt : idx < 240 := by omega
  have hfm_idx : (mkFullMask 16 15).testBit idx = true := by rw [mkFullMask_testBit]; simp [hlt]
  have hfm_idx' : fcFullMask.testBit idx = true := by rw [fcFullMask_eq]; exact hfm_idx
  have hlt256 : ¬ (256 ≤ idx) := by omega
  have hge256 : 256 ≤ 256 + idx := by omega
  have hsub256 : 256 + idx - 256 = idx := by omega
  have hcone_hi : cone1.testBit (256 + idx) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcone_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hxor_t : ∀ b : Bool, xor true b = !b := fun b => by cases b <;> rfl
  cases hck : cone1.testBit idx with
  | true =>
    have hc := hcone_cell dx dy hdx hdy hck
    have hnc_lo : (fcNotConePacked ex0 1).testBit idx = false := by
      dsimp only [fcNotConePacked]
      rw [Nat.testBit_or, Nat.testBit_xor, hfm_idx', hck, Nat.testBit_shiftLeft]
      simp [hlt256]
    have hnc_hi : (fcNotConePacked ex0 1).testBit (256 + idx) = false := by
      dsimp only [fcNotConePacked]
      rw [Nat.testBit_or, Nat.testBit_xor, hfm_tb (256 + idx), Nat.testBit_shiftLeft, Nat.testBit_xor]
      have hge240 : ¬ (256 + idx < 240) := by omega
      simp only [hge240, decide_false, hge256, decide_true, Bool.true_and, hsub256, hfm_idx']
      change (false ^^ cone1.testBit (256 + idx) || (true ^^ cone1.testBit idx)) = false
      rw [hcone_hi, hck]; rfl
    have houtO_hi : outO.testBit (256 + idx) = false := by
      dsimp only [outO]; rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hcone_hi]; simp
    constructor
    · intro ho
      change (res &&& mkFullMask 16 15).testBit idx = true at ho
      dsimp only [res] at ho
      rw [Nat.testBit_and, hfm_idx, Bool.and_true, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_and, hnc_lo, Bool.and_false, Bool.false_or, Nat.testBit_shiftLeft] at ho
      simp only [hlt256, decide_false, Bool.false_and, Bool.or_false] at ho
      dsimp only [outO] at ho
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hck, Bool.and_true, hxor_t] at ho
      dsimp only [idx] at ho
      cases hv : step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) with
      | true => rfl
      | false => rw [hc.2 hv] at ho; simp at ho
    · intro hz
      change ((res >>> 256) &&& mkFullMask 16 15).testBit idx = true at hz
      dsimp only [res] at hz
      rw [Nat.testBit_and, hfm_idx, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_and, hnc_hi, Bool.and_false, Bool.false_or, houtO_hi, Bool.false_or, Nat.testBit_shiftLeft] at hz
      simp only [hge256, decide_true, Bool.true_and, hsub256] at hz
      dsimp only [outZ] at hz
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hck, Bool.and_true, hxor_t] at hz
      dsimp only [idx] at hz
      cases hv : step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) with
      | false => rfl
      | true => rw [hc.1 hv] at hz; simp at hz
  | false =>
    have houtO_lo : outO.testBit idx = false := by
      dsimp only [outO]; rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hck]; simp
    have houtO_hi : outO.testBit (256 + idx) = false := by
      dsimp only [outO]; rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hcone_hi]; simp
    have houtZ_lo : outZ.testBit idx = false := by
      dsimp only [outZ]; rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hck]; simp
    have hag : step (flipCell g (ex, -1)) (-8 + (dx : Int), -8 + (dy : Int)) =
        step g (-8 + (dx : Int), -8 + (dy : Int)) := by
      have hc_spec := fcConeMask_spec ex0 1 dx dy (by omega) (by omega) hdx hdy
      dsimp only [cone1] at hck; rw [hc_spec, decide_eq_false_iff_not] at hck
      apply step_local_agree'
      intro ⟨a, b⟩ ⟨h1a, h2a, h1b, h2b⟩
      have hne : coordAdd (-8 + (dx : Int), -8 + (dy : Int)) (a, b) ≠ (ex, -1) := by
        intro heq; simp only [coordAdd, Prod.mk.injEq] at heq
        exact hck ⟨by omega, by omega, by omega, by omega⟩
      simp only [flipCell, hne, ↓reduceIte]
    rw [hag]
    have h1c := h1 dx dy hdx hdy
    constructor
    · intro ho
      change (res &&& mkFullMask 16 15).testBit idx = true at ho
      dsimp only [res] at ho
      rw [Nat.testBit_and, hfm_idx, Bool.and_true, Nat.testBit_or, Nat.testBit_or,
        houtO_lo, Bool.or_false, Nat.testBit_shiftLeft] at ho
      simp only [hlt256, decide_false, Bool.false_and, Bool.or_false, Nat.testBit_and] at ho
      exact h1c.1 (by change (st1 &&& mkFullMask 16 15).testBit idx = true; rw [Nat.testBit_and, (Bool.and_eq_true _ _ |>.mp ho).1, hfm_idx]; rfl)
    · intro hz
      change ((res >>> 256) &&& mkFullMask 16 15).testBit idx = true at hz
      dsimp only [res] at hz
      rw [Nat.testBit_and, hfm_idx, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
        houtO_hi, Bool.or_false, Nat.testBit_shiftLeft] at hz
      simp only [hge256, decide_true, Bool.true_and, hsub256, houtZ_lo, Bool.or_false,
        Nat.testBit_and] at hz
      exact h1c.2 (by change ((st1 >>> 256) &&& mkFullMask 16 15).testBit idx = true; rw [Nat.testBit_and, Nat.testBit_shiftRight, (Bool.and_eq_true _ _ |>.mp hz).1, hfm_idx]; rfl)

/-! ### 第三部分 C：统一角点光锥推进与决策树可靠性主引理 -/

private def CornerModeSpec (mode T : Nat) (g : Grid) (s0 s1 s2 : Nat) : Prop :=
  (mode = 0 → step g = g ∧ g (-1, -1) = false ∧
              EncodesTriPacked 16 15 256 (-8) (-8) g s0 ∧ evolve (flipCell g (-1, -1)) T = g) ∧
  (mode = 1 → step (step g) = g ∧ g (0, -1) = false ∧
              EncodesTriPacked 16 15 256 (-8) (-8) g s0 ∧
              EncodesTriPacked 16 15 256 (-8) (-8) (step g) s1 ∧
              evolve (flipCell g (0, -1)) T = evolve g T) ∧
  (mode = 2 → g (-1, -1) = false ∧ g (0, -1) = false ∧
              EncodesTriPacked 16 15 256 (-8) (-8) g s0 ∧
              EncodesTriPacked 16 15 256 (-8) (-8) (step g) s1 ∧
              EncodesTriPacked 16 15 256 (-8) (-8) (evolve g 2) s2 ∧ T = 2 ∧
              evolve (flipCell g (-1, -1)) 2 = evolve g 2 ∧ evolve (flipCell g (0, -1)) 2 = evolve g 2)

private theorem evolve_sl_eq {g : Grid} (hsl : step g = g) : ∀ t : Nat, evolve g t = g
  | 0 => rfl
  | t + 1 => by change step (evolve g t) = g; rw [evolve_sl_eq hsl t, hsl]

private theorem evolve_p2_eq {g : Grid} (hp2 : step (step g) = g) :
    ∀ t : Nat, evolve g t = if t % 2 = 0 then g else step g
  | 0 => rfl
  | t + 1 => by
    change step (evolve g t) = if (t + 1) % 2 = 0 then g else step g
    rw [evolve_p2_eq hp2 t]
    by_cases h : t % 2 = 0
    · have h1 : ¬ (t + 1) % 2 = 0 := by omega
      simp [h, h1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1, hp2]

private theorem fcGetLayerPacked_sound {mode T : Nat} {g : Grid} {s0 s1 s2 : Nat}
    (hmode : mode = 0 ∨ mode = 1 ∨ mode = 2)
    (hspec : CornerModeSpec mode T g s0 s1 s2) :
    ∀ t : Nat, (mode = 2 → t ≤ 2) →
      EncodesTriPacked 16 15 256 (-8) (-8) (evolve g t) (fcGetLayerPacked mode s0 s1 s2 t) := by
  intro t ht
  unfold fcGetLayerPacked
  rcases hmode with rfl | rfl | rfl
  · rcases hspec.1 rfl with ⟨hsl, _, hm0, _⟩
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evolve_sl_eq hsl t]; exact hm0
  · rcases hspec.2.1 rfl with ⟨hp2, _, hm0, hm1, _⟩
    have h10 : ((1 : Nat) == 0) = false := rfl
    simp only [h10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [evolve_p2_eq hp2 t]
    by_cases hev : t % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]; exact hm0
    · have hne : (t % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
      simp only [hev, hne, Bool.false_eq_true, ↓reduceIte]; exact hm1
  · rcases hspec.2.2 rfl with ⟨_, _, hm0, hm1, hm2, _, _, _⟩
    have h20 : ((2 : Nat) == 0) = false := rfl
    have h21 : ((2 : Nat) == 1) = false := rfl
    simp only [h20, h21, Bool.false_eq_true, ↓reduceIte]
    have ht2 : t ≤ 2 := ht rfl
    have h012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h012 with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hm0
    · have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [h10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hm1
    · simp only [h20, h21, Bool.false_eq_true, ↓reduceIte]; exact hm2

private theorem fcBuildConePacked_sound {mode T : Nat} {g : Grid} {s0 s1 s2 : Nat} {ex0 : Bool}
    (hmode : mode = 0 ∨ mode = 1 ∨ mode = 2)
    (hspec : CornerModeSpec mode T g s0 s1 s2)
    (he0 : g (if ex0 then 0 else -1, -1) = false) :
    ∀ t : Nat, 1 ≤ t → t ≤ 5 → (mode = 2 → t ≤ 2) →
      ∃ p : Nat, fcBuildConePacked mode s0 s1 s2 ex0 t = some p ∧
        EncodesTriPacked 16 15 256 (-8) (-8) (evolve (flipCell g (if ex0 then 0 else -1, -1)) t) p
  | 0, h, _, _ => by omega
  | 1, _, _, hm2 => by
    unfold fcBuildConePacked
    have h0 := fcGetLayerPacked_sound hmode hspec 0 (fun h => by omega)
    have h1 := fcGetLayerPacked_sound hmode hspec 1 hm2
    have hs0 : fcGetLayerPacked mode s0 s1 s2 0 = s0 := by
      rcases hmode with rfl | rfl | rfl <;> rfl
    rw [hs0] at h0
    exact fcBuildStep1SwarPacked_sound he0 h0 h1
  | t + 2, _, ht5, hm2 => by
    rcases fcBuildConePacked_sound hmode hspec he0 (t + 1) (by omega) (by omega) (fun h => by have := hm2 h; omega)
      with ⟨p, hp_eq, hp_enc⟩
    unfold fcBuildConePacked; rw [hp_eq]; dsimp only
    let stp := swarTriStepPacked 16 256 fcFullMask fcActiveMask p
    let slt := fcGetLayerPacked mode s0 s1 s2 (t + 2)
    let merged := (stp &&& fcConePacked ex0 (t + 2)) ||| (slt &&& fcNotConePacked ex0 (t + 2))
    have hstp_enc : EncodesTriPacked 16 15 256 (-8) (-8)
        (evolve (flipCell g (if ex0 then 0 else -1, -1)) (t + 2)) stp :=
      swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks hp_enc
    have hslt_enc : EncodesTriPacked 16 15 256 (-8) (-8) (evolve g (t + 2)) slt :=
      fcGetLayerPacked_sound hmode hspec (t + 2) hm2
    have hret : (if merged == 0 then some 0 else some merged) = some merged := by
      by_cases h0m : merged = 0
      · simp [h0m]
      · have h0B : (merged == 0) = false := beq_eq_false_iff_ne.mpr h0m
        simp [h0B]
    refine ⟨merged, hret, ?_⟩
    intro dx dy hdx hdy
    let idx := dy * 16 + dx
    have hlt : idx < 240 := by omega
    have hfm : (mkFullMask 16 15).testBit idx = true := by rw [mkFullMask_testBit]; simp [hlt]
    have hfm' : fcFullMask.testBit idx = true := by rw [fcFullMask_eq]; exact hfm
    have hlt256 : ¬ (256 ≤ idx) := by omega
    have hge256 : 256 ≤ 256 + idx := by omega
    have hsub256 : 256 + idx - 256 = idx := by omega
    have hcone_lt : fcConeMask ex0 (t + 2) < 2 ^ 240 := by
      have ht_cases : t + 2 = 2 ∨ t + 2 = 3 ∨ t + 2 = 4 ∨ t + 2 = 5 := by omega
      cases ex0 <;> rcases ht_cases with h | h | h | h <;> rw [h] <;> decide
    have hcone_hi : (fcConeMask ex0 (t + 2)).testBit (256 + idx) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcone_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hge240 : ¬ (256 + idx < 240) := by omega
    cases hck : (fcConeMask ex0 (t + 2)).testBit idx with
    | true =>
      have hnc_lo : (fcNotConePacked ex0 (t + 2)).testBit idx = false := by
        dsimp only [fcNotConePacked]
        rw [Nat.testBit_or, Nat.testBit_xor, hfm', hck, Nat.testBit_shiftLeft]; simp [hlt256]
      have hnc_hi : (fcNotConePacked ex0 (t + 2)).testBit (256 + idx) = false := by
        dsimp only [fcNotConePacked]
        rw [Nat.testBit_or, Nat.testBit_xor, fcValidTriMasks.1 (256 + idx), Nat.testBit_shiftLeft, Nat.testBit_xor]
        simp [hge240, hcone_hi, hge256, hsub256, hfm', hck]
      have hst_c := hstp_enc dx dy hdx hdy
      constructor
      · intro ho
        dsimp only [merged] at ho
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, hnc_lo,
          Bool.and_false, Bool.or_false] at ho
        exact hst_c.1 (by rw [Nat.testBit_and, (Bool.and_eq_true _ _ |>.mp ho).1, hfm]; rfl)
      · intro hz
        dsimp only [merged] at hz
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, hnc_hi,
          Bool.and_false, Bool.or_false] at hz
        exact hst_c.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, (Bool.and_eq_true _ _ |>.mp hz).1, hfm]; rfl)
    | false =>
      have hc_lo : (fcConePacked ex0 (t + 2)).testBit idx = false := by
        dsimp only [fcConePacked]; rw [Nat.testBit_or, hck, Nat.testBit_shiftLeft]; simp [hlt256]
      have hc_hi : (fcConePacked ex0 (t + 2)).testBit (256 + idx) = false := by
        dsimp only [fcConePacked]
        rw [Nat.testBit_or, hcone_hi, Nat.testBit_shiftLeft]; simp [hge256, hsub256, hck]
      have hag : evolve (flipCell g (if ex0 then 0 else -1, -1)) (t + 2) (-8 + (dx : Int), -8 + (dy : Int)) =
          evolve g (t + 2) (-8 + (dx : Int), -8 + (dy : Int)) := by
        have hcs := fcConeMask_spec ex0 (t + 2) dx dy (by omega) ht5 hdx hdy
        rw [hcs, decide_eq_false_iff_not] at hck
        apply evolve_local_agree'
        intro ⟨a, b⟩ ⟨h1a, h2a, h1b, h2b⟩
        have hne : coordAdd (-8 + (dx : Int), -8 + (dy : Int)) (a, b) ≠ (if ex0 then 0 else -1, -1) := by
          intro heq; simp only [coordAdd, Prod.mk.injEq] at heq
          exact hck ⟨by omega, by omega, by omega, by omega⟩
        simp only [flipCell, hne, ↓reduceIte]
      rw [hag]
      have hsl_c := hslt_enc dx dy hdx hdy
      constructor
      · intro ho
        dsimp only [merged] at ho
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, Nat.testBit_and, hc_lo,
          Bool.and_false, Bool.false_or, Nat.testBit_and] at ho
        exact hsl_c.1 (by rw [Nat.testBit_and, (Bool.and_eq_true _ _ |>.mp ho).1, hfm]; rfl)
      · intro hz
        dsimp only [merged] at hz
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, hc_hi,
          Bool.and_false, Bool.false_or, Nat.testBit_and] at hz
        exact hsl_c.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, (Bool.and_eq_true _ _ |>.mp hz).1, hfm]; rfl)

private theorem fcReadPacked_le2 (st k : Nat) : fcReadPacked st k ≤ 2 := by
  unfold fcReadPacked
  split
  · omega
  · split <;> omega

private theorem checkCornerTreePacked_sound (mode T : Nat)
    (hmode : mode = 0 ∨ mode = 1 ∨ mode = 2) (hT1 : 1 ≤ T) (hT5 : T ≤ 5)
    (tr : CornerTree) :
    ∀ (s0 s1 s2 : Nat) (g : Grid),
      checkCornerTreePacked mode T tr s0 s1 s2 = true →
      CornerModeSpec mode T g s0 s1 s2 → False := by
  induction tr with
  | st t wx wy =>
    intro s0 s1 s2 g hok hspec
    unfold checkCornerTreePacked at hok; dsimp only at hok
    by_cases hbad : mode = 2 ∧ ¬ (t < 2)
    · have hbB : (mode == 2 && !decide (t < 2)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]; exact hbad
      simp only [hbB, ↓reduceIte] at hok; cases hok
    · have hbB : (mode == 2 && !decide (t < 2)) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false', decide_eq_true_eq]
        by_cases hm2 : mode = 2
        · right; exact Classical.byContradiction fun h => hbad ⟨hm2, h⟩
        · exact Or.inl hm2
      simp only [hbB, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hin : -7 ≤ wx ∧ wx ≤ 6 ∧ -7 ≤ wy ∧ wy ≤ 5
      · have hinB : (!(decide (-7 ≤ wx) && decide (wx ≤ 6) && decide (-7 ≤ wy) && decide (wy ≤ 5))) = false := by
          simp [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2]
        simp only [hinB, Bool.false_eq_true, ↓reduceIte] at hok
        let dx := (wx + 8).toNat
        let dy := (wy + 8).toNat
        have hdx : 1 ≤ dx ∧ dx < 15 := by dsimp [dx]; omega
        have hdy : 1 ≤ dy ∧ dy < 14 := by dsimp [dy]; omega
        have hcx : -8 + (dx : Int) = wx := by dsimp [dx]; omega
        have hcy : -8 + (dy : Int) = wy := by dsimp [dy]; omega
        have ht_ok : mode = 2 → t < 2 := fun hm2 => Classical.byContradiction fun hnt => hbad ⟨hm2, hnt⟩
        have hsrc := fcGetLayerPacked_sound hmode hspec t (fun h => by have := ht_ok h; omega)
        have hdst := fcGetLayerPacked_sound hmode hspec (t + 1) (fun h => by have := ht_ok h; omega)
        have hws := fcReadPacked_sound hdst (by omega : dx < 16) (by omega : dy < 15)
        have hrs := fcTriStepAtPacked_sound hsrc hdx.1 hdx.2 hdy.1 hdy.2
        rw [hcx, hcy] at hws hrs
        have hwle2 := fcReadPacked_le2 (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx)
        by_cases hw2 : fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx) = 2
        · simp [dx, dy, hw2] at hok
        · have hw2B : (fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx) == 2) = false :=
            beq_eq_false_iff_ne.mpr hw2
          change (if (fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx) == 2) = true then false
            else (fcTriStepAtPacked (fcGetLayerPacked mode s0 s1 s2 t) (dy * 16 + dx) == 0 ||
                  fcTriStepAtPacked (fcGetLayerPacked mode s0 s1 s2 t) (dy * 16 + dx) == 1) &&
                 (fcTriStepAtPacked (fcGetLayerPacked mode s0 s1 s2 t) (dy * 16 + dx) !=
                  fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx))) = true at hok
          simp only [hw2B, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, bne_iff_ne, ne_eq] at hok
          rcases hok with ⟨hr01, hne⟩
          have hw01 : fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx) = 0 ∨
              fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) (dy * 16 + dx) = 1 := by omega
          rcases hr01 with hr0 | hr1 <;> rcases hw01 with hw0 | hw1
          · exact hne (hr0.trans hw0.symm)
          · have a := hrs.2 hr0; have b := hws.1 hw1; change step (evolve g t) (wx, wy) = true at b; rw [a] at b; cases b
          · have a := hrs.1 hr1; have b := hws.2 hw0; change step (evolve g t) (wx, wy) = false at b; rw [a] at b; cases b
          · exact hne (hr1.trans hw1.symm)
      · have hinB : (!(decide (-7 ≤ wx) && decide (wx ≤ 6) && decide (-7 ≤ wy) && decide (wy ≤ 5))) = true := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hinB, ↓reduceIte] at hok; cases hok
  | hl fi wx wy =>
    intro s0 s1 s2 g hok hspec
    unfold checkCornerTreePacked at hok; dsimp only at hok
    by_cases hin : -7 ≤ wx ∧ wx ≤ 6 ∧ -7 ≤ wy ∧ wy ≤ 5
    · have hinB : (!(decide (-7 ≤ wx) && decide (wx ≤ 6) && decide (-7 ≤ wy) && decide (wy ≤ 5))) = false := by
        simp [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2]
      simp only [hinB, Bool.false_eq_true, ↓reduceIte] at hok
      let dx := (wx + 8).toNat
      let dy := (wy + 8).toNat
      have hdx : dx < 16 := by dsimp [dx]; omega
      have hdy : dy < 15 := by dsimp [dy]; omega
      have hcx : -8 + (dx : Int) = wx := by dsimp [dx]; omega
      have hcy : -8 + (dy : Int) = wy := by dsimp [dy]; omega
      let ex0 : Bool := if mode == 0 then false else if mode == 1 then true else !(fi == 0)
      have hm2_T : mode = 2 → T ≤ 2 := fun hm2 => by have := (hspec.2.2 hm2).2.2.2.2.2.1; omega
      have hwant_enc := fcGetLayerPacked_sound hmode hspec T hm2_T
      have hws := fcReadPacked_sound hwant_enc hdx hdy
      rw [hcx, hcy] at hws
      have hwle2 := fcReadPacked_le2 (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx)
      by_cases hw2 : fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx) = 2
      · simp [dx, dy, hw2] at hok
      · have hw2B : (fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx) == 2) = false :=
          beq_eq_false_iff_ne.mpr hw2
        have hhe0_and_heal : g (if ex0 then 0 else -1, -1) = false ∧
            evolve (flipCell g (if ex0 then 0 else -1, -1)) T = evolve g T := by
          rcases hmode with rfl | rfl | rfl
          · rcases hspec.1 rfl with ⟨hsl, he0, _, hheal⟩
            exact ⟨he0, by change evolve (flipCell g (-1, -1)) T = evolve g T; rw [hheal, evolve_sl_eq hsl T]⟩
          · rcases hspec.2.1 rfl with ⟨_, he0, _, _, hheal⟩
            exact ⟨he0, hheal⟩
          · rcases hspec.2.2 rfl with ⟨hm1, h0m1, _, _, _, rfl, hheal0, hheal1⟩
            by_cases hfi : fi = 0
            · have hex : ex0 = false := by dsimp [ex0]; simp [hfi]
              rw [hex]; exact ⟨hm1, hheal0⟩
            · have hex : ex0 = true := by dsimp [ex0]; simp [hfi]
              rw [hex]; exact ⟨h0m1, hheal1⟩
        rcases fcBuildConePacked_sound hmode hspec hhe0_and_heal.1 T hT1 hT5 hm2_T with ⟨p, hp_eq, hp_enc⟩
        have hgs := fcReadPacked_sound hp_enc hdx hdy
        rw [hcx, hcy, hhe0_and_heal.2] at hgs
        change (if (fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx) == 2) = true then false
          else match fcBuildConePacked mode s0 s1 s2 ex0 T with
               | none => true
               | some p => (fcReadPacked p (dy * 16 + dx) == 0 || fcReadPacked p (dy * 16 + dx) == 1) &&
                           (fcReadPacked p (dy * 16 + dx) != fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx))) = true at hok
        rw [hw2B, hp_eq] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne, ne_eq] at hok
        rcases hok with ⟨hg01, hne⟩
        have hw01 : fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx) = 0 ∨
            fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) (dy * 16 + dx) = 1 := by omega
        rcases hg01 with hg0 | hg1 <;> rcases hw01 with hw0 | hw1
        · exact hne (hg0.trans hw0.symm)
        · have a := hgs.2 hg0; have b := hws.1 hw1; rw [a] at b; cases b
        · have a := hgs.1 hg1; have b := hws.2 hw0; rw [a] at b; cases b
        · exact hne (hg1.trans hw1.symm)
    · have hinB : (!(decide (-7 ≤ wx) && decide (wx ≤ 6) && decide (-7 ≤ wy) && decide (wy ≤ 5))) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hinB, ↓reduceIte] at hok; cases hok
  | br t idx l r ihl ihr =>
    intro s0 s1 s2 g hok hspec
    unfold checkCornerTreePacked at hok; dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hidx, hbr⟩
    let a : Nat := idx % 13 + 2
    let b : Nat := idx / 13 + 8
    have ha : a < 16 := by dsimp [a]; omega
    have hb : b < 15 := by dsimp [b]; omega
    have hk : fcCornerSwarIdx idx = b * 16 + a := rfl
    by_cases ht0 : t = 0
    · simp only [ht0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr
      cases hv : g (-8 + (a : Int), -8 + (b : Int)) with
      | false =>
        apply ihl (s0 ||| (1 <<< (256 + fcCornerSwarIdx idx))) s1 s2 g hbr.1
        exact ⟨fun h => let ⟨c1, c2, c3, c4⟩ := hspec.1 h; ⟨c1, c2, encodesTriPacked_or_zero c3 ha hb hk hv, c4⟩,
               fun h => let ⟨c1, c2, c3, c4, c5⟩ := hspec.2.1 h; ⟨c1, c2, encodesTriPacked_or_zero c3 ha hb hk hv, c4, c5⟩,
               fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, encodesTriPacked_or_zero c3 ha hb hk hv, c4, c5, c6, c7, c8⟩⟩
      | true =>
        apply ihr (s0 ||| (1 <<< fcCornerSwarIdx idx)) s1 s2 g hbr.2
        exact ⟨fun h => let ⟨c1, c2, c3, c4⟩ := hspec.1 h; ⟨c1, c2, encodesTriPacked_or_one c3 ha hb hk hv, c4⟩,
               fun h => let ⟨c1, c2, c3, c4, c5⟩ := hspec.2.1 h; ⟨c1, c2, encodesTriPacked_or_one c3 ha hb hk hv, c4, c5⟩,
               fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, encodesTriPacked_or_one c3 ha hb hk hv, c4, c5, c6, c7, c8⟩⟩
    · have ht0B : (t == 0) = false := beq_eq_false_iff_ne.mpr ht0
      simp only [ht0B, Bool.false_eq_true, ↓reduceIte] at hbr
      by_cases ht1 : t = 1
      · simp only [ht1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr
        cases hv : step g (-8 + (a : Int), -8 + (b : Int)) with
        | false =>
          apply ihl s0 (s1 ||| (1 <<< (256 + fcCornerSwarIdx idx))) s2 g hbr.1
          exact ⟨hspec.1,
                 fun h => let ⟨c1, c2, c3, c4, c5⟩ := hspec.2.1 h; ⟨c1, c2, c3, encodesTriPacked_or_zero c4 ha hb hk hv, c5⟩,
                 fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, c3, encodesTriPacked_or_zero c4 ha hb hk hv, c5, c6, c7, c8⟩⟩
        | true =>
          apply ihr s0 (s1 ||| (1 <<< fcCornerSwarIdx idx)) s2 g hbr.2
          exact ⟨hspec.1,
                 fun h => let ⟨c1, c2, c3, c4, c5⟩ := hspec.2.1 h; ⟨c1, c2, c3, encodesTriPacked_or_one c4 ha hb hk hv, c5⟩,
                 fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, c3, encodesTriPacked_or_one c4 ha hb hk hv, c5, c6, c7, c8⟩⟩
      · have ht1B : (t == 1) = false := beq_eq_false_iff_ne.mpr ht1
        simp only [ht1B, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr
        cases hv : evolve g 2 (-8 + (a : Int), -8 + (b : Int)) with
        | false =>
          apply ihl s0 s1 (s2 ||| (1 <<< (256 + fcCornerSwarIdx idx))) g hbr.1
          exact ⟨hspec.1, hspec.2.1,
                 fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, c3, c4, encodesTriPacked_or_zero c5 ha hb hk hv, c6, c7, c8⟩⟩
        | true =>
          apply ihr s0 s1 (s2 ||| (1 <<< fcCornerSwarIdx idx)) g hbr.2
          exact ⟨hspec.1, hspec.2.1,
                 fun h => let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hspec.2.2 h; ⟨c1, c2, c3, c4, encodesTriPacked_or_one c5 ha hb hk hv, c6, c7, c8⟩⟩

/-! ### 第三部分 D：10 份零信任角点决策树的纯内核核验与有限支撑推广主定理 -/

private theorem slCorner_T5_ok : checkCornerTreePacked 0 5 slCornerTree_T5 fcInitLivePacked 0 0 = true := by
  change (7 < 65 && (checkCornerTreePacked 0 5 (fcCornerLeft slCornerTree_T5) (fcInitLivePacked ||| (1 <<< (256 + fcCornerSwarIdx 7))) 0 0 &&
    checkCornerTreePacked 0 5 (fcCornerRight slCornerTree_T5) (fcInitLivePacked ||| (1 <<< fcCornerSwarIdx 7)) 0 0)) = true
  rw [slCorner_T5_left_ok, slCorner_T5_right_ok]; rfl

private theorem p2Corner_T4_ok : checkCornerTreePacked 1 4 p2CornerTree_T4 fcInitLivePacked fcHalfPlanePacked 0 = true := by
  change (7 < 65 && (checkCornerTreePacked 1 4 (fcCornerLeft p2CornerTree_T4) (fcInitLivePacked ||| (1 <<< (256 + fcCornerSwarIdx 7))) fcHalfPlanePacked 0 &&
    checkCornerTreePacked 1 4 (fcCornerRight p2CornerTree_T4) (fcInitLivePacked ||| (1 <<< fcCornerSwarIdx 7)) fcHalfPlanePacked 0)) = true
  rw [p2Corner_T4_left_ok, p2Corner_T4_right_ok]; rfl

/-- **主定理 3A（普遍半无限静物角点 `T ≤ 5` 不可自修复）**：
    对任意（可无穷大！）静物 `g`（`step g = g`），若其在 `{y < 0 ∨ (y = 0 ∧ x < 0)}` 上全死且 `g (0, 0) = true`，
    则对一切 `1 ≤ T ≤ 5`，单点角外翻转 `(-1, -1)` 均不可能在 `T` 步内恢复 `g`！ -/
theorem no_corner_stillLife_heal_le5 (g : Grid) (T : Nat) (hT1 : 1 ≤ T) (hT5 : T ≤ 5)
    (hsl : step g = g)
    (hdead : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false)
    (h00 : g (0, 0) = true) :
    evolve (flipCell g (-1, -1)) T ≠ g := by
  intro hheal
  have hspec : CornerModeSpec 0 T g fcInitLivePacked 0 0 :=
    ⟨fun _ => ⟨hsl, hdead (-1) (-1) (Or.inl (by omega)), fcInitLivePacked_sound hdead h00, hheal⟩,
     (fun h => by cases h), (fun h => by cases h)⟩
  have hcases : T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact checkCornerTreePacked_sound 0 1 (Or.inl rfl) (by omega) (by omega) slCornerTree_T1 _ _ _ g slCorner_T1_ok hspec
  · exact checkCornerTreePacked_sound 0 2 (Or.inl rfl) (by omega) (by omega) slCornerTree_T2 _ _ _ g slCorner_T2_ok hspec
  · exact checkCornerTreePacked_sound 0 3 (Or.inl rfl) (by omega) (by omega) slCornerTree_T3 _ _ _ g slCorner_T3_ok hspec
  · exact checkCornerTreePacked_sound 0 4 (Or.inl rfl) (by omega) (by omega) slCornerTree_T4 _ _ _ g slCorner_T4_ok hspec
  · exact checkCornerTreePacked_sound 0 5 (Or.inl rfl) (by omega) (by omega) slCornerTree_T5 _ _ _ g slCorner_T5_ok hspec

/-- 有限范围最小自然数存在引理（纯经典核心逻辑，零 Mathlib）。 -/
private theorem exists_min_nat (n : Nat) (P : Nat → Prop) :
    (∃ k, k < n ∧ P k) → ∃ m, m < n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  induction n with
  | zero => intro ⟨k, hk, _⟩; omega
  | succ n ih =>
    intro ⟨k, hk, hPk⟩
    by_cases hex : ∃ j, j < n ∧ P j
    · rcases ih hex with ⟨m, hm, hPm, hmin⟩
      exact ⟨m, by omega, hPm, hmin⟩
    · have hkn : k = n := by
        apply Classical.byContradiction; intro hne
        exact hex ⟨k, by omega, hPk⟩
      subst hkn
      exact ⟨k, hk, hPk, fun j hj hPj => hex ⟨j, hj, hPj⟩⟩

/-- 任何非空有限支撑格局必存在字典序最小活细胞 `(x₀, y₀)`（行 `y` 最小、同行内列 `x` 最小）。 -/
private theorem exists_lex_min_live (g : Grid) (R : Nat)
    (hfin : ∀ x y : Int, (x < -(R : Int) ∨ x > (R : Int) ∨ y < -(R : Int) ∨ y > (R : Int)) → g (x, y) = false)
    (hne : ∃ p : Coord, g p = true) :
    ∃ x₀ y₀ : Int, g (x₀, y₀) = true ∧
      ∀ x y : Int, (y < y₀ ∨ (y = y₀ ∧ x < x₀)) → g (x, y) = false := by
  rcases hne with ⟨⟨px, py⟩, hp⟩
  have hpx_bd : -(R : Int) ≤ px ∧ px ≤ (R : Int) := by
    apply Classical.byContradiction; intro h
    have hfalse := hfin px py (by omega)
    rw [hfalse] at hp; cases hp
  have hpy_bd : -(R : Int) ≤ py ∧ py ≤ (R : Int) := by
    apply Classical.byContradiction; intro h
    have hfalse := hfin px py (by omega)
    rw [hfalse] at hp; cases hp
  let Py : Nat → Prop := fun ky => ∃ kx, kx < 2 * R + 1 ∧ g ((kx : Int) - (R : Int), (ky : Int) - (R : Int)) = true
  have hex_y : ∃ ky, ky < 2 * R + 1 ∧ Py ky :=
    ⟨(py + (R : Int)).toNat, by omega, (px + (R : Int)).toNat, by omega, by
      have hx : ((px + (R : Int)).toNat : Int) - (R : Int) = px := by omega
      have hy : ((py + (R : Int)).toNat : Int) - (R : Int) = py := by omega
      rw [hx, hy]; exact hp⟩
  rcases exists_min_nat (2 * R + 1) Py hex_y with ⟨ky₀, hky₀, hPy₀, hminy⟩
  let Px : Nat → Prop := fun kx => g ((kx : Int) - (R : Int), (ky₀ : Int) - (R : Int)) = true
  rcases exists_min_nat (2 * R + 1) Px hPy₀ with ⟨kx₀, hkx₀, hPx₀, hminx⟩
  refine ⟨(kx₀ : Int) - (R : Int), (ky₀ : Int) - (R : Int), hPx₀, fun x y hlt => ?_⟩
  cases hv : g (x, y) with
  | false => rfl
  | true =>
    exfalso
    have hx_bd : -(R : Int) ≤ x ∧ x ≤ (R : Int) := by
      apply Classical.byContradiction; intro h; have hf := hfin x y (by omega); rw [hf] at hv; cases hv
    have hy_bd : -(R : Int) ≤ y ∧ y ≤ (R : Int) := by
      apply Classical.byContradiction; intro h; have hf := hfin x y (by omega); rw [hf] at hv; cases hv
    let kx := (x + (R : Int)).toNat
    let ky := (y + (R : Int)).toNat
    have hxe : (kx : Int) - (R : Int) = x := by dsimp [kx]; omega
    have hye : (ky : Int) - (R : Int) = y := by dsimp [ky]; omega
    rcases hlt with hylt | ⟨hyeq, hxlt⟩
    · exact hminy ky (by dsimp [ky]; omega) ⟨kx, by dsimp [kx]; omega, by rw [hxe, hye]; exact hv⟩
    · have hkyeq : ky = ky₀ := by dsimp [ky]; omega
      have : g ((kx : Int) - (R : Int), (ky₀ : Int) - (R : Int)) = true := by rw [hxe, ← hkyeq, hye]; exact hv
      exact hminx kx (by dsimp [kx]; omega) this

private theorem flipCell_translate (v e : Coord) (g : Grid) :
    translate v (flipCell g (coordAdd e v)) = flipCell (translate v g) e := by
  funext p
  unfold translate flipCell
  have hiff : coordAdd p v = coordAdd e v ↔ p = e := by
    rcases p with ⟨px, py⟩; rcases e with ⟨ex, ey⟩; rcases v with ⟨vx, vy⟩
    simp only [coordAdd, Prod.mk.injEq]; omega
  by_cases h : p = e
  · subst h; simp only [↓reduceIte]
  · have h' : coordAdd p v ≠ coordAdd e v := fun heq => h (hiff.mp heq)
    simp only [h, h', ↓reduceIte]

/-- **主定理 3B（任意非空有限静物均无法在 `T ≤ 5` 步内自修复全部单点翻转）**：
    无论有限静物 `g` 尺寸多大（无 `N × N` 上界！），均存在显式单点翻转 `e`（即字典序最小活细胞的左下方邻居）
    在 `1 ≤ T ≤ 5` 步后无法恢复 `g`！ -/
theorem no_nonempty_finite_stillLife_heal_le5 (g : Grid) (R T : Nat)
    (hT1 : 1 ≤ T) (hT5 : T ≤ 5)
    (hfin : ∀ x y : Int, (x < -(R : Int) ∨ x > (R : Int) ∨ y < -(R : Int) ∨ y > (R : Int)) → g (x, y) = false)
    (hne : ∃ p : Coord, g p = true)
    (hsl : step g = g) :
    ∃ e : Coord, evolve (flipCell g e) T ≠ g := by
  rcases exists_lex_min_live g R hfin hne with ⟨x₀, y₀, h00, hdead⟩
  refine ⟨coordAdd (-1, -1) (x₀, y₀), fun hheal => ?_⟩
  let g' : Grid := translate (x₀, y₀) g
  have hsl' : step g' = g' := by
    funext p
    have htr := evolve_translate (x₀, y₀) g 1 p
    change evolve (translate (x₀, y₀) g) 1 p = translate (x₀, y₀) g p
    rw [htr]; change step g (coordAdd p (x₀, y₀)) = g (coordAdd p (x₀, y₀)); rw [hsl]
  have hdead' : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g' (x, y) = false := fun x y h =>
    hdead (x + x₀) (y + y₀) (by rcases h with hy | ⟨hy, hx⟩ <;> omega)
  have h00' : g' (0, 0) = true := by
    change g (coordAdd (0, 0) (x₀, y₀)) = true
    have : coordAdd (0, 0) (x₀, y₀) = (x₀, y₀) := by simp [coordAdd]
    rw [this]; exact h00
  have hheal' : evolve (flipCell g' (-1, -1)) T = g' := by
    funext p
    have hfl : flipCell g' (-1, -1) = translate (x₀, y₀) (flipCell g (coordAdd (-1, -1) (x₀, y₀))) :=
      (flipCell_translate (x₀, y₀) (-1, -1) g).symm
    rw [hfl, evolve_translate, hheal]; rfl
  exact no_corner_stillLife_heal_le5 g' T hT1 hT5 hsl' hdead' h00' hheal'

/-- **主定理 3C（普遍半无限 `p2` 振荡器角点 `T ≤ 4` 不可自修复）**：
    对任意周期-2 格局 `g`（`step (step g) = g`），若两相 `g` 与 `step g` 在 `{y < 0 ∨ (y = 0 ∧ x < 0)}` 上均全死且 `g (0, 0) = true`，
    则对一切 `1 ≤ T ≤ 4`，单点角外翻转 `(0, -1)` 均不可能在 `T` 步内恢复 `evolve g T`！ -/
theorem no_corner_p2_heal_le4 (g : Grid) (T : Nat) (hT1 : 1 ≤ T) (hT4 : T ≤ 4)
    (hp2 : step (step g) = g)
    (hdead0 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false)
    (hdead1 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → step g (x, y) = false)
    (h00 : g (0, 0) = true) :
    evolve (flipCell g (0, -1)) T ≠ evolve g T := by
  intro hheal
  have hspec : CornerModeSpec 1 T g fcInitLivePacked fcHalfPlanePacked 0 :=
    ⟨(fun h => by cases h),
     fun _ => ⟨hp2, hdead0 0 (-1) (Or.inl (by omega)),
               fcInitLivePacked_sound hdead0 h00, fcHalfPlanePacked_sound hdead1, hheal⟩,
     (fun h => by cases h)⟩
  have hcases : T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact checkCornerTreePacked_sound 1 1 (Or.inr (Or.inl rfl)) (by omega) (by omega) p2CornerTree_T1 _ _ _ g p2Corner_T1_ok hspec
  · exact checkCornerTreePacked_sound 1 2 (Or.inr (Or.inl rfl)) (by omega) (by omega) p2CornerTree_T2 _ _ _ g p2Corner_T2_ok hspec
  · exact checkCornerTreePacked_sound 1 3 (Or.inr (Or.inl rfl)) (by omega) (by omega) p2CornerTree_T3 _ _ _ g p2Corner_T3_ok hspec
  · exact checkCornerTreePacked_sound 1 4 (Or.inr (Or.inl rfl)) (by omega) (by omega) p2CornerTree_T4 _ _ _ g p2Corner_T4_ok hspec

/-- **主定理 3D（任意非空有限 `p2` 振荡器均无法在两相均满足 `T ≤ 4` 步 1-比特自修复）**：
    取两相并集 `g ∪ step g` 的字典序最小活细胞 `(x₀, y₀)`，必在至少一相上被 `(x₀, y₀ - 1)` 处单点翻转打破！ -/
theorem no_nonempty_finite_p2_bothPhase_heal_le4 (g : Grid) (R T : Nat)
    (hT1 : 1 ≤ T) (hT4 : T ≤ 4)
    (hfin : ∀ x y : Int, (x < -(R : Int) ∨ x > (R : Int) ∨ y < -(R : Int) ∨ y > (R : Int)) → g (x, y) = false)
    (hne : ∃ p : Coord, g p = true)
    (hp2 : step (step g) = g) :
    ¬ ((∀ e : Coord, evolve (flipCell g e) T = evolve g T) ∧
       (∀ e : Coord, evolve (flipCell (step g) e) T = evolve (step g) T)) := by
  intro ⟨hheal0, hheal1⟩
  have hfin1 : ∀ x y : Int, (x < -((R + 1 : Nat) : Int) ∨ x > ((R + 1 : Nat) : Int) ∨
      y < -((R + 1 : Nat) : Int) ∨ y > ((R + 1 : Nat) : Int)) → step g (x, y) = false := by
    intro x y hout
    apply step_uniform_neighborhood g (x, y) false
    intro dx dy h1 h2 h3 h4
    exact hfin (x + dx) (y + dy) (by omega)
  let u : Grid := fun p => g p || step g p
  have hfin_u : ∀ x y : Int, (x < -((R + 1 : Nat) : Int) ∨ x > ((R + 1 : Nat) : Int) ∨
      y < -((R + 1 : Nat) : Int) ∨ y > ((R + 1 : Nat) : Int)) → u (x, y) = false := by
    intro x y hout
    have h0 := hfin x y (by omega)
    have h1 := hfin1 x y hout
    simp [u, h0, h1]
  have hne_u : ∃ p : Coord, u p = true := by
    rcases hne with ⟨p, hp⟩; exact ⟨p, by simp [u, hp]⟩
  rcases exists_lex_min_live u (R + 1) hfin_u hne_u with ⟨x₀, y₀, hu00, hudead⟩
  have hdead_both : ∀ x y : Int, (y < y₀ ∨ (y = y₀ ∧ x < x₀)) → g (x, y) = false ∧ step g (x, y) = false := by
    intro x y hlt
    have hu := hudead x y hlt
    dsimp only [u] at hu
    exact Bool.or_eq_false_iff.mp hu
  dsimp only [u] at hu00
  rcases Bool.or_eq_true _ _ |>.mp hu00 with hg00 | hs00
  · let g' : Grid := translate (x₀, y₀) g
    have hp2' : step (step g') = g' := by
      funext p; dsimp only [g']
      change step (step (translate (x₀, y₀) g)) p = translate (x₀, y₀) g p
      have hs1 : step (translate (x₀, y₀) g) = translate (x₀, y₀) (step g) := funext fun q => step_translate (x₀, y₀) g q
      rw [hs1, step_translate, hp2]; rfl
    have hdead0' : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g' (x, y) = false := fun x y h =>
      (hdead_both (x + x₀) (y + y₀) (by rcases h with hy | ⟨hy, hx⟩ <;> omega)).1
    have hdead1' : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → step g' (x, y) = false := fun x y h => by
      dsimp only [g']; rw [step_translate]
      exact (hdead_both (x + x₀) (y + y₀) (by rcases h with hy | ⟨hy, hx⟩ <;> omega)).2
    have h00' : g' (0, 0) = true := by
      change g (0 + x₀, 0 + y₀) = true; simp [hg00]
    have hheal' : evolve (flipCell g' (0, -1)) T = evolve g' T := by
      funext p
      have hfl : flipCell g' (0, -1) = translate (x₀, y₀) (flipCell g (coordAdd (0, -1) (x₀, y₀))) :=
        (flipCell_translate (x₀, y₀) (0, -1) g).symm
      rw [hfl, evolve_translate, hheal0, ← evolve_translate]
    exact no_corner_p2_heal_le4 g' T hT1 hT4 hp2' hdead0' hdead1' h00' hheal'
  · let h : Grid := step g
    let h' : Grid := translate (x₀, y₀) h
    have hp2_h : step (step h) = h := by dsimp [h]; rw [hp2]
    have hp2' : step (step h') = h' := by
      funext p; dsimp only [h']
      have hs1 : step (translate (x₀, y₀) h) = translate (x₀, y₀) (step h) := funext fun q => step_translate (x₀, y₀) h q
      rw [hs1, step_translate, hp2_h]; rfl
    have hdead0' : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → h' (x, y) = false := fun x y hlt =>
      (hdead_both (x + x₀) (y + y₀) (by rcases hlt with hy | ⟨hy, hx⟩ <;> omega)).2
    have hdead1' : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → step h' (x, y) = false := fun x y hlt => by
      dsimp only [h']; rw [step_translate]
      change step (step g) (x + x₀, y + y₀) = false
      rw [hp2]; exact (hdead_both (x + x₀) (y + y₀) (by rcases hlt with hy | ⟨hy, hx⟩ <;> omega)).1
    have h00' : h' (0, 0) = true := by
      change step g (0 + x₀, 0 + y₀) = true; simp [hs00]
    have hheal' : evolve (flipCell h' (0, -1)) T = evolve h' T := by
      funext p
      have hfl : flipCell h' (0, -1) = translate (x₀, y₀) (flipCell h (coordAdd (0, -1) (x₀, y₀))) :=
        (flipCell_translate (x₀, y₀) (0, -1) h).symm
      rw [hfl, evolve_translate, hheal1, ← evolve_translate]
    exact no_corner_p2_heal_le4 h' T hT1 hT4 hp2' hdead0' hdead1' h00' hheal'

/-- **主定理 3E（零时间周期假设！持久角点 `T = 2` 双角翻转对不可能定理）**：
    对**任意**格局 `g`（不假定静物、不假定 `p2` 或任何时间/空间周期性！），
    只要在 `t ∈ {0, 1, 2}` 三代中 `{y < 0 ∨ (y = 0 ∧ x < 0)}` 保持全死且 `(0, 0)` 保持存活，
    就不可能同时在 2 步内修复 `(-1, -1)` 与 `(0, -1)` 两处单点翻转！ -/
theorem no_persistent_corner_pair_heal_2 (g : Grid)
    (hdead0 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → g (x, y) = false)
    (hdead1 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → step g (x, y) = false)
    (hdead2 : ∀ x y : Int, (y < 0 ∨ (y = 0 ∧ x < 0)) → evolve g 2 (x, y) = false)
    (h00_0 : g (0, 0) = true)
    (h00_1 : step g (0, 0) = true)
    (h00_2 : evolve g 2 (0, 0) = true) :
    ¬ (evolve (flipCell g (-1, -1)) 2 = evolve g 2 ∧
       evolve (flipCell g (0, -1)) 2 = evolve g 2) := by
  intro ⟨h0, h1⟩
  have hspec : CornerModeSpec 2 2 g fcInitLivePacked fcInitLivePacked fcInitLivePacked :=
    ⟨(fun h => by cases h), (fun h => by cases h),
     fun _ => ⟨hdead0 (-1) (-1) (Or.inl (by omega)), hdead0 0 (-1) (Or.inl (by omega)),
               fcInitLivePacked_sound hdead0 h00_0,
               fcInitLivePacked_sound hdead1 h00_1,
               fcInitLivePacked_sound hdead2 h00_2, rfl, h0, h1⟩⟩
  exact checkCornerTreePacked_sound 2 2 (Or.inr (Or.inr rfl)) (by omega) (by omega) persCornerTree_T2 _ _ _ g persCorner_T2_ok hspec

/-! ### 第四部分：非真空偶中心 `D₄` 对称 `T = 3, R = 2` 不可能定理 + 全局 2-细胞 `T = 3` 见证 -/

private theorem ed4Rep_ed4Idx (a b : Int) (hb1 : 1 ≤ b) (hba : b ≤ a) (ha5 : a ≤ 5) :
    ed4Rep (((a.toNat - 1) * a.toNat) / 2 + (b.toNat - 1)) = (a, b) := by
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | omega | rfl

private theorem ed4_orbit_eq {g : Grid}
    (hsx : ∀ x y : Int, g (1 - x, y) = g (x, y))
    (hsy : ∀ x y : Int, g (x, 1 - y) = g (x, y))
    (hsw : ∀ x y : Int, g (y, x) = g (x, y))
    {x y : Int} (hx1 : -4 ≤ x) (hx2 : x ≤ 4) (hy1 : -4 ≤ y) (hy2 : y ≤ 4) :
    g (x, y) = g (ed4Rep (ed4Idx x y)) := by
  let rx := if x ≥ 1 then x else 1 - x
  let ry := if y ≥ 1 then y else 1 - y
  have hrx_bd : 1 ≤ rx ∧ rx ≤ 5 := by dsimp [rx]; split <;> omega
  have hry_bd : 1 ≤ ry ∧ ry ≤ 5 := by dsimp [ry]; split <;> omega
  have h1 : g (x, y) = g (rx, y) := by
    dsimp [rx]; split
    · rfl
    · exact (hsx x y).symm
  have h2 : g (rx, y) = g (rx, ry) := by
    dsimp [ry]; split
    · rfl
    · exact (hsy rx y).symm
  let a := if ry ≤ rx then rx else ry
  let b := if ry ≤ rx then ry else rx
  have h3 : g (rx, ry) = g (a, b) := by
    dsimp [a, b]; split
    · rfl
    · exact (hsw rx ry).symm
  have hab : 1 ≤ b ∧ b ≤ a ∧ a ≤ 5 := by dsimp [a, b]; split <;> omega
  have hrep : ed4Rep (ed4Idx x y) = (a, b) := by
    unfold ed4Idx; exact ed4Rep_ed4Idx a b hab.1 hab.2.1 hab.2.2
  rw [hrep, h1, h2, h3]

private theorem ed4OrbitSwarMask_check :
    (List.range 15).all (fun v =>
      (List.range 15).all fun dy =>
        (List.range 16).all fun dx =>
          let x : Int := -8 + (dx : Int)
          let y : Int := -8 + (dy : Int)
          (ed4OrbitSwarMask v).testBit (dy * 16 + dx) ==
            decide (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 ∧ ed4Idx x y = v)) = true := rfl

private theorem ed4OrbitSwarMask_lt (v : Nat) (hv : v < 15) : ed4OrbitSwarMask v < 2 ^ 240 := by
  have hchk : (List.range 15).all (fun i => ed4OrbitSwarMask i < 2 ^ 240) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp hchk v (List.mem_range.mpr hv))

private theorem ed4OrbitSwarMask_spec (v dx dy : Nat) (hv : v < 15) (hdx : dx < 16) (hdy : dy < 15) :
    (ed4OrbitSwarMask v).testBit (dy * 16 + dx) =
      decide (-4 ≤ -8 + (dx : Int) ∧ -8 + (dx : Int) ≤ 4 ∧
              -4 ≤ -8 + (dy : Int) ∧ -8 + (dy : Int) ≤ 4 ∧
              ed4Idx (-8 + (dx : Int)) (-8 + (dy : Int)) = v) := by
  have h1 := List.all_eq_true.mp ed4OrbitSwarMask_check v (List.mem_range.mpr hv)
  have h2 := List.all_eq_true.mp h1 dy (List.mem_range.mpr hdy)
  exact beq_iff_eq.mp (List.all_eq_true.mp h2 dx (List.mem_range.mpr hdx))

private theorem ed4Evolve3PackedAt_sound {G : Grid} {st0 : Nat}
    (h0 : EncodesTriPacked 16 15 256 (-8) (-8) G st0) {qx qy : Int}
    (hqx1 : -1 ≤ qx) (hqx2 : qx ≤ 1) (hqy1 : -1 ≤ qy) (hqy2 : qy ≤ 1) :
    triSoundAt (ed4Evolve3PackedAt st0 qx qy) (evolve G 3 (qx, qy)) := by
  have h1 := swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks h0
  have h2 : EncodesTriPacked 16 15 256 (-8) (-8) (evolve G 2)
      (let st1 := swarTriStepPacked 16 256 fcFullMask fcActiveMask st0
       if st1 == 0 then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
       else swarTriStepPacked 16 256 fcFullMask fcActiveMask st1) := by
    dsimp only
    by_cases hz : swarTriStepPacked 16 256 fcFullMask fcActiveMask st0 = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      rw [hz] at h1; exact swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks h1
    · have hB : (swarTriStepPacked 16 256 fcFullMask fcActiveMask st0 == 0) = false := beq_eq_false_iff_ne.mpr hz
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks h1
  have h3 : EncodesTriPacked 16 15 256 (-8) (-8) (evolve G 3)
      (let st1 := swarTriStepPacked 16 256 fcFullMask fcActiveMask st0
       let st2 := if st1 == 0 then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
                  else swarTriStepPacked 16 256 fcFullMask fcActiveMask st1
       if st2 == 0 then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
       else swarTriStepPacked 16 256 fcFullMask fcActiveMask st2) := by
    dsimp only
    by_cases hz : (if (swarTriStepPacked 16 256 fcFullMask fcActiveMask st0 == 0) = true
        then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
        else swarTriStepPacked 16 256 fcFullMask fcActiveMask (swarTriStepPacked 16 256 fcFullMask fcActiveMask st0)) = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      rw [hz] at h2; exact swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks h2
    · have hB : ((if (swarTriStepPacked 16 256 fcFullMask fcActiveMask st0 == 0) = true
          then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
          else swarTriStepPacked 16 256 fcFullMask fcActiveMask (swarTriStepPacked 16 256 fcFullMask fcActiveMask st0)) == 0) = false :=
        beq_eq_false_iff_ne.mpr hz
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact swarTriStepPacked_sound (by omega) (by omega) (by omega) fcValidTriMasks h2
  have hs := fcReadPacked_sound h3 (dx := (qx + 8).toNat) (dy := (qy + 8).toNat) (by omega) (by omega)
  have hcx : -8 + ((qx + 8).toNat : Int) = qx := by omega
  have hcy : -8 + ((qy + 8).toNat : Int) = qy := by omega
  rw [hcx, hcy] at hs
  exact hs

private theorem encodesTriPacked_flipCell {g : Grid} {st : Nat} {ex ey : Int}
    (henc : EncodesTriPacked 16 15 256 (-8) (-8) g st)
    (hex1 : -2 ≤ ex) (hex2 : ex ≤ 2) (hey1 : -2 ≤ ey) (hey2 : ey ≤ 2)
    (hne2 : fcReadPacked st ((ey + 8).toNat * 16 + (ex + 8).toNat) ≠ 2) :
    let ke := (ey + 8).toNat * 16 + (ex + 8).toNat
    let ve := fcReadPacked st ke
    let bo := 1 <<< ke
    let bz := 1 <<< (256 + ke)
    let fst := if ve == 1 then (st ^^^ (st &&& bo)) ||| bz else (st ^^^ (st &&& bz)) ||| bo
    EncodesTriPacked 16 15 256 (-8) (-8) (flipCell g (ex, ey)) fst := by
  dsimp only
  let exN := (ex + 8).toNat
  let eyN := (ey + 8).toNat
  let ke := eyN * 16 + exN
  have hke_lt : ke < 240 := by dsimp [ke, exN, eyN]; omega
  have hre := fcReadPacked_sound henc (dx := exN) (dy := eyN) (by omega) (by omega)
  have hcx : -8 + (exN : Int) = ex := by dsimp [exN]; omega
  have hcy : -8 + (eyN : Int) = ey := by dsimp [eyN]; omega
  rw [hcx, hcy] at hre
  have hle2 := fcReadPacked_le2 st ke
  intro dx dy hdx hdy
  let idx := dy * 16 + dx
  have hlt : idx < 240 := by omega
  have hfm : (mkFullMask 16 15).testBit idx = true := by rw [mkFullMask_testBit]; simp [hlt]
  have he := henc dx dy hdx hdy
  have hle2' : fcReadPacked st ((ey + 8).toNat * 16 + (ex + 8).toNat) ≤ 2 := hle2
  have hv01 : fcReadPacked st ((ey + 8).toNat * 16 + (ex + 8).toNat) = 1 ∨
      fcReadPacked st ((ey + 8).toNat * 16 + (ex + 8).toNat) = 0 := by omega
  rcases hv01 with hv1 | hv0
  · simp only [hv1, beq_self_eq_true, ↓reduceIte]
    have hgt : g (ex, ey) = true := hre.1 hv1
    constructor
    · intro ho
      dsimp only [idx, ke, exN, eyN] at hfm ⊢
      rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
        testBit_one_shl, testBit_one_shl] at ho
      have hne_hi : dy * 16 + dx ≠ 256 + ((ey + 8).toNat * 16 + (ex + 8).toNat) := by omega
      simp only [hne_hi, decide_false, Bool.or_false] at ho
      by_cases heq : dy * 16 + dx = (ey + 8).toNat * 16 + (ex + 8).toNat
      · simp [heq] at ho
      · simp only [heq, decide_false, Bool.and_false, Bool.xor_false] at ho
        have hne_c : (-8 + (dx : Int), -8 + (dy : Int)) ≠ (ex, ey) := by
          intro h; apply heq; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega
        simp only [flipCell, hne_c, ↓reduceIte]
        exact he.1 (by rw [Nat.testBit_and, ho, hfm]; rfl)
    · intro hz
      dsimp only [idx, ke, exN, eyN] at hfm ⊢
      rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_and, testBit_one_shl, testBit_one_shl] at hz
      have hne_lo : 256 + (dy * 16 + dx) ≠ (ey + 8).toNat * 16 + (ex + 8).toNat := by omega
      simp only [hne_lo, decide_false, Bool.and_false, Bool.xor_false] at hz
      by_cases heq : dy * 16 + dx = (ey + 8).toNat * 16 + (ex + 8).toNat
      · have hceq : (-8 + (dx : Int), -8 + (dy : Int)) = (ex, ey) := by ext <;> omega
        rw [hceq]; simp [flipCell, hgt]
      · have hne2 : 256 + (dy * 16 + dx) ≠ 256 + ((ey + 8).toNat * 16 + (ex + 8).toNat) := by omega
        simp only [hne2, decide_false, Bool.or_false] at hz
        have hne_c : (-8 + (dx : Int), -8 + (dy : Int)) ≠ (ex, ey) := by
          intro h; apply heq; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega
        simp only [flipCell, hne_c, ↓reduceIte]
        exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, hz, hfm]; rfl)
  · have h01 : ((0 : Nat) == 1) = false := rfl
    simp only [hv0, h01, Bool.false_eq_true, ↓reduceIte]
    have hgf : g (ex, ey) = false := hre.2 hv0
    constructor
    · intro ho
      dsimp only [idx, ke, exN, eyN] at hfm ⊢
      rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
        testBit_one_shl, testBit_one_shl] at ho
      have hne_hi : dy * 16 + dx ≠ 256 + ((ey + 8).toNat * 16 + (ex + 8).toNat) := by omega
      simp only [hne_hi, decide_false, Bool.and_false, Bool.xor_false] at ho
      by_cases heq : dy * 16 + dx = (ey + 8).toNat * 16 + (ex + 8).toNat
      · have hceq : (-8 + (dx : Int), -8 + (dy : Int)) = (ex, ey) := by ext <;> omega
        rw [hceq]; simp [flipCell, hgf]
      · simp only [heq, decide_false, Bool.or_false] at ho
        have hne_c : (-8 + (dx : Int), -8 + (dy : Int)) ≠ (ex, ey) := by
          intro h; apply heq; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega
        simp only [flipCell, hne_c, ↓reduceIte]
        exact he.1 (by rw [Nat.testBit_and, ho, hfm]; rfl)
    · intro hz
      dsimp only [idx, ke, exN, eyN] at hfm ⊢
      rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_and, testBit_one_shl, testBit_one_shl] at hz
      have hne_lo : 256 + (dy * 16 + dx) ≠ (ey + 8).toNat * 16 + (ex + 8).toNat := by omega
      simp only [hne_lo, decide_false, Bool.or_false] at hz
      by_cases heq : dy * 16 + dx = (ey + 8).toNat * 16 + (ex + 8).toNat
      · have h2eq : 256 + (dy * 16 + dx) = 256 + ((ey + 8).toNat * 16 + (ex + 8).toNat) := by omega
        simp [h2eq] at hz
      · have hne2 : 256 + (dy * 16 + dx) ≠ 256 + ((ey + 8).toNat * 16 + (ex + 8).toNat) := by omega
        simp only [hne2, decide_false, Bool.and_false, Bool.xor_false] at hz
        have hne_c : (-8 + (dx : Int), -8 + (dy : Int)) ≠ (ex, ey) := by
          intro h; apply heq; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega
        simp only [flipCell, hne_c, ↓reduceIte]
        exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, hz, hfm]; rfl)

private theorem checkED4TreePacked_sound (tr : ED4Tree) :
    ∀ (st : Nat) (g : Grid),
      checkED4TreePacked tr st = true →
      (∀ x y : Int, g (1 - x, y) = g (x, y)) →
      (∀ x y : Int, g (x, 1 - y) = g (x, y)) →
      (∀ x y : Int, g (y, x) = g (x, y)) →
      EncodesTriPacked 16 15 256 (-8) (-8) g st →
      evolve g 3 (0, 0) = true →
      (∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
       ∀ qx qy : Int, -1 ≤ qx → qx ≤ 1 → -1 ≤ qy → qy ≤ 1 →
         evolve (flipCell g (ex, ey)) 3 (qx, qy) = evolve g 3 (qx, qy)) →
      False := by
  induction tr with
  | dead =>
    intro st g hok _ _ _ henc hlive _
    unfold checkED4TreePacked at hok; simp only [beq_iff_eq] at hok
    have hs := ed4Evolve3PackedAt_sound henc (qx := 0) (qy := 0) (by omega) (by omega) (by omega) (by omega)
    have hf := hs.2 hok; rw [hlive] at hf; cases hf
  | hl ex ey qx qy =>
    intro st g hok _ _ _ henc _ hheal
    unfold checkED4TreePacked at hok; dsimp only at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hex1, hex2⟩, hey1⟩, hey2⟩, hqx1⟩, hqx2⟩, hqy1⟩, hqy2⟩, hne2, ⟨hv0, hvf⟩, hne⟩
    have hs0 := ed4Evolve3PackedAt_sound henc hqx1 hqx2 hqy1 hqy2
    have hfl_enc := encodesTriPacked_flipCell henc hex1 hex2 hey1 hey2 hne2
    dsimp only at hfl_enc
    let ke := (ey + 8).toNat * 16 + (ex + 8).toNat
    let ve := fcReadPacked st ke
    let bo := 1 <<< ke
    let bz := 1 <<< (256 + ke)
    let fst := if ve = 1 then (st ^^^ (st &&& bo)) ||| bz else (st ^^^ (st &&& bz)) ||| bo
    have hfl_enc' : EncodesTriPacked 16 15 256 (-8) (-8) (flipCell g (ex, ey)) fst := by
      simpa only [fst, ve, bo, bz, ke, beq_iff_eq] using hfl_enc
    have hsf_raw : triSoundAt (if fst = 0 then ed4Evolve3PackedAt 0 qx qy else ed4Evolve3PackedAt fst qx qy)
        (evolve (flipCell g (ex, ey)) 3 (qx, qy)) := by
      by_cases h0f : fst = 0
      · simp only [h0f, ↓reduceIte]
        have hfl0 : EncodesTriPacked 16 15 256 (-8) (-8) (flipCell g (ex, ey)) 0 := by rwa [h0f] at hfl_enc'
        exact ed4Evolve3PackedAt_sound hfl0 hqx1 hqx2 hqy1 hqy2
      · simp only [h0f, ↓reduceIte]
        exact ed4Evolve3PackedAt_sound hfl_enc' hqx1 hqx2 hqy1 hqy2
    rw [hheal ex ey hex1 hex2 hey1 hey2 qx qy hqx1 hqx2 hqy1 hqy2] at hsf_raw
    rcases hv0 with h0 | h0 <;> rcases hvf with hf | hf
    · exact hne (h0.trans hf.symm)
    · have a := hs0.2 h0; have b := hsf_raw.1 hf; rw [a] at b; cases b
    · have a := hs0.1 h0; have b := hsf_raw.2 hf; rw [a] at b; cases b
    · exact hne (h0.trans hf.symm)
  | br v l r ihl ihr =>
    intro st g hok hsx hsy hsw henc hlive hheal
    unfold checkED4TreePacked at hok; dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hvlt, hl, hr⟩
    have hm_lt := ed4OrbitSwarMask_lt v hvlt
    cases hv : g (ed4Rep v) with
    | false =>
      apply ihl (st ||| (ed4OrbitSwarMask v <<< 256)) g hl hsx hsy hsw ?_ hlive hheal
      intro dx dy hdx hdy
      have hlt : dy * 16 + dx < 240 := by omega
      have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
      have he := henc dx dy hdx hdy
      constructor
      · intro ho
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft] at ho
        have hlt256 : ¬ (256 ≤ dy * 16 + dx) := by omega
        simp only [hlt256, decide_false, Bool.false_and, Bool.or_false] at ho
        exact he.1 (by rw [Nat.testBit_and, ho, hfm]; rfl)
      · intro hz
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] at hz
        have hge256 : 256 ≤ 256 + (dy * 16 + dx) := by omega
        have hsub : 256 + (dy * 16 + dx) - 256 = dy * 16 + dx := by omega
        simp only [hge256, decide_true, Bool.true_and, hsub] at hz
        rcases Bool.or_eq_true _ _ |>.mp hz with hz1 | hz2
        · exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, hz1, hfm]; rfl)
        · rw [ed4OrbitSwarMask_spec v dx dy hvlt hdx hdy, decide_eq_true_eq] at hz2
          rcases hz2 with ⟨hx1, hx2, hy1, hy2, hidx_eq⟩
          rw [ed4_orbit_eq hsx hsy hsw hx1 hx2 hy1 hy2, hidx_eq]; exact hv
    | true =>
      apply ihr (st ||| ed4OrbitSwarMask v) g hr hsx hsy hsw ?_ hlive hheal
      intro dx dy hdx hdy
      have hlt : dy * 16 + dx < 240 := by omega
      have hfm : (mkFullMask 16 15).testBit (dy * 16 + dx) = true := by rw [mkFullMask_testBit]; simp [hlt]
      have he := henc dx dy hdx hdy
      constructor
      · intro ho
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_or] at ho
        rcases Bool.or_eq_true _ _ |>.mp ho with ho1 | ho2
        · exact he.1 (by rw [Nat.testBit_and, ho1, hfm]; rfl)
        · rw [ed4OrbitSwarMask_spec v dx dy hvlt hdx hdy, decide_eq_true_eq] at ho2
          rcases ho2 with ⟨hx1, hx2, hy1, hy2, hidx_eq⟩
          rw [ed4_orbit_eq hsx hsy hsw hx1 hx2 hy1 hy2, hidx_eq]; exact hv
      · intro hz
        rw [Nat.testBit_and, hfm, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or] at hz
        have hm_hi : (ed4OrbitSwarMask v).testBit (256 + (dy * 16 + dx)) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp only [hm_hi, Bool.or_false] at hz
        exact he.2 (by rw [Nat.testBit_and, Nat.testBit_shiftRight, hz, hfm]; rfl)

/-- **主定理 4A（非真空偶中心 `D₄` 对称 `T = 3, R = 2` 自修复不可能定理）**：
    对任意关于 `(1/2, 1/2)` 具有偶中心 `D₄` 对称的格局 `g`（绝非真空：2×2 方块、池塘等 1,888 种构型皆满足 `g₃(0,0)=true`！），
    不可能同时满足 `evolve g 3 (0, 0) = true` 且 `[-2, 2]²` 内全部 25 个单点翻转均保持 `[-1, 1]²` 在 `t = 3` 不变！ -/
theorem no_3step_evenD4_R2_selfHealing (g : Grid)
    (hsx : ∀ x y : Int, g (1 - x, y) = g (x, y))
    (hsy : ∀ x y : Int, g (x, 1 - y) = g (x, y))
    (hsw : ∀ x y : Int, g (y, x) = g (x, y))
    (hlive : evolve g 3 (0, 0) = true) :
    ¬ (∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
       ∀ qx qy : Int, -1 ≤ qx → qx ≤ 1 → -1 ≤ qy → qy ≤ 1 →
         evolve (flipCell g (ex, ey)) 3 (qx, qy) = evolve g 3 (qx, qy)) := by
  intro hheal
  have h0 : EncodesTriPacked 16 15 256 (-8) (-8) g 0 := fun _ _ _ _ =>
    ⟨fun h => by simp at h, fun h => by simp at h⟩
  exact checkED4TreePacked_sound ed4T3R2Tree 0 g ed4T3R2_ok hsx hsy hsw h0 hlive hheal

/-- **非真空性证明（`2×2` 方块 `[0, 1]²` 是偶中心 `D₄` 且 `evolve block 3 (0,0) = true` 的显式见证）**：
    与奇中心 `D₄`（因 `deg(0,0) ∈ {0,4,8}` 强制 `evolve g t (0,0) = false` 而真空成立）形成严格对照！ -/
theorem evenD4_live_g3_nontrivial :
    ∃ g : Grid,
      (∀ x y : Int, g (1 - x, y) = g (x, y)) ∧
      (∀ x y : Int, g (x, 1 - y) = g (x, y)) ∧
      (∀ x y : Int, g (y, x) = g (x, y)) ∧
      evolve g 3 (0, 0) = true := by
  let blk : Grid := fun p => decide ((p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))
  have hsl : step blk = blk := by
    funext ⟨x, y⟩
    by_cases h1 : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)
    · rcases h1 with ⟨hx, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · have hblk : blk (x, y) = false := decide_eq_false h1
      have hstep : step blk (x, y) = false := by
        by_cases hnear : -1 ≤ x ∧ x ≤ 2 ∧ -1 ≤ y ∧ y ≤ 2
        · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
          have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | (exfalso; exact h1 (by omega)) | decide
        · apply step_uniform_neighborhood blk (x, y) false
          intro dx dy a1 a2 a3 a4
          simp only [blk, coordAdd, decide_eq_false_iff_not]; omega
      rw [hstep, hblk]
  refine ⟨blk, ?_, ?_, ?_, ?_⟩
  · intro x y; simp only [blk]; by_cases h : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)
    · have h' : (1 - x = 0 ∨ 1 - x = 1) ∧ (y = 0 ∨ y = 1) := by omega
      simp [h, h']
    · have h' : ¬ ((1 - x = 0 ∨ 1 - x = 1) ∧ (y = 0 ∨ y = 1)) := by omega
      simp [h, h']
  · intro x y; simp only [blk]; by_cases h : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)
    · have h' : (x = 0 ∨ x = 1) ∧ (1 - y = 0 ∨ 1 - y = 1) := by omega
      simp [h, h']
    · have h' : ¬ ((x = 0 ∨ x = 1) ∧ (1 - y = 0 ∨ 1 - y = 1)) := by omega
      simp [h, h']
  · intro x y; simp only [blk]; by_cases h : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)
    · simp [h]
    · have h' : ¬ ((y = 0 ∨ y = 1) ∧ (x = 0 ∨ x = 1)) := fun ⟨a, b⟩ => h ⟨b, a⟩
      simp only [decide_eq_false h, decide_eq_false h']
  · rw [evolve_sl_eq hsl 3]; decide

/-! ### 第四部分 B：全局 `∀ e ∈ ℤ²` 2-细胞 `T = 3` 纠错门显式见证（证明一般无周期 `T = 3` 不可能定理必要求 `|Q| ≥ 3`！） -/

/-- 28 活细胞 `9×9` 全局 2-细胞 `T = 3` 见证行位板（`y = -4..4`，位 `0..8` 对应 `x = -4..4`）。 -/
def t3Q2WitnessRows : List Nat := [0, 238, 98, 252, 224, 426, 268, 128, 0]

/-- 全局 2-细胞 `T = 3` 纠错门见证格局 `Q = {(0, 0), (1, 0)}`。 -/
def t3Q2WitnessGrid : Grid :=
  fun p =>
    if -4 ≤ p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4 then
      bitK (t3Q2WitnessRows.getD (p.2 + 4).toNat 0) (p.1 + 4).toNat
    else false

private def t3Q2BaseSwar : Nat :=
  (0 <<< 0) ||| (238 <<< 10) ||| (98 <<< 20) ||| (252 <<< 30) ||| (224 <<< 40) |||
  (426 <<< 50) ||| (268 <<< 60) ||| (128 <<< 70) ||| (0 <<< 80)

private def t3Q2Mask1 : Nat :=
  -- `dx ∈ 1..8, dy ∈ 1..7` on `stride = 10, H = 9` (90 bits)
  (0x1fe <<< 10) ||| (0x1fe <<< 20) ||| (0x1fe <<< 30) ||| (0x1fe <<< 40) |||
  (0x1fe <<< 50) ||| (0x1fe <<< 60) ||| (0x1fe <<< 70)

private def t3Q2Mask2 : Nat :=
  -- `dx ∈ 2..7, dy ∈ 2..6` on `stride = 10, H = 9`
  (0x0fc <<< 20) ||| (0x0fc <<< 30) ||| (0x0fc <<< 40) ||| (0x0fc <<< 50) ||| (0x0fc <<< 60)

private def t3Q2B0 (ex ey : Int) : Nat :=
  if -4 ≤ ex && ex ≤ 4 && -4 ≤ ey && ey ≤ 4 then
    t3Q2BaseSwar ^^^ (1 <<< ((ey + 4).toNat * 10 + (ex + 4).toNat))
  else t3Q2BaseSwar

private def checkT3Q2Flip (ex ey : Int) : Bool :=
  let b0 := t3Q2B0 ex ey
  let b1 := swarStepRaw 10 t3Q2Mask1 b0
  let b2 := swarStepRaw 10 t3Q2Mask2 b1
  let b3 := swarStepRaw 10 ((1 <<< 44) ||| (1 <<< 45)) b2
  b3.testBit 44 && !b3.testBit 45

private theorem t3Q2Base_check :
    (List.range 9).all (fun y =>
      (List.range 10).all fun x =>
        t3Q2BaseSwar.testBit (y * 10 + x) ==
          (if x < 9 then bitK (t3Q2WitnessRows.getD y 0) x else false)) = true := rfl

private theorem t3Q2Mask1_check :
    (List.range 9).all (fun y =>
      (List.range 10).all fun x =>
        t3Q2Mask1.testBit (y * 10 + x) == decide (1 ≤ x ∧ x ≤ 8 ∧ 1 ≤ y ∧ y ≤ 7)) = true := rfl

private theorem t3Q2Mask2_check :
    (List.range 9).all (fun y =>
      (List.range 10).all fun x =>
        t3Q2Mask2.testBit (y * 10 + x) == decide (2 ≤ x ∧ x ≤ 7 ∧ 2 ≤ y ∧ y ≤ 6)) = true := rfl

private theorem t3Q2_all81_ok :
    checkT3Q2Flip 99 99 &&
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int).all (fun ex =>
      ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int).all fun ey => checkT3Q2Flip ex ey) = true := rfl

private theorem checkT3Q2Flip_sound (ex ey : Int)
    (hdom : (ex = 99 ∧ ey = 99) ∨ (-4 ≤ ex ∧ ex ≤ 4 ∧ -4 ≤ ey ∧ ey ≤ 4))
    (hok : checkT3Q2Flip ex ey = true) :
    evolve (flipCell t3Q2WitnessGrid (ex, ey)) 3 (0, 0) = true ∧
    evolve (flipCell t3Q2WitnessGrid (ex, ey)) 3 (1, 0) = false := by
  let G0 : Grid := flipCell t3Q2WitnessGrid (ex, ey)
  have hbase_tb : ∀ x y : Nat, x < 10 → y < 9 →
      t3Q2WitnessGrid (-4 + (x : Int), -4 + (y : Int)) = t3Q2BaseSwar.testBit (y * 10 + x) := by
    intro x y hx hy
    have hc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp t3Q2Base_check y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx))
    rw [hc]; unfold t3Q2WitnessGrid
    by_cases hx9 : x < 9
    · have hin : -4 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 4 ∧ -4 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 4 := by omega
      have h1 : (-4 + (y : Int) + 4).toNat = y := by omega
      have h2 : (-4 + (x : Int) + 4).toNat = x := by omega
      simp [hx9, hin, h1, h2]
    · have hout : ¬ (-4 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 4 ∧ -4 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 4) := by omega
      simp [hx9, hout]
  have h0 : ∀ x y : Nat, x < 10 → y < 9 → G0 (-4 + (x : Int), -4 + (y : Int)) = (t3Q2B0 ex ey).testBit (y * 10 + x) := by
    intro x y hx hy
    unfold t3Q2B0
    rcases hdom with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · have hc : (decide (-4 ≤ (99 : Int)) && decide ((99 : Int) ≤ 4) && decide (-4 ≤ (99 : Int)) && decide ((99 : Int) ≤ 4)) = false := rfl
      have hne : (-4 + (x : Int), -4 + (y : Int)) ≠ (99, 99) := by intro h; simp at h; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, G0, flipCell, hne]; exact hbase_tb x y hx hy
    · have hc : (decide (-4 ≤ ex) && decide (ex ≤ 4) && decide (-4 ≤ ey) && decide (ey ≤ 4)) = true := by simp [h1, h2, h3, h4]
      simp only [hc, ↓reduceIte, Nat.testBit_xor, testBit_one_shl]
      have hiff : (y * 10 + x = (ey + 4).toNat * 10 + (ex + 4).toNat) ↔ ((-4 + (x : Int), -4 + (y : Int)) = (ex, ey)) := by
        constructor
        · intro h; ext <;> omega
        · intro h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h; dsimp only at a b; omega
      unfold G0 flipCell
      by_cases hp : (-4 + (x : Int), -4 + (y : Int)) = (ex, ey)
      · have hidx : y * 10 + x = (ey + 4).toNat * 10 + (ex + 4).toNat := hiff.mpr hp
        rw [hbase_tb x y hx hy]
        simp only [hp, ↓reduceIte, hidx, decide_true]; cases t3Q2BaseSwar.testBit (y * 10 + x) <;> rfl
      · have hidx : y * 10 + x ≠ (ey + 4).toNat * 10 + (ex + 4).toNat := fun h => hp (hiff.mp h)
        simp only [hp, ↓reduceIte, hidx, decide_false, Bool.xor_false]; exact hbase_tb x y hx hy
  let b1 := swarStepRaw 10 t3Q2Mask1 (t3Q2B0 ex ey)
  let G1 : Grid := fun p => if -3 ≤ p.1 ∧ p.1 ≤ 4 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 then step G0 p else false
  have h1 : ∀ x y : Nat, x < 10 → y < 9 → G1 (-4 + (x : Int), -4 + (y : Int)) = b1.testBit (y * 10 + x) := by
    intro x y hx hy
    have hm1 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp t3Q2Mask1_check y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx))
    by_cases hin : 1 ≤ x ∧ x ≤ 8 ∧ 1 ≤ y ∧ y ≤ 7
    · have hsw := swarStepRaw_testBit_local (stride := 10) (H := 9) (activeMask := t3Q2Mask1)
        (x0 := -4) (y0 := -4) (by omega) h0 x y (by omega) (by omega) (by omega) (by omega) (by rw [hm1]; simp [hin])
      have hbox : -3 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 4 ∧ -3 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 3 := by omega
      simp only [G1, hbox]; exact hsw.symm
    · have hbox : ¬ (-3 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 4 ∧ -3 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 3) := by omega
      have hm0 : t3Q2Mask1.testBit (y * 10 + x) = false := by rw [hm1]; exact decide_eq_false hin
      simp only [G1, hbox, ↓reduceIte, b1, swarStepRaw, Nat.testBit_and, Nat.testBit_xor, hm0, Bool.and_false, Bool.xor_false]
  let b2 := swarStepRaw 10 t3Q2Mask2 b1
  let G2 : Grid := fun p => if -2 ≤ p.1 ∧ p.1 ≤ 3 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then step G1 p else false
  have h2 : ∀ x y : Nat, x < 10 → y < 9 → G2 (-4 + (x : Int), -4 + (y : Int)) = b2.testBit (y * 10 + x) := by
    intro x y hx hy
    have hm2 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp t3Q2Mask2_check y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx))
    by_cases hin : 2 ≤ x ∧ x ≤ 7 ∧ 2 ≤ y ∧ y ≤ 6
    · have hsw := swarStepRaw_testBit_local (stride := 10) (H := 9) (activeMask := t3Q2Mask2)
        (x0 := -4) (y0 := -4) (by omega) h1 x y (by omega) (by omega) (by omega) (by omega) (by rw [hm2]; simp [hin])
      have hbox : -2 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 3 ∧ -2 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 2 := by omega
      simp only [G2, hbox]; exact hsw.symm
    · have hbox : ¬ (-2 ≤ -4 + (x : Int) ∧ -4 + (x : Int) ≤ 3 ∧ -2 ≤ -4 + (y : Int) ∧ -4 + (y : Int) ≤ 2) := by omega
      have hm0 : t3Q2Mask2.testBit (y * 10 + x) = false := by rw [hm2]; exact decide_eq_false hin
      simp only [G2, hbox, ↓reduceIte, b2, swarStepRaw, Nat.testBit_and, Nat.testBit_xor, hm0, Bool.and_false, Bool.xor_false]
  let b3 := swarStepRaw 10 ((1 <<< 44) ||| (1 <<< 45)) b2
  have h3_0 : b3.testBit 44 = step G2 (0, 0) :=
    swarStepRaw_testBit_local (stride := 10) (H := 9) (activeMask := (1 <<< 44) ||| (1 <<< 45))
      (x0 := -4) (y0 := -4) (by omega) h2 4 4 (by omega) (by omega) (by omega) (by omega) rfl
  have h3_1 : b3.testBit 45 = step G2 (1, 0) :=
    swarStepRaw_testBit_local (stride := 10) (H := 9) (activeMask := (1 <<< 44) ||| (1 <<< 45))
      (x0 := -4) (y0 := -4) (by omega) h2 5 4 (by omega) (by omega) (by omega) (by omega) rfl
  have hg2_eq : ∀ p : Coord, -2 ≤ p.1 → p.1 ≤ 3 → -2 ≤ p.2 → p.2 ≤ 2 → G2 p = step (step G0) p := by
    intro ⟨px, py⟩ a1 a2 a3 a4
    have hbox : -2 ≤ px ∧ px ≤ 3 ∧ -2 ≤ py ∧ py ≤ 2 := ⟨a1, a2, a3, a4⟩
    simp only [G2, hbox]
    apply step_local_agree'
    intro ⟨dx, dy⟩ ⟨c1, c2, c3, c4⟩
    have hbox1 : -3 ≤ (coordAdd (px, py) (dx, dy)).1 ∧ (coordAdd (px, py) (dx, dy)).1 ≤ 4 ∧
                 -3 ≤ (coordAdd (px, py) (dx, dy)).2 ∧ (coordAdd (px, py) (dx, dy)).2 ≤ 3 := by
      simp [coordAdd]; omega
    simp [G1, hbox1]
  have hs0 : step G2 (0, 0) = evolve G0 3 (0, 0) := by
    change step G2 (0, 0) = step (step (step G0)) (0, 0)
    apply step_local_agree'; intro ⟨dx, dy⟩ ⟨c1, c2, c3, c4⟩
    exact hg2_eq _ (by simp [coordAdd]; omega) (by simp [coordAdd]; omega) (by simp [coordAdd]; omega) (by simp [coordAdd]; omega)
  have hs1 : step G2 (1, 0) = evolve G0 3 (1, 0) := by
    change step G2 (1, 0) = step (step (step G0)) (1, 0)
    apply step_local_agree'; intro ⟨dx, dy⟩ ⟨c1, c2, c3, c4⟩
    exact hg2_eq _ (by simp [coordAdd]; omega) (by simp [coordAdd]; omega) (by simp [coordAdd]; omega) (by simp [coordAdd]; omega)
  unfold checkT3Q2Flip at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  exact ⟨by rw [← hs0, ← h3_0]; exact hok.1, by rw [← hs1, ← h3_1]; exact hok.2⟩

/-- **主定理 4B（全局 `∀ e ∈ ℤ²` 2-细胞 `T = 3` 1-比特纠错门显式见证）**：
    存在显式 28-活细胞有限格局 `t3Q2WitnessGrid`，满足 `evolve g 3 (0, 0) = true` 且 `evolve g 3 (1, 0) = false`，
    并且对**全平面 `ℤ²` 上的一切单点翻转 `e : Coord`**（包含全部 81 个光锥内翻转与一切光锥外翻转），
    均同时保持 `(0, 0)` 存活且 `(1, 0)` 死亡！
    由此严格证明：任何一般无周期 2D `T = 3` 自修复不可能定理在目标集合大小上必须满足 `|Q| ≥ 3`！ -/
theorem t3_2cell_global_witness_exists :
    evolve t3Q2WitnessGrid 3 (0, 0) = true ∧
    evolve t3Q2WitnessGrid 3 (1, 0) = false ∧
    ∀ e : Coord,
      evolve (flipCell t3Q2WitnessGrid e) 3 (0, 0) = true ∧
      evolve (flipCell t3Q2WitnessGrid e) 3 (1, 0) = false := by
  rcases Bool.and_eq_true _ _ |>.mp t3Q2_all81_ok with ⟨h99, h81⟩
  have hbase99 := checkT3Q2Flip_sound 99 99 (Or.inl ⟨rfl, rfl⟩) h99
  have hbase : evolve t3Q2WitnessGrid 3 (0, 0) = true ∧ evolve t3Q2WitnessGrid 3 (1, 0) = false := by
    have ha0 : evolve t3Q2WitnessGrid 3 (0, 0) = evolve (flipCell t3Q2WitnessGrid (99, 99)) 3 (0, 0) := by
      apply evolve_local_agree'; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      have hne : coordAdd (0, 0) (dx, dy) ≠ (99, 99) := by intro h; simp [coordAdd] at h; omega
      simp only [flipCell, hne, ↓reduceIte]
    have ha1 : evolve t3Q2WitnessGrid 3 (1, 0) = evolve (flipCell t3Q2WitnessGrid (99, 99)) 3 (1, 0) := by
      apply evolve_local_agree'; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      have hne : coordAdd (1, 0) (dx, dy) ≠ (99, 99) := by intro h; simp [coordAdd] at h; omega
      simp only [flipCell, hne, ↓reduceIte]
    rw [ha0, ha1]; exact hbase99
  refine ⟨hbase.1, hbase.2, fun ⟨ex, ey⟩ => ?_⟩
  by_cases hin : -4 ≤ ex ∧ ex ≤ 4 ∧ -4 ≤ ey ∧ ey ≤ 4
  · have hx : ex ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int) := by
      have : ex = -4 ∨ ex = -3 ∨ ex = -2 ∨ ex = -1 ∨ ex = 0 ∨ ex = 1 ∨ ex = 2 ∨ ex = 3 ∨ ex = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : ey ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int) := by
      have : ey = -4 ∨ ey = -3 ∨ ey = -2 ∨ ey = -1 ∨ ey = 0 ∨ ey = 1 ∨ ey = 2 ∨ ey = 3 ∨ ey = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact checkT3Q2Flip_sound ex ey (Or.inr hin) (List.all_eq_true.mp (List.all_eq_true.mp h81 ex hx) ey hy)
  · have ha0 : evolve (flipCell t3Q2WitnessGrid (ex, ey)) 3 (0, 0) = evolve t3Q2WitnessGrid 3 (0, 0) := by
      apply evolve_local_agree'; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      have hne : coordAdd (0, 0) (dx, dy) ≠ (ex, ey) := by intro h; simp [coordAdd] at h; omega
      simp only [flipCell, hne, ↓reduceIte]
    have ha1 : evolve (flipCell t3Q2WitnessGrid (ex, ey)) 3 (1, 0) = evolve t3Q2WitnessGrid 3 (1, 0) := by
      apply evolve_local_agree'; intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
      have hne : coordAdd (1, 0) (dx, dy) ≠ (ex, ey) := by intro h; simp [coordAdd] at h; omega
      simp only [flipCell, hne, ↓reduceIte]
    rw [ha0, ha1]; exact hbase

end IceNineLife
