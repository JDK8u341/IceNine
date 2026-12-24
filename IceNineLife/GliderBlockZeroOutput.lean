/-
  IceNineLife/GliderBlockZeroOutput.lean

  **全平面 `ℤ²` 滑翔机-方块（`Glider + Block`）碰撞零输出完备分类定理（`μ_Block = 0`）**
  （100% 纯核心 Lean 4 内核 `rfl` + 通用 SWAR 位板验证，零外部信任、零自定义公理）：

  针对核心问题 3（`Bernoulli(p)` 随机汤在低密度极限下的演化与滑翔机淬灭机制），本模块对全平面 `ℤ²` 上
  **任意** 4 种对角飞行方向（`D₄` 对称）、**任意**初始相位 `ph : ℕ`、**任意**轨道偏移 `d = x₀ - y₀ ∈ ℤ`、
  **任意**方块位置 `v ∈ ℤ²` 的入站 `Glider + Block` 系统建立完整的解析 + 纯内核位板分类定理：

  1. **通用解析掩码可靠性定理（`validSwarMasks_mk`）**：
     对任意矩形尺寸 `stride ≥ 5, H ≥ 5`，纯代数证明 `mkActiveMask stride H` 与 `mkInnerBorderMask stride H`
     严格满足 `ValidSwarMasks stride H`，无需按位穷举即可复用于任意尺寸 SWAR 位板（含 `24×24`, `26×26`, `54×54`）。
  2. **无限轨道簇永久错失定理（`gliderBlock_far_miss_all_time`）**：
     对所有轨道 `d ≤ -7` 或 `d ≥ 8`（或已越过方块 `x₀ ≥ 4 ∨ y₀ ≥ 4`），解析证明滑翔机在一切时刻 `t : ℕ`
     与方块保持 `L_∞ ≥ 3`，永不发生相互作用。
  3. **两条擦边轨道永久错失定理（`gliderBlock_grazing_miss_all_time`）**：
     对仅有的两条 `min L_∞ = 2` 擦边轨道 `d ∈ {-6, 7}`，由 `26×26` SWAR 纯内核验真滑翔机在 `40` 步内
     完好穿过方块并进入永久 `L_∞ ≥ 3` 区域，全时间 `∀ t : ℕ` 严格无相互作用。
  4. **全部 12 条撞击轨道（全部 48 种相位×轨道组合）零输出定型主定理（`gliderBlock_hit_all12_settle_zero_gliders`）**：
     经精确相位对齐与 `L_∞ ≥ 3` 逼近归约至 12 个标准接触初态，纯内核 SWAR（`24×24` 及 `54×54`）
     验证全部 12 条撞击轨道（`-5 ≤ d ≤ 6`）均在至多 `186` 步内永久锁死为周期-2 有界灰烬
     （`∀ t ≥ T, evolve G (t + 2) = evolve G t`，支撑恒含于 `[-25, 24]²`），**严格输出 0 只滑翔机（`μ_Block = 0`）**；
     其中中心 6 条轨道（`-2 ≤ d ≤ 3`，即 `6/12 = 50%`）甚至彻底双双湮灭为空格局 `∅`！
  5. **全方向、全位置、全轨道通用二分主定理（`gliderBlock_universal_dichotomy`）**：
     经 `D₄` 群与平移群推广至全平面 `ℤ²` 任意方块位置与任意入射方向。
-/

import IceNineLife.SmallPClusterExpansion

namespace IceNineLife

/-! ## 一、通用尺寸 `stride × H` 的 SWAR 掩码解析可靠性与通用步进引理 -/

private theorem testBit_two_pow_sub_one (n k : Nat) :
    ((1 <<< n) - 1).testBit k = decide (k < n) := by
  have hpow : (1 <<< n) = 2 ^ n := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow]
  exact Nat.testBit_two_pow_sub_one n k

private theorem mkActiveMask_go_testBit (stride H : Nat) (hs : stride ≥ 5) :
    ∀ (m acc k : Nat),
      (mkActiveMask.go stride H (((1 <<< (stride - 2)) - 1) <<< 1) m acc).testBit k =
        (acc.testBit k ||
         decide (k < m * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                 1 ≤ k % stride ∧ k % stride + 1 < stride))
  | 0, acc, k => by
    unfold mkActiveMask.go; simp
  | y + 1, acc, k => by
    unfold mkActiveMask.go
    rw [mkActiveMask_go_testBit stride H hs y _ k]
    have hstr_pos : 0 < stride := by omega
    have hrow : ((((1 <<< (stride - 2)) - 1) <<< 1) <<< (y * stride)).testBit k =
        decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : k ≥ y * stride
      · have hge' : y * stride ≤ k := hge
        simp only [decide_eq_true hge', Bool.true_and]
        rw [Nat.testBit_shiftLeft]
        by_cases hge1 : 1 ≤ k - y * stride
        · simp only [decide_eq_true hge1, Bool.true_and, testBit_two_pow_sub_one]
          apply decide_eq_decide.mpr
          have hdivmod : k = (k / stride) * stride + k % stride := by
            have := Nat.div_add_mod k stride; rw [Nat.mul_comm] at this; omega
          have hmodlt : k % stride < stride := Nat.mod_lt k hstr_pos
          constructor
          · intro hlt
            have h1 : k - y * stride < stride - 1 := by omega
            have hlt_up : k < (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
            have hq : k / stride = y := by
              have hlo : y ≤ k / stride := (Nat.le_div_iff_mul_le hstr_pos).mpr hge'
              have hhi : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hlt_up
              omega
            refine ⟨hq, ?_, ?_⟩
            · rw [hq] at hdivmod; omega
            · rw [hq] at hdivmod; omega
          · rintro ⟨hq, hm1, hm2⟩
            rw [hq] at hdivmod; omega
        · simp only [decide_eq_false hge1, Bool.false_and]
          symm; apply decide_eq_false
          rintro ⟨hq, hm1, _⟩
          have hdivmod : k = (k / stride) * stride + k % stride := by
            have := Nat.div_add_mod k stride; rw [Nat.mul_comm] at this; omega
          rw [hq] at hdivmod; omega
      · simp only [decide_eq_false hge, Bool.false_and]
        symm; apply decide_eq_false
        rintro ⟨hq, _, _⟩
        have hmul : y * stride ≤ k := by
          have := Nat.div_mul_le_self k stride; rw [hq] at this; exact this
        exact hge hmul
    by_cases hy : 1 ≤ y ∧ y + 1 < H
    · have hyb : (decide (1 ≤ y) && decide (y + 1 < H)) = true := by
        simp [hy.1, hy.2]
      simp only [hyb, ↓reduceIte, Nat.testBit_or, hrow, Bool.or_assoc]
      congr 1
      cases hL : decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) <;>
        cases hR : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                           1 ≤ k % stride ∧ k % stride + 1 < stride)
      · simp only [Bool.false_or]; symm; apply decide_eq_false
        intro h
        have hlt_q : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr h.1
        by_cases heq : k / stride = y
        · have : decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) = true :=
            decide_eq_true ⟨heq, h.2.2.2.1, h.2.2.2.2⟩
          rw [this] at hL; cases hL
        · have hlt_y : k < y * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
          have : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                         1 ≤ k % stride ∧ k % stride + 1 < stride) = true :=
            decide_eq_true ⟨hlt_y, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
          rw [this] at hR; cases hR
      · simp only [Bool.false_or]; symm; apply decide_eq_true
        have hr := of_decide_eq_true hR
        have hmul : y * stride ≤ (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨Nat.lt_of_lt_of_le hr.1 hmul, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
      · simp only [Bool.true_or]; symm; apply decide_eq_true
        have hl := of_decide_eq_true hL
        have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
        exact ⟨hlt, by omega, by omega, hl.2.1, hl.2.2⟩
      · simp only [Bool.true_or]; symm; apply decide_eq_true
        have hl := of_decide_eq_true hL
        have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
        exact ⟨hlt, by omega, by omega, hl.2.1, hl.2.2⟩
    · have hyb : (decide (1 ≤ y) && decide (y + 1 < H)) = false := by
        by_cases h1 : 1 ≤ y
        · have h2 : ¬(y + 1 < H) := fun h => hy ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hyb, Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h
        have hmul : y * stride ≤ (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨Nat.lt_of_lt_of_le h.1 hmul, h.2⟩
      · intro h
        have hlt_q : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr h.1
        have hne : k / stride ≠ y := by intro heq; apply hy; exact ⟨by omega, by omega⟩
        have hlt_y : k < y * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
        exact ⟨hlt_y, h.2⟩

private theorem mkInnerBorderMask_go_testBit (stride H : Nat) (hs : stride ≥ 5) (hH : H ≥ 5) :
    ∀ (m acc k : Nat),
      (mkInnerBorderMask.go stride H (((1 <<< (stride - 2)) - 1) <<< 1)
         ((1 <<< 1) ||| (1 <<< (stride - 2))) m acc).testBit k =
        (acc.testBit k ||
         decide (k < m * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                 1 ≤ k % stride ∧ k % stride + 1 < stride ∧
                 (k % stride = 1 ∨ k % stride + 2 = stride ∨
                  k / stride = 1 ∨ k / stride + 2 = H)))
  | 0, acc, k => by
    unfold mkInnerBorderMask.go; simp
  | y + 1, acc, k => by
    unfold mkInnerBorderMask.go
    rw [mkInnerBorderMask_go_testBit stride H hs hH y _ k]
    have hstr_pos : 0 < stride := by omega
    have hfull : ((((1 <<< (stride - 2)) - 1) <<< 1) <<< (y * stride)).testBit k =
        decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : k ≥ y * stride
      · simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_shiftLeft]
        by_cases hge1 : 1 ≤ k - y * stride
        · simp only [decide_eq_true hge1, Bool.true_and, testBit_two_pow_sub_one]
          apply decide_eq_decide.mpr
          have hdivmod : k = (k / stride) * stride + k % stride := by
            have := Nat.div_add_mod k stride; rw [Nat.mul_comm] at this; omega
          have hmodlt : k % stride < stride := Nat.mod_lt k hstr_pos
          constructor
          · intro hlt
            have hlt_up : k < (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
            have hq : k / stride = y := by
              have hlo : y ≤ k / stride := (Nat.le_div_iff_mul_le hstr_pos).mpr hge
              have hhi : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hlt_up
              omega
            refine ⟨hq, ?_, ?_⟩ <;> (rw [hq] at hdivmod; omega)
          · rintro ⟨hq, hm1, hm2⟩; rw [hq] at hdivmod; omega
        · simp only [decide_eq_false hge1, Bool.false_and]
          symm; apply decide_eq_false; rintro ⟨hq, hm1, _⟩
          have hdivmod : k = (k / stride) * stride + k % stride := by
            have := Nat.div_add_mod k stride; rw [Nat.mul_comm] at this; omega
          rw [hq] at hdivmod; omega
      · simp only [decide_eq_false hge, Bool.false_and]
        symm; apply decide_eq_false; rintro ⟨hq, _, _⟩
        have := Nat.div_mul_le_self k stride; rw [hq] at this; exact hge this
    have hedge : (((1 <<< 1) ||| (1 <<< (stride - 2))) <<< (y * stride)).testBit k =
        decide (k / stride = y ∧ (k % stride = 1 ∨ k % stride + 2 = stride)) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : k ≥ y * stride
      · simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq,
                   Nat.one_mul, Nat.testBit_two_pow]
        have hdivmod : k = (k / stride) * stride + k % stride := by
          have := Nat.div_add_mod k stride; rw [Nat.mul_comm] at this; omega
        have hmodlt : k % stride < stride := Nat.mod_lt k hstr_pos
        cases h1 : decide (1 = k - y * stride) <;> cases h2 : decide (stride - 2 = k - y * stride)
        · simp only [Bool.false_or]; symm; apply decide_eq_false
          rintro ⟨hq, hm | hm⟩
          · rw [hq] at hdivmod
            have : decide (1 = k - y * stride) = true := decide_eq_true (by omega)
            rw [this] at h1; cases h1
          · rw [hq] at hdivmod
            have : decide (stride - 2 = k - y * stride) = true := decide_eq_true (by omega)
            rw [this] at h2; cases h2
        · simp only [Bool.false_or]; symm; apply decide_eq_true
          have heq := of_decide_eq_true h2
          have hlt_up : k < (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hq : k / stride = y := by
            have hlo : y ≤ k / stride := (Nat.le_div_iff_mul_le hstr_pos).mpr hge
            have hhi : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hlt_up
            omega
          refine ⟨hq, Or.inr ?_⟩; rw [hq] at hdivmod; omega
        · simp only [Bool.true_or]; symm; apply decide_eq_true
          have heq := of_decide_eq_true h1
          have hlt_up : k < (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hq : k / stride = y := by
            have hlo : y ≤ k / stride := (Nat.le_div_iff_mul_le hstr_pos).mpr hge
            have hhi : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hlt_up
            omega
          refine ⟨hq, Or.inl ?_⟩; rw [hq] at hdivmod; omega
        · simp only [Bool.true_or]; symm; apply decide_eq_true
          have heq := of_decide_eq_true h1
          have hlt_up : k < (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hq : k / stride = y := by
            have hlo : y ≤ k / stride := (Nat.le_div_iff_mul_le hstr_pos).mpr hge
            have hhi : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hlt_up
            omega
          refine ⟨hq, Or.inl ?_⟩; rw [hq] at hdivmod; omega
      · simp only [decide_eq_false hge, Bool.false_and]
        symm; apply decide_eq_false; rintro ⟨hq, _⟩
        have := Nat.div_mul_le_self k stride; rw [hq] at this; exact hge this
    by_cases htop : y = 1 ∨ y + 2 = H
    · have htb : ((y == 1) || (y + 2 == H)) = true := by
        rcases htop with h | h <;> simp [h]
      simp only [htb, ↓reduceIte, Nat.testBit_or, hfull, Bool.or_assoc]
      congr 1
      have hltH : y + 1 < H := by rcases htop with h | h <;> omega
      cases hL : decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) <;>
        cases hR : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                           1 ≤ k % stride ∧ k % stride + 1 < stride ∧
                           (k % stride = 1 ∨ k % stride + 2 = stride ∨
                            k / stride = 1 ∨ k / stride + 2 = H))
      · simp only [Bool.false_or]; symm; apply decide_eq_false; intro h
        have hlt_q : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr h.1
        by_cases heq : k / stride = y
        · have : decide (k / stride = y ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride) = true :=
            decide_eq_true ⟨heq, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [this] at hL; cases hL
        · have hlt_y : k < y * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
          have : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                         1 ≤ k % stride ∧ k % stride + 1 < stride ∧
                         (k % stride = 1 ∨ k % stride + 2 = stride ∨
                          k / stride = 1 ∨ k / stride + 2 = H)) = true :=
            decide_eq_true ⟨hlt_y, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          rw [this] at hR; cases hR
      · simp only [Bool.false_or]; symm; apply decide_eq_true
        have hr := of_decide_eq_true hR
        have hmul : y * stride ≤ (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨Nat.lt_of_lt_of_le hr.1 hmul, hr.2⟩
      · simp only [Bool.true_or]; symm; apply decide_eq_true
        have hl := of_decide_eq_true hL
        have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
        refine ⟨hlt, ?_, by omega, hl.2.1, hl.2.2, ?_⟩
        · rcases htop with h | h <;> omega
        · rcases htop with h | h
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      · simp only [Bool.true_or]; symm; apply decide_eq_true
        have hl := of_decide_eq_true hL
        have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
        refine ⟨hlt, ?_, by omega, hl.2.1, hl.2.2, ?_⟩
        · rcases htop with h | h <;> omega
        · rcases htop with h | h
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have htb : ((y == 1) || (y + 2 == H)) = false := by
        have h1 : (y == 1) = false := beq_eq_false_iff_ne.mpr (fun h => htop (Or.inl h))
        have h2 : (y + 2 == H) = false := beq_eq_false_iff_ne.mpr (fun h => htop (Or.inr h))
        simp [h1, h2]
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
      by_cases hmid : 1 < y ∧ y + 2 < H
      · have hmb : (decide (1 < y) && decide (y + 2 < H)) = true := by simp [hmid.1, hmid.2]
        simp only [hmb, ↓reduceIte, Nat.testBit_or, hedge, Bool.or_assoc]
        congr 1
        cases hL : decide (k / stride = y ∧ (k % stride = 1 ∨ k % stride + 2 = stride)) <;>
          cases hR : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                             1 ≤ k % stride ∧ k % stride + 1 < stride ∧
                             (k % stride = 1 ∨ k % stride + 2 = stride ∨
                              k / stride = 1 ∨ k / stride + 2 = H))
        · simp only [Bool.false_or]; symm; apply decide_eq_false; intro h
          have hlt_q : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr h.1
          by_cases heq : k / stride = y
          · have hside : k % stride = 1 ∨ k % stride + 2 = stride := by
              rcases h.2.2.2.2.2 with h1 | h2 | h3 | h4
              · exact Or.inl h1
              · exact Or.inr h2
              · omega
              · omega
            have : decide (k / stride = y ∧ (k % stride = 1 ∨ k % stride + 2 = stride)) = true :=
              decide_eq_true ⟨heq, hside⟩
            rw [this] at hL; cases hL
          · have hlt_y : k < y * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
            have : decide (k < y * stride ∧ 1 ≤ k / stride ∧ k / stride + 1 < H ∧
                           1 ≤ k % stride ∧ k % stride + 1 < stride ∧
                           (k % stride = 1 ∨ k % stride + 2 = stride ∨
                            k / stride = 1 ∨ k / stride + 2 = H)) = true :=
              decide_eq_true ⟨hlt_y, h.2⟩
            rw [this] at hR; cases hR
        · simp only [Bool.false_or]; symm; apply decide_eq_true
          have hr := of_decide_eq_true hR
          have hmul : y * stride ≤ (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨Nat.lt_of_lt_of_le hr.1 hmul, hr.2⟩
        · simp only [Bool.true_or]; symm; apply decide_eq_true
          have hl := of_decide_eq_true hL
          have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
          rcases hl.2 with hm | hm
          · exact ⟨hlt, by omega, by omega, by omega, by omega, Or.inl hm⟩
          · exact ⟨hlt, by omega, by omega, by omega, by omega, Or.inr (Or.inl hm)⟩
        · simp only [Bool.true_or]; symm; apply decide_eq_true
          have hl := of_decide_eq_true hL
          have hlt : k < (y + 1) * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
          rcases hl.2 with hm | hm
          · exact ⟨hlt, by omega, by omega, by omega, by omega, Or.inl hm⟩
          · exact ⟨hlt, by omega, by omega, by omega, by omega, Or.inr (Or.inl hm)⟩
      · have hmb : (decide (1 < y) && decide (y + 2 < H)) = false := by
          by_cases h1 : 1 < y
          · have h2 : ¬(y + 2 < H) := fun h => hmid ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hmb, Bool.false_eq_true, ↓reduceIte]
        congr 1; apply decide_eq_decide.mpr
        constructor
        · intro h
          have hmul : y * stride ≤ (y + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨Nat.lt_of_lt_of_le h.1 hmul, h.2⟩
        · intro h
          have hlt_q : k / stride < y + 1 := (Nat.div_lt_iff_lt_mul hstr_pos).mpr h.1
          have hne : k / stride ≠ y := by
            intro heq
            have h1 : 1 ≤ y := by omega
            have h2 : y + 1 < H := by omega
            by_cases hy1 : y = 1
            · exact htop (Or.inl hy1)
            · by_cases hy2 : y + 2 = H
              · exact htop (Or.inr hy2)
              · exact hmid ⟨by omega, by omega⟩
          have hlt_y : k < y * stride := (Nat.div_lt_iff_lt_mul hstr_pos).mp (by omega)
          exact ⟨hlt_y, h.2⟩

/-- 通用解析 `ValidSwarMasks` 定理：对**任意** `stride ≥ 5, H ≥ 5`，
    `mkActiveMask stride H` 与 `mkInnerBorderMask stride H` 均严格合法！ -/
theorem validSwarMasks_mk (stride H : Nat) (hs : stride ≥ 5) (hH : H ≥ 5) :
    ValidSwarMasks stride H (mkActiveMask stride H) (mkInnerBorderMask stride H) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · unfold mkActiveMask
    rw [mkActiveMask_go_testBit stride H hs H 0 k, Nat.zero_testBit, Bool.false_or]
    apply decide_eq_decide.mpr
    rw [Nat.mul_comm H stride]; omega
  · unfold mkInnerBorderMask
    have hgo := mkInnerBorderMask_go_testBit stride H hs hH H 0 k
    rw [hgo, Nat.zero_testBit, Bool.false_or]
    apply decide_eq_decide.mpr
    rw [Nat.mul_comm H stride]; omega

/-- 无提前清零短路的严格 `T` 步安全位板演化（返回精确第 `T` 步位板，兼容零态与非零周期灰烬）。 -/
def swarIterSafe (stride activeMask innerBorderMask : Nat) : Nat → Nat → Option Nat
  | 0, b => some b
  | n + 1, b =>
    match swarStepSafe stride activeMask innerBorderMask b with
    | none => none
    | some b' => swarIterSafe stride activeMask innerBorderMask n b'

private theorem evolve_add_gb (g : Grid) (m : Nat) :
    ∀ n : Nat, evolve (evolve g m) n = evolve g (m + n)
  | 0 => by simp [evolve]
  | n + 1 => by
    change step (evolve (evolve g m) n) = step (evolve g (m + n))
    rw [evolve_add_gb g m n]

private theorem evolve_succ_step_gb (g : Grid) (n : Nat) :
    evolve g (n + 1) = evolve (step g) n := by
  have h := evolve_add_gb g 1 n
  simpa [evolve, Nat.add_comm] using h.symm

theorem swarIterSafe_sound {stride H activeMask innerBorderMask : Nat} {x0 y0 : Int}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask) :
    ∀ (T b b' : Nat) (G : Grid),
      EncodesBox stride H x0 y0 G b →
      swarIterSafe stride activeMask innerBorderMask T b = some b' →
      EncodesBox stride H x0 y0 (evolve G T) b'
  | 0, b, b', G, henc, h => by
    unfold swarIterSafe at h; injection h with h'; subst h'; exact henc
  | T + 1, b, b', G, henc, h => by
    unfold swarIterSafe at h
    cases hst : swarStepSafe stride activeMask innerBorderMask b with
    | none => rw [hst] at h; cases h
    | some b1 =>
      rw [hst] at h
      have henc1 := swarStepSafe_sound hs hH hvm henc hst
      rw [evolve_succ_step_gb]
      exact swarIterSafe_sound hs hH hvm T b1 b' (step G) henc1 h

/-- 由有限坐标列表在矩形 `[x0, x0+stride-1] × [y0, y0+H-1]` 内构造位板。 -/
def packBoxCoords (stride : Nat) (x0 y0 : Int) (L : List Coord) : Nat :=
  L.foldl (fun acc p => acc ||| (1 <<< ((p.2 - y0).toNat * stride + (p.1 - x0).toNat))) 0

private theorem testBit_packBoxCoords_go (stride : Nat) (x0 y0 : Int)
    (hstr : 0 < stride) :
    ∀ (L : List Coord) (acc k : Nat),
      (∀ p ∈ L, x0 + 2 ≤ p.1 ∧ p.1 < x0 + (stride : Int) - 2 ∧ y0 + 2 ≤ p.2) →
      (L.foldl (fun a p => a ||| (1 <<< ((p.2 - y0).toNat * stride + (p.1 - x0).toNat))) acc).testBit k =
        (acc.testBit k || decide (∃ p ∈ L, (p.2 - y0).toNat * stride + (p.1 - x0).toNat = k))
  | [], acc, k, _ => by simp
  | p :: ps, acc, k, hbd => by
    simp only [List.foldl_cons]
    rw [testBit_packBoxCoords_go stride x0 y0 hstr ps _ k (fun q hq => hbd q (List.mem_cons_of_mem p hq))]
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_assoc]
    congr 1
    cases h1 : decide ((p.2 - y0).toNat * stride + (p.1 - x0).toNat = k) <;>
      cases h2 : decide (∃ q ∈ ps, (q.2 - y0).toNat * stride + (q.1 - x0).toNat = k)
    · simp only [Bool.false_or]; symm; apply decide_eq_false
      rintro ⟨q, hq, hqk⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · have : decide ((q.2 - y0).toNat * stride + (q.1 - x0).toNat = k) = true := decide_eq_true hqk
        rw [this] at h1; cases h1
      · have : decide (∃ q ∈ ps, (q.2 - y0).toNat * stride + (q.1 - x0).toNat = k) = true :=
          decide_eq_true ⟨q, hq', hqk⟩
        rw [this] at h2; cases h2
    · simp only [Bool.false_or]; symm; apply decide_eq_true
      rcases of_decide_eq_true h2 with ⟨q, hq, hqk⟩
      exact ⟨q, List.mem_cons_of_mem p hq, hqk⟩
    · simp only [Bool.true_or]; symm; apply decide_eq_true
      exact ⟨p, List.mem_cons_self, of_decide_eq_true h1⟩
    · simp only [Bool.true_or]; symm; apply decide_eq_true
      exact ⟨p, List.mem_cons_self, of_decide_eq_true h1⟩

theorem encodesBox_eq_grid_any {stride H : Nat} {x0 y0 : Int} {G₁ G₂ : Grid} {b : Nat}
    (h1 : EncodesBox stride H x0 y0 G₁ b) (h2 : EncodesBox stride H x0 y0 G₂ b) : G₁ = G₂ := by
  funext ⟨px, py⟩
  by_cases hout : px < x0 + 2 ∨ px ≥ x0 + (stride : Int) - 2 ∨
                  py < y0 + 2 ∨ py ≥ y0 + (H : Int) - 2
  · rw [h1.2 (px, py) hout, h2.2 (px, py) hout]
  · let ux := (px - x0).toNat
    let uy := (py - y0).toNat
    have hx : x0 + (ux : Int) = px := by dsimp [ux]; omega
    have hy : y0 + (uy : Int) = py := by dsimp [uy]; omega
    rw [← hx, ← hy, h1.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
        h2.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega)]

theorem encodesBox_packBoxCoords (stride H : Nat) (x0 y0 : Int) (hs : stride ≥ 5) (L : List Coord)
    (hin : ∀ p ∈ L, x0 + 2 ≤ p.1 ∧ p.1 < x0 + (stride : Int) - 2 ∧
                     y0 + 2 ≤ p.2 ∧ p.2 < y0 + (H : Int) - 2) :
    EncodesBox stride H x0 y0 (gridOfCoords L) (packBoxCoords stride x0 y0 L) := by
  refine ⟨fun x y hx hy => ?_, fun ⟨px, py⟩ hout => ?_⟩
  · unfold gridOfCoords packBoxCoords
    rw [testBit_packBoxCoords_go stride x0 y0 (by omega) L 0 (y * stride + x)
          (fun p hp => ⟨(hin p hp).1, (hin p hp).2.1, (hin p hp).2.2.1⟩),
        Nat.zero_testBit, Bool.false_or]
    apply decide_eq_decide.mpr
    constructor
    · intro hmem
      refine ⟨(x0 + (x : Int), y0 + (y : Int)), hmem, ?_⟩
      have hx' : (x0 + (x : Int) - x0).toNat = x := by omega
      have hy' : (y0 + (y : Int) - y0).toNat = y := by omega
      rw [hx', hy']
    · rintro ⟨⟨px, py⟩, hmem, heq⟩
      have hbd := hin (px, py) hmem
      have hxlt : (px - x0).toNat < stride := by omega
      have hdiv1 : ((py - y0).toNat * stride + (px - x0).toNat) / stride = (py - y0).toNat := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxlt, Nat.add_zero]
      have hdiv2 : (y * stride + x) / stride = y := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
      have hmod1 : ((py - y0).toNat * stride + (px - x0).toNat) % stride = (px - x0).toNat := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
      have hmod2 : (y * stride + x) % stride = x := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      have hpy : (py - y0).toNat = y := by rw [← hdiv1, heq, hdiv2]
      have hpx : (px - x0).toNat = x := by rw [← hmod1, heq, hmod2]
      have hpeq : (x0 + (x : Int), y0 + (y : Int)) = (px, py) := Prod.ext (by omega) (by omega)
      rw [hpeq]; exact hmem
  · unfold gridOfCoords
    apply decide_eq_false
    intro hmem
    have hbd := hin (px, py) hmem
    omega

/-! ## 二、方块稳态、滑翔机 4 相位支集界与普遍 `L_∞ ≥ 3` 分离演化引理 -/

/-- 标准 `2×2` 方块（Block）坐标与格局，定位于 `{0, 1} × {0, 1}`。 -/
def block2x2Coords : List Coord := [(0, 0), (1, 0), (0, 1), (1, 1)]
def block2x2Grid : Grid := gridOfCoords block2x2Coords

theorem block2x2Grid_support (p : Coord) (hp : block2x2Grid p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  unfold block2x2Grid gridOfCoords block2x2Coords at hp
  have hmem := of_decide_eq_true hp
  rcases p with ⟨x, y⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem block2x2_swar1_ok :
    swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 1
      (packBoxCoords 16 (-6) (-6) block2x2Coords) =
    some (packBoxCoords 16 (-6) (-6) block2x2Coords) := rfl

theorem block2x2_stillLife : step block2x2Grid = block2x2Grid := by
  have hvm := validSwarMasks_mk 16 16 (by omega) (by omega)
  have henc := encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) block2x2Coords (by decide)
  have henc1 := swarIterSafe_sound (by omega) (by omega) hvm 1 _ _ block2x2Grid henc block2x2_swar1_ok
  exact encodesBox_eq_grid_any henc1 henc

theorem block2x2_evolve : ∀ t : Nat, evolve block2x2Grid t = block2x2Grid
  | 0 => rfl
  | t + 1 => by
    change step (evolve block2x2Grid t) = block2x2Grid
    rw [block2x2_evolve t, block2x2_stillLife]

/-- 通用两格局分离引理：若 `A` 与 `B` 的全部活细胞满足 `L_∞ ≥ 3`，则单步演化严格逐点相加（按位或）。 -/
theorem step_union_of_Linf3 (A B : Grid)
    (hsep : ∀ p q : Coord, A p = true → B q = true →
      p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3) :
    step (fun p => A p || B p) = fun p => step A p || step B p := by
  funext ⟨x, y⟩
  by_cases hnearA : ∃ dx dy : Int, -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ A (x + dx, y + dy) = true
  · rcases hnearA with ⟨dx0, dy0, h1, h2, h3, h4, hA⟩
    have hBzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → B (x + dx, y + dy) = false := by
      intro dx dy a1 a2 a3 a4
      cases hB : B (x + dx, y + dy)
      · rfl
      · exfalso
        have hs := hsep (x + dx0, y + dy0) (x + dx, y + dy) hA hB
        dsimp only at hs; omega
    have hsB : step B (x, y) = false :=
      step_uniform_neighborhood B (x, y) false hBzero
    have hsAB : step (fun p => A p || B p) (x, y) = step A (x, y) := by
      unfold step liveNeighbors coordAdd
      dsimp only
      have hz : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          (A (x + dx, y + dy) || B (x + dx, y + dy)) = A (x + dx, y + dy) := by
        intro dx dy a1 a2 a3 a4; rw [hBzero dx dy a1 a2 a3 a4, Bool.or_false]
      have hz0 : (A (x, y) || B (x, y)) = A (x, y) := by
        have := hz 0 0 (by omega) (by omega) (by omega) (by omega)
        simpa using this
      rw [hz0,
          hz (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hz 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hz 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hz (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hz 1 0 (by omega) (by omega) (by omega) (by omega),
          hz (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hz 0 1 (by omega) (by omega) (by omega) (by omega),
          hz 1 1 (by omega) (by omega) (by omega) (by omega)]
    rw [hsAB, hsB, Bool.or_false]
  · have hAzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → A (x + dx, y + dy) = false := by
      intro dx dy a1 a2 a3 a4
      cases hA : A (x + dx, y + dy)
      · rfl
      · exact absurd ⟨dx, dy, a1, a2, a3, a4, hA⟩ hnearA
    have hsA : step A (x, y) = false :=
      step_uniform_neighborhood A (x, y) false hAzero
    have hsAB : step (fun p => A p || B p) (x, y) = step B (x, y) := by
      unfold step liveNeighbors coordAdd
      dsimp only
      have hz : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          (A (x + dx, y + dy) || B (x + dx, y + dy)) = B (x + dx, y + dy) := by
        intro dx dy a1 a2 a3 a4; rw [hAzero dx dy a1 a2 a3 a4, Bool.false_or]
      have hz0 : (A (x, y) || B (x, y)) = B (x, y) := by
        have := hz 0 0 (by omega) (by omega) (by omega) (by omega)
        simpa using this
      rw [hz0,
          hz (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hz 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hz 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hz (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hz 1 0 (by omega) (by omega) (by omega) (by omega),
          hz (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hz 0 1 (by omega) (by omega) (by omega) (by omega),
          hz 1 1 (by omega) (by omega) (by omega) (by omega)]
    rw [hsAB, hsA, Bool.false_or]

theorem evolve_union_of_Linf3 (A B : Grid) :
    ∀ T : Nat,
      (∀ t < T, ∀ p q : Coord, evolve A t p = true → evolve B t q = true →
        p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3) →
      evolve (fun p => A p || B p) T = fun p => evolve A T p || evolve B T p
  | 0, _ => rfl
  | T + 1, hsep => by
    have hprev := evolve_union_of_Linf3 A B T (fun t ht => hsep t (by omega))
    change step (evolve (fun p => A p || B p) T) = fun p => step (evolve A T) p || step (evolve B T) p
    rw [hprev]
    exact step_union_of_Linf3 (evolve A T) (evolve B T) (hsep T (by omega))

/-- 标准 SE 方向滑翔机的 4 个相位（由 `glider5Grid` 演化 `ph % 4` 步得到）。 -/
def gliderPhase (ph : Nat) : Grid := evolve glider5Grid (ph % 4)

/-- 位于 `(x0, y0)`、相位 `ph` 的标准 SE 方向滑翔机。 -/
def gliderAt (x0 y0 : Int) (ph : Nat) : Grid := translate (-x0, -y0) (gliderPhase ph)

/-- 标准 `Glider + Block` 合成格局。 -/
def gliderBlockGrid (x0 y0 : Int) (ph : Nat) : Grid :=
  fun p => gliderAt x0 y0 ph p || block2x2Grid p

private def gliderP1Coords : List Coord := [(0, 1), (1, 2), (1, 3), (2, 1), (2, 2)]
private def gliderP2Coords : List Coord := [(0, 2), (1, 3), (2, 1), (2, 2), (2, 3)]
private def gliderP3Coords : List Coord := [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)]

private theorem glider_p1_ok :
    swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 1
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
    some (packBoxCoords 16 (-6) (-6) gliderP1Coords) := rfl

private theorem glider_p2_ok :
    swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 2
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
    some (packBoxCoords 16 (-6) (-6) gliderP2Coords) := rfl

private theorem glider_p3_ok :
    swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 3
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
    some (packBoxCoords 16 (-6) (-6) gliderP3Coords) := rfl

private theorem glider5_phases_eq :
    evolve glider5Grid 0 = gridOfCoords glider5Coords ∧
    evolve glider5Grid 1 = gridOfCoords gliderP1Coords ∧
    evolve glider5Grid 2 = gridOfCoords gliderP2Coords ∧
    evolve glider5Grid 3 = gridOfCoords gliderP3Coords := by
  have hvm := validSwarMasks_mk 16 16 (by omega) (by omega)
  have henc0 := encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) glider5Coords (by decide)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 1 _ _ glider5Grid henc0 glider_p1_ok)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) gliderP1Coords (by decide))
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 2 _ _ glider5Grid henc0 glider_p2_ok)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) gliderP2Coords (by decide))
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 3 _ _ glider5Grid henc0 glider_p3_ok)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) gliderP3Coords (by decide))

theorem gliderPhase_support (ph : Nat) (p : Coord) (hp : gliderPhase ph p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧ -2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 := by
  unfold gliderPhase at hp
  have hmod : ph % 4 = 0 ∨ ph % 4 = 1 ∨ ph % 4 = 2 ∨ ph % 4 = 3 := by omega
  rcases p with ⟨x, y⟩
  rcases hmod with h | h | h | h
  · rw [h, glider5_phases_eq.1] at hp
    have hm := of_decide_eq_true hp
    simp only [glider5Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [h, glider5_phases_eq.2.1] at hp
    have hm := of_decide_eq_true hp
    simp only [gliderP1Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [h, glider5_phases_eq.2.2.1] at hp
    have hm := of_decide_eq_true hp
    simp only [gliderP2Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [h, glider5_phases_eq.2.2.2] at hp
    have hm := of_decide_eq_true hp
    simp only [gliderP3Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem glider5_evolve_decomp (t : Nat) :
    evolve glider5Grid t = translate (-((t / 4 : Nat) : Int), -((t / 4 : Nat) : Int)) (gliderPhase t) := by
  have hdiv : evolve glider5Grid t = evolve glider5Grid (4 * (t / 4) + t % 4) := by
    congr 1; omega
  rw [hdiv, ← evolve_add_gb, glider5_evolve_4k (t / 4)]
  funext p
  rw [evolve_translate]
  rfl

theorem gliderAt_evolve (x0 y0 : Int) (ph t : Nat) :
    evolve (gliderAt x0 y0 ph) t =
      gliderAt (x0 + (((ph % 4 + t) / 4 : Nat) : Int)) (y0 + (((ph % 4 + t) / 4 : Nat) : Int)) (ph % 4 + t) := by
  unfold gliderAt gliderPhase
  funext ⟨x, y⟩
  rw [evolve_translate, evolve_add_gb, glider5_evolve_decomp (ph % 4 + t)]
  unfold translate coordAdd gliderPhase; dsimp only
  congr 1; apply Prod.ext <;> omega

theorem gliderAt_evolve_support (x0 y0 : Int) (ph t : Nat) (p : Coord)
    (hp : evolve (gliderAt x0 y0 ph) t p = true) :
    let q : Int := (((ph % 4 + t) / 4 : Nat) : Int)
    x0 + q ≤ p.1 ∧ p.1 ≤ x0 + q + 3 ∧
    y0 + q ≤ p.2 ∧ p.2 ≤ y0 + q + 3 ∧
    (x0 - y0) - 2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (x0 - y0) + 1 := by
  rw [gliderAt_evolve] at hp
  unfold gliderAt translate coordAdd at hp
  have hs := gliderPhase_support (ph % 4 + t) _ hp
  dsimp only at hs ⊢
  omega

/-! ## 三、无限轨道簇永久错失定理（`d ≤ -7 ∨ d ≥ 8 ∨ x₀ ≥ 4 ∨ y₀ ≥ 4`） -/

/-- **定理 1（无限轨道簇永久无相互作用定理）**：
    只要轨道 `d = x₀ - y₀` 满足 `d ≤ -7 ∨ d ≥ 8`，或滑翔机已在方块后方 `x₀ ≥ 4 ∨ y₀ ≥ 4`，
    则对**一切时刻 `t : ℕ`**，滑翔机与 `2×2` 方块严格保持 `L_∞ ≥ 3`，永不发生任何相互作用！ -/
theorem gliderBlock_far_miss_all_time (x0 y0 : Int) (ph : Nat)
    (hmiss : x0 - y0 ≤ -7 ∨ x0 - y0 ≥ 8 ∨ x0 ≥ 4 ∨ y0 ≥ 4) :
    ∀ t : Nat, evolve (gliderBlockGrid x0 y0 ph) t =
      fun p => evolve (gliderAt x0 y0 ph) t p || block2x2Grid p := by
  intro T
  have hev := evolve_union_of_Linf3 (gliderAt x0 y0 ph) block2x2Grid T (by
    intro t _ p q hp hq
    rw [block2x2_evolve t] at hq
    have hg := gliderAt_evolve_support x0 y0 ph t p hp
    have hb := block2x2Grid_support q hq
    dsimp only at hg
    rcases hmiss with h1 | h2 | h3 | h4 <;> omega)
  rw [block2x2_evolve T] at hev
  exact hev

/-! ## 四、相位对齐与逼近至标准接触点 `(canonSx d, canonSy d)` 的通用归约 -/

/-- 对每个近区轨道 `d ∈ [-6, 7]`，唯一确定的 `L_∞ ≥ 3` 标准相位-0 接触起点。 -/
def canonSx (d : Int) : Int := if d ≤ 0 then -6 else d - 6
def canonSy (d : Int) : Int := if d ≤ 0 then -6 - d else -6

theorem gliderBlock_approach_to_canonical (x0 y0 : Int) (ph : Nat)
    (hd1 : -6 ≤ x0 - y0) (hd2 : x0 - y0 ≤ 7)
    (hin : x0 ≤ -7 ∨ y0 ≤ -7) :
    ∃ t_pre : Nat,
      (∀ t ≤ t_pre, evolve (gliderBlockGrid x0 y0 ph) t =
        fun p => evolve (gliderAt x0 y0 ph) t p || block2x2Grid p) ∧
      evolve (gliderBlockGrid x0 y0 ph) t_pre =
        gliderBlockGrid (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 := by
  let r : Nat := (4 - ph % 4) % 4
  have hr_lt : r < 4 := Nat.mod_lt _ (by omega)
  have hph_r_mod : (ph % 4 + r) % 4 = 0 := by dsimp [r]; omega
  let dq : Int := (((ph % 4 + r) / 4 : Nat) : Int)
  have hdq_bd : dq = 0 ∨ dq = 1 := by dsimp [dq, r]; omega
  let sx := canonSx (x0 - y0)
  let sy := canonSy (x0 - y0)
  have hxy_le : x0 + dq ≤ sx ∧ y0 + dq ≤ sy ∧ sx - (x0 + dq) = sy - (y0 + dq) := by
    dsimp [sx, sy, canonSx, canonSy]
    by_cases hle : x0 - y0 ≤ 0
    · simp only [hle, ↓reduceIte]
      rcases hin with hx | hy <;> rcases hdq_bd with hdq | hdq <;> omega
    · simp only [hle, ↓reduceIte]
      rcases hin with hx | hy <;> rcases hdq_bd with hdq | hdq <;> omega
  let m : Nat := (sx - (x0 + dq)).toNat
  let t_pre : Nat := r + 4 * m
  have hm_eq : (m : Int) = sx - (x0 + dq) := by dsimp [m]; omega
  have hsep : ∀ t < t_pre, ∀ p q : Coord,
      evolve (gliderAt x0 y0 ph) t p = true → evolve block2x2Grid t q = true →
      p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3 := by
    intro t ht p q hp hq
    rw [block2x2_evolve t] at hq
    have hg := gliderAt_evolve_support x0 y0 ph t p hp
    have hb := block2x2Grid_support q hq
    dsimp only at hg
    have hq_lt : (((ph % 4 + t) / 4 : Nat) : Int) < dq + (m : Int) := by
      have h1 : ph % 4 + t < ph % 4 + r + 4 * m := by dsimp [t_pre] at ht; omega
      have hmod0 : (ph % 4 + r + 4 * m) % 4 = 0 := by omega
      have hlt_div : (ph % 4 + t) / 4 < (ph % 4 + r + 4 * m) / 4 := by omega
      have h2 : (ph % 4 + r + 4 * m) / 4 = (ph % 4 + r) / 4 + m := by omega
      dsimp [dq]; omega
    dsimp [sx, sy, canonSx, canonSy] at hm_eq
    by_cases hle : x0 - y0 ≤ 0
    · simp only [hle, ↓reduceIte] at hm_eq; omega
    · simp only [hle, ↓reduceIte] at hm_eq; omega
  refine ⟨t_pre, ?_, ?_⟩
  · intro t ht
    have hev := evolve_union_of_Linf3 (gliderAt x0 y0 ph) block2x2Grid t
      (fun t' ht' => hsep t' (by omega))
    rw [block2x2_evolve t] at hev
    exact hev
  · have hev := evolve_union_of_Linf3 (gliderAt x0 y0 ph) block2x2Grid t_pre hsep
    rw [block2x2_evolve t_pre] at hev
    unfold gliderBlockGrid
    rw [hev]
    funext p; congr 1
    rw [gliderAt_evolve]
    have hdiv_end : (((ph % 4 + t_pre) / 4 : Nat) : Int) = dq + (m : Int) := by
      have h2 : (ph % 4 + (r + 4 * m)) / 4 = (ph % 4 + r) / 4 + m := by omega
      dsimp [t_pre, dq]; omega
    have hmod_end : (ph % 4 + t_pre) % 4 = 0 := by dsimp [t_pre]; omega
    unfold gliderAt gliderPhase
    rw [hdiv_end, hmod_end]
    have hx_eq : x0 + (dq + (m : Int)) = sx := by omega
    have hy_eq : y0 + (dq + (m : Int)) = sy := by omega
    rw [hx_eq, hy_eq]

/-! ## 五、两条擦边轨道 `d = -6, 7` 的全时间无相互作用定理（`26×26` SWAR） -/

private def active26 : Nat := mkActiveMask 26 26
private def border26 : Nat := mkInnerBorderMask 26 26

private def gbInitCoords (sx sy : Int) : List Coord :=
  glider5Coords.map (fun p => (p.1 + sx, p.2 + sy)) ++ block2x2Coords

private theorem gridOfCoords_gbInit (sx sy : Int) :
    gridOfCoords (gbInitCoords sx sy) = gliderBlockGrid sx sy 0 := by
  funext ⟨x, y⟩
  unfold gridOfCoords gbInitCoords gliderBlockGrid gliderAt gliderPhase translate coordAdd
    block2x2Grid evolve glider5Grid
  simp only [List.mem_append, List.mem_map, Bool.decide_or]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    have h1 : x + -sx = a := by
      have := congrArg Prod.fst heq; dsimp only at this; omega
    have h2 : y + -sy = b := by
      have := congrArg Prod.snd heq; dsimp only at this; omega
    rw [h1, h2]; exact hmem
  · intro hmem
    refine ⟨(x + -sx, y + -sy), hmem, Prod.ext (by omega) (by omega)⟩

/-- 在 `26×26` 位板上逐拍校验 `N` 步内合成格局恒等于孤立滑翔机与方块的并集。 -/
private def checkGrazingLoop (bBlk : Nat) : Nat → Nat → Nat → Option Nat
  | 0, bComb, bGlid =>
    if bComb == (bGlid ||| bBlk) then some bComb else none
  | n + 1, bComb, bGlid =>
    if bComb == (bGlid ||| bBlk) then
      match swarStepSafe 26 active26 border26 bComb,
            swarStepSafe 26 active26 border26 bGlid with
      | some bComb', some bGlid' => checkGrazingLoop bBlk n bComb' bGlid'
      | _, _ => none
    else none

private theorem checkGrazingLoop_sound {x0 y0 : Int} {bBlk : Nat}
    (hvm : ValidSwarMasks 26 26 active26 border26)
    (hencBlk : EncodesBox 26 26 x0 y0 block2x2Grid bBlk) :
    ∀ (N bComb bGlid bEnd : Nat) (GComb GGlid : Grid),
      EncodesBox 26 26 x0 y0 GComb bComb →
      EncodesBox 26 26 x0 y0 GGlid bGlid →
      checkGrazingLoop bBlk N bComb bGlid = some bEnd →
      (∀ t ≤ N, evolve GComb t = fun p => evolve GGlid t p || block2x2Grid p) ∧
      EncodesBox 26 26 x0 y0 (evolve GComb N) bEnd
  | 0, bComb, bGlid, bEnd, GComb, GGlid, hC, hG, h => by
    unfold checkGrazingLoop at h
    split at h
    · rename_i heq
      injection h with hb; subst hb
      have hbit : bComb = bGlid ||| bBlk := beq_iff_eq.mp heq
      have hgrid : GComb = fun p => GGlid p || block2x2Grid p := by
        funext ⟨px, py⟩
        by_cases hout : px < x0 + 2 ∨ px ≥ x0 + 24 ∨ py < y0 + 2 ∨ py ≥ y0 + 24
        · rw [hC.2 (px, py) (by omega), hG.2 (px, py) (by omega), hencBlk.2 (px, py) (by omega)]; rfl
        · let ux := (px - x0).toNat
          let uy := (py - y0).toNat
          have hx : x0 + (ux : Int) = px := by dsimp [ux]; omega
          have hy : y0 + (uy : Int) = py := by dsimp [uy]; omega
          rw [← hx, ← hy, hC.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hG.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hencBlk.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hbit, Nat.testBit_or]
      refine ⟨fun t ht => ?_, hC⟩
      have ht0 : t = 0 := by omega
      subst ht0; exact hgrid
    · cases h
  | N + 1, bComb, bGlid, bEnd, GComb, GGlid, hC, hG, h => by
    unfold checkGrazingLoop at h
    split at h
    · rename_i heq
      have hbit : bComb = bGlid ||| bBlk := beq_iff_eq.mp heq
      have hgrid0 : GComb = fun p => GGlid p || block2x2Grid p := by
        funext ⟨px, py⟩
        by_cases hout : px < x0 + 2 ∨ px ≥ x0 + 24 ∨ py < y0 + 2 ∨ py ≥ y0 + 24
        · rw [hC.2 (px, py) (by omega), hG.2 (px, py) (by omega), hencBlk.2 (px, py) (by omega)]; rfl
        · let ux := (px - x0).toNat
          let uy := (py - y0).toNat
          have hx : x0 + (ux : Int) = px := by dsimp [ux]; omega
          have hy : y0 + (uy : Int) = py := by dsimp [uy]; omega
          rw [← hx, ← hy, hC.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hG.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hencBlk.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega),
              hbit, Nat.testBit_or]
      cases h1 : swarStepSafe 26 active26 border26 bComb with
      | none => rw [h1] at h; cases h
      | some bC' =>
        rw [h1] at h
        cases h2 : swarStepSafe 26 active26 border26 bGlid with
        | none => rw [h2] at h; cases h
        | some bG' =>
          rw [h2] at h
          have hC' := swarStepSafe_sound (by omega) (by omega) hvm hC h1
          have hG' := swarStepSafe_sound (by omega) (by omega) hvm hG h2
          have ih := checkGrazingLoop_sound hvm hencBlk N bC' bG' bEnd (step GComb) (step GGlid) hC' hG' h
          refine ⟨fun t ht => ?_, ?_⟩
          · cases t with
            | zero => exact hgrid0
            | succ t' =>
              rw [evolve_succ_step_gb GComb t', evolve_succ_step_gb GGlid t']
              exact ih.1 t' (by omega)
          · rw [evolve_succ_step_gb]; exact ih.2
    · cases h

private def bBlk26 : Nat := packBoxCoords 26 (-8) (-8) block2x2Coords
private def bGlidM6_0 : Nat := packBoxCoords 26 (-8) (-8) (glider5Coords.map fun p => (p.1 - 6, p.2))
private def bCombM6_0 : Nat := packBoxCoords 26 (-8) (-8) (gbInitCoords (-6) 0)
private def bCombM6_40 : Nat := packBoxCoords 26 (-8) (-8) (gbInitCoords 4 10)
private def bGlidP7_0 : Nat := packBoxCoords 26 (-8) (-8) (glider5Coords.map fun p => (p.1 + 1, p.2 - 6))
private def bCombP7_0 : Nat := packBoxCoords 26 (-8) (-8) (gbInitCoords 1 (-6))
private def bCombP7_40 : Nat := packBoxCoords 26 (-8) (-8) (gbInitCoords 11 4)

private theorem grazeM6_ok : checkGrazingLoop bBlk26 40 bCombM6_0 bGlidM6_0 = some bCombM6_40 := rfl
private theorem grazeP7_ok : checkGrazingLoop bBlk26 40 bCombP7_0 bGlidP7_0 = some bCombP7_40 := rfl

private theorem gridOfCoords_gliderAt (sx sy : Int) :
    gridOfCoords (glider5Coords.map fun p => (p.1 + sx, p.2 + sy)) = gliderAt sx sy 0 := by
  funext ⟨x, y⟩
  unfold gridOfCoords gliderAt gliderPhase translate coordAdd evolve glider5Grid
  simp only [List.mem_map]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨a, b⟩, hm, heq⟩
    have h1 : x + -sx = a := by have := congrArg Prod.fst heq; dsimp only at this; omega
    have h2 : y + -sy = b := by have := congrArg Prod.snd heq; dsimp only at this; omega
    rw [h1, h2]; exact hm
  · intro hm; exact ⟨(x + -sx, y + -sy), hm, Prod.ext (by omega) (by omega)⟩

private theorem graze_canonical_all_time (sx sy : Int) (bComb0 bGlid0 bComb40 : Nat)
    (heqC0 : bComb0 = packBoxCoords 26 (-8) (-8) (gbInitCoords sx sy))
    (heqG0 : bGlid0 = packBoxCoords 26 (-8) (-8) (glider5Coords.map fun p => (p.1 + sx, p.2 + sy)))
    (heqC40 : bComb40 = packBoxCoords 26 (-8) (-8) (gbInitCoords (sx + 10) (sy + 10)))
    (hinC0 : ∀ p ∈ gbInitCoords sx sy, (-8 : Int) + 2 ≤ p.1 ∧ p.1 < (-8 : Int) + 26 - 2 ∧
              (-8 : Int) + 2 ≤ p.2 ∧ p.2 < (-8 : Int) + 26 - 2)
    (hinG0 : ∀ p ∈ glider5Coords.map (fun q => (q.1 + sx, q.2 + sy)),
              (-8 : Int) + 2 ≤ p.1 ∧ p.1 < (-8 : Int) + 26 - 2 ∧
              (-8 : Int) + 2 ≤ p.2 ∧ p.2 < (-8 : Int) + 26 - 2)
    (hinC40 : ∀ p ∈ gbInitCoords (sx + 10) (sy + 10),
              (-8 : Int) + 2 ≤ p.1 ∧ p.1 < (-8 : Int) + 26 - 2 ∧
              (-8 : Int) + 2 ≤ p.2 ∧ p.2 < (-8 : Int) + 26 - 2)
    (hpast : sx + 10 ≥ 4 ∨ sy + 10 ≥ 4)
    (hok : checkGrazingLoop bBlk26 40 bComb0 bGlid0 = some bComb40) :
    ∀ t : Nat, evolve (gliderBlockGrid sx sy 0) t =
      fun p => evolve (gliderAt sx sy 0) t p || block2x2Grid p := by
  have hvm := validSwarMasks_mk 26 26 (by omega) (by omega)
  have hBlk := encodesBox_packBoxCoords 26 26 (-8) (-8) (by omega) block2x2Coords (by decide)
  have hC0 : EncodesBox 26 26 (-8) (-8) (gliderBlockGrid sx sy 0) bComb0 := by
    rw [← gridOfCoords_gbInit, heqC0]
    exact encodesBox_packBoxCoords 26 26 (-8) (-8) (by omega) _ hinC0
  have hG0 : EncodesBox 26 26 (-8) (-8) (gliderAt sx sy 0) bGlid0 := by
    rw [← gridOfCoords_gliderAt, heqG0]
    exact encodesBox_packBoxCoords 26 26 (-8) (-8) (by omega) _ hinG0
  have hC40_tgt : EncodesBox 26 26 (-8) (-8) (gliderBlockGrid (sx + 10) (sy + 10) 0) bComb40 := by
    rw [← gridOfCoords_gbInit, heqC40]
    exact encodesBox_packBoxCoords 26 26 (-8) (-8) (by omega) _ hinC40
  have hres := checkGrazingLoop_sound hvm hBlk 40 bComb0 bGlid0 bComb40 _ _ hC0 hG0 hok
  have h40_eq : evolve (gliderBlockGrid sx sy 0) 40 = gliderBlockGrid (sx + 10) (sy + 10) 0 :=
    encodesBox_eq_grid_any hres.2 hC40_tgt
  intro t
  by_cases hle : t ≤ 40
  · exact hres.1 t hle
  · have ht_eq : t = 40 + (t - 40) := by omega
    rw [ht_eq, ← evolve_add_gb, h40_eq]
    have hfar := gliderBlock_far_miss_all_time (sx + 10) (sy + 10) 0 (by rcases hpast with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))) (t - 40)
    rw [hfar]
    funext p; congr 1
    rw [← evolve_add_gb (gliderAt sx sy 0) 40 (t - 40)]
    have hg40 : evolve (gliderAt sx sy 0) 40 = gliderAt (sx + 10) (sy + 10) 0 := by
      rw [gliderAt_evolve]; rfl
    rw [hg40]

/-- **定理 2（擦边轨道 `d ∈ {-6, 7}` 全时间无相互作用定理）**：
    对 `d = -6` 与 `d = 7` 两条擦边轨道上的任意入站滑翔机（`x₀ ≤ -7 ∨ y₀ ≤ -7`）及任意相位 `ph : ℕ`，
    在一切时刻 `t : ℕ` 均与方块严格无相互作用！ -/
theorem gliderBlock_grazing_miss_all_time (x0 y0 : Int) (ph : Nat)
    (hd : x0 - y0 = -6 ∨ x0 - y0 = 7) (hin : x0 ≤ -7 ∨ y0 ≤ -7) :
    ∀ t : Nat, evolve (gliderBlockGrid x0 y0 ph) t =
      fun p => evolve (gliderAt x0 y0 ph) t p || block2x2Grid p := by
  rcases gliderBlock_approach_to_canonical x0 y0 ph (by omega) (by omega) hin with ⟨t_pre, hpre, hend⟩
  have hcanon : ∀ s : Nat,
      evolve (gliderBlockGrid (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0) s =
        fun p => evolve (gliderAt (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0) s p || block2x2Grid p := by
    rcases hd with h | h
    · rw [h]; dsimp only [canonSx, canonSy]
      exact graze_canonical_all_time (-6) 0 bCombM6_0 bGlidM6_0 bCombM6_40
        rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl (by omega)) grazeM6_ok
    · rw [h]; dsimp only [canonSx, canonSy]
      exact graze_canonical_all_time 1 (-6) bCombP7_0 bGlidP7_0 bCombP7_40
        rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl (by omega)) grazeP7_ok
  have hglid_end : evolve (gliderAt x0 y0 ph) t_pre = gliderAt (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 := by
    have h1 := hpre t_pre (Nat.le_refl _)
    rw [hend] at h1
    funext ⟨px, py⟩
    have hp_eq := congrFun h1 (px, py)
    dsimp only [gliderBlockGrid] at hp_eq
    by_cases hblk : block2x2Grid (px, py) = true
    · have hbd := block2x2Grid_support (px, py) hblk
      have hL : gliderAt (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 (px, py) = false := by
        cases h : gliderAt (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 (px, py)
        · rfl
        · exfalso
          have hs := gliderAt_evolve_support (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 0 (px, py) h
          dsimp only [canonSx, canonSy] at hs
          rcases hd with hd' | hd' <;> rw [hd'] at hs <;> simp at hs <;> omega
      have hR : evolve (gliderAt x0 y0 ph) t_pre (px, py) = false := by
        cases h : evolve (gliderAt x0 y0 ph) t_pre (px, py)
        · rfl
        · exfalso
          have hs := gliderAt_evolve_support x0 y0 ph t_pre (px, py) h
          dsimp only at hs
          rcases hd with hd' | hd' <;> omega
      rw [hL, hR]
    · have hbf : block2x2Grid (px, py) = false := Bool.eq_false_iff.mpr hblk
      rw [hbf, Bool.or_false, Bool.or_false] at hp_eq
      exact hp_eq.symm
  intro t
  by_cases hle : t ≤ t_pre
  · exact hpre t hle
  · have ht_eq : t = t_pre + (t - t_pre) := by omega
    rw [ht_eq, ← evolve_add_gb, hend, hcanon (t - t_pre)]
    funext p; congr 1
    rw [← evolve_add_gb (gliderAt x0 y0 ph) t_pre (t - t_pre), hglid_end]

/-! ## 六、全部 12 条撞击轨道（`-5 ≤ d ≤ 6`）的纯内核 SWAR 定型与零输出证明 -/

/-- 检查在 `stride × H` 安全位板内初态 `b0` 经 `T` 步后进入周期-2 稳态（且若 `wantZero = true` 则为空格局 `0`）。 -/
def checkSettleP2 (stride activeMask innerBorderMask T b0 : Nat) (wantZero : Bool) : Bool :=
  match swarIterSafe stride activeMask innerBorderMask T b0 with
  | none => false
  | some bT =>
    if wantZero then bT == 0
    else
      match swarIterSafe stride activeMask innerBorderMask 2 bT with
      | none => false
      | some bT2 => bT2 == bT

theorem checkSettleP2_sound {stride H activeMask innerBorderMask T b0 : Nat} {x0 y0 : Int}
    {G : Grid} {wantZero : Bool}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask)
    (henc : EncodesBox stride H x0 y0 G b0)
    (hok : checkSettleP2 stride activeMask innerBorderMask T b0 wantZero = true) :
    (∀ t ≥ T, evolve G (t + 2) = evolve G t) ∧
    (∀ t ≥ T, ∀ p : Coord,
      p.1 < x0 + 2 ∨ p.1 ≥ x0 + (stride : Int) - 2 ∨
      p.2 < y0 + 2 ∨ p.2 ≥ y0 + (H : Int) - 2 → evolve G t p = false) ∧
    (wantZero = true → ∀ t ≥ T, ∀ p : Coord, evolve G t p = false) := by
  unfold checkSettleP2 at hok
  cases hT : swarIterSafe stride activeMask innerBorderMask T b0 with
  | none => rw [hT] at hok; cases hok
  | some bT =>
    rw [hT] at hok
    have hencT := swarIterSafe_sound hs hH hvm T b0 bT G henc hT
    cases wantZero
    · dsimp only at hok
      cases hT2 : swarIterSafe stride activeMask innerBorderMask 2 bT with
      | none => rw [hT2] at hok; cases hok
      | some bT2 =>
        rw [hT2] at hok
        have heq : bT2 = bT := beq_iff_eq.mp hok
        rw [heq] at hT2
        have hencT2 := swarIterSafe_sound hs hH hvm 2 bT bT (evolve G T) hencT hT2
        rw [evolve_add_gb] at hencT2
        have hper2 : evolve G (T + 2) = evolve G T := encodesBox_eq_grid_any hencT2 hencT
        have hper_all := evolve_period2_of_step hper2
        have hst1 : ∃ bT1, swarStepSafe stride activeMask innerBorderMask bT = some bT1 := by
          unfold swarIterSafe at hT2
          cases h1 : swarStepSafe stride activeMask innerBorderMask bT with
          | none => rw [h1] at hT2; cases hT2
          | some b1 => exact ⟨b1, rfl⟩
        rcases hst1 with ⟨bT1, hbT1⟩
        have hencT1 := swarStepSafe_sound hs hH hvm hencT hbT1
        have hbox : ∀ t ≥ T, ∀ p : Coord,
            p.1 < x0 + 2 ∨ p.1 ≥ x0 + (stride : Int) - 2 ∨
            p.2 < y0 + 2 ∨ p.2 ≥ y0 + (H : Int) - 2 → evolve G t p = false := by
          intro t ht p hout
          have hmod : (t - T) % 2 = 0 ∨ (t - T) % 2 = 1 := by omega
          have hred : ∀ k : Nat, evolve G (T + 2 * k) = evolve G T ∧
                                  evolve G (T + 1 + 2 * k) = evolve G (T + 1) := by
            intro k; induction k with
            | zero => simp
            | succ k' ih =>
              constructor
              · have : T + 2 * (k' + 1) = (T + 2 * k') + 2 := by omega
                rw [this, hper_all (T + 2 * k') (by omega), ih.1]
              · have : T + 1 + 2 * (k' + 1) = (T + 1 + 2 * k') + 2 := by omega
                rw [this, hper_all (T + 1 + 2 * k') (by omega), ih.2]
          rcases hmod with hm | hm
          · have hteq : t = T + 2 * ((t - T) / 2) := by omega
            rw [hteq, (hred ((t - T) / 2)).1]
            exact hencT.2 p hout
          · have hteq : t = T + 1 + 2 * ((t - T) / 2) := by omega
            rw [hteq, (hred ((t - T) / 2)).2]
            exact hencT1.2 p hout
        exact ⟨hper_all, hbox, fun h => by cases h⟩
    · dsimp only at hok
      have hb0 : bT = 0 := beq_iff_eq.mp hok
      subst hb0
      have hempT : ∀ p : Coord, evolve G T p = false := by
        intro ⟨px, py⟩
        by_cases hout : px < x0 + 2 ∨ px ≥ x0 + (stride : Int) - 2 ∨
                        py < y0 + 2 ∨ py ≥ y0 + (H : Int) - 2
        · exact hencT.2 (px, py) hout
        · let ux := (px - x0).toNat
          let uy := (py - y0).toNat
          have hx : x0 + (ux : Int) = px := by dsimp [ux]; omega
          have hy : y0 + (uy : Int) = py := by dsimp [uy]; omega
          rw [← hx, ← hy, hencT.1 ux uy (by dsimp [ux]; omega) (by dsimp [uy]; omega)]
          exact Nat.zero_testBit _
      have hall0 : ∀ t ≥ T, ∀ p : Coord, evolve G t p = false := by
        intro t ht
        have hteq : t = T + (t - T) := by omega
        rw [hteq, ← evolve_add_gb]
        have hgo : ∀ k : Nat, ∀ p : Coord, evolve (evolve G T) k p = false := by
          intro k; induction k with
          | zero => exact hempT
          | succ k' ih =>
            intro p
            exact step_uniform_neighborhood (evolve (evolve G T) k') p false
              (fun _ _ _ _ _ _ => ih _)
        exact hgo (t - T)
      refine ⟨fun t ht => ?_, fun t ht p _ => hall0 t ht p, fun _ => hall0⟩
      funext p; rw [hall0 (t + 2) (by omega) p, hall0 t ht p]

-- 10 条短程撞击轨道（全部在 24×24、origin = (-12, -12)、T ≤ 35 内定型！）
private def active24 : Nat := mkActiveMask 24 24
private def border24 : Nat := mkInnerBorderMask 24 24

private theorem hit_dm5_ok : checkSettleP2 24 active24 border24 15 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-6) (-1))) false = true := rfl
private theorem hit_dm4_ok : checkSettleP2 24 active24 border24 30 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-6) (-2))) false = true := rfl
private theorem hit_dm2_ok : checkSettleP2 24 active24 border24 35 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-6) (-4))) true  = true := rfl
private theorem hit_dm1_ok : checkSettleP2 24 active24 border24 13 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-6) (-5))) true  = true := rfl
private theorem hit_d0_ok  : checkSettleP2 24 active24 border24 14 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-6) (-6))) true  = true := rfl
private theorem hit_dp1_ok : checkSettleP2 24 active24 border24 12 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-5) (-6))) true  = true := rfl
private theorem hit_dp2_ok : checkSettleP2 24 active24 border24 11 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-4) (-6))) true  = true := rfl
private theorem hit_dp3_ok : checkSettleP2 24 active24 border24 33 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-3) (-6))) true  = true := rfl
private theorem hit_dp5_ok : checkSettleP2 24 active24 border24 28 (packBoxCoords 24 (-12) (-12) (gbInitCoords (-1) (-6))) false = true := rfl
private theorem hit_dp6_ok : checkSettleP2 24 active24 border24 13 (packBoxCoords 24 (-12) (-12) (gbInitCoords 0 (-6)))    false = true := rfl

-- 2 条长程撞击轨道（d = -3 与 d = 4，186/184 步演化为 5xBlinker+6xBlock+2xPond，在 54×54、origin = (-27, -27) 内定型！）
private def active54 : Nat := mkActiveMask 54 54
private def border54 : Nat := mkInnerBorderMask 54 54

private theorem hit_dm3_ok : checkSettleP2 54 active54 border54 186 (packBoxCoords 54 (-27) (-27) (gbInitCoords (-6) (-3))) false = true := rfl
private theorem hit_dp4_ok : checkSettleP2 54 active54 border54 184 (packBoxCoords 54 (-27) (-27) (gbInitCoords (-2) (-6))) false = true := rfl

private theorem canonical_hit_settles (d : Int) (hd1 : -5 ≤ d) (hd2 : d ≤ 6) :
    ∃ T : Nat, T ≤ 186 ∧
      (∀ t ≥ T, evolve (gliderBlockGrid (canonSx d) (canonSy d) 0) (t + 2) =
                evolve (gliderBlockGrid (canonSx d) (canonSy d) 0) t) ∧
      (∀ t ≥ T, ∀ p : Coord,
        p.1 < -25 ∨ p.1 > 24 ∨ p.2 < -25 ∨ p.2 > 24 →
        evolve (gliderBlockGrid (canonSx d) (canonSy d) 0) t p = false) ∧
      (-2 ≤ d ∧ d ≤ 3 → ∀ t ≥ T, ∀ p : Coord,
        evolve (gliderBlockGrid (canonSx d) (canonSy d) 0) t p = false) := by
  have hvm24 := validSwarMasks_mk 24 24 (by omega) (by omega)
  have hvm54 := validSwarMasks_mk 54 54 (by omega) (by omega)
  have hbox24_to_54 : ∀ {G : Grid} {T : Nat},
      (∀ t ≥ T, ∀ p : Coord, p.1 < (-12 : Int) + 2 ∨ p.1 ≥ (-12 : Int) + 24 - 2 ∨
        p.2 < (-12 : Int) + 2 ∨ p.2 ≥ (-12 : Int) + 24 - 2 → evolve G t p = false) →
      (∀ t ≥ T, ∀ p : Coord, p.1 < -25 ∨ p.1 > 24 ∨ p.2 < -25 ∨ p.2 > 24 → evolve G t p = false) := by
    intro G T h t ht p hp; exact h t ht p (by omega)
  have hbox54_to_54 : ∀ {G : Grid} {T : Nat},
      (∀ t ≥ T, ∀ p : Coord, p.1 < (-27 : Int) + 2 ∨ p.1 ≥ (-27 : Int) + 54 - 2 ∨
        p.2 < (-27 : Int) + 2 ∨ p.2 ≥ (-27 : Int) + 54 - 2 → evolve G t p = false) →
      (∀ t ≥ T, ∀ p : Coord, p.1 < -25 ∨ p.1 > 24 ∨ p.2 < -25 ∨ p.2 > 24 → evolve G t p = false) := by
    intro G T h t ht p hp; exact h t ht p (by omega)
  have henc24 : ∀ (sx sy : Int),
      (∀ p ∈ gbInitCoords sx sy, (-12 : Int) + 2 ≤ p.1 ∧ p.1 < (-12 : Int) + 24 - 2 ∧
        (-12 : Int) + 2 ≤ p.2 ∧ p.2 < (-12 : Int) + 24 - 2) →
      EncodesBox 24 24 (-12) (-12) (gliderBlockGrid sx sy 0) (packBoxCoords 24 (-12) (-12) (gbInitCoords sx sy)) := by
    intro sx sy hin; rw [← gridOfCoords_gbInit]
    exact encodesBox_packBoxCoords 24 24 (-12) (-12) (by omega) _ hin
  have henc54 : ∀ (sx sy : Int),
      (∀ p ∈ gbInitCoords sx sy, (-27 : Int) + 2 ≤ p.1 ∧ p.1 < (-27 : Int) + 54 - 2 ∧
        (-27 : Int) + 2 ≤ p.2 ∧ p.2 < (-27 : Int) + 54 - 2) →
      EncodesBox 54 54 (-27) (-27) (gliderBlockGrid sx sy 0) (packBoxCoords 54 (-27) (-27) (gbInitCoords sx sy)) := by
    intro sx sy hin; rw [← gridOfCoords_gbInit]
    exact encodesBox_packBoxCoords 54 54 (-27) (-27) (by omega) _ hin
  have hcases :
      d = -5 ∨ d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-1) (by decide)) hit_dm5_ok
    exact ⟨15, by omega, h.1, hbox24_to_54 h.2.1, fun hc => by omega⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-2) (by decide)) hit_dm4_ok
    exact ⟨30, by omega, h.1, hbox24_to_54 h.2.1, fun hc => by omega⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm54 (henc54 (-6) (-3) (by decide)) hit_dm3_ok
    exact ⟨186, by omega, h.1, hbox54_to_54 h.2.1, fun hc => by omega⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-4) (by decide)) hit_dm2_ok
    exact ⟨35, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-5) (by decide)) hit_dm1_ok
    exact ⟨13, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-6) (by decide)) hit_d0_ok
    exact ⟨14, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-5) (-6) (by decide)) hit_dp1_ok
    exact ⟨12, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-4) (-6) (by decide)) hit_dp2_ok
    exact ⟨11, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-3) (-6) (by decide)) hit_dp3_ok
    exact ⟨33, by omega, h.1, hbox24_to_54 h.2.1, fun _ => h.2.2 rfl⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm54 (henc54 (-2) (-6) (by decide)) hit_dp4_ok
    exact ⟨184, by omega, h.1, hbox54_to_54 h.2.1, fun hc => by omega⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-1) (-6) (by decide)) hit_dp5_ok
    exact ⟨28, by omega, h.1, hbox24_to_54 h.2.1, fun hc => by omega⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 0 (-6) (by decide)) hit_dp6_ok
    exact ⟨13, by omega, h.1, hbox24_to_54 h.2.1, fun hc => by omega⟩

/-- **主定理 3（全部 12 条撞击轨道 / 48 种相位×轨道零滑翔机输出定理，`μ_Block = 0`）**：
    对任意撞击轨道 `-5 ≤ x₀ - y₀ ≤ 6`、任意相位 `ph : ℕ` 及任意入站起点（`x₀ ≤ -7 ∨ y₀ ≤ -7`），
    `Glider + Block` 必在有限时刻 `T` 后永久锁死于 `[-25, 24]²` 内的周期-2 有界灰烬，
    **严格输出 0 只逃逸滑翔机或飞船**；且当 `-2 ≤ x₀ - y₀ ≤ 3`（中心 6 条轨道）时彻底清零为空格局 `∅`！ -/
theorem gliderBlock_hit_all12_settle_zero_gliders (x0 y0 : Int) (ph : Nat)
    (hd1 : -5 ≤ x0 - y0) (hd2 : x0 - y0 ≤ 6) (hin : x0 ≤ -7 ∨ y0 ≤ -7) :
    ∃ T : Nat,
      (∀ t ≥ T, evolve (gliderBlockGrid x0 y0 ph) (t + 2) = evolve (gliderBlockGrid x0 y0 ph) t) ∧
      (∀ t ≥ T, ∀ p : Coord, p.1 < -25 ∨ p.1 > 24 ∨ p.2 < -25 ∨ p.2 > 24 →
        evolve (gliderBlockGrid x0 y0 ph) t p = false) ∧
      (-2 ≤ x0 - y0 ∧ x0 - y0 ≤ 3 →
        ∀ t ≥ T, ∀ p : Coord, evolve (gliderBlockGrid x0 y0 ph) t p = false) := by
  rcases gliderBlock_approach_to_canonical x0 y0 ph (by omega) (by omega) hin with ⟨t_pre, _, hend⟩
  rcases canonical_hit_settles (x0 - y0) hd1 hd2 with ⟨T0, _, hper, hbox, hzero⟩
  refine ⟨t_pre + T0, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : t = t_pre + (t - t_pre) := by omega
    have h2 : t + 2 = t_pre + ((t - t_pre) + 2) := by omega
    rw [h2, ← evolve_add_gb, hend, hper (t - t_pre) (by omega), ← hend, evolve_add_gb, ← h1]
  · intro t ht p hp
    have h1 : t = t_pre + (t - t_pre) := by omega
    rw [h1, ← evolve_add_gb, hend]
    exact hbox (t - t_pre) (by omega) p hp
  · intro hmid t ht p
    have h1 : t = t_pre + (t - t_pre) := by omega
    rw [h1, ← evolve_add_gb, hend]
    exact hzero hmid (t - t_pre) (by omega) p

/-! ## 七、全方向、全位置、全轨道通用二分主定理（`D₄` + 平移群） -/

/-- **主定理 4（全平面 `ℤ²` `Glider + Block` 完整二分定理）**：
    对任意 `D₄` 方向 `s : Sym8`、任意方块中心平移 `v ∈ ℤ²`、任意入站坐标 `(x₀, y₀)`（`x₀ ≤ -7 ∨ y₀ ≤ -7`）
    与任意初始相位 `ph : ℕ`，令合成格局为经 `s` 旋转反射并平移 `v` 后的 `Glider + Block`：
    - 要么滑翔机在一切时刻 `t : ℕ` 彻底错失方块（零相互作用）；
    - 要么碰撞在有限步内永久定型为以 `v` 为中心、半径 `≤ 25` 的周期-2 有界灰烬（零逃逸滑翔机，`μ_Block = 0`）！ -/
theorem gliderBlock_universal_dichotomy (s : Sym8) (v : Coord) (x0 y0 : Int) (ph : Nat)
    (hin : x0 ≤ -7 ∨ y0 ≤ -7) :
    let G_glid : Grid := fun p => gliderAt x0 y0 ph (sym8Apply s (coordSub p v))
    let G_blk  : Grid := fun p => block2x2Grid (sym8Apply s (coordSub p v))
    let G      : Grid := fun p => G_glid p || G_blk p
    (∀ t : Nat, evolve G t = fun p => evolve G_glid t p || G_blk p) ∨
    (∃ T : Nat,
      (∀ t ≥ T, evolve G (t + 2) = evolve G t) ∧
      (∀ t ≥ T, ∀ p : Coord,
        p.1 - v.1 < -25 ∨ p.1 - v.1 > 25 ∨ p.2 - v.2 < -25 ∨ p.2 - v.2 > 25 →
        evolve G t p = false)) := by
  intro G_glid G_blk G
  have htr : ∀ (g : Grid) (t : Nat) (p : Coord),
      evolve (fun q => g (sym8Apply s (coordSub q v))) t p =
        evolve g t (sym8Apply s (coordSub p v)) := by
    intro g t p
    have hfun : (fun q => g (sym8Apply s (coordSub q v))) =
        translate (-v.1, -v.2) (fun r => g (sym8Apply s r)) := by
      funext ⟨qx, qy⟩
      unfold translate coordAdd coordSub; dsimp only
      have heq : (qx - v.1, qy - v.2) = (qx + -v.1, qy + -v.2) := Prod.ext (by omega) (by omega)
      rw [heq]
    rw [hfun, evolve_translate, evolve_sym8]
    unfold coordAdd coordSub; dsimp only
    have heq : (p.1 + -v.1, p.2 + -v.2) = (p.1 - v.1, p.2 - v.2) := Prod.ext (by omega) (by omega)
    rw [heq]
  have hG_eq : G = fun q => gliderBlockGrid x0 y0 ph (sym8Apply s (coordSub q v)) := rfl
  by_cases hhit : -5 ≤ x0 - y0 ∧ x0 - y0 ≤ 6
  · right
    rcases gliderBlock_hit_all12_settle_zero_gliders x0 y0 ph hhit.1 hhit.2 hin with ⟨T, hper, hbox, _⟩
    refine ⟨T, ?_, ?_⟩
    · intro t ht; funext p
      rw [hG_eq, htr _ (t + 2) p, htr _ t p, hper t ht]
    · intro t ht p hp
      rw [hG_eq, htr _ t p]
      apply hbox t ht
      cases s <;> unfold sym8Apply coordSub at * <;> dsimp only at * <;> omega
  · left
    have hmiss : ∀ t : Nat, evolve (gliderBlockGrid x0 y0 ph) t =
        fun q => evolve (gliderAt x0 y0 ph) t q || block2x2Grid q := by
      by_cases hg : x0 - y0 = -6 ∨ x0 - y0 = 7
      · exact gliderBlock_grazing_miss_all_time x0 y0 ph hg hin
      · exact gliderBlock_far_miss_all_time x0 y0 ph (by omega)
    intro t; funext p
    rw [hG_eq, htr _ t p, hmiss t, htr (gliderAt x0 y0 ph) t p]

end IceNineLife
