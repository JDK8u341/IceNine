/-
  Pitch3UniversalAnnihilation.lean

  标准康威生命游戏（B3/S23）中**任意尺寸 `m × n`（宽度 `m` 与高度 `n` 均任意无界！）
  Pitch-3 `2×2` 方块阵列**的真有限支撑全平面湮灭、无超稳定、无永久死核、非黑洞与全点任意晚可重燃定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  核心数学突破与证明架构：
  1. **一维张量分解静物证明（`pitch3RectGrid_stillLife`）**：
     任意 `m × n` Pitch-3 方块阵列满足 `pitch3RectGrid m n (x, y) = inBlock1D m x && inBlock1D n y`。
     对任意死细胞 `(x, y)`，其 8 邻域活细胞数精确分解为 `count1D m x * count1D n y`，
     而每连续 3 个整数恰有一格 `≡ 2 (mod 3)`，故 `count1D ≤ 2`，乘积必落入 `{0, 1, 2, 4}`，
     绝不等于 `3`；对任意活细胞，同一 `2×2` 方块恰提供 `3` 个活邻居。由此直接证明任意 `m × n`
     Pitch-3 方块阵列均为严格静物！
  2. **三区无缝拼接定理（3-Zone Exact Gluing，`gluedWave_evolve`）**：
     对任意偶数宽度 `2k`（`k ≥ 2`），单行剥离波由 `k` 艘南行 `LWSS_S[0]`（间距 6）与左右两枚斜向滑翔机
     （`SE_GL[1]`、`SW_GL[3]`）组成。纯内核 31 步流式位板验证仅需两个极小模板：
     - 周期 6 无限条带模板 `p6`（`6 × 14`）
     - 最小边界模板 `g2`（`k = 2`，`30 × 14`）
     在全部 `t ∈ [0..31]` 时刻，`g2` 与 `p6` 在列 `x ∈ {4, 5, 6}` 上逐格完全一致！
     由此将左区（`x ≤ 5`）、周期内区（`6 ≤ x ≤ 6k - 7`）与右区（`x ≥ 6k - 6`）无缝拼接，
     对**一切 `k ≥ 2`** 同步建立精确 31 步演化并在 `t = 31` 彻底归零！
  3. **行间零诞生奇偶/上界封锁（`peel_row0_even`）**：
     在全部 `t ∈ [0..31]` 中，剥离波绝不越过 `y = 1`，且在 `y = 1` 行上：
     - `t ≤ 9` 时与原始 `2k` 方块行完全一致（从而间隙行 `y = 2` 上下活邻居数相等，总和为偶数 `2 * top ≠ 3`）；
     - `t ≥ 10` 时 `y = 1` 全灭（从而 `y = 2` 活邻居数 `≤ 2 ≠ 3`）。
     故剩余 `n - 1` 行方块在 `y ≥ 3` 纹丝不动，波 0 在 `t = 31` 将第 0 行彻底剥离！
  4. **多波齐射与无干涉平移归纳（`pitch3_even_annihilates_D`）**：
     以 `96` 代（`24` 个 4 步周期）为波间距并发部署 `n` 组波，并允许整体提前 `4 * D` 代发射以远离任意
     给定的有限种子定义域 `seed.domain`。每一组飞船在整个自由飞行与前波剥离期间均保持严格切比雪夫
     距离 `Sep3`（`≥ 3`），对行高 `n` 归纳即得全部 `n` 行彻底清零！
  5. **两类主定理与全部推论**：
     - **主定理 A（`pitch3_even_rect_finiteSupport_annihilable`）**：
       对**任意** `k ≥ 2, n : Nat` 及**完全任意定义域 `seed.domain`**（允许任意厚死边框！）的有限种子，
       只要其匹配 `2k × n` Pitch-3 阵列，即存在真有限支撑全平面湮灭器（`¬B, ¬S, ¬D, R`）。
     - **主定理 B（`pitch3_rect_array_finiteSupport_annihilable`）**：
       对**一切** `m, n : Nat`（无论奇偶、含 `15×15`, `100×100`, `1001×999`）及任意紧包围盒
       `[0, 3m) × [0, 3n)` 内的有限种子，通过右侧补齐至偶数宽 `2 * max 2 ((m+1)/2)`，
       全部存在真有限支撑全平面湮灭器（`¬B, ¬S, ¬D, R`）！
-/

import IceNineLife.Pitch4LatticeAnnihilation

namespace IceNineLife

/-! ### 第一部分：任意 `m × n` Pitch-3 方块阵列的张量定义与静物定理 -/

/-- 一维 Pitch-3 块指示函数：`0 ≤ z < 3k` 且 `z % 3 ≠ 2`。 -/
def inBlock1D (k : Nat) (z : Int) : Bool :=
  decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2)

/-- 任意 `m × n` Pitch-3 `2×2` 方块阵列（位于 `[0, 3m-2] × [0, 3n-2]`）。 -/
def pitch3RectGrid (m n : Nat) : Grid :=
  fun p => inBlock1D m p.1 && inBlock1D n p.2

private def count1D (k : Nat) (z : Int) : Nat :=
  boolToNat (inBlock1D k (z - 1)) + boolToNat (inBlock1D k z) + boolToNat (inBlock1D k (z + 1))

private theorem count1D_le2 (k : Nat) (z : Int) : count1D k z ≤ 2 := by
  unfold count1D inBlock1D
  have hmod : (z - 1) % 3 = 2 ∨ z % 3 = 2 ∨ (z + 1) % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hf : decide (0 ≤ z - 1 ∧ z - 1 < 3 * (k : Int) ∧ (z - 1) % 3 ≠ 2) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hf]; cases decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2) <;>
      cases decide (0 ≤ z + 1 ∧ z + 1 < 3 * (k : Int) ∧ (z + 1) % 3 ≠ 2) <;> simp [boolToNat]
  · have hf : decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hf]; cases decide (0 ≤ z - 1 ∧ z - 1 < 3 * (k : Int) ∧ (z - 1) % 3 ≠ 2) <;>
      cases decide (0 ≤ z + 1 ∧ z + 1 < 3 * (k : Int) ∧ (z + 1) % 3 ≠ 2) <;> simp [boolToNat]
  · have hf : decide (0 ≤ z + 1 ∧ z + 1 < 3 * (k : Int) ∧ (z + 1) % 3 ≠ 2) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hf]; cases decide (0 ≤ z - 1 ∧ z - 1 < 3 * (k : Int) ∧ (z - 1) % 3 ≠ 2) <;>
      cases decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2) <;> simp [boolToNat]

private theorem count1D_eq2_of_inBlock1D {k : Nat} {z : Int} (h : inBlock1D k z = true) :
    count1D k z = 2 := by
  unfold inBlock1D at h
  have hprop := of_decide_eq_true h
  unfold count1D inBlock1D
  have hmod : z % 3 = 0 ∨ z % 3 = 1 := by omega
  rcases hmod with hm | hm
  · have hm1 : decide (0 ≤ z - 1 ∧ z - 1 < 3 * (k : Int) ∧ (z - 1) % 3 ≠ 2) = false := by
      rw [decide_eq_false_iff_not]; omega
    have h0 : decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2) = true := by
      rw [decide_eq_true_iff]; omega
    have hp1 : decide (0 ≤ z + 1 ∧ z + 1 < 3 * (k : Int) ∧ (z + 1) % 3 ≠ 2) = true := by
      rw [decide_eq_true_iff]; omega
    rw [hm1, h0, hp1]; rfl
  · have hm1 : decide (0 ≤ z - 1 ∧ z - 1 < 3 * (k : Int) ∧ (z - 1) % 3 ≠ 2) = true := by
      rw [decide_eq_true_iff]; omega
    have h0 : decide (0 ≤ z ∧ z < 3 * (k : Int) ∧ z % 3 ≠ 2) = true := by
      rw [decide_eq_true_iff]; omega
    have hp1 : decide (0 ≤ z + 1 ∧ z + 1 < 3 * (k : Int) ∧ (z + 1) % 3 ≠ 2) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hm1, h0, hp1]; rfl

private theorem boolToNat_and (a b : Bool) : boolToNat (a && b) = boolToNat a * boolToNat b := by
  cases a <;> cases b <;> rfl

private theorem mul3_expand (a0 a1 a2 b0 b1 b2 : Nat) :
    a1 * b1 + (a0 * b0 + a0 * b1 + a0 * b2 + a1 * b0 + a1 * b2 + a2 * b0 + a2 * b1 + a2 * b2) =
      (a0 + a1 + a2) * (b0 + b1 + b2) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

private theorem pitch3Rect_box3x3_sum (m n : Nat) (x y : Int) :
    boolToNat (pitch3RectGrid m n (x, y)) + liveNeighbors (pitch3RectGrid m n) (x, y) =
      count1D m x * count1D n y := by
  unfold liveNeighbors pitch3RectGrid count1D
  simp only [coordAdd, boolToNat_and]
  have hxm : x + -1 = x - 1 := by omega
  have hym : y + -1 = y - 1 := by omega
  have hx0 : x + 0 = x := by omega
  have hy0 : y + 0 = y := by omega
  rw [hxm, hym, hx0, hy0]
  exact mul3_expand (boolToNat (inBlock1D m (x - 1))) (boolToNat (inBlock1D m x)) (boolToNat (inBlock1D m (x + 1)))
    (boolToNat (inBlock1D n (y - 1))) (boolToNat (inBlock1D n y)) (boolToNat (inBlock1D n (y + 1)))

/-- **定理 1（任意 `m × n` Pitch-3 方块阵列皆为严格静物）**。 -/
theorem pitch3RectGrid_stillLife (m n : Nat) : step (pitch3RectGrid m n) = pitch3RectGrid m n := by
  funext ⟨x, y⟩
  have hsum := pitch3Rect_box3x3_sum m n x y
  unfold step
  cases hv : pitch3RectGrid m n (x, y) with
  | true =>
    have hxy := Bool.and_eq_true _ _ |>.mp hv
    have hx2 := count1D_eq2_of_inBlock1D hxy.1
    have hy2 := count1D_eq2_of_inBlock1D hxy.2
    rw [hv, hx2, hy2] at hsum
    have h1 : boolToNat true = 1 := rfl
    rw [h1] at hsum
    have hln : liveNeighbors (pitch3RectGrid m n) (x, y) = 3 := by omega
    rw [hln]; rfl
  | false =>
    rw [hv] at hsum
    have h0 : boolToNat false = 0 := rfl
    rw [h0] at hsum
    have hx := count1D_le2 m x
    have hy := count1D_le2 n y
    have hne3 : liveNeighbors (pitch3RectGrid m n) (x, y) ≠ 3 := by
      have h1 : count1D m x = 0 ∨ count1D m x = 1 ∨ count1D m x = 2 := by omega
      have h2 : count1D n y = 0 ∨ count1D n y = 1 ∨ count1D n y = 2 := by omega
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        (rw [h1, h2] at hsum; omega)
    cases hln : liveNeighbors (pitch3RectGrid m n) (x, y) with
    | zero => rfl
    | succ k1 => cases k1 with
      | zero => rfl
      | succ k2 => cases k2 with
        | zero => rfl
        | succ k3 => cases k3 with
          | zero => exact False.elim (hne3 hln)
          | succ _ => rfl

theorem pitch3RectGrid_evolve (m n t : Nat) : evolve (pitch3RectGrid m n) t = pitch3RectGrid m n := by
  induction t with
  | zero => rfl
  | succ k ih => change step (evolve (pitch3RectGrid m n) k) = _; rw [ih, pitch3RectGrid_stillLife]

/-! ### 第二部分：通用位打包工具与纯内核 31 步流式位板验证（`p6` 与 `g2`） -/

private def rowAt (b : List Nat) (r : Nat) : Nat :=
  match b, r with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => rowAt xs k

private def bitAt (m c : Nat) : Bool :=
  (m / 2 ^ c) % 2 == 1

private def bitNat (m c : Nat) : Nat :=
  (m / 2 ^ c) % 2

private def packBits (w : Nat) (f : Nat → Bool) : Nat :=
  match w with
  | 0 => 0
  | w' + 1 =>
    let rest := packBits w' f
    if f w' then 2 ^ w' + rest else rest

private theorem bitAt_zero (c : Nat) : bitAt 0 c = false := by
  unfold bitAt; simp

private theorem bitNat_eq_boolToNat (m c : Nat) : bitNat m c = boolToNat (bitAt m c) := by
  unfold bitNat bitAt boolToNat
  have h : (m / 2 ^ c) % 2 = 0 ∨ (m / 2 ^ c) % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem packBits_lt (w : Nat) (f : Nat → Bool) : packBits w f < 2 ^ w := by
  induction w with
  | zero => simp [packBits]
  | succ w' ih =>
    unfold packBits
    have hpow : 2 ^ (w' + 1) = 2 ^ w' + 2 ^ w' := by rw [Nat.pow_succ]; omega
    cases f w' <;> simp <;> omega

private theorem bitAt_add_pow_of_lt {acc w c : Nat} (hlt : acc < 2 ^ w) :
    bitAt (2 ^ w + acc) c = (if c = w then true else bitAt acc c) := by
  unfold bitAt
  by_cases hcw : c = w
  · subst hcw
    simp only [↓reduceIte]
    have hpos : 0 < 2 ^ c := Nat.pow_pos (by omega)
    have hdiv : (2 ^ c + acc) / 2 ^ c = 1 := by
      have h1 : 2 ^ c + acc = acc + 2 ^ c * 1 := by omega
      rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
    rw [hdiv]; rfl
  · simp only [hcw, ↓reduceIte]
    by_cases hltc : c < w
    · have hpos : 0 < 2 ^ c := Nat.pow_pos (by omega)
      have hsplit : w = c + ((w - c - 1) + 1) := by omega
      have hpow : 2 ^ w = 2 ^ c * (2 * 2 ^ (w - c - 1)) := by
        rw [Nat.mul_comm 2 (2 ^ (w - c - 1)), ← Nat.pow_succ, ← Nat.pow_add, ← hsplit]
      have hdiv : (2 ^ w + acc) / 2 ^ c = acc / 2 ^ c + 2 * 2 ^ (w - c - 1) := by
        rw [Nat.add_comm, hpow, Nat.add_mul_div_left _ _ hpos]
      rw [hdiv]
      have hmod : (acc / 2 ^ c + 2 * 2 ^ (w - c - 1)) % 2 = (acc / 2 ^ c) % 2 := by omega
      rw [hmod]
    · have hge : w + 1 ≤ c := by omega
      have hpow1 : 2 ^ (w + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hge
      have hpow2 : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
      have hlt1 : 2 ^ w + acc < 2 ^ c := by omega
      have hlt2 : acc < 2 ^ c := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem bitAt_packBits (w : Nat) (f : Nat → Bool) (c : Nat) :
    bitAt (packBits w f) c = (if c < w then f c else false) := by
  induction w with
  | zero => simp [packBits, bitAt_zero]
  | succ w' ih =>
    unfold packBits; dsimp only
    cases hf : f w' with
    | true =>
      simp only [↓reduceIte]
      rw [bitAt_add_pow_of_lt (packBits_lt w' f), ih]
      by_cases hcw : c = w'
      · subst hcw; simp [hf]
      · simp only [hcw, ↓reduceIte]
        by_cases hlt : c < w'
        · have hlt' : c < w' + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (c < w' + 1) := by omega
          simp [hlt, hlt']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hcw : c = w'
      · subst hcw; simp [hf]
      · by_cases hlt : c < w'
        · have hlt' : c < w' + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (c < w' + 1) := by omega
          simp [hlt, hlt']

private theorem rowAt_map_range (n : Nat) (f : Nat → Nat) (r : Nat) (hr : r < n) :
    rowAt ((List.range n).map f) r = f r := by
  have hget : ∀ (L : List Nat) (k : Nat) (hk : k < L.length), rowAt L k = L[k]'hk := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k' => exact ih k' (by simp at hk; omega)
  have hlen : ((List.range n).map f).length = n := by simp
  rw [hget _ r (by rw [hlen]; exact hr)]
  simp

private def p6Init : List Nat := [0, 5, 8, 8, 9, 14, 0, 0, 0, 0, 0, 27, 27, 0]

private def g2Init : List Nat :=
  [0, 332810, 532492, 67641348, 50930688, 101595136, 0, 0, 0, 0, 0, 1797120, 1797120, 0]

private def p6StepRow (rm rc rp : Nat) : Nat :=
  packBits 6 fun c =>
    let cm := (c + 5) % 6
    let cp := (c + 1) % 6
    let n := bitNat rm cm + bitNat rm c + bitNat rm cp +
             bitNat rc cm + bitNat rc cp +
             bitNat rp cm + bitNat rp c + bitNat rp cp
    n == 3 || (bitAt rc c && n == 2)

private def stepP6 (b : List Nat) : List Nat :=
  (List.range 14).map fun idx =>
    let rm := if idx == 0 then 0 else rowAt b (idx - 1)
    let rc := rowAt b idx
    let rp := if idx == 13 then 0 else rowAt b (idx + 1)
    p6StepRow rm rc rp

private def g2StepRow (rm rc rp : Nat) : Nat :=
  packBits 30 fun c =>
    let nL := if c == 0 then 0 else bitNat rm (c - 1) + bitNat rc (c - 1) + bitNat rp (c - 1)
    let nM := bitNat rm c + bitNat rp c
    let nR := if c == 29 then 0 else bitNat rm (c + 1) + bitNat rc (c + 1) + bitNat rp (c + 1)
    let n := nL + nM + nR
    n == 3 || (bitAt rc c && n == 2)

private def stepG2 (b : List Nat) : List Nat :=
  (List.range 14).map fun idx =>
    let rm := if idx == 0 then 0 else rowAt b (idx - 1)
    let rc := rowAt b idx
    let rp := if idx == 13 then 0 else rowAt b (idx + 1)
    g2StepRow rm rc rp

private def boardAt : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => boardAt xs k

private def p6Trace : List (List Nat) := [
  [0, 5, 8, 8, 9, 14, 0, 0, 0, 0, 0, 27, 27, 0],
  [0, 0, 12, 28, 26, 14, 4, 0, 0, 0, 0, 27, 27, 0],
  [0, 0, 20, 2, 2, 18, 14, 0, 0, 0, 0, 27, 27, 0],
  [0, 0, 0, 6, 7, 11, 14, 4, 0, 0, 0, 27, 27, 0],
  [0, 0, 0, 5, 8, 8, 9, 14, 0, 0, 0, 27, 27, 0],
  [0, 0, 0, 0, 12, 28, 26, 14, 4, 0, 0, 27, 27, 0],
  [0, 0, 0, 0, 20, 2, 2, 18, 14, 0, 0, 27, 27, 0],
  [0, 0, 0, 0, 0, 6, 7, 11, 14, 4, 0, 27, 27, 0],
  [0, 0, 0, 0, 0, 5, 8, 8, 9, 14, 14, 27, 27, 0],
  [0, 0, 0, 0, 0, 0, 12, 28, 26, 17, 0, 0, 27, 0],
  [0, 0, 0, 0, 0, 0, 20, 2, 2, 56, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 6, 21, 16, 16, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 14, 36, 16, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4, 14, 22, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 14, 0, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def g2Trace : List (List Nat) := [
  [0, 332810, 532492, 67641348, 50930688, 101595136, 0, 0, 0, 0, 0, 1797120, 1797120, 0],
  [0, 8, 798730, 35418124, 18507776, 118372352, 266240, 0, 0, 0, 0, 1797120, 1797120, 0],
  [0, 4, 1331224, 133132, 84019200, 51529728, 34486272, 0, 0, 0, 0, 1797120, 1797120, 0],
  [0, 8, 16, 399388, 17243136, 84618240, 51263488, 266240, 0, 0, 0, 1797120, 1797120, 0],
  [0, 0, 20, 332824, 34086920, 25698304, 50930688, 931840, 0, 0, 0, 1797120, 1797120, 0],
  [0, 0, 16, 20, 17575960, 10252288, 60450816, 931840, 266240, 0, 0, 1797120, 1797120, 0],
  [0, 0, 8, 48, 1331224, 42076160, 25298944, 17975296, 931840, 0, 0, 1797120, 1797120, 0],
  [0, 0, 16, 32, 56, 8787968, 42408960, 25897984, 931840, 266240, 0, 1797120, 1797120, 0],
  [0, 0, 0, 40, 48, 17110032, 13115392, 25698304, 599040, 931840, 931840, 1797120, 1797120, 0],
  [0, 0, 0, 32, 40, 8388656, 4993024, 31223808, 1730560, 1131520, 0, 0, 1797120, 0],
  [0, 0, 0, 16, 96, 48, 24399872, 12716032, 8521728, 1630208, 0, 0, 0, 0],
  [0, 0, 0, 32, 64, 2097264, 6291456, 17176576, 12931072, 16384, 16384, 0, 0, 0],
  [0, 0, 0, 0, 80, 6291552, 6291488, 2504704, 8689664, 16384, 0, 0, 0, 0],
  [0, 0, 0, 0, 64, 6291536, 1052768, 2500608, 411648, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 32, 2097344, 5247072, 927744, 397312, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 64, 2097280, 3936480, 665600, 659456, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2621600, 2887872, 141376, 4096, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 786560, 790688, 272576, 4096, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 786496, 135552, 796864, 4096, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 262272, 135424, 272832, 4096, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 397632, 10624, 4224, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4352, 10560, 4480, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4224, 11008, 4480, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4352, 10752, 4992, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4096, 11904, 5888, 256, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 7168, 8192, 4224, 256, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2048, 6144, 8192, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 6144, 6144, 4096, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 6144, 8192, 6144, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 4096, 8192, 4096, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 12288, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def p6State (t : Nat) : List Nat := boardAt p6Trace t
private def g2State (t : Nat) : List Nat := boardAt g2Trace t

/-- 将 `p6` 位板解码为 `ℤ²` 上的周期-6 格局（`y ∈ [-11..2]` 对应行 `0..13`，`x % 6`）。 -/
private def p6Grid (b : List Nat) : Grid :=
  fun p =>
    if -11 ≤ p.2 ∧ p.2 ≤ 2 then
      bitAt (rowAt b (p.2 + 11).toNat) (p.1 % 6).toNat
    else false

/-- 将 `g2` 位板解码为 `ℤ²` 上的有限格局（`x ∈ [-10..19]` 对应列 `0..29`，`y ∈ [-11..2]` 对应行 `0..13`）。 -/
private def g2Grid (b : List Nat) : Grid :=
  fun p =>
    if -10 ≤ p.1 ∧ p.1 ≤ 19 ∧ -11 ≤ p.2 ∧ p.2 ≤ 2 then
      bitAt (rowAt b (p.2 + 11).toNat) (p.1 + 10).toNat
    else false

/-- 单步验证 `p6` / `g2` 的外边框清零、缝隙列 `{4, 5, 6}` 一致性、`y = 1` 行不变量与 `t = 31` 全零。 -/
private def checkStepInv (t : Nat) (p g : List Nat) : Bool :=
  let borderOK :=
    rowAt p 0 == 0 && rowAt p 13 == 0 &&
    rowAt g 0 == 0 && rowAt g 13 == 0 &&
    (List.range 14).all (fun r => !bitAt (rowAt g r) 0 && !bitAt (rowAt g r) 29)
  let seamOK :=
    (List.range 14).all (fun r =>
      bitAt (rowAt g r) 14 == bitAt (rowAt p r) 4 &&
      bitAt (rowAt g r) 15 == bitAt (rowAt p r) 5 &&
      bitAt (rowAt g r) 16 == bitAt (rowAt p r) 0)
  let row1OK :=
    if t ≤ 9 then rowAt p 12 == 27 && rowAt g 12 == 1797120
    else rowAt p 12 == 0 && rowAt g 12 == 0
  let endOK :=
    if t == 31 then (List.range 14).all (fun r => rowAt p r == 0 && rowAt g r == 0)
    else true
  borderOK && seamOK && row1OK && endOK

private theorem checkTraceInv_ok :
    (List.range 32).all (fun t => checkStepInv t (p6State t) (g2State t)) = true := by decide

private theorem checkTraceStep_0_15 :
    (List.range 16).all (fun t =>
      stepP6 (p6State t) == p6State (t + 1) && stepG2 (g2State t) == g2State (t + 1)) = true := by decide

private theorem checkTraceStep_16_30 :
    (List.range 15).all (fun k =>
      let t := k + 16
      stepP6 (p6State t) == p6State (t + 1) && stepG2 (g2State t) == g2State (t + 1)) = true := by decide

private theorem checkTrace32_extract (t : Nat) (ht : t ≤ 31) :
    checkStepInv t (p6State t) (g2State t) = true :=
  List.all_eq_true.mp checkTraceInv_ok t (List.mem_range.mpr (by omega))

private theorem p6_g2_step_eq (t : Nat) (ht : t < 31) :
    stepP6 (p6State t) = p6State (t + 1) ∧ stepG2 (g2State t) = g2State (t + 1) := by
  by_cases h16 : t < 16
  · have h := List.all_eq_true.mp checkTraceStep_0_15 t (List.mem_range.mpr h16)
    simpa [Bool.and_eq_true, beq_iff_eq] using h
  · have h := List.all_eq_true.mp checkTraceStep_16_30 (t - 16) (List.mem_range.mpr (by omega))
    have ht' : t - 16 + 16 = t := by omega
    simpa [ht', Bool.and_eq_true, beq_iff_eq] using h

private theorem lifeRule_eq_bool (c : Bool) (n : Nat) :
    lifeRule c n = (n == 3 || (c && n == 2)) := by
  cases c <;> (cases n with
    | zero => rfl
    | succ k1 => cases k1 with
      | zero => rfl
      | succ k2 => cases k2 with
        | zero => rfl
        | succ k3 => cases k3 with
          | zero => rfl
          | succ _ => rfl)

private theorem p6Grid_step {b : List Nat}
    (hb0 : rowAt b 0 = 0) (hb13 : rowAt b 13 = 0) :
    step (p6Grid b) = p6Grid (stepP6 b) := by
  funext ⟨x, y⟩
  by_cases hy : -11 ≤ y ∧ y ≤ 2
  · have hidx_lt : (y + 11).toNat < 14 := by omega
    have hcm : ((x + -1) % 6).toNat = ((x % 6).toNat + 5) % 6 := by omega
    have hcp : ((x + 1) % 6).toNat = ((x % 6).toNat + 1) % 6 := by omega
    have hc_lt : (x % 6).toNat < 6 := by omega
    have hrhs : p6Grid (stepP6 b) (x, y) =
        let idx := (y + 11).toNat
        let rm := if idx == 0 then 0 else rowAt b (idx - 1)
        let rc := rowAt b idx
        let rp := if idx == 13 then 0 else rowAt b (idx + 1)
        let c := (x % 6).toNat
        let cm := (c + 5) % 6
        let cp := (c + 1) % 6
        let n := bitNat rm cm + bitNat rm c + bitNat rm cp +
                 bitNat rc cm + bitNat rc cp +
                 bitNat rp cm + bitNat rp c + bitNat rp cp
        n == 3 || (bitAt rc c && n == 2) := by
      unfold p6Grid stepP6
      simp only [hy, and_self, ↓reduceIte, rowAt_map_range 14 _ _ hidx_lt]
      unfold p6StepRow
      rw [bitAt_packBits]
      simp only [hc_lt, ↓reduceIte]
    rw [hrhs]
    have hrowM : ∀ ax : Int, p6Grid b (ax, y + -1) =
        bitAt (if (y + 11).toNat == 0 then 0 else rowAt b ((y + 11).toNat - 1)) (ax % 6).toNat := by
      intro ax; unfold p6Grid; dsimp only
      by_cases hy0 : y = -11
      · subst hy0; simp [bitAt_zero]
      · have hin : -11 ≤ y + -1 ∧ y + -1 ≤ 2 := by omega
        have hne0 : ((y + 11).toNat == 0) = false := by simp [beq_eq_false_iff_ne]; omega
        have hidx : (y + -1 + 11).toNat = (y + 11).toNat - 1 := by omega
        simp [hin, hne0, hidx]
    have hrow0 : ∀ ax : Int, p6Grid b (ax, y) = bitAt (rowAt b (y + 11).toNat) (ax % 6).toNat := by
      intro ax; unfold p6Grid; simp [hy]
    have hrowP : ∀ ax : Int, p6Grid b (ax, y + 1) =
        bitAt (if (y + 11).toNat == 13 then 0 else rowAt b ((y + 11).toNat + 1)) (ax % 6).toNat := by
      intro ax; unfold p6Grid; dsimp only
      by_cases hy2 : y = 2
      · subst hy2; simp [bitAt_zero]
      · have hin : -11 ≤ y + 1 ∧ y + 1 ≤ 2 := by omega
        have hne13 : ((y + 11).toNat == 13) = false := by simp [beq_eq_false_iff_ne]; omega
        have hidx : (y + 1 + 11).toNat = (y + 11).toNat + 1 := by omega
        simp [hin, hne13, hidx]
    unfold step liveNeighbors
    simp only [coordAdd, Int.add_zero, hrow0, hrowM, hrowP, hcm, hcp, ← bitNat_eq_boolToNat, lifeRule_eq_bool]
    have hadd : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : Nat,
        a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = a1 + a4 + a6 + a2 + a7 + a3 + a5 + a8 := by omega
    rw [hadd]
  · have hrhs : p6Grid (stepP6 b) (x, y) = false := by unfold p6Grid; simp [hy]
    rw [hrhs]
    apply step_uniform_neighborhood (p6Grid b) (x, y) false
    intro dx dy _ _ _ _
    unfold p6Grid coordAdd; dsimp only
    by_cases hin : -11 ≤ y + dy ∧ y + dy ≤ 2
    · simp only [hin, and_self, ↓reduceIte]
      have hborder : y + dy = -11 ∨ y + dy = 2 := by omega
      rcases hborder with h | h
      · rw [h]; simp [hb0, bitAt_zero]
      · rw [h]; simp [hb13, bitAt_zero]
    · simp [hin]

private theorem g2Grid_step {b : List Nat}
    (hb0 : rowAt b 0 = 0) (hb13 : rowAt b 13 = 0)
    (hside : ∀ r < 14, bitAt (rowAt b r) 0 = false ∧ bitAt (rowAt b r) 29 = false) :
    step (g2Grid b) = g2Grid (stepG2 b) := by
  funext ⟨x, y⟩
  by_cases hbox : -10 ≤ x ∧ x ≤ 19 ∧ -11 ≤ y ∧ y ≤ 2
  · have hidx_lt : (y + 11).toNat < 14 := by omega
    have hc_lt : (x + 10).toNat < 30 := by omega
    have hrhs : g2Grid (stepG2 b) (x, y) =
        let idx := (y + 11).toNat
        let rm := if idx == 0 then 0 else rowAt b (idx - 1)
        let rc := rowAt b idx
        let rp := if idx == 13 then 0 else rowAt b (idx + 1)
        let c := (x + 10).toNat
        let nL := if c == 0 then 0 else bitNat rm (c - 1) + bitNat rc (c - 1) + bitNat rp (c - 1)
        let nM := bitNat rm c + bitNat rp c
        let nR := if c == 29 then 0 else bitNat rm (c + 1) + bitNat rc (c + 1) + bitNat rp (c + 1)
        let n := nL + nM + nR
        n == 3 || (bitAt rc c && n == 2) := by
      unfold g2Grid stepG2
      simp only [hbox, and_self, ↓reduceIte, rowAt_map_range 14 _ _ hidx_lt]
      unfold g2StepRow
      rw [bitAt_packBits]
      simp only [hc_lt, ↓reduceIte]
    rw [hrhs]
    have hrowVal : ∀ (ax ay : Int), -10 ≤ ax → ax ≤ 19 →
        g2Grid b (ax, ay) =
          if -11 ≤ ay ∧ ay ≤ 2 then bitAt (rowAt b (ay + 11).toNat) (ax + 10).toNat else false := by
      intro ax ay h1 h2; unfold g2Grid; dsimp only
      by_cases hay : -11 ≤ ay ∧ ay ≤ 2
      · have : -10 ≤ ax ∧ ax ≤ 19 ∧ -11 ≤ ay ∧ ay ≤ 2 := ⟨h1, h2, hay⟩
        simp [this]
      · have : ¬ (-10 ≤ ax ∧ ax ≤ 19 ∧ -11 ≤ ay ∧ ay ≤ 2) := fun h => hay h.2.2
        simp [hay]
    have hL : ∀ ay : Int,
        g2Grid b (x + -1, ay) =
          if (x + 10).toNat == 0 then false
          else if -11 ≤ ay ∧ ay ≤ 2 then bitAt (rowAt b (ay + 11).toNat) ((x + 10).toNat - 1) else false := by
      intro ay
      by_cases hx0 : (x + 10).toNat = 0
      · have hnot : ¬ (-10 ≤ x + -1 ∧ x + -1 ≤ 19 ∧ -11 ≤ ay ∧ ay ≤ 2) := by omega
        unfold g2Grid; simp [hx0, hnot]
      · have hne : ((x + 10).toNat == 0) = false := by simp [beq_eq_false_iff_ne, hx0]
        rw [hne, hrowVal (x + -1) ay (by omega) (by omega)]
        have hc : (x + -1 + 10).toNat = (x + 10).toNat - 1 := by omega
        simp [hc]
    have hR : ∀ ay : Int,
        g2Grid b (x + 1, ay) =
          if (x + 10).toNat == 29 then false
          else if -11 ≤ ay ∧ ay ≤ 2 then bitAt (rowAt b (ay + 11).toNat) ((x + 10).toNat + 1) else false := by
      intro ay
      by_cases hx29 : (x + 10).toNat = 29
      · have hnot : ¬ (-10 ≤ x + 1 ∧ x + 1 ≤ 19 ∧ -11 ≤ ay ∧ ay ≤ 2) := by omega
        unfold g2Grid; simp [hx29, hnot]
      · have hne : ((x + 10).toNat == 29) = false := by simp [beq_eq_false_iff_ne, hx29]
        rw [hne, hrowVal (x + 1) ay (by omega) (by omega)]
        have hc : (x + 1 + 10).toNat = (x + 10).toNat + 1 := by omega
        simp [hc]
    have hM : ∀ ay : Int,
        g2Grid b (x, ay) =
          if -11 ≤ ay ∧ ay ≤ 2 then bitAt (rowAt b (ay + 11).toNat) (x + 10).toNat else false :=
      fun ay => hrowVal x ay hbox.1 hbox.2.1
    have hrowM : ∀ c : Nat,
        (if -11 ≤ y + -1 ∧ y + -1 ≤ 2 then bitAt (rowAt b (y + -1 + 11).toNat) c else false) =
        bitAt (if (y + 11).toNat == 0 then 0 else rowAt b ((y + 11).toNat - 1)) c := by
      intro c
      by_cases hy0 : y = -11
      · subst hy0; simp [bitAt_zero]
      · have hin : -11 ≤ y + -1 ∧ y + -1 ≤ 2 := by omega
        have hne : ((y + 11).toNat == 0) = false := by simp [beq_eq_false_iff_ne]; omega
        have hr : (y + -1 + 11).toNat = (y + 11).toNat - 1 := by omega
        simp [hin, hne, hr]
    have hrowP : ∀ c : Nat,
        (if -11 ≤ y + 1 ∧ y + 1 ≤ 2 then bitAt (rowAt b (y + 1 + 11).toNat) c else false) =
        bitAt (if (y + 11).toNat == 13 then 0 else rowAt b ((y + 11).toNat + 1)) c := by
      intro c
      by_cases hy2 : y = 2
      · subst hy2; simp [bitAt_zero]
      · have hin : -11 ≤ y + 1 ∧ y + 1 ≤ 2 := by omega
        have hne : ((y + 11).toNat == 13) = false := by simp [beq_eq_false_iff_ne]; omega
        have hr : (y + 1 + 11).toNat = (y + 11).toNat + 1 := by omega
        simp [hin, hne, hr]
    have hrow0 : ∀ c : Nat,
        (if -11 ≤ y ∧ y ≤ 2 then bitAt (rowAt b (y + 11).toNat) c else false) =
        bitAt (rowAt b (y + 11).toNat) c := fun c => by
      have hin : -11 ≤ y ∧ y ≤ 2 := hbox.2.2
      simp [hin]
    unfold step liveNeighbors
    simp only [coordAdd, Int.add_zero, hL, hM, hR, hrowM, hrow0, hrowP, lifeRule_eq_bool]
    have h0 : boolToNat false = 0 := rfl
    by_cases hc0 : (x + 10).toNat = 0
    · have hne29 : ((x + 10).toNat == 29) = false := by simp [beq_eq_false_iff_ne]; omega
      have heq0 : ((x + 10).toNat == 0) = true := by simp [hc0]
      simp only [heq0, hne29, ↓reduceIte, Bool.false_eq_true, h0, ← bitNat_eq_boolToNat]
      have hsum : 0 + 0 + 0 + bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) (x + 10).toNat +
          bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) (x + 10).toNat +
          bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) ((x + 10).toNat + 1) +
          bitNat (rowAt b (y + 11).toNat) ((x + 10).toNat + 1) +
          bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) ((x + 10).toNat + 1) =
        0 + (bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) (x + 10).toNat +
          bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) (x + 10).toNat) +
          (bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) ((x + 10).toNat + 1) +
          bitNat (rowAt b (y + 11).toNat) ((x + 10).toNat + 1) +
          bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) ((x + 10).toNat + 1)) := by omega
      rw [hsum]
    · by_cases hc29 : (x + 10).toNat = 29
      · have hne0 : ((x + 10).toNat == 0) = false := by simp [beq_eq_false_iff_ne]; omega
        have heq29 : ((x + 10).toNat == 29) = true := by simp [hc29]
        simp only [hne0, heq29, ↓reduceIte, Bool.false_eq_true, h0, ← bitNat_eq_boolToNat]
        have hsum : bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) ((x + 10).toNat - 1) +
            bitNat (rowAt b (y + 11).toNat) ((x + 10).toNat - 1) +
            bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) ((x + 10).toNat - 1) +
            bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) (x + 10).toNat +
            bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) (x + 10).toNat +
            0 + 0 + 0 =
          bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) ((x + 10).toNat - 1) +
            bitNat (rowAt b (y + 11).toNat) ((x + 10).toNat - 1) +
            bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) ((x + 10).toNat - 1) +
            (bitNat (if ((y + 11).toNat == 0) = true then 0 else rowAt b ((y + 11).toNat - 1)) (x + 10).toNat +
            bitNat (if ((y + 11).toNat == 13) = true then 0 else rowAt b ((y + 11).toNat + 1)) (x + 10).toNat) + 0 := by omega
        rw [hsum]
      · have hne0 : ((x + 10).toNat == 0) = false := by simp [beq_eq_false_iff_ne]; omega
        have hne29 : ((x + 10).toNat == 29) = false := by simp [beq_eq_false_iff_ne]; omega
        simp only [hne0, hne29, Bool.false_eq_true, ↓reduceIte, ← bitNat_eq_boolToNat]
        have hsum : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : Nat,
            a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = (a1 + a2 + a3) + (a4 + a5) + (a6 + a7 + a8) := by omega
        rw [hsum]
  · have hrhs : g2Grid (stepG2 b) (x, y) = false := by unfold g2Grid; simp [hbox]
    rw [hrhs]
    apply step_uniform_neighborhood (g2Grid b) (x, y) false
    intro dx dy _ _ _ _
    unfold g2Grid coordAdd; dsimp only
    by_cases hin : -10 ≤ x + dx ∧ x + dx ≤ 19 ∧ -11 ≤ y + dy ∧ y + dy ≤ 2
    · simp only [hin, and_self, ↓reduceIte]
      have hborder : x + dx = -10 ∨ x + dx = 19 ∨ y + dy = -11 ∨ y + dy = 2 := by omega
      rcases hborder with hx1 | hx2 | hy1 | hy2
      · have hc0 : (x + dx + 10).toNat = 0 := by omega
        rw [hc0]; exact (hside (y + dy + 11).toNat (by omega)).1
      · have hc29 : (x + dx + 10).toNat = 29 := by omega
        rw [hc29]; exact (hside (y + dy + 11).toNat (by omega)).2
      · have hr0 : (y + dy + 11).toNat = 0 := by omega
        rw [hr0, hb0, bitAt_zero]
      · have hr13 : (y + dy + 11).toNat = 13 := by omega
        rw [hr13, hb13, bitAt_zero]
    · simp [hin]

private theorem p6_g2_invariants (t : Nat) (ht : t ≤ 31) :
    (rowAt (p6State t) 0 = 0 ∧ rowAt (p6State t) 13 = 0) ∧
    (rowAt (g2State t) 0 = 0 ∧ rowAt (g2State t) 13 = 0) ∧
    (∀ r < 14, bitAt (rowAt (g2State t) r) 0 = false ∧ bitAt (rowAt (g2State t) r) 29 = false) ∧
    (∀ r < 14,
      bitAt (rowAt (g2State t) r) 14 = bitAt (rowAt (p6State t) r) 4 ∧
      bitAt (rowAt (g2State t) r) 15 = bitAt (rowAt (p6State t) r) 5 ∧
      bitAt (rowAt (g2State t) r) 16 = bitAt (rowAt (p6State t) r) 0) ∧
    (t ≤ 9 → rowAt (p6State t) 12 = 27 ∧ rowAt (g2State t) 12 = 1797120) ∧
    (t ≥ 10 → rowAt (p6State t) 12 = 0 ∧ rowAt (g2State t) 12 = 0) ∧
    (t = 31 → ∀ r < 14, rowAt (p6State t) r = 0 ∧ rowAt (g2State t) r = 0) := by
  have h := checkTrace32_extract t ht
  unfold checkStepInv at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp0, hp13⟩, hg0⟩, hg13⟩, hside⟩, hseam⟩, hrow1⟩, hend⟩
  refine ⟨⟨hp0, hp13⟩, ⟨hg0, hg13⟩, hside, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hsr := hseam r hr
    exact ⟨hsr.1.1, hsr.1.2, hsr.2⟩
  · intro hle9
    simp only [hle9, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrow1
    exact hrow1
  · intro hge10
    have hnot : ¬ t ≤ 9 := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrow1
    exact hrow1
  · intro ht31
    subst ht31
    simp only [↓reduceIte, List.all_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at hend
    exact hend

private theorem p6Grid_step_state (t : Nat) (ht : t < 31) :
    step (p6Grid (p6State t)) = p6Grid (p6State (t + 1)) := by
  have h1 := p6_g2_invariants t (by omega)
  rw [p6Grid_step h1.1.1 h1.1.2, (p6_g2_step_eq t ht).1]

private theorem g2Grid_step_state (t : Nat) (ht : t < 31) :
    step (g2Grid (g2State t)) = g2Grid (g2State (t + 1)) := by
  have h1 := p6_g2_invariants t (by omega)
  rw [g2Grid_step h1.2.1.1 h1.2.1.2 h1.2.2.1, (p6_g2_step_eq t ht).2]

private theorem p6Grid_y_bounds (t : Nat) (ht : t ≤ 31) (x y : Int) (hy : y ≤ -11 ∨ y ≥ 2) :
    p6Grid (p6State t) (x, y) = false := by
  have h1 := (p6_g2_invariants t ht).1
  unfold p6Grid
  by_cases hin : -11 ≤ y ∧ y ≤ 2
  · simp only [hin, and_self, ↓reduceIte]
    have hbd : y = -11 ∨ y = 2 := by omega
    rcases hbd with rfl | rfl
    · simp [h1.1, bitAt_zero]
    · simp [h1.2, bitAt_zero]
  · simp [hin]

private theorem g2Grid_y_bounds (t : Nat) (ht : t ≤ 31) (x y : Int) (hy : y ≤ -11 ∨ y ≥ 2) :
    g2Grid (g2State t) (x, y) = false := by
  have h1 := (p6_g2_invariants t ht).2.1
  unfold g2Grid
  by_cases hin : -10 ≤ x ∧ x ≤ 19 ∧ -11 ≤ y ∧ y ≤ 2
  · simp only [hin, and_self, ↓reduceIte]
    have hbd : y = -11 ∨ y = 2 := by omega
    rcases hbd with rfl | rfl
    · simp [h1.1, bitAt_zero]
    · simp [h1.2, bitAt_zero]
  · simp [hin]

private theorem p6_g2_seam_agree (t : Nat) (ht : t ≤ 31) (x y : Int) (hx : x = 4 ∨ x = 5 ∨ x = 6) :
    g2Grid (g2State t) (x, y) = p6Grid (p6State t) (x, y) := by
  have hseam := (p6_g2_invariants t ht).2.2.2.1
  unfold g2Grid p6Grid
  by_cases hy : -11 ≤ y ∧ y ≤ 2
  · have hlt : (y + 11).toNat < 14 := by omega
    have hsr := hseam (y + 11).toNat hlt
    rcases hx with rfl | rfl | rfl
    · simp only [hy, and_self, ↓reduceIte]; exact hsr.1
    · simp only [hy, and_self, ↓reduceIte]; exact hsr.2.1
    · simp only [hy, and_self, ↓reduceIte]; exact hsr.2.2
  · simp [hy]

/-! ### 第三部分：三区无缝拼接定理（`∀ k ≥ 2`）与行间零诞生单行剥离定理 -/

/-- 对任意 `k ≥ 2` 与 `t ∈ [0..31]`，由 `g2`（左/右边界）与 `p6`（内部周期-6 区域）无缝拼接的演化格局。 -/
private def gluedWave (k t : Nat) : Grid :=
  fun p =>
    if p.1 ≤ 5 then g2Grid (g2State t) p
    else if p.1 < 6 * (k : Int) - 6 then p6Grid (p6State t) p
    else g2Grid (g2State t) (p.1 - (6 * (k : Int) - 12), p.2)

private theorem gluedWave_agree_left (k t : Nat) (hk : k ≥ 2) (ht : t ≤ 31) (x y : Int) (hx : x ≤ 6) :
    gluedWave k t (x, y) = g2Grid (g2State t) (x, y) := by
  unfold gluedWave; dsimp only
  by_cases h5 : x ≤ 5
  · simp [h5]
  · have hx6 : x = 6 := by omega
    subst hx6
    by_cases hmid : (6 : Int) < 6 * (k : Int) - 6
    · simp only [h5, ↓reduceIte, hmid]
      exact (p6_g2_seam_agree t ht 6 y (Or.inr (Or.inr rfl))).symm
    · have hk2 : 6 * (k : Int) - 12 = 0 := by omega
      simp only [h5, ↓reduceIte, hmid, hk2, Int.sub_zero]

private theorem gluedWave_agree_mid (k t : Nat) (_hk : k ≥ 2) (ht : t ≤ 31) (x y : Int)
    (hx1 : 5 ≤ x) (hx2 : x ≤ 6 * (k : Int) - 6) :
    gluedWave k t (x, y) = p6Grid (p6State t) (x, y) := by
  unfold gluedWave; dsimp only
  by_cases h5 : x ≤ 5
  · have hx5 : x = 5 := by omega
    subst hx5
    simp only [h5, ↓reduceIte]
    exact p6_g2_seam_agree t ht 5 y (Or.inr (Or.inl rfl))
  · by_cases hlt : x < 6 * (k : Int) - 6
    · simp [h5, hlt]
    · have hxeq : x = 6 * (k : Int) - 6 := by omega
      have hsub : x - (6 * (k : Int) - 12) = 6 := by omega
      simp only [h5, hlt, ↓reduceIte, hsub]
      rw [p6_g2_seam_agree t ht 6 y (Or.inr (Or.inr rfl))]
      unfold p6Grid; dsimp only
      have hmod : (6 : Int) % 6 = x % 6 := by omega
      rw [hmod]

private theorem gluedWave_agree_right (k t : Nat) (hk : k ≥ 2) (ht : t ≤ 31) (x y : Int)
    (hx : x ≥ 6 * (k : Int) - 7) :
    gluedWave k t (x, y) = g2Grid (g2State t) (x - (6 * (k : Int) - 12), y) := by
  unfold gluedWave; dsimp only
  by_cases hge : x ≥ 6 * (k : Int) - 6
  · have hnot5 : ¬ x ≤ 5 := by omega
    have hnotlt : ¬ x < 6 * (k : Int) - 6 := by omega
    simp [hnot5, hnotlt]
  · have hxeq : x = 6 * (k : Int) - 7 := by omega
    have hsub : x - (6 * (k : Int) - 12) = 5 := by omega
    rw [hsub]
    by_cases h5 : x ≤ 5
    · have hk2 : k = 2 := by omega
      have hx5 : x = 5 := by omega
      subst hk2; subst hx5; simp
    · have hlt : x < 6 * (k : Int) - 6 := by omega
      simp only [h5, hlt, ↓reduceIte]
      rw [p6_g2_seam_agree t ht 5 y (Or.inr (Or.inl rfl))]
      unfold p6Grid; dsimp only
      have hmod : x % 6 = (5 : Int) % 6 := by omega
      rw [hmod]

/-- **定理 2（三区无缝拼接单步演化定理）**：对一切 `k ≥ 2` 与 `t < 31`，`step (gluedWave k t) = gluedWave k (t + 1)`。 -/
private theorem gluedWave_step (k t : Nat) (hk : k ≥ 2) (ht : t < 31) :
    step (gluedWave k t) = gluedWave k (t + 1) := by
  funext ⟨x, y⟩
  by_cases hL : x ≤ 5
  · have hloc : ∀ δ : Coord, InBox 1 δ →
        gluedWave k t (coordAdd (x, y) δ) = g2Grid (g2State t) (coordAdd (x, y) δ) := by
      intro ⟨dx, dy⟩ ⟨_, _, _, _⟩
      exact gluedWave_agree_left k t hk (by omega) (x + dx) (y + dy) (by omega)
    rw [step_local_agree hloc, g2Grid_step_state t ht]
    exact (gluedWave_agree_left k (t + 1) hk (by omega) x y (by omega)).symm
  · by_cases hM : x < 6 * (k : Int) - 6
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          gluedWave k t (coordAdd (x, y) δ) = p6Grid (p6State t) (coordAdd (x, y) δ) := by
        intro ⟨dx, dy⟩ ⟨_, _, _, _⟩
        exact gluedWave_agree_mid k t hk (by omega) (x + dx) (y + dy) (by omega) (by omega)
      rw [step_local_agree hloc, p6Grid_step_state t ht]
      exact (gluedWave_agree_mid k (t + 1) hk (by omega) x y (by omega) (by omega)).symm
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          gluedWave k t (coordAdd (x, y) δ) =
            translate (-(6 * (k : Int) - 12), 0) (g2Grid (g2State t)) (coordAdd (x, y) δ) := by
        intro ⟨dx, dy⟩ ⟨_, _, _, _⟩
        have h := gluedWave_agree_right k t hk (by omega) (x + dx) (y + dy) (by omega)
        simpa [translate, coordAdd, Int.sub_eq_add_neg] using h
      rw [step_local_agree hloc]
      have htr := evolve_translate (-(6 * (k : Int) - 12), 0) (g2Grid (g2State t)) 1 (x, y)
      change step (translate (-(6 * (k : Int) - 12), 0) (g2Grid (g2State t))) (x, y) =
        step (g2Grid (g2State t)) (coordAdd (x, y) (-(6 * (k : Int) - 12), 0)) at htr
      rw [htr, g2Grid_step_state t ht]
      have hfin := (gluedWave_agree_right k (t + 1) hk (by omega) x y (by omega)).symm
      simpa [coordAdd, Int.sub_eq_add_neg] using hfin

private theorem gluedWave_y_bounds (k t : Nat) (_hk : k ≥ 2) (ht : t ≤ 31) (x y : Int)
    (hy : y ≤ -11 ∨ y ≥ 2) :
    gluedWave k t (x, y) = false := by
  unfold gluedWave; dsimp only
  split
  · exact g2Grid_y_bounds t ht x y hy
  · split
    · exact p6Grid_y_bounds t ht x y hy
    · exact g2Grid_y_bounds t ht (x - (6 * (k : Int) - 12)) y hy

private theorem gluedWave_31_empty (k : Nat) (_hk : k ≥ 2) (p : Coord) :
    gluedWave k 31 p = false := by
  have h31 := (p6_g2_invariants 31 (Nat.le_refl 31)).2.2.2.2.2.2 rfl
  rcases p with ⟨x, y⟩
  unfold gluedWave; dsimp only
  split
  · unfold g2Grid; dsimp only
    split
    · rename_i hin; rw [(h31 (y + 11).toNat (by omega)).2, bitAt_zero]
    · rfl
  · split
    · unfold p6Grid; dsimp only
      split
      · rename_i hin; rw [(h31 (y + 11).toNat (by omega)).1, bitAt_zero]
      · rfl
    · unfold g2Grid; dsimp only
      split
      · rename_i hin; rw [(h31 (y + 11).toNat (by omega)).2, bitAt_zero]
      · rfl

private theorem p6_row1_mask27 (c : Nat) (hc : c < 6) :
    bitAt 27 c = decide (c % 3 ≠ 2) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem g2_row1_mask (x : Int) (hx1 : -10 ≤ x) (hx2 : x ≤ 19) :
    bitAt 1797120 (x + 10).toNat = inBlock1D 4 x := by
  have hdec : (List.range 30).all (fun c =>
      bitAt 1797120 c == inBlock1D 4 ((c : Int) - 10)) = true := by decide
  have hc : (x + 10).toNat < 30 := by omega
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp hdec (x + 10).toNat (List.mem_range.mpr hc))
  have hx : ((x + 10).toNat : Int) - 10 = x := by omega
  rwa [hx] at h1

private theorem gluedWave_row1_inv (k t : Nat) (hk : k ≥ 2) (ht : t ≤ 31) (x : Int) :
    (t ≤ 9 → gluedWave k t (x, 1) = inBlock1D (2 * k) x) ∧
    (t ≥ 10 → gluedWave k t (x, 1) = false) := by
  have hinv := p6_g2_invariants t ht
  constructor
  · intro hle9
    rcases hinv.2.2.2.2.1 hle9 with ⟨hp12, hg12⟩
    unfold gluedWave; dsimp only
    by_cases h5 : x ≤ 5
    · simp only [h5, ↓reduceIte]
      unfold g2Grid; dsimp only
      by_cases hx10 : -10 ≤ x
      · have hin : -10 ≤ x ∧ x ≤ 19 ∧ -11 ≤ (1 : Int) ∧ (1 : Int) ≤ 2 := by omega
        simp only [hin, and_self, ↓reduceIte]
        change bitAt (rowAt (g2State t) 12) (x + 10).toNat = inBlock1D (2 * k) x
        rw [hg12, g2_row1_mask x (by omega) (by omega)]
        unfold inBlock1D; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      · have hnot : ¬ (-10 ≤ x ∧ x ≤ 19 ∧ -11 ≤ (1 : Int) ∧ (1 : Int) ≤ 2) := by omega
        simp only [hnot, ↓reduceIte]
        unfold inBlock1D; symm; rw [decide_eq_false_iff_not]; omega
    · by_cases hmid : x < 6 * (k : Int) - 6
      · simp only [h5, hmid, ↓reduceIte]
        unfold p6Grid; dsimp only
        have hin : -11 ≤ (1 : Int) ∧ (1 : Int) ≤ 2 := by omega
        simp only [hin, and_self, ↓reduceIte]
        change bitAt (rowAt (p6State t) 12) (x % 6).toNat = inBlock1D (2 * k) x
        rw [hp12, p6_row1_mask27 (x % 6).toNat (by omega)]
        unfold inBlock1D; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      · simp only [h5, hmid, ↓reduceIte]
        unfold g2Grid; dsimp only
        by_cases hx19 : x - (6 * (k : Int) - 12) ≤ 19
        · have hin : -10 ≤ x - (6 * (k : Int) - 12) ∧ x - (6 * (k : Int) - 12) ≤ 19 ∧ -11 ≤ (1 : Int) ∧ (1 : Int) ≤ 2 := by omega
          simp only [hin, and_self, ↓reduceIte]
          change bitAt (rowAt (g2State t) 12) (x - (6 * (k : Int) - 12) + 10).toNat = inBlock1D (2 * k) x
          rw [hg12, g2_row1_mask (x - (6 * (k : Int) - 12)) (by omega) hx19]
          unfold inBlock1D; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        · have hnot : ¬ (-10 ≤ x - (6 * (k : Int) - 12) ∧ x - (6 * (k : Int) - 12) ≤ 19 ∧ -11 ≤ (1 : Int) ∧ (1 : Int) ≤ 2) := by omega
          simp only [hnot, ↓reduceIte]
          unfold inBlock1D; symm; rw [decide_eq_false_iff_not]; omega
  · intro hge10
    rcases hinv.2.2.2.2.2.1 hge10 with ⟨hp12, hg12⟩
    unfold gluedWave; dsimp only
    split
    · unfold g2Grid; dsimp only
      split
      · change bitAt (rowAt (g2State t) 12) _ = false; rw [hg12, bitAt_zero]
      · rfl
    · split
      · unfold p6Grid; dsimp only
        split
        · change bitAt (rowAt (p6State t) 12) _ = false; rw [hp12, bitAt_zero]
        · rfl
      · unfold g2Grid; dsimp only
        split
        · change bitAt (rowAt (g2State t) 12) _ = false; rw [hg12, bitAt_zero]
        · rfl

/-- **定理 3（单行无干扰剥离定理，`∀ k ≥ 2, ∀ n`）**：
    将 `gluedWave k 0` 叠加于剩余 `n` 行方块 `Rem := translate (0, -3) (pitch3RectGrid (2 * k) n)` 上，
    在全部 `t ≤ 31` 步内 `y = 2` 间隙行绝不诞生任何活细胞，`Rem` 纹丝不动，
    从而在 `t = 31` 步精确退化为 `Rem`！ -/
private theorem peel_row0_even (k n : Nat) (hk : k ≥ 2) :
    let Rem : Grid := translate (0, -3) (pitch3RectGrid (2 * k) n)
    ∀ t : Nat, t ≤ 31 →
      evolve (overlayGrid (gluedWave k 0) Rem) t = overlayGrid (gluedWave k t) Rem := by
  intro Rem t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    change step (evolve (overlayGrid (gluedWave k 0) Rem) m) = overlayGrid (gluedWave k (m + 1)) Rem
    rw [ih (by omega)]
    have hRem_top : ∀ x y : Int, y ≤ 2 → Rem (x, y) = false := by
      intro x y hy
      dsimp only [Rem, translate, coordAdd, pitch3RectGrid, inBlock1D]
      rw [Bool.and_eq_false_iff]; right; rw [decide_eq_false_iff_not]; omega
    have hRem_still : step Rem = Rem := by
      funext p
      have htr := evolve_translate (0, -3) (pitch3RectGrid (2 * k) n) 1 p
      change step Rem p = step (pitch3RectGrid (2 * k) n) (coordAdd p (0, -3)) at htr
      rw [htr, pitch3RectGrid_stillLife]; rfl
    funext ⟨x, y⟩
    by_cases hy1 : y ≤ 1
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (gluedWave k m) Rem (coordAdd (x, y) δ) = gluedWave k m (coordAdd (x, y) δ) := by
        intro ⟨dx, dy⟩ ⟨_, _, _, hdy2⟩
        simp only [overlayGrid, coordAdd, hRem_top (x + dx) (y + dy) (by omega), Bool.or_false]
      rw [step_local_agree hloc, gluedWave_step k m hk (by omega)]
      simp only [overlayGrid, hRem_top x y (by omega), Bool.or_false]
    · by_cases hy3 : y ≥ 3
      · have hloc : ∀ δ : Coord, InBox 1 δ →
            overlayGrid (gluedWave k m) Rem (coordAdd (x, y) δ) = Rem (coordAdd (x, y) δ) := by
          intro ⟨dx, dy⟩ ⟨_, _, hdy1, _⟩
          simp only [overlayGrid, coordAdd,
            gluedWave_y_bounds k m hk (by omega) (x + dx) (y + dy) (Or.inr (by omega)), Bool.false_or]
        rw [step_local_agree hloc, hRem_still]
        simp only [overlayGrid, gluedWave_y_bounds k (m + 1) hk hle x y (Or.inr (by omega)), Bool.false_or]
      · have hy2 : y = 2 := by omega
        subst hy2
        have hrhs : overlayGrid (gluedWave k (m + 1)) Rem (x, 2) = false := by
          simp only [overlayGrid, gluedWave_y_bounds k (m + 1) hk hle x 2 (Or.inr (by omega)),
            hRem_top x 2 (by omega), Bool.false_or]
        rw [hrhs]
        have hmid_zero : ∀ dx : Int, overlayGrid (gluedWave k m) Rem (x + dx, 2) = false := fun dx => by
          simp only [overlayGrid, gluedWave_y_bounds k m hk (by omega) (x + dx) 2 (Or.inr (by omega)),
            hRem_top (x + dx) 2 (by omega), Bool.false_or]
        have htop_eq : ∀ dx : Int, overlayGrid (gluedWave k m) Rem (x + dx, 1) = gluedWave k m (x + dx, 1) := fun dx => by
          simp only [overlayGrid, hRem_top (x + dx) 1 (by omega), Bool.or_false]
        have hbot_eq : ∀ dx : Int, overlayGrid (gluedWave k m) Rem (x + dx, 3) = Rem (x + dx, 3) := fun dx => by
          simp only [overlayGrid, gluedWave_y_bounds k m hk (by omega) (x + dx) 3 (Or.inr (by omega)), Bool.false_or]
        have hln_eq : liveNeighbors (overlayGrid (gluedWave k m) Rem) (x, 2) =
            (boolToNat (gluedWave k m (x - 1, 1)) + boolToNat (gluedWave k m (x, 1)) + boolToNat (gluedWave k m (x + 1, 1))) +
            (boolToNat (Rem (x - 1, 3)) + boolToNat (Rem (x, 3)) + boolToNat (Rem (x + 1, 3))) := by
          unfold liveNeighbors
          simp only [coordAdd, Int.add_zero]
          have hxm : x + -1 = x - 1 := by omega
          have h2m : (2 : Int) + -1 = 1 := rfl
          have h2p : (2 : Int) + 1 = 3 := rfl
          rw [hxm, h2m, h2p]
          have hm1 : overlayGrid (gluedWave k m) Rem (x - 1, 2) = false := by
            simpa [Int.sub_eq_add_neg] using hmid_zero (-1)
          have hp1 : overlayGrid (gluedWave k m) Rem (x + 1, 2) = false := hmid_zero 1
          have ht1 : overlayGrid (gluedWave k m) Rem (x - 1, 1) = gluedWave k m (x - 1, 1) := by
            simpa [Int.sub_eq_add_neg] using htop_eq (-1)
          have ht2 : overlayGrid (gluedWave k m) Rem (x, 1) = gluedWave k m (x, 1) := by
            simpa using htop_eq 0
          have ht3 : overlayGrid (gluedWave k m) Rem (x + 1, 1) = gluedWave k m (x + 1, 1) := htop_eq 1
          have hb1 : overlayGrid (gluedWave k m) Rem (x - 1, 3) = Rem (x - 1, 3) := by
            simpa [Int.sub_eq_add_neg] using hbot_eq (-1)
          have hb2 : overlayGrid (gluedWave k m) Rem (x, 3) = Rem (x, 3) := by
            simpa using hbot_eq 0
          have hb3 : overlayGrid (gluedWave k m) Rem (x + 1, 3) = Rem (x + 1, 3) := hbot_eq 1
          have h0 : boolToNat false = 0 := rfl
          rw [hm1, hp1, ht1, ht2, ht3, hb1, hb2, hb3, h0]; omega
        have hne3 : liveNeighbors (overlayGrid (gluedWave k m) Rem) (x, 2) ≠ 3 := by
          rw [hln_eq]
          have h0 : boolToNat false = 0 := rfl
          cases n with
          | zero =>
            have hR0 : ∀ z : Int, Rem (z, 3) = false := fun z => by
              simp [Rem, translate, coordAdd, pitch3RectGrid, inBlock1D]
            rw [hR0 (x - 1), hR0 x, hR0 (x + 1), h0]
            by_cases hm9 : m ≤ 9
            · rw [(gluedWave_row1_inv k m hk (by omega) (x - 1)).1 hm9,
                  (gluedWave_row1_inv k m hk (by omega) x).1 hm9,
                  (gluedWave_row1_inv k m hk (by omega) (x + 1)).1 hm9]
              have hle2 := count1D_le2 (2 * k) x
              unfold count1D at hle2; omega
            · have hm10 : m ≥ 10 := by omega
              rw [(gluedWave_row1_inv k m hk (by omega) (x - 1)).2 hm10,
                  (gluedWave_row1_inv k m hk (by omega) x).2 hm10,
                  (gluedWave_row1_inv k m hk (by omega) (x + 1)).2 hm10, h0]
              omega
          | succ n' =>
            have hR3 : ∀ z : Int, Rem (z, 3) = inBlock1D (2 * k) z := fun z => by
              have hy0 : inBlock1D (n' + 1) (3 + -3) = true := by
                unfold inBlock1D; rw [decide_eq_true_iff]; omega
              simp only [Rem, translate, coordAdd, Int.add_zero, pitch3RectGrid, hy0, Bool.and_true]
            rw [hR3 (x - 1), hR3 x, hR3 (x + 1)]
            by_cases hm9 : m ≤ 9
            · rw [(gluedWave_row1_inv k m hk (by omega) (x - 1)).1 hm9,
                  (gluedWave_row1_inv k m hk (by omega) x).1 hm9,
                  (gluedWave_row1_inv k m hk (by omega) (x + 1)).1 hm9]
              omega
            · have hm10 : m ≥ 10 := by omega
              rw [(gluedWave_row1_inv k m hk (by omega) (x - 1)).2 hm10,
                  (gluedWave_row1_inv k m hk (by omega) x).2 hm10,
                  (gluedWave_row1_inv k m hk (by omega) (x + 1)).2 hm10, h0]
              have hle2 := count1D_le2 (2 * k) x
              unfold count1D at hle2; omega
        unfold step
        have hc0 : overlayGrid (gluedWave k m) Rem (x, 2) = false := by simpa using hmid_zero 0
        rw [hc0]
        cases hln : liveNeighbors (overlayGrid (gluedWave k m) Rem) (x, 2) with
        | zero => rfl
        | succ k1 => cases k1 with
          | zero => rfl
          | succ k2 => cases k2 with
            | zero => rfl
            | succ k3 => cases k3 with
              | zero => exact False.elim (hne3 hln)
              | succ _ => rfl

/-! ### 第四部分：三类飞船（`LWSS_S`, `SE_GL`, `SW_GL`）的 4 步紧致盒与通用编队解耦 -/

private inductive ShipKind
  | lwssS
  | seGlider
  | swGlider
  deriving DecidableEq

private def shipPhaseCells : ShipKind → Nat → List Coord
  | .lwssS, 0 => [(0, 0), (0, 3), (1, 4), (2, 0), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]
  | .lwssS, 1 => [(1, 3), (1, 4), (2, 1), (2, 2), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)]
  | .lwssS, 2 => [(1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 5), (3, 5), (4, 1), (4, 4)]
  | .lwssS, _ => [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5)]
  | .seGlider, 0 => [(0, 0), (1, 1), (1, 2), (2, 0), (2, 1)]
  | .seGlider, 1 => [(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
  | .seGlider, 2 => [(1, 0), (1, 2), (2, 1), (2, 2), (3, 1)]
  | .seGlider, _ => [(1, 2), (2, 0), (2, 2), (3, 1), (3, 2)]
  | .swGlider, 0 => [(0, 1), (1, 1), (1, 2), (2, 0), (2, 2)]
  | .swGlider, 1 => [(0, 1), (0, 2), (1, 0), (1, 2), (2, 2)]
  | .swGlider, 2 => [(0, 1), (0, 2), (1, 2), (1, 3), (2, 1)]
  | .swGlider, _ => [(0, 1), (0, 2), (0, 3), (1, 3), (2, 2)]

private def shipVel : ShipKind → Coord
  | .lwssS => (0, 2)
  | .seGlider => (1, 1)
  | .swGlider => (-1, 1)

private def cellsGrid (L : List Coord) : Grid :=
  fun p => L.contains p

private def shipBaseGrid (s : ShipKind) (ph : Nat) : Grid :=
  cellsGrid (shipPhaseCells s ph)

private def shipGrid (s : ShipKind) (q : Coord) : Grid :=
  fun p => shipBaseGrid s 0 (p.1 - q.1, p.2 - q.2)

private def shipStepBoxOK (s : ShipKind) (ph : Nat) (nextCells : List Coord) : Bool :=
  ([-1, 0, 1, 2, 3, 4, 5] : List Int).all fun x =>
    ([-1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int).all fun y =>
      step (shipBaseGrid s ph) (x, y) == nextCells.contains (x, y)

private def allShipStepsOK : Bool :=
  shipStepBoxOK .lwssS 0 (shipPhaseCells .lwssS 1) &&
  shipStepBoxOK .lwssS 1 (shipPhaseCells .lwssS 2) &&
  shipStepBoxOK .lwssS 2 (shipPhaseCells .lwssS 3) &&
  shipStepBoxOK .lwssS 3 ((shipPhaseCells .lwssS 0).map (fun c => (c.1, c.2 + 2))) &&
  shipStepBoxOK .seGlider 0 (shipPhaseCells .seGlider 1) &&
  shipStepBoxOK .seGlider 1 (shipPhaseCells .seGlider 2) &&
  shipStepBoxOK .seGlider 2 (shipPhaseCells .seGlider 3) &&
  shipStepBoxOK .seGlider 3 ((shipPhaseCells .seGlider 0).map (fun c => (c.1 + 1, c.2 + 1))) &&
  shipStepBoxOK .swGlider 0 (shipPhaseCells .swGlider 1) &&
  shipStepBoxOK .swGlider 1 (shipPhaseCells .swGlider 2) &&
  shipStepBoxOK .swGlider 2 (shipPhaseCells .swGlider 3) &&
  shipStepBoxOK .swGlider 3 ((shipPhaseCells .swGlider 0).map (fun c => (c.1 - 1, c.2 + 1)))

private theorem allShipStepsOK_true : allShipStepsOK = true := by decide

private theorem contains_false_of_not_mem_p3 {L : List Coord} {p : Coord} (h : p ∉ L) :
    L.contains p = false := by
  cases hc : L.contains p with
  | false => rfl
  | true => exact False.elim (h (List.contains_iff_mem.mp hc))

private theorem shipPhase_in_box (s : ShipKind) (ph : Nat) (p : Coord)
    (hp : p ∈ shipPhaseCells s ph) :
    0 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6 := by
  have hdec : ([ShipKind.lwssS, .seGlider, .swGlider] : List ShipKind).all (fun sk =>
      ([0, 1, 2, 3] : List Nat).all fun k =>
        (shipPhaseCells sk k).all fun c =>
          decide (0 ≤ c.1 ∧ c.1 ≤ 4 ∧ 0 ≤ c.2 ∧ c.2 ≤ 6)) = true := by decide
  have hs : s ∈ ([ShipKind.lwssS, .seGlider, .swGlider] : List ShipKind) := by
    cases s <;> simp
  have hph : (if ph < 4 then ph else 3) ∈ ([0, 1, 2, 3] : List Nat) := by
    by_cases h : ph < 4
    · have : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · simp [h]
  have hceq : shipPhaseCells s ph = shipPhaseCells s (if ph < 4 then ph else 3) := by
    cases s <;> cases ph with
    | zero => rfl
    | succ k1 => cases k1 with
      | zero => rfl
      | succ k2 => cases k2 with
        | zero => rfl
        | succ k3 => cases k3 with
          | zero => rfl
          | succ _ => rfl
  rw [hceq] at hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec s hs) _ hph) p hp)

private theorem shipStep_of_boxOK (s : ShipKind) (ph : Nat) (nextCells : List Coord)
    (hok : shipStepBoxOK s ph nextCells = true)
    (hnext : ∀ p ∈ nextCells, -1 ≤ p.1 ∧ p.1 ≤ 5 ∧ -1 ≤ p.2 ∧ p.2 ≤ 7) :
    step (shipBaseGrid s ph) = cellsGrid nextCells := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 5 ∧ -1 ≤ y ∧ y ≤ 7
  · have hx : x ∈ ([-1, 0, 1, 2, 3, 4, 5] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int) := by
      have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hok x hx) y hy)
  · rw [step_uniform_neighborhood (shipBaseGrid s ph) (x, y) false (fun dx dy _ _ _ _ =>
      contains_false_of_not_mem_p3 fun hm => by
        have hb := shipPhase_in_box s ph (coordAdd (x, y) (dx, dy)) hm
        dsimp only [coordAdd] at hb; omega)]
    exact (contains_false_of_not_mem_p3 fun hm => by
      have hb := hnext (x, y) hm; omega).symm

private theorem shipBase_evolve_lt4 (s : ShipKind) (r : Nat) (hr : r < 4) :
    evolve (shipBaseGrid s 0) r = shipBaseGrid s r := by
  have ha := allShipStepsOK_true
  unfold allShipStepsOK at ha
  simp only [Bool.and_eq_true] at ha
  rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, _⟩, hse0⟩, hse1⟩, hse2⟩, _⟩, hsw0⟩, hsw1⟩, hsw2⟩, _⟩
  have hmem_box : ∀ sk k (p : Coord), p ∈ shipPhaseCells sk k → -1 ≤ p.1 ∧ p.1 ≤ 5 ∧ -1 ≤ p.2 ∧ p.2 ≤ 7 := by
    intro sk k p hp; have := shipPhase_in_box sk k p hp; omega
  have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  cases s with
  | lwssS =>
    have hs1 : step (shipBaseGrid .lwssS 0) = shipBaseGrid .lwssS 1 := shipStep_of_boxOK .lwssS 0 _ hl0 (hmem_box .lwssS 1)
    have hs2 : step (shipBaseGrid .lwssS 1) = shipBaseGrid .lwssS 2 := shipStep_of_boxOK .lwssS 1 _ hl1 (hmem_box .lwssS 2)
    have hs3 : step (shipBaseGrid .lwssS 2) = shipBaseGrid .lwssS 3 := shipStep_of_boxOK .lwssS 2 _ hl2 (hmem_box .lwssS 3)
    rcases hr4 with rfl | rfl | rfl | rfl
    · rfl
    · exact hs1
    · change step (step (shipBaseGrid .lwssS 0)) = _; rw [hs1, hs2]
    · change step (step (step (shipBaseGrid .lwssS 0))) = _; rw [hs1, hs2, hs3]
  | seGlider =>
    have hs1 : step (shipBaseGrid .seGlider 0) = shipBaseGrid .seGlider 1 := shipStep_of_boxOK .seGlider 0 _ hse0 (hmem_box .seGlider 1)
    have hs2 : step (shipBaseGrid .seGlider 1) = shipBaseGrid .seGlider 2 := shipStep_of_boxOK .seGlider 1 _ hse1 (hmem_box .seGlider 2)
    have hs3 : step (shipBaseGrid .seGlider 2) = shipBaseGrid .seGlider 3 := shipStep_of_boxOK .seGlider 2 _ hse2 (hmem_box .seGlider 3)
    rcases hr4 with rfl | rfl | rfl | rfl
    · rfl
    · exact hs1
    · change step (step (shipBaseGrid .seGlider 0)) = _; rw [hs1, hs2]
    · change step (step (step (shipBaseGrid .seGlider 0))) = _; rw [hs1, hs2, hs3]
  | swGlider =>
    have hs1 : step (shipBaseGrid .swGlider 0) = shipBaseGrid .swGlider 1 := shipStep_of_boxOK .swGlider 0 _ hsw0 (hmem_box .swGlider 1)
    have hs2 : step (shipBaseGrid .swGlider 1) = shipBaseGrid .swGlider 2 := shipStep_of_boxOK .swGlider 1 _ hsw1 (hmem_box .swGlider 2)
    have hs3 : step (shipBaseGrid .swGlider 2) = shipBaseGrid .swGlider 3 := shipStep_of_boxOK .swGlider 2 _ hsw2 (hmem_box .swGlider 3)
    rcases hr4 with rfl | rfl | rfl | rfl
    · rfl
    · exact hs1
    · change step (step (shipBaseGrid .swGlider 0)) = _; rw [hs1, hs2]
    · change step (step (step (shipBaseGrid .swGlider 0))) = _; rw [hs1, hs2, hs3]

private theorem shipBase_evolve4 (s : ShipKind) :
    evolve (shipBaseGrid s 0) 4 = shipGrid s (shipVel s) := by
  have ha := allShipStepsOK_true
  unfold allShipStepsOK at ha
  simp only [Bool.and_eq_true] at ha
  rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hl3⟩, _⟩, _⟩, _⟩, hse3⟩, _⟩, _⟩, _⟩, hsw3⟩
  change step (evolve (shipBaseGrid s 0) 3) = shipGrid s (shipVel s)
  rw [shipBase_evolve_lt4 s 3 (by omega)]
  cases s with
  | lwssS =>
    rw [shipStep_of_boxOK .lwssS 3 _ hl3 (by
      intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩
      simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
    funext ⟨x, y⟩; apply Bool.eq_iff_iff.mpr
    simp only [cellsGrid, shipGrid, shipBaseGrid, shipVel, List.contains_iff_mem, List.mem_map, Int.sub_zero]
    constructor
    · rintro ⟨⟨cx, cy⟩, hc, heq⟩
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      have hpeq : (cx, cy) = (x, y - 2) := Prod.ext (by omega) (by omega)
      rwa [← hpeq]
    · intro hm; exact ⟨(x, y - 2), hm, Prod.ext rfl (by omega)⟩
  | seGlider =>
    rw [shipStep_of_boxOK .seGlider 3 _ hse3 (by
      intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩
      simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega)]
    funext ⟨x, y⟩; apply Bool.eq_iff_iff.mpr
    simp only [cellsGrid, shipGrid, shipBaseGrid, shipVel, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨⟨cx, cy⟩, hc, heq⟩
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      have hpeq : (cx, cy) = (x - 1, y - 1) := Prod.ext (by omega) (by omega)
      rwa [← hpeq]
    · intro hm; exact ⟨(x - 1, y - 1), hm, Prod.ext (by omega) (by omega)⟩
  | swGlider =>
    rw [shipStep_of_boxOK .swGlider 3 _ hsw3 (by
      intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩
      simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega)]
    funext ⟨x, y⟩; apply Bool.eq_iff_iff.mpr
    simp only [cellsGrid, shipGrid, shipBaseGrid, shipVel, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨⟨cx, cy⟩, hc, heq⟩
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      have hpeq : (cx, cy) = (x - -1, y - 1) := Prod.ext (by omega) (by omega)
      rwa [← hpeq]
    · intro hm; exact ⟨(x + 1, y - 1), by
        have hpeq : (x + 1, y - 1) = (x - -1, y - 1) := Prod.ext (by omega) rfl
        rwa [hpeq], Prod.ext (by omega) (by omega)⟩

private theorem shipGrid_eq_translate (s : ShipKind) (q : Coord) :
    shipGrid s q = translate (-q.1, -q.2) (shipBaseGrid s 0) := by
  funext ⟨x, y⟩; simp [shipGrid, translate, coordAdd, Int.sub_eq_add_neg]

private theorem shipGrid_evolve_mul4 (s : ShipKind) (q : Coord) (m : Nat) :
    evolve (shipGrid s q) (4 * m) =
      shipGrid s (q.1 + (m : Int) * (shipVel s).1, q.2 + (m : Int) * (shipVel s).2) := by
  induction m with
  | zero =>
    funext p
    have hq : (q.1 + ((0 : Nat) : Int) * (shipVel s).1, q.2 + ((0 : Nat) : Int) * (shipVel s).2) = q := by
      rcases q with ⟨qx, qy⟩; apply Prod.ext <;> omega
    rw [hq]; rfl
  | succ k ih =>
    have hsp : 4 * (k + 1) = 4 * k + 4 := by omega
    funext ⟨x, y⟩
    rw [hsp, evolve_add, ih, shipGrid_eq_translate, evolve_translate, shipBase_evolve4]
    simp only [shipGrid, coordAdd, Int.sub_eq_add_neg]
    congr 1; apply Prod.ext <;> (cases s <;> simp only [shipVel] <;> omega)

private theorem shipGrid_phase_mem (s : ShipKind) (q : Coord) (t : Nat) (p : Coord)
    (hp : evolve (shipGrid s q) t p = true) :
    ∃ c ∈ shipPhaseCells s (t % 4),
      p.1 = q.1 + ((t / 4 : Nat) : Int) * (shipVel s).1 + c.1 ∧
      p.2 = q.2 + ((t / 4 : Nat) : Int) * (shipVel s).2 + c.2 := by
  have hsp : t = 4 * (t / 4) + t % 4 := by omega
  rw [hsp, evolve_add, shipGrid_evolve_mul4, shipGrid_eq_translate, evolve_translate,
      shipBase_evolve_lt4 s (t % 4) (Nat.mod_lt t (by omega))] at hp
  simp only [shipBaseGrid, cellsGrid, List.contains_iff_mem, coordAdd] at hp
  refine ⟨(p.1 + -(q.1 + ((t / 4 : Nat) : Int) * (shipVel s).1),
           p.2 + -(q.2 + ((t / 4 : Nat) : Int) * (shipVel s).2)), hp, by omega, by omega⟩

private theorem shipGrid_tight_box (s : ShipKind) (q : Coord) (t : Nat) (p : Coord)
    (hp : evolve (shipGrid s q) t p = true) :
    let m : Int := (t / 4 : Nat)
    match s with
    | .lwssS =>
      ((t % 4 = 0 ∨ t % 4 = 3) → q.1 ≤ p.1 ∧ p.1 ≤ q.1 + 3 ∧ q.2 + 2 * m ≤ p.2 ∧ p.2 ≤ q.2 + 2 * m + 6) ∧
      ((t % 4 = 1 ∨ t % 4 = 2) → q.1 + 1 ≤ p.1 ∧ p.1 ≤ q.1 + 4 ∧ q.2 + 2 * m ≤ p.2 ∧ p.2 ≤ q.2 + 2 * m + 6)
    | .seGlider =>
      q.1 + m ≤ p.1 ∧ p.1 ≤ q.1 + m + 3 ∧ q.2 + m ≤ p.2 ∧ p.2 ≤ q.2 + m + 2
    | .swGlider =>
      q.1 - m ≤ p.1 ∧ p.1 ≤ q.1 - m + 2 ∧ q.2 + m ≤ p.2 ∧ p.2 ≤ q.2 + m + 3 := by
  rcases shipGrid_phase_mem s q t p hp with ⟨c, hc, hx, hy⟩
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  cases s with
  | lwssS =>
    simp only [shipVel, Int.mul_zero, Int.add_zero] at hx hy
    constructor
    · intro h03
      rcases h03 with h0 | h3
      · rw [h0] at hc; simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [h3] at hc; simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro h12
      rcases h12 with h1 | h2
      · rw [h1] at hc; simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [h2] at hc; simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | seGlider =>
    simp only [shipVel, Int.mul_one] at hx hy
    rcases hmod with h | h | h | h <;> rw [h] at hc <;>
      simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
  | swGlider =>
    simp only [shipVel, Int.mul_one] at hx hy
    have hmneg : ((t / 4 : Nat) : Int) * (-1) = -((t / 4 : Nat) : Int) := by omega
    rw [hmneg] at hx
    rcases hmod with h | h | h | h <;> rw [h] at hc <;>
      simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

private def fleetGrid (L : List (ShipKind × Coord)) : Grid :=
  match L with
  | [] => fun _ => false
  | (s, q) :: rest => overlayGrid (shipGrid s q) (fleetGrid rest)

private def advanceShip (M : Nat) (sq : ShipKind × Coord) : ShipKind × Coord :=
  (sq.1, (sq.2.1 + (M : Int) * (shipVel sq.1).1, sq.2.2 + (M : Int) * (shipVel sq.1).2))

private def PairSep3 (a b : ShipKind × Coord) (T : Nat) : Prop :=
  ∀ t : Nat, t < T → ∀ p₁ p₂ : Coord,
    evolve (shipGrid a.1 a.2) t p₁ = true → evolve (shipGrid b.1 b.2) t p₂ = true → Sep3 p₁ p₂

private def FleetPairwiseSep3 (L : List (ShipKind × Coord)) (T : Nat) : Prop :=
  match L with
  | [] => True
  | a :: rest => (∀ b ∈ rest, PairSep3 a b T) ∧ FleetPairwiseSep3 rest T

private theorem fleetGrid_evolve_mem {L : List (ShipKind × Coord)} {T : Nat}
    (hsep : FleetPairwiseSep3 L T) :
    ∀ t : Nat, t ≤ T → ∀ p : Coord,
      evolve (fleetGrid L) t p = true ↔ ∃ sq ∈ L, evolve (shipGrid sq.1 sq.2) t p = true := by
  induction L with
  | nil =>
    intro t _ p
    simp only [fleetGrid, evolve_empty, List.not_mem_nil, false_and, exists_false, Bool.false_eq_true]
  | cons a rest ih =>
    rcases hsep with ⟨ha, hrest⟩
    have hdisj : ∀ t : Nat, t < T → ∀ p₁ p₂ : Coord,
        evolve (shipGrid a.1 a.2) t p₁ = true → evolve (fleetGrid rest) t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      rcases (ih hrest t (by omega) p₂).mp h2 with ⟨b, hb, h2b⟩
      exact ha b hb t ht p₁ p₂ h1 h2b
    intro t ht p
    unfold fleetGrid
    rw [evolve_overlay_disjoint_sep hdisj t ht p]
    simp only [overlayGrid, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih hrest t ht p]

private theorem fleetGrid_evolve_mul4 {L : List (ShipKind × Coord)} {M : Nat}
    (hsep : FleetPairwiseSep3 L (4 * M)) :
    evolve (fleetGrid L) (4 * M) = fleetGrid (L.map (advanceShip M)) := by
  induction L with
  | nil => funext p; simp [fleetGrid, evolve_empty]
  | cons a rest ih =>
    rcases hsep with ⟨ha, hrest⟩
    have hdisj : ∀ t : Nat, t < 4 * M → ∀ p₁ p₂ : Coord,
        evolve (shipGrid a.1 a.2) t p₁ = true → evolve (fleetGrid rest) t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      rcases (fleetGrid_evolve_mem hrest t (by omega) p₂).mp h2 with ⟨b, hb, h2b⟩
      exact ha b hb t ht p₁ p₂ h1 h2b
    funext p
    simp only [List.map_cons, fleetGrid, advanceShip]
    rw [evolve_overlay_disjoint_sep hdisj (4 * M) (Nat.le_refl _) p,
        shipGrid_evolve_mul4, ih hrest]

private theorem fleetGrid_append (L₁ L₂ : List (ShipKind × Coord)) :
    fleetGrid (L₁ ++ L₂) = overlayGrid (fleetGrid L₁) (fleetGrid L₂) := by
  induction L₁ with
  | nil => funext p; simp [fleetGrid, overlayGrid]
  | cons a as ih =>
    funext p; simp only [List.cons_append, fleetGrid, ih, overlayGrid, Bool.or_assoc]

private theorem fleetGrid_translate (v : Coord) (L : List (ShipKind × Coord)) :
    translate v (fleetGrid L) = fleetGrid (L.map (fun sq => (sq.1, (sq.2.1 - v.1, sq.2.2 - v.2)))) := by
  induction L with
  | nil => funext p; simp [fleetGrid, translate]
  | cons a as ih =>
    funext ⟨x, y⟩
    have hrest := congrFun ih (x, y)
    simp only [List.map_cons, fleetGrid, translate, overlayGrid] at hrest ⊢
    rw [hrest]
    congr 1
    simp only [shipGrid, coordAdd]
    congr 1; apply Prod.ext <;> omega

/-! ### 第五部分：单波与多波编队构造、初值对齐及 `n` 行归纳清零 -/

/-- 第 0 行单波编队（宽度 `2k`，提前 `D` 个 4 步周期发射）。 -/
private def wave0Ships (k D : Nat) : List (ShipKind × Coord) :=
  ((List.range k).map fun (i : Nat) => (ShipKind.lwssS, (6 * (i : Int), -10 - 2 * (D : Int)))) ++
  [ (ShipKind.seGlider, (-9 - (D : Int), -10 - (D : Int))),
    (ShipKind.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + (D : Int), -8 - (D : Int))) ]

/-- 全部 `n` 行波编队（第 `j` 波提前 `D + 24 * j` 个 4 步周期并下移 `3 * j` 行）。 -/
private def allWavesShips (k n D : Nat) : List (ShipKind × Coord) :=
  match n with
  | 0 => []
  | n' + 1 =>
    wave0Ships k D ++
      (allWavesShips k n' (D + 24)).map (fun sq => (sq.1, (sq.2.1, sq.2.2 + 3)))

private theorem wave0Ships_mem_iff (k D : Nat) (sq : ShipKind × Coord) :
    sq ∈ wave0Ships k D ↔
      (∃ i : Nat, i < k ∧ sq = (.lwssS, (6 * (i : Int), -10 - 2 * (D : Int)))) ∨
      sq = (.seGlider, (-9 - (D : Int), -10 - (D : Int))) ∨
      sq = (.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + (D : Int), -8 - (D : Int))) := by
  simp only [wave0Ships, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi, rfl⟩ | h)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr h
  · rintro (⟨i, hi, rfl⟩ | h)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr h

private theorem allWavesShips_mem_iff (k n D : Nat) (sq : ShipKind × Coord) :
    sq ∈ allWavesShips k n D ↔
      ∃ j : Nat, j < n ∧
        ((∃ i : Nat, i < k ∧ sq = (.lwssS, (6 * (i : Int), 3 * (j : Int) - 10 - 2 * ((D + 24 * j : Nat) : Int)))) ∨
         sq = (.seGlider, (-9 - ((D + 24 * j : Nat) : Int), 3 * (j : Int) - 10 - ((D + 24 * j : Nat) : Int))) ∨
         sq = (.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + ((D + 24 * j : Nat) : Int), 3 * (j : Int) - 8 - ((D + 24 * j : Nat) : Int)))) := by
  induction n generalizing D sq with
  | zero => simp [allWavesShips]
  | succ n' ih =>
    simp only [allWavesShips, List.mem_append, List.mem_map, wave0Ships_mem_iff]
    constructor
    · rintro (h0 | ⟨sq', hsq', rfl⟩)
      · refine ⟨0, by omega, ?_⟩
        rcases h0 with ⟨i, hi, rfl⟩ | rfl | rfl
        · left; refine ⟨i, hi, Prod.ext rfl (Prod.ext rfl (by simp only [Nat.mul_zero, Nat.add_zero]; omega))⟩
        · right; left; exact Prod.ext rfl (Prod.ext (by simp only [Nat.mul_zero, Nat.add_zero]) (by simp only [Nat.mul_zero, Nat.add_zero]; omega))
        · right; right; exact Prod.ext rfl (Prod.ext (by simp only [Nat.mul_zero, Nat.add_zero]) (by simp only [Nat.mul_zero, Nat.add_zero]; omega))
      · rcases (ih (D + 24) sq').mp hsq' with ⟨j, hj, hbody⟩
        refine ⟨j + 1, by omega, ?_⟩
        rcases hbody with ⟨i, hi, rfl⟩ | rfl | rfl
        · left; refine ⟨i, hi, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
        · right; left; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · right; right; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rintro ⟨j, hj, hbody⟩
      cases j with
      | zero =>
        left
        rcases hbody with ⟨i, hi, rfl⟩ | rfl | rfl
        · left; refine ⟨i, hi, Prod.ext rfl (Prod.ext rfl (by simp only [Nat.mul_zero, Nat.add_zero]; omega))⟩
        · right; left; exact Prod.ext rfl (Prod.ext (by simp only [Nat.mul_zero, Nat.add_zero]) (by simp only [Nat.mul_zero, Nat.add_zero]; omega))
        · right; right; exact Prod.ext rfl (Prod.ext (by simp only [Nat.mul_zero, Nat.add_zero]) (by simp only [Nat.mul_zero, Nat.add_zero]; omega))
      | succ j' =>
        right
        rcases hbody with ⟨i, hi, rfl⟩ | rfl | rfl
        · refine ⟨(.lwssS, (6 * (i : Int), 3 * (j' : Int) - 10 - 2 * ((D + 24 + 24 * j' : Nat) : Int))), ?_, ?_⟩
          · exact (ih (D + 24) _).mpr ⟨j', by omega, Or.inl ⟨i, hi, rfl⟩⟩
          · dsimp only; congr 1; apply Prod.ext <;> omega
        · refine ⟨(.seGlider, (-9 - ((D + 24 + 24 * j' : Nat) : Int), 3 * (j' : Int) - 10 - ((D + 24 + 24 * j' : Nat) : Int))), ?_, ?_⟩
          · exact (ih (D + 24) _).mpr ⟨j', by omega, Or.inr (Or.inl rfl)⟩
          · dsimp only; congr 1; apply Prod.ext <;> omega
        · refine ⟨(.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + ((D + 24 + 24 * j' : Nat) : Int), 3 * (j' : Int) - 8 - ((D + 24 + 24 * j' : Nat) : Int))), ?_, ?_⟩
          · exact (ih (D + 24) _).mpr ⟨j', by omega, Or.inr (Or.inr rfl)⟩
          · dsimp only; congr 1; apply Prod.ext <;> omega

private theorem pairSep3_distinct_waves (k : Nat) (hk : k ≥ 2) (M : Nat)
    (a b : ShipKind × Coord) (j₁ j₂ : Nat) (D : Nat) (hDM : M ≤ D)
    (ha : (∃ i < k, a = (.lwssS, (6 * (i : Int), 3 * (j₁ : Int) - 10 - 2 * ((D + 24 * j₁ : Nat) : Int)))) ∨
          a = (.seGlider, (-9 - ((D + 24 * j₁ : Nat) : Int), 3 * (j₁ : Int) - 10 - ((D + 24 * j₁ : Nat) : Int))) ∨
          a = (.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + ((D + 24 * j₁ : Nat) : Int), 3 * (j₁ : Int) - 8 - ((D + 24 * j₁ : Nat) : Int))))
    (hb : (∃ i < k, b = (.lwssS, (6 * (i : Int), 3 * (j₂ : Int) - 10 - 2 * ((D + 24 * j₂ : Nat) : Int)))) ∨
          b = (.seGlider, (-9 - ((D + 24 * j₂ : Nat) : Int), 3 * (j₂ : Int) - 10 - ((D + 24 * j₂ : Nat) : Int))) ∨
          b = (.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + ((D + 24 * j₂ : Nat) : Int), 3 * (j₂ : Int) - 8 - ((D + 24 * j₂ : Nat) : Int))))
    (hne : a ≠ b) :
    PairSep3 a b (4 * M) := by
  intro t ht p₁ p₂ h1 h2
  have hq : t / 4 < M := by omega
  have hmod : (t % 4 = 0 ∨ t % 4 = 3) ∨ (t % 4 = 1 ∨ t % 4 = 2) := by omega
  rcases ha with ⟨i₁, hi₁, rfl⟩ | rfl | rfl <;> rcases hb with ⟨i₂, hi₂, rfl⟩ | rfl | rfl
  · have hb1 := shipGrid_tight_box .lwssS _ t p₁ h1
    have hb2 := shipGrid_tight_box .lwssS _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢
    by_cases hj : j₁ = j₂
    · subst hj
      have hi_ne : i₁ ≠ i₂ := fun heq => hne (by subst heq; rfl)
      rcases hmod with h03 | h12
      · have a1 := hb1.1 h03; have a2 := hb2.1 h03; omega
      · have a1 := hb1.2 h12; have a2 := hb2.2 h12; omega
    · rcases hmod with h03 | h12
      · have a1 := hb1.1 h03; have a2 := hb2.1 h03; omega
      · have a1 := hb1.2 h12; have a2 := hb2.2 h12; omega
  · have hb1 := shipGrid_tight_box .lwssS _ t p₁ h1
    have hb2 := shipGrid_tight_box .seGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢
    rcases hmod with h03 | h12
    · have a1 := hb1.1 h03; omega
    · have a1 := hb1.2 h12; omega
  · have hb1 := shipGrid_tight_box .lwssS _ t p₁ h1
    have hb2 := shipGrid_tight_box .swGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢
    rcases hmod with h03 | h12
    · have a1 := hb1.1 h03; omega
    · have a1 := hb1.2 h12; omega
  · have hb1 := shipGrid_tight_box .seGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .lwssS _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢
    rcases hmod with h03 | h12
    · have a2 := hb2.1 h03; omega
    · have a2 := hb2.2 h12; omega
  · have hj_ne : j₁ ≠ j₂ := fun heq => hne (by subst heq; rfl)
    have hb1 := shipGrid_tight_box .seGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .seGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢; omega
  · have hb1 := shipGrid_tight_box .seGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .swGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢; omega
  · have hb1 := shipGrid_tight_box .swGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .lwssS _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢
    rcases hmod with h03 | h12
    · have a2 := hb2.1 h03; omega
    · have a2 := hb2.2 h12; omega
  · have hb1 := shipGrid_tight_box .swGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .seGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢; omega
  · have hj_ne : j₁ ≠ j₂ := fun heq => hne (by subst heq; rfl)
    have hb1 := shipGrid_tight_box .swGlider _ t p₁ h1
    have hb2 := shipGrid_tight_box .swGlider _ t p₂ h2
    dsimp only [Sep3] at hb1 hb2 ⊢; omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    refine List.nodup_cons.mpr ⟨?_, ih hnd_as⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hnot (hinj b a hfb ▸ hb)

private theorem allWavesShips_nodup (k n D : Nat) : (allWavesShips k n D).Nodup := by
  induction n generalizing D with
  | zero => exact List.nodup_nil
  | succ n' ih =>
    unfold allWavesShips
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · unfold wave0Ships
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · apply nodup_map_of_inj List.nodup_range
        intro a b heq
        have h1 := congrArg (fun sq => sq.2.1) heq
        dsimp only at h1; omega
      · simp
      · intro a ha b hb heq; subst heq
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with ⟨_, _, h1⟩
        rcases hb with h2 | h2 <;> (rw [h2] at h1; cases h1)
    · apply nodup_map_of_inj (ih (D + 24))
      intro a b heq
      rcases a with ⟨sa, xa, ya⟩; rcases b with ⟨sb, xb, yb⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun p => p.2.1) heq
      have h3 := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h3; subst h1
      exact Prod.ext rfl (Prod.ext h2 (show ya = yb by omega))
    · intro a ha b hb heq; subst heq
      rw [wave0Ships_mem_iff] at ha
      simp only [List.mem_map] at hb
      rcases hb with ⟨sq', hsq', hmap⟩
      rcases (allWavesShips_mem_iff k n' (D + 24) sq').mp hsq' with ⟨j, _, hbody⟩
      rcases ha with ⟨i, _, h1⟩ | h1 | h1 <;> rcases hbody with ⟨i', _, h2⟩ | h2 | h2 <;>
        (subst h1; subst h2; dsimp only at hmap)
      all_goals
        try (have hs := congrArg Prod.fst hmap; cases hs)
        try (have hy := congrArg (fun p => p.2.2) hmap; dsimp only at hy; omega)

private theorem allWavesShips_sep3 (k n D M : Nat) (hk : k ≥ 2) (hDM : M ≤ D) :
    FleetPairwiseSep3 (allWavesShips k n D) (4 * M) := by
  have hgen : ∀ L : List (ShipKind × Coord),
      L.Nodup → (∀ sq ∈ L, sq ∈ allWavesShips k n D) → FleetPairwiseSep3 L (4 * M) := by
    intro L
    induction L with
    | nil => intro _ _; trivial
    | cons a rest ih =>
      intro hnd hsub
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
      refine ⟨?_, ih hnd_rest (fun sq hsq => hsub sq (List.mem_cons_of_mem a hsq))⟩
      intro b hb
      have hne : a ≠ b := fun heq => hnotmem (heq ▸ hb)
      rcases (allWavesShips_mem_iff k n D a).mp (hsub a List.mem_cons_self) with ⟨j₁, _, ha⟩
      rcases (allWavesShips_mem_iff k n D b).mp (hsub b (List.mem_cons_of_mem a hb)) with ⟨j₂, _, hb'⟩
      exact pairSep3_distinct_waves k hk M a b j₁ j₂ D hDM ha hb' hne
  exact hgen (allWavesShips k n D) (allWavesShips_nodup k n D) (fun _ h => h)

private theorem allWavesShips_advance (k n D M : Nat) (hDM : M ≤ D) :
    (allWavesShips k n D).map (advanceShip M) = allWavesShips k n (D - M) := by
  induction n generalizing D with
  | zero => rfl
  | succ n' ih =>
    unfold allWavesShips
    rw [List.map_append, List.map_map]
    congr 1
    · unfold wave0Ships
      rw [List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp, advanceShip, shipVel]
        congr 1; apply Prod.ext <;> omega
      · simp only [List.map_cons, List.map_nil, advanceShip, shipVel]
        congr 1
        · congr 1; apply Prod.ext <;> omega
        · congr 1; congr 1; apply Prod.ext <;> omega
    · have hcomm : ((allWavesShips k n' (D + 24)).map (advanceShip M)).map
          (fun sq => (sq.1, (sq.2.1, sq.2.2 + 3))) =
        (allWavesShips k n' (D + 24)).map
          (advanceShip M ∘ fun sq => (sq.1, (sq.2.1, sq.2.2 + 3))) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro sq _
        simp only [Function.comp, advanceShip]
        congr 1; apply Prod.ext <;> omega
      rw [← hcomm, ih (D + 24) (by omega)]
      have heq : D + 24 - M = D - M + 24 := by omega
      rw [heq]

private theorem allWaves_y_upper_le (k n D M : Nat) (hk : k ≥ 2) (hDM : M ≤ D)
    (t : Nat) (ht : t < 4 * M) (p : Coord)
    (hp : evolve (fleetGrid (allWavesShips k n D)) t p = true) :
    p.2 ≤ -6 - ((D - M : Nat) : Int) := by
  have hsep := allWavesShips_sep3 k n D M hk hDM
  rcases (fleetGrid_evolve_mem hsep t (by omega) p).mp hp with ⟨sq, hsq, hsqp⟩
  rcases (allWavesShips_mem_iff k n D sq).mp hsq with ⟨j, _, hbody⟩
  have hq : t / 4 < M := by omega
  have hmod : (t % 4 = 0 ∨ t % 4 = 3) ∨ (t % 4 = 1 ∨ t % 4 = 2) := by omega
  rcases hbody with ⟨i, _, rfl⟩ | rfl | rfl
  · have hb := shipGrid_tight_box .lwssS _ t p hsqp
    dsimp only at hb
    rcases hmod with h03 | h12
    · have a := hb.1 h03; omega
    · have a := hb.2 h12; omega
  · have hb := shipGrid_tight_box .seGlider _ t p hsqp
    dsimp only at hb; omega
  · have hb := shipGrid_tight_box .swGlider _ t p hsqp
    dsimp only at hb; omega

private theorem allWaves_tail_y_upper_early (k n : Nat) (hk : k ≥ 2)
    (t : Nat) (ht : t < 31) (p : Coord)
    (hp : evolve (translate (0, -3) (fleetGrid (allWavesShips k n 24))) t p = true) :
    p.2 ≤ -19 := by
  rw [evolve_translate] at hp
  have hsep := allWavesShips_sep3 k n 24 24 hk (Nat.le_refl 24)
  rcases (fleetGrid_evolve_mem hsep t (by omega) (coordAdd p (0, -3))).mp hp with ⟨sq, hsq, hsqp⟩
  rcases (allWavesShips_mem_iff k n 24 sq).mp hsq with ⟨j, _, hbody⟩
  have hq : t / 4 ≤ 7 := by omega
  have hmod : (t % 4 = 0 ∨ t % 4 = 3) ∨ (t % 4 = 1 ∨ t % 4 = 2) := by omega
  rcases hbody with ⟨i, _, rfl⟩ | rfl | rfl
  · have hb := shipGrid_tight_box .lwssS _ t (coordAdd p (0, -3)) hsqp
    dsimp only [coordAdd] at hb
    rcases hmod with h03 | h12
    · have a := hb.1 h03; omega
    · have a := hb.2 h12; omega
  · have hb := shipGrid_tight_box .seGlider _ t (coordAdd p (0, -3)) hsqp
    dsimp only [coordAdd] at hb; omega
  · have hb := shipGrid_tight_box .swGlider _ t (coordAdd p (0, -3)) hsqp
    dsimp only [coordAdd] at hb; omega

/-- 初始格局对齐：`gluedWave k 0` 严格等于单行 `2k` 方块与第 0 波 `wave0Ships k 0` 的叠加。 -/
private def initG2MatchOK : Bool :=
  (List.range 30).all fun cx =>
    (List.range 14).all fun ry =>
      let x : Int := (cx : Int) - 10
      let y : Int := (ry : Int) - 11
      g2Grid g2Init (x, y) == overlayGrid (pitch3RectGrid 4 1) (fleetGrid (wave0Ships 2 0)) (x, y)

private def initP6MatchOK : Bool :=
  (List.range 6).all fun cx =>
    (List.range 14).all fun ry =>
      let x : Int := (cx : Int)
      let y : Int := (ry : Int) - 11
      p6Grid p6Init (x, y) == overlayGrid (pitch3RectGrid 2 1) (shipGrid .lwssS (0, -10)) (x, y)

private theorem initG2MatchOK_true : initG2MatchOK = true := by decide
private theorem initP6MatchOK_true : initP6MatchOK = true := by decide

private theorem fleetGrid_mem_iff_t0 (L : List (ShipKind × Coord)) (p : Coord) :
    fleetGrid L p = true ↔ ∃ sq ∈ L, shipGrid sq.1 sq.2 p = true := by
  induction L with
  | nil => simp [fleetGrid]
  | cons a rest ih =>
    simp only [fleetGrid, overlayGrid, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

private theorem shipGrid_zero_bounds (s : ShipKind) (q p : Coord) (h : shipGrid s q p = true) :
    match s with
    | .lwssS => q.1 ≤ p.1 ∧ p.1 ≤ q.1 + 3 ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 4
    | .seGlider => q.1 ≤ p.1 ∧ p.1 ≤ q.1 + 2 ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 2
    | .swGlider => q.1 ≤ p.1 ∧ p.1 ≤ q.1 + 2 ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 2 := by
  simp only [shipGrid, shipBaseGrid, cellsGrid, List.contains_iff_mem] at h
  cases s with
  | lwssS =>
    simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega)
  | seGlider =>
    simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega)
  | swGlider =>
    simp only [shipPhaseCells, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega)

private theorem gluedWave_zero_eq (k : Nat) (hk : k ≥ 2) :
    gluedWave k 0 = overlayGrid (pitch3RectGrid (2 * k) 1) (fleetGrid (wave0Ships k 0)) := by
  funext ⟨x, y⟩
  have hg2_exact : ∀ ax ay : Int,
      g2Grid g2Init (ax, ay) = overlayGrid (pitch3RectGrid 4 1) (fleetGrid (wave0Ships 2 0)) (ax, ay) := by
    intro ax ay
    by_cases hbox : -10 ≤ ax ∧ ax ≤ 19 ∧ -11 ≤ ay ∧ ay ≤ 2
    · have h1 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp initG2MatchOK_true
        (ax + 10).toNat (List.mem_range.mpr (by omega))) (ay + 11).toNat (List.mem_range.mpr (by omega)))
      have hx : ((ax + 10).toNat : Int) - 10 = ax := by omega
      have hy : ((ay + 11).toNat : Int) - 11 = ay := by omega
      rwa [hx, hy] at h1
    · have hl : g2Grid g2Init (ax, ay) = false := by unfold g2Grid; simp [hbox]
      have hr : overlayGrid (pitch3RectGrid 4 1) (fleetGrid (wave0Ships 2 0)) (ax, ay) = false := by
        cases hv : overlayGrid (pitch3RectGrid 4 1) (fleetGrid (wave0Ships 2 0)) (ax, ay) with
        | false => rfl
        | true =>
          exfalso
          simp only [overlayGrid, Bool.or_eq_true] at hv
          rcases hv with hblk | hfl
          · simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk; omega
          · rcases (fleetGrid_mem_iff_t0 _ _).mp hfl with ⟨sq, hsq, hsqp⟩
            rcases (wave0Ships_mem_iff 2 0 sq).mp hsq with ⟨i, hi, rfl⟩ | rfl | rfl
            · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb; omega
            · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only at hb; omega
            · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only at hb; omega
      rw [hl, hr]
  have hp6_exact : ∀ ax ay : Int, 0 ≤ ax → ax < 6 →
      p6Grid p6Init (ax, ay) = overlayGrid (pitch3RectGrid 2 1) (shipGrid .lwssS (0, -10)) (ax, ay) := by
    intro ax ay h1 h2
    by_cases hy : -11 ≤ ay ∧ ay ≤ 2
    · have hm := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp initP6MatchOK_true
        ax.toNat (List.mem_range.mpr (by omega))) (ay + 11).toNat (List.mem_range.mpr (by omega)))
      have hx' : (ax.toNat : Int) = ax := by omega
      have hy' : ((ay + 11).toNat : Int) - 11 = ay := by omega
      rwa [hx', hy'] at hm
    · have hl : p6Grid p6Init (ax, ay) = false := by unfold p6Grid; simp [hy]
      have hr : overlayGrid (pitch3RectGrid 2 1) (shipGrid .lwssS (0, -10)) (ax, ay) = false := by
        cases hv : overlayGrid (pitch3RectGrid 2 1) (shipGrid .lwssS (0, -10)) (ax, ay) with
        | false => rfl
        | true =>
          exfalso
          simp only [overlayGrid, Bool.or_eq_true] at hv
          rcases hv with hblk | hlw
          · simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk; omega
          · have hb := shipGrid_zero_bounds .lwssS _ _ hlw; dsimp only at hb; omega
      rw [hl, hr]
  have hg0 : g2State 0 = g2Init := rfl
  have hp0 : p6State 0 = p6Init := rfl
  unfold gluedWave; rw [hg0, hp0]
  by_cases hL : x ≤ 5
  · simp only [hL, ↓reduceIte, hg2_exact]
    apply Bool.eq_iff_iff.mpr
    simp only [overlayGrid, Bool.or_eq_true, fleetGrid_mem_iff_t0, wave0Ships_mem_iff]
    constructor
    · rintro (hblk | ⟨sq, hsq, hsqp⟩)
      · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
      · right; rcases hsq with ⟨i, hi, rfl⟩ | rfl | rfl
        · exact ⟨_, Or.inl ⟨i, by omega, rfl⟩, hsqp⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hsqp⟩
        · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only at hb; omega
    · rintro (hblk | ⟨sq, hsq, hsqp⟩)
      · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
      · right; rcases hsq with ⟨i, hi, rfl⟩ | rfl | rfl
        · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb
          exact ⟨_, Or.inl ⟨i, by omega, rfl⟩, hsqp⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hsqp⟩
        · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only at hb; omega
  · by_cases hM : x < 6 * (k : Int) - 6
    · simp only [hL, hM, ↓reduceIte]
      have hmod_eq : p6Grid p6Init (x, y) = p6Grid p6Init (x % 6, y) := by
        unfold p6Grid; dsimp only
        have : (x % 6) % 6 = x % 6 := by omega
        rw [this]
      rw [hmod_eq, hp6_exact (x % 6) y (by omega) (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [overlayGrid, Bool.or_eq_true, fleetGrid_mem_iff_t0, wave0Ships_mem_iff]
      constructor
      · rintro (hblk | hlw)
        · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
        · right
          let i : Nat := (x / 6).toNat
          have hi : i < k := by dsimp [i]; omega
          have hxi : x - 6 * (i : Int) = x % 6 := by dsimp [i]; omega
          refine ⟨(.lwssS, (6 * (i : Int), -10 - 2 * ((0 : Nat) : Int))), Or.inl ⟨i, hi, rfl⟩, ?_⟩
          simpa [shipGrid, hxi] using hlw
      · rintro (hblk | ⟨sq, hsq, hsqp⟩)
        · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
        · right
          rcases hsq with ⟨i, hi, rfl⟩ | rfl | rfl
          · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb
            have hxi : x - 6 * (i : Int) = x % 6 := by omega
            simpa [shipGrid, hxi] using hsqp
          · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only at hb; omega
          · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only at hb; omega
    · simp only [hL, hM, ↓reduceIte, hg2_exact]
      apply Bool.eq_iff_iff.mpr
      simp only [overlayGrid, Bool.or_eq_true, fleetGrid_mem_iff_t0, wave0Ships_mem_iff]
      let shift : Int := 6 * (k : Int) - 12
      constructor
      · rintro (hblk | ⟨sq, hsq, hsqp⟩)
        · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
        · right; rcases hsq with ⟨i, hi, rfl⟩ | rfl | rfl
          · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb
            have hi1 : i = 1 := by omega
            subst hi1
            refine ⟨(.lwssS, (6 * ((k - 1 : Nat) : Int), -10 - 2 * ((0 : Nat) : Int))),
              Or.inl ⟨k - 1, by omega, rfl⟩, ?_⟩
            have hxeq : x - 6 * ((k - 1 : Nat) : Int) = x - shift - 6 * ((1 : Nat) : Int) := by dsimp [shift]; omega
            simpa [shipGrid, hxeq] using hsqp
          · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only at hb; omega
          · refine ⟨(.swGlider, (6 * ((k - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int), -8 - ((0 : Nat) : Int))),
              Or.inr (Or.inr rfl), ?_⟩
            simp only [shipGrid] at hsqp ⊢
            have hpeq : (x - (6 * ((k - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int)), y - (-8 - ((0 : Nat) : Int))) =
                (x - shift - (6 * ((2 - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int)), y - (-8 - ((0 : Nat) : Int))) := by
              dsimp [shift]; apply Prod.ext <;> omega
            rwa [hpeq]
      · rintro (hblk | ⟨sq, hsq, hsqp⟩)
        · left; simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hblk ⊢; omega
        · right; rcases hsq with ⟨i, hi, rfl⟩ | rfl | rfl
          · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb
            have hik : i = k - 1 := by omega
            subst hik
            refine ⟨(.lwssS, (6 * ((1 : Nat) : Int), -10 - 2 * ((0 : Nat) : Int))),
              Or.inl ⟨1, by omega, rfl⟩, ?_⟩
            simp only [shipGrid] at hsqp ⊢
            have hpeq : (x - shift - 6 * ((1 : Nat) : Int), y - (-10 - 2 * ((0 : Nat) : Int))) =
                (x - 6 * ((k - 1 : Nat) : Int), y - (-10 - 2 * ((0 : Nat) : Int))) := by
              dsimp [shift]; apply Prod.ext <;> omega
            rwa [hpeq]
          · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only at hb; omega
          · refine ⟨(.swGlider, (6 * ((2 - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int), -8 - ((0 : Nat) : Int))),
              Or.inr (Or.inr rfl), ?_⟩
            simp only [shipGrid] at hsqp ⊢
            have hpeq : (x - shift - (6 * ((2 - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int)), y - (-8 - ((0 : Nat) : Int))) =
                (x - (6 * ((k - 1 : Nat) : Int) + 8 + ((0 : Nat) : Int)), y - (-8 - ((0 : Nat) : Int))) := by
              dsimp [shift]; apply Prod.ext <;> omega
            rwa [hpeq]

private theorem pitch3RectGrid_split_row0 (m n : Nat) :
    pitch3RectGrid m (n + 1) =
      overlayGrid (pitch3RectGrid m 1) (translate (0, -3) (pitch3RectGrid m n)) := by
  funext ⟨x, y⟩
  apply Bool.eq_iff_iff.mpr
  simp only [overlayGrid, Bool.or_eq_true, translate, pitch3RectGrid, inBlock1D,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [coordAdd]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hy3 : y < 3
    · left; exact ⟨hx, by omega⟩
    · right; exact ⟨by simpa using hx, by omega⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx, by omega⟩
    · exact ⟨by simpa using hx, by omega⟩

/-- **定理 4（`D = 0` 多波归纳清零定理）**：对一切 `k ≥ 2` 与 `n : Nat`，
    `2k × n` Pitch-3 阵列在 `allWavesShips k n 0` 作用下于 `96 * n` 步彻底归零！ -/
private theorem pitch3_even_annihilates_D0 (k n : Nat) (hk : k ≥ 2) :
    ∀ p : Coord, evolve (overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n 0))) (96 * n) p = false := by
  induction n with
  | zero =>
    intro p
    simp only [Nat.mul_zero, allWavesShips, fleetGrid]
    have hemp : overlayGrid (pitch3RectGrid (2 * k) 0) (fun _ => false) p = false := by
      simp only [overlayGrid, pitch3RectGrid, inBlock1D, Bool.or_false, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      right; omega
    exact hemp
  | succ n' ih =>
    let Rem : Grid := translate (0, -3) (pitch3RectGrid (2 * k) n')
    let Front : Grid := overlayGrid (gluedWave k 0) Rem
    let Tail : Grid := translate (0, -3) (fleetGrid (allWavesShips k n' 24))
    have hsplit : overlayGrid (pitch3RectGrid (2 * k) (n' + 1)) (fleetGrid (allWavesShips k (n' + 1) 0)) =
        overlayGrid Front Tail := by
      funext p
      have h1 : allWavesShips k (n' + 1) 0 =
          wave0Ships k 0 ++ (allWavesShips k n' 24).map (fun sq => (sq.1, (sq.2.1, sq.2.2 + 3))) := rfl
      have h2 : Tail = fleetGrid ((allWavesShips k n' 24).map (fun sq => (sq.1, (sq.2.1, sq.2.2 + 3)))) := by
        dsimp only [Tail]
        rw [fleetGrid_translate]
        congr 1; apply List.map_congr_left; intro sq _; congr 1; apply Prod.ext <;> omega
      dsimp only [Front]
      rw [h1, fleetGrid_append, ← h2, pitch3RectGrid_split_row0, gluedWave_zero_eq k hk]
      dsimp only [Rem, Tail]
      simp only [overlayGrid, Bool.or_assoc]
      cases pitch3RectGrid (2 * k) 1 p <;>
        cases translate (0, -3) (pitch3RectGrid (2 * k) n') p <;>
        cases fleetGrid (wave0Ships k 0) p <;>
        cases translate (0, -3) (fleetGrid (allWavesShips k n' 24)) p <;> rfl
    have hFront31 : evolve Front 31 = Rem := by
      dsimp only [Front]
      rw [peel_row0_even k n' hk 31 (Nat.le_refl 31)]
      funext p; simp [overlayGrid, gluedWave_31_empty k hk p]; rfl
    have hRem_ev : ∀ s : Nat, evolve Rem s = Rem := by
      intro s; funext p
      rw [evolve_translate, pitch3RectGrid_evolve]; rfl
    have hFront_ge31 : ∀ t : Nat, t ≥ 31 → evolve Front t = Rem := by
      intro t ht
      have hsp : t = 31 + (t - 31) := by omega
      funext p
      rw [hsp, evolve_add, hFront31, hRem_ev]
    have hsep : ∀ t : Nat, t < 96 → ∀ p₁ p₂ : Coord,
        evolve Front t p₁ = true → evolve Tail t p₂ = true → Sep3 p₁ p₂ := by
      intro t ht p₁ p₂ h1 h2
      by_cases ht31 : t < 31
      · have h1' : p₁.2 ≥ -10 := by
          dsimp only [Front] at h1
          rw [peel_row0_even k n' hk t (by omega)] at h1
          simp only [overlayGrid, Bool.or_eq_true] at h1
          rcases h1 with hgw | hrem
          · exact Classical.byContradiction fun hlt => by
              rw [gluedWave_y_bounds k t hk (by omega) p₁.1 p₁.2 (Or.inl (by omega))] at hgw; cases hgw
          · dsimp only [Rem, translate, coordAdd, pitch3RectGrid, inBlock1D] at hrem
            have hy := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hrem).2
            omega
        have h2' : p₂.2 ≤ -19 := allWaves_tail_y_upper_early k n' hk t ht31 p₂ h2
        dsimp only [Sep3]; omega
      · have h1' : p₁.2 ≥ 3 := by
          rw [hFront_ge31 t (by omega)] at h1
          dsimp only [Rem, translate, coordAdd, pitch3RectGrid, inBlock1D] at h1
          have hy := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
          omega
        have h2' : p₂.2 ≤ -3 := by
          dsimp only [Tail] at h2
          rw [evolve_translate] at h2
          have hup := allWaves_y_upper_le k n' 24 24 hk (Nat.le_refl 24) t ht (coordAdd p₂ (0, -3)) h2
          dsimp only [coordAdd] at hup; omega
        dsimp only [Sep3]; omega
    have h96 : evolve (overlayGrid Front Tail) 96 =
        translate (0, -3) (overlayGrid (pitch3RectGrid (2 * k) n') (fleetGrid (allWavesShips k n' 0))) := by
      funext p
      rw [evolve_overlay_disjoint_sep hsep 96 (Nat.le_refl 96) p, hFront_ge31 96 (by omega)]
      have hTail96 : evolve Tail 96 = translate (0, -3) (fleetGrid (allWavesShips k n' 0)) := by
        funext q
        dsimp only [Tail]
        rw [evolve_translate]
        have hmul : (96 : Nat) = 4 * 24 := rfl
        rw [hmul, fleetGrid_evolve_mul4 (allWavesShips_sep3 k n' 24 24 hk (Nat.le_refl 24)),
            allWavesShips_advance k n' 24 24 (Nat.le_refl 24)]
        rfl
      rw [hTail96]; rfl
    intro p
    have hsp : 96 * (n' + 1) = 96 + 96 * n' := by omega
    rw [hsplit, hsp, evolve_add, h96, evolve_translate]
    exact ih (coordAdd p (0, -3))

/-- **定理 5（任意提前量 `D` 多波清零定理）**：对一切 `k ≥ 2`、`n, D : Nat`，
    提前 `4 * D` 代发射的 `n` 组波在 `4 * D + 96 * n` 代后将 `2k × n` Pitch-3 阵列彻底归零！ -/
private theorem pitch3_even_annihilates_D (k n D : Nat) (hk : k ≥ 2) :
    ∀ p : Coord, evolve (overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n D))) (4 * D + 96 * n) p = false := by
  have hsep : ∀ t : Nat, t < 4 * D → ∀ p₁ p₂ : Coord,
      evolve (pitch3RectGrid (2 * k) n) t p₁ = true →
      evolve (fleetGrid (allWavesShips k n D)) t p₂ = true → Sep3 p₁ p₂ := by
    intro t ht p₁ p₂ h1 h2
    rw [pitch3RectGrid_evolve] at h1
    simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2' := allWaves_y_upper_le k n D D hk (Nat.le_refl D) t ht p₂ h2
    dsimp only [Sep3]; omega
  intro p
  rw [evolve_add]
  have h4D : evolve (overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n D))) (4 * D) =
      overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n 0)) := by
    funext q
    rw [evolve_overlay_disjoint_sep hsep (4 * D) (Nat.le_refl _) q, pitch3RectGrid_evolve,
        fleetGrid_evolve_mul4 (allWavesShips_sep3 k n D D hk (Nat.le_refl D)),
        allWavesShips_advance k n D D (Nat.le_refl D), Nat.sub_self]
  rw [h4D]
  exact pitch3_even_annihilates_D0 k n hk p

private theorem allWaves_finiteSupport (k n D : Nat) :
    ∃ R : Nat, ∀ p : Coord, ¬ InBox R p → fleetGrid (allWavesShips k n D) p = false := by
  let R : Nat := 6 * k + 100 * n + 4 * D + 100
  refine ⟨R, fun p hout => ?_⟩
  cases hv : fleetGrid (allWavesShips k n D) p with
  | false => rfl
  | true =>
    exfalso; apply hout
    rcases (fleetGrid_mem_iff_t0 _ _).mp hv with ⟨sq, hsq, hsqp⟩
    rcases (allWavesShips_mem_iff k n D sq).mp hsq with ⟨j, hj, hbody⟩
    rcases hbody with ⟨i, hi, rfl⟩ | rfl | rfl
    · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only [InBox, R] at hb ⊢; omega
    · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only [InBox, R] at hb ⊢; omega
    · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only [InBox, R] at hb ⊢; omega

private theorem allWaves_y_neg (k n D : Nat) (p : Coord)
    (hp : fleetGrid (allWavesShips k n D) p = true) :
    p.2 ≤ -6 - (D : Int) := by
  rcases (fleetGrid_mem_iff_t0 _ _).mp hp with ⟨sq, hsq, hsqp⟩
  rcases (allWavesShips_mem_iff k n D sq).mp hsq with ⟨j, _, hbody⟩
  rcases hbody with ⟨i, _, rfl⟩ | rfl | rfl
  · have hb := shipGrid_zero_bounds .lwssS _ _ hsqp; dsimp only at hb; omega
  · have hb := shipGrid_zero_bounds .seGlider _ _ hsqp; dsimp only at hb; omega
  · have hb := shipGrid_zero_bounds .swGlider _ _ hsqp; dsimp only at hb; omega

/-! ### 第六部分：公开主定理与全部推论（`¬B`, `¬S`, `¬D`, `R`） -/

/-- **主定理 A（任意 `2k × n` Pitch-3 方块阵列在任意定义域下的真有限支撑全平面湮灭）**：
    对**一切 `k ≥ 2`、`n : Nat`** 及**完全任意定义域 `seed.domain`**（允许包含任意厚的外部死边框！）
    的有限种子 `seed`，只要 `seed` 匹配 `pitch3RectGrid (2 * k) n`，就存在有限支撑格局 `c₀`
    匹配 `seed` 并在有限步 `T₀` 后将整个无限平面 `ℤ²` 彻底归零！ -/
theorem pitch3_even_rect_finiteSupport_annihilable (k n : Nat) (hk : k ≥ 2) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (pitch3RectGrid (2 * k) n)) :
    ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false) := by
  rcases exists_box_bound seed.domain with ⟨Rs, hRs⟩
  let D : Nat := Rs + 10
  let c₀ : Grid := overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n D))
  rcases allWaves_finiteSupport k n D with ⟨Rw, hRw⟩
  let R : Nat := max Rw (6 * k + 3 * n + 10)
  refine ⟨c₀, R, 4 * D + 96 * n, ?_, ?_, pitch3_even_annihilates_D k n D hk⟩
  · intro p hp
    have hbox := hRs p hp
    have hw0 : fleetGrid (allWavesShips k n D) p = false := by
      cases hv : fleetGrid (allWavesShips k n D) p with
      | false => rfl
      | true =>
        exfalso
        have hy := allWaves_y_neg k n D p hv
        rcases hbox with ⟨_, _, hy1, _⟩; dsimp only [D] at hy; omega
    simp only [c₀, overlayGrid, hw0, Bool.or_false]
    exact hmatch p hp
  · intro p hout
    have hnotw : ¬ InBox Rw p := fun ⟨a, b, c, d⟩ => hout ⟨by dsimp [R]; omega, by dsimp [R]; omega,
      by dsimp [R]; omega, by dsimp [R]; omega⟩
    have hblk0 : pitch3RectGrid (2 * k) n p = false := by
      cases hv : pitch3RectGrid (2 * k) n p with
      | false => rfl
      | true =>
        exfalso; apply hout
        simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hv
        dsimp only [InBox, R]; omega
    simp only [c₀, overlayGrid, hblk0, hRw p hnotw, Bool.false_or]

/-- **主定理 B（一切奇偶尺寸 `m × n` Pitch-3 方块阵列的普遍真有限支撑全平面湮灭）**：
    对**所有 `m, n : Nat`**（不论奇偶、任意无界尺寸，包含 `15×15`, `100×100`, `1001×999` 等一切阵型！）
    及任意落在紧包围盒 `[0, 3m) × [0, 3n)` 内的有限种子 `seed`，只要其匹配 `pitch3RectGrid m n`，
    即存在真有限支撑格局 `c₀` 匹配 `seed` 并在有限步 `T₀` 后将整个无限平面彻底归零！ -/
theorem pitch3_rect_array_finiteSupport_annihilable (m n : Nat) (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, 0 ≤ p.1 ∧ p.1 < 3 * (m : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int))
    (hmatch : MatchesSeed seed (pitch3RectGrid m n)) :
    ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false) := by
  let k : Nat := max 2 ((m + 1) / 2)
  have hk : k ≥ 2 := Nat.le_max_left 2 _
  have hm_le : m ≤ 2 * k := by dsimp only [k]; omega
  let c₀ : Grid := overlayGrid (pitch3RectGrid (2 * k) n) (fleetGrid (allWavesShips k n 0))
  rcases allWaves_finiteSupport k n 0 with ⟨Rw, hRw⟩
  let R : Nat := max Rw (6 * k + 3 * n + 10)
  refine ⟨c₀, R, 96 * n, ?_, ?_, pitch3_even_annihilates_D0 k n hk⟩
  · intro p hp
    have hd := hdom p hp
    have hw0 : fleetGrid (allWavesShips k n 0) p = false := by
      cases hv : fleetGrid (allWavesShips k n 0) p with
      | false => rfl
      | true =>
        exfalso
        have hy := allWaves_y_neg k n 0 p hv; omega
    have hpad : pitch3RectGrid (2 * k) n p = pitch3RectGrid m n p := by
      apply Bool.eq_iff_iff.mpr
      simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [c₀, overlayGrid, hw0, Bool.or_false, hpad]
    exact hmatch p hp
  · intro p hout
    have hnotw : ¬ InBox Rw p := fun ⟨a, b, c, d⟩ => hout ⟨by dsimp [R]; omega, by dsimp [R]; omega,
      by dsimp [R]; omega, by dsimp [R]; omega⟩
    have hblk0 : pitch3RectGrid (2 * k) n p = false := by
      cases hv : pitch3RectGrid (2 * k) n p with
      | false => rfl
      | true =>
        exfalso; apply hout
        simp only [pitch3RectGrid, inBlock1D, Bool.and_eq_true, decide_eq_true_eq] at hv
        dsimp only [InBox, R]; omega
    simp only [c₀, overlayGrid, hblk0, hRw p hnotw, Bool.false_or]

/-! ### 全部推论：全点任意晚可重燃、非超稳定、非永久死核、非黑洞 -/

theorem pitch3_even_rect_reignitable_at (k n : Nat) (hk : k ≥ 2) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (pitch3RectGrid (2 * k) n)) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true :=
  finiteSupport_annihilation_reignitable_at seed (pitch3_even_rect_finiteSupport_annihilable k n hk seed hmatch)

theorem no_pitch3_even_rect_superstable (k n : Nat) (hk : k ≥ 2) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (pitch3RectGrid (2 * k) n)) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (pitch3_even_rect_finiteSupport_annihilable k n hk seed hmatch)

theorem no_pitch3_even_rect_deadCore (k n : Nat) (hk : k ≥ 2) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (pitch3RectGrid (2 * k) n)) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (pitch3_even_rect_finiteSupport_annihilable k n hk seed hmatch)

theorem no_pitch3_even_rect_blackHole (k n : Nat) (hk : k ≥ 2) (seed : FiniteSeed)
    (hmatch : MatchesSeed seed (pitch3RectGrid (2 * k) n)) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (pitch3_even_rect_finiteSupport_annihilable k n hk seed hmatch)

theorem pitch3_rect_array_reignitable_at (m n : Nat) (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, 0 ≤ p.1 ∧ p.1 < 3 * (m : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int))
    (hmatch : MatchesSeed seed (pitch3RectGrid m n)) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true :=
  finiteSupport_annihilation_reignitable_at seed (pitch3_rect_array_finiteSupport_annihilable m n seed hdom hmatch)

theorem no_pitch3_rect_array_superstable (m n : Nat) (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, 0 ≤ p.1 ∧ p.1 < 3 * (m : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int))
    (hmatch : MatchesSeed seed (pitch3RectGrid m n)) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (pitch3_rect_array_finiteSupport_annihilable m n seed hdom hmatch)

theorem no_pitch3_rect_array_deadCore (m n : Nat) (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, 0 ≤ p.1 ∧ p.1 < 3 * (m : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int))
    (hmatch : MatchesSeed seed (pitch3RectGrid m n)) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (pitch3_rect_array_finiteSupport_annihilable m n seed hdom hmatch)

theorem no_pitch3_rect_array_blackHole (m n : Nat) (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, 0 ≤ p.1 ∧ p.1 < 3 * (m : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int))
    (hmatch : MatchesSeed seed (pitch3RectGrid m n)) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (pitch3_rect_array_finiteSupport_annihilable m n seed hdom hmatch)

end IceNineLife
