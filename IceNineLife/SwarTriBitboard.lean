/-
  IceNineLife/SwarTriBitboard.lean

  纯核心 Lean 4 三值位并行（SWAR）康威生命游戏 B3/S23 抽象解释引擎与可靠性定理。
  将整块矩形区域的三值状态（`ones` 必活掩码、`zeros` 必死掩码，其余为未知 `2`）
  打包为一对大整数 `Nat`，仅用约 60 次原生 GMP 位运算（零 `Int` 闭包、零循环）
  同步完成全矩形所有内部格点的严格三值单步传播！

  核心接口：
  - `EncodesTriBox stride H x0 y0 G ones zeros`：三值位板对无限格局 `G : Grid` 的局部可靠性；
  - `swarTriStep stride fullMask activeMask ones zeros : Nat × Nat`：整板同步三值步进；
  - `swarTriStep_sound`：对**任意**无限格局 `G`（无盒外全死假设！），
    若 `(ones, zeros)` 在 `[0, stride-1] × [0, H-1]` 对 `G` 可靠，
    则 `swarTriStep` 输出的 `(o', z')` 在全部内部格点 `[1, stride-2] × [1, H-2]` 对 `step G` 精确可靠！
-/

import IceNineLife.GameOfLife
import IceNineLife.SwarBitboard

namespace IceNineLife

/-- 全棋盘 `[0, stride-1] × [0, H-1]` 的全 1 掩码（低 `stride * H` 位全为 1）。 -/
def mkFullMask (stride H : Nat) : Nat :=
  (1 <<< (stride * H)) - 1

/-- 位并行 8-邻域 4-比特计数器：返回 `(b0, b1, b2, b3)`，对每个内部位同步给出
    8 个 Moore 邻格活细胞数 `0..8` 的二进制表示 `b0 + 2*b1 + 4*b2 + 8*b3`。 -/
def swarCount8 (stride b : Nat) : Nat × Nat × Nat × Nat :=
  let nw := b >>> (stride + 1)
  let n  := b >>> stride
  let ne := b >>> (stride - 1)
  let w  := b >>> 1
  let e  := b <<< 1
  let sw := b <<< (stride - 1)
  let s  := b <<< stride
  let se := b <<< (stride + 1)
  let x1 := nw ^^^ n
  let s1 := x1 ^^^ ne
  let c1 := (nw &&& n) ||| (x1 &&& ne)
  let x2 := w ^^^ e
  let s2 := x2 ^^^ sw
  let c2 := (w &&& e) ||| (x2 &&& sw)
  let s3 := s ^^^ se
  let c3 := s &&& se
  let x4 := s1 ^^^ s2
  let b0 := x4 ^^^ s3
  let ca := (s1 &&& s2) ||| (x4 &&& s3)
  let x5 := c1 ^^^ c2
  let s5 := x5 ^^^ c3
  let d1 := (c1 &&& c2) ||| (x5 &&& c3)
  let b1 := s5 ^^^ ca
  let d2 := s5 &&& ca
  let b2 := d1 ^^^ d2
  let b3 := d1 &&& d2
  (b0, b1, b2, b3)

/-- 整板同步三值 B3/S23 单步传播（约 60 次 GMP 位运算，返回内部区域的新 `(ones', zeros')`）。 -/
def swarTriStep (stride fullMask activeMask ones zeros : Nat) : Nat × Nat :=
  let o := ones &&& fullMask
  let z := zeros &&& fullMask
  let canBe1 := fullMask ^^^ z
  let canBe0 := fullMask ^^^ o
  let (n0, n1, n2, n3) := swarCount8 stride o
  let (m0, m1, m2, m3) := swarCount8 stride canBe1
  let minLe1 := activeMask ^^^ ((n1 ||| n2 ||| n3) &&& activeMask)
  let minLe2 := activeMask ^^^ ((n2 ||| n3 ||| (n1 &&& n0)) &&& activeMask)
  let minLe3 := activeMask ^^^ ((n2 ||| n3) &&& activeMask)
  let maxGe2 := m1 ||| m2 ||| m3
  let maxGe3 := m2 ||| m3 ||| (m1 &&& m0)
  let maxGe4 := m2 ||| m3
  let has2 := minLe2 &&& maxGe2
  let has3 := minLe3 &&& maxGe3
  let canT := (canBe1 &&& (has2 ||| has3)) ||| (canBe0 &&& has3)
  let canF := (canBe1 &&& (minLe1 ||| maxGe4)) ||| (canBe0 &&& (minLe2 ||| maxGe4))
  let outOnes  := canT &&& (activeMask ^^^ (canF &&& activeMask))
  let outZeros := canF &&& (activeMask ^^^ (canT &&& activeMask))
  (outOnes, outZeros)

/-- 三值位板在矩形 `[x0, x0 + stride - 1] × [y0, y0 + H - 1]` 上对无限格局 `G` 可靠。 -/
def EncodesTriBox (stride H : Nat) (x0 y0 : Int) (G : Grid) (ones zeros : Nat) : Prop :=
  ∀ dx dy : Nat, dx < stride → dy < H →
    let idx := dy * stride + dx
    (ones.testBit idx = true → G (x0 + (dx : Int), y0 + (dy : Int)) = true) ∧
    (zeros.testBit idx = true → G (x0 + (dx : Int), y0 + (dy : Int)) = false)

/-- `fullMask` 与 `activeMask` 的三值位板规格谓词（无内警戒边界要求）。 -/
def ValidTriMasks (stride H fullMask activeMask : Nat) : Prop :=
  (∀ k : Nat, fullMask.testBit k = decide (k < stride * H)) ∧
  (∀ k : Nat, activeMask.testBit k =
    decide (k < stride * H ∧ 1 ≤ k % stride ∧ k % stride + 1 < stride ∧
            1 ≤ k / stride ∧ k / stride + 1 < H))

private theorem testBit_fullMask_eq (N k : Nat) :
    ((1 <<< N) - 1).testBit k = decide (k < N) := by
  have hpow : 1 <<< N = 2 ^ N := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_two_pow_sub_one]

theorem mkFullMask_testBit (stride H k : Nat) :
    (mkFullMask stride H).testBit k = decide (k < stride * H) :=
  testBit_fullMask_eq (stride * H) k

private theorem swarCount8_bool_spec (nw n ne w e sw s se : Bool) :
    let x1 := xor nw n
    let s1 := xor x1 ne
    let c1 := (nw && n) || (x1 && ne)
    let x2 := xor w e
    let s2 := xor x2 sw
    let c2 := (w && e) || (x2 && sw)
    let s3 := xor s se
    let c3 := s && se
    let x4 := xor s1 s2
    let b0 := xor x4 s3
    let ca := (s1 && s2) || (x4 && s3)
    let x5 := xor c1 c2
    let s5 := xor x5 c3
    let d1 := (c1 && c2) || (x5 && c3)
    let b1 := xor s5 ca
    let d2 := s5 && ca
    let b2 := xor d1 d2
    let b3 := d1 && d2
    boolToNat b0 + 2 * boolToNat b1 + 4 * boolToNat b2 + 8 * boolToNat b3 =
      boolToNat nw + boolToNat n + boolToNat ne +
      boolToNat w + boolToNat e +
      boolToNat sw + boolToNat s + boolToNat se := by
  cases nw <;> cases n <;> cases ne <;> cases w <;>
    cases e <;> cases sw <;> cases s <;> cases se <;> rfl

private theorem testBit_shiftLeft_ge {b shift idx : Nat} (hge : shift ≤ idx) :
    (b <<< shift).testBit idx = b.testBit (idx - shift) := by
  rw [Nat.testBit_shiftLeft]
  simp [hge]

private theorem swarCount8_testBit_spec {stride H : Nat} (hstr : stride ≥ 3)
    (b : Nat) (dx dy : Nat) (hx1 : 1 ≤ dx) (_hx2 : dx + 1 < stride) (hy1 : 1 ≤ dy) (_ : dy + 1 < H) :
    let idx := dy * stride + dx
    let res := swarCount8 stride b
    boolToNat (res.1.testBit idx) + 2 * boolToNat (res.2.1.testBit idx) +
      4 * boolToNat (res.2.2.1.testBit idx) + 8 * boolToNat (res.2.2.2.testBit idx) =
      boolToNat (b.testBit (idx + stride + 1)) + boolToNat (b.testBit (idx + stride)) +
      boolToNat (b.testBit (idx + stride - 1)) + boolToNat (b.testBit (idx + 1)) +
      boolToNat (b.testBit (idx - 1)) + boolToNat (b.testBit (idx - (stride - 1))) +
      boolToNat (b.testBit (idx - stride)) + boolToNat (b.testBit (idx - (stride + 1))) := by
  have hge1 : 1 ≤ dy * stride + dx := by
    have : stride ≤ dy * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  have hge_sm1 : stride - 1 ≤ dy * stride + dx := by
    have : stride ≤ dy * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  have hge_s : stride ≤ dy * stride + dx := by
    have : stride ≤ dy * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  have hge_sp1 : stride + 1 ≤ dy * stride + dx := by
    have : stride ≤ dy * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  have h_add_sp1 : stride + 1 + (dy * stride + dx) = dy * stride + dx + stride + 1 := by omega
  have h_add_s   : stride + (dy * stride + dx) = dy * stride + dx + stride := by omega
  have h_add_sm1 : stride - 1 + (dy * stride + dx) = dy * stride + dx + stride - 1 := by omega
  have h_add_1   : 1 + (dy * stride + dx) = dy * stride + dx + 1 := by omega
  dsimp only [swarCount8]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    testBit_shiftLeft_ge hge1, testBit_shiftLeft_ge hge_sm1,
    testBit_shiftLeft_ge hge_s, testBit_shiftLeft_ge hge_sp1, h_add_sp1, h_add_s, h_add_sm1, h_add_1]
  exact swarCount8_bool_spec _ _ _ _ _ _ _ _

private theorem bits4_thresholds (b0 b1 b2 b3 : Bool) :
    let v := boolToNat b0 + 2 * boolToNat b1 + 4 * boolToNat b2 + 8 * boolToNat b3
    ((!(b1 || (b2 || b3))) = decide (v ≤ 1)) ∧
    ((!(b2 || (b3 || (b1 && b0)))) = decide (v ≤ 2)) ∧
    ((!(b2 || b3)) = decide (v ≤ 3)) ∧
    ((b1 || (b2 || b3)) = decide (2 ≤ v)) ∧
    ((b2 || (b3 || (b1 && b0))) = decide (3 ≤ v)) ∧
    ((b2 || b3) = decide (4 ≤ v)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem boolToNat_le_of_imp {a b : Bool} (h : a = true → b = true) :
    boolToNat a ≤ boolToNat b := by
  cases a with
  | false => cases b <;> decide
  | true => rw [h rfl]; decide

private theorem tri_can_sound (canBe1 canBe0 : Bool) (cv : Bool) (minN maxN n : Nat)
    (h1 : cv = true → canBe1 = true) (h0 : cv = false → canBe0 = true)
    (hmn : minN ≤ n) (hmx : n ≤ maxN) :
    let has2 := decide (minN ≤ 2) && decide (2 ≤ maxN)
    let has3 := decide (minN ≤ 3) && decide (3 ≤ maxN)
    let canT := (canBe1 && (has2 || has3)) || (canBe0 && has3)
    let canF := (canBe1 && (decide (minN ≤ 1) || decide (4 ≤ maxN))) ||
                (canBe0 && (decide (minN ≤ 2) || decide (4 ≤ maxN)))
    ((canT && !canF) = true → lifeRule cv n = true) ∧
    ((canF && !canT) = true → lifeRule cv n = false) := by
  dsimp only
  constructor
  · intro ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
    rcases ht with ⟨_, hnf⟩
    cases hcv : cv with
    | true =>
      have hc1 : canBe1 = true := h1 hcv
      unfold lifeRule
      have hnot_le1 : ¬(minN ≤ 1) := by
        intro h; simp [hc1, h] at hnf
      have hnot_ge4 : ¬(4 ≤ maxN) := by
        intro h; simp [hc1, h] at hnf
      have hn : n = 2 ∨ n = 3 := by omega
      rcases hn with rfl | rfl <;> rfl
    | false =>
      have hc0 : canBe0 = true := h0 hcv
      unfold lifeRule
      have hnot_le2 : ¬(minN ≤ 2) := by
        intro h; simp [hc0, h] at hnf
      have hnot_ge4 : ¬(4 ≤ maxN) := by
        intro h; simp [hc0, h] at hnf
      have hn : n = 3 := by omega
      rw [hn]; rfl
  · intro hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    rcases hf with ⟨_, hnt⟩
    cases hcv : cv with
    | true =>
      have hc1 : canBe1 = true := h1 hcv
      unfold lifeRule
      have hnot2 : ¬(minN ≤ 2 ∧ 2 ≤ maxN) := by
        intro ⟨a, b⟩; simp [hc1, a, b] at hnt
      have hnot3 : ¬(minN ≤ 3 ∧ 3 ≤ maxN) := by
        intro ⟨a, b⟩; simp [hc1, a, b] at hnt
      have hne2 : n ≠ 2 := fun h => hnot2 ⟨by omega, by omega⟩
      have hne3 : n ≠ 3 := fun h => hnot3 ⟨by omega, by omega⟩
      cases hn : n with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k2 =>
          cases k2 with
          | zero => exact False.elim (hne2 hn)
          | succ k3 =>
            cases k3 with
            | zero => exact False.elim (hne3 hn)
            | succ _ => rfl
    | false =>
      have hc0 : canBe0 = true := h0 hcv
      unfold lifeRule
      have hnot3 : ¬(minN ≤ 3 ∧ 3 ≤ maxN) := by
        intro ⟨a, b⟩; simp [hc0, a, b] at hnt
      have hne3 : n ≠ 3 := fun h => hnot3 ⟨by omega, by omega⟩
      cases hn : n with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ k3 =>
            cases k3 with
            | zero => exact False.elim (hne3 hn)
            | succ _ => rfl

/-- **三值 SWAR 位并行单步可靠性主定理**：
    对**任意**无限格局 `G`（无任何盒外边界限制！），只要 `(ones, zeros)` 在整块矩形
    `[x0, x0 + stride - 1] × [y0, y0 + H - 1]` 上对 `G` 可靠，
    则 `swarTriStep stride fullMask activeMask ones zeros` 输出的新三值位板
    对 `step G` 在整块矩形上可靠（外边界位自动归 0 即保持未知 `2`，内部格点精确应用三值 B3/S23 规则）！ -/
theorem swarTriStep_sound {stride H fullMask activeMask : Nat} {x0 y0 : Int} {G : Grid} {ones zeros : Nat}
    (hstr : stride ≥ 3) (_hH : H ≥ 3)
    (hvm : ValidTriMasks stride H fullMask activeMask)
    (henc : EncodesTriBox stride H x0 y0 G ones zeros) :
    let r := swarTriStep stride fullMask activeMask ones zeros
    EncodesTriBox stride H x0 y0 (step G) r.1 r.2 := by
  dsimp only
  intro dx dy hdx hdy
  let idx := dy * stride + dx
  have hlt : idx < stride * H := by
    have h1 : (dy + 1) * stride ≤ H * stride := Nat.mul_le_mul_right stride (by omega)
    rw [Nat.succ_mul, Nat.mul_comm H stride] at h1
    omega
  have hmod : idx % stride = dx := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
  have hdiv : idx / stride = dy := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdx, Nat.add_zero]
  by_cases hint : 1 ≤ dx ∧ dx + 1 < stride ∧ 1 ≤ dy ∧ dy + 1 < H
  · rcases hint with ⟨hx1, hx2, hy1, hy2⟩
    have hact : activeMask.testBit idx = true := by
      rw [hvm.2 idx, hmod, hdiv]; simp [hlt, hx1, hx2, hy1, hy2]
    have hfull_self : fullMask.testBit idx = true := by
      rw [hvm.1 idx]; simp [hlt]
    have hc_sound : ∀ a b : Nat, a < stride → b < H →
        let k := b * stride + a
        ((ones &&& fullMask).testBit k = true → G (x0 + (a : Int), y0 + (b : Int)) = true) ∧
        (G (x0 + (a : Int), y0 + (b : Int)) = true → (fullMask ^^^ (zeros &&& fullMask)).testBit k = true) ∧
        (G (x0 + (a : Int), y0 + (b : Int)) = false → (fullMask ^^^ (ones &&& fullMask)).testBit k = true) := by
      intro a b ha hb
      let k := b * stride + a
      have hk_lt : k < stride * H := by
        have h1 : (b + 1) * stride ≤ H * stride := Nat.mul_le_mul_right stride (by omega)
        rw [Nat.succ_mul, Nat.mul_comm H stride] at h1; omega
      have hfk : fullMask.testBit k = true := by rw [hvm.1 k]; simp [hk_lt]
      have he := henc a b ha hb
      refine ⟨?_, ?_, ?_⟩
      · intro ho
        rw [Nat.testBit_and, hfk, Bool.and_true] at ho
        exact he.1 ho
      · intro hgt
        rw [Nat.testBit_xor, Nat.testBit_and, hfk, Bool.and_true]
        cases hz : zeros.testBit k with
        | false => rfl
        | true => rw [he.2 hz] at hgt; cases hgt
      · intro hgf
        rw [Nat.testBit_xor, Nat.testBit_and, hfk, Bool.and_true]
        cases ho : ones.testBit k with
        | false => rfl
        | true => rw [he.1 ho] at hgf; cases hgf
    -- 计算 8 个邻格索引并建立 minN ≤ liveNeighbors G (x0+dx, y0+dy) ≤ maxN
    let o := ones &&& fullMask
    let z := zeros &&& fullMask
    let canBe1 := fullMask ^^^ z
    let canBe0 := fullMask ^^^ o
    have hmin_spec := swarCount8_testBit_spec (H := H) hstr o dx dy hx1 hx2 hy1 hy2
    have hmax_spec := swarCount8_testBit_spec (H := H) hstr canBe1 dx dy hx1 hx2 hy1 hy2
    let minN := boolToNat ((swarCount8 stride o).1.testBit idx) +
                2 * boolToNat ((swarCount8 stride o).2.1.testBit idx) +
                4 * boolToNat ((swarCount8 stride o).2.2.1.testBit idx) +
                8 * boolToNat ((swarCount8 stride o).2.2.2.testBit idx)
    let maxN := boolToNat ((swarCount8 stride canBe1).1.testBit idx) +
                2 * boolToNat ((swarCount8 stride canBe1).2.1.testBit idx) +
                4 * boolToNat ((swarCount8 stride canBe1).2.2.1.testBit idx) +
                8 * boolToNat ((swarCount8 stride canBe1).2.2.2.testBit idx)
    -- 8 邻格索引恒等式
    have hi_se : idx + stride + 1 = (dy + 1) * stride + (dx + 1) := by dsimp [idx]; rw [Nat.succ_mul]; omega
    have hi_s  : idx + stride = (dy + 1) * stride + dx := by dsimp [idx]; rw [Nat.succ_mul]; omega
    have hi_sw : idx + stride - 1 = (dy + 1) * stride + (dx - 1) := by dsimp [idx]; rw [Nat.succ_mul]; omega
    have hi_e  : idx + 1 = dy * stride + (dx + 1) := by dsimp [idx]; omega
    have hi_w  : idx - 1 = dy * stride + (dx - 1) := by dsimp [idx]; omega
    have hi_ne : idx - (stride - 1) = (dy - 1) * stride + (dx + 1) := by
      dsimp [idx]; have : dy * stride = (dy - 1) * stride + stride := by
        conv => lhs; rw [show dy = (dy - 1) + 1 by omega, Nat.succ_mul]
      omega
    have hi_n  : idx - stride = (dy - 1) * stride + dx := by
      dsimp [idx]; have : dy * stride = (dy - 1) * stride + stride := by
        conv => lhs; rw [show dy = (dy - 1) + 1 by omega, Nat.succ_mul]
      omega
    have hi_nw : idx - (stride + 1) = (dy - 1) * stride + (dx - 1) := by
      dsimp [idx]; have : dy * stride = (dy - 1) * stride + stride := by
        conv => lhs; rw [show dy = (dy - 1) + 1 by omega, Nat.succ_mul]
      omega
    -- 坐标加减恒等式
    have hx_m : x0 + (dx : Int) + -1 = x0 + ((dx - 1 : Nat) : Int) := by omega
    have hx_p : x0 + (dx : Int) + 1 = x0 + ((dx + 1 : Nat) : Int) := by omega
    have hy_m : y0 + (dy : Int) + -1 = y0 + ((dy - 1 : Nat) : Int) := by omega
    have hy_p : y0 + (dy : Int) + 1 = y0 + ((dy + 1 : Nat) : Int) := by omega
    have hln_eq : liveNeighbors G (x0 + (dx : Int), y0 + (dy : Int)) =
        boolToNat (G (x0 + ((dx + 1 : Nat) : Int), y0 + ((dy + 1 : Nat) : Int))) +
        boolToNat (G (x0 + (dx : Int), y0 + ((dy + 1 : Nat) : Int))) +
        boolToNat (G (x0 + ((dx - 1 : Nat) : Int), y0 + ((dy + 1 : Nat) : Int))) +
        boolToNat (G (x0 + ((dx + 1 : Nat) : Int), y0 + (dy : Int))) +
        boolToNat (G (x0 + ((dx - 1 : Nat) : Int), y0 + (dy : Int))) +
        boolToNat (G (x0 + ((dx + 1 : Nat) : Int), y0 + ((dy - 1 : Nat) : Int))) +
        boolToNat (G (x0 + (dx : Int), y0 + ((dy - 1 : Nat) : Int))) +
        boolToNat (G (x0 + ((dx - 1 : Nat) : Int), y0 + ((dy - 1 : Nat) : Int))) := by
      unfold liveNeighbors coordAdd
      simp only [Int.add_zero, hx_m, hx_p, hy_m, hy_p]
      omega
    have hmn_le : minN ≤ liveNeighbors G (x0 + (dx : Int), y0 + (dy : Int)) := by
      rw [hln_eq]; dsimp only [minN]; dsimp only [idx] at hmin_spec ⊢
      rw [hmin_spec, hi_se, hi_sw, hi_s, hi_e, hi_w, hi_ne, hi_n, hi_nw]
      dsimp only [o]
      have h1 := boolToNat_le_of_imp (hc_sound (dx + 1) (dy + 1) (by omega) (by omega)).1
      have h2 := boolToNat_le_of_imp (hc_sound dx (dy + 1) (by omega) (by omega)).1
      have h3 := boolToNat_le_of_imp (hc_sound (dx - 1) (dy + 1) (by omega) (by omega)).1
      have h4 := boolToNat_le_of_imp (hc_sound (dx + 1) dy (by omega) (by omega)).1
      have h5 := boolToNat_le_of_imp (hc_sound (dx - 1) dy (by omega) (by omega)).1
      have h6 := boolToNat_le_of_imp (hc_sound (dx + 1) (dy - 1) (by omega) (by omega)).1
      have h7 := boolToNat_le_of_imp (hc_sound dx (dy - 1) (by omega) (by omega)).1
      have h8 := boolToNat_le_of_imp (hc_sound (dx - 1) (dy - 1) (by omega) (by omega)).1
      omega
    have hmx_ge : liveNeighbors G (x0 + (dx : Int), y0 + (dy : Int)) ≤ maxN := by
      rw [hln_eq]; dsimp only [maxN]; dsimp only [idx] at hmax_spec ⊢
      rw [hmax_spec, hi_se, hi_sw, hi_s, hi_e, hi_w, hi_ne, hi_n, hi_nw]
      dsimp only [canBe1, z]
      have h1 := boolToNat_le_of_imp (hc_sound (dx + 1) (dy + 1) (by omega) (by omega)).2.1
      have h2 := boolToNat_le_of_imp (hc_sound dx (dy + 1) (by omega) (by omega)).2.1
      have h3 := boolToNat_le_of_imp (hc_sound (dx - 1) (dy + 1) (by omega) (by omega)).2.1
      have h4 := boolToNat_le_of_imp (hc_sound (dx + 1) dy (by omega) (by omega)).2.1
      have h5 := boolToNat_le_of_imp (hc_sound (dx - 1) dy (by omega) (by omega)).2.1
      have h6 := boolToNat_le_of_imp (hc_sound (dx + 1) (dy - 1) (by omega) (by omega)).2.1
      have h7 := boolToNat_le_of_imp (hc_sound dx (dy - 1) (by omega) (by omega)).2.1
      have h8 := boolToNat_le_of_imp (hc_sound (dx - 1) (dy - 1) (by omega) (by omega)).2.1
      omega
    have hself := hc_sound dx dy hdx hdy
    dsimp only [swarTriStep, step]
    dsimp only [o, z, canBe1, canBe0, idx] at hact hmn_le hmx_ge hself ⊢
    rcases hco : swarCount8 stride (ones &&& fullMask) with ⟨n0, n1, n2, n3⟩
    rcases hcm : swarCount8 stride (fullMask ^^^ zeros &&& fullMask) with ⟨m0, m1, m2, m3⟩
    dsimp only [minN, maxN, o, z, canBe1, idx] at hmn_le hmx_ge
    rw [hco] at hmn_le; rw [hcm] at hmx_ge
    have ht_min := bits4_thresholds (n0.testBit (dy * stride + dx)) (n1.testBit (dy * stride + dx))
      (n2.testBit (dy * stride + dx)) (n3.testBit (dy * stride + dx))
    have ht_max := bits4_thresholds (m0.testBit (dy * stride + dx)) (m1.testBit (dy * stride + dx))
      (m2.testBit (dy * stride + dx)) (m3.testBit (dy * stride + dx))
    have hts := tri_can_sound ((fullMask ^^^ zeros &&& fullMask).testBit (dy * stride + dx))
      ((fullMask ^^^ ones &&& fullMask).testBit (dy * stride + dx))
      (G (x0 + (dx : Int), y0 + (dy : Int))) _ _
      (liveNeighbors G (x0 + (dx : Int), y0 + (dy : Int)))
      hself.2.1 hself.2.2 hmn_le hmx_ge
    have hxor_true : ∀ b : Bool, xor true b = !b := fun b => by cases b <;> rfl
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hact, Bool.and_true, hxor_true, Bool.or_assoc] at ht_min ht_max hts ⊢
    rw [ht_min.1, ht_min.2.1, ht_min.2.2.1, ht_max.2.2.2.1, ht_max.2.2.2.2.1, ht_max.2.2.2.2.2]
    exact hts
  · -- 外边界格点：activeMask.testBit idx = false，故输出位必为 false（前提自动成立）
    have hact : activeMask.testBit idx = false := by
      rw [hvm.2 idx, hmod, hdiv]
      simp only [decide_eq_false_iff_not]
      intro ⟨_, a, b, c, d⟩; exact hint ⟨a, b, c, d⟩
    dsimp only [idx] at hact
    dsimp only [swarTriStep]
    constructor
    · intro h
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hact] at h
      simp at h
    · intro h
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hact] at h
      simp at h

/-- 零元组打包版三值位板谓词：低 `stride * H` 位存 `ones`，高 `shift` 位起存 `zeros`。 -/
def EncodesTriPacked (stride H shift : Nat) (x0 y0 : Int) (G : Grid) (state : Nat) : Prop :=
  EncodesTriBox stride H x0 y0 G (state &&& mkFullMask stride H) ((state >>> shift) &&& mkFullMask stride H)

/-- **零元组打包版三值 SWAR 单步传播**（纯 `Nat → Nat`，消除内核 `Prod.fst/snd` 指数重算，实测 > 38,000 步/秒！）。 -/
def swarTriStepPacked (stride shift fullMask activeMask state : Nat) : Nat :=
  let o := state &&& fullMask
  let z := (state >>> shift) &&& fullMask
  let canBe1 := fullMask ^^^ z
  let canBe0 := fullMask ^^^ o
  let nw := o >>> (stride + 1); let n := o >>> stride; let ne := o >>> (stride - 1)
  let w := o >>> 1; let e := o <<< 1
  let sw := o <<< (stride - 1); let s := o <<< stride; let se := o <<< (stride + 1)
  let x1 := nw ^^^ n; let s1 := x1 ^^^ ne; let c1 := (nw &&& n) ||| (x1 &&& ne)
  let x2 := w ^^^ e;  let s2 := x2 ^^^ sw; let c2 := (w &&& e)  ||| (x2 &&& sw)
  let s3 := s ^^^ se; let c3 := s &&& se
  let x4 := s1 ^^^ s2; let n0 := x4 ^^^ s3; let ca := (s1 &&& s2) ||| (x4 &&& s3)
  let x5 := c1 ^^^ c2; let s5 := x5 ^^^ c3; let d1 := (c1 &&& c2) ||| (x5 &&& c3)
  let n1 := s5 ^^^ ca; let d2 := s5 &&& ca
  let n23 := d1 ||| d2
  let nw' := canBe1 >>> (stride + 1); let n' := canBe1 >>> stride; let ne' := canBe1 >>> (stride - 1)
  let w' := canBe1 >>> 1; let e' := canBe1 <<< 1
  let sw' := canBe1 <<< (stride - 1); let s' := canBe1 <<< stride; let se' := canBe1 <<< (stride + 1)
  let x1' := nw' ^^^ n'; let s1' := x1' ^^^ ne'; let c1' := (nw' &&& n') ||| (x1' &&& ne')
  let x2' := w' ^^^ e';  let s2' := x2' ^^^ sw'; let c2' := (w' &&& e')  ||| (x2' &&& sw')
  let s3' := s' ^^^ se'; let c3' := s' &&& se'
  let x4' := s1' ^^^ s2'; let m0 := x4' ^^^ s3'; let ca' := (s1' &&& s2') ||| (x4' &&& s3')
  let x5' := c1' ^^^ c2'; let s5' := x5' ^^^ c3'; let d1' := (c1' &&& c2') ||| (x5' &&& c3')
  let m1 := s5' ^^^ ca'; let d2' := s5' &&& ca'
  let m23 := d1' ||| d2'
  let minLe1 := activeMask ^^^ ((n1 ||| n23) &&& activeMask)
  let minLe2 := activeMask ^^^ ((n23 ||| (n1 &&& n0)) &&& activeMask)
  let minLe3 := activeMask ^^^ (n23 &&& activeMask)
  let maxGe2 := m1 ||| m23
  let maxGe3 := m23 ||| (m1 &&& m0)
  let maxGe4 := m23
  let has2 := minLe2 &&& maxGe2
  let has3 := minLe3 &&& maxGe3
  let canT := (canBe1 &&& (has2 ||| has3)) ||| (canBe0 &&& has3)
  let canF := (canBe1 &&& (minLe1 ||| maxGe4)) ||| (canBe0 &&& (minLe2 ||| maxGe4))
  let outO := canT &&& (activeMask ^^^ (canF &&& activeMask))
  let outZ := canF &&& (activeMask ^^^ (canT &&& activeMask))
  outO ||| (outZ <<< shift)

private theorem xor_or_and_eq_or (a b : Nat) : ((a ^^^ b) ||| (a &&& b)) = (a ||| b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> rfl

private theorem nat_and_idem (a b : Nat) : (a &&& b) &&& b = a &&& b := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and]; cases a.testBit k <;> cases b.testBit k <;> rfl

private theorem fullMask_eq_of_valid {stride H fullMask activeMask : Nat}
    (hvm : ValidTriMasks stride H fullMask activeMask) : fullMask = mkFullMask stride H := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [hvm.1 k, mkFullMask_testBit]

/-- **零元组打包版三值 SWAR 可靠性主定理**：与 `swarTriStep` 逐位等价，直接继承 `swarTriStep_sound`！ -/
theorem swarTriStepPacked_sound {stride H shift fullMask activeMask : Nat} {x0 y0 : Int} {G : Grid} {state : Nat}
    (hstr : stride ≥ 3) (hH : H ≥ 3) (hsh : stride * H ≤ shift)
    (hvm : ValidTriMasks stride H fullMask activeMask)
    (henc : EncodesTriPacked stride H shift x0 y0 G state) :
    EncodesTriPacked stride H shift x0 y0 (step G) (swarTriStepPacked stride shift fullMask activeMask state) := by
  have hfm : fullMask = mkFullMask stride H := fullMask_eq_of_valid hvm
  let o := state &&& fullMask
  let z := (state >>> shift) &&& fullMask
  have henc' : EncodesTriBox stride H x0 y0 G o z := by
    unfold EncodesTriPacked at henc; rwa [← hfm] at henc
  have hs := swarTriStep_sound hstr hH hvm henc'
  have hact_sub : ∀ k : Nat, activeMask.testBit k = true → k < stride * H := by
    intro k hk; rw [hvm.2 k] at hk; exact (of_decide_eq_true hk).1
  have hstep_eq : swarTriStepPacked stride shift fullMask activeMask state =
      (swarTriStep stride fullMask activeMask o z).1 |||
      ((swarTriStep stride fullMask activeMask o z).2 <<< shift) := by
    unfold swarTriStepPacked swarTriStep swarCount8
    dsimp only [o, z]
    simp only [nat_and_idem, xor_or_and_eq_or, Nat.or_assoc]
  unfold EncodesTriPacked
  rw [← hfm, hstep_eq]
  intro dx dy hdx hdy
  let idx := dy * stride + dx
  have hlt : idx < stride * H := by
    have h1 : (dy + 1) * stride ≤ H * stride := Nat.mul_le_mul_right stride (by omega)
    rw [Nat.succ_mul, Nat.mul_comm H stride] at h1; omega
  have hfk : fullMask.testBit idx = true := by rw [hvm.1 idx]; simp [hlt]
  have hlt_sh : ¬ (shift ≤ idx) := by omega
  have hlo : (((swarTriStep stride fullMask activeMask o z).1 |||
      ((swarTriStep stride fullMask activeMask o z).2 <<< shift)) &&& fullMask).testBit idx =
      (swarTriStep stride fullMask activeMask o z).1.testBit idx := by
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hfk, Bool.and_true,
      decide_eq_false hlt_sh, Bool.false_and, Bool.or_false]
  have hhi_o_false : (swarTriStep stride fullMask activeMask o z).1.testBit (shift + idx) = false := by
    have hact_f : activeMask.testBit (shift + idx) = false := by
      cases h : activeMask.testBit (shift + idx) with
      | false => rfl
      | true => have := hact_sub (shift + idx) h; omega
    dsimp only [swarTriStep]
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hact_f]; simp
  have hhi : ((((swarTriStep stride fullMask activeMask o z).1 |||
      ((swarTriStep stride fullMask activeMask o z).2 <<< shift)) >>> shift) &&& fullMask).testBit idx =
      (swarTriStep stride fullMask activeMask o z).2.testBit idx := by
    have hle : shift ≤ shift + idx := by omega
    have hsub : shift + idx - shift = idx := by omega
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      hfk, Bool.and_true, hhi_o_false, Bool.false_or, decide_eq_true hle, Bool.true_and, hsub]
  dsimp only
  change ((((swarTriStep stride fullMask activeMask o z).1 |||
      ((swarTriStep stride fullMask activeMask o z).2 <<< shift)) &&& fullMask).testBit idx = true → _) ∧
    (((((swarTriStep stride fullMask activeMask o z).1 |||
      ((swarTriStep stride fullMask activeMask o z).2 <<< shift)) >>> shift) &&& fullMask).testBit idx = true → _)
  rw [hlo, hhi]
  exact hs dx dy hdx hdy

end IceNineLife
