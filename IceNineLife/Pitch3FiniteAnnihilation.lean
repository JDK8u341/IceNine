/-
  Pitch3FiniteAnnihilation.lean

  方向 D 核心突破：高密度 `15×15`（`[-7, 7]²`）25 方块 Pitch-3 阵列的
  双滑翔机（仅 10 个外部活细胞）49 步真有限支撑全平面湮灭的纯 Lean 4 内核证书
  （纯 Lean 4 核心库、零占位、零反射求值、零自定义公理）：

  采用无乘幂流式位板校验引擎（仅使用 Lean 内核原生 `Nat` 整除与取模），
  逐帧严格核验 `t = 0..49` 共 50 帧 `28×30` 紧致位板与标准 `GameOfLife.step` 的全平面等价性：
  - 初始帧 `t = 0` 在 `[-7, 7]²` 内严格匹配 5×5 = 25 个 Pitch-3 `2×2` 方块（100 活细胞），
    外部仅在 `[-7, 7]²` 外放置 10 个活细胞（2 架标准 5 细胞滑翔机推进后的相干态），
    总支撑严格落入 `InBox 15`；
  - 演化至第 `49` 步严格归零为全平面真空 `fun _ => false`；
  - 直接推论：`15×15` 25 方块 Pitch-3 阵列全点任意晚可重燃，绝非超稳定构型、永久死核或黑洞模式！
-/

import IceNineLife.GameOfLife
import IceNineLife.Pitch4LatticeAnnihilation
import IceNineLife.SharpObstructions

namespace IceNineLife

/-- `15×15`（`[-7, 7]²`）内 5×5 = 25 个 Pitch-3 `2×2` 方块阵列格局。 -/
def pitch3Array15x15 : Grid :=
  fun p => decide (
    ((-7 ≤ p.1 ∧ p.1 ≤ -6) ∨ (-4 ≤ p.1 ∧ p.1 ≤ -3) ∨ (-1 ≤ p.1 ∧ p.1 ≤ 0) ∨
     (2 ≤ p.1 ∧ p.1 ≤ 3) ∨ (5 ≤ p.1 ∧ p.1 ≤ 6)) ∧
    ((-7 ≤ p.2 ∧ p.2 ≤ -6) ∨ (-4 ≤ p.2 ∧ p.2 ≤ -3) ∨ (-1 ≤ p.2 ∧ p.2 ≤ 0) ∨
     (2 ≤ p.2 ∧ p.2 ≤ 3) ∨ (5 ≤ p.2 ∧ p.2 ≤ 6)))

/-- 位板读取：第 `j = y + 17` 行的第 `i = x + 14` 位。 -/
def bitAt (r : Nat) (i : Nat) : Bool :=
  (r / 2 ^ i) % 2 == 1

def boardRow : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => boardRow as n

def boardGrid (B : List Nat) : Grid :=
  fun p =>
    if -14 ≤ p.1 ∧ p.1 ≤ 13 ∧ -17 ≤ p.2 ∧ p.2 ≤ 12 then
      bitAt (boardRow B (p.2 + 17).toNat) (p.1 + 14).toNat
    else false

private def pop3 (v : Nat) : Nat :=
  (v % 2) + ((v / 2) % 2) + ((v / 4) % 2)

private def pop3NoMid (v : Nat) : Nat :=
  (v % 2) + ((v / 4) % 2)

/-- 流式行校验器：逐位右移校验连续 `cols` 列的 B3/S23 一步演化。 -/
def checkRowCols : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | k + 1, rm, r0, rp, rn =>
      let live : Bool := ((r0 / 2) % 2) == 1
      let nbrs : Nat := pop3 (rm % 8) + pop3NoMid (r0 % 8) + pop3 (rp % 8)
      (lifeRule live nbrs == (rn % 2 == 1)) &&
      checkRowCols k (rm / 2) (r0 / 2) (rp / 2) (rn / 2)

private theorem bitAt_div2 (r k : Nat) : bitAt (r / 2) k = bitAt r (k + 1) := by
  simp only [bitAt, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem boolToNat_bitAt (r i : Nat) : boolToNat (bitAt r i) = (r / 2 ^ i) % 2 := by
  unfold bitAt
  have h : (r / 2 ^ i) % 2 = 0 ∨ (r / 2 ^ i) % 2 = 1 := by omega
  rcases h with h0 | h0 <;> simp [h0, boolToNat]

private theorem checkRowCols_sound :
    ∀ (cols rm r0 rp rn : Nat), checkRowCols cols rm r0 rp rn = true →
      ∀ k : Nat, k < cols →
        lifeRule (bitAt r0 (k + 1))
          (boolToNat (bitAt rm k) + boolToNat (bitAt rm (k + 1)) + boolToNat (bitAt rm (k + 2)) +
           boolToNat (bitAt r0 k) + boolToNat (bitAt r0 (k + 2)) +
           boolToNat (bitAt rp k) + boolToNat (bitAt rp (k + 1)) + boolToNat (bitAt rp (k + 2))) =
        bitAt rn k
  | 0, _, _, _, _, _, k, hk => by omega
  | cols + 1, rm, r0, rp, rn, h, k, hk => by
    simp only [checkRowCols, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have h0 := eq_of_beq h.1
      simp only [boolToNat_bitAt]
      simp only [bitAt, Nat.zero_add, Nat.pow_zero, Nat.div_one, Nat.pow_one,
        show (2 : Nat) ^ 2 = 4 by decide, pop3, pop3NoMid] at h0 ⊢
      have ha : rm % 8 % 2 = rm % 2 := by omega
      have hb : rm % 8 / 2 % 2 = rm / 2 % 2 := by omega
      have hc : rm % 8 / 4 % 2 = rm / 4 % 2 := by omega
      have hd : r0 % 8 % 2 = r0 % 2 := by omega
      have he : r0 % 8 / 4 % 2 = r0 / 4 % 2 := by omega
      have hf : rp % 8 % 2 = rp % 2 := by omega
      have hg : rp % 8 / 2 % 2 = rp / 2 % 2 := by omega
      have hh : rp % 8 / 4 % 2 = rp / 4 % 2 := by omega
      rw [ha, hb, hc, hd, he, hf, hg, hh] at h0
      have hsum : rm % 2 + rm / 2 % 2 + rm / 4 % 2 + r0 % 2 + r0 / 4 % 2 +
          rp % 2 + rp / 2 % 2 + rp / 4 % 2 =
          rm % 2 + rm / 2 % 2 + rm / 4 % 2 + (r0 % 2 + r0 / 4 % 2) +
          (rp % 2 + rp / 2 % 2 + rp / 4 % 2) := by omega
      rw [hsum]; exact h0
    | succ m =>
      have ih := checkRowCols_sound cols (rm / 2) (r0 / 2) (rp / 2) (rn / 2) h.2 m (by omega)
      simpa only [bitAt_div2] using ih

/-- 校验单帧位板满足严格内框支撑（行 `0,1,28,29` 全零，每行低 2 位及 `≥ 26` 位全零）。 -/
def checkBoardPad (B : List Nat) : Bool :=
  B.length == 30 &&
  boardRow B 0 == 0 && boardRow B 1 == 0 &&
  boardRow B 28 == 0 && boardRow B 29 == 0 &&
  B.all (fun r => (r % 4 == 0) && (r / 67108864 == 0))

def checkBoardStepRows : List Nat → List Nat → Bool
  | rm :: r0 :: rp :: rest, rn :: nrest =>
      checkRowCols 26 rm r0 rp (rn / 2) && checkBoardStepRows (r0 :: rp :: rest) nrest
  | [_, _], [] => true
  | _, _ => false

def checkBoardStep (B Bn : List Nat) : Bool :=
  checkBoardPad B && checkBoardPad Bn && checkBoardStepRows B ((Bn.drop 1).take 28)

private theorem boardRow_oob : ∀ (B : List Nat) (j : Nat), B.length ≤ j → boardRow B j = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: as, j + 1, h => boardRow_oob as j (by simp at h; omega)

private theorem boardRow_mem_of_lt : ∀ (B : List Nat) (j : Nat), j < B.length → boardRow B j ∈ B
  | [], _, h => by simp at h
  | a :: _, 0, _ => List.mem_cons_self
  | a :: as, j + 1, h => List.mem_cons_of_mem a (boardRow_mem_of_lt as j (by simp at h; omega))

private theorem boardRow_pad_zero {B : List Nat} (hpad : checkBoardPad B = true) (j : Nat) :
    (j ≤ 1 ∨ j ≥ 28) → boardRow B j = 0 := by
  simp only [checkBoardPad, Bool.and_eq_true, beq_iff_eq] at hpad
  rcases hpad with ⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h28⟩, h29⟩, _⟩
  intro hj
  rcases hj with hlo | hhi
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · by_cases he28 : j = 28
    · rw [he28]; exact h28
    · by_cases he29 : j = 29
      · rw [he29]; exact h29
      · exact boardRow_oob B j (by omega)

private theorem boardRow_mem_pad {B : List Nat} (hpad : checkBoardPad B = true) (j : Nat) :
    boardRow B j % 4 = 0 ∧ boardRow B j / 67108864 = 0 := by
  simp only [checkBoardPad, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpad
  rcases hpad with ⟨_, hall⟩
  by_cases hj : j < B.length
  · exact hall (boardRow B j) (boardRow_mem_of_lt B j hj)
  · rw [boardRow_oob B j (by omega)]; exact ⟨rfl, rfl⟩

private theorem bitAt_pad_false {r : Nat} (hlo : r % 4 = 0) (hhi : r / 67108864 = 0) (i : Nat)
    (hi : i ≤ 1 ∨ i ≥ 26) : bitAt r i = false := by
  unfold bitAt
  rcases hi with h1 | h2
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp <;> omega
  · have hpow : 67108864 ≤ 2 ^ i := by
      have h26 : 2 ^ 26 = 67108864 := by decide
      rw [← h26]; exact Nat.pow_le_pow_right (by omega) h2
    have hlt : r < 2 ^ i := by omega
    rw [Nat.div_eq_of_lt hlt]; rfl

private theorem boardGrid_outside_active {B : List Nat} (hpad : checkBoardPad B = true) (p : Coord)
    (hout : p.1 < -12 ∨ p.1 > 11 ∨ p.2 < -15 ∨ p.2 > 10) : boardGrid B p = false := by
  unfold boardGrid
  split
  · rename_i hin
    by_cases hy : p.2 < -15 ∨ p.2 > 10
    · rw [boardRow_pad_zero hpad (p.2 + 17).toNat (by omega)]; unfold bitAt; simp
    · have hrow := boardRow_mem_pad hpad (p.2 + 17).toNat
      exact bitAt_pad_false hrow.1 hrow.2 (p.1 + 14).toNat (by omega)
  · rfl

private theorem checkBoardStepRows_get :
    ∀ (L N : List Nat), checkBoardStepRows L N = true →
      ∀ j : Nat, j < N.length →
        checkRowCols 26 (boardRow L j) (boardRow L (j + 1)) (boardRow L (j + 2)) ((boardRow N j) / 2) = true
  | [], [], _, j, hj => by simp at hj
  | [_], [], _, j, hj => by simp at hj
  | [_, _], [], _, j, hj => by simp at hj
  | rm :: r0 :: rp :: rest, rn :: nrest, h, j, hj => by
    simp only [checkBoardStepRows, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ m => exact checkBoardStepRows_get (r0 :: rp :: rest) nrest h.2 m (by simp at hj; omega)
  | [], _ :: _, h, _, _ => by cases h
  | [_], _ :: _, h, _, _ => by cases h
  | [_, _], _ :: _, h, _, _ => by cases h
  | _ :: _ :: _ :: _, [], h, _, _ => by cases h

private theorem boardRow_take (L : List Nat) (n j : Nat) (hj : j < n) :
    boardRow (L.take n) j = boardRow L j := by
  induction L generalizing n j with
  | nil => simp [boardRow]
  | cons a as ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases j with
      | zero => rfl
      | succ j' => exact ih n' j' (by omega)

private theorem boardRow_drop (L : List Nat) (k j : Nat) :
    boardRow (L.drop k) j = boardRow L (j + k) := by
  induction k generalizing L with
  | zero => simp
  | succ k' ih =>
    cases L with
    | nil => simp [boardRow]
    | cons a as =>
      simp only [List.drop_succ_cons, ih]
      have : j + (k' + 1) = (j + k') + 1 := by omega
      rw [this]; rfl

private theorem step_boardGrid {B Bn : List Nat} (h : checkBoardStep B Bn = true) :
    step (boardGrid B) = boardGrid Bn := by
  simp only [checkBoardStep, Bool.and_eq_true] at h
  rcases h with ⟨⟨hpadB, hpadBn⟩, hrows⟩
  have hlenBn : Bn.length = 30 := by
    simp only [checkBoardPad, Bool.and_eq_true, beq_iff_eq] at hpadBn; exact hpadBn.1.1.1.1.1
  funext ⟨x, y⟩
  by_cases hin : -13 ≤ x ∧ x ≤ 12 ∧ -16 ≤ y ∧ y ≤ 11
  · let j : Nat := (y + 16).toNat
    let k : Nat := (x + 13).toNat
    have hj : j < ((Bn.drop 1).take 28).length := by
      simp [List.length_take, hlenBn]; omega
    have hrow := checkBoardStepRows_get B ((Bn.drop 1).take 28) hrows j hj
    have hgetN : boardRow ((Bn.drop 1).take 28) j = boardRow Bn (j + 1) := by
      rw [boardRow_take (Bn.drop 1) 28 j (by omega), boardRow_drop Bn 1 j]
    rw [hgetN] at hrow
    have hcol := checkRowCols_sound 26 (boardRow B j) (boardRow B (j + 1)) (boardRow B (j + 2))
      (boardRow Bn (j + 1) / 2) hrow k (by omega)
    rw [bitAt_div2] at hcol
    have hbg : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        boardGrid B (x + dx, y + dy) = bitAt (boardRow B (y + dy + 17).toNat) (x + dx + 14).toNat := by
      intro dx dy _ _ _ _
      have hcond : -14 ≤ x + dx ∧ x + dx ≤ 13 ∧ -17 ≤ y + dy ∧ y + dy ≤ 12 := by omega
      unfold boardGrid; simp only [hcond, and_self, ↓reduceIte]
    have hbg_n : boardGrid Bn (x, y) = bitAt (boardRow Bn (j + 1)) (k + 1) := by
      have hcond : -14 ≤ x ∧ x ≤ 13 ∧ -17 ≤ y ∧ y ≤ 12 := by omega
      unfold boardGrid; simp only [hcond, and_self, ↓reduceIte]
      have h1 : (y + 17).toNat = j + 1 := by omega
      have h2 : (x + 14).toNat = k + 1 := by omega
      rw [h1, h2]
    have hbg_0 : boardGrid B (x, y) = bitAt (boardRow B (j + 1)) (k + 1) := by
      have hcond : -14 ≤ x ∧ x ≤ 13 ∧ -17 ≤ y ∧ y ≤ 12 := by omega
      unfold boardGrid; simp only [hcond, and_self, ↓reduceIte]
      have h1 : (y + 17).toNat = j + 1 := by omega
      have h2 : (x + 14).toNat = k + 1 := by omega
      rw [h1, h2]
    rw [hbg_n, ← hcol]
    unfold step liveNeighbors
    simp only [coordAdd, hbg_0,
      hbg (-1) (-1) (by omega) (by omega) (by omega) (by omega),
      hbg (-1) 0 (by omega) (by omega) (by omega) (by omega),
      hbg (-1) 1 (by omega) (by omega) (by omega) (by omega),
      hbg 0 (-1) (by omega) (by omega) (by omega) (by omega),
      hbg 0 1 (by omega) (by omega) (by omega) (by omega),
      hbg 1 (-1) (by omega) (by omega) (by omega) (by omega),
      hbg 1 0 (by omega) (by omega) (by omega) (by omega),
      hbg 1 1 (by omega) (by omega) (by omega) (by omega),
      show (x + -1 + 14).toNat = k by omega,
      show (x + 0 + 14).toNat = k + 1 by omega,
      show (x + 1 + 14).toNat = k + 2 by omega,
      show (y + -1 + 17).toNat = j by omega,
      show (y + 0 + 17).toNat = j + 1 by omega,
      show (y + 1 + 17).toNat = j + 2 by omega]
    congr 1; omega
  · rw [step_uniform_neighborhood (boardGrid B) (x, y) false (fun dx dy _ _ _ _ =>
      boardGrid_outside_active hpadB (coordAdd (x, y) (dx, dy)) (by dsimp only [coordAdd]; omega))]
    exact (boardGrid_outside_active hpadBn (x, y) (by omega)).symm

/-- 50 帧精确位板演化证书（`t = 0..49`，每帧 30 行 × 28 位，第 49 帧全零）。 -/
private def p3Trace : List (List Nat) := [
  [0, 0, 4194304, 3145728, 6291456, 0, 0, 0, 0, 0, 1797512, 1797552, 24, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 2097152, 1048576, 7340032, 0, 0, 0, 0, 0, 1797584, 1797600, 120, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 5242880, 3145728, 2097152, 0, 0, 0, 128, 1797376, 1797384, 16, 1797424, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1048576, 5242880, 3145728, 0, 0, 0, 0, 1797504, 1797120, 56, 1797552, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 2097152, 1572864, 3145728, 0, 0, 0, 0, 1797632, 1797648, 616, 1797544, 1797568, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1048576, 524288, 3670016, 0, 0, 0, 1024, 1796608, 1796400, 232, 1796128, 1797440, 64, 1797504, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2621440, 1572864, 1048576, 0, 0, 1024, 1796608, 1795504, 128, 1797168, 1797344, 320, 1797440, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 524288, 2621440, 1572864, 0, 0, 1024, 1800960, 1800128, 8064, 1797296, 1797776, 256, 1797440, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1048576, 786432, 1572864, 0, 0, 15872, 1785856, 1785920, 32, 1786032, 1796848, 256, 1797376, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 524288, 262144, 1835008, 0, 7168, 15360, 1793024, 1769472, 48, 1794432, 1794192, 2400, 1797376, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1310720, 786432, 526336, 9216, 512, 1803264, 1804288, 32768, 1794544, 1798176, 3936, 1794368, 1797504, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 262144, 1310720, 786432, 1024, 67072, 1737728, 1720320, 224, 1708272, 1793024, 3936, 1794144, 1799040, 0, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 524288, 393216, 786432, 1536, 69120, 1738240, 1638464, 144, 1781904, 1782032, 17120, 1787936, 1790400, 3072, 1797504, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 262144, 131072, 917504, 2560, 67840, 2001408, 1900544, 458976, 1782200, 1822992, 20976, 1785888, 1782976, 17472, 1794432, 1797504, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 655360, 393216, 394240, 989952, 1082368, 1081408, 33184, 1077512, 1726976, 16848, 1792272, 1796320, 23360, 1776960, 1799040, 0, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 131072, 589824, 3584, 592384, 1478144, 114880, 41408, 1629056, 1628672, 214944, 1792272, 1786464, 17152, 1785920, 1816448, 3072, 1797504, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1024, 2560, 987392, 936704, 132672, 12800, 1641024, 1839168, 147584, 1591312, 1787552, 25568, 1721344, 1767296, 0, 1794432, 1797504, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1024, 396800, 596224, 526720, 145408, 6912, 1321984, 1441984, 8192, 1795392, 1853104, 221344, 1645568, 1699584, 135168, 1799040, 1799040, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 3584, 397824, 659840, 271744, 8832, 512, 397184, 397312, 1138752, 1238496, 1050288, 226096, 1835264, 2089472, 131200, 1591936, 1790592, 8448, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1024, 3584, 397824, 669824, 274496, 1664, 128, 397056, 868224, 856160, 3777808, 138240, 1451248, 1052928, 1163520, 140288, 1811648, 1889920, 8448, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 3584, 2560, 402176, 657408, 271808, 448, 2176, 917504, 73920, 82016, 1680928, 2258128, 927456, 3400544, 123392, 1974912, 1226176, 1482432, 549632, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1024, 2560, 6144, 398080, 660480, 262976, 512, 262592, 393408, 360672, 221344, 1253008, 168080, 2624528, 1576992, 2102976, 1967808, 3153920, 1474624, 818048, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1024, 6144, 6912, 407040, 658560, 263936, 576, 393536, 851968, 311584, 294064, 285872, 1446712, 792624, 2626144, 2098848, 790208, 2162880, 3539328, 946560, 12544, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2048, 4608, 768, 401408, 659456, 264576, 394240, 917632, 622720, 317552, 919424, 278656, 131848, 147208, 791296, 786592, 1051168, 2098688, 3219456, 1724928, 283008, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1792, 768, 393216, 659456, 526336, 384, 524288, 639136, 52832, 716704, 525440, 407680, 145536, 667776, 1312320, 1573696, 2098688, 2631168, 4116736, 786688, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 512, 1280, 1280, 393216, 655360, 262144, 0, 33216, 82976, 268336, 372896, 721024, 402880, 213440, 665024, 1312320, 3670400, 2621440, 6843648, 2253056, 131072, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 512, 1280, 0, 393216, 655360, 262144, 128, 32960, 34992, 88112, 899120, 585728, 33280, 90144, 721952, 2360384, 2360192, 787328, 6582784, 7631360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 512, 512, 0, 393216, 655360, 262144, 192, 416, 120976, 214024, 983088, 788480, 69632, 212992, 491616, 1836480, 1442880, 8266880, 4609536, 5787648, 2105344, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 655360, 262144, 448, 33056, 223696, 26664, 622608, 589824, 360448, 262144, 32864, 1049088, 3392, 5317632, 12736000, 6051840, 3153920, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 655360, 262272, 448, 115232, 74192, 139496, 114704, 786432, 884736, 229376, 0, 1760, 2100224, 14692352, 14079488, 14441472, 3158016, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 655360, 262592, 33216, 115232, 205072, 139528, 508016, 802816, 557056, 425984, 65600, 3648, 2104896, 9466368, 18269696, 8832512, 7352320, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 655488, 262464, 115232, 148064, 140048, 8328, 647216, 540704, 770048, 425984, 197632, 4832, 256, 3723520, 25561344, 14061056, 6316032, 2097152, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 655488, 491968, 246688, 157296, 25584, 110888, 41072, 1703984, 671744, 16384, 458816, 960, 1057600, 1835904, 25352448, 17784320, 9454592, 6291456, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 393216, 524736, 16896, 9232, 132096, 66568, 103176, 45128, 1654864, 1572864, 98304, 131392, 131680, 1049664, 1864704, 26267776, 17781248, 16688640, 6291456, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 262272, 262528, 896, 1536, 3584, 232448, 129564, 12472, 1630240, 1638400, 65536, 131296, 608, 1322592, 3198976, 26284032, 16785152, 8447488, 9175040, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 384, 576, 1152, 2048, 65536, 139272, 131108, 67684, 1634400, 1654784, 196672, 160, 784, 3702368, 3200000, 28349952, 16830720, 25194752, 16384, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 384, 576, 1024, 0, 0, 196608, 196732, 126992, 1667168, 2048096, 229440, 480, 1063824, 2674976, 32768, 32577024, 37785856, 25169920, 16384, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 384, 896, 0, 0, 0, 196664, 24632, 4096, 1052752, 1065088, 557056, 70176, 1079824, 1104768, 8514048, 31558144, 33567232, 25174016, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 640, 640, 256, 0, 16, 40, 8232, 4104, 8192, 1572864, 32768, 56320, 16896, 66048, 27273728, 29428480, 33584128, 16789504, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 640, 256, 0, 16, 40, 12, 12304, 0, 0, 51200, 60416, 27136, 768, 16781824, 37767936, 33572352, 22528, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 256, 0, 16, 12, 12, 8, 0, 0, 48128, 2048, 43776, 13056, 0, 50342144, 54016, 11264, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 20, 16, 12, 0, 6144, 7168, 8704, 27392, 30464, 8960, 29440, 17152, 32256, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 20, 8, 0, 5120, 9216, 25344, 2048, 2176, 2176, 21632, 32768, 32512, 15360, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 8, 0, 2048, 31744, 30208, 5376, 7168, 7616, 2048, 33024, 16896, 16384, 6144, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 11264, 16896, 16384, 0, 8448, 640, 7936, 0, 49152, 8192, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 25600, 0, 0, 256, 6272, 3840, 3584, 16384, 16384, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6272, 256, 2304, 1024, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6528, 512, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 256, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def checkTrace : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkBoardStep a b && checkTrace (b :: rest)

/-- 将 49 步拆分为 5 批纯内核校验（每批 10 步），避免单次归纳深度与心跳开销。 -/
private theorem p3Trace_b0 : checkTrace (p3Trace.take 11) = true := by decide
private theorem p3Trace_b1 : checkTrace ((p3Trace.drop 10).take 11) = true := by decide
private theorem p3Trace_b2 : checkTrace ((p3Trace.drop 20).take 11) = true := by decide
private theorem p3Trace_b3 : checkTrace ((p3Trace.drop 30).take 11) = true := by decide
private theorem p3Trace_b4 : checkTrace (p3Trace.drop 40) = true := by decide

private theorem checkTrace_append {L₁ L₂ : List (List Nat)} {m : List Nat}
    (h1 : checkTrace (L₁ ++ [m]) = true) (h2 : checkTrace (m :: L₂) = true) :
    checkTrace (L₁ ++ m :: L₂) = true := by
  induction L₁ with
  | nil => exact h2
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.nil_append, List.cons_append, checkTrace, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b bs =>
      simp only [List.cons_append, checkTrace, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private theorem p3Trace_ok : checkTrace p3Trace = true := by
  have h34 : checkTrace (p3Trace.drop 30) = true := by
    have h := checkTrace_append (L₁ := (p3Trace.drop 30).take 10) (m := p3Trace.getD 40 [])
      (L₂ := p3Trace.drop 41) p3Trace_b3 p3Trace_b4
    exact h
  have h24 : checkTrace (p3Trace.drop 20) = true := by
    exact checkTrace_append (L₁ := (p3Trace.drop 20).take 10) (m := p3Trace.getD 30 [])
      (L₂ := p3Trace.drop 31) p3Trace_b2 h34
  have h14 : checkTrace (p3Trace.drop 10) = true := by
    exact checkTrace_append (L₁ := (p3Trace.drop 10).take 10) (m := p3Trace.getD 20 [])
      (L₂ := p3Trace.drop 21) p3Trace_b1 h24
  exact checkTrace_append (L₁ := p3Trace.take 10) (m := p3Trace.getD 10 [])
    (L₂ := p3Trace.drop 11) p3Trace_b0 h14

private theorem evolve_checkTrace :
    ∀ (L : List (List Nat)) (B₀ : List Nat), checkTrace (B₀ :: L) = true →
      evolve (boardGrid B₀) L.length = boardGrid ((B₀ :: L).getLast (List.cons_ne_nil _ _))
  | [], _, _ => rfl
  | b :: rest, a, h => by
    simp only [checkTrace, Bool.and_eq_true] at h
    have hstep : step (boardGrid a) = boardGrid b := step_boardGrid h.1
    have hsucc : ∀ (g : Grid) (k : Nat), evolve g (k + 1) = evolve (step g) k := by
      intro g k; induction k with
      | zero => rfl
      | succ m ih => change step (evolve g (m + 1)) = step (evolve (step g) m); rw [ih]
    simp only [List.length_cons]
    rw [hsucc, hstep]
    exact evolve_checkTrace rest b h.2

/-- 核验 `t = 0` 帧在 `[-7, 7]²` 上与 `pitch3Array15x15` 逐格严格一致。 -/
private theorem p3Frame0_matches_15x15 :
    ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int).all (fun x =>
      ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int).all (fun y =>
        boardGrid (p3Trace.head!) (x, y) == pitch3Array15x15 (x, y))) = true := by
  decide

private theorem p3Frame0_pad : checkBoardPad (p3Trace.head!) = true := by decide

/-- **主定理（`15×15` 25 方块 Pitch-3 阵列真有限支撑 49 步全平面湮灭证书）**：
    对任何定义域含于 `[-7, 7]²` 且匹配 `15×15` 25 方块 Pitch-3 阵列的有限种子 `seed`，
    均存在支撑严格含于 `InBox 15` 的有限外部扩展格局 `c`（外部仅添 10 活细胞 = 2 滑翔机），
    使得 `evolve c 49` 恒为全平面真空！ -/
theorem pitch3_15x15_finiteSupport_annihilable (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 7 p)
    (hmatch : MatchesSeed seed pitch3Array15x15) :
    ∃ (c : Grid) (R T₀ : Nat),
      MatchesSeed seed c ∧
      (∀ p : Coord, ¬ InBox R p → c p = false) ∧
      (∀ p : Coord, evolve c T₀ p = false) := by
  refine ⟨boardGrid (p3Trace.head!), 15, 49, ?_, ?_, ?_⟩
  · intro p hp
    rcases hdom p hp with ⟨hx1, hx2, hy1, hy2⟩
    have hxm : p.1 ∈ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int) := by
      rcases (show p.1 = -7 ∨ p.1 = -6 ∨ p.1 = -5 ∨ p.1 = -4 ∨ p.1 = -3 ∨ p.1 = -2 ∨
          p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5 ∨
          p.1 = 6 ∨ p.1 = 7 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have hym : p.2 ∈ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int) := by
      rcases (show p.2 = -7 ∨ p.2 = -6 ∨ p.2 = -5 ∨ p.2 = -4 ∨ p.2 = -3 ∨ p.2 = -2 ∨
          p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4 ∨ p.2 = 5 ∨
          p.2 = 6 ∨ p.2 = 7 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp p3Frame0_matches_15x15 p.1 hxm) p.2 hym
    have heq : boardGrid (p3Trace.head!) p = pitch3Array15x15 p := by
      rcases p with ⟨x, y⟩; exact beq_iff_eq.mp h1
    rw [heq]; exact hmatch p hp
  · intro p hout
    apply boardGrid_outside_active p3Frame0_pad p
    exact Classical.byContradiction fun hnot => hout (by dsimp only [InBox]; omega)
  · have hev := evolve_checkTrace p3Trace.tail p3Trace.head! p3Trace_ok
    have hlen : p3Trace.tail.length = 49 := rfl
    have hlast : (p3Trace.head! :: p3Trace.tail).getLast (List.cons_ne_nil _ _) = List.replicate 30 0 := rfl
    rw [hlen, hlast] at hev
    have hrep0 : ∀ (n j : Nat), boardRow (List.replicate n 0) j = 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro j
        cases j with
        | zero => rfl
        | succ k => exact ih k
    intro p
    rw [hev]
    unfold boardGrid; split
    · rw [hrep0 30 (p.2 + 17).toNat]; unfold bitAt; simp
    · rfl

theorem pitch3_15x15_reignitable_at (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 7 p) (hmatch : MatchesSeed seed pitch3Array15x15) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true :=
  finiteSupport_annihilation_reignitable_at seed (pitch3_15x15_finiteSupport_annihilable seed hdom hmatch)

theorem no_pitch3_15x15_superstable (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 7 p) (hmatch : MatchesSeed seed pitch3Array15x15) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (pitch3_15x15_finiteSupport_annihilable seed hdom hmatch)

theorem no_pitch3_15x15_deadCore (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 7 p) (hmatch : MatchesSeed seed pitch3Array15x15) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (pitch3_15x15_finiteSupport_annihilable seed hdom hmatch)

theorem no_pitch3_15x15_blackHole (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 7 p) (hmatch : MatchesSeed seed pitch3Array15x15) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (pitch3_15x15_finiteSupport_annihilable seed hdom hmatch)

end IceNineLife
