/-
  IceNineLife/PolycrystallineDefectEnergyCert.lean

  标准康威生命游戏（B3/S23）4-权分母-2 普遍静物 2 步脆弱度锐下界 `φ₂(S) ≥ 1 · ρ(S)`
  的纯内核查表加速引擎（512-位 B3/S23 步进查找表 + 静物局部合法性查找表 + 扁平 8 阶段剪枝）：
  - 全部定义均为无类型类开销的纯 `Nat` 位运算与扁平顶层函数；
  - 512-位查找表 `pdeLifeTbl9` / `pdeSlTbl9` 的精确语义将在主定理模块中由纯内核 `rfl`
    穷举全部 512 个 `3×3` 掩码一步证毕。
-/

namespace IceNineLife

/-- 强制对单个共享 `Nat` 表达式先归约为具体自然数字面量，避免内核惰性替换重复展开。 -/
def pdeLetS {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem pdeLetS_eq {α : Type} (x : Nat) (f : Nat → α) : pdeLetS x f = f x := by
  cases x <;> rfl

/-- 无类型类单比特提取：`(n >>> i) &&& 1`。 -/
def pdeBitU (n i : Nat) : Nat :=
  Nat.land (Nat.shiftRight n i) 1

/-- 512-位 B3/S23 单格演化查找表：第 `m` 位（`0 ≤ m < 512`）为 `3×3` 掩码 `m` 中心的下一步活死值。 -/
def pdeLifeTbl9 : Nat :=
  0x100010001000101170116000100010117011601170116177e1668000100010117011601170116177e166801170116177e1668177e16687ee86880

/-- 512-位静物局部合法性查找表：第 `m` 位（`0 ≤ m < 512`）为 `valid3x3 m`（中心步进不变）。 -/
def pdeSlTbl9 : Nat :=
  0xffff0001fffe0001fffe0117fee90001fffe0117fee90117fee9177ee9970001fffe0117fee90117fee9177ee9970117fee9177ee997177ee9977ee8977f

/-- 从 25-位 `5×5` 位板 `w` 中提取以三行起始位移 `sh0, sh1, sh2` 为左上角的 9-位 `3×3` 切片。 -/
def pdeSlice3 (w sh0 sh1 sh2 : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftRight w sh0) 7)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight w sh1) 7) 3)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight w sh2) 7) 6))

/-- 单步查找 `5×5` 位板中指定内格的局部静物合法性。 -/
def pdeIsSL (w sh0 sh1 sh2 : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight pdeSlTbl9 (pdeSlice3 w sh0 sh1 sh2)) 1) 1

/-- 单步查找 `5×5` 位板中指定内格的 1 步 B3/S23 演化结果（`0` 或 `1`）。 -/
def pdeStepCell (w sh0 sh1 sh2 : Nat) : Nat :=
  Nat.land (Nat.shiftRight pdeLifeTbl9 (pdeSlice3 w sh0 sh1 sh2)) 1

/-- 计算 `5×5` 位板全部 9 个内格 `[1..3] × [1..3]` 的 1 步演化位板（位置 `{6,7,8,11,12,13,16,17,18}`）。 -/
def pdeStepInner (w : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (pdeStepCell w 0 5 10) 6)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 1 6 11) 7)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 2 7 12) 8)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 5 10 15) 11)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 6 11 16) 12)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 7 12 17) 13)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 10 15 20) 16)
  (Nat.lor (Nat.shiftLeft (pdeStepCell w 11 16 21) 17)
           (Nat.shiftLeft (pdeStepCell w 12 17 22) 18))))))))

def pdeInnerMask5 : Nat := 473536    -- bits 6,7,8,11,12,13,16,17,18
def pdeOuterMask5 : Nat := 33080895  -- (2^25 - 1) - 473536

/-- 中心翻转（位 12）的 2 步脆弱性快速判别：优先单查中心位 12（命中 78.3% 叶节点），否则查全部 9 内格。 -/
def pdeCheckF2Center (w : Nat) : Bool :=
  pdeLetS (Nat.xor w 4096) fun wf =>
  pdeLetS (Nat.lor (Nat.land w pdeOuterMask5) (pdeStepInner wf)) fun q1 =>
  match Nat.beq (pdeStepCell q1 6 11 16) (pdeBitU w 12) with
  | false => true
  | true  => !(Nat.beq (Nat.land (pdeStepInner q1) 473536) (Nat.land w 473536))

/-- 通用邻格翻转 2 步脆弱性充分判别（在安全掩码 `checkMask` 上检验 2 步偏离）。 -/
def pdeCheckF2Mask (w flipBit checkMask : Nat) : Bool :=
  pdeLetS (Nat.xor w (Nat.shiftLeft 1 flipBit)) fun wf =>
  pdeLetS (Nat.lor (Nat.land w pdeOuterMask5) (pdeStepInner wf)) fun q1 =>
  !(Nat.beq (Nat.land (pdeStepInner q1) checkMask) (Nat.land w checkMask))

def pdeCheckF2North (w : Nat) : Bool := pdeCheckF2Mask w 7  473088
def pdeCheckF2South (w : Nat) : Bool := pdeCheckF2Mask w 17 14784
def pdeCheckF2West  (w : Nat) : Bool := pdeCheckF2Mask w 11 405888
def pdeCheckF2East  (w : Nat) : Bool := pdeCheckF2Mask w 13 202944

/-- 惰性短路叶节点检验：`need ≤ b4 + inN + inS + inW + inE`。 -/
def pdeCheckLeafShort (need w : Nat) : Bool :=
  pdeLetS (match pdeCheckF2Center w with | true => 2 | false => 0) fun s0 =>
  match Nat.ble need s0 with
  | true => true
  | false =>
    pdeLetS (s0 + match Nat.beq (pdeBitU w 7) 0 with
      | false => 0
      | true => match pdeCheckF2North w with | true => 1 | false => 0) fun s1 =>
    match Nat.ble need s1 with
    | true => true
    | false =>
      pdeLetS (s1 + match Nat.beq (pdeBitU w 17) 0 with
        | false => 0
        | true => match pdeCheckF2South w with | true => 1 | false => 0) fun s2 =>
      match Nat.ble need s2 with
      | true => true
      | false =>
        pdeLetS (s2 + match Nat.beq (pdeBitU w 11) 0 with
          | false => 0
          | true => match pdeCheckF2West w with | true => 1 | false => 0) fun s3 =>
        match Nat.ble need s3 with
        | true => true
        | false =>
          pdeLetS (s3 + match Nat.beq (pdeBitU w 13) 0 with
            | false => 0
            | true => match pdeCheckF2East w with | true => 1 | false => 0) fun s4 =>
          Nat.ble need s4

def pdeAllNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => match pdeAllNat n f with | false => false | true => f n

def pdeAllRange (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => match pdeAllRange lo n f with | false => false | true => f (lo + n)

theorem pdeAllNat_true (n : Nat) (f : Nat → Bool) (h : pdeAllNat n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [pdeAllNat] at h
    cases hm : pdeAllNat m f with
    | false => rw [hm] at h; cases h
    | true =>
      rw [hm] at h
      intro k hk
      by_cases he : k = m
      · rw [he]; exact h
      · exact ih hm k (by omega)

theorem pdeAllRange_true (lo n : Nat) (f : Nat → Bool) (h : pdeAllRange lo n f = true) :
    ∀ k, lo ≤ k → k < lo + n → f k = true := by
  induction n with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    simp only [pdeAllRange] at h
    cases hm : pdeAllRange lo m f with
    | false => rw [hm] at h; cases h
    | true =>
      rw [hm] at h
      intro k h1 h2
      by_cases he : k = lo + m
      · rw [he]; exact h
      · exact ih hm k h1 (by omega)

/-- 扁平化 8 阶段边界枚举器（完全避免深层嵌套闭包导致的编译期膨胀）。 -/
def pdePhH (need wG h : Nat) : Bool :=
  pdeLetS (Nat.lor wG (Nat.shiftLeft h 24)) fun w =>
  match pdeIsSL w 12 17 22 with | false => true | true => pdeCheckLeafShort need w

def pdePhG (need wF g : Nat) : Bool :=
  pdeLetS (Nat.lor wF (Nat.shiftLeft g 20)) fun wG =>
  match pdeIsSL wG 10 15 20 with | false => true | true => pdeAllNat 2 (pdePhH need wG)

def pdePhF (need wE f : Nat) : Bool :=
  pdeLetS (Nat.lor wE (Nat.lor (Nat.shiftLeft (Nat.land f 1) 21)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight f 1) 1) 22)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight f 2) 1) 23)))) fun wF =>
  match pdeIsSL wF 11 16 21 with | false => true | true => pdeAllNat 2 (pdePhG need wF)

def pdePhE (need wD e : Nat) : Bool :=
  pdeLetS (Nat.lor wD (Nat.shiftLeft e 19)) fun wE =>
  match pdeIsSL wE 7 12 17 with | false => true | true => pdeAllNat 8 (pdePhF need wE)

def pdePhD (need wC d : Nat) : Bool :=
  pdeLetS (Nat.lor wC (Nat.shiftLeft d 15)) fun wD =>
  match pdeIsSL wD 5 10 15 with | false => true | true => pdeAllNat 2 (pdePhE need wD)

def pdePhC (need wB c : Nat) : Bool :=
  pdeLetS (Nat.lor wB (Nat.lor (Nat.shiftLeft (Nat.land c 1) 4)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight c 1) 1) 9)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight c 2) 1) 14)))) fun wC =>
  match pdeIsSL wC 2 7 12 with | false => true | true => pdeAllNat 2 (pdePhD need wC)

def pdePhB (need wA b : Nat) : Bool :=
  pdeLetS (Nat.lor wA (Nat.lor (Nat.land b 1)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight b 1) 1) 5)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight b 2) 1) 10)))) fun wB =>
  match pdeIsSL wB 0 5 10 with | false => true | true => pdeAllNat 8 (pdePhC need wB)

def pdePhA (need w0 a : Nat) : Bool :=
  pdeLetS (Nat.lor w0 (Nat.lor (Nat.shiftLeft (Nat.land a 1) 1)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight a 1) 1) 2)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight a 2) 1) 3)))) fun wA =>
  match pdeIsSL wA 1 6 11 with | false => true | true => pdeAllNat 8 (pdePhB need wA)

def pdeEmbed3in5 (m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (pdeBitU m 0) 6)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 1) 7)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 2) 8)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 3) 11)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 4) 12)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 5) 13)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 6) 16)
  (Nat.lor (Nat.shiftLeft (pdeBitU m 7) 17)
           (Nat.shiftLeft (pdeBitU m 8) 18))))))))

def pdeCheckMaskRange (m need lo cnt : Nat) : Bool :=
  pdeLetS (pdeEmbed3in5 m) fun w0 =>
  pdeAllRange lo cnt (pdePhA need w0)

def pdeCheckMask (m need : Nat) : Bool :=
  pdeLetS (pdeEmbed3in5 m) fun w0 =>
  pdeAllNat 8 (pdePhA need w0)

end IceNineLife
