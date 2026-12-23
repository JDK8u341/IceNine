/-
  IceNineLife/PureKernelLRAT.lean

  标准康威生命游戏（B3/S23）零-Tseitin 纯内核 LRAT（纯 RUP）形式化验证引擎
  （纯 Lean 4 核心库、零占位、纯内核 `rfl` 验证、零自定义公理）：

  本模块构建了一套完全通用的、与具体对称群解耦的纯核心库 LRAT/RUP 验证器：
  1. `LratTrie α`：基于固定深度 `d`（结构递归，无良基递归内核开销）的 `O(log N)` 持久化二进制前缀树；
  2. 单 `Nat` 假文字位掩码 `fMask` + `unitScan` + `rupHints` + 16 位紧致位流解码器 `runPackedLRAT`：
     在纯 Lean 4 内核中直接以 GMP 位运算与 `O(log N)` 树查表执行数千至数万步 RUP 归结与子句删除；
  3. 构造式 B3/S23 素蕴涵子句生成器 `buildB3S23Clause`：
     直接从 5 条基本生命规则（`N_GE4`、`N_LE1`、`C0_N_LE2`、`N_EQ3`、`C1_N_EQ2`）构造核心子句并证明其
     对任意满足真实生命演化的坐标-文字映射自动为真；
  4. 通用主定理 `verifyZeroTseitinLRAT_sound`：
     只要某个 `T` 步自修复问题给出了满足对称性/光锥/修复等价的坐标规范化映射 `normCell`，且
     `verifyZeroTseitinLRAT` 在纯内核归约为 `true`，即无条件推出矛盾（`False`）！
-/

import IceNineLife.GameOfLife

namespace IceNineLife

/-! ### 第一部分：强制严格归约与固定深度二进制前缀树 `LratTrie` -/

/-- 强制对单个共享 `Nat` 表达式先归约为字面量，防止内核惰性替换重复计算。 -/
def lratLetS {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem lratLetS_eq {α : Type} (x : Nat) (f : Nat → α) : lratLetS x f = f x := by
  cases x <;> rfl

/-- `O(log N)` 持久化二进制前缀树（按 `Nat` 最低位逐位分叉）。 -/
inductive LratTrie (α : Type) where
  | leaf : LratTrie α
  | node : Option α → LratTrie α → LratTrie α → LratTrie α

def trieGet {α : Type} : Nat → LratTrie α → Nat → Option α
  | 0, .leaf, _ => none
  | 0, .node v _ _, _ => v
  | _ + 1, .leaf, _ => none
  | d + 1, .node v l r, k =>
    match k with
    | 0 => v
    | _ =>
      match Nat.land k 1 with
      | 0 => trieGet d l (Nat.shiftRight k 1)
      | _ => trieGet d r (Nat.shiftRight k 1)

def trieSet {α : Type} : Nat → LratTrie α → Nat → α → LratTrie α
  | 0, .leaf, _, x => .node (some x) .leaf .leaf
  | 0, .node _ l r, _, x => .node (some x) l r
  | d + 1, .leaf, k, x =>
    match k with
    | 0 => .node (some x) .leaf .leaf
    | _ =>
      match Nat.land k 1 with
      | 0 => .node none (trieSet d .leaf (Nat.shiftRight k 1) x) .leaf
      | _ => .node none .leaf (trieSet d .leaf (Nat.shiftRight k 1) x)
  | d + 1, .node v l r, k, x =>
    match k with
    | 0 => .node (some x) l r
    | _ =>
      match Nat.land k 1 with
      | 0 => .node v (trieSet d l (Nat.shiftRight k 1) x) r
      | _ => .node v l (trieSet d r (Nat.shiftRight k 1) x)

def trieErase {α : Type} : Nat → LratTrie α → Nat → LratTrie α
  | 0, .leaf, _ => .leaf
  | 0, .node _ l r, _ => .node none l r
  | _ + 1, .leaf, _ => .leaf
  | d + 1, .node v l r, k =>
    match k with
    | 0 => .node none l r
    | _ =>
      match Nat.land k 1 with
      | 0 => .node v (trieErase d l (Nat.shiftRight k 1)) r
      | _ => .node v l (trieErase d r (Nat.shiftRight k 1))

theorem trieGet_leaf {α : Type} (d k : Nat) : trieGet d (.leaf : LratTrie α) k = none := by
  cases d <;> rfl

/-- 在插入 `(k, x)` 后查询任意键 `j`：返回值要么是 `some x`，要么是原树在 `j` 处的值。 -/
theorem trieGet_set_mem {α : Type} (d : Nat) (t : LratTrie α) (k j : Nat) (x : α) (c : α)
    (h : trieGet d (trieSet d t k x) j = some c) :
    c = x ∨ trieGet d t j = some c := by
  induction d generalizing t k j with
  | zero =>
    cases t <;> simp only [trieSet, trieGet, Option.some.injEq] at h
    · exact Or.inl h.symm
    · exact Or.inl h.symm
  | succ d ih =>
    cases t with
    | leaf =>
      cases k with
      | zero =>
        cases j with
        | zero => simp only [trieSet, trieGet, Option.some.injEq] at h; exact Or.inl h.symm
        | succ j' =>
          simp only [trieSet, trieGet] at h
          split at h <;> rw [trieGet_leaf] at h <;> cases h
      | succ k' =>
        simp only [trieSet] at h
        split at h
        · cases j with
          | zero => simp only [trieGet] at h; cases h
          | succ j' =>
            simp only [trieGet] at h
            split at h
            · rcases ih .leaf _ _ h with rfl | hleaf
              · exact Or.inl rfl
              · rw [trieGet_leaf] at hleaf; cases hleaf
            · rw [trieGet_leaf] at h; cases h
        · cases j with
          | zero => simp only [trieGet] at h; cases h
          | succ j' =>
            simp only [trieGet] at h
            split at h
            · rw [trieGet_leaf] at h; cases h
            · rcases ih .leaf _ _ h with rfl | hleaf
              · exact Or.inl rfl
              · rw [trieGet_leaf] at hleaf; cases hleaf
    | node v l r =>
      cases k with
      | zero =>
        cases j with
        | zero => simp only [trieSet, trieGet, Option.some.injEq] at h; exact Or.inl h.symm
        | succ j' =>
          simp only [trieSet, trieGet] at h ⊢
          exact Or.inr h
      | succ k' =>
        simp only [trieSet] at h
        split at h
        · cases j with
          | zero => simp only [trieGet] at h ⊢; exact Or.inr h
          | succ j' =>
            simp only [trieGet] at h ⊢
            cases hbit : Nat.land (j' + 1) 1 with
            | zero => rw [hbit] at h; exact ih l _ _ h
            | succ _ => rw [hbit] at h; exact Or.inr h
        · cases j with
          | zero => simp only [trieGet] at h ⊢; exact Or.inr h
          | succ j' =>
            simp only [trieGet] at h ⊢
            cases hbit : Nat.land (j' + 1) 1 with
            | zero => rw [hbit] at h; exact Or.inr h
            | succ _ => rw [hbit] at h; exact ih r _ _ h

/-- 删除键 `k` 后若仍查到 `some c`，则原树在同键处必为 `some c`。 -/
theorem trieGet_erase_some {α : Type} (d : Nat) (t : LratTrie α) (k j : Nat) (c : α)
    (h : trieGet d (trieErase d t k) j = some c) :
    trieGet d t j = some c := by
  induction d generalizing t k j with
  | zero =>
    cases t <;> simp only [trieErase, trieGet] at h <;> cases h
  | succ d ih =>
    cases t with
    | leaf => simp only [trieErase, trieGet] at h; cases h
    | node v l r =>
      cases k with
      | zero =>
        cases j with
        | zero => simp only [trieErase, trieGet] at h; cases h
        | succ j' => simp only [trieErase, trieGet] at h ⊢; exact h
      | succ k' =>
        simp only [trieErase] at h
        split at h
        · cases j with
          | zero => simp only [trieGet] at h ⊢; exact h
          | succ j' =>
            simp only [trieGet] at h ⊢
            cases hbit : Nat.land (j' + 1) 1 with
            | zero => rw [hbit] at h; exact ih l _ _ h
            | succ _ => rw [hbit] at h; exact h
        · cases j with
          | zero => simp only [trieGet] at h ⊢; exact h
          | succ j' =>
            simp only [trieGet] at h ⊢
            cases hbit : Nat.land (j' + 1) 1 with
            | zero => rw [hbit] at h; exact h
            | succ _ => rw [hbit] at h; exact ih r _ _ h

/-! ### 第二部分：文字、子句与纯 RUP（Reverse Unit Propagation）可靠性证明 -/

/-- 文字编码：正文字 `+v` 编码为 `2 * v`，负文字 `-v` 编码为 `2 * v + 1`。 -/
def evalLit (σ : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 = 0 then σ (l / 2) else !(σ (l / 2))

theorem evalLit_pos (σ : Nat → Bool) (v : Nat) : evalLit σ (2 * v) = σ v := by
  unfold evalLit
  have hm : (2 * v) % 2 = 0 := by omega
  have hd : (2 * v) / 2 = v := by omega
  simp [hm, hd]

theorem evalLit_neg (σ : Nat → Bool) (v : Nat) : evalLit σ (2 * v + 1) = !(σ v) := by
  unfold evalLit
  have hm : (2 * v + 1) % 2 = 1 := by omega
  have hd : (2 * v + 1) / 2 = v := by omega
  simp [hm, hd]

theorem evalLit_xor_one (σ : Nat → Bool) (l : Nat) :
    evalLit σ (Nat.xor l 1) = !(evalLit σ l) := by
  have hxor : Nat.xor l 1 = if l % 2 = 0 then l + 1 else l - 1 := by
    change (l ^^^ 1) = if l % 2 = 0 then l + 1 else l - 1
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      have h10 : (1 : Nat).testBit 0 = true := rfl
      rw [h10]
      split <;> rename_i hm
      · rw [Nat.testBit_zero]; have h2 : (l + 1) % 2 = 1 := by omega
        simp [hm, h2]
      · rw [Nat.testBit_zero]; have h2 : (l - 1) % 2 = 0 := by omega
        have hl1 : l % 2 = 1 := by omega
        simp [hl1, h2]
    | succ k' =>
      rw [Nat.testBit_xor]
      have h1s : (1 : Nat).testBit (k' + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : 1 / 2 ^ (k' + 1) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        simp [hd]
      rw [h1s, Bool.xor_false]
      split <;> rename_i hm
      · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (l + 1) / 2 ^ (k' + 1) = l / 2 ^ (k' + 1) := by
          have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have : (l + 1) / 2 = l / 2 := by omega
          rw [this]
        rw [hdiv]
      · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (l - 1) / 2 ^ (k' + 1) = l / 2 ^ (k' + 1) := by
          have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have : (l - 1) / 2 = l / 2 := by omega
          rw [this]
        rw [hdiv]
  rw [hxor]
  unfold evalLit
  split <;> rename_i hm
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h1, h2]

def satClause (σ : Nat → Bool) (c : List Nat) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

def satDB (σ : Nat → Bool) (d : Nat) (db : LratTrie (List Nat)) : Prop :=
  ∀ k c, trieGet d db k = some c → satClause σ c

/-- 假文字位掩码不变式：位板 `fMask` 中所有置 1 的文字 `l` 在赋值 `σ` 下均为 `false`。 -/
def maskSound (σ : Nat → Bool) (fMask : Nat) : Prop :=
  ∀ l, fMask.testBit l = true → evalLit σ l = false

theorem maskSound_zero (σ : Nat → Bool) : maskSound σ 0 := by
  intro l h; simp at h

theorem maskSound_set (σ : Nat → Bool) (fMask l : Nat)
    (hm : maskSound σ fMask) (hf : evalLit σ l = false) :
    maskSound σ (Nat.lor fMask (Nat.shiftLeft 1 l)) := by
  intro k hk
  change (fMask ||| (1 <<< l)).testBit k = true at hk
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hm k h1
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hkl : k - l = 0 := by
      cases hd : k - l with
      | zero => rfl
      | succ m =>
        have htb := h2.2
        rw [hd, Nat.testBit_eq_decide_div_mod_eq] at htb
        have h0 : 1 / 2 ^ (m + 1) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        simp [h0] at htb
    have heq : k = l := by omega
    rw [heq]; exact hf

/-- 将否定子句 `¬c` 的全部文字加入假文字位板 `fMask`。 -/
def addFalses (fMask : Nat) : List Nat → Nat
  | [] => fMask
  | l :: rest => addFalses (Nat.lor fMask (Nat.shiftLeft 1 l)) rest

theorem addFalses_sound (σ : Nat → Bool) (c : List Nat) (fMask : Nat)
    (hm : maskSound σ fMask) (hns : ¬ satClause σ c) :
    maskSound σ (addFalses fMask c) := by
  induction c generalizing fMask with
  | nil => exact hm
  | cons l rest ih =>
    apply ih
    · apply maskSound_set σ fMask l hm
      cases hv : evalLit σ l
      · rfl
      · exfalso; exact hns ⟨l, List.Mem.head _, hv⟩
    · intro ⟨l', hmem, htr⟩
      exact hns ⟨l', List.Mem.tail _ hmem, htr⟩

/-- 单子句单位传播扫描：返回 `some none` 表示冲突，`some (some u)` 表示唯一未假文字 `u`，`none` 表示失败。 -/
def unitScan (fMask : Nat) (uOpt : Option Nat) : List Nat → Option (Option Nat)
  | [] => some uOpt
  | l :: rest =>
    match Nat.land (Nat.shiftRight fMask l) 1 with
    | 1 => unitScan fMask uOpt rest
    | _ =>
      match uOpt with
      | none => unitScan fMask (some l) rest
      | some u =>
        match Nat.beq u l with
        | true => unitScan fMask (some u) rest
        | false => none

private theorem land_shr_one_eq_one_iff (n k : Nat) :
    Nat.land (Nat.shiftRight n k) 1 = 1 ↔ n.testBit k = true := by
  change ((n >>> k) &&& 1) = 1 ↔ n.testBit k = true
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hm : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

theorem unitScan_sound (σ : Nat → Bool) (fMask : Nat) (hm : maskSound σ fMask)
    (c : List Nat) (uOpt : Option Nat) (res : Option Nat)
    (hscan : unitScan fMask uOpt c = some res) :
    ∀ l ∈ c, evalLit σ l = true → res = some l := by
  have hgen : ∀ (c' : List Nat) (uOpt' : Option Nat), unitScan fMask uOpt' c' = some res →
      (∀ u, uOpt' = some u → res = some u) ∧ (∀ l ∈ c', evalLit σ l = true → res = some l) := by
    intro c'
    induction c' with
    | nil =>
      intro uOpt' h
      simp only [unitScan, Option.some.injEq] at h
      refine ⟨fun u hu => by rw [← h, hu], fun l hl => by cases hl⟩
    | cons a rest ih =>
      intro uOpt' h
      simp only [unitScan] at h
      cases hbit : Nat.land (Nat.shiftRight fMask a) 1 with
      | zero =>
        rw [hbit] at h
        cases uOpt' with
        | none =>
          dsimp only at h
          have hih := ih (some a) h
          refine ⟨fun u hu => (by cases hu), fun l hl htr => ?_⟩
          cases hl with
          | head => exact hih.1 a rfl
          | tail _ hmem => exact hih.2 l hmem htr
        | some u =>
          dsimp only at h
          cases heq : Nat.beq u a with
          | false => rw [heq] at h; cases h
          | true =>
            rw [heq] at h; dsimp only at h
            have hua : u = a := Nat.beq_eq.mp heq
            have hih := ih (some u) h
            refine ⟨fun u' hu' => by cases hu'; exact hih.1 u rfl, fun l hl htr => ?_⟩
            cases hl with
            | head => rw [← hua]; exact hih.1 u rfl
            | tail _ hmem => exact hih.2 l hmem htr
      | succ m =>
        cases m with
        | zero =>
          rw [hbit] at h
          have htb : fMask.testBit a = true := (land_shr_one_eq_one_iff fMask a).mp hbit
          have haf : evalLit σ a = false := hm a htb
          have hih := ih uOpt' h
          refine ⟨hih.1, fun l hl htr => ?_⟩
          cases hl with
          | head => rw [haf] at htr; cases htr
          | tail _ hmem => exact hih.2 l hmem htr
        | succ m' =>
          have hle : Nat.land (Nat.shiftRight fMask a) 1 ≤ 1 := by
            change ((fMask >>> a) &&& 1) ≤ 1
            exact Nat.and_le_right
          omega
  exact (hgen c uOpt hscan).2

/-- 沿提示子句编号列表 `hints` 执行反向单位传播（RUP）：返回 `true` 必推出矛盾。 -/
def rupHints (d : Nat) (db : LratTrie (List Nat)) (fMask : Nat) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match trieGet d db hid with
    | none => false
    | some c =>
      match unitScan fMask none c with
      | none => false
      | some none => true
      | some (some u) =>
        lratLetS (Nat.lor fMask (Nat.shiftLeft 1 (Nat.xor u 1))) fun fMask' =>
        rupHints d db fMask' rest

theorem rupHints_sound (σ : Nat → Bool) (d : Nat) (db : LratTrie (List Nat))
    (hdb : satDB σ d db) (fMask : Nat) (hm : maskSound σ fMask)
    (hints : List Nat) (hrup : rupHints d db fMask hints = true) : False := by
  induction hints generalizing fMask with
  | nil => cases hrup
  | cons hid rest ih =>
    simp only [rupHints] at hrup
    cases hget : trieGet d db hid with
    | none => rw [hget] at hrup; cases hrup
    | some c =>
      rw [hget] at hrup; dsimp only at hrup
      rcases hdb hid c hget with ⟨l, hl_mem, hl_true⟩
      cases hsc : unitScan fMask none c with
      | none => rw [hsc] at hrup; cases hrup
      | some res =>
        rw [hsc] at hrup
        have hres := unitScan_sound σ fMask hm c none res hsc l hl_mem hl_true
        cases res with
        | none => cases hres
        | some u =>
          cases hres
          dsimp only at hrup
          rw [lratLetS_eq] at hrup
          have hnf : evalLit σ (Nat.xor l 1) = false := by
            rw [evalLit_xor_one, hl_true]; rfl
          exact ih _ (maskSound_set σ fMask (Nat.xor l 1) hm hnf) hrup

/-! ### 第三部分：16 位打包 `Nat` 流纯内核 LRAT 执行器 -/

/-- 16 位无符号整数位流状态：`(当前块, 当前块剩余 16 位字数, 后续块列表)`。 -/
structure U16Stream where
  cur : Nat
  rem : Nat
  rest : List Nat

def nextU16 (s : U16Stream) : Nat × U16Stream :=
  match s.rem with
  | n + 1 => (Nat.land s.cur 0xFFFF, ⟨Nat.shiftRight s.cur 16, n, s.rest⟩)
  | 0 =>
    match s.rest with
    | [] => (0, ⟨0, 0, []⟩)
    | c :: cs =>
      -- 每块首 16 位存放该块包含的载荷字数（支持最后一块非满块）
      let cnt := Nat.land c 0xFFFF
      let body := Nat.shiftRight c 16
      match cnt with
      | n + 1 => (Nat.land body 0xFFFF, ⟨Nat.shiftRight body 16, n, cs⟩)
      | 0 => (0, ⟨0, 0, cs⟩)

def readListU16 : Nat → U16Stream → List Nat × U16Stream
  | 0, s => ([], s)
  | n + 1, s =>
    let (x, s1) := nextU16 s
    let (xs, s2) := readListU16 n s1
    (x :: xs, s2)

def eraseListU16 (d : Nat) (db : LratTrie (List Nat)) : Nat → U16Stream → LratTrie (List Nat) × U16Stream
  | 0, s => (db, s)
  | n + 1, s =>
    let (hid, s1) := nextU16 s
    eraseListU16 d (trieErase d db hid) n s1

theorem eraseListU16_satDB (σ : Nat → Bool) (d : Nat) (db : LratTrie (List Nat))
    (n : Nat) (s : U16Stream) (hdb : satDB σ d db) :
    satDB σ d (eraseListU16 d db n s).1 := by
  induction n generalizing db s with
  | zero => exact hdb
  | succ k ih =>
    simp only [eraseListU16]
    apply ih
    intro j c hj
    exact hdb j c (trieGet_erase_some d db _ j c hj)

/-- 运行至多 `steps` 步紧致位流 LRAT 证明：
    - `op = 0`（添加 RUP 子句）：读 `cid, nLits, lits, nHints, hints`；
      校验 `rupHints`，若 `nLits = 0`（推导出空子句！）立即返回 `true`，否则将 `(cid, lits)` 插入 `db`；
    - `op = 1`（删除子句）：读 `nDels, dids`，从 `db` 中删除并继续。 -/
def runPackedLRAT (d : Nat) : Nat → LratTrie (List Nat) → U16Stream → Bool
  | 0, _, _ => false
  | steps + 1, db, s =>
    let (op, s0) := nextU16 s
    match op with
    | 0 =>
      let (cid, s1) := nextU16 s0
      let (nLits, s2) := nextU16 s1
      let (lits, s3) := readListU16 nLits s2
      let (nHints, s4) := nextU16 s3
      let (hints, s5) := readListU16 nHints s4
      lratLetS (addFalses 0 lits) fun fMask0 =>
      match rupHints d db fMask0 hints with
      | false => false
      | true =>
        match lits with
        | [] => true
        | _ => runPackedLRAT d steps (trieSet d db cid lits) s5
    | 1 =>
      let (nDels, s1) := nextU16 s0
      let (db', s2) := eraseListU16 d db nDels s1
      runPackedLRAT d steps db' s2
    | _ => false

theorem runPackedLRAT_sound (σ : Nat → Bool) (d steps : Nat)
    (db : LratTrie (List Nat)) (s : U16Stream)
    (hdb : satDB σ d db) (hok : runPackedLRAT d steps db s = true) : False := by
  induction steps generalizing db s with
  | zero => cases hok
  | succ k ih =>
    simp only [runPackedLRAT] at hok
    generalize h0 : nextU16 s = p0 at hok
    rcases p0 with ⟨op, s0⟩
    cases op with
    | zero =>
      dsimp only at hok
      rw [lratLetS_eq] at hok
      generalize h1 : nextU16 s0 = p1 at hok; rcases p1 with ⟨cid, s1⟩
      generalize h2 : nextU16 s1 = p2 at hok; rcases p2 with ⟨nLits, s2⟩
      generalize h3 : readListU16 nLits s2 = p3 at hok; rcases p3 with ⟨lits, s3⟩
      generalize h4 : nextU16 s3 = p4 at hok; rcases p4 with ⟨nHints, s4⟩
      generalize h5 : readListU16 nHints s4 = p5 at hok; rcases p5 with ⟨hints, s5⟩
      dsimp only at hok
      cases hrup : rupHints d db (addFalses 0 lits) hints with
      | false => rw [hrup] at hok; cases hok
      | true =>
        rw [hrup] at hok
        have hsat_lits : satClause σ lits := by
          by_cases hs : satClause σ lits
          · exact hs
          · exfalso
            exact rupHints_sound σ d db hdb (addFalses 0 lits)
              (addFalses_sound σ lits 0 (maskSound_zero σ) hs) hints hrup
        cases lits with
        | nil =>
          rcases hsat_lits with ⟨l, hl, _⟩; cases hl
        | cons a rest =>
          apply ih (trieSet d db cid (a :: rest)) s5 _ hok
          intro j c hj
          rcases trieGet_set_mem d db cid j (a :: rest) c hj with rfl | hold
          · exact hsat_lits
          · exact hdb j c hold
    | succ op' =>
      cases op' with
      | zero =>
        dsimp only at hok
        generalize h1 : nextU16 s0 = p1 at hok; rcases p1 with ⟨nDels, s1⟩
        have hsat' := eraseListU16_satDB σ d db nDels s1 hdb
        generalize h2 : eraseListU16 d db nDels s1 = p2 at hok hsat'
        rcases p2 with ⟨db', s2⟩
        exact ih db' s2 hsat' hok
      | succ _ => cases hok

/-! ### 第四部分：构造式 B3/S23 素蕴涵子句生成器与通用自认证桥接 -/

/-- 8 邻域标准偏移顺序（与零-Tseitin 证书生成器严格一致）。 -/
def lratNbrOff (i : Nat) : Coord :=
  match i with
  | 0 => (-1, -1)
  | 1 => ( 0, -1)
  | 2 => ( 1, -1)
  | 3 => (-1,  0)
  | 4 => ( 1,  0)
  | 5 => (-1,  1)
  | 6 => ( 0,  1)
  | _ => ( 1,  1)

/-- 统计 8 比特掩码中 1 的个数。 -/
def pop8 (m : Nat) : Nat :=
  Nat.land m 1 + Nat.land (Nat.shiftRight m 1) 1 +
  Nat.land (Nat.shiftRight m 2) 1 + Nat.land (Nat.shiftRight m 3) 1 +
  Nat.land (Nat.shiftRight m 4) 1 + Nat.land (Nat.shiftRight m 5) 1 +
  Nat.land (Nat.shiftRight m 6) 1 + Nat.land (Nat.shiftRight m 7) 1

def maskBit8 (m i : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- 由 8 个邻域文字 `n0..n7`、中心文字 `ctr`、下一时刻文字 `nxt` 及规则标签 `ruleTag ∈ {0..4}` 与 `mask8`
    直接构造 B3/S23 素蕴涵子句（无需外部子句表！）：
    - `0` (`N_GE4`, `pop8 = 4`): 4 个选定邻格全活 → `nxt = false`
    - `1` (`N_LE1`, `pop8 = 7`): 7 个选定邻格全死 → `nxt = false`
    - `2` (`C0_N_LE2`, `pop8 = 6`): `ctr = false` 且 6 个选定邻格全死 → `nxt = false`
    - `3` (`N_EQ3`, `pop8 = 3`): 3 个选定邻格全活且其余 5 格全死 → `nxt = true`
    - `4` (`C1_N_EQ2`, `pop8 = 2`): `ctr = true`、2 个选定邻格全活且其余 6 格全死 → `nxt = true` -/
def buildMaskLits (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (m : Nat) (negOnOne : Bool) (includeZero : Bool) : List Nat :=
  let addLit (i l : Nat) (acc : List Nat) : List Nat :=
    match maskBit8 m i with
    | true => (if negOnOne then Nat.xor l 1 else l) :: acc
    | false => if includeZero then l :: acc else acc
  addLit 0 n0 (addLit 1 n1 (addLit 2 n2 (addLit 3 n3
    (addLit 4 n4 (addLit 5 n5 (addLit 6 n6 (addLit 7 n7 [])))))))

def buildB3S23Clause (n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 : Nat) : Option (List Nat) :=
  match ruleTag with
  | 0 => -- N_GE4
    if Nat.beq (pop8 mask8) 4 then
      some (Nat.xor nxt 1 :: buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 true false)
    else none
  | 1 => -- N_LE1
    if Nat.beq (pop8 mask8) 7 then
      some (Nat.xor nxt 1 :: buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 false false)
    else none
  | 2 => -- C0_N_LE2
    if Nat.beq (pop8 mask8) 6 then
      some (Nat.xor nxt 1 :: ctr :: buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 false false)
    else none
  | 3 => -- N_EQ3
    if Nat.beq (pop8 mask8) 3 then
      some (nxt :: buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 true true)
    else none
  | 4 => -- C1_N_EQ2
    if Nat.beq (pop8 mask8) 2 then
      some (nxt :: Nat.xor ctr 1 :: buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 true true)
    else none
  | _ => none

private theorem boolToNat_eq_ite (b : Bool) : boolToNat b = if b = true then 1 else 0 := by
  cases b <;> rfl

/-- 核心定理：`buildB3S23Clause` 构造的任意子句对满足真实 B3/S23 转移 `nxt = lifeRule ctr (∑ n_i)` 的赋值自动为真！ -/
theorem buildB3S23Clause_sound (σ : Nat → Bool)
    (n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 : Nat) (cl : List Nat)
    (hstep : evalLit σ nxt = lifeRule (evalLit σ ctr)
      (boolToNat (evalLit σ n0) + boolToNat (evalLit σ n1) + boolToNat (evalLit σ n2) +
       boolToNat (evalLit σ n3) + boolToNat (evalLit σ n4) + boolToNat (evalLit σ n5) +
       boolToNat (evalLit σ n6) + boolToNat (evalLit σ n7)))
    (hb : buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 = some cl) :
    satClause σ cl := by
  have hmbit_val : ∀ i, Nat.land (Nat.shiftRight mask8 i) 1 = if maskBit8 mask8 i then 1 else 0 := by
    intro i; unfold maskBit8
    have hle : Nat.land (Nat.shiftRight mask8 i) 1 ≤ 1 := by
      change ((mask8 >>> i) &&& 1) ≤ 1; exact Nat.and_le_right
    cases hv : Nat.land (Nat.shiftRight mask8 i) 1 with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => omega
  have hpop : pop8 mask8 =
      (if maskBit8 mask8 0 then 1 else 0) + (if maskBit8 mask8 1 then 1 else 0) +
      (if maskBit8 mask8 2 then 1 else 0) + (if maskBit8 mask8 3 then 1 else 0) +
      (if maskBit8 mask8 4 then 1 else 0) + (if maskBit8 mask8 5 then 1 else 0) +
      (if maskBit8 mask8 6 then 1 else 0) + (if maskBit8 mask8 7 then 1 else 0) := by
    unfold pop8
    have h0 : Nat.land mask8 1 = Nat.land (Nat.shiftRight mask8 0) 1 := rfl
    rw [h0, hmbit_val 0, hmbit_val 1, hmbit_val 2, hmbit_val 3,
        hmbit_val 4, hmbit_val 5, hmbit_val 6, hmbit_val 7]
  suffices h : ¬ satClause σ cl → False by
    by_cases hsat : satClause σ cl
    · exact hsat
    · exact False.elim (h hsat)
  intro hns
  have hmem_false : ∀ l ∈ cl, evalLit σ l = false := by
    intro l hl
    cases hv : evalLit σ l
    · rfl
    · exfalso; exact hns ⟨l, hl, hv⟩
  have hcons_false : ∀ a (l : List Nat), (∀ x ∈ a :: l, evalLit σ x = false) →
      evalLit σ a = false ∧ ∀ x ∈ l, evalLit σ x = false := by
    intro a l hall; exact ⟨hall a (List.Mem.head _), fun x hx => hall x (List.Mem.tail _ hx)⟩
  have hml_extract : ∀ (negOnOne includeZero : Bool),
      (∀ x ∈ buildMaskLits n0 n1 n2 n3 n4 n5 n6 n7 mask8 negOnOne includeZero, evalLit σ x = false) →
      (∀ (i l : Nat), (i = 0 ∧ l = n0 ∨ i = 1 ∧ l = n1 ∨ i = 2 ∧ l = n2 ∨ i = 3 ∧ l = n3 ∨
                       i = 4 ∧ l = n4 ∨ i = 5 ∧ l = n5 ∨ i = 6 ∧ l = n6 ∨ i = 7 ∧ l = n7) →
        (maskBit8 mask8 i = true → evalLit σ l = negOnOne) ∧
        (maskBit8 mask8 i = false → includeZero = true → evalLit σ l = false)) := by
    intro negOnOne includeZero hall
    have hstep_add : ∀ (i l : Nat) (acc : List Nat),
        (∀ x ∈ (match maskBit8 mask8 i with
                | true => (if negOnOne then Nat.xor l 1 else l) :: acc
                | false => if includeZero then l :: acc else acc), evalLit σ x = false) →
        ((maskBit8 mask8 i = true → evalLit σ l = negOnOne) ∧
         (maskBit8 mask8 i = false → includeZero = true → evalLit σ l = false)) ∧
        (∀ x ∈ acc, evalLit σ x = false) := by
      intro i l acc hacc
      cases hm : maskBit8 mask8 i
      · simp only [hm] at hacc
        cases hinc : includeZero
        · simp only [hinc] at hacc
          exact ⟨⟨fun hc => (by cases hc), fun _ hc => (by cases hc)⟩, hacc⟩
        · simp only [hinc] at hacc
          rcases hcons_false l acc hacc with ⟨hlf, hrest⟩
          exact ⟨⟨fun hc => (by cases hc), fun _ _ => hlf⟩, hrest⟩
      · simp only [hm] at hacc
        rcases hcons_false _ acc hacc with ⟨hlf, hrest⟩
        refine ⟨⟨fun _ => ?_, fun hc => (by cases hc)⟩, hrest⟩
        cases negOnOne
        · simpa using hlf
        · simp only [↓reduceIte, evalLit_xor_one, Bool.not_eq_false'] at hlf; exact hlf
    unfold buildMaskLits at hall; dsimp only at hall
    rcases hstep_add 0 n0 _ hall with ⟨p0, r0⟩
    rcases hstep_add 1 n1 _ r0 with ⟨p1, r1⟩
    rcases hstep_add 2 n2 _ r1 with ⟨p2, r2⟩
    rcases hstep_add 3 n3 _ r2 with ⟨p3, r3⟩
    rcases hstep_add 4 n4 _ r3 with ⟨p4, r4⟩
    rcases hstep_add 5 n5 _ r4 with ⟨p5, r5⟩
    rcases hstep_add 6 n6 _ r5 with ⟨p6, r6⟩
    rcases hstep_add 7 n7 _ r6 with ⟨p7, _⟩
    intro i l hcases
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                       ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p0
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
    · exact p6
    · exact p7
  have hge_of_mask : (∀ i l, (i = 0 ∧ l = n0 ∨ i = 1 ∧ l = n1 ∨ i = 2 ∧ l = n2 ∨ i = 3 ∧ l = n3 ∨
        i = 4 ∧ l = n4 ∨ i = 5 ∧ l = n5 ∨ i = 6 ∧ l = n6 ∨ i = 7 ∧ l = n7) →
        maskBit8 mask8 i = true → evalLit σ l = true) →
      boolToNat (evalLit σ n0) + boolToNat (evalLit σ n1) + boolToNat (evalLit σ n2) +
      boolToNat (evalLit σ n3) + boolToNat (evalLit σ n4) + boolToNat (evalLit σ n5) +
      boolToNat (evalLit σ n6) + boolToNat (evalLit σ n7) ≥ pop8 mask8 := by
    intro ht
    have h1 : ∀ i l, (maskBit8 mask8 i = true → evalLit σ l = true) →
        boolToNat (evalLit σ l) ≥ if maskBit8 mask8 i then 1 else 0 := by
      intro i l h; cases hm : maskBit8 mask8 i
      · simp [boolToNat_eq_ite]
      · simp [h hm, boolToNat]
    rw [hpop]
    have c0 := h1 0 n0 (ht 0 n0 (Or.inl ⟨rfl, rfl⟩))
    have c1 := h1 1 n1 (ht 1 n1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have c2 := h1 2 n2 (ht 2 n2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have c3 := h1 3 n3 (ht 3 n3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have c4 := h1 4 n4 (ht 4 n4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    have c5 := h1 5 n5 (ht 5 n5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    have c6 := h1 6 n6 (ht 6 n6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    have c7 := h1 7 n7 (ht 7 n7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
    omega
  have hle_of_mask : (∀ i l, (i = 0 ∧ l = n0 ∨ i = 1 ∧ l = n1 ∨ i = 2 ∧ l = n2 ∨ i = 3 ∧ l = n3 ∨
        i = 4 ∧ l = n4 ∨ i = 5 ∧ l = n5 ∨ i = 6 ∧ l = n6 ∨ i = 7 ∧ l = n7) →
        maskBit8 mask8 i = true → evalLit σ l = false) →
      boolToNat (evalLit σ n0) + boolToNat (evalLit σ n1) + boolToNat (evalLit σ n2) +
      boolToNat (evalLit σ n3) + boolToNat (evalLit σ n4) + boolToNat (evalLit σ n5) +
      boolToNat (evalLit σ n6) + boolToNat (evalLit σ n7) + pop8 mask8 ≤ 8 := by
    intro hf
    have h1 : ∀ i l, (maskBit8 mask8 i = true → evalLit σ l = false) →
        boolToNat (evalLit σ l) + (if maskBit8 mask8 i then 1 else 0) ≤ 1 := by
      intro i l h; cases hm : maskBit8 mask8 i
      · cases evalLit σ l <;> simp [boolToNat]
      · simp [h hm, boolToNat]
    rw [hpop]
    have c0 := h1 0 n0 (hf 0 n0 (Or.inl ⟨rfl, rfl⟩))
    have c1 := h1 1 n1 (hf 1 n1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have c2 := h1 2 n2 (hf 2 n2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have c3 := h1 3 n3 (hf 3 n3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have c4 := h1 4 n4 (hf 4 n4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    have c5 := h1 5 n5 (hf 5 n5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    have c6 := h1 6 n6 (hf 6 n6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    have c7 := h1 7 n7 (hf 7 n7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
    omega
  have heq_of_mask : (∀ i l, (i = 0 ∧ l = n0 ∨ i = 1 ∧ l = n1 ∨ i = 2 ∧ l = n2 ∨ i = 3 ∧ l = n3 ∨
        i = 4 ∧ l = n4 ∨ i = 5 ∧ l = n5 ∨ i = 6 ∧ l = n6 ∨ i = 7 ∧ l = n7) →
        (maskBit8 mask8 i = true → evalLit σ l = true) ∧
        (maskBit8 mask8 i = false → evalLit σ l = false)) →
      boolToNat (evalLit σ n0) + boolToNat (evalLit σ n1) + boolToNat (evalLit σ n2) +
      boolToNat (evalLit σ n3) + boolToNat (evalLit σ n4) + boolToNat (evalLit σ n5) +
      boolToNat (evalLit σ n6) + boolToNat (evalLit σ n7) = pop8 mask8 := by
    intro heq
    have h1 : ∀ i l, ((maskBit8 mask8 i = true → evalLit σ l = true) ∧
                      (maskBit8 mask8 i = false → evalLit σ l = false)) →
        boolToNat (evalLit σ l) = if maskBit8 mask8 i then 1 else 0 := by
      intro i l h; cases hm : maskBit8 mask8 i
      · simp [h.2 hm, boolToNat]
      · simp [h.1 hm, boolToNat]
    rw [hpop]
    rw [h1 0 n0 (heq 0 n0 (Or.inl ⟨rfl, rfl⟩)),
        h1 1 n1 (heq 1 n1 (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        h1 2 n2 (heq 2 n2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        h1 3 n3 (heq 3 n3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
        h1 4 n4 (heq 4 n4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
        h1 5 n5 (heq 5 n5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
        h1 6 n6 (heq 6 n6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))),
        h1 7 n7 (heq 7 n7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))]
  unfold buildB3S23Clause at hb
  match ruleTag with
  | 0 =>
    cases hp : Nat.beq (pop8 mask8) 4 with
    | false => rw [hp] at hb; cases hb
    | true =>
      rw [hp] at hb; cases hb
      have hp4 : pop8 mask8 = 4 := Nat.beq_eq.mp hp
      rcases hcons_false _ _ hmem_false with ⟨hnxt, hrest⟩
      rw [evalLit_xor_one, Bool.not_eq_false'] at hnxt
      have hge := hge_of_mask (fun i l hc => (hml_extract true false hrest i l hc).1)
      rw [hnxt] at hstep; unfold lifeRule at hstep
      cases hctr : evalLit σ ctr <;> rw [hctr] at hstep
      · have h3 : _ = 3 := beq_iff_eq.mp hstep.symm; omega
      · have h23 := Bool.or_eq_true _ _ |>.mp hstep.symm
        rcases h23 with h2 | h3
        · have := beq_iff_eq.mp h2; omega
        · have := beq_iff_eq.mp h3; omega
  | 1 =>
    cases hp : Nat.beq (pop8 mask8) 7 with
    | false => rw [hp] at hb; cases hb
    | true =>
      rw [hp] at hb; cases hb
      have hp7 : pop8 mask8 = 7 := Nat.beq_eq.mp hp
      rcases hcons_false _ _ hmem_false with ⟨hnxt, hrest⟩
      rw [evalLit_xor_one, Bool.not_eq_false'] at hnxt
      have hle := hle_of_mask (fun i l hc => (hml_extract false false hrest i l hc).1)
      rw [hnxt] at hstep; unfold lifeRule at hstep
      cases hctr : evalLit σ ctr <;> rw [hctr] at hstep
      · have h3 : _ = 3 := beq_iff_eq.mp hstep.symm; omega
      · have h23 := Bool.or_eq_true _ _ |>.mp hstep.symm
        rcases h23 with h2 | h3
        · have := beq_iff_eq.mp h2; omega
        · have := beq_iff_eq.mp h3; omega
  | 2 =>
    cases hp : Nat.beq (pop8 mask8) 6 with
    | false => rw [hp] at hb; cases hb
    | true =>
      rw [hp] at hb; cases hb
      have hp6 : pop8 mask8 = 6 := Nat.beq_eq.mp hp
      rcases hcons_false _ _ hmem_false with ⟨hnxt, hrest1⟩
      rcases hcons_false _ _ hrest1 with ⟨hctr, hrest⟩
      rw [evalLit_xor_one, Bool.not_eq_false'] at hnxt
      have hle := hle_of_mask (fun i l hc => (hml_extract false false hrest i l hc).1)
      rw [hnxt, hctr] at hstep; unfold lifeRule at hstep
      simp at hstep; omega
  | 3 =>
    cases hp : Nat.beq (pop8 mask8) 3 with
    | false => rw [hp] at hb; cases hb
    | true =>
      rw [hp] at hb; cases hb
      have hp3 : pop8 mask8 = 3 := Nat.beq_eq.mp hp
      rcases hcons_false _ _ hmem_false with ⟨hnxt, hrest⟩
      have heq := heq_of_mask (fun i l hc =>
        ⟨(hml_extract true true hrest i l hc).1, fun hm => (hml_extract true true hrest i l hc).2 hm rfl⟩)
      rw [hnxt, heq, hp3] at hstep; unfold lifeRule at hstep
      cases evalLit σ ctr <;> simp at hstep
  | 4 =>
    cases hp : Nat.beq (pop8 mask8) 2 with
    | false => rw [hp] at hb; cases hb
    | true =>
      rw [hp] at hb; cases hb
      have hp2 : pop8 mask8 = 2 := Nat.beq_eq.mp hp
      rcases hcons_false _ _ hmem_false with ⟨hnxt, hrest1⟩
      rcases hcons_false _ _ hrest1 with ⟨hctr, hrest⟩
      rw [evalLit_xor_one, Bool.not_eq_false'] at hctr
      have heq := heq_of_mask (fun i l hc =>
        ⟨(hml_extract true true hrest i l hc).1, fun hm => (hml_extract true true hrest i l hc).2 hm rfl⟩)
      rw [hnxt, hctr, heq, hp2] at hstep; unfold lifeRule at hstep
      simp at hstep
  | _ + 5 => cases hb

/-! ### 第五部分：自认证坐标映射加载器与通用主定理 -/

/-- 将 `(fid, t, x, y)` 紧致编码为 20-比特无符号树键：
    `fid ∈ [0..31]`（0 代表未扰动，k+1 代表第 k 个翻转）、`t ∈ [0..15]`、`x+16, y+16 ∈ [0..31]`。 -/
def packCellKey (fid t : Nat) (x y : Int) : Nat :=
  let ux := Int.toNat (x + 16)
  let uy := Int.toNat (y + 16)
  Nat.lor fid (Nat.lor (Nat.shiftLeft t 5) (Nat.lor (Nat.shiftLeft ux 9) (Nat.shiftLeft uy 14)))

/-- 加载 `nVars` 个变量元数据：每个变量记录为 2 个 u16 字 `(w0, w1)`，打包 `(v, fid, t, x+16, y+16)`，
    同时构建正向 `varMeta : v ↦ (fid, t, x, y)` 与反向 `invVar : key ↦ v` 两棵前缀树。 -/
def loadVarMeta (dV dK : Nat) : Nat → LratTrie (Nat × Nat × Int × Int) → LratTrie Nat → U16Stream →
    LratTrie (Nat × Nat × Int × Int) × LratTrie Nat × U16Stream
  | 0, vm, iv, s => (vm, iv, s)
  | n + 1, vm, iv, s =>
    let (v, s1) := nextU16 s
    let (w0, s2) := nextU16 s1
    let (w1, s3) := nextU16 s2
    -- w0: bits 0..4 = fid (0..31), bits 5..8 = t (0..15), bits 9..13 = ux (x+16)
    -- w1: bits 0..4 = uy (y+16)
    let fid := Nat.land w0 31
    let t := Nat.land (Nat.shiftRight w0 5) 15
    let ux := Nat.land (Nat.shiftRight w0 9) 31
    let uy := Nat.land w1 31
    let x : Int := (ux : Int) - 16
    let y : Int := (uy : Int) - 16
    let key := packCellKey fid t x y
    loadVarMeta dV dK n (trieSet dV vm v (fid, t, x, y)) (trieSet dK iv key v) s3

/-- 自认证格点-文字查找器：
    给定规范化函数 `normCell (fid, t, x, y) → (fid', t', x', y', negBit)`，
    先在 `invVar` 中查出 `v`，再往返核验 `varMeta[v] == some (fid', t', x', y')`！ -/
def lookupCellLit (dV dK : Nat) (vm : LratTrie (Nat × Nat × Int × Int)) (iv : LratTrie Nat)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool)
    (fid t : Nat) (x y : Int) : Option Nat :=
  let (fid', t', x', y', negB) := normCell fid t x y
  match trieGet dK iv (packCellKey fid' t' x' y') with
  | none => none
  | some v =>
    match trieGet dV vm v with
    | some (f0, t0, x0, y0) =>
      if f0 == fid' && t0 == t' && x0 == x' && y0 == y' then
        some (if negB then 2 * v + 1 else 2 * v)
      else none
    | none => none

/-- 由 `varMeta` 直接定义真实演化赋值 `σ_meta`：对每个有元数据的变量 `v`，直接取 `trueGrid fid t (x, y)`！ -/
def metaAssign (dV : Nat) (vm : LratTrie (Nat × Nat × Int × Int))
    (trueGrid : Nat → Nat → Coord → Bool) (v : Nat) : Bool :=
  match trieGet dV vm v with
  | some (fid, t, x, y) => trueGrid fid t (x, y)
  | none => false

/-- 自认证核心引理：只要 `normCell` 保持真实演化值（含 `negB` 翻转），
    `lookupCellLit` 返回的任意文字 `l` 在 `metaAssign` 下的真值必严格等于 `trueGrid fid t (x, y)`！ -/
theorem lookupCellLit_sound (dV dK : Nat) (vm : LratTrie (Nat × Nat × Int × Int)) (iv : LratTrie Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool)
    (hnorm : ∀ fid t x y,
      let (fid', t', x', y', negB) := normCell fid t x y
      trueGrid fid t (x, y) = if negB then !(trueGrid fid' t' (x', y')) else trueGrid fid' t' (x', y'))
    (fid t : Nat) (xi yi : Int) (l : Nat)
    (hl : lookupCellLit dV dK vm iv normCell fid t xi yi = some l) :
    evalLit (metaAssign dV vm trueGrid) l = trueGrid fid t (xi, yi) := by
  have hn := hnorm fid t xi yi
  unfold lookupCellLit at hl
  dsimp only at hl hn
  generalize hnc : normCell fid t xi yi = nc at hl hn
  rcases nc with ⟨fid', t', x', y', negB⟩
  dsimp only at hl hn
  cases hiv : trieGet dK iv (packCellKey fid' t' x' y') with
  | none => rw [hiv] at hl; cases hl
  | some v =>
    rw [hiv] at hl; dsimp only at hl
    cases hvm : trieGet dV vm v with
    | none => rw [hvm] at hl; cases hl
    | some m =>
      rw [hvm] at hl; dsimp only at hl
      rcases m with ⟨f0, t0, x0, y0⟩
      dsimp only at hl
      cases hchk : (f0 == fid' && t0 == t' && x0 == x' && y0 == y') with
      | false => rw [hchk] at hl; cases hl
      | true =>
        rw [hchk] at hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        cases hl
        cases negB
        · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
          rw [evalLit_pos, metaAssign, hvm, hn]
        · simp only [↓reduceIte] at hn ⊢
          rw [evalLit_neg, metaAssign, hvm, hn]

/-- 加载 `nCore` 条构造式核心 B3/S23 子句（编号从 `cid` 开始递增）：
    每条核心子句打包为 2 个 u16 字 `(w0, w1)`：
    - `w0`: `fid` (5b) | `t` (4b) | `ux = x+16` (5b) | `rule_lo` (2b)
    - `w1`: `uy = y+16` (5b) | `rule_hi` (1b) | `mask8` (8b) -/
def loadCoreClauses (dC dV dK : Nat) (vm : LratTrie (Nat × Nat × Int × Int)) (iv : LratTrie Nat)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool) :
    Nat → Nat → LratTrie (List Nat) → U16Stream → Option (LratTrie (List Nat) × U16Stream)
  | 0, _, db, s => some (db, s)
  | n + 1, cid, db, s =>
    let (w0, s1) := nextU16 s
    let (w1, s2) := nextU16 s1
    let fid := Nat.land w0 31
    let t := Nat.land (Nat.shiftRight w0 5) 15
    let ux := Nat.land (Nat.shiftRight w0 9) 31
    let rLo := Nat.land (Nat.shiftRight w0 14) 3
    let uy := Nat.land w1 31
    let rHi := Nat.land (Nat.shiftRight w1 5) 1
    let ruleTag := Nat.lor rLo (Nat.shiftLeft rHi 2)
    let mask8 := Nat.land (Nat.shiftRight w1 6) 255
    let x : Int := (ux : Int) - 16
    let y : Int := (uy : Int) - 16
    match t with
    | 0 => none
    | t' + 1 =>
      let lk := lookupCellLit dV dK vm iv normCell
      match lk fid t' (x - 1) (y - 1), lk fid t' x (y - 1), lk fid t' (x + 1) (y - 1),
            lk fid t' (x - 1) y,       lk fid t' (x + 1) y,
            lk fid t' (x - 1) (y + 1), lk fid t' x (y + 1), lk fid t' (x + 1) (y + 1),
            lk fid t' x y,             lk fid (t' + 1) x y with
      | some n0, some n1, some n2, some n3, some n4, some n5, some n6, some n7, some ctr, some nxt =>
        match buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
        | none => none
        | some cl => loadCoreClauses dC dV dK vm iv normCell n (cid + 1) (trieSet dC db cid cl) s2
      | _, _, _, _, _, _, _, _, _, _ => none

theorem loadCoreClauses_sound (dC dV dK : Nat) (vm : LratTrie (Nat × Nat × Int × Int)) (iv : LratTrie Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool)
    (hnorm : ∀ fid t x y,
      let (fid', t', x', y', negB) := normCell fid t x y
      trueGrid fid t (x, y) = if negB then !(trueGrid fid' t' (x', y')) else trueGrid fid' t' (x', y'))
    (n cid : Nat) (db db' : LratTrie (List Nat)) (s s' : U16Stream)
    (hdb : satDB (metaAssign dV vm trueGrid) dC db)
    (hload : loadCoreClauses dC dV dK vm iv normCell n cid db s = some (db', s')) :
    satDB (metaAssign dV vm trueGrid) dC db' := by
  induction n generalizing cid db s with
  | zero =>
    simp only [loadCoreClauses, Option.some.injEq, Prod.mk.injEq] at hload
    rw [← hload.1]; exact hdb
  | succ k ih =>
    simp only [loadCoreClauses] at hload
    generalize h1 : nextU16 s = p1 at hload; rcases p1 with ⟨w0, s1⟩
    generalize h2 : nextU16 s1 = p2 at hload; rcases p2 with ⟨w1, s2⟩
    dsimp only at hload
    cases ht : Nat.land (Nat.shiftRight w0 5) 15 with
    | zero => rw [ht] at hload; cases hload
    | succ t' =>
      rw [ht] at hload; dsimp only at hload
      generalize hfid : Nat.land w0 31 = fid at hload
      generalize hx : ((Nat.land (Nat.shiftRight w0 9) 31 : Nat) : Int) - 16 = x at hload
      generalize hy : ((Nat.land w1 31 : Nat) : Int) - 16 = y at hload
      generalize hrt : Nat.lor (Nat.land (Nat.shiftRight w0 14) 3) (Nat.shiftLeft (Nat.land (Nat.shiftRight w1 5) 1) 2) = ruleTag at hload
      generalize hm8 : Nat.land (Nat.shiftRight w1 6) 255 = mask8 at hload
      cases hn0 : lookupCellLit dV dK vm iv normCell fid t' (x - 1) (y - 1) with
      | none => rw [hn0] at hload; cases hload
      | some n0 =>
      cases hn1 : lookupCellLit dV dK vm iv normCell fid t' x (y - 1) with
      | none => rw [hn0, hn1] at hload; cases hload
      | some n1 =>
      cases hn2 : lookupCellLit dV dK vm iv normCell fid t' (x + 1) (y - 1) with
      | none => rw [hn0, hn1, hn2] at hload; cases hload
      | some n2 =>
      cases hn3 : lookupCellLit dV dK vm iv normCell fid t' (x - 1) y with
      | none => rw [hn0, hn1, hn2, hn3] at hload; cases hload
      | some n3 =>
      cases hn4 : lookupCellLit dV dK vm iv normCell fid t' (x + 1) y with
      | none => rw [hn0, hn1, hn2, hn3, hn4] at hload; cases hload
      | some n4 =>
      cases hn5 : lookupCellLit dV dK vm iv normCell fid t' (x - 1) (y + 1) with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5] at hload; cases hload
      | some n5 =>
      cases hn6 : lookupCellLit dV dK vm iv normCell fid t' x (y + 1) with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6] at hload; cases hload
      | some n6 =>
      cases hn7 : lookupCellLit dV dK vm iv normCell fid t' (x + 1) (y + 1) with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7] at hload; cases hload
      | some n7 =>
      cases hctr : lookupCellLit dV dK vm iv normCell fid t' x y with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr] at hload; cases hload
      | some ctr =>
      cases hnxt : lookupCellLit dV dK vm iv normCell fid (t' + 1) x y with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hload; cases hload
      | some nxt =>
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hload
      dsimp only at hload
      cases hcl : buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
      | none => rw [hcl] at hload; cases hload
      | some cl =>
        rw [hcl] at hload; dsimp only at hload
        have hsat_cl : satClause (metaAssign dV vm trueGrid) cl := by
          apply buildB3S23Clause_sound _ n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 cl _ hcl
          have e0 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x - 1) (y - 1) n0 hn0
          have e1 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' x (y - 1) n1 hn1
          have e2 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x + 1) (y - 1) n2 hn2
          have e3 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x - 1) y n3 hn3
          have e4 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x + 1) y n4 hn4
          have e5 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x - 1) (y + 1) n5 hn5
          have e6 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' x (y + 1) n6 hn6
          have e7 := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' (x + 1) (y + 1) n7 hn7
          have ec := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid t' x y ctr hctr
          have en := lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm fid (t' + 1) x y nxt hnxt
          rw [e0, e1, e2, e3, e4, e5, e6, e7, ec, en, hstep_true]
          unfold step liveNeighbors coordAdd; dsimp only
          have cxm : x + -1 = x - 1 := by omega
          have cx0 : x + 0 = x := by omega
          have cym : y + -1 = y - 1 := by omega
          have cy0 : y + 0 = y := by omega
          rw [cxm, cx0, cym, cy0]
          congr 1; omega
        apply ih (cid + 1) (trieSet dC db cid cl) s2 _ hload
        intro j c hj
        rcases trieGet_set_mem dC db cid j cl c hj with rfl | hold
        · exact hsat_cl
        · exact hdb j c hold

/-- 一站式零-Tseitin 纯内核 LRAT 验证入口：
    1. 加载 `nVars` 条变量元数据构建 `vm` / `iv`；
    2. 查出目标单元 `(0, T, gx, gy)` 的文字作为 1 号子句 `GOAL`；
    3. 构造式加载 `nCore` 条 B3/S23 素蕴涵子句（编号 `2 .. nCore + 1`）；
    4. 运行 `nSteps` 步紧致位流纯 RUP 推导直至得出空子句 `[]`！ -/
def verifyZeroTseitinLRAT (dC dV dK T : Nat) (gx gy : Int)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool)
    (nVars nCore nSteps : Nat)
    (varChunks coreChunks lratChunks : List Nat) : Bool :=
  let (vm, iv, _) := loadVarMeta dV dK nVars .leaf .leaf ⟨0, 0, varChunks⟩
  match lookupCellLit dV dK vm iv normCell 0 T gx gy with
  | none => false
  | some goalLit =>
    let db1 := trieSet dC .leaf 1 [goalLit]
    match loadCoreClauses dC dV dK vm iv normCell nCore 2 db1 ⟨0, 0, coreChunks⟩ with
    | none => false
    | some (dbInit, _) =>
      runPackedLRAT dC nSteps dbInit ⟨0, 0, lratChunks⟩

/-- **通用纯内核零-Tseitin LRAT 主可靠性定理（零占位、零自定义公理）**：
    对任意演化族 `trueGrid`（每个轨道满足 B3/S23 步进 `step`）与任意保真坐标规范化映射 `normCell`，
    若目标格点 `trueGrid 0 T (gx, gy) = true` 且 `verifyZeroTseitinLRAT ... = true`，则推出 `False`！ -/
theorem verifyZeroTseitinLRAT_sound (dC dV dK T : Nat) (gx gy : Int)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normCell : Nat → Nat → Int → Int → Nat × Nat × Int × Int × Bool)
    (hnorm : ∀ fid t x y,
      let (fid', t', x', y', negB) := normCell fid t x y
      trueGrid fid t (x, y) = if negB then !(trueGrid fid' t' (x', y')) else trueGrid fid' t' (x', y'))
    (hgoal : trueGrid 0 T (gx, gy) = true)
    (nVars nCore nSteps : Nat)
    (varChunks coreChunks lratChunks : List Nat)
    (hver : verifyZeroTseitinLRAT dC dV dK T gx gy normCell nVars nCore nSteps varChunks coreChunks lratChunks = true) :
    False := by
  unfold verifyZeroTseitinLRAT at hver
  generalize hvm_eq : loadVarMeta dV dK nVars .leaf .leaf ⟨0, 0, varChunks⟩ = loaded at hver
  rcases loaded with ⟨vm, iv, _⟩
  dsimp only at hver
  cases hgl : lookupCellLit dV dK vm iv normCell 0 T gx gy with
  | none => rw [hgl] at hver; cases hver
  | some goalLit =>
    rw [hgl] at hver; dsimp only at hver
    have hsat1 : satDB (metaAssign dV vm trueGrid) dC (trieSet dC .leaf 1 [goalLit]) := by
      intro j c hj
      rcases trieGet_set_mem dC .leaf 1 j [goalLit] c hj with rfl | hleaf
      · refine ⟨goalLit, List.Mem.head _, ?_⟩
        rw [lookupCellLit_sound dV dK vm iv trueGrid normCell hnorm 0 T gx gy goalLit hgl, hgoal]
      · rw [trieGet_leaf] at hleaf; cases hleaf
    cases hld : loadCoreClauses dC dV dK vm iv normCell nCore 2 (trieSet dC .leaf 1 [goalLit]) ⟨0, 0, coreChunks⟩ with
    | none => rw [hld] at hver; cases hver
    | some res =>
      rw [hld] at hver; dsimp only at hver
      rcases res with ⟨dbInit, sRem⟩
      dsimp only at hver
      have hsatInit := loadCoreClauses_sound dC dV dK vm iv trueGrid hstep_true normCell hnorm
        nCore 2 _ dbInit _ sRem hsat1 hld
      exact runPackedLRAT_sound (metaAssign dV vm trueGrid) dC nSteps dbInit ⟨0, 0, lratChunks⟩ hsatInit hver

end IceNineLife
