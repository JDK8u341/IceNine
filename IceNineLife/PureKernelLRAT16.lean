/-
  IceNineLife/PureKernelLRAT16.lean

  高速零-Tseitin 纯内核 LRAT（纯 RUP）验证引擎（固定深度 16 叉树 `T16_3`/`T16_4` +
  无装箱 50-bit 二级分块流 `U16S2` + 零 `Int` 纯 `Nat` 规范化 + 二叉树燃料）：

  相比 `PureKernelLRAT.lean` 中的通用二进制前缀树版本，本引擎专为大规模纯内核 `rfl`
  验证（数千核心子句、数千步 RUP 归结、默认 `maxHeartbeats` / `maxRecDepth`）优化：
  1. `T16_3`（深 3、4,096 槽）与 `T16_4`（深 4、65,536 槽）：严格自底向上 `t16Put` +
     `forceT16` 强制求值，彻底杜绝惰性 thunk 堆积；
  2. `U16S2`：每块打包 3 个 16-bit 字 + 2-bit 长度（共 50 bit < 2^63，Lean 内核零 GMP
     堆分配），二级 64 元分块杜绝大字面量列表的 O(N²) 繁化开销；
  3. 零 `iv` 反向树 + 纯 `Nat` 无符号移位坐标 `(ux, uy) = (x+16, y+16)` 规范化映射 `normU`；
  4. 支持任意多条目标单元子句（如 `p2` 单格活/死双相目标 `GOAL_A1` + `GOAL_B0`）与二叉树燃料
     `loadVarPow` / `loadCorePow` / `runLratPow`（递归深度 ≤ 12），主定理
     `verifyZeroTseitinLRAT16_sound` 无条件推出 `False`！
-/

import IceNineLife.PureKernelLRAT

namespace IceNineLife

/-! ### 第一部分：严格自底向上固定深度 16 叉树 `T16` / `T16_3` / `T16_4` -/

inductive T16 (α : Type) where
  | empty
  | node (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α)

def t16Get {α : Type} (dflt : α) (t : T16 α) (i : Nat) : α :=
  match t with
  | .empty => dflt
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | _ => a15

def t16Put {α : Type} (dflt : α) (t : T16 α) (i : Nat) (v : α) : T16 α :=
  match t with
  | .empty =>
    match i with
    | 0 => .node v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 1 => .node dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 2 => .node dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 3 => .node dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 4 => .node dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 5 => .node dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 6 => .node dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt dflt
    | 7 => .node dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt dflt
    | 8 => .node dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt dflt
    | 9 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt dflt
    | 10 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt dflt
    | 11 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt dflt
    | 12 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt dflt
    | 13 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt dflt
    | 14 => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v dflt
    | _  => .node dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt dflt v
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    match i with
    | 0 => .node v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 1 => .node a0 v a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 2 => .node a0 a1 v a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 3 => .node a0 a1 a2 v a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 4 => .node a0 a1 a2 a3 v a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 5 => .node a0 a1 a2 a3 a4 v a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 6 => .node a0 a1 a2 a3 a4 a5 v a7 a8 a9 a10 a11 a12 a13 a14 a15
    | 7 => .node a0 a1 a2 a3 a4 a5 a6 v a8 a9 a10 a11 a12 a13 a14 a15
    | 8 => .node a0 a1 a2 a3 a4 a5 a6 a7 v a9 a10 a11 a12 a13 a14 a15
    | 9 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 v a10 a11 a12 a13 a14 a15
    | 10 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v a11 a12 a13 a14 a15
    | 11 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v a12 a13 a14 a15
    | 12 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v a13 a14 a15
    | 13 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v a14 a15
    | 14 => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v a15
    | _  => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 v

def forceT16 {α β : Type} (t : T16 α) (k : T16 α → β) : β :=
  match t with
  | .empty => k .empty
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    k (.node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)

theorem forceT16_eq {α β : Type} (t : T16 α) (k : T16 α → β) : forceT16 t k = k t := by
  cases t <;> rfl

abbrev T16_3 (α : Type) := T16 (T16 (T16 (Option α)))
abbrev T16_4 (α : Type) := T16 (T16 (T16 (T16 (Option α))))

def t16Get3 {α : Type} (t : T16_3 α) (k : Nat) : Option α :=
  let t1 := t16Get .empty t (Nat.land (Nat.shiftRight k 8) 15)
  let t2 := t16Get .empty t1 (Nat.land (Nat.shiftRight k 4) 15)
  t16Get none t2 (Nat.land k 15)

def t16Set3 {α : Type} (t : T16_3 α) (k : Nat) (x : α) : T16_3 α :=
  lratLetS (Nat.land (Nat.shiftRight k 8) 15) fun i0 =>
  lratLetS (Nat.land (Nat.shiftRight k 4) 15) fun i1 =>
  lratLetS (Nat.land k 15) fun i2 =>
  forceT16 (t16Get .empty t i0) fun t1 =>
  forceT16 (t16Get .empty t1 i1) fun t2 =>
  forceT16 (t16Put none t2 i2 (some x)) fun t2n =>
  forceT16 (t16Put .empty t1 i1 t2n) fun t1n =>
  t16Put .empty t i0 t1n

def t16Get4 {α : Type} (t : T16_4 α) (k : Nat) : Option α :=
  let t1 := t16Get .empty t (Nat.land (Nat.shiftRight k 12) 15)
  let t2 := t16Get .empty t1 (Nat.land (Nat.shiftRight k 8) 15)
  let t3 := t16Get .empty t2 (Nat.land (Nat.shiftRight k 4) 15)
  t16Get none t3 (Nat.land k 15)

def t16Set4 {α : Type} (t : T16_4 α) (k : Nat) (x : α) : T16_4 α :=
  lratLetS (Nat.land (Nat.shiftRight k 12) 15) fun i0 =>
  lratLetS (Nat.land (Nat.shiftRight k 8) 15) fun i1 =>
  lratLetS (Nat.land (Nat.shiftRight k 4) 15) fun i2 =>
  lratLetS (Nat.land k 15) fun i3 =>
  forceT16 (t16Get .empty t i0) fun t1 =>
  forceT16 (t16Get .empty t1 i1) fun t2 =>
  forceT16 (t16Get .empty t2 i2) fun t3 =>
  forceT16 (t16Put none t3 i3 (some x)) fun t3n =>
  forceT16 (t16Put .empty t2 i2 t3n) fun t2n =>
  forceT16 (t16Put .empty t1 i1 t2n) fun t1n =>
  t16Put .empty t i0 t1n

private theorem land15_lt_16 (n : Nat) : Nat.land n 15 < 16 := by
  have h : (n &&& 15) ≤ 15 := Nat.and_le_right
  change (n &&& 15) < 16
  omega

theorem t16Get_put_eq {α : Type} (dflt : α) (t : T16 α) (i : Nat) (v : α) (hi : i < 16) :
    t16Get dflt (t16Put dflt t i v) i = v := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
            i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  cases t <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem t16Get_put_ne {α : Type} (dflt : α) (t : T16 α) (i j : Nat) (v : α)
    (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    t16Get dflt (t16Put dflt t i v) j = t16Get dflt t j := by
  have hci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  have hcj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
             j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  cases t <;>
    rcases hci with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | rfl

theorem t16Get4_empty {α : Type} (j : Nat) : t16Get4 (.empty : T16_4 α) j = none := rfl

theorem t16Get4_set4_mem {α : Type} (t : T16_4 α) (k j : Nat) (x c : α)
    (h : t16Get4 (t16Set4 t k x) j = some c) :
    c = x ∨ t16Get4 t j = some c := by
  unfold t16Set4 at h
  simp only [lratLetS_eq, forceT16_eq] at h
  unfold t16Get4 at h ⊢
  dsimp only at h ⊢
  generalize hi0 : Nat.land (Nat.shiftRight k 12) 15 = i0 at h
  generalize hi1 : Nat.land (Nat.shiftRight k 8) 15 = i1 at h
  generalize hi2 : Nat.land (Nat.shiftRight k 4) 15 = i2 at h
  generalize hi3 : Nat.land k 15 = i3 at h
  generalize hj0 : Nat.land (Nat.shiftRight j 12) 15 = j0 at h ⊢
  generalize hj1 : Nat.land (Nat.shiftRight j 8) 15 = j1 at h ⊢
  generalize hj2 : Nat.land (Nat.shiftRight j 4) 15 = j2 at h ⊢
  generalize hj3 : Nat.land j 15 = j3 at h ⊢
  have li0 : i0 < 16 := hi0 ▸ land15_lt_16 _
  have li1 : i1 < 16 := hi1 ▸ land15_lt_16 _
  have li2 : i2 < 16 := hi2 ▸ land15_lt_16 _
  have li3 : i3 < 16 := hi3 ▸ land15_lt_16 _
  have lj0 : j0 < 16 := hj0 ▸ land15_lt_16 _
  have lj1 : j1 < 16 := hj1 ▸ land15_lt_16 _
  have lj2 : j2 < 16 := hj2 ▸ land15_lt_16 _
  have lj3 : j3 < 16 := hj3 ▸ land15_lt_16 _
  by_cases e0 : i0 = j0
  · subst e0
    rw [t16Get_put_eq T16.empty t i0 _ li0] at h
    by_cases e1 : i1 = j1
    · subst e1
      rw [t16Get_put_eq T16.empty _ i1 _ li1] at h
      by_cases e2 : i2 = j2
      · subst e2
        rw [t16Get_put_eq T16.empty _ i2 _ li2] at h
        by_cases e3 : i3 = j3
        · subst e3
          rw [t16Get_put_eq none _ i3 _ li3] at h
          cases h; exact Or.inl rfl
        · rw [t16Get_put_ne none _ i3 j3 _ li3 lj3 e3] at h
          exact Or.inr h
      · rw [t16Get_put_ne T16.empty _ i2 j2 _ li2 lj2 e2] at h
        exact Or.inr h
    · rw [t16Get_put_ne T16.empty _ i1 j1 _ li1 lj1 e1] at h
      exact Or.inr h
  · rw [t16Get_put_ne T16.empty t i0 j0 _ li0 lj0 e0] at h
    exact Or.inr h

/-! ### 第二部分：无装箱 50-bit 二级分块流 `U16S2` -/

/-- 无装箱 50-bit 二级分块流：每个 `Nat` 存放 2-bit 字数 `∈ {1,2,3}` + 至多 3 个 16-bit 字，
    严格小于 `2^50 < 2^63`（零 GMP 堆分配），外层以 64 元子列表分块避免大字面量繁化开销。 -/
structure U16S2 where
  cur : Nat
  rem : Nat
  rest : List Nat
  blocks : List (List Nat)

def nextU16S (s : U16S2) : Nat × U16S2 :=
  match s with
  | ⟨cur, n + 1, rest, blks⟩ =>
    (Nat.land cur 0xFFFF, ⟨Nat.shiftRight cur 16, n, rest, blks⟩)
  | ⟨_, 0, c :: cs, blks⟩ =>
    match Nat.land c 3 with
    | n + 1 =>
      let body := Nat.shiftRight c 2
      (Nat.land body 0xFFFF, ⟨Nat.shiftRight body 16, n, cs, blks⟩)
    | 0 => (0, ⟨0, 0, cs, blks⟩)
  | ⟨_, 0, [], b :: bs⟩ =>
    match b with
    | [] => (0, ⟨0, 0, [], bs⟩)
    | c :: cs =>
      match Nat.land c 3 with
      | n + 1 =>
        let body := Nat.shiftRight c 2
        (Nat.land body 0xFFFF, ⟨Nat.shiftRight body 16, n, cs, bs⟩)
      | 0 => (0, ⟨0, 0, cs, bs⟩)
  | ⟨_, 0, [], []⟩ => (0, ⟨0, 0, [], []⟩)

def withU16S {α : Type} (s : U16S2) (k : Nat → U16S2 → α) : α :=
  match s with
  | ⟨cur, n + 1, rest, blks⟩ =>
    lratLetS (Nat.land cur 0xFFFF) fun w =>
    lratLetS (Nat.shiftRight cur 16) fun cur2 =>
    k w ⟨cur2, n, rest, blks⟩
  | ⟨_, 0, c :: cs, blks⟩ =>
    match Nat.land c 3 with
    | n + 1 =>
      lratLetS (Nat.shiftRight c 2) fun body =>
      lratLetS (Nat.land body 0xFFFF) fun w =>
      lratLetS (Nat.shiftRight body 16) fun cur2 =>
      k w ⟨cur2, n, cs, blks⟩
    | 0 => k 0 ⟨0, 0, cs, blks⟩
  | ⟨_, 0, [], b :: bs⟩ =>
    match b with
    | [] => k 0 ⟨0, 0, [], bs⟩
    | c :: cs =>
      match Nat.land c 3 with
      | n + 1 =>
        lratLetS (Nat.shiftRight c 2) fun body =>
        lratLetS (Nat.land body 0xFFFF) fun w =>
        lratLetS (Nat.shiftRight body 16) fun cur2 =>
        k w ⟨cur2, n, cs, bs⟩
      | 0 => k 0 ⟨0, 0, cs, bs⟩
  | ⟨_, 0, [], []⟩ => k 0 ⟨0, 0, [], []⟩

theorem withU16S_eq {α : Type} (s : U16S2) (k : Nat → U16S2 → α) :
    withU16S s k = k (nextU16S s).1 (nextU16S s).2 := by
  rcases s with ⟨cur, rem, rest, blks⟩
  cases rem with
  | succ n => simp only [withU16S, nextU16S, lratLetS_eq]
  | zero =>
    cases rest with
    | cons c cs =>
      simp only [withU16S, nextU16S]
      cases Nat.land c 3 <;> simp only [lratLetS_eq]
    | nil =>
      cases blks with
      | nil => rfl
      | cons b bs =>
        cases b with
        | nil => rfl
        | cons c cs =>
          simp only [withU16S, nextU16S]
          cases Nat.land c 3 <;> simp only [lratLetS_eq]

def readListU16S : Nat → U16S2 → List Nat × U16S2
  | 0, s => ([], s)
  | n + 1, s =>
    withU16S s fun x s1 =>
    match readListU16S n s1 with
    | (xs, s2) => (x :: xs, s2)

/-! ### 第三部分：`T16_4` 子句库 RUP 可靠性与二叉树燃料执行器 -/

def satDB4 (σ : Nat → Bool) (db : T16_4 (List Nat)) : Prop :=
  ∀ k c, t16Get4 db k = some c → satClause σ c

def rupHints4 (db : T16_4 (List Nat)) (fMask : Nat) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match t16Get4 db hid with
    | none => false
    | some c =>
      match unitScan fMask none c with
      | none => false
      | some none => true
      | some (some u) =>
        lratLetS (Nat.lor fMask (Nat.shiftLeft 1 (Nat.xor u 1))) fun fMask2 =>
        rupHints4 db fMask2 rest

theorem rupHints4_sound (σ : Nat → Bool) (db : T16_4 (List Nat))
    (hdb : satDB4 σ db) (fMask : Nat) (hm : maskSound σ fMask)
    (hints : List Nat) (hrup : rupHints4 db fMask hints = true) : False := by
  induction hints generalizing fMask with
  | nil => cases hrup
  | cons hid rest ih =>
    simp only [rupHints4] at hrup
    cases hget : t16Get4 db hid with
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

inductive LratState16 where
  | fail
  | done
  | cont (rem : Nat) (db : T16_4 (List Nat)) (s : U16S2)

def runLratStep16 (db : T16_4 (List Nat)) (s : U16S2) : LratState16 :=
  withU16S s fun cid s1 =>
  withU16S s1 fun nLits s2 =>
  match readListU16S nLits s2 with
  | (lits, s3) =>
    withU16S s3 fun nHints s4 =>
    match readListU16S nHints s4 with
    | (hints, s5) =>
      lratLetS (addFalses 0 lits) fun fMask0 =>
      match rupHints4 db fMask0 hints with
      | false => .fail
      | true =>
        match lits with
        | [] => .done
        | _ => forceT16 (t16Set4 db cid lits) fun db2 => .cont 0 db2 s5

theorem runLratStep16_sound (σ : Nat → Bool) (db : T16_4 (List Nat)) (s : U16S2)
    (hdb : satDB4 σ db) :
    match runLratStep16 db s with
    | .fail => True
    | .done => False
    | .cont _ db2 _ => satDB4 σ db2 := by
  unfold runLratStep16
  simp only [withU16S_eq]
  generalize hcid : (nextU16S s).1 = cid
  generalize hs1 : (nextU16S s).2 = s1
  generalize hnl : (nextU16S s1).1 = nLits
  generalize hs2 : (nextU16S s1).2 = s2
  generalize hrl : readListU16S nLits s2 = pL
  rcases pL with ⟨lits, s3⟩
  generalize hnh : (nextU16S s3).1 = nHints
  generalize hs4 : (nextU16S s3).2 = s4
  generalize hrh : readListU16S nHints s4 = pH
  rcases pH with ⟨hints, s5⟩
  dsimp only
  rw [lratLetS_eq]
  cases hrup : rupHints4 db (addFalses 0 lits) hints with
  | false => trivial
  | true =>
    have hsat_lits : satClause σ lits := by
      by_cases hs : satClause σ lits
      · exact hs
      · exfalso
        exact rupHints4_sound σ db hdb (addFalses 0 lits)
          (addFalses_sound σ lits 0 (maskSound_zero σ) hs) hints hrup
    cases lits with
    | nil => rcases hsat_lits with ⟨l, hl, _⟩; cases hl
    | cons a rest =>
      dsimp only
      rw [forceT16_eq]
      intro j c hj
      rcases t16Get4_set4_mem db cid j (a :: rest) c hj with rfl | hold
      · exact hsat_lits
      · exact hdb j c hold

/-- 二叉树燃料 LRAT 执行器：深度 `k` 可执行至多 `2^k` 步而内核递归深度仅为 `k ≤ 12`。 -/
def runLratPow16 : Nat → Nat → T16_4 (List Nat) → U16S2 → LratState16
  | _, 0, db, s => .cont 0 db s
  | 0, n + 1, db, s =>
    match runLratStep16 db s with
    | .fail => .fail
    | .done => .done
    | .cont _ db2 s2 => .cont n db2 s2
  | k + 1, n, db, s =>
    match runLratPow16 k n db s with
    | .fail => .fail
    | .done => .done
    | .cont 0 db1 s1 => .cont 0 db1 s1
    | .cont n1 db1 s1 => runLratPow16 k n1 db1 s1

theorem runLratPow16_sound (σ : Nat → Bool) (k n : Nat) (db : T16_4 (List Nat)) (s : U16S2)
    (hdb : satDB4 σ db) :
    match runLratPow16 k n db s with
    | .fail => True
    | .done => False
    | .cont _ db2 _ => satDB4 σ db2 := by
  induction k generalizing n db s with
  | zero =>
    cases n with
    | zero => exact hdb
    | succ n' =>
      simp only [runLratPow16]
      have hs := runLratStep16_sound σ db s hdb
      cases hst : runLratStep16 db s with
      | fail => trivial
      | done => rw [hst] at hs; exact hs
      | cont _ db2 s2 => rw [hst] at hs; exact hs
  | succ k ih =>
    cases n with
    | zero => exact hdb
    | succ n' =>
      simp only [runLratPow16]
      have h1 := ih (n' + 1) db s hdb
      cases hr1 : runLratPow16 k (n' + 1) db s with
      | fail => trivial
      | done => rw [hr1] at h1; exact h1
      | cont rem1 db1 s1 =>
        rw [hr1] at h1
        cases rem1 with
        | zero => exact h1
        | succ m => exact ih (m + 1) db1 s1 h1

/-! ### 第四部分：零 `iv` 纯 `Nat` 自认证变量/核心子句加载与通用多目标主定理 -/

/-- 纯 `Nat` 19-bit 紧致格点键：`fid` (5b) | `t` (4b) | `ux = x+16` (5b) | `uy = y+16` (5b)。 -/
def packKeyU (fid t ux uy : Nat) : Nat :=
  Nat.lor fid (Nat.lor (Nat.shiftLeft t 5) (Nat.lor (Nat.shiftLeft ux 9) (Nat.shiftLeft uy 14)))

theorem unpack_packKeyU (fid t ux uy : Nat)
    (hf : fid < 32) (ht : t < 16) (hx : ux < 32) (hy : uy < 32) :
    Nat.land (packKeyU fid t ux uy) 31 = fid ∧
    Nat.land (Nat.shiftRight (packKeyU fid t ux uy) 5) 15 = t ∧
    Nat.land (Nat.shiftRight (packKeyU fid t ux uy) 9) 31 = ux ∧
    Nat.land (Nat.shiftRight (packKeyU fid t ux uy) 14) 31 = uy := by
  have hlt : ∀ (n m k : Nat), n < 2 ^ m → m ≤ k → n.testBit k = false := fun n m k hn hm =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega : 0 < 2) hm))
  have h31 : ∀ k, (31 : Nat).testBit k = decide (k < 5) := fun k => by
    by_cases hk : k < 5
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hlt 31 5 k (by omega) (by omega), decide_eq_false hk]
  have h15 : ∀ k, (15 : Nat).testBit k = decide (k < 4) := fun k => by
    by_cases hk : k < 4
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    · rw [hlt 15 4 k (by omega) (by omega), decide_eq_false hk]
  have hpk : ∀ i, (packKeyU fid t ux uy).testBit i =
      (fid.testBit i || (decide (5 ≤ i) && t.testBit (i - 5)) ||
       (decide (9 ≤ i) && ux.testBit (i - 9)) || (decide (14 ≤ i) && uy.testBit (i - 14))) := by
    intro i; unfold packKeyU
    change (fid ||| ((t <<< 5) ||| ((ux <<< 9) ||| (uy <<< 14)))).testBit i = _
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    change (packKeyU fid t ux uy &&& 31).testBit k = fid.testBit k
    rw [Nat.testBit_and, h31, hpk]
    by_cases hk : k < 5
    · have h5 : ¬(5 ≤ k) := by omega
      have h9 : ¬(9 ≤ k) := by omega
      have h14 : ¬(14 ≤ k) := by omega
      simp [hk, h5, h9, h14]
    · simp [hk, hlt fid 5 k hf (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    change ((packKeyU fid t ux uy >>> 5) &&& 15).testBit k = t.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h15, hpk]
    by_cases hk : k < 4
    · have hf0 : fid.testBit (5 + k) = false := hlt fid 5 (5 + k) hf (by omega)
      have h5 : 5 ≤ 5 + k := by omega
      have h9 : ¬(9 ≤ 5 + k) := by omega
      have h14 : ¬(14 ≤ 5 + k) := by omega
      have hsub : 5 + k - 5 = k := by omega
      simp [hk, hf0, h5, h9, h14, hsub]
    · simp [hk, hlt t 4 k ht (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    change ((packKeyU fid t ux uy >>> 9) &&& 31).testBit k = ux.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h31, hpk]
    by_cases hk : k < 5
    · have hf0 : fid.testBit (9 + k) = false := hlt fid 5 (9 + k) hf (by omega)
      have ht0 : t.testBit (9 + k - 5) = false := hlt t 4 (9 + k - 5) ht (by omega)
      have h9 : 9 ≤ 9 + k := by omega
      have h14 : ¬(14 ≤ 9 + k) := by omega
      have hsub : 9 + k - 9 = k := by omega
      simp [hk, hf0, ht0, h9, h14, hsub]
    · simp [hk, hlt ux 5 k hx (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    change ((packKeyU fid t ux uy >>> 14) &&& 31).testBit k = uy.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h31, hpk]
    by_cases hk : k < 5
    · have hf0 : fid.testBit (14 + k) = false := hlt fid 5 (14 + k) hf (by omega)
      have ht0 : t.testBit (14 + k - 5) = false := hlt t 4 (14 + k - 5) ht (by omega)
      have hx0 : ux.testBit (14 + k - 9) = false := hlt ux 5 (14 + k - 9) hx (by omega)
      have h14 : 14 ≤ 14 + k := by omega
      have hsub : 14 + k - 14 = k := by omega
      simp [hk, hf0, ht0, hx0, h14, hsub]
    · simp [hk, hlt uy 5 k hy (by omega)]

def loadVarStep16 (vm : T16_3 Nat) (s : U16S2) : T16_3 Nat × U16S2 :=
  withU16S s fun w0 s1 =>
  withU16S s1 fun w1 s2 =>
  lratLetS (Nat.land w0 4095) fun v =>
  lratLetS (Nat.lor w1 (Nat.shiftLeft (Nat.shiftRight w0 12) 16)) fun key =>
  forceT16 (t16Set3 vm v key) fun vm2 => (vm2, s2)

def loadVarPow16 : Nat → Nat → T16_3 Nat → U16S2 → Nat × T16_3 Nat × U16S2
  | _, 0, vm, s => (0, vm, s)
  | 0, n + 1, vm, s => match loadVarStep16 vm s with | (vm2, s2) => (n, vm2, s2)
  | k + 1, n, vm, s =>
    match loadVarPow16 k n vm s with
    | (0, vm1, s1) => (0, vm1, s1)
    | (n1, vm1, s1) => loadVarPow16 k n1 vm1 s1

/-- 直接由 `vm : T16_3 Nat` 定义真实演化布尔赋值：不依赖 `loadVarPow16` 的正确性！ -/
def metaAssign16 (vm : T16_3 Nat) (trueGrid : Nat → Nat → Coord → Bool) (v : Nat) : Bool :=
  match t16Get3 vm v with
  | some key =>
    let fid := Nat.land key 31
    let t := Nat.land (Nat.shiftRight key 5) 15
    let ux := Nat.land (Nat.shiftRight key 9) 31
    let uy := Nat.land (Nat.shiftRight key 14) 31
    trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16)
  | none => false

/-- 零 `iv` 正向自认证文字核验器：直接核对 `vm[v] == (normU fid t ux uy).1`！ -/
def checkCellLit16 (vm : T16_3 Nat)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (fid t ux uy v : Nat) : Option Nat :=
  let (keyE, negB) := normU fid t ux uy
  match t16Get3 vm v with
  | none => none
  | some key =>
    match Nat.beq key keyE with
    | true => some (match negB with | true => 2 * v + 1 | false => 2 * v)
    | false => none

theorem checkCellLit16_sound (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (fid t ux uy v l : Nat) (hux : ux ≤ 31) (huy : uy ≤ 31)
    (hl : checkCellLit16 vm normU fid t ux uy v = some l) :
    evalLit (metaAssign16 vm trueGrid) l = trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) := by
  have hn := hnormU fid t ux uy hux huy
  unfold checkCellLit16 at hl
  dsimp only at hl hn
  generalize hnu : normU fid t ux uy = nu at hl hn
  rcases nu with ⟨keyE, negB⟩
  dsimp only at hl hn
  cases hget : t16Get3 vm v with
  | none => rw [hget] at hl; cases hl
  | some key =>
    rw [hget] at hl; dsimp only at hl
    cases hbeq : Nat.beq key keyE with
    | false => rw [hbeq] at hl; cases hl
    | true =>
      rw [hbeq] at hl
      have hkk : key = keyE := Nat.beq_eq.mp hbeq
      subst hkk
      cases hl
      cases negB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
        rw [evalLit_pos, metaAssign16, hget, hn]
      · simp only [↓reduceIte] at hn ⊢
        rw [evalLit_neg, metaAssign16, hget, hn]

/-- 多目标单元子句加载器：每条目标 `(fid, t, ux, uy, targetVal, v)` 核验文字并写入 `db`。 -/
def loadGoals16 (vm : T16_3 Nat)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool) :
    Nat → T16_4 (List Nat) → List (Nat × Nat × Nat × Nat × Bool × Nat) → Option (Nat × T16_4 (List Nat))
  | cid, db, [] => some (cid, db)
  | cid, db, (fid, t, ux, uy, targ, v) :: rest =>
    match Nat.ble ux 31 && Nat.ble uy 31 with
    | false => none
    | true =>
      match checkCellLit16 vm normU fid t ux uy v with
      | none => none
      | some l =>
        let lit := match targ with | true => l | false => Nat.xor l 1
        forceT16 (t16Set4 db cid [lit]) fun db2 =>
        loadGoals16 vm normU (cid + 1) db2 rest

theorem loadGoals16_sound (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (cid cid' : Nat) (db db' : T16_4 (List Nat))
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hld : loadGoals16 vm normU cid db goals = some (cid', db')) :
    satDB4 (metaAssign16 vm trueGrid) db' := by
  induction goals generalizing cid db with
  | nil =>
    simp only [loadGoals16, Option.some.injEq, Prod.mk.injEq] at hld
    rw [← hld.2]; exact hdb
  | cons g rest ih =>
    rcases g with ⟨fid, t, ux, uy, targ, v⟩
    simp only [loadGoals16] at hld
    cases hbd : (Nat.ble ux 31 && Nat.ble uy 31) with
    | false => rw [hbd] at hld; cases hld
    | true =>
      rw [hbd] at hld; dsimp only at hld
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
      cases hck : checkCellLit16 vm normU fid t ux uy v with
      | none => rw [hck] at hld; cases hld
      | some l =>
        rw [hck] at hld; dsimp only at hld
        rw [forceT16_eq] at hld
        have hl := checkCellLit16_sound vm trueGrid normU hnormU fid t ux uy v l hbd.1 hbd.2 hck
        have htg := hgoals fid t ux uy targ v (List.Mem.head _)
        cases targ
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [Nat.xor l 1] :=
            ⟨Nat.xor l 1, List.Mem.head _, by rw [evalLit_xor_one, hl, htg]; rfl⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [l] :=
            ⟨l, List.Mem.head _, by rw [hl, htg]⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold

def loadCoreStep16 (vm : T16_3 Nat)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (cid : Nat) (db : T16_4 (List Nat)) (s : U16S2) : Option (Nat × T16_4 (List Nat) × U16S2) :=
  withU16S s fun w0 s1 =>
  withU16S s1 fun w1 s2 =>
  withU16S s2 fun v0 s3 => withU16S s3 fun v1 s4 => withU16S s4 fun v2 s5 => withU16S s5 fun v3 s6 =>
  withU16S s6 fun v4 s7 => withU16S s7 fun v5 s8 => withU16S s8 fun v6 s9 => withU16S s9 fun v7 s10 =>
  withU16S s10 fun vc s11 => withU16S s11 fun vn s12 =>
  let fid := Nat.land w0 31
  let t := Nat.land (Nat.shiftRight w0 5) 15
  let ux := Nat.land (Nat.shiftRight w0 9) 31
  let rLo := Nat.land (Nat.shiftRight w0 14) 3
  let uy := Nat.land w1 31
  let rHi := Nat.land (Nat.shiftRight w1 5) 1
  let ruleTag := Nat.lor rLo (Nat.shiftLeft rHi 2)
  let mask8 := Nat.land (Nat.shiftRight w1 6) 255
  match Nat.ble 1 ux && Nat.ble ux 30 && Nat.ble 1 uy && Nat.ble uy 30 with
  | false => none
  | true =>
    match t with
    | 0 => none
    | t2 + 1 =>
      let ck := checkCellLit16 vm normU
      match ck fid t2 (ux - 1) (uy - 1) v0, ck fid t2 ux (uy - 1) v1, ck fid t2 (ux + 1) (uy - 1) v2,
            ck fid t2 (ux - 1) uy v3,       ck fid t2 (ux + 1) uy v4,
            ck fid t2 (ux - 1) (uy + 1) v5, ck fid t2 ux (uy + 1) v6, ck fid t2 (ux + 1) (uy + 1) v7,
            ck fid t2 ux uy vc,             ck fid (t2 + 1) ux uy vn with
      | some n0, some n1, some n2, some n3, some n4, some n5, some n6, some n7, some ctr, some nxt =>
        match buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
        | none => none
        | some cl => forceT16 (t16Set4 db cid cl) fun db2 => some (cid + 1, db2, s12)
      | _, _, _, _, _, _, _, _, _, _ => none

theorem loadCoreStep16_sound (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (cid cid2 : Nat) (db db2 : T16_4 (List Nat)) (s s2 : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hstep : loadCoreStep16 vm normU cid db s = some (cid2, db2, s2)) :
    satDB4 (metaAssign16 vm trueGrid) db2 := by
  unfold loadCoreStep16 at hstep
  simp only [withU16S_eq] at hstep
  generalize hw0 : (nextU16S s).1 = w0 at hstep
  generalize hs1 : (nextU16S s).2 = s1 at hstep
  generalize hw1 : (nextU16S s1).1 = w1 at hstep
  generalize hs2 : (nextU16S s1).2 = s2' at hstep
  generalize hv0 : (nextU16S s2').1 = v0 at hstep; generalize hs3 : (nextU16S s2').2 = s3 at hstep
  generalize hv1 : (nextU16S s3).1 = v1 at hstep; generalize hs4 : (nextU16S s3).2 = s4 at hstep
  generalize hv2 : (nextU16S s4).1 = v2 at hstep; generalize hs5 : (nextU16S s4).2 = s5 at hstep
  generalize hv3 : (nextU16S s5).1 = v3 at hstep; generalize hs6 : (nextU16S s5).2 = s6 at hstep
  generalize hv4 : (nextU16S s6).1 = v4 at hstep; generalize hs7 : (nextU16S s6).2 = s7 at hstep
  generalize hv5 : (nextU16S s7).1 = v5 at hstep; generalize hs8 : (nextU16S s7).2 = s8 at hstep
  generalize hv6 : (nextU16S s8).1 = v6 at hstep; generalize hs9 : (nextU16S s8).2 = s9 at hstep
  generalize hv7 : (nextU16S s9).1 = v7 at hstep; generalize hs10 : (nextU16S s9).2 = s10 at hstep
  generalize hvc : (nextU16S s10).1 = vc at hstep; generalize hs11 : (nextU16S s10).2 = s11 at hstep
  generalize hvn : (nextU16S s11).1 = vn at hstep; generalize hs12 : (nextU16S s11).2 = s12 at hstep
  generalize hfid : Nat.land w0 31 = fid at hstep
  generalize hux : Nat.land (Nat.shiftRight w0 9) 31 = ux at hstep
  generalize huy : Nat.land w1 31 = uy at hstep
  generalize hrt : Nat.lor (Nat.land (Nat.shiftRight w0 14) 3) (Nat.shiftLeft (Nat.land (Nat.shiftRight w1 5) 1) 2) = ruleTag at hstep
  generalize hm8 : Nat.land (Nat.shiftRight w1 6) 255 = mask8 at hstep
  cases hbd : (Nat.ble 1 ux && Nat.ble ux 30 && Nat.ble 1 uy && Nat.ble uy 30) with
  | false => rw [hbd] at hstep; cases hstep
  | true =>
    rw [hbd] at hstep; dsimp only at hstep
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
    rcases hbd with ⟨⟨⟨hux1, hux30⟩, huy1⟩, huy30⟩
    cases ht : Nat.land (Nat.shiftRight w0 5) 15 with
    | zero => rw [ht] at hstep; cases hstep
    | succ t2 =>
      rw [ht] at hstep; dsimp only at hstep
      cases hn0 : checkCellLit16 vm normU fid t2 (ux - 1) (uy - 1) v0 with
      | none => rw [hn0] at hstep; cases hstep
      | some n0 =>
      cases hn1 : checkCellLit16 vm normU fid t2 ux (uy - 1) v1 with
      | none => rw [hn0, hn1] at hstep; cases hstep
      | some n1 =>
      cases hn2 : checkCellLit16 vm normU fid t2 (ux + 1) (uy - 1) v2 with
      | none => rw [hn0, hn1, hn2] at hstep; cases hstep
      | some n2 =>
      cases hn3 : checkCellLit16 vm normU fid t2 (ux - 1) uy v3 with
      | none => rw [hn0, hn1, hn2, hn3] at hstep; cases hstep
      | some n3 =>
      cases hn4 : checkCellLit16 vm normU fid t2 (ux + 1) uy v4 with
      | none => rw [hn0, hn1, hn2, hn3, hn4] at hstep; cases hstep
      | some n4 =>
      cases hn5 : checkCellLit16 vm normU fid t2 (ux - 1) (uy + 1) v5 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5] at hstep; cases hstep
      | some n5 =>
      cases hn6 : checkCellLit16 vm normU fid t2 ux (uy + 1) v6 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6] at hstep; cases hstep
      | some n6 =>
      cases hn7 : checkCellLit16 vm normU fid t2 (ux + 1) (uy + 1) v7 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7] at hstep; cases hstep
      | some n7 =>
      cases hctr : checkCellLit16 vm normU fid t2 ux uy vc with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr] at hstep; cases hstep
      | some ctr =>
      cases hnxt : checkCellLit16 vm normU fid (t2 + 1) ux uy vn with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; cases hstep
      | some nxt =>
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; dsimp only at hstep
      cases hcl : buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
      | none => rw [hcl] at hstep; cases hstep
      | some cl =>
        rw [hcl] at hstep; dsimp only at hstep
        rw [forceT16_eq] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        have hsat_cl : satClause (metaAssign16 vm trueGrid) cl := by
          apply buildB3S23Clause_sound _ n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 cl _ hcl
          have e0 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux - 1) (uy - 1) v0 n0 (by omega) (by omega) hn0
          have e1 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 ux (uy - 1) v1 n1 (by omega) (by omega) hn1
          have e2 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux + 1) (uy - 1) v2 n2 (by omega) (by omega) hn2
          have e3 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux - 1) uy v3 n3 (by omega) (by omega) hn3
          have e4 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux + 1) uy v4 n4 (by omega) (by omega) hn4
          have e5 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux - 1) (uy + 1) v5 n5 (by omega) (by omega) hn5
          have e6 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 ux (uy + 1) v6 n6 (by omega) (by omega) hn6
          have e7 := checkCellLit16_sound vm trueGrid normU hnormU fid t2 (ux + 1) (uy + 1) v7 n7 (by omega) (by omega) hn7
          have ec := checkCellLit16_sound vm trueGrid normU hnormU fid t2 ux uy vc ctr (by omega) (by omega) hctr
          have en := checkCellLit16_sound vm trueGrid normU hnormU fid (t2 + 1) ux uy vn nxt (by omega) (by omega) hnxt
          rw [e0, e1, e2, e3, e4, e5, e6, e7, ec, en, hstep_true]
          unfold step liveNeighbors coordAdd; dsimp only
          have cxm : ((ux - 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + -1 := by omega
          have cx0 : ((ux : Int) - 16) + 0 = (ux : Int) - 16 := by omega
          have cxp : ((ux + 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + 1 := by omega
          have cym : ((uy - 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + -1 := by omega
          have cy0 : ((uy : Int) - 16) + 0 = (uy : Int) - 16 := by omega
          have cyp : ((uy + 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + 1 := by omega
          rw [cxm, cx0, cxp, cym, cy0, cyp]
          congr 1; omega
        rw [← hstep.2.1]
        intro j c hj
        rcases t16Get4_set4_mem db cid j cl c hj with rfl | hold
        · exact hsat_cl
        · exact hdb j c hold

def loadCorePow16 (vm : T16_3 Nat)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool) :
    Nat → Nat → Nat → T16_4 (List Nat) → U16S2 → Option (Nat × Nat × T16_4 (List Nat) × U16S2)
  | _, 0, cid, db, s => some (0, cid, db, s)
  | 0, n + 1, cid, db, s =>
    match loadCoreStep16 vm normU cid db s with
    | none => none
    | some (cid2, db2, s2) => some (n, cid2, db2, s2)
  | k + 1, n, cid, db, s =>
    match loadCorePow16 vm normU k n cid db s with
    | none => none
    | some (0, cid1, db1, s1) => some (0, cid1, db1, s1)
    | some (n1, cid1, db1, s1) => loadCorePow16 vm normU k n1 cid1 db1 s1

theorem loadCorePow16_sound (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (k n cid rem' cid' : Nat) (db db' : T16_4 (List Nat)) (s s' : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hload : loadCorePow16 vm normU k n cid db s = some (rem', cid', db', s')) :
    satDB4 (metaAssign16 vm trueGrid) db' := by
  induction k generalizing n cid rem' cid' db db' s s' with
  | zero =>
    cases n with
    | zero =>
      simp only [loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hload
      rw [← hload.2.2.1]; exact hdb
    | succ n' =>
      simp only [loadCorePow16] at hload
      cases hst : loadCoreStep16 vm normU cid db s with
      | none => rw [hst] at hload; cases hload
      | some res =>
        rw [hst] at hload; rcases res with ⟨cid2, db2, s2⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hload
        rw [← hload.2.2.1]
        exact loadCoreStep16_sound vm trueGrid hstep_true normU hnormU cid cid2 db db2 s s2 hdb hst
  | succ k ih =>
    cases n with
    | zero =>
      simp only [loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hload
      rw [← hload.2.2.1]; exact hdb
    | succ n' =>
      simp only [loadCorePow16] at hload
      cases hr1 : loadCorePow16 vm normU k (n' + 1) cid db s with
      | none => rw [hr1] at hload; cases hload
      | some res1 =>
        rw [hr1] at hload; rcases res1 with ⟨rem1, cid1, db1, s1⟩
        have hsat1 := ih (n' + 1) cid rem1 cid1 db db1 s s1 hdb hr1
        cases rem1 with
        | zero =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hload
          rw [← hload.2.2.1]; exact hsat1
        | succ m =>
          exact ih (m + 1) cid1 rem' cid' db1 db' s1 s' hsat1 hload

/-- 一站式高速 `T16_4` + 无装箱 50-bit 二级流零-Tseitin 纯内核 LRAT 验证入口。 -/
def verifyZeroTseitinLRAT16
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (kVars nVars kCore nCore kSteps nSteps : Nat)
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (varBlocks coreBlocks lratBlocks : List (List Nat)) : Bool :=
  match loadVarPow16 kVars nVars .empty ⟨0, 0, [], varBlocks⟩ with
  | (0, vm, _) =>
    match loadGoals16 vm normU 1 .empty goals with
    | none => false
    | some (nextCid, dbG) =>
      match loadCorePow16 vm normU kCore nCore nextCid dbG ⟨0, 0, [], coreBlocks⟩ with
      | some (0, _, dbInit, _) =>
        match runLratPow16 kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ with
        | .done => true
        | _ => false
      | _ => false
  | _ => false

/-- **通用高速纯内核零-Tseitin LRAT 主可靠性定理（`T16_4` + `U16S2`、零占位、零自定义公理）**：
    对任意演化族 `trueGrid`（每条轨道满足 B3/S23 步进 `step`）与纯 `Nat` 规范化映射 `normU`，
    若所有目标单元约束 `goals` 在 `trueGrid` 上均成立且 `verifyZeroTseitinLRAT16 ... = true`，
    则无条件推出矛盾 `False`！ -/
theorem verifyZeroTseitinLRAT16_sound
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (kVars nVars kCore nCore kSteps nSteps : Nat)
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (varBlocks coreBlocks lratBlocks : List (List Nat))
    (hver : verifyZeroTseitinLRAT16 normU kVars nVars kCore nCore kSteps nSteps goals varBlocks coreBlocks lratBlocks = true) :
    False := by
  unfold verifyZeroTseitinLRAT16 at hver
  generalize hvm : loadVarPow16 kVars nVars .empty ⟨0, 0, [], varBlocks⟩ = loaded at hver
  rcases loaded with ⟨remV, vm, sV⟩
  cases remV with
  | succ _ => simp only at hver; cases hver
  | zero =>
    simp only at hver
    cases hlg : loadGoals16 vm normU 1 .empty goals with
    | none => rw [hlg] at hver; cases hver
    | some pG =>
      rw [hlg] at hver; rcases pG with ⟨nextCid, dbG⟩
      simp only at hver
      have hsat0 : satDB4 (metaAssign16 vm trueGrid) .empty := fun j c hj => by
        rw [t16Get4_empty] at hj; cases hj
      have hsatG := loadGoals16_sound vm trueGrid normU hnormU goals hgoals 1 nextCid .empty dbG hsat0 hlg
      cases hlc : loadCorePow16 vm normU kCore nCore nextCid dbG ⟨0, 0, [], coreBlocks⟩ with
      | none => rw [hlc] at hver; cases hver
      | some pC =>
        rw [hlc] at hver; rcases pC with ⟨remC, cidC, dbInit, sC⟩
        cases remC with
        | succ _ => simp only at hver; cases hver
        | zero =>
          simp only at hver
          have hsatInit := loadCorePow16_sound vm trueGrid hstep_true normU hnormU
            kCore nCore nextCid 0 cidC dbG dbInit _ sC hsatG hlc
          have hrun := runLratPow16_sound (metaAssign16 vm trueGrid) kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ hsatInit
          cases hr : runLratPow16 kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ with
          | fail => rw [hr] at hver; cases hver
          | cont _ _ _ => rw [hr] at hver; cases hver
          | done => rw [hr] at hrun; exact hrun

end IceNineLife
