/-
  IceNineLife/Height2Annihilation.lean

  标准康威生命游戏（B3/S23）中任意长高度 ≤ 2（`N × 2`）与宽度 ≤ 2（`2 × N`）构型的
  **2 步全平面精确湮灭定理**（纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  核心机理：
  1. 在 `y = y₀, y₀ + 1` 上放置任意有限构型 `P`，在上下外侧放置 1 步自毁过挤带
     （`y = y₀-2, y₀-3, y₀+3, y₀+4` 全 1；`y = y₀-4, y₀+5` 为 `110110...`），
     并在紧邻行 `y = y₀ - 1` 与 `y = y₀ + 2` 上分别构造两条 1 维控制带 `b_bot(x)` 与 `b_top(x)`；
  2. 通过 16 态非确定有限自动机（NFA）的 **83 个极小自封闭子集不变式**（经 Lean 4 内核
     纯 `decide` 严格验证封闭性与 5 步一致回尾至状态 `12`），构造出与 `P` 匹配的 `b_bot` 与 `b_top`，
     使得第 1 步演化后：
     - `y ∉ {y₀, y₀ + 1}` 全平面归零；
     - 在 `y = y₀` 与 `y = y₀ + 1` 上，每连续 3 格内至多有 1 个活细胞；
  3. 由此第 1 步后全平面每个 3×3 闭邻域至多包含 `1 + 1 = 2` 个活细胞：
     死细胞至多见 2 活邻永不诞生，活细胞至多见 1 活邻必然死亡，**第 2 步全平面严格归零**！
  4. 结合已形式化的 5 细胞滑翔机，立即推出所有任意长高度 ≤ 2 与宽度 ≤ 2 构型：
     - 不存在任何超稳定构型（`no_height2_superstable_pattern`, `no_width2_superstable_pattern`）；
     - 全部满足原点任意晚时刻可重燃性 R（`height2_reignitable`, `width2_reignitable`）；
     - 不存在任何原点永久死核 D（`no_height2_deadCore`, `no_width2_deadCore`）。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.BlackHoleSuperstable
import IceNineLife.BlackHoleObstructions
import IceNineLife.DeadCoreAndObliteration

namespace IceNineLife

/-! ### 第一部分：16 态高度-2 控制带 NFA 与 83-子集极小自封闭不变式 -/

/-- 将 2 行列编码 `c ∈ {0, 1, 2, 3}` 解码为近行（bit 0）与远行（bit 1）布尔值。 -/
private def colNear (c : Nat) : Bool := (c % 2) == 1
private def colFar  (c : Nat) : Bool := ((c / 2) % 2) == 1

/-- 将 16 态编码 `st ∈ {0..15}` 解码为 `(bp, bc, qpp, qp)`。 -/
private def stBp  (st : Nat) : Bool := (st / 8) % 2 == 1
private def stBc  (st : Nat) : Bool := (st / 4) % 2 == 1
private def stQpp (st : Nat) : Bool := (st / 2) % 2 == 1
private def stQp  (st : Nat) : Bool := st % 2 == 1

private def mkSt (bp bc qpp qp : Bool) : Nat :=
  (if bp then 8 else 0) + (if bc then 4 else 0) + (if qpp then 2 else 0) + (if qp then 1 else 0)

/-- 单步控制带转移：给定连续三列 `pp, pc, pn ∈ {0..3}`、当前状态 `st ∈ {0..15}` 与新控制位 `bn`，
    若控制行 `y = -1` 死亡且近行存活位 `qcur` 满足与前两格无冲突（`qcur = true → ¬qp ∧ ¬qpp`），
    返回后继状态 `some nst`，否则返回 `none`。 -/
private def h2Step (pp pc pn st : Nat) (bn : Bool) : Option Nat :=
  let pp0 := colNear pp; let pp1 := colFar pp
  let pc0 := colNear pc; let pc1 := colFar pc
  let pn0 := colNear pn; let pn1 := colFar pn
  let bp  := stBp st;    let bc  := stBc st
  let qpp := stQpp st;   let qp  := stQp st
  if !(bp || bn || pp0 || pc0 || pn0) then
    none
  else
    let n0 := boolToNat pp0 + boolToNat pp1 + boolToNat pc1 +
              boolToNat pn0 + boolToNat pn1 +
              boolToNat bp + boolToNat bc + boolToNat bn
    let qcur := lifeRule pc0 n0
    if qcur && (qp || qpp) then none
    else some (mkSt bc bn qp qcur)

/-- 将状态列表经单列推进生成所有可达后继状态列表。 -/
private def h2AdvanceList (pp pc pn : Nat) (S : List Nat) : List Nat :=
  S.flatMap fun st =>
    (match h2Step pp pc pn st false with | some n => [n] | none => []) ++
    (match h2Step pp pc pn st true  with | some n => [n] | none => [])

private theorem mem_h2AdvanceList_iff (pp pc pn : Nat) (S : List Nat) (nst : Nat) :
    nst ∈ h2AdvanceList pp pc pn S ↔
      ∃ st ∈ S, ∃ bn : Bool, h2Step pp pc pn st bn = some nst := by
  simp only [h2AdvanceList, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨st, hst, h | h⟩
    · cases h0 : h2Step pp pc pn st false with
      | none => simp [h0] at h
      | some m =>
        simp only [h0, List.mem_singleton] at h
        subst h
        exact ⟨st, hst, false, h0⟩
    · cases h1 : h2Step pp pc pn st true with
      | none => simp [h1] at h
      | some m =>
        simp only [h1, List.mem_singleton] at h
        subst h
        exact ⟨st, hst, true, h1⟩
  · rintro ⟨st, hst, bn, hstep⟩
    refine ⟨st, hst, ?_⟩
    cases bn
    · left; simp [hstep]
    · right; simp [hstep]

/-- 判断列表 `A` 中每个元素都属于列表 `B`（布尔可执行版）。 -/
private def listSub (A B : List Nat) : Bool :=
  A.all (fun x => B.contains x)

private theorem listSub_spec {A B : List Nat} (h : listSub A B = true) :
    ∀ x ∈ A, x ∈ B := by
  intro x hx
  have h1 := List.all_eq_true.mp h x hx
  exact List.contains_iff_mem.mp h1

/-- 83 个极小自封闭状态子集表（按 16 对 `(pp, pc) ∈ {0..3}²` 索引）。 -/
private def goodMasks (pp pc : Nat) : List (List Nat) :=
  match pp, pc with
  | 0, 0 => [[0, 4, 10], [12], [8, 13], [0, 2, 4, 14]]
  | 0, 1 => [[1, 4, 8, 12], [6, 8, 12], [9, 12], [0, 4, 8, 13], [0, 5, 14], [0, 6, 10, 14]]
  | 0, 2 => [[8, 12], [9, 12], [0, 4, 13], [4, 12, 13], [0, 5, 14], [0, 6, 10, 14]]
  | 0, 3 => [[8, 12], [0, 4, 5, 9, 12], [1, 4, 10, 14], [2, 4, 6, 10, 14]]
  | 1, 0 => [[0, 4, 8], [0, 4, 10], [9, 12], [2, 9, 13], [0, 5, 8, 9, 13], [0, 2, 5, 12, 14], [1, 4, 6, 8, 12, 14]]
  | 1, 1 => [[0, 5, 12], [1, 4, 8, 12], [6, 8, 12], [9, 12], [1, 5, 8, 12, 14], [0, 1, 5, 9, 13, 14]]
  | 1, 2 => [[0, 5, 12], [1, 4, 8, 12], [6, 8, 12], [9, 12], [1, 5, 8, 12, 14], [0, 1, 5, 9, 13, 14]]
  | 1, 3 => [[0, 4, 8, 12], [1, 4, 8, 12], [6, 8, 12], [1, 5, 8, 12, 14], [1, 4, 5, 9, 10, 12, 14]]
  | 2, 0 => [[4, 12], [6, 8, 12], [2, 9, 12], [0, 5, 9, 12], [0, 5, 8, 12, 14], [4, 13, 14], [9, 12, 13, 14]]
  | 2, 1 => [[0, 4, 8, 12], [1, 4, 8, 12], [6, 8, 12], [0, 5, 8, 12, 14], [0, 5, 9, 10, 12, 14], [8, 9, 10, 12, 14]]
  | 2, 2 => [[0, 4, 8, 12], [1, 4, 8, 12], [4, 5, 8, 12], [6, 8, 12], [5, 8, 12, 14], [5, 10, 12, 14], [8, 10, 12, 14]]
  | 2, 3 => [[0, 4, 8, 12], [2, 6, 8, 12], [8, 10, 12, 14]]
  | 3, 0 => [[1, 4, 8, 12], [0, 4, 6, 8, 12], [1, 5, 9, 12], [0, 9, 12, 13], [2, 9, 12, 13], [4, 6, 8, 9, 12, 14]]
  | 3, 1 => [[0, 4, 8, 12], [1, 4, 8, 12], [4, 8, 9, 12], [1, 5, 6, 8, 9, 12, 14]]
  | 3, 2 => [[0, 4, 8, 12], [1, 4, 8, 12], [4, 8, 9, 12], [1, 5, 6, 8, 9, 12, 14]]
  | 3, 3 => [[0, 4, 8, 12], [1, 2, 4, 6, 8, 10, 12, 14]]
  | _, _ => []

/-- 核内可执行封闭性检验：对全部 16 对 `(pp, pc)`、83 个极小集合 `M` 及全部 4 种下一列 `pn`，
    推进后的集合 `h2AdvanceList pp pc pn M` 均包含 `goodMasks pc pn` 中的某个极小集合。 -/
private def checkClosedFor (pp pc : Nat) : Bool :=
  (goodMasks pp pc).all fun M =>
    ([0, 1, 2, 3] : List Nat).all fun pn =>
      let adv := h2AdvanceList pp pc pn M
      (goodMasks pc pn).any fun M' => listSub M' adv

private def checkClosedAll : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun pp =>
    ([0, 1, 2, 3] : List Nat).all fun pc =>
      checkClosedFor pp pc

private theorem checkClosedAll_true : checkClosedAll = true := by decide

/-- 核内可执行 5 步一致回尾检验：从 `goodMasks pp pc` 中任意极小集合出发，
    连续输入 5 个空列 `0` 后，状态 `12 = (1, 1, 0, 0)` 必然可达！ -/
private def adv5Zero (pp pc : Nat) (M : List Nat) : List Nat :=
  let s1 := h2AdvanceList pp pc 0 M
  let s2 := h2AdvanceList pc 0 0 s1
  let s3 := h2AdvanceList 0 0 0 s2
  let s4 := h2AdvanceList 0 0 0 s3
  h2AdvanceList 0 0 0 s4

private def checkExit5All : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun pp =>
    ([0, 1, 2, 3] : List Nat).all fun pc =>
      (goodMasks pp pc).all fun M =>
        (adv5Zero pp pc M).contains 12

private theorem checkExit5All_true : checkExit5All = true := by decide

/-- 性质提取：若 `M ∈ goodMasks pp pc` 且 `pp, pc, pn < 4`，则存在 `M' ∈ goodMasks pc pn`
    使 `M' ⊆ h2AdvanceList pp pc pn M`。 -/
private theorem goodMasks_closed {pp pc pn : Nat} (hpp : pp < 4) (hpc : pc < 4) (hpn : pn < 4)
    {M : List Nat} (hM : M ∈ goodMasks pp pc) :
    ∃ M' ∈ goodMasks pc pn, ∀ st ∈ M', st ∈ h2AdvanceList pp pc pn M := by
  have hmem4 : ∀ n : Nat, n < 4 → n ∈ ([0, 1, 2, 3] : List Nat) := by
    intro n hn; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp checkClosedAll_true pp (hmem4 pp hpp)
  have h2 := List.all_eq_true.mp h1 pc (hmem4 pc hpc)
  have h3 := List.all_eq_true.mp h2 M hM
  have h4 := List.all_eq_true.mp h3 pn (hmem4 pn hpn)
  rcases List.any_eq_true.mp h4 with ⟨M', hM'mem, hsub⟩
  exact ⟨M', hM'mem, listSub_spec hsub⟩

/-- 性质提取：从任意 `M ∈ goodMasks pp pc` 经 5 个空列推进后状态 `12` 必可达。 -/
private theorem goodMasks_exit5 {pp pc : Nat} (hpp : pp < 4) (hpc : pc < 4)
    {M : List Nat} (hM : M ∈ goodMasks pp pc) :
    12 ∈ adv5Zero pp pc M := by
  have hmem4 : ∀ n : Nat, n < 4 → n ∈ ([0, 1, 2, 3] : List Nat) := by
    intro n hn; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp checkExit5All_true pp (hmem4 pp hpp)
  have h2 := List.all_eq_true.mp h1 pc (hmem4 pc hpc)
  have h3 := List.all_eq_true.mp h2 M hM
  exact List.contains_iff_mem.mp h3

/-- 给定有限列序列 `P : Nat → Nat`（`P k < 4`），归纳定义第 `k` 步的可达状态集合 `Reach P k`。 -/
private def Reach (P : Nat → Nat) : Nat → Nat → Prop
  | 0, st     => st = 12
  | k + 1, st => ∃ prev, Reach P k prev ∧ ∃ bn : Bool, h2Step (P k) (P (k + 1)) (P (k + 2)) prev bn = some st

private theorem reach_has_goodMask (P : Nat → Nat) (hP : ∀ k, P k < 4)
    (h0 : P 0 = 0) (h1 : P 1 = 0) :
    ∀ k : Nat, ∃ M ∈ goodMasks (P k) (P (k + 1)), ∀ st ∈ M, Reach P k st := by
  intro k
  induction k with
  | zero =>
    rw [h0, h1]
    refine ⟨[12], by simp [goodMasks], ?_⟩
    intro st hst
    simp only [List.mem_singleton] at hst
    exact hst
  | succ m ih =>
    rcases ih with ⟨M, hMmem, hMreach⟩
    rcases goodMasks_closed (hP m) (hP (m + 1)) (hP (m + 2)) hMmem with ⟨M', hM'mem, hsub⟩
    refine ⟨M', hM'mem, ?_⟩
    intro st hst
    have hadv := (mem_h2AdvanceList_iff (P m) (P (m + 1)) (P (m + 2)) M st).mp (hsub st hst)
    rcases hadv with ⟨prev, hprevM, bn, hstep⟩
    exact ⟨prev, hMreach prev hprevM, bn, hstep⟩

private theorem reach_advanceList {P : Nat → Nat} {k : Nat} {S : List Nat}
    (hS : ∀ st ∈ S, Reach P k st) :
    ∀ st ∈ h2AdvanceList (P k) (P (k + 1)) (P (k + 2)) S, Reach P (k + 1) st := by
  intro st hst
  rcases (mem_h2AdvanceList_iff (P k) (P (k + 1)) (P (k + 2)) S st).mp hst with
    ⟨prev, hprev, bn, hstep⟩
  exact ⟨prev, hS prev hprev, bn, hstep⟩

/-- **核心回溯引理**：若 `P` 在 `k ≥ N + 2` 处全为 `0`，则在第 `N + 6` 步状态 `12` 必可达！ -/
private theorem reach_end_state12 (P : Nat → Nat) (N : Nat)
    (hP : ∀ k, P k < 4) (h0 : P 0 = 0) (h1 : P 1 = 0)
    (htail : ∀ k, k ≥ N + 2 → P k = 0) :
    Reach P (N + 6) 12 := by
  rcases reach_has_goodMask P hP h0 h1 (N + 1) with ⟨M, hMmem, hMreach⟩
  have h12 : 12 ∈ adv5Zero (P (N + 1)) (P (N + 2)) M :=
    goodMasks_exit5 (hP (N + 1)) (hP (N + 2)) hMmem
  have hP3 : P (N + 3) = 0 := htail (N + 3) (by omega)
  have hP4 : P (N + 4) = 0 := htail (N + 4) (by omega)
  have hP5 : P (N + 5) = 0 := htail (N + 5) (by omega)
  have hP6 : P (N + 6) = 0 := htail (N + 6) (by omega)
  have hP7 : P (N + 7) = 0 := htail (N + 7) (by omega)
  let s1 := h2AdvanceList (P (N + 1)) (P (N + 2)) (P (N + 3)) M
  let s2 := h2AdvanceList (P (N + 2)) (P (N + 3)) (P (N + 4)) s1
  let s3 := h2AdvanceList (P (N + 3)) (P (N + 4)) (P (N + 5)) s2
  let s4 := h2AdvanceList (P (N + 4)) (P (N + 5)) (P (N + 6)) s3
  let s5 := h2AdvanceList (P (N + 5)) (P (N + 6)) (P (N + 7)) s4
  have r1 : ∀ st ∈ s1, Reach P (N + 2) st := reach_advanceList hMreach
  have r2 : ∀ st ∈ s2, Reach P (N + 3) st := reach_advanceList r1
  have r3 : ∀ st ∈ s3, Reach P (N + 4) st := reach_advanceList r2
  have r4 : ∀ st ∈ s4, Reach P (N + 5) st := reach_advanceList r3
  have r5 : ∀ st ∈ s5, Reach P (N + 6) st := reach_advanceList r4
  have hs5_eq : s5 = adv5Zero (P (N + 1)) (P (N + 2)) M := by
    dsimp only [s5, s4, s3, s2, s1, adv5Zero]
    rw [hP3, hP4, hP5, hP6, hP7]
  rw [← hs5_eq] at h12
  exact r5 12 h12

/-- 从 `Reach P M st_end` 回溯构造完整的状态序列与控制位序列。 -/
private theorem backtrack_reach (P : Nat → Nat) :
    ∀ (M st_end : Nat), Reach P M st_end →
      ∃ (S : Nat → Nat) (B : Nat → Bool),
        S 0 = 12 ∧ S M = st_end ∧
        ∀ k : Nat, k < M → h2Step (P k) (P (k + 1)) (P (k + 2)) (S k) (B k) = some (S (k + 1)) := by
  intro M
  induction M with
  | zero =>
    intro st_end h
    refine ⟨fun _ => 12, fun _ => false, rfl, h.symm, fun k hk => by omega⟩
  | succ m ih =>
    intro st_end h
    rcases h with ⟨prev, hprev, bn, hstep⟩
    rcases ih prev hprev with ⟨S, B, hS0, hSm, hsteps⟩
    refine ⟨fun k => if k ≤ m then S k else st_end,
            fun k => if k < m then B k else bn, ?_, ?_, ?_⟩
    · simp [hS0]
    · have hnot : ¬ (m + 1 ≤ m) := by omega
      simp [hnot]
    · intro k hk
      by_cases hlt : k < m
      · have hle1 : k ≤ m := by omega
        have hle2 : k + 1 ≤ m := by omega
        simp only [hle1, hle2, hlt, ↓reduceIte]
        exact hsteps k hlt
      · have hkm : k = m := by omega
        subst k
        have hnotlt : ¬ (m < m) := by omega
        have hnotle : ¬ (m + 1 ≤ m) := by omega
        simp only [Nat.le_refl, hnotlt, hnotle, ↓reduceIte, hSm]
        exact hstep

/-! ### 第二部分：从有限回溯控制位到全整数轴 `ℤ` 的 1 步稀疏控制定理 -/

private theorem mkSt_decode (bp bc qpp qp : Bool) :
    stBp (mkSt bp bc qpp qp) = bp ∧
    stBc (mkSt bp bc qpp qp) = bc ∧
    stQpp (mkSt bp bc qpp qp) = qpp ∧
    stQp (mkSt bp bc qpp qp) = qp := by
  cases bp <;> cases bc <;> cases qpp <;> cases qp <;> decide

private theorem h2Step_some_spec {pp pc pn st nst : Nat} {bn : Bool}
    (h : h2Step pp pc pn st bn = some nst) :
    (stBp st || bn || colNear pp || colNear pc || colNear pn) = true ∧
    let qcur := lifeRule (colNear pc)
      (boolToNat (colNear pp) + boolToNat (colFar pp) + boolToNat (colFar pc) +
       boolToNat (colNear pn) + boolToNat (colFar pn) +
       boolToNat (stBp st) + boolToNat (stBc st) + boolToNat bn)
    (qcur = true → stQp st = false ∧ stQpp st = false) ∧
    nst = mkSt (stBc st) bn (stQp st) qcur := by
  unfold h2Step at h
  by_cases hkill : (stBp st || bn || colNear pp || colNear pc || colNear pn) = false
  · simp [hkill] at h
  · have hkill_t : (stBp st || bn || colNear pp || colNear pc || colNear pn) = true := by
      cases hv : (stBp st || bn || colNear pp || colNear pc || colNear pn) <;> simp_all
    simp only [hkill_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    let qcur := lifeRule (colNear pc)
      (boolToNat (colNear pp) + boolToNat (colFar pp) + boolToNat (colFar pc) +
       boolToNat (colNear pn) + boolToNat (colFar pn) +
       boolToNat (stBp st) + boolToNat (stBc st) + boolToNat bn)
    change (if (qcur && (stQp st || stQpp st)) = true then none
      else some (mkSt (stBc st) bn (stQp st) qcur)) = some nst at h
    by_cases hconf : (qcur && (stQp st || stQpp st)) = true
    · simp [hconf] at h
    · have hne : (if (qcur && (stQp st || stQpp st)) = true then none
          else some (mkSt (stBc st) bn (stQp st) qcur)) = some (mkSt (stBc st) bn (stQp st) qcur) :=
        ite_eq_right_iff.mpr (fun hc => False.elim (hconf hc))
      rw [hne] at h
      have h' : mkSt (stBc st) bn (stQp st) qcur = nst := Option.some.inj h
      refine ⟨hkill_t, ?_, h'.symm⟩
      intro hqt
      change qcur = true at hqt
      cases hq1 : stQp st <;> cases hq2 : stQpp st <;> simp_all

/-- 将 2 行布尔格局 `(f0, f1)` 编码为 `0..3` 的整数列值。 -/
private def encodeCol (b0 b1 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0)

private theorem encodeCol_lt4 (b0 b1 : Bool) : encodeCol b0 b1 < 4 := by
  cases b0 <;> cases b1 <;> decide

private theorem encodeCol_decode (b0 b1 : Bool) :
    colNear (encodeCol b0 b1) = b0 ∧ colFar (encodeCol b0 b1) = b1 := by
  cases b0 <;> cases b1 <;> decide

/-- **一维控制行存在定理**：
    设 `(f0, f1)` 是仅在 `[0, N-1]` 上非零的任意 2 行格局，则存在全整数轴控制行 `b : Int → Bool`：
    1. 控制行上每个格点均从自身左右邻或近行 `f0` 处看到至少 1 个活邻（配合下方全 1 行必于第 1 步全灭）；
    2. 记 `q x` 为近行 `f0` 在 `b` 作用下的第 1 步状态，则对任意 `x : Int`，
       连续三格 `q(x-1), q(x), q(x+1)` 中**至多有 1 个为 `true`**！ -/
private theorem exists_control_row (f0 f1 : Int → Bool) (N : Nat)
    (hsupp : ∀ x : Int, ¬ (0 ≤ x ∧ x < (N : Int)) → f0 x = false ∧ f1 x = false) :
    ∃ b : Int → Bool,
      (∀ x : Int, (b (x - 1) || b (x + 1) || f0 (x - 1) || f0 x || f0 (x + 1)) = true) ∧
      (∀ x : Int,
        let q : Int → Bool := fun z =>
          lifeRule (f0 z)
            (boolToNat (f0 (z - 1)) + boolToNat (f1 (z - 1)) + boolToNat (f1 z) +
             boolToNat (f0 (z + 1)) + boolToNat (f1 (z + 1)) +
             boolToNat (b (z - 1)) + boolToNat (b z) + boolToNat (b (z + 1)))
        boolToNat (q (x - 1)) + boolToNat (q x) + boolToNat (q (x + 1)) ≤ 1) := by
  let P : Nat → Nat := fun k =>
    if k < 2 then 0 else encodeCol (f0 ((k : Int) - 2)) (f1 ((k : Int) - 2))
  have hP_lt : ∀ k, P k < 4 := by
    intro k; dsimp only [P]; split
    · omega
    · exact encodeCol_lt4 _ _
  have hP0 : P 0 = 0 := rfl
  have hP1 : P 1 = 0 := rfl
  have hPtail : ∀ k, k ≥ N + 2 → P k = 0 := by
    intro k hk
    dsimp only [P]
    have hnotlt : ¬ (k < 2) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hs := hsupp ((k : Int) - 2) (by omega)
    rw [hs.1, hs.2]; rfl
  have hP_eq : ∀ k : Nat, colNear (P k) = f0 ((k : Int) - 2) ∧ colFar (P k) = f1 ((k : Int) - 2) := by
    intro k
    dsimp only [P]
    by_cases hlt : k < 2
    · simp only [hlt, ↓reduceIte]
      have hs := hsupp ((k : Int) - 2) (by omega)
      rw [hs.1, hs.2]; exact ⟨rfl, rfl⟩
    · simp only [hlt, ↓reduceIte]
      exact encodeCol_decode _ _
  let M : Nat := N + 6
  have hreach : Reach P M 12 := reach_end_state12 P N hP_lt hP0 hP1 hPtail
  rcases backtrack_reach P M 12 hreach with ⟨S, B, hS0, hSM, hsteps⟩
  let b : Int → Bool := fun x =>
    if x < 0 then decide (x % 3 ≠ 0)
    else if x < (M : Int) then B x.toNat
    else decide ((x - (M : Int)) % 3 ≠ 0)
  have hb_neg : ∀ x : Int, x < 0 → b x = decide (x % 3 ≠ 0) := by
    intro x hx; simp only [b, hx, ↓reduceIte]
  let q : Int → Bool := fun z =>
    lifeRule (f0 z)
      (boolToNat (f0 (z - 1)) + boolToNat (f1 (z - 1)) + boolToNat (f1 z) +
       boolToNat (f0 (z + 1)) + boolToNat (f1 (z + 1)) +
       boolToNat (b (z - 1)) + boolToNat (b z) + boolToNat (b (z + 1)))
  -- 证明每步状态 S k 精确记录 (b(k-2), b(k-1), q(k-3), q(k-2))，且 q(z)=false 对 z ≤ -2 成立
  have hq_neg : ∀ z : Int, z ≤ -2 → q z = false := by
    intro z hz
    have hs1 := hsupp (z - 1) (by omega)
    have hs2 := hsupp z (by omega)
    have hs3 := hsupp (z + 1) (by omega)
    have hb1 : b (z - 1) = decide ((z - 1) % 3 ≠ 0) := hb_neg (z - 1) (by omega)
    have hb2 : b z = decide (z % 3 ≠ 0) := hb_neg z (by omega)
    have hb3 : b (z + 1) = decide ((z + 1) % 3 ≠ 0) := hb_neg (z + 1) (by omega)
    dsimp only [q]
    rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hb1, hb2, hb3]
    have hr0 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
    have hr3 : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
    have hc : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hc with h | h | h
    · have hm : (z - 1) % 3 = 2 := by omega
      have hp : (z + 1) % 3 = 1 := by omega
      simp [h, hm, hp, boolToNat, lifeRule]
    · have hm : (z - 1) % 3 = 0 := by omega
      have hp : (z + 1) % 3 = 2 := by omega
      simp [h, hm, hp, boolToNat, lifeRule]
    · have hm : (z - 1) % 3 = 1 := by omega
      have hp : (z + 1) % 3 = 0 := by omega
      simp [h, hm, hp, boolToNat, lifeRule]
  have hS_track : ∀ k : Nat, k ≤ M →
      stBp (S k) = b ((k : Int) - 2) ∧
      stBc (S k) = b ((k : Int) - 1) ∧
      stQpp (S k) = q ((k : Int) - 3) ∧
      stQp (S k) = q ((k : Int) - 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hS0]
      have hb2 : b (-2) = true := by rw [hb_neg (-2) (by omega)]; decide
      have hb1 : b (-1) = true := by rw [hb_neg (-1) (by omega)]; decide
      have hq3 : q (-3) = false := hq_neg (-3) (by omega)
      have hq2 : q (-2) = false := hq_neg (-2) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [stBp, hb2]
      · simp [stBc, hb1]
      · simp [stQpp, hq3]
      · simp [stQp, hq2]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hbp, hbc, hqpp, hqp⟩
      have hst := h2Step_some_spec (hsteps m (by omega))
      rcases hst with ⟨_, _, hnst⟩
      have hBm : B m = b (m : Int) := by
        dsimp only [b]
        have h1 : ¬ ((m : Int) < 0) := by omega
        have h2 : (m : Int) < (M : Int) := by omega
        have h3 : (m : Int).toNat = m := by omega
        simp [h1, h2, h3]
      have hqcur : lifeRule (colNear (P (m + 1)))
          (boolToNat (colNear (P m)) + boolToNat (colFar (P m)) + boolToNat (colFar (P (m + 1))) +
           boolToNat (colNear (P (m + 2))) + boolToNat (colFar (P (m + 2))) +
           boolToNat (stBp (S m)) + boolToNat (stBc (S m)) + boolToNat (B m)) = q ((m : Int) - 1) := by
        dsimp only [q]
        rw [(hP_eq m).1, (hP_eq m).2, (hP_eq (m + 1)).1, (hP_eq (m + 1)).2,
          (hP_eq (m + 2)).1, (hP_eq (m + 2)).2, hbp, hbc, hBm]
        have e1 : (m : Int) - 2 = ((m : Int) - 1) - 1 := by omega
        have e2 : ((m + 1 : Nat) : Int) - 2 = (m : Int) - 1 := by omega
        have e3 : ((m + 2 : Nat) : Int) - 2 = ((m : Int) - 1) + 1 := by omega
        rw [e1, e2, e3]
        have eb : b (m : Int) = b (((m : Int) - 1) + 1) := by congr 1; omega
        rw [eb]
      rw [hqcur] at hnst
      have hdec := mkSt_decode (stBc (S m)) (B m) (stQp (S m)) (q ((m : Int) - 1))
      rw [← hnst] at hdec
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdec.1, hbc]; congr 1; omega
      · rw [hdec.2.1, hBm]; congr 1; omega
      · rw [hdec.2.2.1, hqp]; congr 1; omega
      · rw [hdec.2.2.2]; congr 1; omega
  -- 尾部性质：b(M-2) = true, b(M-1) = true，从而对所有 x ≥ M-2 精确匹配 (x - M) % 3 ≠ 0
  have hb_tail : ∀ x : Int, x ≥ (M : Int) - 2 → b x = decide ((x - (M : Int)) % 3 ≠ 0) := by
    intro x hx
    have hMspec := hS_track M (Nat.le_refl M)
    rw [hSM] at hMspec
    by_cases hge : x ≥ (M : Int)
    · have h1 : ¬ (x < 0) := by dsimp only [M] at hge ⊢; omega
      have h2 : ¬ (x < (M : Int)) := by omega
      simp only [b, h1, h2, ↓reduceIte]
    · have hcase : x = (M : Int) - 2 ∨ x = (M : Int) - 1 := by omega
      rcases hcase with rfl | rfl
      · have : b ((M : Int) - 2) = true := hMspec.1.symm
        rw [this]
        have hmod : ((M : Int) - 2 - (M : Int)) % 3 = 1 := by omega
        simp [hmod]
      · have : b ((M : Int) - 1) = true := hMspec.2.1.symm
        rw [this]
        have hmod : ((M : Int) - 1 - (M : Int)) % 3 = 2 := by omega
        simp [hmod]
  have hq_pos : ∀ z : Int, z ≥ (M : Int) - 1 → q z = false := by
    intro z hz
    have hs1 := hsupp (z - 1) (by dsimp only [M] at hz; omega)
    have hs2 := hsupp z (by dsimp only [M] at hz; omega)
    have hs3 := hsupp (z + 1) (by dsimp only [M] at hz; omega)
    have hb1 := hb_tail (z - 1) (by omega)
    have hb2 := hb_tail z (by omega)
    have hb3 := hb_tail (z + 1) (by omega)
    dsimp only [q]
    rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hb1, hb2, hb3]
    let d := z - (M : Int)
    have hr0 : 0 ≤ d % 3 := Int.emod_nonneg d (by omega)
    have hr3 : d % 3 < 3 := Int.emod_lt_of_pos d (by omega)
    have hc : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hc with h | h | h
    · have hm : (z - 1 - (M : Int)) % 3 = 2 := by dsimp only [d] at h; omega
      have hp : (z + 1 - (M : Int)) % 3 = 1 := by dsimp only [d] at h; omega
      have h0 : (z - (M : Int)) % 3 = 0 := h
      simp [h0, hm, hp, boolToNat, lifeRule]
    · have hm : (z - 1 - (M : Int)) % 3 = 0 := by dsimp only [d] at h; omega
      have hp : (z + 1 - (M : Int)) % 3 = 2 := by dsimp only [d] at h; omega
      have h0 : (z - (M : Int)) % 3 = 1 := h
      simp [h0, hm, hp, boolToNat, lifeRule]
    · have hm : (z - 1 - (M : Int)) % 3 = 1 := by dsimp only [d] at h; omega
      have hp : (z + 1 - (M : Int)) % 3 = 0 := by dsimp only [d] at h; omega
      have h0 : (z - (M : Int)) % 3 = 2 := h
      simp [h0, hm, hp, boolToNat, lifeRule]
  -- 关键单步分离性质：对一切 z ∈ ℤ，若 q z = true 则 q (z - 1) = false ∧ q (z - 2) = false
  have hq_sep : ∀ z : Int, q z = true → q (z - 1) = false ∧ q (z - 2) = false := by
    intro z hqz
    by_cases hlo : z ≤ -2
    · rw [hq_neg z hlo] at hqz; cases hqz
    · by_cases hhi : z ≥ (M : Int) - 1
      · rw [hq_pos z hhi] at hqz; cases hqz
      · let k : Nat := (z + 1).toNat
        have hk_lt : k < M := by dsimp only [k]; omega
        have hk_eq : (k : Int) - 1 = z := by dsimp only [k]; omega
        have hst := h2Step_some_spec (hsteps k hk_lt)
        rcases hS_track k (by omega) with ⟨hbp, hbc, hqpp, hqp⟩
        have hBm : B k = b (k : Int) := by
          dsimp only [b]
          have h1 : ¬ ((k : Int) < 0) := by omega
          have h2 : (k : Int) < (M : Int) := by omega
          have h3 : (k : Int).toNat = k := by omega
          simp [h1, h2, h3]
        have hqcur : lifeRule (colNear (P (k + 1)))
            (boolToNat (colNear (P k)) + boolToNat (colFar (P k)) + boolToNat (colFar (P (k + 1))) +
             boolToNat (colNear (P (k + 2))) + boolToNat (colFar (P (k + 2))) +
             boolToNat (stBp (S k)) + boolToNat (stBc (S k)) + boolToNat (B k)) = q z := by
          dsimp only [q]
          rw [(hP_eq k).1, (hP_eq k).2, (hP_eq (k + 1)).1, (hP_eq (k + 1)).2,
            (hP_eq (k + 2)).1, (hP_eq (k + 2)).2, hbp, hbc, hBm]
          have e1 : (k : Int) - 2 = z - 1 := by omega
          have e2 : ((k + 1 : Nat) : Int) - 2 = z := by omega
          have e3 : ((k + 2 : Nat) : Int) - 2 = z + 1 := by omega
          have e4 : (k : Int) = z + 1 := by omega
          rw [e1, e2, e3, hk_eq, e4]
        have hres := hst.2.1 (by rwa [hqcur])
        rw [hqp, hqpp] at hres
        have e1 : (k : Int) - 2 = z - 1 := by omega
        have e2 : (k : Int) - 3 = z - 2 := by omega
        rw [e1, e2] at hres
        exact hres
  refine ⟨b, ?_, ?_⟩
  · -- 控制行每个格点均从左右邻或近行看到 ≥ 1 活邻
    intro x
    by_cases hlo : x ≤ -2
    · have hb1 : b (x - 1) = decide ((x - 1) % 3 ≠ 0) := hb_neg (x - 1) (by omega)
      have hb3 : b (x + 1) = decide ((x + 1) % 3 ≠ 0) := hb_neg (x + 1) (by omega)
      rw [hb1, hb3]
      have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by omega)
      have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by omega)
      have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hc with h | h | h
      · have hm : (x - 1) % 3 = 2 := by omega
        simp [hm]
      · have hp : (x + 1) % 3 = 2 := by omega
        simp [hp]
      · have hm : (x - 1) % 3 = 1 := by omega
        simp [hm]
    · by_cases hhi : x ≥ (M : Int) - 1
      · have hb1 := hb_tail (x - 1) (by omega)
        have hb3 := hb_tail (x + 1) (by omega)
        rw [hb1, hb3]
        let d := x - (M : Int)
        have hr0 : 0 ≤ d % 3 := Int.emod_nonneg d (by omega)
        have hr3 : d % 3 < 3 := Int.emod_lt_of_pos d (by omega)
        have hc : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases hc with h | h | h
        · have hm : (x - 1 - (M : Int)) % 3 = 2 := by dsimp only [d] at h; omega
          simp [hm]
        · have hp : (x + 1 - (M : Int)) % 3 = 2 := by dsimp only [d] at h; omega
          simp [hp]
        · have hm : (x - 1 - (M : Int)) % 3 = 1 := by dsimp only [d] at h; omega
          simp [hm]
      · let k : Nat := (x + 1).toNat
        have hk_lt : k < M := by dsimp only [k]; omega
        have hst := (h2Step_some_spec (hsteps k hk_lt)).1
        rcases hS_track k (by omega) with ⟨hbp, _, _, _⟩
        have hBm : B k = b (k : Int) := by
          dsimp only [b]
          have h1 : ¬ ((k : Int) < 0) := by omega
          have h2 : (k : Int) < (M : Int) := by omega
          have h3 : (k : Int).toNat = k := by omega
          simp [h1, h2, h3]
        rw [hbp, hBm, (hP_eq k).1, (hP_eq (k + 1)).1, (hP_eq (k + 2)).1] at hst
        have e1 : (k : Int) - 2 = x - 1 := by dsimp only [k]; omega
        have e2 : ((k + 1 : Nat) : Int) - 2 = x := by dsimp only [k]; omega
        have e3 : ((k + 2 : Nat) : Int) - 2 = x + 1 := by dsimp only [k]; omega
        have e4 : (k : Int) = x + 1 := by dsimp only [k]; omega
        rw [e1, e2, e3, e4] at hst
        exact hst
  · -- 连续三格至多有 1 个为 true
    intro x
    change boolToNat (q (x - 1)) + boolToNat (q x) + boolToNat (q (x + 1)) ≤ 1
    cases h1 : q (x + 1)
    · cases h0 : q x
      · cases hm : q (x - 1) <;> decide
      · have hs := (hq_sep x h0).1
        rw [hs]; decide
    · have hs := hq_sep (x + 1) h1
      have e1 : (x + 1) - 1 = x := by omega
      have e2 : (x + 1) - 2 = x - 1 := by omega
      rw [e1, e2] at hs
      rw [hs.1, hs.2]; decide

/-! ### 第三部分：高度 ≤ 2 与宽度 ≤ 2 的 2 步全平面湮灭、无超稳定、无死核与全可重燃定理 -/

/-- 由上下两条控制行 `(bBot, bTop)` 与 1 步自毁外带拼装的高度-2 2 步湮灭格局（支撑落在 `y₀ - 4 ≤ y ≤ y₀ + 5`）。 -/
private def height2Grid (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) : Grid :=
  fun p =>
    let d := p.2 - y₀
    if d = 0 then f0 p.1
    else if d = 1 then f1 p.1
    else if d = -1 then bBot p.1
    else if d = 2 then bTop p.1
    else if d = -2 ∨ d = -3 ∨ d = 3 ∨ d = 4 then true
    else if d = -4 ∨ d = 5 then decide (p.1 % 3 ≠ 2)
    else false

private theorem mod3_triple_count_h2 (x : Int) :
    boolToNat (decide ((x + -1) % 3 ≠ 2)) +
    boolToNat (decide ((x + 0) % 3 ≠ 2)) +
    boolToNat (decide ((x + 1) % 3 ≠ 2)) = 2 := by
  have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by omega)
  have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by omega)
  have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hc with h | h | h
  · have hm : (x + -1) % 3 = 2 := by omega
    have hp : (x + 1) % 3 = 1 := by omega
    simp [hm, hp, h, boolToNat]
  · have hm : (x + -1) % 3 = 0 := by omega
    have hp : (x + 1) % 3 = 2 := by omega
    simp [hm, hp, h, boolToNat]
  · have hm : (x + -1) % 3 = 1 := by omega
    have hp : (x + 1) % 3 = 0 := by omega
    simp [hm, hp, h, boolToNat]

private theorem mod3_pair_h2 (x : Int) :
    boolToNat (decide ((x + -1) % 3 ≠ 2)) + boolToNat (decide ((x + 1) % 3 ≠ 2)) ≥ 1 := by
  have htot := mod3_triple_count_h2 x
  have h0 : (x + 0) % 3 = x % 3 := by omega
  rw [h0] at htot
  have hle : boolToNat (decide (x % 3 ≠ 2)) ≤ 1 := by cases decide (x % 3 ≠ 2) <;> decide
  omega

private theorem height2Grid_row0 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int) (h : ay - y₀ = 0) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = f0 ax := by
  simp [height2Grid, h]

private theorem height2Grid_row1 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int) (h : ay - y₀ = 1) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = f1 ax := by
  simp [height2Grid, h]

private theorem height2Grid_rowM1 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int) (h : ay - y₀ = -1) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = bBot ax := by
  simp [height2Grid, h]

private theorem height2Grid_row2 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int) (h : ay - y₀ = 2) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = bTop ax := by
  simp [height2Grid, h]

private theorem height2Grid_band (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int)
    (h : ay - y₀ = -2 ∨ ay - y₀ = -3 ∨ ay - y₀ = 3 ∨ ay - y₀ = 4) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = true := by
  simp only [height2Grid]
  have e1 : ay - y₀ ≠ 0 := by omega
  have e2 : ay - y₀ ≠ 1 := by omega
  have e3 : ay - y₀ ≠ -1 := by omega
  have e4 : ay - y₀ ≠ 2 := by omega
  simp [e1, e2, e3, e4, h]

private theorem height2Grid_mod3 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int)
    (h : ay - y₀ = -4 ∨ ay - y₀ = 5) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = decide (ax % 3 ≠ 2) := by
  simp only [height2Grid]
  have e1 : ay - y₀ ≠ 0 := by omega
  have e2 : ay - y₀ ≠ 1 := by omega
  have e3 : ay - y₀ ≠ -1 := by omega
  have e4 : ay - y₀ ≠ 2 := by omega
  have e5 : ¬ (ay - y₀ = -2 ∨ ay - y₀ = -3 ∨ ay - y₀ = 3 ∨ ay - y₀ = 4) := by omega
  simp [e1, e2, e3, e4, e5, h]

private theorem height2Grid_far (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (ax ay : Int)
    (h : ay - y₀ ≤ -5 ∨ ay - y₀ ≥ 6) :
    height2Grid y₀ f0 f1 bBot bTop (ax, ay) = false := by
  simp only [height2Grid]
  have e1 : ay - y₀ ≠ 0 := by omega
  have e2 : ay - y₀ ≠ 1 := by omega
  have e3 : ay - y₀ ≠ -1 := by omega
  have e4 : ay - y₀ ≠ 2 := by omega
  have e5 : ¬ (ay - y₀ = -2 ∨ ay - y₀ = -3 ∨ ay - y₀ = 3 ∨ ay - y₀ = 4) := by omega
  have e6 : ¬ (ay - y₀ = -4 ∨ ay - y₀ = 5) := by omega
  simp [e1, e2, e3, e4, e5, e6]

private theorem lifeRule_ge4_false (b : Bool) (n : Nat) (hn : n ≥ 4) : lifeRule b n = false := by
  cases b <;> cases n with
  | zero => omega
  | succ n1 => cases n1 with
    | zero => omega
    | succ n2 => cases n2 with
      | zero => omega
      | succ n3 => cases n3 with
        | zero => omega
        | succ _ => rfl

private theorem boolToNat_sum5_ge1 {a b c d e : Bool}
    (h : a = true ∨ b = true ∨ c = true ∨ d = true ∨ e = true) :
    boolToNat a + boolToNat b + boolToNat c + boolToNat d + boolToNat e ≥ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [boolToNat]

private theorem height2Grid_step1_out (y₀ : Int) (f0 f1 bBot bTop : Int → Bool)
    (hBotKill : ∀ x : Int,
      bBot (x + -1) = true ∨ bBot (x + 1) = true ∨
      f0 (x + -1) = true ∨ f0 (x + 0) = true ∨ f0 (x + 1) = true)
    (hTopKill : ∀ x : Int,
      bTop (x + -1) = true ∨ bTop (x + 1) = true ∨
      f1 (x + -1) = true ∨ f1 (x + 0) = true ∨ f1 (x + 1) = true)
    (x y : Int) (hne0 : y ≠ y₀) (hne1 : y ≠ y₀ + 1) :
    step (height2Grid y₀ f0 f1 bBot bTop) (x, y) = false := by
  have hbt : boolToNat true = 1 := rfl
  have hbf : boolToNat false = 0 := rfl
  by_cases hfar : y - y₀ ≤ -6 ∨ y - y₀ ≥ 7
  · exact step_uniform_neighborhood (height2Grid y₀ f0 f1 bBot bTop) (x, y) false
      (fun dx dy _ _ hy1 hy2 => height2Grid_far y₀ f0 f1 bBot bTop (x + dx) (y + dy) (by omega))
  · have hcs : y - y₀ = -1 ∨ y - y₀ = 2 ∨ y - y₀ = -2 ∨ y - y₀ = -3 ∨ y - y₀ = 3 ∨
        y - y₀ = 4 ∨ y - y₀ = -4 ∨ y - y₀ = 5 ∨ y - y₀ = -5 ∨ y - y₀ = 6 := by omega
    rcases hcs with h | h | h | h | h | h | h | h | h | h
    · -- y - y₀ = -1: 下行 d=-2 全 1 (3个)，由 hBotKill 另 5 格至少 1 个 => ≥ 4
      apply lifeRule_ge4_false
      have hpos := boolToNat_sum5_ge1 (hBotKill x)
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega),
        height2Grid_rowM1 y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_rowM1 y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_row0 y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_row0 y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_row0 y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega), hbt]
      omega
    · -- y - y₀ = 2: 上行 d=3 全 1 (3个)，由 hTopKill 另 5 格至少 1 个 => ≥ 4
      apply lifeRule_ge4_false
      have hpos := boolToNat_sum5_ge1 (hTopKill x)
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega),
        height2Grid_row2 y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_row2 y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_row1 y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_row1 y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_row1 y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega), hbt]
      omega
    · -- y - y₀ = -2: 同行 2 + 下行 d=-3 全 1 (3) => ≥ 5
      apply lifeRule_ge4_false
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega), hbt]
      omega
    · -- y - y₀ = -3: 同行 2 + 上行 d=-2 全 1 (3) => ≥ 5
      apply lifeRule_ge4_false
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega), hbt]
      omega
    · -- y - y₀ = 3: 同行 2 + 上行 d=4 全 1 (3) => ≥ 5
      apply lifeRule_ge4_false
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega), hbt]
      omega
    · -- y - y₀ = 4: 同行 2 + 下行 d=3 全 1 (3) => ≥ 5
      apply lifeRule_ge4_false
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega), hbt]
      omega
    · -- y - y₀ = -4: 上行 d=-3 全 1 (3) + 同行 110110 (≥ 1) => ≥ 4
      apply lifeRule_ge4_false
      have hp := mod3_pair_h2 x
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega), hbt]
      omega
    · -- y - y₀ = 5: 下行 d=4 全 1 (3) + 同行 110110 (≥ 1) => ≥ 4
      apply lifeRule_ge4_false
      have hp := mod3_pair_h2 x
      simp only [liveNeighbors, coordAdd,
        height2Grid_band y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_band y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega), hbt]
      omega
    · -- y - y₀ = -5: 自身死，仅上行 d=-4 恰有 2 活邻 => 保持死
      have hcnt := mod3_triple_count_h2 x
      simp only [step, liveNeighbors, coordAdd,
        height2Grid_far y₀ f0 f1 bBot bTop x y (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega), hbf]
      have hsum : 0 + 0 + boolToNat (decide ((x + -1) % 3 ≠ 2)) + 0 +
          boolToNat (decide ((x + 0) % 3 ≠ 2)) + 0 + 0 + boolToNat (decide ((x + 1) % 3 ≠ 2)) = 2 := by omega
      rw [hsum]; rfl
    · -- y - y₀ = 6: 自身死，仅下行 d=5 恰有 2 活邻 => 保持死
      have hcnt := mod3_triple_count_h2 x
      simp only [step, liveNeighbors, coordAdd,
        height2Grid_far y₀ f0 f1 bBot bTop x y (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + -1) (y + -1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 0) (y + -1) (by omega),
        height2Grid_mod3 y₀ f0 f1 bBot bTop (x + 1) (y + -1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + -1) (y + 0) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 1) (y + 0) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + -1) (y + 1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 0) (y + 1) (by omega),
        height2Grid_far y₀ f0 f1 bBot bTop (x + 1) (y + 1) (by omega), hbf]
      have hsum : boolToNat (decide ((x + -1) % 3 ≠ 2)) + 0 + 0 +
          boolToNat (decide ((x + 0) % 3 ≠ 2)) + 0 +
          boolToNat (decide ((x + 1) % 3 ≠ 2)) + 0 + 0 = 2 := by omega
      rw [hsum]; rfl

private theorem height2Grid_step1_y0 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (x : Int) :
    step (height2Grid y₀ f0 f1 bBot bTop) (x, y₀) =
      lifeRule (f0 x)
        (boolToNat (f0 (x - 1)) + boolToNat (f1 (x - 1)) + boolToNat (f1 x) +
         boolToNat (f0 (x + 1)) + boolToNat (f1 (x + 1)) +
         boolToNat (bBot (x - 1)) + boolToNat (bBot x) + boolToNat (bBot (x + 1))) := by
  simp only [step, liveNeighbors, coordAdd,
    height2Grid_row0 y₀ f0 f1 bBot bTop x y₀ (by omega),
    height2Grid_row0 y₀ f0 f1 bBot bTop (x + -1) (y₀ + 0) (by omega),
    height2Grid_row0 y₀ f0 f1 bBot bTop (x + 1) (y₀ + 0) (by omega),
    height2Grid_row1 y₀ f0 f1 bBot bTop (x + -1) (y₀ + 1) (by omega),
    height2Grid_row1 y₀ f0 f1 bBot bTop (x + 0) (y₀ + 1) (by omega),
    height2Grid_row1 y₀ f0 f1 bBot bTop (x + 1) (y₀ + 1) (by omega),
    height2Grid_rowM1 y₀ f0 f1 bBot bTop (x + -1) (y₀ + -1) (by omega),
    height2Grid_rowM1 y₀ f0 f1 bBot bTop (x + 0) (y₀ + -1) (by omega),
    height2Grid_rowM1 y₀ f0 f1 bBot bTop (x + 1) (y₀ + -1) (by omega)]
  congr 1
  have e1 : x + -1 = x - 1 := by omega
  have e2 : x + 0 = x := by omega
  rw [e1, e2]; omega

private theorem height2Grid_step1_y1 (y₀ : Int) (f0 f1 bBot bTop : Int → Bool) (x : Int) :
    step (height2Grid y₀ f0 f1 bBot bTop) (x, y₀ + 1) =
      lifeRule (f1 x)
        (boolToNat (f1 (x - 1)) + boolToNat (f0 (x - 1)) + boolToNat (f0 x) +
         boolToNat (f1 (x + 1)) + boolToNat (f0 (x + 1)) +
         boolToNat (bTop (x - 1)) + boolToNat (bTop x) + boolToNat (bTop (x + 1))) := by
  simp only [step, liveNeighbors, coordAdd,
    height2Grid_row1 y₀ f0 f1 bBot bTop x (y₀ + 1) (by omega),
    height2Grid_row1 y₀ f0 f1 bBot bTop (x + -1) (y₀ + 1 + 0) (by omega),
    height2Grid_row1 y₀ f0 f1 bBot bTop (x + 1) (y₀ + 1 + 0) (by omega),
    height2Grid_row0 y₀ f0 f1 bBot bTop (x + -1) (y₀ + 1 + -1) (by omega),
    height2Grid_row0 y₀ f0 f1 bBot bTop (x + 0) (y₀ + 1 + -1) (by omega),
    height2Grid_row0 y₀ f0 f1 bBot bTop (x + 1) (y₀ + 1 + -1) (by omega),
    height2Grid_row2 y₀ f0 f1 bBot bTop (x + -1) (y₀ + 1 + 1) (by omega),
    height2Grid_row2 y₀ f0 f1 bBot bTop (x + 0) (y₀ + 1 + 1) (by omega),
    height2Grid_row2 y₀ f0 f1 bBot bTop (x + 1) (y₀ + 1 + 1) (by omega)]
  congr 1
  have e1 : x + -1 = x - 1 := by omega
  have e2 : x + 0 = x := by omega
  rw [e1, e2]; omega

/-- **核心构造定理**：对任意落在 `y₀ ≤ p.2 ≤ y₀ + 1` 的有限种子 `seed`，
    存在支撑严格落在带状区域 `y₀ - 4 ≤ y ≤ y₀ + 5` 内的格局 `c`，
    既匹配 `seed`，又在 **恰好 2 步**后使整个无限平面 `ℤ²` 全灭！ -/
theorem exists_height2_twoStep_annihilator (seed : FiniteSeed)
    (y₀ : Int) (hheight : ∀ p ∈ seed.domain, y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1) :
    ∃ c : Grid, MatchesSeed seed c ∧
      (∀ p : Coord, (p.2 < y₀ - 4 ∨ p.2 > y₀ + 5) → c p = false) ∧
      (∀ p : Coord, evolve c 2 p = false) := by
  rcases exists_box_bound seed.domain with ⟨R, hR⟩
  let x₀ : Int := -(R : Int)
  let N : Nat := 2 * R + 1
  let f0 : Int → Bool := fun z => if 0 ≤ z ∧ z < (N : Int) then seed.state (z + x₀, y₀) else false
  let f1 : Int → Bool := fun z => if 0 ≤ z ∧ z < (N : Int) then seed.state (z + x₀, y₀ + 1) else false
  have hsupp : ∀ z : Int, ¬ (0 ≤ z ∧ z < (N : Int)) → f0 z = false ∧ f1 z = false := by
    intro z hz; simp [f0, f1, hz]
  have hsupp_swap : ∀ z : Int, ¬ (0 ≤ z ∧ z < (N : Int)) → f1 z = false ∧ f0 z = false := by
    intro z hz; exact ⟨(hsupp z hz).2, (hsupp z hz).1⟩
  rcases exists_control_row f0 f1 N hsupp with ⟨bBot_s, hBotKill, hBotQ⟩
  rcases exists_control_row f1 f0 N hsupp_swap with ⟨bTop_s, hTopKill, hTopQ⟩
  let f0g : Int → Bool := fun x => f0 (x - x₀)
  let f1g : Int → Bool := fun x => f1 (x - x₀)
  let bBot : Int → Bool := fun x => bBot_s (x - x₀)
  let bTop : Int → Bool := fun x => bTop_s (x - x₀)
  let c : Grid := height2Grid y₀ f0g f1g bBot bTop
  have hbt : boolToNat true = 1 := rfl
  have hbf : boolToNat false = 0 := rfl
  have hBotKillG : ∀ x : Int,
      bBot (x + -1) = true ∨ bBot (x + 1) = true ∨
      f0g (x + -1) = true ∨ f0g (x + 0) = true ∨ f0g (x + 1) = true := by
    intro x
    have hk := hBotKill (x - x₀)
    have e1 : x + -1 - x₀ = x - x₀ - 1 := by omega
    have e2 : x + 0 - x₀ = x - x₀ := by omega
    have e3 : x + 1 - x₀ = x - x₀ + 1 := by omega
    simp only [Bool.or_eq_true] at hk
    simp only [bBot, f0g, e1, e2, e3]
    rcases hk with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hTopKillG : ∀ x : Int,
      bTop (x + -1) = true ∨ bTop (x + 1) = true ∨
      f1g (x + -1) = true ∨ f1g (x + 0) = true ∨ f1g (x + 1) = true := by
    intro x
    have hk := hTopKill (x - x₀)
    have e1 : x + -1 - x₀ = x - x₀ - 1 := by omega
    have e2 : x + 0 - x₀ = x - x₀ := by omega
    have e3 : x + 1 - x₀ = x - x₀ + 1 := by omega
    simp only [Bool.or_eq_true] at hk
    simp only [bTop, f1g, e1, e2, e3]
    rcases hk with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hstep1_out : ∀ (x y : Int), y ≠ y₀ → y ≠ y₀ + 1 → step c (x, y) = false :=
    height2Grid_step1_out y₀ f0g f1g bBot bTop hBotKillG hTopKillG
  have hstep1_y0_eq : ∀ x : Int, step c (x, y₀) =
      lifeRule (f0 (x - x₀))
        (boolToNat (f0 (x - x₀ - 1)) + boolToNat (f1 (x - x₀ - 1)) + boolToNat (f1 (x - x₀)) +
         boolToNat (f0 (x - x₀ + 1)) + boolToNat (f1 (x - x₀ + 1)) +
         boolToNat (bBot_s (x - x₀ - 1)) + boolToNat (bBot_s (x - x₀)) + boolToNat (bBot_s (x - x₀ + 1))) := by
    intro x
    rw [show c = height2Grid y₀ f0g f1g bBot bTop from rfl, height2Grid_step1_y0]
    have e1 : x - 1 - x₀ = x - x₀ - 1 := by omega
    have e2 : x + 1 - x₀ = x - x₀ + 1 := by omega
    simp only [f0g, f1g, bBot, e1, e2]
  have hstep1_y1_eq : ∀ x : Int, step c (x, y₀ + 1) =
      lifeRule (f1 (x - x₀))
        (boolToNat (f1 (x - x₀ - 1)) + boolToNat (f0 (x - x₀ - 1)) + boolToNat (f0 (x - x₀)) +
         boolToNat (f1 (x - x₀ + 1)) + boolToNat (f0 (x - x₀ + 1)) +
         boolToNat (bTop_s (x - x₀ - 1)) + boolToNat (bTop_s (x - x₀)) + boolToNat (bTop_s (x - x₀ + 1))) := by
    intro x
    rw [show c = height2Grid y₀ f0g f1g bBot bTop from rfl, height2Grid_step1_y1]
    have e1 : x - 1 - x₀ = x - x₀ - 1 := by omega
    have e2 : x + 1 - x₀ = x - x₀ + 1 := by omega
    simp only [f0g, f1g, bTop, e1, e2]
  have hrow_sum_le1 : ∀ (x y : Int),
      boolToNat (step c (x - 1, y)) + boolToNat (step c (x, y)) + boolToNat (step c (x + 1, y)) ≤ 1 := by
    intro x y
    by_cases h0 : y = y₀
    · subst h0
      rw [hstep1_y0_eq (x - 1), hstep1_y0_eq x, hstep1_y0_eq (x + 1)]
      have h := hBotQ (x - x₀)
      have e1 : x - 1 - x₀ = x - x₀ - 1 := by omega
      have e2 : x + 1 - x₀ = x - x₀ + 1 := by omega
      rw [e1, e2]
      exact h
    · by_cases h1 : y = y₀ + 1
      · subst h1
        rw [hstep1_y1_eq (x - 1), hstep1_y1_eq x, hstep1_y1_eq (x + 1)]
        have h := hTopQ (x - x₀)
        have e1 : x - 1 - x₀ = x - x₀ - 1 := by omega
        have e2 : x + 1 - x₀ = x - x₀ + 1 := by omega
        rw [e1, e2]
        exact h
      · rw [hstep1_out (x - 1) y h0 h1, hstep1_out x y h0 h1, hstep1_out (x + 1) y h0 h1]
        decide
  refine ⟨c, ?_, ?_, ?_⟩
  · -- MatchesSeed seed c
    intro p hp
    rcases p with ⟨px, py⟩
    have hbox := hR (px, py) hp
    have hy := hheight (px, py) hp
    have hin : 0 ≤ px - x₀ ∧ px - x₀ < (N : Int) := by
      rcases hbox with ⟨hx1, hx2, _, _⟩
      dsimp only [x₀, N]; omega
    have hback : px - x₀ + x₀ = px := by omega
    have hcs : py = y₀ ∨ py = y₀ + 1 := by omega
    rcases hcs with hy0 | hy1
    · rw [hy0, show c = height2Grid y₀ f0g f1g bBot bTop from rfl, height2Grid_row0 _ _ _ _ _ _ _ (by omega)]
      simp only [f0g, f0, hin, and_self, ↓reduceIte, hback]
    · rw [hy1, show c = height2Grid y₀ f0g f1g bBot bTop from rfl, height2Grid_row1 _ _ _ _ _ _ _ (by omega)]
      simp only [f1g, f1, hin, and_self, ↓reduceIte, hback]
  · -- 支撑限制在 y₀ - 4 ≤ y ≤ y₀ + 5
    intro p hp
    exact height2Grid_far y₀ f0g f1g bBot bTop p.1 p.2 (by omega)
  · -- 第 2 步全平面严格归零：任意 3×3 闭邻域至多 2 个活细胞！
    intro p
    rcases p with ⟨x, y⟩
    change step (step c) (x, y) = false
    have hrow_zero_or_le1 : ∀ (ry : Int),
        boolToNat (step c (x + -1, ry)) + boolToNat (step c (x + 0, ry)) + boolToNat (step c (x + 1, ry)) ≤
          (if ry = y₀ ∨ ry = y₀ + 1 then 1 else 0) := by
      intro ry
      by_cases h01 : ry = y₀ ∨ ry = y₀ + 1
      · simp only [h01, ↓reduceIte]
        have h := hrow_sum_le1 x ry
        have e1 : x + -1 = x - 1 := by omega
        have e2 : x + 0 = x := by omega
        rw [e1, e2]; exact h
      · simp only [h01, ↓reduceIte]
        have hne0 : ry ≠ y₀ := fun h => h01 (Or.inl h)
        have hne1 : ry ≠ y₀ + 1 := fun h => h01 (Or.inr h)
        rw [hstep1_out (x + -1) ry hne0 hne1, hstep1_out (x + 0) ry hne0 hne1,
          hstep1_out (x + 1) ry hne0 hne1]
        decide
    have htot : boolToNat (step c (x, y)) + liveNeighbors (step c) (x, y) ≤ 2 := by
      have hm := hrow_zero_or_le1 (y + -1)
      have h0 := hrow_zero_or_le1 (y + 0)
      have hp := hrow_zero_or_le1 (y + 1)
      have hsum_ind :
          (if y + -1 = y₀ ∨ y + -1 = y₀ + 1 then 1 else 0) +
          (if y + 0 = y₀ ∨ y + 0 = y₀ + 1 then 1 else 0) +
          (if y + 1 = y₀ ∨ y + 1 = y₀ + 1 then 1 else 0) ≤ 2 := by
        split <;> split <;> split <;> omega
      simp only [liveNeighbors, coordAdd, Int.add_zero] at hm h0 hp hsum_ind ⊢
      omega
    change lifeRule (step c (x, y)) (liveNeighbors (step c) (x, y)) = false
    cases hself : step c (x, y)
    · -- 自身死：活邻 ≤ 2 < 3，永不诞生！
      rw [hself, hbf] at htot
      cases hln : liveNeighbors (step c) (x, y) with
      | zero => rfl
      | succ n1 => cases n1 with
        | zero => rfl
        | succ n2 => cases n2 with
          | zero => rfl
          | succ _ => omega
    · -- 自身活：活邻 ≤ 1 < 2，必然死亡！
      rw [hself, hbt] at htot
      cases hln : liveNeighbors (step c) (x, y) with
      | zero => rfl
      | succ n1 => cases n1 with
        | zero => rfl
        | succ _ => omega

/-- **定理（高度 ≤ 2 无超稳定构型）**：
    标准 B3/S23 中**不存在任何**高度 ≤ 2（`y₀ ≤ p.2 ≤ y₀ + 1`，横向长度任意大！）的广义超稳定构型！ -/
theorem no_height2_superstable_pattern (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hheight with ⟨y₀, hy₀⟩
  rcases exists_height2_twoStep_annihilator seed y₀ hy₀ with ⟨c, hc, _, hdead2⟩
  rcases hss c hc with ⟨p, hp⟩
  rcases hp 2 with ⟨t, ht, hlive⟩
  have hsplit : t = 2 + (t - 2) := by omega
  rw [hsplit, evolve_add] at hlive
  have he2 : evolve c 2 = fun _ => false := funext hdead2
  rw [he2, evolve_empty] at hlive
  cases hlive

/-- **定理（宽度 ≤ 2 无超稳定构型）**：
    由 D₄ 90° 旋转等变性，标准 B3/S23 中也不存在任何宽度 ≤ 2（`x₀ ≤ p.1 ≤ x₀ + 1`，纵向高度任意大！）的超稳定构型！ -/
theorem no_width2_superstable_pattern (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hwidth with ⟨x₀, hx₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot90.apply
      state  := fun q => seed.state (D4.rot270.apply q) }
  have hrot : ∃ y₀ : Int, ∀ q ∈ rotSeed.domain, y₀ ≤ q.2 ∧ q.2 ≤ y₀ + 1 := by
    refine ⟨x₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    exact hx₀ (px, py) hp
  apply no_height2_superstable_pattern rotSeed hrot
  intro c hc
  let c' : Grid := fun p => c (D4.rot90.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot90.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot90.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot270.apply (D4.rot90.apply p) = p := D4.apply_inv_left D4.rot90 p
    rw [hinv] at h
    exact h
  rcases hss c' hc' with ⟨p, hp⟩
  refine ⟨D4.rot90.apply p, fun T => ?_⟩
  rcases hp T with ⟨t, ht, hlive⟩
  rw [evolve_d4_equivariant D4.rot90 c t p] at hlive
  exact ⟨t, ht, hlive⟩

/-- 垂直分离无扰动引理：若在前 `T` 代内 `g₁` 始终在 `y ≤ A` 存活、`g₂` 始终在 `y ≥ A + 3` 存活，
    则叠加格局 `g₁ ∨ g₂` 在所有 `t ≤ T` 代精确等于 `evolve g₁ t ∨ evolve g₂ t`。 -/
private theorem evolve_overlay_disjoint_y {g₁ g₂ : Grid} {A : Int} {T : Nat}
    (h1 : ∀ t : Nat, t < T → ∀ p : Coord, p.2 > A → evolve g₁ t p = false)
    (h2 : ∀ t : Nat, t < T → ∀ p : Coord, p.2 < A + 3 → evolve g₂ t p = false) :
    ∀ t : Nat, t ≤ T → ∀ p : Coord,
      evolve (overlayGrid g₁ g₂) t p = overlayGrid (evolve g₁ t) (evolve g₂ t) p := by
  intro t
  induction t with
  | zero => intro _ p; rfl
  | succ k ih =>
    intro hle p
    have hk : k < T := by omega
    change step (evolve (overlayGrid g₁ g₂) k) p =
      overlayGrid (step (evolve g₁ k)) (step (evolve g₂ k)) p
    rw [step_congr (ih (by omega)) p]
    by_cases hp : p.2 ≤ A + 1
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₁ k (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨_, _, hy1, hy2⟩
        have hz2 : evolve g₂ k (coordAdd p δ) = false := h2 k hk (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [overlayGrid, hz2, Bool.or_false]
      rw [step_local_agree hloc]
      have hs2 : step (evolve g₂ k) p = false :=
        step_uniform_neighborhood (evolve g₂ k) p false (fun dx dy _ _ _ hy2 =>
          h2 k hk (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
      simp only [overlayGrid, hs2, Bool.or_false]
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₂ k (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨_, _, hy1, hy2⟩
        have hz1 : evolve g₁ k (coordAdd p δ) = false := h1 k hk (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [overlayGrid, hz1, Bool.false_or]
      rw [step_local_agree hloc]
      have hs1 : step (evolve g₁ k) p = false :=
        step_uniform_neighborhood (evolve g₁ k) p false (fun dx dy _ _ hy1 _ =>
          h1 k hk (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
      simp only [overlayGrid, hs1, Bool.false_or]

/-- **定理（高度 ≤ 2 全可重燃定理：性质 R 对全部任意长高度 ≤ 2 构型成立）**：
    将 2 步湮灭器与远端高处 5 细胞滑翔机叠加，第 2 步时湮灭器全灭且滑翔机完好无损，
    并于第 `4 * K ≥ T` 步精确点亮原点 `(0, 0)`！ -/
theorem height2_reignitable (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1) :
    IsReignitable seed := by
  rcases hheight with ⟨y₀, hy₀⟩
  rcases exists_height2_twoStep_annihilator seed y₀ hy₀ with ⟨sw, hsw_match, hsw_supp, hsw_dead2⟩
  intro T
  let K : Nat := y₀.natAbs + T + 20
  let gl : Grid := gliderGrid (-(K : Int), (K : Int))
  let c : Grid := overlayGrid sw gl
  have h1 : ∀ t : Nat, t < 2 → ∀ p : Coord, p.2 > y₀ + 6 → evolve sw t p = false := by
    intro t ht p hp
    have hloc : ∀ δ : Coord, InBox t δ → sw (coordAdd p δ) = (fun _ => false) (coordAdd p δ) := by
      intro δ hδ
      rcases hδ with ⟨_, _, hy1, _⟩
      exact hsw_supp (coordAdd p δ) (Or.inr (by dsimp only [coordAdd]; omega))
    rw [evolve_local_agree (g₂ := fun _ => false) t p hloc, evolve_empty]
  have h2 : ∀ t : Nat, t < 2 → ∀ p : Coord, p.2 < y₀ + 6 + 3 → evolve gl t p = false := by
    intro t ht p hp
    cases hv : evolve gl t p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) t p hv
      dsimp only [K] at hb; omega
  have hc : MatchesSeed seed c := by
    intro p hp
    have hy := hy₀ p hp
    have hgl0 : gl p = false := h2 0 (by omega) p (by omega)
    simp only [c, overlayGrid, hgl0, Bool.or_false]
    exact hsw_match p hp
  have he2 : evolve c 2 = evolve gl 2 := by
    funext p
    rw [evolve_overlay_disjoint_y h1 h2 2 (Nat.le_refl 2) p]
    simp only [overlayGrid, hsw_dead2 p, Bool.false_or]
  refine ⟨c, hc, 4 * K, by dsimp only [K]; omega, ?_⟩
  have hsplit : 4 * K = 2 + (4 * K - 2) := by dsimp only [K]; omega
  rw [hsplit, evolve_add, he2, ← evolve_add, ← hsplit]
  exact glider_hits_origin K

/-- **定理（宽度 ≤ 2 全可重燃定理）**。 -/
theorem width2_reignitable (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1) :
    IsReignitable seed := by
  rcases hwidth with ⟨x₀, hx₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot90.apply
      state  := fun q => seed.state (D4.rot270.apply q) }
  have hrot : ∃ y₀ : Int, ∀ q ∈ rotSeed.domain, y₀ ≤ q.2 ∧ q.2 ≤ y₀ + 1 := by
    refine ⟨x₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    exact hx₀ (px, py) hp
  intro T
  rcases height2_reignitable rotSeed hrot T with ⟨c, hc, t, ht, hlive⟩
  let c' : Grid := fun p => c (D4.rot90.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot90.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot90.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot270.apply (D4.rot90.apply p) = p := D4.apply_inv_left D4.rot90 p
    rw [hinv] at h
    exact h
  refine ⟨c', hc', t, ht, ?_⟩
  rw [evolve_d4_equivariant D4.rot90 c t (0, 0)]
  exact hlive

/-- 推论：高度 ≤ 2 与宽度 ≤ 2（任意长度）均不存在原点永久死核（¬D）。 -/
theorem no_height2_deadCore (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (height2_reignitable seed hheight)

theorem no_width2_deadCore (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (width2_reignitable seed hwidth)

end IceNineLife
