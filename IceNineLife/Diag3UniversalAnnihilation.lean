/-
  IceNineLife/Diag3UniversalAnnihilation.lean

  标准康威生命游戏（B3/S23）中无条件的 `T = 1` 对角半平面普适剥离定理、
  单对角线有限蒸发定理、`Diag-3`（`x - y` 与 `x + y` 双族宽 ≤ 3）普适有限支撑湮灭定理，
  以及与正交半平面 `T = 1` 剥离不可能性的锐利二分定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  1. **`universal_diagHalfPlane_T1_peel`（普适 `T = 1` 对角半平面有限支撑剥离定理）**：
     对任意有限支撑在 `{x - y ≥ 0}` 中的格局 `S`，存在有限支撑外衬
     `E ⊆ {-11 ≤ x - y ≤ -1}`（与 `{x - y ≥ 0}` 严格不相交），使得仅演化 **1 步**即满足：
     `∀ x y, x - y ≤ 0 → step (overlayGrid S E) (x, y) = false`！
  2. **`diag1_finite_evaporates`（有限单对角线零外衬自动蒸发定理）**：
     任何有限支撑在单条 45° 对角线 `{x - y = c}` 上的格局，无需任何外部辅助，
     在至多 `(b - a + 1)` 步内完全蒸发为空平面 `fun _ => false`。
  3. **`universal_diagMinus3_finiteSupport_annihilable` & `universal_diagPlus3_finiteSupport_annihilable`**：
     利用 `D₄` 对合 `σ(x, y) = (y + 1, x - 1)` 将上下两侧 `T = 1` 剥离外衬无干扰叠加
     （`d ≤ -1` 与 `d ≥ 3` 间距 4，在 `d ≤ 0` 与 `d ≥ 2` 的 3×3 邻域中互不可见！），
     仅 1 步即把任意有限 `Diag-3` 构型压缩至单条对角线 `{x - y = d₀ + 1}`，继而自动蒸发至全空！
  4. **全部 8 项普适推论**：
     对一切满足 `d₀ ≤ x - y ≤ d₀ + 2` 或 `u₀ ≤ x + y ≤ u₀ + 2` 的有限种子 `seed`，严格证明：
     - `diagMinus3_reignitable` / `diagPlus3_reignitable`（任意点任意晚时刻可重燃 `R`）；
     - `no_diagMinus3_superstable_pattern` / `no_diagPlus3_superstable_pattern`（绝非超稳定 `¬S`）；
     - `no_diagMinus3_deadCore` / `no_diagPlus3_deadCore`（绝无原点永久死核 `¬D`）；
     - `no_diagMinus3_blackHole_via_annihilation` / `no_diagPlus3_blackHole_via_annihilation`（绝非黑洞 `¬B`）。
  5. **`no_orth_halfplane_T1_peeler`（正交 vs 对角 `T = 1` 半平面剥离锐利二分）**：
     存在仅含 4 个活细胞的有限构型 `S ⊆ {y ≥ 0}`，对**任何**（哪怕无限支撑的）外部格局 `E ⊆ {y ≤ -1}`，
     都不可能在 1 步内令 `y = 0` 全灭！与对角 `T = 1` 普适剥离形成绝对锐利对比。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.DeadCoreAndObliteration
import IceNineLife.SharpObstructions
import IceNineLife.Pitch4LatticeAnnihilation
import IceNineLife.Diag3UniversalAnnihilationCert

namespace IceNineLife

/-! ### 第一部分：9-位 SWAR 局部 1 步全灭检验的纯内核可靠性 -/

private def diagStepBit (c n0 n1 n2 n3 n4 n5 n6 n7 : Bool) : Bool :=
  let s0 := xor n0 n1; let k0 := n0 && n1
  let s1 := xor n2 n3; let k1 := n2 && n3
  let s2 := xor n4 n5; let k2 := n4 && n5
  let s3 := xor n6 n7; let k3 := n6 && n7
  let s01 := xor s0 s1; let c01 := s0 && s1
  let s23 := xor s2 s3; let c23 := s2 && s3
  let sum0 := xor s01 s23; let ca0 := s01 && s23
  let t0 := xor k0 k1; let u0 := (k0 && k1) || (t0 && k2); let v0 := xor t0 k2
  let t1 := xor k3 c01; let u1 := (k3 && c01) || (t1 && c23); let v1 := xor t1 c23
  let t2 := xor v0 v1; let u2 := (v0 && v1) || (t2 && ca0); let sum1 := xor t2 ca0
  let ge4 := u0 || u1 || u2
  (!ge4) && sum1 && (sum0 || c)

private theorem diagStepBit_eq_lifeRule (c n0 n1 n2 n3 n4 n5 n6 n7 : Bool) :
    diagStepBit c n0 n1 n2 n3 n4 n5 n6 n7 =
      lifeRule c (boolToNat n0 + boolToNat n1 + boolToNat n2 + boolToNat n3 +
                  boolToNat n4 + boolToNat n5 + boolToNat n6 + boolToNat n7) := by
  cases c <;> cases n0 <;> cases n1 <;> cases n2 <;> cases n3 <;>
  cases n4 <;> cases n5 <;> cases n6 <;> cases n7 <;> rfl

private theorem diagCol9_testBit (P b j : Nat) (hj : j < 9) :
    (diagCol9 P b).testBit j =
      if j < 2 then true
      else if j < 6 then b.testBit (j - 2)
      else P.testBit (j - 6) := by
  unfold diagCol9
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change (false || b.testBit 0 && true || false) = b.testBit 0; simp
  · change (false || b.testBit 1 && true || false) = b.testBit 1; simp
  · change (false || b.testBit 2 && true || false) = b.testBit 2; simp
  · change (false || b.testBit 3 && true || false) = b.testBit 3; simp
  · change (false || b.testBit 4 && false || P.testBit 0 && true) = P.testBit 0; simp
  · change (false || b.testBit 5 && false || P.testBit 1 && true) = P.testBit 1; simp
  · change (false || b.testBit 6 && false || P.testBit 2 && true) = P.testBit 2; simp

private theorem diagValidStepSwar_bit {P0 P1 P2 b0 b1 b2 : Nat}
    (hok : diagValidStepSwar P0 P1 P2 b0 b1 b2 = true)
    (j : Nat) (hj1 : 2 ≤ j) (hj2 : j ≤ 6) :
    let c0 := diagCol9 P0 b0
    let c1 := diagCol9 P1 b1
    let c2 := diagCol9 P2 b2
    lifeRule (c1.testBit j)
      (boolToNat (c0.testBit j) + boolToNat (c0.testBit (j - 1)) + boolToNat (c0.testBit (j - 2)) +
       boolToNat (c1.testBit (j + 1)) + boolToNat (c1.testBit (j - 1)) +
       boolToNat (c2.testBit (j + 2)) + boolToNat (c2.testBit (j + 1)) + boolToNat (c2.testBit j)) = false := by
  unfold diagValidStepSwar at hok
  simp only [beq_iff_eq] at hok
  have hbit0 := congrArg (fun x => x.testBit j) hok
  rw [Nat.zero_testBit] at hbit0
  have hm5 : (124 : Nat).testBit j = true := by
    have hjc : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hjc with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hge1 : 1 ≤ j := by omega
  have hge2 : 2 ≤ j := by omega
  have hadd1 : 1 + j = j + 1 := by omega
  have hadd2 : 2 + j = j + 2 := by omega
  have hxor_t : ∀ b : Bool, xor true b = !b := fun b => by cases b <;> rfl
  dsimp only at hbit0 ⊢
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hm5, hge1, hge2, decide_true, Bool.true_and, Bool.and_true,
    hadd1, hadd2, hxor_t] at hbit0
  rw [← diagStepBit_eq_lifeRule]
  exact hbit0

private theorem diagValidStepSwar_sound {G : Grid} {u : Int} {P0 P1 P2 b0 b1 b2 : Nat}
    (hok : diagValidStepSwar P0 P1 P2 b0 b1 b2 = true)
    (h0 : ∀ j : Nat, j < 9 → G (u - 1, (u - 1) - ((j : Int) - 6)) = (diagCol9 P0 b0).testBit j)
    (h1 : ∀ j : Nat, j < 9 → G (u,     u - ((j : Int) - 6))       = (diagCol9 P1 b1).testBit j)
    (h2 : ∀ j : Nat, j < 9 → G (u + 1, (u + 1) - ((j : Int) - 6)) = (diagCol9 P2 b2).testBit j)
    (d : Int) (hd1 : -4 ≤ d) (hd2 : d ≤ 0) :
    step G (u, u - d) = false := by
  let j : Nat := (d + 6).toNat
  have hj1 : 2 ≤ j := by dsimp [j]; omega
  have hj2 : j ≤ 6 := by dsimp [j]; omega
  have hd_eq : (j : Int) - 6 = d := by dsimp [j]; omega
  have hbit := diagValidStepSwar_bit hok j hj1 hj2
  unfold step liveNeighbors coordAdd; dsimp only
  have e_c  : (u, u - d) = (u, u - ((j : Int) - 6)) := by ext <;> omega
  have e_0  : (u + -1, u - d + -1) = (u - 1, (u - 1) - ((j : Int) - 6)) := by ext <;> omega
  have e_1  : (u + -1, u - d + 0)  = (u - 1, (u - 1) - (((j - 1 : Nat) : Int) - 6)) := by ext <;> omega
  have e_2  : (u + -1, u - d + 1)  = (u - 1, (u - 1) - (((j - 2 : Nat) : Int) - 6)) := by ext <;> omega
  have e_3  : (u + 0,  u - d + -1) = (u, u - (((j + 1 : Nat) : Int) - 6)) := by ext <;> omega
  have e_4  : (u + 0,  u - d + 1)  = (u, u - (((j - 1 : Nat) : Int) - 6)) := by ext <;> omega
  have e_5  : (u + 1,  u - d + -1) = (u + 1, (u + 1) - (((j + 2 : Nat) : Int) - 6)) := by ext <;> omega
  have e_6  : (u + 1,  u - d + 0)  = (u + 1, (u + 1) - (((j + 1 : Nat) : Int) - 6)) := by ext <;> omega
  have e_7  : (u + 1,  u - d + 1)  = (u + 1, (u + 1) - ((j : Int) - 6)) := by ext <;> omega
  rw [e_0, e_1, e_2, e_3, e_4, e_5, e_6, e_7, e_c,
      h1 j (by omega), h0 j (by omega), h0 (j - 1) (by omega), h0 (j - 2) (by omega),
      h1 (j + 1) (by omega), h1 (j - 1) (by omega),
      h2 (j + 2) (by omega), h2 (j + 1) (by omega), h2 j (by omega)]
  exact hbit

/-! ### 第二部分：周期-4 稳态尾、周期-2 毯层、左/右 4-细胞端帽的有限纯内核验证 -/

/-- 周期-4 稳态尾 `[1, 5, 0, 1]`（在 `u % 4 = 0` 时状态 `s = (b(-1)<<<4) ||| b(0) = (1<<<4) ||| 1 = 17`）。 -/
def diagCyc (u : Int) : Nat :=
  let r := ((u % 4) + 4) % 4
  if r == 0 then 1 else if r == 1 then 5 else if r == 2 then 0 else 1

private theorem diagCyc_eq_of_mod4 {a b : Int} (h : ((a % 4) + 4) % 4 = ((b % 4) + 4) % 4) :
    diagCyc a = diagCyc b := by
  unfold diagCyc; dsimp only; rw [h]

private theorem diagCyc_mod4 (u : Int) : diagCyc (u + 4) = diagCyc u :=
  diagCyc_eq_of_mod4 (by omega)

private theorem diagCyc_step_ok (u : Int) :
    diagValidStepSwar 0 0 0 (diagCyc (u - 1)) (diagCyc u) (diagCyc (u + 1)) = true := by
  have h : ∀ r : Int, 0 ≤ r → r < 4 →
      diagCyc (u - 1) = diagCyc (r - 1) ∧ diagCyc u = diagCyc r ∧ diagCyc (u + 1) = diagCyc (r + 1) →
      diagValidStepSwar 0 0 0 (diagCyc (u - 1)) (diagCyc u) (diagCyc (u + 1)) = true := by
    intro r hr1 hr2 ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hrc with rfl | rfl | rfl | rfl <;> rfl
  let r := ((u % 4) + 4) % 4
  apply h r (by dsimp [r]; omega) (by dsimp [r]; omega)
  exact ⟨diagCyc_eq_of_mod4 (by dsimp [r]; omega),
         diagCyc_eq_of_mod4 (by dsimp [r]; omega),
         diagCyc_eq_of_mod4 (by dsimp [r]; omega)⟩

/-- 显式有限外衬构造（支撑严格落在 `u ∈ [uL - 2, uR + 1], d ∈ [-11, -1]` 内，其中 `u = x, d = x - y`）。 -/
def diagExtGrid (uL uR : Int) (b_fn : Int → Nat) : Grid :=
  fun p =>
    let u := p.1
    let d := p.1 - p.2
    if uL ≤ u ∧ u ≤ uR then
      if d = -5 ∨ d = -6 ∨ d = -8 then true
      else if d = -7 ∨ d = -11 then decide (u % 2 = 0)
      else if -4 ≤ d ∧ d ≤ -1 then (b_fn u).testBit (d + 4).toNat
      else false
    else if (u = uL - 2 ∧ (d = -10 ∨ d = -6)) ∨ (u = uL - 1 ∧ (d = -8 ∨ d = -6)) then true
    else if u = uR + 1 ∧ (d = -8 ∨ d = -6 ∨ d = -5 ∨ d = -1) then true
    else false

/-- 左端帽局部样本网格（以 `uL = 0` 为基准，用于有限 `rfl` 校验）。 -/
private def diagLeftCapSample (u d : Int) : Bool :=
  if 0 ≤ u then
    if d = -5 ∨ d = -6 ∨ d = -8 then true
    else if d = -7 ∨ d = -11 then decide (u % 2 = 0)
    else if -4 ≤ d ∧ d ≤ -1 then (diagCyc u).testBit (d + 4).toNat
    else false
  else if (u = -2 ∧ (d = -10 ∨ d = -6)) ∨ (u = -1 ∧ (d = -8 ∨ d = -6)) then true
  else false

/-- 右端帽局部样本网格（以 `uR = 0` 为基准，用于有限 `rfl` 校验）。 -/
private def diagRightCapSample (u d : Int) : Bool :=
  if u ≤ 0 then
    if d = -5 ∨ d = -6 ∨ d = -8 then true
    else if d = -7 ∨ d = -11 then decide (u % 2 = 0)
    else if -4 ≤ d ∧ d ≤ -1 then (diagCyc u).testBit (d + 4).toNat
    else false
  else if u = 1 ∧ (d = -8 ∨ d = -6 ∨ d = -5 ∨ d = -1) then true
  else false

/-- 周期-2 毯层局部样本网格（用于 `d ∈ [-12, -7]` 有限 `rfl` 校验）。 -/
private def diagBlanketSample (u d : Int) : Bool :=
  if d = -5 ∨ d = -6 ∨ d = -8 then true
  else if d = -7 ∨ d = -11 then decide (u % 2 = 0)
  else false

private def diagSampleStep (f : Int → Int → Bool) (u d : Int) : Bool :=
  let n :=
    boolToNat (f (u - 1) d) + boolToNat (f (u - 1) (d - 1)) + boolToNat (f (u - 1) (d - 2)) +
    boolToNat (f u (d + 1)) + boolToNat (f u (d - 1)) +
    boolToNat (f (u + 1) (d + 2)) + boolToNat (f (u + 1) (d + 1)) + boolToNat (f (u + 1) d)
  lifeRule (f u d) n

private theorem diagLeftCap_check :
    (List.range 7).all (fun du =>
      (List.range 13).all fun dd =>
        !diagSampleStep diagLeftCapSample ((du : Int) - 3) ((dd : Int) - 12)) = true := rfl

private theorem diagRightCap_check :
    (List.range 6).all (fun du =>
      (List.range 13).all fun dd =>
        !diagSampleStep diagRightCapSample ((du : Int) - 3) ((dd : Int) - 12)) = true := rfl

private theorem diagBlanket_check :
    (List.range 2).all (fun du =>
      (List.range 6).all fun dd =>
        !diagSampleStep diagBlanketSample (du : Int) ((dd : Int) - 12)) = true := rfl

private theorem diagSampleStep_eq_step {G : Grid} (f : Int → Int → Bool) {u u' d : Int}
    (h00 : G (u, u - d) = f u' d)
    (hm0 : G (u - 1, (u - 1) - d) = f (u' - 1) d)
    (hm1 : G (u - 1, (u - 1) - (d - 1)) = f (u' - 1) (d - 1))
    (hm2 : G (u - 1, (u - 1) - (d - 2)) = f (u' - 1) (d - 2))
    (h0p : G (u, u - (d + 1)) = f u' (d + 1))
    (h0m : G (u, u - (d - 1)) = f u' (d - 1))
    (hp2 : G (u + 1, (u + 1) - (d + 2)) = f (u' + 1) (d + 2))
    (hp1 : G (u + 1, (u + 1) - (d + 1)) = f (u' + 1) (d + 1))
    (hp0 : G (u + 1, (u + 1) - d) = f (u' + 1) d) :
    step G (u, u - d) = diagSampleStep f u' d := by
  unfold step liveNeighbors coordAdd diagSampleStep; dsimp only
  have e0 : (u + -1, u - d + -1) = (u - 1, (u - 1) - d) := by ext <;> omega
  have e1 : (u + -1, u - d + 0)  = (u - 1, (u - 1) - (d - 1)) := by ext <;> omega
  have e2 : (u + -1, u - d + 1)  = (u - 1, (u - 1) - (d - 2)) := by ext <;> omega
  have e3 : (u + 0,  u - d + -1) = (u, u - (d + 1)) := by ext <;> omega
  have e4 : (u + 0,  u - d + 1)  = (u, u - (d - 1)) := by ext <;> omega
  have e5 : (u + 1,  u - d + -1) = (u + 1, (u + 1) - (d + 2)) := by ext <;> omega
  have e6 : (u + 1,  u - d + 0)  = (u + 1, (u + 1) - (d + 1)) := by ext <;> omega
  have e7 : (u + 1,  u - d + 1)  = (u + 1, (u + 1) - d) := by ext <;> omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, h00, hm0, hm1, hm2, h0p, h0m, hp2, hp1, hp0]

/-! ### 第三部分：152-节点证书的反向归纳序列抽取 -/

private theorem diagListToMask_testBit (L : List Nat) (s : Nat) :
    (diagListToMask L).testBit s = true ↔ s ∈ L := by
  induction L with
  | nil => simp [diagListToMask]
  | cons a rest ih =>
    unfold diagListToMask
    rw [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with h1 | h2
      · left
        rw [Nat.testBit_shiftLeft] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hlt : s - a = 0 := by
          apply Classical.byContradiction; intro hne
          have hge1 : 1 ≤ s - a := by omega
          have hf : (1 : Nat).testBit (s - a) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge1))
          rw [hf] at h1; cases h1.2
        omega
      · exact Or.inr h2
    · intro h
      rcases h with rfl | h2
      · left; rw [Nat.testBit_shiftLeft]; simp
      · exact Or.inr h2

private theorem diagCert_all_nodes_ok (id : Nat) (hid : id < 152) : diagCheckNode id = true := by
  have hstep : ∀ lo : Nat, diagCheckRange lo 19 = true → lo ≤ id → id < lo + 19 → diagCheckNode id = true := by
    intro lo hc h1 h2
    have h := List.all_eq_true.mp hc (id - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (id - lo) = id := by omega
    rwa [heq] at h
  by_cases h0 : id < 19
  · exact hstep 0 diagCert_nodes_0 (by omega) h0
  · by_cases h1 : id < 38
    · exact hstep 19 diagCert_nodes_1 (by omega) h1
    · by_cases h2 : id < 57
      · exact hstep 38 diagCert_nodes_2 (by omega) h2
      · by_cases h3 : id < 76
        · exact hstep 57 diagCert_nodes_3 (by omega) h3
        · by_cases h4 : id < 95
          · exact hstep 76 diagCert_nodes_4 (by omega) h4
          · by_cases h5 : id < 114
            · exact hstep 95 diagCert_nodes_5 (by omega) h5
            · by_cases h6 : id < 133
              · exact hstep 114 diagCert_nodes_6 (by omega) h6
              · exact hstep 133 diagCert_nodes_7 (by omega) (by omega)

private theorem diagCert_all_mask_states_ok (id : Nat) (hid : id < 152) :
    diagCheckMaskStatesOne id = true := by
  have hstep : ∀ lo : Nat, ((List.range 38).all fun k => diagCheckMaskStatesOne (lo + k)) = true →
      lo ≤ id → id < lo + 38 → diagCheckMaskStatesOne id = true := by
    intro lo hc h1 h2
    have h := List.all_eq_true.mp hc (id - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (id - lo) = id := by omega
    rwa [heq] at h
  by_cases h0 : id < 38
  · exact hstep 0 (by simpa using diagCert_mask_states_0) (by omega) h0
  · by_cases h1 : id < 76
    · exact hstep 38 diagCert_mask_states_1 (by omega) h1
    · by_cases h2 : id < 114
      · exact hstep 76 diagCert_mask_states_2 (by omega) h2
      · exact hstep 114 diagCert_mask_states_3 (by omega) (by omega)

private theorem diagCert_all_exits_ok (id : Nat) (hid : id < 152) :
    diagCheckExitOne id = true := by
  have hstep : ∀ lo : Nat, ((List.range 38).all fun k => diagCheckExitOne (lo + k)) = true →
      lo ≤ id → id < lo + 38 → diagCheckExitOne id = true := by
    intro lo hc h1 h2
    have h := List.all_eq_true.mp hc (id - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (id - lo) = id := by omega
    rwa [heq] at h
  by_cases h0 : id < 38
  · exact hstep 0 (by simpa using diagCert_exits_0) (by omega) h0
  · by_cases h1 : id < 76
    · exact hstep 38 diagCert_exits_1 (by omega) h1
    · by_cases h2 : id < 114
      · exact hstep 76 diagCert_exits_2 (by omega) h2
      · exact hstep 114 diagCert_exits_3 (by omega) (by omega)

private theorem diagCert_mask_iff_mem (id : Nat) (hid : id < 152) (s : Nat) :
    (diagCertMask id).testBit s = true ↔ s ∈ diagCertStates id := by
  have h := diagCert_all_mask_states_ok id hid
  unfold diagCheckMaskStatesOne at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2, diagListToMask_testBit]

private theorem diagCert_state_lt256 (id : Nat) (hid : id < 152) (s : Nat)
    (hs : (diagCertMask id).testBit s = true) : s < 256 := by
  have h := diagCert_all_mask_states_ok id hid
  unfold diagCheckMaskStatesOne at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hmem : s ∈ diagCertStates id := (diagCert_mask_iff_mem id hid s).mp hs
  exact of_decide_eq_true (List.all_eq_true.mp h.1 s hmem)

private theorem diagCheckPredList_sound (P0 P1 Pc maskId : Nat) :
    ∀ (packed : Nat) (L : List Nat),
      diagCheckPredList P0 P1 Pc maskId packed L = true →
      ∀ sn ∈ L, ∃ b0 : Nat, b0 < 16 ∧
        maskId.testBit ((b0 <<< 4) ||| (sn >>> 4)) = true ∧
        diagValidStepSwar P0 P1 Pc b0 (sn >>> 4) (sn &&& 15) = true := by
  intro packed L
  induction L generalizing packed with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
    intro hok sn hmem
    unfold diagCheckPredList at hok
    simp only [Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hmem with rfl | hrest
    · refine ⟨packed &&& 15, ?_, hok.1.1, hok.1.2⟩
      have h15 : (15 : Nat) = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
    · exact ih (packed >>> 4) hok.2 sn hrest

private theorem diagCert_step_back (id Pc : Nat) (hid : id < 152) (hPc : Pc < 8) :
    let nid := diagCertNxt id Pc
    nid < 152 ∧
    diagCertP2 nid = (((diagCertP2 id &&& 7) <<< 3) ||| Pc) ∧
    ∀ sn : Nat, (diagCertMask nid).testBit sn = true →
      ∃ b0 : Nat, b0 < 16 ∧
        (diagCertMask id).testBit ((b0 <<< 4) ||| (sn >>> 4)) = true ∧
        diagValidStepSwar (diagCertP2 id >>> 3) (diagCertP2 id &&& 7) Pc b0 (sn >>> 4) (sn &&& 15) = true := by
  have hnode := diagCert_all_nodes_ok id hid
  unfold diagCheckNode at hnode
  have hpc := List.all_eq_true.mp hnode Pc (List.mem_range.mpr hPc)
  dsimp only at hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpc
  refine ⟨hpc.1.1, hpc.1.2, fun sn hsn => ?_⟩
  have hmem : sn ∈ diagCertStates (diagCertNxt id Pc) := (diagCert_mask_iff_mem _ hpc.1.1 sn).mp hsn
  exact diagCheckPredList_sound _ _ _ _ _ _ hpc.2 sn hmem

private theorem diagRunZeroPath_spec :
    ∀ (bs : List Nat) (s0 sEnd : Nat),
      s0 < 256 →
      diagRunZeroPath s0 bs = some sEnd →
      (∀ i : Nat, i < bs.length → bs.getD i 0 < 16) ∧
      (∀ i : Nat, i < bs.length →
        let b_m1 := if i = 0 then s0 >>> 4 else if i = 1 then s0 &&& 15 else bs.getD (i - 2) 0
        let b_0  := if i = 0 then s0 &&& 15 else bs.getD (i - 1) 0
        let b_1  := bs.getD i 0
        diagValidStepSwar 0 0 0 b_m1 b_0 b_1 = true) ∧
      (bs.length ≥ 2 →
        sEnd = ((bs.getD (bs.length - 2) 0) <<< 4) ||| (bs.getD (bs.length - 1) 0)) ∧
      (bs.length = 1 →
        sEnd = ((s0 &&& 15) <<< 4) ||| (bs.getD 0 0)) ∧
      (bs.length = 0 → sEnd = s0) := by
  intro bs
  induction bs with
  | nil =>
    intro s0 sEnd _ hrun
    unfold diagRunZeroPath at hrun; injection hrun with hs
    exact ⟨fun i h => by simp at h, fun i h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => hs.symm⟩
  | cons a rest ih =>
    intro s0 sEnd hs0 hrun
    unfold diagRunZeroPath at hrun
    by_cases hok : (decide (a < 16) && diagValidStepSwar 0 0 0 (s0 >>> 4) (s0 &&& 15) a) = true
    · simp only [hok, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      let s1 := ((s0 &&& 15) <<< 4) ||| a
      have hs1_lt : s1 < 256 := by
        have hlo : s0 &&& 15 < 16 := by
          have h15 : (15 : Nat) = 2 ^ 4 - 1 := rfl
          rw [h15, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
        have hsh : (s0 &&& 15) <<< 4 = (s0 &&& 15) * 16 := Nat.shiftLeft_eq _ 4
        have hor : ((s0 &&& 15) * 16) ||| a < 2 ^ 8 :=
          Nat.or_lt_two_pow (by omega) (by omega)
        dsimp only [s1]; rw [hsh]; exact hor
      have hs1_hi : s1 >>> 4 = s0 &&& 15 := by
        apply Nat.eq_of_testBit_eq; intro k
        dsimp only [s1]
        rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha_hi : a.testBit (4 + k) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 4 from hok.1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + k)))
        have hsub : 4 + k - 4 = k := by omega
        simp [ha_hi, hsub]
      have hs1_lo : s1 &&& 15 = a := by
        apply Nat.eq_of_testBit_eq; intro k
        dsimp only [s1]
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hk : k < 4
        · have h15k : (15 : Nat).testBit k = true := by
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> rfl
          have hnk : ¬ (4 ≤ k) := by omega
          simp [h15k, hnk]
        · have h15k : (15 : Nat).testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k)))
          have hak : a.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 4 from hok.1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k)))
          simp [h15k, hak]
      rcases ih s1 sEnd hs1_lt hrun with ⟨hlt, hst, hge2, heq1, heq0⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hok.1
        | succ k => exact hlt k (by simp at hi; omega)
      · intro i hi
        cases i with
        | zero => exact hok.2
        | succ k =>
          have hk := hst k (by simp at hi; omega)
          dsimp only at hk ⊢
          cases k with
          | zero =>
            simp only [↓reduceIte, hs1_hi, hs1_lo] at hk
            exact hk
          | succ m =>
            have hne1 : m + 1 ≠ 0 := by omega
            cases m with
            | zero =>
              simp only [hne1, ↓reduceIte, hs1_lo] at hk
              exact hk
            | succ j =>
              have hj1 : j + 2 ≠ 0 := by omega
              have hj2 : j + 2 ≠ 1 := by omega
              simp only [hj1, hj2, ↓reduceIte] at hk
              have hg1 : (a :: rest).getD (j + 1) 0 = rest.getD j 0 := rfl
              have hg2 : (a :: rest).getD (j + 2) 0 = rest.getD (j + 1) 0 := rfl
              have hg3 : (a :: rest).getD (j + 3) 0 = rest.getD (j + 2) 0 := rfl
              simpa [hg1, hg2, hg3] using hk
      · intro hlen
        cases hrest : rest with
        | nil => simp [hrest] at hlen
        | cons b rest' =>
          cases rest' with
          | nil =>
            subst hrest
            have h1 := heq1 rfl
            rw [hs1_lo] at h1
            exact h1
          | cons c rest'' =>
            subst hrest
            exact hge2 (by simp)
      · intro hlen
        cases hrest : rest with
        | nil => subst hrest; exact heq0 rfl
        | cons _ _ => simp [hrest] at hlen
      · intro hlen; simp at hlen
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

private def diagTrace (P : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => diagCertNxt (diagTrace P i) (P i)

/-- 给定任意有限输入列 `P : Nat → Nat`（`P i < 8`，且 `i < 3` 或 `i ≥ W + 3` 时 `P i = 0`），
    由 152-节点证书构造整段控制序列 `b_all : List Nat`（长 `M`，`M % 4 = 0`，起止态均为 `S0 = 17`），
    在每个位置 `k < M` 均满足 `diagValidStepSwar`！ -/
private theorem diagCert_build_full_seq (W : Nat) (P : Nat → Nat)
    (hPlt : ∀ i : Nat, P i < 8)
    (_hPzero_lo : ∀ i : Nat, i < 3 → P i = 0)
    (hPzero_hi : ∀ i : Nat, i ≥ W + 3 → P i = 0) :
    ∃ (b_all : List Nat),
      b_all.length ≥ W + 13 ∧
      b_all.length % 4 = 0 ∧
      (∀ k : Nat, k < b_all.length → b_all.getD k 0 < 16) ∧
      b_all.getD (b_all.length - 2) 0 = 1 ∧
      b_all.getD (b_all.length - 1) 0 = 1 ∧
      ∀ k : Nat, k < b_all.length →
        let bm1 := if k = 0 then 1 else if k = 1 then 1 else b_all.getD (k - 2) 0
        let b0  := if k = 0 then 1 else b_all.getD (k - 1) 0
        let b1  := b_all.getD k 0
        let Pm1 := if k < 10 then 0 else P (k - 10)
        let P0  := if k < 9  then 0 else P (k - 9)
        let P1  := if k < 8  then 0 else P (k - 8)
        diagValidStepSwar Pm1 P0 P1 bm1 b0 b1 = true := by
  let T : Nat := W + 5
  let trace := diagTrace P
  have htrace : ∀ i : Nat, trace i < 152 ∧
      diagCertP2 (trace i) = (((if i < 2 then 0 else P (i - 2)) <<< 3) ||| (if i < 1 then 0 else P (i - 1))) := by
    intro i
    induction i with
    | zero => exact ⟨by dsimp [trace, diagTrace]; decide, by dsimp [trace, diagTrace]; exact diagCert_p2_0⟩
    | succ k ih =>
      rcases ih with ⟨hk_lt, hk_p2⟩
      have hst := diagCert_step_back (trace k) (P k) hk_lt (hPlt k)
      refine ⟨hst.1, ?_⟩
      change diagCertP2 (diagCertNxt (trace k) (P k)) = _
      rw [hst.2.1, hk_p2]
      have hlo : (((if k < 2 then 0 else P (k - 2)) <<< 3) ||| (if k < 1 then 0 else P (k - 1))) &&& 7 =
          (if k < 1 then 0 else P (k - 1)) := by
        have hlt7 : (if k < 1 then 0 else P (k - 1)) < 8 := by split; omega; exact hPlt _
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hj : j < 3
        · have h7 : (7 : Nat).testBit j = true := by
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl | rfl <;> rfl
          have hnj : ¬ (3 ≤ j) := by omega
          simp [h7, hnj]
        · have h7 : (7 : Nat).testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ j)))
          have hpj : (if k < 1 then 0 else P (k - 1)).testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (if k < 1 then 0 else P (k - 1)) < 2 ^ 3 from hlt7) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ j)))
          rw [h7, hpj]; simp
      rw [hlo]
      have h1 : (if k + 1 < 2 then 0 else P (k + 1 - 2)) = (if k < 1 then 0 else P (k - 1)) := by
        cases k with
        | zero => rfl
        | succ m => rfl
      have h2 : (if k + 1 < 1 then 0 else P (k + 1 - 1)) = P k := by simp
      rw [h1, h2]
  -- At i = T = W + 5, both P(T-2) = P(W+3) = 0 and P(T-1) = P(W+4) = 0, so diagCertP2 (trace T) = 0!
  have hT_lt : trace T < 152 := (htrace T).1
  have hT_p2 : diagCertP2 (trace T) = 0 := by
    rw [(htrace T).2]
    have h1 : ¬ (T < 2) := by dsimp [T]; omega
    have h2 : ¬ (T < 1) := by dsimp [T]; omega
    simp only [h1, h2, ↓reduceIte, hPzero_hi (T - 2) (by dsimp [T]; omega), hPzero_hi (T - 1) (by dsimp [T]; omega)]
    rfl
  -- Extract exit state s_end and phase-matched exit path exitBs from diagCert_all_exits_ok!
  have hex_chk := diagCert_all_exits_ok (trace T) hT_lt
  unfold diagCheckExitOne at hex_chk
  rw [hT_p2] at hex_chk
  simp only [beq_self_eq_true, ↓reduceIte] at hex_chk
  cases hfind : diagExitTable.find? (fun e => e.1 == trace T) with
  | none => rw [hfind] at hex_chk; cases hex_chk
  | some val =>
    rcases val with ⟨id_e, s_end, ps⟩
    rw [hfind] at hex_chk
    simp only [Bool.and_eq_true] at hex_chk
    have hs_end_in : (diagCertMask (trace T)).testBit s_end = true := hex_chk.1
    let r_need : Nat := (4 - ((8 + T) % 4)) % 4
    have hr_lt : r_need < 4 := Nat.mod_lt _ (by omega)
    have hps_r := List.all_eq_true.mp hex_chk.2 r_need (List.mem_range.mpr hr_lt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hps_r
    let exitBs : List Nat := ps.getD r_need []
    have hexit_mod : exitBs.length % 4 = r_need := hps_r.1
    have hexit_run : diagRunZeroPath s_end exitBs = some 17 := hps_r.2
    -- Backward induction over i = T down to 0: extract midBs of length T from some s0 in mask(0) to s_end!
    have hback : ∀ (n : Nat) (s_tgt : Nat), (diagCertMask (trace n)).testBit s_tgt = true →
        ∃ (s0 : Nat) (mid : List Nat),
          (diagCertMask 0).testBit s0 = true ∧
          mid.length = n ∧
          (∀ j : Nat, j < n → mid.getD j 0 < 16) ∧
          (n ≥ 2 → s_tgt = ((mid.getD (n - 2) 0) <<< 4) ||| (mid.getD (n - 1) 0)) ∧
          (n = 1 → s_tgt = ((s0 &&& 15) <<< 4) ||| (mid.getD 0 0)) ∧
          (n = 0 → s_tgt = s0) ∧
          (∀ j : Nat, j < n →
            let bm1 := if j = 0 then s0 >>> 4 else if j = 1 then s0 &&& 15 else mid.getD (j - 2) 0
            let b0  := if j = 0 then s0 &&& 15 else mid.getD (j - 1) 0
            let b1  := mid.getD j 0
            let Pm1 := if j < 2 then 0 else P (j - 2)
            let P0  := if j < 1 then 0 else P (j - 1)
            let P1  := P j
            diagValidStepSwar Pm1 P0 P1 bm1 b0 b1 = true) := by
      intro n
      induction n with
      | zero =>
        intro s_tgt hs
        refine ⟨s_tgt, [], hs, rfl, fun _ h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ h => by omega⟩
      | succ k ih =>
        intro s_tgt hs
        have htr := htrace k
        have hst := diagCert_step_back (trace k) (P k) htr.1 (hPlt k)
        rcases hst.2.2 s_tgt hs with ⟨b0_w, hb0_lt, hprev_in, hvalid⟩
        have hs_lt256 := diagCert_state_lt256 (trace (k + 1)) (htrace (k + 1)).1 s_tgt hs
        let s_prev := (b0_w <<< 4) ||| (s_tgt >>> 4)
        rcases ih s_prev hprev_in with ⟨s0, mid, hs0_in, hlen, hlt, hge2, heq1, heq0, hsteps⟩
        have hsp_hi : s_prev >>> 4 = b0_w := by
          have hs_hi_lt : s_tgt >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
          apply Nat.eq_of_testBit_eq; intro j
          dsimp only [s_prev]; rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hhi : (s_tgt >>> 4).testBit (4 + j) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show s_tgt >>> 4 < 2 ^ 4 from hs_hi_lt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + j)))
          have hsub : 4 + j - 4 = j := by omega
          simp [hhi, hsub]
        have hsp_lo : s_prev &&& 15 = s_tgt >>> 4 := by
          have hs_hi_lt : s_tgt >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
          apply Nat.eq_of_testBit_eq; intro j
          dsimp only [s_prev]; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hj : j < 4
          · have h15 : (15 : Nat).testBit j = true := by
              have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> rfl
            have hnj : ¬ (4 ≤ j) := by omega
            simp [h15, hnj]
          · have h15 : (15 : Nat).testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
            have hhi : (s_tgt >>> 4).testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show s_tgt >>> 4 < 2 ^ 4 from hs_hi_lt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
            simp [h15, hhi]
        have hst_recomp : s_tgt = ((s_tgt >>> 4) <<< 4) ||| (s_tgt &&& 15) := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
          by_cases hj : j < 4
          · have h15 : (15 : Nat).testBit j = true := by
              have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> rfl
            have hnj : ¬ (4 ≤ j) := by omega
            simp [h15, hnj]
          · have h15 : (15 : Nat).testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
            have hge4 : 4 ≤ j := by omega
            rw [Nat.testBit_shiftRight]
            have hadd : 4 + (j - 4) = j := by omega
            simp [h15, hge4, hadd]
        have hgetD_append : ∀ (L : List Nat) (x i : Nat),
            (L ++ [x]).getD i 0 = if i < L.length then L.getD i 0 else if i = L.length then x else 0 := by
          intro L x i
          induction L generalizing i with
          | nil => cases i with | zero => rfl | succ m => rfl
          | cons hd tl ihL =>
            cases i with
            | zero => simp
            | succ m =>
              change (tl ++ [x]).getD m 0 = _
              rw [ihL m]
              simp only [List.length_cons]
              by_cases h1 : m < tl.length
              · have h2 : m + 1 < tl.length + 1 := by omega
                simp only [h1, h2, ↓reduceIte]; rfl
              · by_cases h2 : m = tl.length
                · have h3 : ¬ (m + 1 < tl.length + 1) := by omega
                  simp only [h1, h3, ↓reduceIte]; simp only [h2, ↓reduceIte]
                · have h3 : ¬ (m + 1 < tl.length + 1) := by omega
                  have h4 : m + 1 ≠ tl.length + 1 := by omega
                  simp only [h1, h3, ↓reduceIte]; simp only [h2, h4, ↓reduceIte]
        let b2 := s_tgt &&& 15
        have hb2_lt : b2 < 16 := by
          have h15 : (15 : Nat) = 2 ^ 4 - 1 := rfl
          dsimp [b2]; rw [h15, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
        refine ⟨s0, mid ++ [b2], hs0_in, by simp [hlen], ?_, ?_, ?_, fun h => by omega, ?_⟩
        · intro j hj
          rw [hgetD_append, hlen]
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte]; exact hlt j hjk
          · have hjeq : j = k := by omega
            simp only [hjk, ↓reduceIte]; simp only [hjeq, ↓reduceIte]; exact hb2_lt
        · intro hk2
          rw [hgetD_append, hgetD_append, hlen]
          have hs1 : k + 1 - 2 = k - 1 := by omega
          have hs2 : k + 1 - 1 = k := by omega
          rw [hs1, hs2]
          have h1 : k - 1 < k := by omega
          have h2 : ¬ (k < k) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hprev_last : mid.getD (k - 1) 0 = s_tgt >>> 4 := by
            by_cases hk1 : k = 1
            · have hsp1 := heq1 hk1
              rw [← hsp_lo, hsp1]
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hm0_lt := hlt 0 (by omega)
              by_cases hj : j < 4
              · have h15 : (15 : Nat).testBit j = true := by
                  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl <;> rfl
                have hnj : ¬ (4 ≤ j) := by omega
                simp [h15, hnj, hk1]
              · have h15 : (15 : Nat).testBit j = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
                have hmj : (mid.getD (k - 1) 0).testBit j = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD (k - 1) 0 < 2 ^ 4 by rw [hk1]; exact hm0_lt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
                rw [h15, hmj]; simp
            · have hsp2 := hge2 (by omega)
              rw [← hsp_lo, hsp2]
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hmlt := hlt (k - 1) (by omega)
              by_cases hj : j < 4
              · have h15 : (15 : Nat).testBit j = true := by
                  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl <;> rfl
                have hnj : ¬ (4 ≤ j) := by omega
                simp [h15, hnj]
              · have h15 : (15 : Nat).testBit j = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
                have hmj : (mid.getD (k - 1) 0).testBit j = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD (k - 1) 0 < 2 ^ 4 from hmlt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ j)))
                rw [h15, hmj]; simp
          rw [hprev_last]; exact hst_recomp
        · intro hk1
          have hk0 : k = 0 := by omega
          subst hk0
          have hsp0 := heq0 rfl
          have : mid = [] := List.eq_nil_of_length_eq_zero hlen
          subst this
          have hlo_eq : s0 &&& 15 = s_tgt >>> 4 := by rw [← hsp0]; exact hsp_lo
          rw [hlo_eq]; exact hst_recomp
        · intro j hj
          by_cases hjk : j < k
          · have hstj := hsteps j hjk
            dsimp only at hstj ⊢
            rw [hgetD_append, hgetD_append, hgetD_append, hlen]
            have h1 : j < k := hjk
            have h2 : j - 1 < k := by omega
            have h3 : j - 2 < k := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            exact hstj
          · have hjeq : j = k := by omega
            subst hjeq
            dsimp only
            rw [hgetD_append, hgetD_append, hgetD_append, hlen]
            have hp0_eq : diagCertP2 (trace j) >>> 3 = (if j < 2 then 0 else P (j - 2)) := by
              rw [htr.2]
              have hlt7 : (if j < 1 then 0 else P (j - 1)) < 8 := by split; omega; exact hPlt _
              apply Nat.eq_of_testBit_eq; intro q
              rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hq : (if j < 1 then 0 else P (j - 1)).testBit (3 + q) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (if j < 1 then 0 else P (j - 1)) < 2 ^ 3 from hlt7) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ 3 + q)))
              have hsub : 3 + q - 3 = q := by omega
              rw [hq, hsub]; simp
            have hp1_eq : diagCertP2 (trace j) &&& 7 = (if j < 1 then 0 else P (j - 1)) := by
              rw [htr.2]
              have hlt7 : (if j < 1 then 0 else P (j - 1)) < 8 := by split; omega; exact hPlt _
              apply Nat.eq_of_testBit_eq; intro q
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
              by_cases hq : q < 3
              · have h7 : (7 : Nat).testBit q = true := by
                  have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
                  rcases this with rfl | rfl | rfl <;> rfl
                have hnq : ¬ (3 ≤ q) := by omega
                simp [h7, hnq]
              · have h7 : (7 : Nat).testBit q = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ q)))
                have hpq : (if j < 1 then 0 else P (j - 1)).testBit q = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (if j < 1 then 0 else P (j - 1)) < 2 ^ 3 from hlt7) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ q)))
                rw [h7, hpq]; simp
            rw [hp0_eq, hp1_eq] at hvalid
            have hbm1 : (if j = 0 then s0 >>> 4 else if j = 1 then s0 &&& 15 else
                if j - 2 < j then mid.getD (j - 2) 0 else if j - 2 = j then b2 else 0) = b0_w := by
              by_cases hj0 : j = 0
              · subst hj0; simp [← heq0 rfl, hsp_hi]
              · by_cases hj1 : j = 1
                · subst hj1
                  have hsp1 := heq1 rfl
                  have h1_lt : (mid.getD 0 0) < 16 := hlt 0 (by omega)
                  have hhi1 : s_prev >>> 4 = s0 &&& 15 := by
                    rw [hsp1]; apply Nat.eq_of_testBit_eq; intro q
                    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
                    have hq : (mid.getD 0 0).testBit (4 + q) = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD 0 0 < 2 ^ 4 from h1_lt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + q)))
                    have hsub : 4 + q - 4 = q := by omega
                    rw [hq, hsub]; simp
                  simp [← hhi1, hsp_hi]
                · have hj2 : j ≥ 2 := by omega
                  have hsp2 := hge2 hj2
                  have hmlt := hlt (j - 1) (by omega)
                  have hhi2 : s_prev >>> 4 = mid.getD (j - 2) 0 := by
                    rw [hsp2]; apply Nat.eq_of_testBit_eq; intro q
                    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
                    have hq : (mid.getD (j - 1) 0).testBit (4 + q) = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD (j - 1) 0 < 2 ^ 4 from hmlt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + q)))
                    have hsub : 4 + q - 4 = q := by omega
                    rw [hq, hsub]; simp
                  have hlt2 : j - 2 < j := by omega
                  simp only [hj0, hj1, hlt2, ↓reduceIte]; rw [← hhi2, hsp_hi]
            have hb0 : (if j = 0 then s0 &&& 15 else
                if j - 1 < j then mid.getD (j - 1) 0 else if j - 1 = j then b2 else 0) = s_tgt >>> 4 := by
              by_cases hj0 : j = 0
              · subst hj0; simp [← heq0 rfl, hsp_lo]
              · have hlt1 : j - 1 < j := by omega
                simp only [hj0, hlt1, ↓reduceIte]
                by_cases hj1 : j = 1
                · subst hj1
                  have hsp1 := heq1 rfl
                  have hmlt := hlt 0 (by omega)
                  rw [← hsp_lo, hsp1]
                  apply Nat.eq_of_testBit_eq; intro q
                  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
                  by_cases hq : q < 4
                  · have h15 : (15 : Nat).testBit q = true := by
                      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
                      rcases this with rfl | rfl | rfl | rfl <;> rfl
                    have hnq : ¬ (4 ≤ q) := by omega
                    simp [h15, hnq]
                  · have h15 : (15 : Nat).testBit q = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
                    have hmq : (mid.getD 0 0).testBit q = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD 0 0 < 2 ^ 4 from hmlt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
                    rw [h15, hmq]; simp
                · have hsp2 := hge2 (by omega)
                  have hmlt := hlt (j - 1) (by omega)
                  rw [← hsp_lo, hsp2]
                  apply Nat.eq_of_testBit_eq; intro q
                  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
                  by_cases hq : q < 4
                  · have h15 : (15 : Nat).testBit q = true := by
                      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
                      rcases this with rfl | rfl | rfl | rfl <;> rfl
                    have hnq : ¬ (4 ≤ q) := by omega
                    simp [h15, hnq]
                  · have h15 : (15 : Nat).testBit q = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
                    have hmq : (mid.getD (j - 1) 0).testBit q = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mid.getD (j - 1) 0 < 2 ^ 4 from hmlt) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
                    rw [h15, hmq]; simp
            have hnj : ¬ (j < j) := by omega
            simp only [hbm1, hb0, hnj, ↓reduceIte]
            exact hvalid
    rcases hback T s_end hs_end_in with ⟨s0, midBs, hs0_in, hmid_len, hmid_lt, hmid_ge2, _, _, hmid_steps⟩
    -- Extract explicit 8-step leftPadBs from diagCert_leftPad_ok!
    have hs0_mem : s0 ∈ diagCertStates 0 := (diagCert_mask_iff_mem 0 (by omega) s0).mp hs0_in
    have hlp_chk := List.all_eq_true.mp diagCert_leftPad_ok s0 hs0_mem
    cases hlp_find : diagLeftPadPaths.find? (fun p => p.1 == s0) with
    | none => rw [hlp_find] at hlp_chk; cases hlp_chk
    | some lp =>
      rcases lp with ⟨_, lpBs⟩
      rw [hlp_find] at hlp_chk
      simp only [Bool.and_eq_true, beq_iff_eq] at hlp_chk
      rcases hlp_chk with ⟨hlp_len, hlp_run⟩
      rcases diagRunZeroPath_spec lpBs 17 s0 (by omega) hlp_run with ⟨hlp_lt, hlp_st, hlp_ge2, _, _⟩
      have hs_end_lt256 := diagCert_state_lt256 (trace T) hT_lt s_end hs_end_in
      rcases diagRunZeroPath_spec exitBs s_end 17 hs_end_lt256 hexit_run with ⟨hex_lt, hex_st, hex_ge2, hex_eq1, hex_eq0⟩
      -- Glue b_all := lpBs ++ midBs ++ exitBs!
      let b_all : List Nat := lpBs ++ midBs ++ exitBs
      have hget_app : ∀ (A B : List Nat) (i : Nat),
          (A ++ B).getD i 0 = if i < A.length then A.getD i 0 else B.getD (i - A.length) 0 := by
        intro A B i
        induction A generalizing i with
        | nil => simp
        | cons x xs ihA =>
          cases i with
          | zero => simp
          | succ m =>
            change (xs ++ B).getD m 0 = _
            rw [ihA m]
            simp only [List.length_cons]
            by_cases hm : m < xs.length
            · have hm1 : m + 1 < xs.length + 1 := by omega
              simp [hm, hm1]
            · have hm1 : ¬ (m + 1 < xs.length + 1) := by omega
              have hsub : m + 1 - (xs.length + 1) = m - xs.length := by omega
              simp [hm, hm1, hsub]
      have hall_len : b_all.length = 8 + T + exitBs.length := by
        dsimp only [b_all]; rw [List.length_append, List.length_append, hlp_len, hmid_len]
      have hget_3 : ∀ i : Nat,
          b_all.getD i 0 =
            if i < 8 then lpBs.getD i 0
            else if i < 8 + T then midBs.getD (i - 8) 0
            else exitBs.getD (i - (8 + T)) 0 := by
        intro i
        dsimp only [b_all]
        rw [hget_app (lpBs ++ midBs) exitBs i, List.length_append, hlp_len, hmid_len]
        by_cases h1 : i < 8 + T
        · simp only [h1, ↓reduceIte]
          rw [hget_app lpBs midBs i, hlp_len]
        · have h0 : ¬ (i < 8) := by omega
          simp [h0, h1]
      -- Extract boundary bits of s0 and s_end!
      have hs0_eq := hlp_ge2 (by omega)
      have hs0_hi : s0 >>> 4 = lpBs.getD 6 0 := by
        rw [hs0_eq, hlp_len]
        have hl7 := hlp_lt 7 (by omega)
        apply Nat.eq_of_testBit_eq; intro q
        rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hq : (lpBs.getD 7 0).testBit (4 + q) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lpBs.getD 7 0 < 2 ^ 4 from hl7) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + q)))
        have hsub : 4 + q - 4 = q := by omega
        rw [hq, hsub]; simp
      have hs0_lo : s0 &&& 15 = lpBs.getD 7 0 := by
        rw [hs0_eq, hlp_len]
        have hl7 := hlp_lt 7 (by omega)
        apply Nat.eq_of_testBit_eq; intro q
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hq : q < 4
        · have h15 : (15 : Nat).testBit q = true := by
            have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> rfl
          have hnq : ¬ (4 ≤ q) := by omega
          simp [h15, hnq]
        · have h15 : (15 : Nat).testBit q = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
          have hq7 : (lpBs.getD 7 0).testBit q = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lpBs.getD 7 0 < 2 ^ 4 from hl7) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
          rw [h15, hq7]; simp
      have hse_eq := hmid_ge2 (by dsimp [T]; omega)
      have hse_hi : s_end >>> 4 = midBs.getD (T - 2) 0 := by
        rw [hse_eq]
        have hml := hmid_lt (T - 1) (by dsimp [T]; omega)
        apply Nat.eq_of_testBit_eq; intro q
        rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hq : (midBs.getD (T - 1) 0).testBit (4 + q) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show midBs.getD (T - 1) 0 < 2 ^ 4 from hml) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + q)))
        have hsub : 4 + q - 4 = q := by omega
        rw [hq, hsub]; simp
      have hse_lo : s_end &&& 15 = midBs.getD (T - 1) 0 := by
        rw [hse_eq]
        have hml := hmid_lt (T - 1) (by dsimp [T]; omega)
        apply Nat.eq_of_testBit_eq; intro q
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hq : q < 4
        · have h15 : (15 : Nat).testBit q = true := by
            have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> rfl
          have hnq : ¬ (4 ≤ q) := by omega
          simp [h15, hnq]
        · have h15 : (15 : Nat).testBit q = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
          have hqm : (midBs.getD (T - 1) 0).testBit q = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show midBs.getD (T - 1) 0 < 2 ^ 4 from hml) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
          rw [h15, hqm]; simp
      -- Extract the last two entries of b_all (both equal to 1 since ending state is 17 = (1 <<< 4) ||| 1)!
      have hpair17 : ∀ a b : Nat, a < 16 → b < 16 → (17 : Nat) = (a <<< 4) ||| b → a = 1 ∧ b = 1 := by
        intro a b ha hb h17
        have ha_eq : a = 17 >>> 4 := by
          rw [h17]; apply Nat.eq_of_testBit_eq; intro q
          rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hqb : b.testBit (4 + q) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b < 2 ^ 4 from hb) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ 4 + q)))
          have hsub : 4 + q - 4 = q := by omega
          rw [hqb, hsub]; simp
        have hb_eq : b = 17 &&& 15 := by
          rw [h17]; apply Nat.eq_of_testBit_eq; intro q
          rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hq : q < 4
          · have h15 : (15 : Nat).testBit q = true := by
              have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> rfl
            have hnq : ¬ (4 ≤ q) := by omega
            simp [h15, hnq]
          · have h15 : (15 : Nat).testBit q = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
            have hqb : b.testBit q = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b < 2 ^ 4 from hb) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ q)))
            rw [h15, hqb]; simp
        exact ⟨ha_eq, hb_eq⟩
      have hlast2 : b_all.getD (b_all.length - 2) 0 = 1 ∧ b_all.getD (b_all.length - 1) 0 = 1 := by
        rw [hall_len, hget_3, hget_3]
        by_cases he0 : exitBs.length = 0
        · have h17 := hex_eq0 he0
          rw [hse_eq] at h17
          have hp := hpair17 _ _ (hmid_lt (T - 2) (by dsimp [T]; omega)) (hmid_lt (T - 1) (by dsimp [T]; omega)) h17
          have c1 : ¬ (8 + T + exitBs.length - 2 < 8) := by dsimp [T]; omega
          have c2 : 8 + T + exitBs.length - 2 < 8 + T := by omega
          have c3 : ¬ (8 + T + exitBs.length - 1 < 8) := by dsimp [T]; omega
          have c4 : 8 + T + exitBs.length - 1 < 8 + T := by omega
          have s1 : 8 + T + exitBs.length - 2 - 8 = T - 2 := by omega
          have s2 : 8 + T + exitBs.length - 1 - 8 = T - 1 := by omega
          simp only [c1, c2, c3, c4, s1, s2, ↓reduceIte]; exact hp
        · by_cases he1 : exitBs.length = 1
          · have h17 := hex_eq1 he1
            rw [hse_lo] at h17
            have hp := hpair17 _ _ (hmid_lt (T - 1) (by dsimp [T]; omega)) (hex_lt 0 (by omega)) h17
            have c1 : ¬ (8 + T + exitBs.length - 2 < 8) := by dsimp [T]; omega
            have c2 : 8 + T + exitBs.length - 2 < 8 + T := by omega
            have c3 : ¬ (8 + T + exitBs.length - 1 < 8) := by dsimp [T]; omega
            have c4 : ¬ (8 + T + exitBs.length - 1 < 8 + T) := by omega
            have s1 : 8 + T + exitBs.length - 2 - 8 = T - 1 := by omega
            have s2 : 8 + T + exitBs.length - 1 - (8 + T) = 0 := by omega
            simp only [c1, c2, c3, c4, s1, s2, ↓reduceIte]; exact hp
          · have h17 := hex_ge2 (by omega)
            have hp := hpair17 _ _ (hex_lt (exitBs.length - 2) (by omega)) (hex_lt (exitBs.length - 1) (by omega)) h17
            have c1 : ¬ (8 + T + exitBs.length - 2 < 8) := by dsimp [T]; omega
            have c2 : ¬ (8 + T + exitBs.length - 2 < 8 + T) := by omega
            have c3 : ¬ (8 + T + exitBs.length - 1 < 8) := by dsimp [T]; omega
            have c4 : ¬ (8 + T + exitBs.length - 1 < 8 + T) := by omega
            have s1 : 8 + T + exitBs.length - 2 - (8 + T) = exitBs.length - 2 := by omega
            have s2 : 8 + T + exitBs.length - 1 - (8 + T) = exitBs.length - 1 := by omega
            simp only [c1, c2, c3, c4, s1, s2, ↓reduceIte]; exact hp
      refine ⟨b_all, by rw [hall_len]; dsimp [T]; omega, by rw [hall_len]; dsimp [r_need] at hexit_mod; omega,
              ?_, hlast2.1, hlast2.2, ?_⟩
      · intro k hk
        rw [hget_3]
        split
        · exact hlp_lt k (by omega)
        · split
          · exact hmid_lt (k - 8) (by omega)
          · exact hex_lt (k - (8 + T)) (by rw [hall_len] at hk; omega)
      · intro k hk
        dsimp only
        by_cases hk8 : k < 8
        · have hp1 : (if k < 10 then 0 else P (k - 10)) = 0 := by simp [show k < 10 by omega]
          have hp2 : (if k < 9 then 0 else P (k - 9)) = 0 := by simp [show k < 9 by omega]
          have hp3 : (if k < 8 then 0 else P (k - 8)) = 0 := by simp [hk8]
          rw [hp1, hp2, hp3]
          have hst := hlp_st k (by omega)
          dsimp only at hst
          have h17_hi : (17 : Nat) >>> 4 = 1 := rfl
          have h17_lo : (17 : Nat) &&& 15 = 1 := rfl
          rw [h17_hi, h17_lo] at hst
          have g0 : b_all.getD k 0 = lpBs.getD k 0 := by rw [hget_3]; simp [hk8]
          have g1 : b_all.getD (k - 1) 0 = lpBs.getD (k - 1) 0 := by rw [hget_3]; simp [show k - 1 < 8 by omega]
          have g2 : b_all.getD (k - 2) 0 = lpBs.getD (k - 2) 0 := by rw [hget_3]; simp [show k - 2 < 8 by omega]
          rw [g0, g1, g2]; exact hst
        · by_cases hkT : k < 8 + T
          · let j := k - 8
            have hst := hmid_steps j (by omega)
            dsimp only at hst
            have hpm1 : (if k < 10 then 0 else P (k - 10)) = (if j < 2 then 0 else P (j - 2)) := by
              dsimp [j]; by_cases h : k < 10 <;> simp [h, show k - 8 < 2 ↔ k < 10 by omega, show k - 10 = k - 8 - 2 by omega]
            have hp0 : (if k < 9 then 0 else P (k - 9)) = (if j < 1 then 0 else P (j - 1)) := by
              dsimp [j]; by_cases h : k < 9 <;> simp [h, show k - 8 < 1 ↔ k < 9 by omega, show k - 9 = k - 8 - 1 by omega]
            have hp1 : (if k < 8 then 0 else P (k - 8)) = P j := by simp [hk8, j]
            have hbm1 : (if k = 0 then 1 else if k = 1 then 1 else b_all.getD (k - 2) 0) =
                (if j = 0 then s0 >>> 4 else if j = 1 then s0 &&& 15 else midBs.getD (j - 2) 0) := by
              have hk0 : k ≠ 0 := by omega
              have hk1 : k ≠ 1 := by omega
              simp only [hk0, hk1, ↓reduceIte]
              rw [hget_3]
              by_cases hj0 : j = 0
              · have hk_eq : k = 8 := by dsimp [j] at hj0; omega
                subst hk_eq; simp [hj0, hs0_hi]
              · by_cases hj1 : j = 1
                · have hk_eq : k = 9 := by dsimp [j] at hj1; omega
                  subst hk_eq; simp [hj1, hs0_lo]
                · have hge8 : ¬ (k - 2 < 8) := by dsimp [j] at hj0 hj1; omega
                  have hltT : k - 2 < 8 + T := by omega
                  have hsub : k - 2 - 8 = j - 2 := by dsimp [j]; omega
                  simp [hj0, hj1, hge8, hltT, hsub]
            have hb0 : (if k = 0 then 1 else b_all.getD (k - 1) 0) =
                (if j = 0 then s0 &&& 15 else midBs.getD (j - 1) 0) := by
              have hk0 : k ≠ 0 := by omega
              simp only [hk0, ↓reduceIte]
              rw [hget_3]
              by_cases hj0 : j = 0
              · have hk_eq : k = 8 := by dsimp [j] at hj0; omega
                subst hk_eq; simp [hj0, hs0_lo]
              · have hge8 : ¬ (k - 1 < 8) := by dsimp [j] at hj0; omega
                have hltT : k - 1 < 8 + T := by omega
                have hsub : k - 1 - 8 = j - 1 := by dsimp [j]; omega
                simp [hj0, hge8, hltT, hsub]
            have hb1 : b_all.getD k 0 = midBs.getD j 0 := by
              rw [hget_3]; simp [hk8, hkT, j]
            rw [hpm1, hp0, hp1, hbm1, hb0, hb1]; exact hst
          · let j := k - (8 + T)
            have hst := hex_st j (by rw [hall_len] at hk; dsimp [j]; omega)
            dsimp only at hst
            have hpm1 : (if k < 10 then 0 else P (k - 10)) = 0 := by
              split
              · rfl
              · exact hPzero_hi (k - 10) (by dsimp [T] at hkT; omega)
            have hp0 : (if k < 9 then 0 else P (k - 9)) = 0 := by
              split
              · rfl
              · exact hPzero_hi (k - 9) (by dsimp [T] at hkT; omega)
            have hp1 : (if k < 8 then 0 else P (k - 8)) = 0 := by
              split
              · rfl
              · exact hPzero_hi (k - 8) (by dsimp [T] at hkT; omega)
            have hbm1 : (if k = 0 then 1 else if k = 1 then 1 else b_all.getD (k - 2) 0) =
                (if j = 0 then s_end >>> 4 else if j = 1 then s_end &&& 15 else exitBs.getD (j - 2) 0) := by
              have hk0 : k ≠ 0 := by omega
              have hk1 : k ≠ 1 := by omega
              simp only [hk0, hk1, ↓reduceIte]
              rw [hget_3]
              by_cases hj0 : j = 0
              · have h1 : ¬ (k - 2 < 8) := by dsimp [j, T] at hj0 ⊢; omega
                have h2 : k - 2 < 8 + T := by dsimp [j] at hj0; omega
                have hsub : k - 2 - 8 = T - 2 := by dsimp [j] at hj0; omega
                simp [hj0, h1, h2, hsub, hse_hi]
              · by_cases hj1 : j = 1
                · have h1 : ¬ (k - 2 < 8) := by dsimp [j, T] at hj1 ⊢; omega
                  have h2 : k - 2 < 8 + T := by dsimp [j] at hj1; omega
                  have hsub : k - 2 - 8 = T - 1 := by dsimp [j] at hj1; omega
                  simp [hj1, h1, h2, hsub, hse_lo]
                · have h1 : ¬ (k - 2 < 8) := by dsimp [j, T] at hj0 hj1 ⊢; omega
                  have h2 : ¬ (k - 2 < 8 + T) := by dsimp [j] at hj0 hj1; omega
                  have hsub : k - 2 - (8 + T) = j - 2 := by dsimp [j]; omega
                  simp [hj0, hj1, h1, h2, hsub]
            have hb0 : (if k = 0 then 1 else b_all.getD (k - 1) 0) =
                (if j = 0 then s_end &&& 15 else exitBs.getD (j - 1) 0) := by
              have hk0 : k ≠ 0 := by omega
              simp only [hk0, ↓reduceIte]
              rw [hget_3]
              by_cases hj0 : j = 0
              · have h1 : ¬ (k - 1 < 8) := by dsimp [j, T] at hj0 ⊢; omega
                have h2 : k - 1 < 8 + T := by dsimp [j] at hj0; omega
                have hsub : k - 1 - 8 = T - 1 := by dsimp [j] at hj0; omega
                simp [hj0, h1, h2, hsub, hse_lo]
              · have h1 : ¬ (k - 1 < 8) := by dsimp [j, T] at hj0 ⊢; omega
                have h2 : ¬ (k - 1 < 8 + T) := by dsimp [j] at hj0; omega
                have hsub : k - 1 - (8 + T) = j - 1 := by dsimp [j]; omega
                simp [hj0, h1, h2, hsub]
            have hb1 : b_all.getD k 0 = exitBs.getD j 0 := by
              rw [hget_3]; simp [hk8, hkT, j]
            rw [hpm1, hp0, hp1, hbm1, hb0, hb1]; exact hst

/-! ### 第四部分：主定理 1 — 普适 `T = 1` 对角半平面有限支撑剥离定理 -/

/-- **主定理 1（无条件普适 `T = 1` 对角半平面有限支撑剥离定理）**：
    对**任意**有限支撑在半平面 `{x - y ≥ 0}` 中的格局 `S`（满足 `S (x, y) = true → x - y ≥ 0 ∧ 12 ≤ x ∧ x < 12 + W`），
    存在有限支撑外衬 `E`（支撑严格落在 `{-11 ≤ x - y ≤ -1}` 且有界盒内，故与 `{x - y ≥ 0}` 严格不相交），
    使得仅演化 **1 步**后整个下半平面 `{x - y ≤ 0}` 全部死亡！ -/
theorem universal_diagHalfPlane_T1_peel_shifted (S : Grid) (W : Nat)
    (hS : ∀ x y : Int, S (x, y) = true → 0 ≤ x - y ∧ 12 ≤ x ∧ x < 12 + (W : Int)) :
    ∃ (E : Grid) (uMin uMax : Int),
      (∀ x y : Int, E (x, y) = true → -11 ≤ x - y ∧ x - y ≤ -1 ∧ uMin ≤ x ∧ x ≤ uMax) ∧
      (∀ x y : Int, x - y ≤ 0 → step (overlayGrid S E) (x, y) = false) := by
  let P : Nat → Nat := fun i =>
    let u : Int := (i : Int) + 9
    (if S (u, u) then 1 else 0) +
    (if S (u, u - 1) then 2 else 0) +
    (if S (u, u - 2) then 4 else 0)
  have hPlt : ∀ i : Nat, P i < 8 := fun i => by dsimp only [P]; split <;> split <;> split <;> omega
  have hS0 : ∀ x y : Int, (x - y < 0 ∨ x < 12 ∨ x ≥ 12 + (W : Int)) → S (x, y) = false := by
    intro x y hout
    cases hv : S (x, y) with
    | false => rfl
    | true => exfalso; have := hS x y hv; omega
  have hPzero_lo : ∀ i : Nat, i < 3 → P i = 0 := by
    intro i hi; dsimp only [P]
    rw [hS0 _ _ (by omega), hS0 _ _ (by omega), hS0 _ _ (by omega)]; rfl
  have hPzero_hi : ∀ i : Nat, i ≥ W + 3 → P i = 0 := by
    intro i hi; dsimp only [P]
    rw [hS0 _ _ (by omega), hS0 _ _ (by omega), hS0 _ _ (by omega)]; rfl
  rcases diagCert_build_full_seq W P hPlt hPzero_lo hPzero_hi with
    ⟨b_all, hall_ge, hall_mod4, hall_lt, hlast_m2, hlast_m1, hall_steps⟩
  let M : Nat := b_all.length
  let uL : Int := -8
  let uR : Int := (M : Int) + 8
  let b_fn : Int → Nat := fun u =>
    if 1 ≤ u ∧ u ≤ (M : Int) then b_all.getD (u - 1).toNat 0
    else diagCyc u
  let E : Grid := diagExtGrid uL uR b_fn
  let G : Grid := overlayGrid S E
  have hE_supp : ∀ x y : Int, E (x, y) = true → -11 ≤ x - y ∧ x - y ≤ -1 ∧ uL - 2 ≤ x ∧ x ≤ uR + 1 := by
    intro x y hE
    unfold E diagExtGrid at hE
    dsimp only at hE
    split at hE
    · split at hE
      · omega
      · split at hE
        · omega
        · split at hE
          · omega
          · cases hE
    · split at hE
      · omega
      · split at hE
        · omega
        · cases hE
  have hE_neg : ∀ x y : Int, 0 ≤ x - y → E (x, y) = false := by
    intro x y hd
    cases hv : E (x, y) with
    | false => rfl
    | true => exfalso; have := hE_supp x y hv; omega
  have hS_pos : ∀ x y : Int, x - y < 0 → S (x, y) = false := fun x y hd => hS0 x y (Or.inl hd)
  -- Key column-value helper for u ∈ [uL + 3, uR - 3]!
  have hG_col : ∀ u : Int, uL + 3 ≤ u → u ≤ uR - 3 →
      ∀ j : Nat, j < 9 →
        let Pu := if 9 ≤ u ∧ u < 9 + (W : Int) + 5 then P (u - 9).toNat else 0
        G (u, u - ((j : Int) - 6)) = (diagCol9 Pu (b_fn u)).testBit j := by
    intro u hu1 hu2 j hj
    dsimp only
    rw [diagCol9_testBit _ _ j hj]
    have hdiff : u - (u - ((j : Int) - 6)) = (j : Int) - 6 := by omega
    by_cases hj2 : j < 2
    · simp only [hj2, ↓reduceIte]
      have hS_f : S (u, u - ((j : Int) - 6)) = false := hS_pos _ _ (by omega)
      have hE_t : E (u, u - ((j : Int) - 6)) = true := by
        unfold E diagExtGrid; dsimp only
        have hin : uL ≤ u ∧ u ≤ uR := by omega
        have hd56 : (u - (u - ((j : Int) - 6)) = -5 ∨ u - (u - ((j : Int) - 6)) = -6 ∨
                     u - (u - ((j : Int) - 6)) = -8) := by omega
        simp [hin, hd56]
      simp [G, overlayGrid, hS_f, hE_t]
    · by_cases hj6 : j < 6
      · simp only [hj2, hj6, ↓reduceIte]
        have hS_f : S (u, u - ((j : Int) - 6)) = false := hS_pos _ _ (by omega)
        have hE_v : E (u, u - ((j : Int) - 6)) = (b_fn u).testBit (j - 2) := by
          unfold E diagExtGrid; dsimp only
          have hin : uL ≤ u ∧ u ≤ uR := by omega
          have hn1 : ¬ (u - (u - ((j : Int) - 6)) = -5 ∨ u - (u - ((j : Int) - 6)) = -6 ∨
                        u - (u - ((j : Int) - 6)) = -8) := by omega
          have hn2 : ¬ (u - (u - ((j : Int) - 6)) = -7 ∨ u - (u - ((j : Int) - 6)) = -11) := by omega
          have hin4 : -4 ≤ u - (u - ((j : Int) - 6)) ∧ u - (u - ((j : Int) - 6)) ≤ -1 := by omega
          have hsub : (u - (u - ((j : Int) - 6)) + 4).toNat = j - 2 := by omega
          simp [hin, hn1, hn2, hin4, hsub]
        simp [G, overlayGrid, hS_f, hE_v]
      · simp only [hj2, hj6, ↓reduceIte]
        have hE_f : E (u, u - ((j : Int) - 6)) = false := hE_neg _ _ (by omega)
        simp only [G, overlayGrid, hE_f, Bool.or_false]
        by_cases huP : 9 ≤ u ∧ u < 9 + (W : Int) + 5
        · simp only [huP]
          have hiu : (((u - 9).toNat : Int) + 9) = u := by omega
          have hjc : j = 6 ∨ j = 7 ∨ j = 8 := by omega
          rcases hjc with rfl | rfl | rfl
          · have hsub : u - (((6 : Nat) : Int) - 6) = u := by omega
            rw [hsub]; dsimp only [P]; rw [hiu]
            cases S (u, u) <;> cases S (u, u - 1) <;> cases S (u, u - 2) <;> rfl
          · have hsub : u - (((7 : Nat) : Int) - 6) = u - 1 := by omega
            rw [hsub]; dsimp only [P]; rw [hiu]
            cases S (u, u) <;> cases S (u, u - 1) <;> cases S (u, u - 2) <;> rfl
          · have hsub : u - (((8 : Nat) : Int) - 6) = u - 2 := by omega
            rw [hsub]; dsimp only [P]; rw [hiu]
            cases S (u, u) <;> cases S (u, u - 1) <;> cases S (u, u - 2) <;> rfl
        · simp only [huP, ↓reduceIte, Nat.zero_testBit]
          exact hS0 _ _ (by omega)
  -- Check that b_fn agrees with diagCyc at u = 0 and u = M (seamless transition!)
  have hb_all_0 : b_fn 0 = 1 := by
    dsimp only [b_fn]; have h0 : ¬ (1 ≤ (0 : Int) ∧ (0 : Int) ≤ (M : Int)) := by omega
    simp only [h0, ↓reduceIte]; rfl
  have hb_all_m1 : b_fn (-1) = 1 := by
    dsimp only [b_fn]; have h0 : ¬ (1 ≤ (-1 : Int) ∧ (-1 : Int) ≤ (M : Int)) := by omega
    simp only [h0, ↓reduceIte]; rfl
  have hb_M : b_fn (M : Int) = 1 := by
    dsimp only [b_fn]
    have hm1 : 1 ≤ (M : Int) ∧ (M : Int) ≤ (M : Int) := by dsimp [M]; omega
    have hsub : ((M : Int) - 1).toNat = b_all.length - 1 := by dsimp [M]; omega
    simp only [hm1, hsub]; exact hlast_m1
  have hb_Mm1 : b_fn ((M : Int) - 1) = 1 := by
    dsimp only [b_fn]
    have hm1 : 1 ≤ (M : Int) - 1 ∧ (M : Int) - 1 ≤ (M : Int) := by dsimp [M]; omega
    have hsub : ((M : Int) - 1 - 1).toNat = b_all.length - 2 := by dsimp [M]; omega
    simp only [hm1, hsub]; exact hlast_m2
  have hb_cyc_M : diagCyc (M : Int) = 1 := by
    unfold diagCyc; have : ((M : Int) % 4 + 4) % 4 = 0 := by dsimp [M]; omega
    simp [this]
  have hb_cyc_Mm1 : diagCyc ((M : Int) - 1) = 1 := by
    unfold diagCyc; have : (((M : Int) - 1) % 4 + 4) % 4 = 3 := by dsimp [M]; omega
    simp [this]
  have hb_fn_cyc_hi : ∀ u : Int, (M : Int) - 1 ≤ u → b_fn u = diagCyc u := by
    intro u hu
    by_cases h1 : u = (M : Int) - 1
    · rw [h1, hb_Mm1, hb_cyc_Mm1]
    · by_cases h2 : u = (M : Int)
      · rw [h2, hb_M, hb_cyc_M]
      · dsimp only [b_fn]; have hnot : ¬ (1 ≤ u ∧ u ≤ (M : Int)) := by omega
        simp only [hnot, ↓reduceIte]
  have hb_fn_cyc_lo : ∀ u : Int, u ≤ 0 → b_fn u = diagCyc u := by
    intro u hu
    dsimp only [b_fn]
    have hnot : ¬ (1 ≤ u ∧ u ≤ (M : Int)) := by omega
    simp only [hnot, ↓reduceIte]
  refine ⟨E, uL - 2, uR + 1, hE_supp, fun x y hxy => ?_⟩
  let u : Int := x
  let d : Int := x - y
  have hpt : (x, y) = (u, u - d) := by ext <;> dsimp [u, d] <;> omega
  rw [hpt]
  -- Case 1: completely outside support box (u < uL - 3 or u > uR + 2 or d < -13)
  by_cases hout : u < uL - 3 ∨ u > uR + 2 ∨ d < -13
  · apply step_uniform_neighborhood G (u, u - d) false
    intro dx dy hx1 hx2 hy1 hy2
    simp only [G, overlayGrid, coordAdd]
    have hSf : S (u + dx, u - d + dy) = false := by
      apply hS0; dsimp [uL, uR, M] at hout ⊢; omega
    have hEf : E (u + dx, u - d + dy) = false := by
      cases hv : E (u + dx, u - d + dy) with
      | false => rfl
      | true => exfalso; have := hE_supp _ _ hv; dsimp [uL, uR, M] at hout this ⊢; omega
    simp [hSf, hEf]
  -- Case 1b: d = -13 (at most 1 neighbor (1, -1) reaches d = -11, so liveNeighbors ≤ 1 ⇒ dead!)
  · by_cases hd13 : d = -13
    · have hGoff : ∀ dx dy : Int, (u + dx) - (u - d + dy) < -11 → G (u + dx, u - d + dy) = false := by
        intro dx dy hlt
        have hSf : S (u + dx, u - d + dy) = false := hS_pos _ _ (by omega)
        have hEf : E (u + dx, u - d + dy) = false := by
          cases hv : E (u + dx, u - d + dy) with
          | false => rfl
          | true => exfalso; have := hE_supp _ _ hv; omega
        simp [G, overlayGrid, hSf, hEf]
      have hln : liveNeighbors G (u, u - d) ≤ 1 := by
        unfold liveNeighbors coordAdd; dsimp only
        rw [hGoff (-1) (-1) (by omega), hGoff (-1) 0 (by omega), hGoff (-1) 1 (by omega),
            hGoff 0 (-1) (by omega), hGoff 0 1 (by omega),
            hGoff 1 0 (by omega), hGoff 1 1 (by omega)]
        have hf0 : boolToNat false = 0 := rfl
        have hle1 : boolToNat (G (u + 1, u - d + -1)) ≤ 1 := by cases G (u + 1, u - d + -1) <;> decide
        simp only [hf0]; omega
      change lifeRule (G (u, u - d)) (liveNeighbors G (u, u - d)) = false
      cases G (u, u - d) with
      | false => unfold lifeRule; exact beq_eq_false_iff_ne.mpr (by omega)
      | true => unfold lifeRule; simp only [↓reduceIte, Bool.or_eq_false_iff]; exact ⟨beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)⟩
    -- Case 2: Left cap zone (u ∈ [uL - 3, uL + 3], d ∈ [-12, 0])
    · by_cases hlcap : u ≤ uL + 3
      · have hmatch : ∀ a b : Int, u - 1 ≤ a → a ≤ u + 1 → d - 2 ≤ b → b ≤ d + 2 →
            G (a, a - b) = diagLeftCapSample (a - uL) b := by
          intro a b ha1 ha2 hb1 hb2
          have hSf : S (a, a - b) = false := hS0 _ _ (by dsimp [uL] at ha2 hlcap ⊢; omega)
          simp only [G, overlayGrid, hSf, Bool.false_or]
          unfold E diagExtGrid diagLeftCapSample
          have hdiff : a - (a - b) = b := by omega
          rw [hdiff]
          have huR_ok : a ≤ uR := by dsimp [uL, uR, M] at ha2 hlcap ⊢; omega
          have hnR : ¬ (a = uR + 1 ∧ (b = -8 ∨ b = -6 ∨ b = -5 ∨ b = -1)) := by dsimp [uL, uR, M] at ha2 hlcap ⊢; omega
          have hmod2 : (a % 2 = 0) ↔ ((a - uL) % 2 = 0) := by dsimp [uL]; omega
          have hcyc : b_fn a = diagCyc (a - uL) := by
            rw [hb_fn_cyc_lo a (by dsimp [uL] at ha2 hlcap ⊢; omega)]
            exact diagCyc_eq_of_mod4 (by dsimp [uL]; omega)
          by_cases hge : uL ≤ a
          · have hge0 : 0 ≤ a - uL := by omega
            simp only [hge, huR_ok, and_self, hge0, ↓reduceIte, hmod2, hcyc]
          · have hge0 : ¬ (0 ≤ a - uL) := by omega
            have hl1 : a = uL - 2 ↔ a - uL = -2 := by omega
            have hl2 : a = uL - 1 ↔ a - uL = -1 := by omega
            simp only [hge, false_and, hge0, hl1, hl2, hnR, ↓reduceIte]
        have hlm1 : (u - 1) - uL = (u - uL) - 1 := by omega
        have hlp1 : (u + 1) - uL = (u - uL) + 1 := by omega
        rw [diagSampleStep_eq_step diagLeftCapSample (u' := u - uL)
          (hmatch u d (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlm1]; exact hmatch (u - 1) d (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlm1]; exact hmatch (u - 1) (d - 1) (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlm1]; exact hmatch (u - 1) (d - 2) (by omega) (by omega) (by omega) (by omega))
          (hmatch u (d + 1) (by omega) (by omega) (by omega) (by omega))
          (hmatch u (d - 1) (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlp1]; exact hmatch (u + 1) (d + 2) (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlp1]; exact hmatch (u + 1) (d + 1) (by omega) (by omega) (by omega) (by omega))
          (by rw [← hlp1]; exact hmatch (u + 1) d (by omega) (by omega) (by omega) (by omega))]
        have h1 := List.all_eq_true.mp diagLeftCap_check (u - uL + 3).toNat (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 (d + 12).toNat (List.mem_range.mpr (by omega))
        have he1 : (((u - uL + 3).toNat : Int) - 3) = u - uL := by omega
        have he2 : (((d + 12).toNat : Int) - 12) = d := by omega
        rw [he1, he2] at h2
        exact Bool.not_eq_true' _ |>.mp h2
      -- Case 3: Right cap zone (u ∈ [uR - 3, uR + 2], d ∈ [-12, 0])
      · by_cases hrcap : u ≥ uR - 3
        · have hmatch : ∀ a b : Int, u - 1 ≤ a → a ≤ u + 1 → d - 2 ≤ b → b ≤ d + 2 →
              G (a, a - b) = diagRightCapSample (a - uR) b := by
            intro a b ha1 ha2 hb1 hb2
            have hSf : S (a, a - b) = false := hS0 _ _ (by dsimp [uR, M] at ha1 hrcap hall_ge ⊢; omega)
            simp only [G, overlayGrid, hSf, Bool.false_or]
            unfold E diagExtGrid diagRightCapSample
            have hdiff : a - (a - b) = b := by omega
            rw [hdiff]
            have huL_ok : uL ≤ a := by dsimp [uL, uR, M] at ha1 hrcap ⊢; omega
            have hnL : ¬ ((a = uL - 2 ∧ (b = -10 ∨ b = -6)) ∨ (a = uL - 1 ∧ (b = -8 ∨ b = -6))) := by
              dsimp [uL, uR, M] at ha1 hrcap ⊢; omega
            have hmod2 : (a % 2 = 0) ↔ ((a - uR) % 2 = 0) := by dsimp [uR, M]; omega
            have hcyc : b_fn a = diagCyc (a - uR) := by
              rw [hb_fn_cyc_hi a (by dsimp [uR, M] at ha1 hrcap ⊢; omega)]
              exact diagCyc_eq_of_mod4 (by dsimp [uR, M]; omega)
            by_cases hle : a ≤ uR
            · have hle0 : a - uR ≤ 0 := by omega
              simp only [huL_ok, hle, and_self, hle0, ↓reduceIte, hmod2, hcyc]
            · have hle0 : ¬ (a - uR ≤ 0) := by omega
              have hr1 : a = uR + 1 ↔ a - uR = 1 := by omega
              simp only [huL_ok, hle, and_false, hle0, hnL, hr1, ↓reduceIte]
          have hrm1 : (u - 1) - uR = (u - uR) - 1 := by omega
          have hrp1 : (u + 1) - uR = (u - uR) + 1 := by omega
          rw [diagSampleStep_eq_step diagRightCapSample (u' := u - uR)
            (hmatch u d (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrm1]; exact hmatch (u - 1) d (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrm1]; exact hmatch (u - 1) (d - 1) (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrm1]; exact hmatch (u - 1) (d - 2) (by omega) (by omega) (by omega) (by omega))
            (hmatch u (d + 1) (by omega) (by omega) (by omega) (by omega))
            (hmatch u (d - 1) (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrp1]; exact hmatch (u + 1) (d + 2) (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrp1]; exact hmatch (u + 1) (d + 1) (by omega) (by omega) (by omega) (by omega))
            (by rw [← hrp1]; exact hmatch (u + 1) d (by omega) (by omega) (by omega) (by omega))]
          have h1 := List.all_eq_true.mp diagRightCap_check (u - uR + 3).toNat (List.mem_range.mpr (by omega))
          have h2 := List.all_eq_true.mp h1 (d + 12).toNat (List.mem_range.mpr (by omega))
          have he1 : (((u - uR + 3).toNat : Int) - 3) = u - uR := by omega
          have he2 : (((d + 12).toNat : Int) - 12) = d := by omega
          rw [he1, he2] at h2
          exact Bool.not_eq_true' _ |>.mp h2
        -- Case 4: Interior (u ∈ [uL + 4, uR - 4], d ∈ [-12, 0])
        · by_cases hbl : d ≤ -7
          -- Subcase 4a: Pure period-2 blanket (d ∈ [-12, -7])
          · let r2 : Int := ((u % 2) + 2) % 2
            have hmatch : ∀ a b : Int, u - 1 ≤ a → a ≤ u + 1 → d - 2 ≤ b → b ≤ d + 2 →
                G (a, a - b) = diagBlanketSample (r2 + (a - u)) b := by
              intro a b ha1 ha2 hb1 hb2
              have hSf : S (a, a - b) = false := hS_pos _ _ (by omega)
              simp only [G, overlayGrid, hSf, Bool.false_or]
              unfold E diagExtGrid diagBlanketSample
              have hdiff : a - (a - b) = b := by omega
              have hin : uL ≤ a ∧ a ≤ uR := by omega
              have hnot4 : ¬ (-4 ≤ b ∧ b ≤ -1) := by omega
              have hmod2 : (a % 2 = 0) ↔ ((r2 + (a - u)) % 2 = 0) := by dsimp [r2]; omega
              simp only [hdiff, hin, and_self, hnot4, hmod2, ↓reduceIte]
            have ha1 : r2 + (u - u) = r2 := by omega
            have ha2 : r2 + (u - 1 - u) = r2 - 1 := by omega
            have ha3 : r2 + (u + 1 - u) = r2 + 1 := by omega
            rw [diagSampleStep_eq_step diagBlanketSample (u' := r2)
              (by rw [← ha1]; exact hmatch u d (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha2]; exact hmatch (u - 1) d (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha2]; exact hmatch (u - 1) (d - 1) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha2]; exact hmatch (u - 1) (d - 2) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha1]; exact hmatch u (d + 1) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha1]; exact hmatch u (d - 1) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha3]; exact hmatch (u + 1) (d + 2) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha3]; exact hmatch (u + 1) (d + 1) (by omega) (by omega) (by omega) (by omega))
              (by rw [← ha3]; exact hmatch (u + 1) d (by omega) (by omega) (by omega) (by omega))]
            have h1 := List.all_eq_true.mp diagBlanket_check r2.toNat (List.mem_range.mpr (by dsimp [r2]; omega))
            have h2 := List.all_eq_true.mp h1 (d + 12).toNat (List.mem_range.mpr (by omega))
            have he1 : (r2.toNat : Int) = r2 := by dsimp [r2]; omega
            have he2 : (((d + 12).toNat : Int) - 12) = d := by omega
            rw [he1, he2] at h2
            exact Bool.not_eq_true' _ |>.mp h2
          -- Subcase 4b: Blanket core d ∈ {-6, -5} (≥ 4 live neighbors in {-6, -5} alone!)
          · by_cases h56 : d ≤ -5
            · have hG56 : ∀ a b : Int, u - 1 ≤ a → a ≤ u + 1 → (b = -5 ∨ b = -6) → G (a, a - b) = true := by
                intro a b ha1 ha2 hb
                have hEt : E (a, a - b) = true := by
                  unfold E diagExtGrid; dsimp only
                  have hin : uL ≤ a ∧ a ≤ uR := by omega
                  have hdiff : a - (a - b) = b := by omega
                  have h568 : b = -5 ∨ b = -6 ∨ b = -8 := by rcases hb with rfl | rfl <;> simp
                  rw [hdiff]; simp only [hin, and_self, h568, ↓reduceIte]
                simp [G, overlayGrid, hEt]
              have hge4 : liveNeighbors G (u, u - d) ≥ 4 := by
                unfold liveNeighbors coordAdd; dsimp only
                have hd56 : d = -5 ∨ d = -6 := by omega
                rcases hd56 with h5 | h6
                · rw [h5]
                  have t1 : G (u + -1, u - -5 + -1) = true := by
                    have heq : (u + -1, u - -5 + -1) = (u - 1, (u - 1) - (-5)) := by ext <;> omega
                    rw [heq]; exact hG56 (u - 1) (-5) (by omega) (by omega) (Or.inl rfl)
                  have t2 : G (u + -1, u - -5 + 0) = true := by
                    have heq : (u + -1, u - -5 + 0) = (u - 1, (u - 1) - (-6)) := by ext <;> omega
                    rw [heq]; exact hG56 (u - 1) (-6) (by omega) (by omega) (Or.inr rfl)
                  have t3 : G (u + 0, u - -5 + 1) = true := by
                    have heq : (u + 0, u - -5 + 1) = (u, u - (-6)) := by ext <;> omega
                    rw [heq]; exact hG56 u (-6) (by omega) (by omega) (Or.inr rfl)
                  have t4 : G (u + 1, u - -5 + 1) = true := by
                    have heq : (u + 1, u - -5 + 1) = (u + 1, (u + 1) - (-5)) := by ext <;> omega
                    rw [heq]; exact hG56 (u + 1) (-5) (by omega) (by omega) (Or.inl rfl)
                  rw [t1, t2, t3, t4]
                  have ht1 : boolToNat true = 1 := rfl
                  simp only [ht1]; omega
                · rw [h6]
                  have t1 : G (u + -1, u - -6 + -1) = true := by
                    have heq : (u + -1, u - -6 + -1) = (u - 1, (u - 1) - (-6)) := by ext <;> omega
                    rw [heq]; exact hG56 (u - 1) (-6) (by omega) (by omega) (Or.inr rfl)
                  have t2 : G (u + 0, u - -6 + -1) = true := by
                    have heq : (u + 0, u - -6 + -1) = (u, u - (-5)) := by ext <;> omega
                    rw [heq]; exact hG56 u (-5) (by omega) (by omega) (Or.inl rfl)
                  have t3 : G (u + 1, u - -6 + 0) = true := by
                    have heq : (u + 1, u - -6 + 0) = (u + 1, (u + 1) - (-5)) := by ext <;> omega
                    rw [heq]; exact hG56 (u + 1) (-5) (by omega) (by omega) (Or.inl rfl)
                  have t4 : G (u + 1, u - -6 + 1) = true := by
                    have heq : (u + 1, u - -6 + 1) = (u + 1, (u + 1) - (-6)) := by ext <;> omega
                    rw [heq]; exact hG56 (u + 1) (-6) (by omega) (by omega) (Or.inr rfl)
                  rw [t1, t2, t3, t4]
                  have ht1 : boolToNat true = 1 := rfl
                  simp only [ht1]; omega
              change lifeRule (G (u, u - d)) (liveNeighbors G (u, u - d)) = false
              cases G (u, u - d) with
              | false => unfold lifeRule; exact beq_eq_false_iff_ne.mpr (by omega)
              | true => unfold lifeRule; simp only [↓reduceIte, Bool.or_eq_false_iff]; exact ⟨beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)⟩
            -- Subcase 4c: Active control strip d ∈ [-4, 0] — certified by 152-node SWAR automaton!
            · have hd_bd : -4 ≤ d ∧ d ≤ 0 := by omega
              let Pof : Int → Nat := fun a => if 9 ≤ a ∧ a < 9 + (W : Int) + 5 then P (a - 9).toNat else 0
              have hstep_ok : diagValidStepSwar (Pof (u - 1)) (Pof u) (Pof (u + 1)) (b_fn (u - 1)) (b_fn u) (b_fn (u + 1)) = true := by
                by_cases hu_lo : u + 1 ≤ 0
                · have hp1 : Pof (u - 1) = 0 := by dsimp [Pof]; split; omega; rfl
                  have hp2 : Pof u = 0 := by dsimp [Pof]; split; omega; rfl
                  have hp3 : Pof (u + 1) = 0 := by dsimp [Pof]; split; omega; rfl
                  rw [hp1, hp2, hp3, hb_fn_cyc_lo (u - 1) (by omega), hb_fn_cyc_lo u (by omega), hb_fn_cyc_lo (u + 1) (by omega)]
                  exact diagCyc_step_ok u
                · by_cases hu_hi : u ≥ (M : Int)
                  · have hp1 : Pof (u - 1) = 0 := by
                      dsimp [Pof]; split
                      · exact hPzero_hi ((u - 1 - 9).toNat) (by dsimp [M] at hall_ge hu_hi; omega)
                      · rfl
                    have hp2 : Pof u = 0 := by
                      dsimp [Pof]; split
                      · exact hPzero_hi ((u - 9).toNat) (by dsimp [M] at hall_ge hu_hi; omega)
                      · rfl
                    have hp3 : Pof (u + 1) = 0 := by
                      dsimp [Pof]; split
                      · exact hPzero_hi ((u + 1 - 9).toNat) (by dsimp [M] at hall_ge hu_hi; omega)
                      · rfl
                    rw [hp1, hp2, hp3, hb_fn_cyc_hi (u - 1) (by omega), hb_fn_cyc_hi u (by omega), hb_fn_cyc_hi (u + 1) (by omega)]
                    exact diagCyc_step_ok u
                  · -- u + 1 ∈ [1, M]: corresponds to k = u.toNat ∈ [0, M - 1]!
                    let k : Nat := u.toNat
                    have hk_lt : k < b_all.length := by dsimp [k, M]; omega
                    have hk_eq : (k : Int) = u := by dsimp [k]; omega
                    have hst := hall_steps k hk_lt
                    dsimp only at hst
                    have hpm1 : Pof (u - 1) = (if k < 10 then 0 else P (k - 10)) := by
                      dsimp only [Pof]
                      by_cases h1 : k < 10
                      · have : ¬ (9 ≤ u - 1 ∧ u - 1 < 9 + (W : Int) + 5) := by omega
                        simp [h1, this]
                      · by_cases h2 : u - 1 < 9 + (W : Int) + 5
                        · have : 9 ≤ u - 1 ∧ u - 1 < 9 + (W : Int) + 5 := by omega
                          have hsub : (u - 1 - 9).toNat = k - 10 := by omega
                          simp [h1, this, hsub]
                        · simp only [h1, h2, and_false, ↓reduceIte]
                          symm; exact hPzero_hi (k - 10) (by omega)
                    have hp0 : Pof u = (if k < 9 then 0 else P (k - 9)) := by
                      dsimp only [Pof]
                      by_cases h1 : k < 9
                      · have : ¬ (9 ≤ u ∧ u < 9 + (W : Int) + 5) := by omega
                        simp [h1, this]
                      · by_cases h2 : u < 9 + (W : Int) + 5
                        · have : 9 ≤ u ∧ u < 9 + (W : Int) + 5 := by omega
                          have hsub : (u - 9).toNat = k - 9 := by omega
                          simp [h1, this, hsub]
                        · simp only [h1, h2, and_false, ↓reduceIte]
                          symm; exact hPzero_hi (k - 9) (by omega)
                    have hp1 : Pof (u + 1) = (if k < 8 then 0 else P (k - 8)) := by
                      dsimp only [Pof]
                      by_cases h1 : k < 8
                      · have : ¬ (9 ≤ u + 1 ∧ u + 1 < 9 + (W : Int) + 5) := by omega
                        simp [h1, this]
                      · by_cases h2 : u + 1 < 9 + (W : Int) + 5
                        · have : 9 ≤ u + 1 ∧ u + 1 < 9 + (W : Int) + 5 := by omega
                          have hsub : (u + 1 - 9).toNat = k - 8 := by omega
                          simp [h1, this, hsub]
                        · simp only [h1, h2, and_false, ↓reduceIte]
                          symm; exact hPzero_hi (k - 8) (by omega)
                    have hbm1 : b_fn (u - 1) = (if k = 0 then 1 else if k = 1 then 1 else b_all.getD (k - 2) 0) := by
                      by_cases hk0 : k = 0
                      · have hu0 : u = 0 := by omega
                        rw [hu0]; simp only [hk0, ↓reduceIte]; exact hb_all_m1
                      · by_cases hk1 : k = 1
                        · have hu1 : u = 1 := by omega
                          rw [hu1]; simp only [hk1, ↓reduceIte]; exact hb_all_0
                        · have hin : 1 ≤ u - 1 ∧ u - 1 ≤ (M : Int) := by dsimp [M]; omega
                          have hsub : (u - 1 - 1).toNat = k - 2 := by omega
                          dsimp only [b_fn]; simp only [hk0, hk1, hin, and_self, ↓reduceIte, hsub]
                    have hb0 : b_fn u = (if k = 0 then 1 else b_all.getD (k - 1) 0) := by
                      by_cases hk0 : k = 0
                      · have hu0 : u = 0 := by omega
                        rw [hu0]; simp only [hk0, ↓reduceIte]; exact hb_all_0
                      · have hin : 1 ≤ u ∧ u ≤ (M : Int) := by dsimp [M]; omega
                        have hsub : (u - 1).toNat = k - 1 := by omega
                        dsimp only [b_fn]; simp only [hk0, hin, and_self, ↓reduceIte, hsub]
                    have hb1 : b_fn (u + 1) = b_all.getD k 0 := by
                      have hin : 1 ≤ u + 1 ∧ u + 1 ≤ (M : Int) := by dsimp [M]; omega
                      have hsub : (u + 1 - 1).toNat = k := by omega
                      dsimp only [b_fn]; simp only [hin, and_self, ↓reduceIte, hsub]
                    rw [hpm1, hp0, hp1, hbm1, hb0, hb1]; exact hst
              exact diagValidStepSwar_sound hstep_ok
                (hG_col (u - 1) (by omega) (by omega))
                (hG_col u (by omega) (by omega))
                (hG_col (u + 1) (by omega) (by omega))
                d hd_bd.1 hd_bd.2

/-- 一般坐标形式的主定理 1（无 `x ≥ 12` 限制）：任意有限支撑在 `{x - y ≥ 0}` 的格局皆可在 1 步内剥去整条对角线 `x - y = 0`。 -/
theorem universal_diagHalfPlane_T1_peel (S : Grid) (R : Nat)
    (hS : ∀ x y : Int, S (x, y) = true → 0 ≤ x - y ∧ -(R : Int) ≤ x ∧ x ≤ (R : Int)) :
    ∃ (E : Grid) (RE : Nat),
      (∀ x y : Int, E (x, y) = true → -11 ≤ x - y ∧ x - y ≤ -1 ∧ InBox RE (x, y)) ∧
      (∀ x y : Int, x - y ≤ 0 → step (overlayGrid S E) (x, y) = false) := by
  let shift : Int := (R : Int) + 12
  let S' : Grid := translate (-shift, -shift) S
  have hS' : ∀ x y : Int, S' (x, y) = true → 0 ≤ x - y ∧ 12 ≤ x ∧ x < 12 + ((2 * R + 1 : Nat) : Int) := by
    intro x y h
    have hs := hS (x + -shift) (y + -shift) h
    dsimp [shift] at hs ⊢; omega
  rcases universal_diagHalfPlane_T1_peel_shifted S' (2 * R + 1) hS' with ⟨E', uMin, uMax, hE's, hE'kill⟩
  let E : Grid := translate (shift, shift) E'
  let RE : Nat := uMin.natAbs + uMax.natAbs + shift.natAbs + 20
  refine ⟨E, RE, ?_, ?_⟩
  · intro x y hE
    have hs := hE's (x + shift) (y + shift) hE
    refine ⟨by omega, by omega, ?_⟩
    dsimp [InBox, RE]; omega
  · intro x y hxy
    have htr : overlayGrid S E = translate (shift, shift) (overlayGrid S' E') := by
      funext ⟨a, b⟩
      dsimp only [overlayGrid, S', E, translate, coordAdd]
      have e1 : (a + shift + -shift, b + shift + -shift) = (a, b) := by ext <;> omega
      rw [e1]
    rw [htr]
    have hs1 := evolve_translate (shift, shift) (overlayGrid S' E') 1
    change evolve (translate (shift, shift) (overlayGrid S' E')) 1 (x, y) = false
    rw [hs1]
    exact hE'kill (x + shift) (y + shift) (by omega)

/-! ### 第五部分：单对角线自动蒸发定理（`Diag-1 → ∅`） -/

/-- **主定理 2（有限单对角线零外衬自动蒸发定理）**：
    任何支撑落在单条 45° 对角线有限段 `{x - y = c ∧ a ≤ x ∧ x ≤ a + n}` 上的格局 `g`，
    无需任何外部格局，在至多 `n + 1` 步内必全灭为空平面！ -/
theorem diag1_finite_evaporates :
    ∀ (n : Nat) (g : Grid) (c a : Int),
      (∀ x y : Int, g (x, y) = true → x - y = c ∧ a ≤ x ∧ x < a + (n : Int)) →
      ∀ p : Coord, evolve g n p = false := by
  intro n
  induction n with
  | zero =>
    intro g c a hsupp ⟨x, y⟩
    cases hv : g (x, y) with
    | false => exact hv
    | true => exfalso; have := hsupp x y hv; omega
  | succ k ih =>
    intro g c a hsupp p
    have hstep_supp : ∀ x y : Int, step g (x, y) = true → x - y = c ∧ a + 1 ≤ x ∧ x < (a + 1) + (k : Int) := by
      intro x y hlive
      have hg_f : ∀ px py : Int, (px - py ≠ c ∨ px < a ∨ px ≥ a + ((k + 1 : Nat) : Int)) → g (px, py) = false := by
        intro px py hout
        cases hv : g (px, py) with
        | false => rfl
        | true => exfalso; have := hsupp px py hv; omega
      have hle1 : ∀ b : Bool, boolToNat b ≤ 1 := fun b => by cases b <;> decide
      have hf0 : boolToNat false = 0 := rfl
      by_cases hdiag : x - y = c
      · -- On the diagonal: check a + 1 ≤ x < a + k + 1
        refine ⟨hdiag, ?_, ?_⟩
        · apply Classical.byContradiction; intro hlt
          -- Either x < a (dead, at most 1 live nbr (a, a-c) at (x+1,y+1)), or x = a (at most 1 live nbr (a+1, a+1-c))!
          have hln : liveNeighbors g (x, y) ≤ 1 := by
            unfold liveNeighbors coordAdd; dsimp only
            rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 0) (by omega),
                hg_f (x + -1) (y + 1) (by omega), hg_f (x + 0) (y + -1) (by omega),
                hg_f (x + 0) (y + 1) (by omega), hg_f (x + 1) (y + -1) (by omega),
                hg_f (x + 1) (y + 0) (by omega)]
            have := hle1 (g (x + 1, y + 1)); simp only [hf0]; omega
          unfold step at hlive
          cases hv : g (x, y) with
          | false => rw [hv] at hlive; unfold lifeRule at hlive; have := beq_iff_eq.mp hlive; omega
          | true => rw [hv] at hlive; unfold lifeRule at hlive; rcases Bool.or_eq_true _ _ |>.mp hlive with h | h <;> (have := beq_iff_eq.mp h; omega)
        · apply Classical.byContradiction; intro hge
          -- Either x ≥ a + k + 1 (dead, at most 1 live nbr at (x-1, y-1))
          have hln : liveNeighbors g (x, y) ≤ 1 := by
            unfold liveNeighbors coordAdd; dsimp only
            rw [hg_f (x + -1) (y + 0) (by omega), hg_f (x + -1) (y + 1) (by omega),
                hg_f (x + 0) (y + -1) (by omega), hg_f (x + 0) (y + 1) (by omega),
                hg_f (x + 1) (y + -1) (by omega), hg_f (x + 1) (y + 0) (by omega),
                hg_f (x + 1) (y + 1) (by omega)]
            have := hle1 (g (x + -1, y + -1)); simp only [hf0]; omega
          unfold step at hlive
          cases hv : g (x, y) with
          | false => rw [hv] at hlive; unfold lifeRule at hlive; have := beq_iff_eq.mp hlive; omega
          | true => rw [hv] at hlive; unfold lifeRule at hlive; rcases Bool.or_eq_true _ _ |>.mp hlive with h | h <;> (have := beq_iff_eq.mp h; omega)
      · -- Off the diagonal: dead cell with at most 2 neighbors on x - y = c!
        exfalso
        have hself : g (x, y) = false := hg_f x y (Or.inl hdiag)
        have hln : liveNeighbors g (x, y) ≤ 2 := by
          unfold liveNeighbors coordAdd; dsimp only
          by_cases h1 : x - y = c + 1
          · rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 1) (by omega),
                hg_f (x + 0) (y + -1) (by omega), hg_f (x + 1) (y + -1) (by omega),
                hg_f (x + 1) (y + 0) (by omega), hg_f (x + 1) (y + 1) (by omega)]
            have := hle1 (g (x + -1, y + 0)); have := hle1 (g (x + 0, y + 1))
            simp only [hf0]; omega
          · by_cases h2 : x - y = c - 1
            · rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 0) (by omega),
                  hg_f (x + -1) (y + 1) (by omega), hg_f (x + 0) (y + 1) (by omega),
                  hg_f (x + 1) (y + -1) (by omega), hg_f (x + 1) (y + 1) (by omega)]
              have := hle1 (g (x + 0, y + -1)); have := hle1 (g (x + 1, y + 0))
              simp only [hf0]; omega
            · by_cases h3 : x - y = c + 2
              · rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 0) (by omega),
                    hg_f (x + 0) (y + -1) (by omega), hg_f (x + 0) (y + 1) (by omega),
                    hg_f (x + 1) (y + -1) (by omega), hg_f (x + 1) (y + 0) (by omega),
                    hg_f (x + 1) (y + 1) (by omega)]
                have := hle1 (g (x + -1, y + 1)); simp only [hf0]; omega
              · by_cases h4 : x - y = c - 2
                · rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 0) (by omega),
                      hg_f (x + -1) (y + 1) (by omega), hg_f (x + 0) (y + -1) (by omega),
                      hg_f (x + 0) (y + 1) (by omega), hg_f (x + 1) (y + 0) (by omega),
                      hg_f (x + 1) (y + 1) (by omega)]
                  have := hle1 (g (x + 1, y + -1)); simp only [hf0]; omega
                · rw [hg_f (x + -1) (y + -1) (by omega), hg_f (x + -1) (y + 0) (by omega),
                      hg_f (x + -1) (y + 1) (by omega), hg_f (x + 0) (y + -1) (by omega),
                      hg_f (x + 0) (y + 1) (by omega), hg_f (x + 1) (y + -1) (by omega),
                      hg_f (x + 1) (y + 0) (by omega), hg_f (x + 1) (y + 1) (by omega)]
                  decide
        unfold step at hlive; rw [hself] at hlive; unfold lifeRule at hlive
        have heq3 : liveNeighbors g (x, y) = 3 := beq_iff_eq.mp hlive
        omega
    have hsplit : k + 1 = 1 + k := by omega
    rw [hsplit, evolve_add]
    exact ih (step g) c (a + 1) hstep_supp p

/-! ### 第六部分：主定理 3 — `Diag-3` 双族普适有限支撑湮灭与全部 8 项推论 -/

/-- `D₄` 对合变换 `σ(x, y) = (y + 1, x - 1)`，将 `{0 ≤ x - y ≤ 2}` 映到自身，且把 `d ↦ 2 - d`。 -/
private def diagSigma (p : Coord) : Coord := (p.2 + 1, p.1 - 1)

private theorem diagSigma_invol (p : Coord) : diagSigma (diagSigma p) = p := by
  rcases p with ⟨x, y⟩; unfold diagSigma; ext <;> omega

private theorem step_diagSigma (g : Grid) (p : Coord) :
    step (fun q => g (diagSigma q)) p = step g (diagSigma p) := by
  have h1 : (fun q => g (diagSigma q)) = fun q => translate (1, -1) g (D4.flipDiag.apply q) := by
    funext ⟨x, y⟩; unfold diagSigma translate D4.apply coordAdd; congr 1
  rw [h1]
  have heq := evolve_d4_equivariant D4.flipDiag (translate (1, -1) g) 1 p
  change evolve (fun q => translate (1, -1) g (D4.flipDiag.apply q)) 1 p = step g (diagSigma p)
  rw [heq]
  have htr := evolve_translate (1, -1) g 1
  change evolve (translate (1, -1) g) 1 (D4.flipDiag.apply p) = step g (diagSigma p)
  rw [htr]
  rcases p with ⟨x, y⟩
  change step g (coordAdd (D4.flipDiag.apply (x, y)) (1, -1)) = step g (diagSigma (x, y))
  congr 1

/-- **主定理 3A（45° 主对角线宽 ≤ 3 普适有限支撑湮灭定理）**：
    对**任何**落在宽 ≤ 3 的 45° 主对角带 `d₀ ≤ x - y ≤ d₀ + 2` 中的有限种子 `seed`，
    存在有限支撑外衬使组合格局 `c₀` 匹配 `seed` 并在有限步 `T₀` 内将整个 `ℤ²` 完全清零！ -/
theorem universal_diagMinus3_finiteSupport_annihilable (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false) := by
  rcases hdiag with ⟨d₀, hd₀⟩
  rcases exists_box_bound seed.domain with ⟨Rs, hRs⟩
  -- Define clean seed grid S0 shifted by (-d₀, 0) so S0 ⊆ {0 ≤ x - y ≤ 2}!
  let S0 : Grid := fun p =>
    if (p.1 + d₀, p.2) ∈ seed.domain then seed.state (p.1 + d₀, p.2) else false
  let R0 : Nat := Rs + d₀.natAbs + 4
  have hS0 : ∀ x y : Int, S0 (x, y) = true → 0 ≤ x - y ∧ x - y ≤ 2 ∧ -(R0 : Int) ≤ x ∧ x ≤ (R0 : Int) := by
    intro x y h
    dsimp only [S0] at h
    split at h
    · rename_i hmem
      have hd := hd₀ (x + d₀, y) hmem
      have hb := hRs (x + d₀, y) hmem
      rcases hb with ⟨a1, a2, _, _⟩
      dsimp only [R0]; omega
    · cases h
  -- Bottom peeler E_bot ⊆ {-11 ≤ x - y ≤ -1}
  rcases universal_diagHalfPlane_T1_peel S0 R0 (fun x y h =>
      let t := hS0 x y h; ⟨t.1, t.2.2.1, t.2.2.2⟩) with ⟨E_bot, Rb, hEb_s, hEb_kill⟩
  -- Top peeler via exact D₄ involution σ(x, y) = (y + 1, x - 1)!
  let S0_rev : Grid := fun q => S0 (diagSigma q)
  let R0_rev : Nat := R0 + 6
  have hS0_rev : ∀ x y : Int, S0_rev (x, y) = true → 0 ≤ x - y ∧ -(R0_rev : Int) ≤ x ∧ x ≤ (R0_rev : Int) := by
    intro x y h
    have t := hS0 (y + 1) (x - 1) h
    dsimp only [R0_rev]; omega
  rcases universal_diagHalfPlane_T1_peel S0_rev R0_rev hS0_rev with ⟨E_top_raw, Rt, hEt_s, hEt_kill⟩
  let E_top : Grid := fun q => E_top_raw (diagSigma q)
  have hEt_supp : ∀ x y : Int, E_top (x, y) = true → 3 ≤ x - y ∧ x - y ≤ 13 ∧ InBox (Rt + 2) (x, y) := by
    intro x y h
    have hs := hEt_s (y + 1) (x - 1) h
    rcases hs with ⟨h1, h2, ⟨b1, b2, b3, b4⟩⟩
    refine ⟨by omega, by omega, ?_⟩
    dsimp [InBox]; omega
  -- Combined shifted grid G0 := S0 ∪ E_bot ∪ E_top!
  let G0 : Grid := overlayGrid (overlayGrid S0 E_bot) E_top
  let Rg : Nat := R0 + Rb + Rt + 20
  have hG0_supp : ∀ p : Coord, ¬ InBox Rg p → G0 p = false := by
    intro ⟨x, y⟩ hout
    cases hv : G0 (x, y) with
    | false => rfl
    | true =>
      exfalso; apply hout
      simp only [G0, overlayGrid, Bool.or_eq_true] at hv
      rcases hv with (h1 | h2) | h3
      · have t := hS0 x y h1; dsimp [InBox, Rg]; omega
      · have t := hEb_s x y h2; rcases t.2.2 with ⟨a1, a2, a3, a4⟩; dsimp [InBox, Rg]; omega
      · have t := hEt_supp x y h3; rcases t.2.2 with ⟨a1, a2, a3, a4⟩; dsimp [InBox, Rg]; omega
  -- At t = 1, step G0 is supported STRICTLY on the single finite diagonal {x - y = 1 ∧ |x| ≤ Rg + 1}!
  have hG0_step1 : ∀ x y : Int, step G0 (x, y) = true → x - y = 1 ∧ -(Rg + 1 : Int) ≤ x ∧ x < -(Rg + 1 : Int) + ((2 * Rg + 3 : Nat) : Int) := by
    intro x y hlive
    -- First, x ∈ [-(Rg + 1), Rg + 1] since G0 is supported in InBox Rg!
    have hx_bd : -(Rg + 1 : Int) ≤ x ∧ x ≤ (Rg + 1 : Int) := by
      apply Classical.byContradiction; intro hout
      have hf : step G0 (x, y) = false := by
        apply step_uniform_neighborhood G0 (x, y) false
        intro dx dy a1 a2 a3 a4
        apply hG0_supp; intro hin; rcases hin with ⟨b1, b2, _, _⟩
        dsimp [coordAdd] at b1 b2; omega
      rw [hf] at hlive; cases hlive
    -- Second, x - y ≤ 0 dies via E_bot (E_top ⊆ {d ≥ 3} is invisible to {d ≤ 0}!)
    have hgt0 : x - y > 0 := by
      apply Classical.byContradiction; intro hle0
      have hloc : ∀ δ : Coord, InBox 1 δ → G0 (coordAdd (x, y) δ) = overlayGrid S0 E_bot (coordAdd (x, y) δ) := by
        intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
        have hEt_f : E_top (x + dx, y + dy) = false := by
          cases hv : E_top (x + dx, y + dy) with
          | false => rfl
          | true => exfalso; have := hEt_supp _ _ hv; omega
        simp [G0, overlayGrid, coordAdd, hEt_f]
      rw [step_local_agree hloc, hEb_kill x y (by omega)] at hlive; cases hlive
    -- Third, x - y ≥ 2 dies via E_top (E_bot ⊆ {d ≤ -1} is invisible to {d ≥ 2}!)
    have hlt2 : x - y < 2 := by
      apply Classical.byContradiction; intro hge2
      have hloc : ∀ δ : Coord, InBox 1 δ → G0 (coordAdd (x, y) δ) = overlayGrid S0 E_top (coordAdd (x, y) δ) := by
        intro ⟨dx, dy⟩ ⟨a1, a2, a3, a4⟩
        have hEb_f : E_bot (x + dx, y + dy) = false := by
          cases hv : E_bot (x + dx, y + dy) with
          | false => rfl
          | true => exfalso; have := hEb_s _ _ hv; omega
        simp [G0, overlayGrid, coordAdd, hEb_f]
      rw [step_local_agree hloc] at hlive
      have hrev_eq : overlayGrid S0 E_top = fun q => overlayGrid S0_rev E_top_raw (diagSigma q) := by
        funext q; unfold overlayGrid S0_rev E_top; rw [diagSigma_invol]
      rw [hrev_eq, step_diagSigma] at hlive
      dsimp only [diagSigma] at hlive
      rw [hEt_kill (y + 1) (x - 1) (by omega)] at hlive; cases hlive
    exact ⟨by omega, hx_bd.1, by omega⟩
  -- Now apply diag1_finite_evaporates: evolve G0 (1 + (2 * Rg + 3)) = empty!
  let T₀ : Nat := 1 + (2 * Rg + 3)
  have hG0_dead : ∀ p : Coord, evolve G0 T₀ p = false := by
    intro p
    change evolve G0 (1 + (2 * Rg + 3)) p = false
    rw [evolve_add]
    exact diag1_finite_evaporates (2 * Rg + 3) (step G0) 1 (-(Rg + 1 : Int)) hG0_step1 p
  -- Translate back by (-d₀, 0) to match the original seed!
  let c₀ : Grid := translate (-d₀, 0) G0
  let R : Nat := Rg + d₀.natAbs + 2
  refine ⟨c₀, R, T₀, ?_, ?_, ?_⟩
  · intro ⟨px, py⟩ hmem
    unfold c₀ translate coordAdd
    have hd := hd₀ (px, py) hmem
    have hEb_f : E_bot (px + -d₀, py + 0) = false := by
      cases hv : E_bot (px + -d₀, py + 0) with
      | false => rfl
      | true => exfalso; have := hEb_s _ _ hv; omega
    have hEt_f : E_top (px + -d₀, py + 0) = false := by
      cases hv : E_top (px + -d₀, py + 0) with
      | false => rfl
      | true => exfalso; have := hEt_supp _ _ hv; omega
    simp only [G0, overlayGrid, hEb_f, hEt_f, Bool.or_false]
    dsimp only [S0]
    have heq : (px + -d₀ + d₀, py + 0) = (px, py) := by ext <;> omega
    rw [heq]; simp [hmem]
  · intro ⟨px, py⟩ hout
    apply hG0_supp
    intro hin; apply hout
    rcases hin with ⟨a1, a2, a3, a4⟩
    dsimp [coordAdd] at a1 a2 a3 a4
    dsimp [InBox, R]; omega
  · intro p
    unfold c₀
    rw [evolve_translate]
    exact hG0_dead _

/-- **主定理 3B（45° 反对角线宽 ≤ 3 普适有限支撑湮灭定理）**：
    通过 `D₄.rot270`（`(x, y) ↦ (y, -x)`，满足 `x' - y' = y + x = x + y`）立即规约到主定理 3A！ -/
theorem universal_diagPlus3_finiteSupport_annihilable (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false) := by
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, d₀ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ d₀ + 2 := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨⟨px, py⟩, hp, rfl⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]; omega
  rcases universal_diagMinus3_finiteSupport_annihilable rotSeed hrot with ⟨c, R, T₀, hc, hsupp, hdead⟩
  let c₀ : Grid := fun p => c (D4.rot270.apply p)
  refine ⟨c₀, R, T₀, ?_, ?_, ?_⟩
  · intro p hp
    have hmem : D4.rot270.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot270.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot90.apply (D4.rot270.apply p) = p := D4.apply_inv_left D4.rot270 p
    rw [hinv] at h
    exact h
  · intro ⟨px, py⟩ hout
    apply hsupp (D4.rot270.apply (px, py))
    intro hin; apply hout
    rcases hin with ⟨a1, a2, a3, a4⟩
    dsimp [D4.apply] at a1 a2 a3 a4
    dsimp [InBox]; omega
  · intro p
    have heq := evolve_d4_equivariant D4.rot270 c T₀ p
    rw [heq]; exact hdead _

/-- 推论 1–8：`Diag-3` 双族（`x - y` 与 `x + y`）的全部普适可重燃、非超稳定、无永久死核、非黑洞定理！ -/
theorem diagMinus3_reignitable (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    IsReignitable seed :=
  finiteSupport_annihilation_reignitable seed (universal_diagMinus3_finiteSupport_annihilable seed hdiag)

theorem diagPlus3_reignitable (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    IsReignitable seed :=
  finiteSupport_annihilation_reignitable seed (universal_diagPlus3_finiteSupport_annihilable seed hanti)

theorem no_diagMinus3_superstable_pattern (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (universal_diagMinus3_finiteSupport_annihilable seed hdiag)

theorem no_diagPlus3_superstable_pattern (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    ¬ IsSuperstablePattern seed :=
  finiteSupport_annihilation_not_superstable seed (universal_diagPlus3_finiteSupport_annihilable seed hanti)

theorem no_diagMinus3_deadCore (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (universal_diagMinus3_finiteSupport_annihilable seed hdiag)

theorem no_diagPlus3_deadCore (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  finiteSupport_annihilation_not_deadCore seed (universal_diagPlus3_finiteSupport_annihilable seed hanti)

theorem no_diagMinus3_blackHole_via_annihilation (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (universal_diagMinus3_finiteSupport_annihilable seed hdiag)

theorem no_diagPlus3_blackHole_via_annihilation (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    ¬ IsBlackHolePattern seed :=
  finiteSupport_annihilation_not_blackHole seed (universal_diagPlus3_finiteSupport_annihilable seed hanti)

/-! ### 第七部分：正交 vs 对角 `T = 1` 半平面剥离锐利二分定理 -/

/-- **主定理 4（正交半平面 `T = 1` 剥离严格不可能定理）**：
    与主定理 1（任意有限对角半平面 `{x - y ≥ 0}` 皆可 1 步剥离）形成绝对锐利对比：
    对于仅含 4 个活细胞的有限构型 `S = {(1, 0), (4, 0), (5, 0), (6, 0)} ⊆ {y ≥ 0}`，
    对**任意**（哪怕无限支撑的）下半平面格局 `E ⊆ {y ≤ -1}`，都不可能在 1 步内将 `y = 0` 清空！ -/
theorem no_orth_halfplane_T1_peeler :
    ∃ (S : Grid),
      (∀ x y : Int, S (x, y) = true → 0 ≤ y ∧ 0 ≤ x ∧ x ≤ 6) ∧
      ∀ (E : Grid), (∀ x y : Int, E (x, y) = true → y ≤ -1) →
        ∃ x : Int, 1 ≤ x ∧ x ≤ 5 ∧ step (overlayGrid S E) (x, 0) = true := by
  let S : Grid := fun p => decide (p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = 4 ∨ p.1 = 5 ∨ p.1 = 6))
  refine ⟨S, fun x y h => by dsimp [S] at h; rw [decide_eq_true_eq] at h; omega, fun E hE => ?_⟩
  let G := overlayGrid S E
  have hE0 : ∀ x y : Int, y ≥ 0 → E (x, y) = false := fun x y hy =>
    match hv : E (x, y) with | false => rfl | true => False.elim (by have := hE x y hv; omega)
  have hG_ge0 : ∀ x y : Int, y ≥ 0 → G (x, y) = S (x, y) := fun x y hy => by
    simp [G, overlayGrid, hE0 x y hy]
  apply Classical.byContradiction; intro hno
  have hdead : ∀ x : Int, 1 ≤ x → x ≤ 5 → step G (x, 0) = false := fun x h1 h2 =>
    match hv : step G (x, 0) with | false => rfl | true => False.elim (hno ⟨x, h1, h2, hv⟩)
  have d1 := hdead 1 (by omega) (by omega)
  have d2 := hdead 2 (by omega) (by omega)
  have d3 := hdead 3 (by omega) (by omega)
  have d4 := hdead 4 (by omega) (by omega)
  have d5 := hdead 5 (by omega) (by omega)
  have g00 : G (0, 0) = false := by rw [hG_ge0 0 0 (by omega)]; decide
  have g10 : G (1, 0) = true  := by rw [hG_ge0 1 0 (by omega)]; decide
  have g20 : G (2, 0) = false := by rw [hG_ge0 2 0 (by omega)]; decide
  have g30 : G (3, 0) = false := by rw [hG_ge0 3 0 (by omega)]; decide
  have g40 : G (4, 0) = true  := by rw [hG_ge0 4 0 (by omega)]; decide
  have g50 : G (5, 0) = true  := by rw [hG_ge0 5 0 (by omega)]; decide
  have g60 : G (6, 0) = true  := by rw [hG_ge0 6 0 (by omega)]; decide
  have gy1 : ∀ x : Int, G (x, 1) = false := fun x => by rw [hG_ge0 x 1 (by omega)]; dsimp [S]; simp
  have hle : ∀ x : Int, boolToNat (G (x, -1)) ≤ 1 := fun x => by cases G (x, -1) <;> decide
  have hf0 : boolToNat false = 0 := rfl
  have ht1 : boolToNat true = 1 := rfl
  unfold step liveNeighbors coordAdd at d1 d2 d3 d4 d5; dsimp only at d1 d2 d3 d4 d5
  simp only [Int.zero_add, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at d1 d2 d3 d4 d5
  rw [g00, g10, g20, gy1, gy1, gy1] at d1
  rw [g10, g20, g30, gy1, gy1, gy1] at d2
  rw [g20, g30, g40, gy1, gy1, gy1] at d3
  rw [g30, g40, g50, gy1, gy1, gy1] at d4
  rw [g40, g50, g60, gy1, gy1, gy1] at d5
  simp only [hf0, ht1, Nat.add_zero] at d1 d2 d3 d4 d5
  dsimp only [lifeRule] at d1 d2 d3 d4 d5
  have h1 := Bool.or_eq_false_iff.mp d1
  have h1a := beq_eq_false_iff_ne.mp h1.1; have h1b := beq_eq_false_iff_ne.mp h1.2
  have h2 := beq_eq_false_iff_ne.mp d2
  have h3 := beq_eq_false_iff_ne.mp d3
  have h4 := Bool.or_eq_false_iff.mp d4
  have h4a := beq_eq_false_iff_ne.mp h4.1; have h4b := beq_eq_false_iff_ne.mp h4.2
  have h5 := Bool.or_eq_false_iff.mp d5
  have h5a := beq_eq_false_iff_ne.mp h5.1; have h5b := beq_eq_false_iff_ne.mp h5.2
  have := hle 0; have := hle 1; have := hle 2; have := hle 3
  have := hle 4; have := hle 5; have := hle 6
  omega

end IceNineLife
