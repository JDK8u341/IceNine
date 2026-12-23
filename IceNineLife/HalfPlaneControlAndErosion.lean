/-
  IceNineLife/HalfPlaneControlAndErosion.lean

  半平面 2 步通用完全可控性（仅 3 组清零外部模式、17 组重燃外部模式）、`t = 1` 锐度，
  以及任意可靠抽象解释域（含 `K3`、`M_{2×2}`、`M_{3×3}` 及任意关系域）的
  普遍边界/角点侵蚀障碍定理（100% 纯核心 Lean 4 内核 `rfl` 验证，零外部信任）：

  1. **半平面 2 步通用击杀定理（仅 3 组外部模式！）**（`halfPlane_2step_universal_kill`）：
     对全平面 `ℤ²` 上任意半平面构型 `g`（右半平面 `{x ≥ 0}` 任意给定），存在严格位于左半平面
     `[-2, -1] × [-2, 2]`（至多 10 格、且仅取自 3 个固定外部模式 `[763, 169, 1]`！）的有限扰动 `E`，
     使修改后的构型 `g'` 在 `t = 2` 时满足 `evolve g' 2 (0, 0) = false`。
  2. **半平面 2 步通用重燃定理（仅 17 组外部模式！）**（`halfPlane_2step_universal_reignite`）：
     对全平面 `ℤ²` 上任意半平面构型 `g`（哪怕右半平面完全塞满全 1 或任意复杂结构！），
     存在严格位于左半平面 `[-2, -1] × [-2, 2]`（仅取自 17 个固定外部模式！）的有限扰动 `E`，
     使修改后的构型 `g'` 在 `t = 2` 时满足 `evolve g' 2 (0, 0) = true`。
  3. **任意边界格点平移不变 2 步完全可控性**（`halfPlane_2step_full_control_any_boundary`）：
     对任意 `x₀, y₀ ∈ ℤ`、任意构型 `g` 及任意目标比特 `b : Bool`，均存在严格位于 `{x < x₀}` 内的
     有限扰动 `E` 使 `evolve g' 2 (x₀, y₀) = b`（对任意有限构型的最左边界同样成立！）。
  4. **`t = 1` 精确锐度定理**（`halfPlane_1step_cannot_reignite_sharp`）：
     对全活右半平面 `g(x,y) = decide (x ≥ 0)`，任何严格位于 `{x < 0}` 的外部修改在 `t = 1` 时
     均无法使 `(0, 0)` 存活（因 `(0, 0)` 在右半平面内已有 5 个活邻居，必因过度拥挤死亡），
     证明 `t = 2` 是半平面边界通用重燃的绝对锐利阈值。
  5. **任意可靠抽象域的半平面 `v ≥ c/2` 边际侵蚀障碍**（`any_sound_abstract_domain_halfPlane_c2_erosion`）：
     对**任何**满足可靠性的抽象解释域 `(Abs, γ, absStep)`（无论独立三值 `K3`、相关性块域 `M_{2×2}`/`M_{3×3}`/`M_{k×k}`、
     多面体域或 SAT 关系域），只要初始抽象态涵盖 `{x ≥ x₀}` 一致且 `{x < x₀}` 未知的全部格局，
     则经 2 步抽象演化后，**每一个边界格 `(x₀, y)` 必然同时包含活格局与死格局（无法确定任何 1 比特！）**。
  6. **四分之一平面 1 步角点全 16 态与邻边全 4 态具体可实现性及 `M_{2×2}` 光速 `v = c` 侵蚀定理**
     （`quarterPlane_1step_full2x2_realizable`、`quarterPlane_1step_vertEdge_realizable`、
      `quarterPlane_1step_horizEdge_realizable`、`any_sound_m2x2_quarterPlane_corner_speed_c_erosion`）：
     对任意四分之一平面构型 `g`（`{x ≥ 0, y ≥ 0}` 固定，`{x < 0 ∨ y < 0}` 未知），
     在仅 1 步演化（`t = 1`）后，`[-1, 0]²` 的全部 16 种 `2×2` 联合态、相邻竖边 `{(0,-1),(0,0)}` 的
     全部 4 种联合态、以及相邻横边 `{(-1,0),(0,0)}` 的全部 4 种联合态均**具体可实现**。
     从而任何可靠 `M_{2×2}` 关系抽象域（即便配备最优转移算子与任意步 2D 弧一致性）均在 1 步内
     将角块彻底侵蚀至 `⊤ = 0xFFFF`（`v = c` 侵蚀障碍）！
-/

import IceNineLife.GameOfLife

namespace IceNineLife

/-! ## 一、纯内核位算术辅助器与半平面 `t = 2` 精确局部求值 -/

private def hpAllPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => hpAllPow2 k lo f && hpAllPow2 k (lo + 2 ^ k) f

private theorem hpAllPow2_true : ∀ (k lo : Nat) (f : Nat → Bool),
    hpAllPow2 k lo f = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, f, h, x, h1, h2 => by
    have : x = lo := by omega
    subst this; exact h
  | k + 1, lo, f, h, x, h1, h2 => by
    simp only [hpAllPow2, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ k
    · exact hpAllPow2_true k lo f h.1 x h1 hlt
    · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      exact hpAllPow2_true k (lo + 2 ^ k) f h.2 x (by omega) (by omega)

/-- 15-位右半平面 `[0, 2] × [-2, 2]`（`H`）与 10-位左外部 `[-2, -1] × [-2, 2]`（`E`）在 `5×5` 网格上的位读取。 -/
def hpCell0 (H E : Nat) (x y : Nat) : Bool :=
  if x < 2 then E.testBit (y * 2 + x)
  else H.testBit (y * 3 + (x - 2))

def hpLifeCell (c n0 n1 n2 n3 n4 n5 n6 n7 : Bool) : Bool :=
  lifeRule c (boolToNat n0 + boolToNat n1 + boolToNat n2 + boolToNat n3 +
              boolToNat n4 + boolToNat n5 + boolToNat n6 + boolToNat n7)

/-- 给定 15-位内部 `H` 与 10-位外部 `E`，计算 `(x, y) ∈ [1, 3]²` 在 `t = 1` 时的状态。 -/
def hpCell1 (H E : Nat) (x y : Nat) : Bool :=
  hpLifeCell (hpCell0 H E x y)
    (hpCell0 H E (x - 1) (y - 1)) (hpCell0 H E x (y - 1)) (hpCell0 H E (x + 1) (y - 1))
    (hpCell0 H E (x - 1) y)                               (hpCell0 H E (x + 1) y)
    (hpCell0 H E (x - 1) (y + 1)) (hpCell0 H E x (y + 1)) (hpCell0 H E (x + 1) (y + 1))

/-- 给定 `H` 与 `E`，计算中心 `(2, 2)`（对应世界坐标 `(0, 0)`）在 `t = 2` 时的精确状态。 -/
def hpEvalT2 (H E : Nat) : Bool :=
  hpLifeCell (hpCell1 H E 2 2)
    (hpCell1 H E 1 1) (hpCell1 H E 2 1) (hpCell1 H E 3 1)
    (hpCell1 H E 1 2)                   (hpCell1 H E 3 2)
    (hpCell1 H E 1 3) (hpCell1 H E 2 3) (hpCell1 H E 3 3)

/-- 仅需 3 个固定外部模式即可击杀全部 `32,768` 种右半平面构型在 `(0, 0)` 处的 `t = 2` 状态！ -/
def hpKillPool3 : List Nat := [763, 169, 1]

/-- 仅需 17 个固定外部模式即可重燃全部 `32,768` 种右半平面构型在 `(0, 0)` 处的 `t = 2` 状态！ -/
def hpIgnitePool17 : List Nat :=
  [21, 64, 704, 130, 30, 672, 0, 574, 256, 681, 162, 2, 10, 513, 320, 44, 754]

/-- 256-位全 1 掩码，用于 256 路并行 SWAR 布尔求值。 -/
def hpMask256 : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

/-- 8 个输入比特（`lo ∈ [0, 256)` 的第 `0..7` 位）的 256-位真值表常量。 -/
def hpVarMask8 : Nat → Nat
  | 0 => 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
  | 1 => 0xCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC
  | 2 => 0xF0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0
  | 3 => 0xFF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00
  | 4 => 0xFFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000
  | 5 => 0xFFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000
  | 6 => 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF0000000000000000
  | _ => 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000

private theorem hpMask256_all :
    hpAllPow2 8 0 (fun lo => hpMask256.testBit lo) = true := rfl

private theorem hpVarMask8_all :
    hpAllPow2 3 0 (fun i =>
      hpAllPow2 8 0 (fun lo => (hpVarMask8 i).testBit lo == lo.testBit i)) = true := rfl

private theorem hpMask256_testBit (lo : Nat) (hlo : lo < 256) :
    hpMask256.testBit lo = true :=
  hpAllPow2_true 8 0 _ hpMask256_all lo (Nat.zero_le _) hlo

private theorem hpVarMask8_testBit (i lo : Nat) (hi : i < 8) (hlo : lo < 256) :
    (hpVarMask8 i).testBit lo = lo.testBit i := by
  have h1 := hpAllPow2_true 3 0 _ hpVarMask8_all i (Nat.zero_le _) hi
  exact beq_iff_eq.mp (hpAllPow2_true 8 0 _ h1 lo (Nat.zero_le _) hlo)

def hpVecNot (a : Nat) : Nat := hpMask256 ^^^ a

/-- 内核严格求值组合子：通过 `Nat` 模式匹配将表达式仅归约一次为具体大整数，
    彻底消除 Lean 4 内核传名归约（call-by-name）在多层位电路中的指数级重复展开。 -/
def strictNat (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem strictNat_eq (x : Nat) (f : Nat → α) : strictNat x f = f x := by
  cases x <;> rfl

/-- 256 路并行 SWAR `B3/S23` 生命演化门（全严格求值）：一次位运算同步计算 256 个格局。 -/
def hpVecLifeCell (c n0 n1 n2 n3 n4 n5 n6 n7 : Nat) : Nat :=
  strictNat (n0 ^^^ n1) fun s0 =>
  strictNat (n0 &&& n1) fun c0 =>
  strictNat (n2 ^^^ n3) fun s1 =>
  strictNat (n2 &&& n3) fun c1 =>
  strictNat (n4 ^^^ n5) fun s2 =>
  strictNat (n4 &&& n5) fun c2 =>
  strictNat (n6 ^^^ n7) fun s3 =>
  strictNat (n6 &&& n7) fun c3 =>
  strictNat (s0 ^^^ s1) fun s01 =>
  strictNat (s0 &&& s1) fun d01 =>
  strictNat (s2 ^^^ s3) fun s23 =>
  strictNat (s2 &&& s3) fun d23 =>
  strictNat (s01 ^^^ s23) fun b0 =>
  strictNat (s01 &&& s23) fun e0 =>
  strictNat (c0 ^^^ c1 ^^^ c2) fun u0 =>
  strictNat ((c0 &&& c1) ||| (c0 &&& c2) ||| (c1 &&& c2)) fun v0 =>
  strictNat (c3 ^^^ d01 ^^^ d23) fun u1 =>
  strictNat ((c3 &&& d01) ||| (c3 &&& d23) ||| (d01 &&& d23)) fun v1 =>
  strictNat (u0 ^^^ u1 ^^^ e0) fun b1 =>
  strictNat ((u0 &&& u1) ||| (u0 &&& e0) ||| (u1 &&& e0)) fun v2 =>
  (b1 &&& hpVecNot (v0 ||| v1 ||| v2)) &&& (b0 ||| c)

private theorem hpBoolHalfAdd (a b : Bool) :
    boolToNat a + boolToNat b = boolToNat (xor a b) + 2 * boolToNat (a && b) := by
  cases a <;> cases b <;> rfl

private theorem hpBoolFullAdd (a b c : Bool) :
    boolToNat a + boolToNat b + boolToNat c =
    boolToNat (xor (xor a b) c) + 2 * boolToNat ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem hpVecLifeCell_testBit (c n0 n1 n2 n3 n4 n5 n6 n7 lo : Nat) (hlo : lo < 256) :
    (hpVecLifeCell c n0 n1 n2 n3 n4 n5 n6 n7).testBit lo =
    hpLifeCell (c.testBit lo)
      (n0.testBit lo) (n1.testBit lo) (n2.testBit lo) (n3.testBit lo)
      (n4.testBit lo) (n5.testBit lo) (n6.testBit lo) (n7.testBit lo) := by
  unfold hpVecLifeCell hpVecNot hpLifeCell
  simp only [strictNat_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    hpMask256_testBit lo hlo, Bool.true_xor]
  let a0 := n0.testBit lo; let a1 := n1.testBit lo; let a2 := n2.testBit lo; let a3 := n3.testBit lo
  let a4 := n4.testBit lo; let a5 := n5.testBit lo; let a6 := n6.testBit lo; let a7 := n7.testBit lo
  let ac := c.testBit lo
  have h0 := hpBoolHalfAdd a0 a1
  have h1 := hpBoolHalfAdd a2 a3
  have h2 := hpBoolHalfAdd a4 a5
  have h3 := hpBoolHalfAdd a6 a7
  have h01 := hpBoolHalfAdd (xor a0 a1) (xor a2 a3)
  have h23 := hpBoolHalfAdd (xor a4 a5) (xor a6 a7)
  have hb0 := hpBoolHalfAdd (xor (xor a0 a1) (xor a2 a3)) (xor (xor a4 a5) (xor a6 a7))
  have hf0 := hpBoolFullAdd (a0 && a1) (a2 && a3) (a4 && a5)
  have hf1 := hpBoolFullAdd (a6 && a7) (xor a0 a1 && xor a2 a3) (xor a4 a5 && xor a6 a7)
  have hf2 := hpBoolFullAdd
    (xor (xor (a0 && a1) (a2 && a3)) (a4 && a5))
    (xor (xor (a6 && a7) (xor a0 a1 && xor a2 a3)) (xor a4 a5 && xor a6 a7))
    (xor (xor a0 a1) (xor a2 a3) && xor (xor a4 a5) (xor a6 a7))
  generalize hb0v : xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor a4 a5) (xor a6 a7)) = b0 at hb0 ⊢
  generalize hb1v : xor (xor (xor (xor (a0 && a1) (a2 && a3)) (a4 && a5))
    (xor (xor (a6 && a7) (xor a0 a1 && xor a2 a3)) (xor a4 a5 && xor a6 a7)))
    (xor (xor a0 a1) (xor a2 a3) && xor (xor a4 a5) (xor a6 a7)) = b1 at hf2 ⊢
  generalize hv0v : (((a0 && a1) && (a2 && a3)) || ((a0 && a1) && (a4 && a5)) ||
    ((a2 && a3) && (a4 && a5))) = v0 at hf0 ⊢
  generalize hv1v : (((a6 && a7) && (xor a0 a1 && xor a2 a3)) ||
    ((a6 && a7) && (xor a4 a5 && xor a6 a7)) ||
    ((xor a0 a1 && xor a2 a3) && (xor a4 a5 && xor a6 a7))) = v1 at hf1 ⊢
  generalize hv2v : (((xor (xor (a0 && a1) (a2 && a3)) (a4 && a5)) &&
      (xor (xor (a6 && a7) (xor a0 a1 && xor a2 a3)) (xor a4 a5 && xor a6 a7))) ||
    ((xor (xor (a0 && a1) (a2 && a3)) (a4 && a5)) &&
      (xor (xor a0 a1) (xor a2 a3) && xor (xor a4 a5) (xor a6 a7))) ||
    ((xor (xor (a6 && a7) (xor a0 a1 && xor a2 a3)) (xor a4 a5 && xor a6 a7)) &&
      (xor (xor a0 a1) (xor a2 a3) && xor (xor a4 a5) (xor a6 a7)))) = v2 at hf2 ⊢
  have hsum :
      boolToNat a0 + boolToNat a1 + boolToNat a2 + boolToNat a3 +
      boolToNat a4 + boolToNat a5 + boolToNat a6 + boolToNat a7 =
      boolToNat b0 + 2 * boolToNat b1 + 4 * (boolToNat v0 + boolToNat v1 + boolToNat v2) := by
    omega
  rw [hsum]
  cases c.testBit lo <;> cases b0 <;> cases b1 <;> cases v0 <;> cases v1 <;> cases v2 <;> rfl

/-- 给定高 7 位 `H_hi`（覆盖全部 256 个低 8 位 `lo`）和 10 位外部 `E`，构造 `5×5` 网格的 256-位状态向量。 -/
def hpVecCell0 (H_hi E : Nat) (x y : Nat) : Nat :=
  if x < 2 then
    if E.testBit (y * 2 + x) then hpMask256 else 0
  else
    let idx := y * 3 + (x - 2)
    if idx < 8 then hpVarMask8 idx
    else if H_hi.testBit (idx - 8) then hpMask256 else 0

def hpVecCell1 (H_hi E : Nat) (x y : Nat) : Nat :=
  strictNat (hpVecCell0 H_hi E x y) fun cc =>
  strictNat (hpVecCell0 H_hi E (x - 1) (y - 1)) fun n0 =>
  strictNat (hpVecCell0 H_hi E x (y - 1)) fun n1 =>
  strictNat (hpVecCell0 H_hi E (x + 1) (y - 1)) fun n2 =>
  strictNat (hpVecCell0 H_hi E (x - 1) y) fun n3 =>
  strictNat (hpVecCell0 H_hi E (x + 1) y) fun n4 =>
  strictNat (hpVecCell0 H_hi E (x - 1) (y + 1)) fun n5 =>
  strictNat (hpVecCell0 H_hi E x (y + 1)) fun n6 =>
  strictNat (hpVecCell0 H_hi E (x + 1) (y + 1)) fun n7 =>
  hpVecLifeCell cc n0 n1 n2 n3 n4 n5 n6 n7

def hpVecEvalT2Fast (H_hi E : Nat) (c31 c32 c33 : Nat) : Nat :=
  strictNat (hpVecCell1 H_hi E 2 2) fun c22 =>
  strictNat (hpVecCell1 H_hi E 1 1) fun c11 =>
  strictNat (hpVecCell1 H_hi E 2 1) fun c21 =>
  strictNat (hpVecCell1 H_hi E 1 2) fun c12 =>
  strictNat (hpVecCell1 H_hi E 1 3) fun c13 =>
  strictNat (hpVecCell1 H_hi E 2 3) fun c23 =>
  hpVecLifeCell c22 c11 c21 c31 c12 c32 c13 c23 c33

def hpVecEvalT2 (H_hi E : Nat) : Nat :=
  strictNat (hpVecCell1 H_hi E 3 1) fun c31 =>
  strictNat (hpVecCell1 H_hi E 3 2) fun c32 =>
  strictNat (hpVecCell1 H_hi E 3 3) fun c33 =>
  hpVecEvalT2Fast H_hi E c31 c32 c33

private theorem hpTestBit_mod256 (H i : Nat) (hi : i < 8) :
    (H % 256).testBit i = H.testBit i := by
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq];
     apply congrArg (fun n => decide (n = 1));
     change _ = _; omega)

private theorem hpTestBit_div256 (H i : Nat) (h1 : 8 ≤ i) (h2 : i < 15) :
    (H / 256).testBit (i - 8) = H.testBit i := by
  have h7 : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq];
     apply congrArg (fun n => decide (n = 1));
     change _ = _; omega)

private theorem hpVecCell0_testBit (H E x y : Nat) (hx : x < 5) (hy : y < 5) :
    (hpVecCell0 (H / 256) E x y).testBit (H % 256) = hpCell0 H E x y := by
  have hlo : H % 256 < 256 := Nat.mod_lt H (by omega)
  unfold hpVecCell0 hpCell0
  by_cases hlt : x < 2
  · simp only [hlt, ↓reduceIte]
    cases hb : E.testBit (y * 2 + x)
    · simp
    · simp [hpMask256_testBit _ hlo]
  · simp only [hlt, ↓reduceIte]
    have hidx : y * 3 + (x - 2) < 15 := by omega
    by_cases hi8 : y * 3 + (x - 2) < 8
    · simp only [hi8, ↓reduceIte, hpVarMask8_testBit _ _ hi8 hlo, hpTestBit_mod256 H _ hi8]
    · simp only [hi8, ↓reduceIte]
      have hdiv := hpTestBit_div256 H (y * 3 + (x - 2)) (by omega) hidx
      rw [hdiv]
      cases H.testBit (y * 3 + (x - 2))
      · simp
      · simp [hpMask256_testBit _ hlo]

private theorem hpVecCell1_testBit (H E x y : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3) (hy1 : 1 ≤ y) (hy2 : y ≤ 3) :
    (hpVecCell1 (H / 256) E x y).testBit (H % 256) = hpCell1 H E x y := by
  have hlo : H % 256 < 256 := Nat.mod_lt H (by omega)
  unfold hpVecCell1 hpCell1
  simp only [strictNat_eq]
  rw [hpVecLifeCell_testBit _ _ _ _ _ _ _ _ _ _ hlo,
      hpVecCell0_testBit H E x y (by omega) (by omega),
      hpVecCell0_testBit H E (x - 1) (y - 1) (by omega) (by omega),
      hpVecCell0_testBit H E x (y - 1) (by omega) (by omega),
      hpVecCell0_testBit H E (x + 1) (y - 1) (by omega) (by omega),
      hpVecCell0_testBit H E (x - 1) y (by omega) (by omega),
      hpVecCell0_testBit H E (x + 1) y (by omega) (by omega),
      hpVecCell0_testBit H E (x - 1) (y + 1) (by omega) (by omega),
      hpVecCell0_testBit H E x (y + 1) (by omega) (by omega),
      hpVecCell0_testBit H E (x + 1) (y + 1) (by omega) (by omega)]

private theorem hpVecCell1_x3_indep (H_hi E y : Nat) :
    hpVecCell1 H_hi E 3 y = hpVecCell1 H_hi 0 3 y := by
  unfold hpVecCell1 hpVecCell0; simp

private theorem hpVecEvalT2_testBit (H E : Nat) :
    (hpVecEvalT2 (H / 256) E).testBit (H % 256) = hpEvalT2 H E := by
  have hlo : H % 256 < 256 := Nat.mod_lt H (by omega)
  unfold hpVecEvalT2 hpVecEvalT2Fast hpEvalT2
  simp only [strictNat_eq]
  rw [hpVecLifeCell_testBit _ _ _ _ _ _ _ _ _ _ hlo,
      hpVecCell1_testBit H E 2 2 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 1 1 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 2 1 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 3 1 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 1 2 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 3 2 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 1 3 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 2 3 (by omega) (by omega) (by omega) (by omega),
      hpVecCell1_testBit H E 3 3 (by omega) (by omega) (by omega) (by omega)]

/-- 带提前终止与严格归约的 256-位并行掩码按位或累加器。 -/
def hpOrCover (f : Nat → Nat) : List Nat → Nat → Bool
  | [], acc => acc == hpMask256
  | e :: es, acc =>
    strictNat (acc ||| f e) fun acc' =>
    if acc' == hpMask256 then true else hpOrCover f es acc'

private theorem hpOrCover_sound (f : Nat → Nat) (lo : Nat) (hlo : lo < 256) :
    ∀ (pool : List Nat) (acc : Nat),
      hpOrCover f pool acc = true →
      acc.testBit lo = true ∨ ∃ E ∈ pool, (f E).testBit lo = true
  | [], acc, h => Or.inl (by rw [beq_iff_eq.mp h]; exact hpMask256_testBit lo hlo)
  | e :: es, acc, h => by
    unfold hpOrCover at h
    rw [strictNat_eq] at h
    by_cases hfull : (acc ||| f e) == hpMask256
    · have ht : (acc ||| f e).testBit lo = true := by
        rw [beq_iff_eq.mp hfull]; exact hpMask256_testBit lo hlo
      rw [Nat.testBit_or, Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_cons_self, h2⟩
    · simp only [hfull] at h
      rcases hpOrCover_sound f lo hlo es (acc ||| f e) h with h1 | ⟨E, hEmem, hE⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with ha | hf
        · exact Or.inl ha
        · exact Or.inr ⟨e, List.mem_cons_self, hf⟩
      · exact Or.inr ⟨E, List.mem_cons_of_mem e hEmem, hE⟩

private theorem hpKill_all_32768 :
    hpAllPow2 7 0 (fun H_hi =>
      strictNat (hpVecCell1 H_hi 0 3 1) fun c31 =>
      strictNat (hpVecCell1 H_hi 0 3 2) fun c32 =>
      strictNat (hpVecCell1 H_hi 0 3 3) fun c33 =>
      hpOrCover (fun E => hpVecNot (hpVecEvalT2Fast H_hi E c31 c32 c33)) hpKillPool3 0) = true := rfl

private theorem hpIgnite_all_32768 :
    hpAllPow2 7 0 (fun H_hi =>
      strictNat (hpVecCell1 H_hi 0 3 1) fun c31 =>
      strictNat (hpVecCell1 H_hi 0 3 2) fun c32 =>
      strictNat (hpVecCell1 H_hi 0 3 3) fun c33 =>
      hpOrCover (fun E => hpVecEvalT2Fast H_hi E c31 c32 c33) hpIgnitePool17 0) = true := rfl

/-- 从任意格局 `g` 提取 `[0, 2] × [-2, 2]` 的 15-位右半平面编码。 -/
def extractHP15 (g : Grid) : Nat :=
  let bit (dx dy : Nat) : Nat := boolToNat (g ((dx : Int), (dy : Int) - 2)) <<< (dy * 3 + dx)
  bit 0 0 ||| bit 1 0 ||| bit 2 0 |||
  bit 0 1 ||| bit 1 1 ||| bit 2 1 |||
  bit 0 2 ||| bit 1 2 ||| bit 2 2 |||
  bit 0 3 ||| bit 1 3 ||| bit 2 3 |||
  bit 0 4 ||| bit 1 4 ||| bit 2 4

private theorem extractHP15_lt (g : Grid) : extractHP15 g < 2 ^ 15 := by
  unfold extractHP15
  dsimp only
  have hb : ∀ (b : Bool) (k : Nat), k < 15 → (boolToNat b <<< k) < 2 ^ 15 := by
    intro b k hk
    cases b
    · simp [boolToNat]
    · simp only [boolToNat, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (a := 2) (by omega) hk
  have ho : ∀ {a b : Nat}, a < 2 ^ 15 → b < 2 ^ 15 → (a ||| b) < 2 ^ 15 := Nat.or_lt_two_pow
  repeat (first | apply ho | (apply hb; omega))

private theorem testBit_boolShift (b : Bool) (j k : Nat) :
    (boolToNat b <<< j).testBit k = (decide (j = k) && b) := by
  cases b
  · simp [boolToNat]
  · simp only [boolToNat, Nat.testBit_shiftLeft, Bool.and_true]
    by_cases hjk : j = k
    · subst hjk; simp [show (1 : Nat).testBit 0 = true from rfl]
    · simp only [hjk, decide_false]
      by_cases hge : k ≥ j
      · have hpos : k - j ≥ 1 := by omega
        have hlt : 1 < 2 ^ (k - j) :=
          Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) hpos)
        have ht0 : (1 : Nat).testBit (k - j) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
        simp [ht0]
      · simp [hge]

private theorem extractHP15_testBit (g : Grid) (dx dy : Nat) (hx : dx < 3) (hy : dy < 5) :
    (extractHP15 g).testBit (dy * 3 + dx) = g ((dx : Int), (dy : Int) - 2) := by
  have hx' : dx = 0 ∨ dx = 1 ∨ dx = 2 := by omega
  have hy' : dy = 0 ∨ dy = 1 ∨ dy = 2 ∨ dy = 3 ∨ dy = 4 := by omega
  unfold extractHP15; dsimp only
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.testBit_or, testBit_boolShift]; simp)

/-- 在 `[-2, -1] × [-2, 2]` 内用 10-位掩码 `E` 覆盖左外部，其余（含全部 `{x ≥ 0}`）保持原格局 `g` 不变。 -/
def overrideLeft10 (g : Grid) (E : Nat) : Grid :=
  fun p =>
    if -2 ≤ p.1 ∧ p.1 ≤ -1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then
      E.testBit (Int.toNat (p.2 + 2) * 2 + Int.toNat (p.1 + 2))
    else g p

theorem overrideLeft10_agree_right (g : Grid) (E : Nat) :
    ∀ p : Coord, p.1 ≥ 0 → overrideLeft10 g E p = g p := by
  intro ⟨x, y⟩ hx
  unfold overrideLeft10
  simp only [show ¬(-2 ≤ x ∧ x ≤ -1 ∧ -2 ≤ y ∧ y ≤ 2) by omega, ↓reduceIte]

private theorem overrideLeft10_eq_hpCell0 (g : Grid) (E : Nat) (ix iy : Nat) (hx : ix < 5) (hy : iy < 5) :
    overrideLeft10 g E ((ix : Int) - 2, (iy : Int) - 2) = hpCell0 (extractHP15 g) E ix iy := by
  unfold overrideLeft10 hpCell0; dsimp only
  by_cases hlt : ix < 2
  · have hc : -2 ≤ (ix : Int) - 2 ∧ (ix : Int) - 2 ≤ -1 ∧ -2 ≤ (iy : Int) - 2 ∧ (iy : Int) - 2 ≤ 2 := by omega
    simp only [hc, hlt, and_self, ↓reduceIte]
    have h1 : Int.toNat ((ix : Int) - 2 + 2) = ix := by omega
    have h2 : Int.toNat ((iy : Int) - 2 + 2) = iy := by omega
    rw [h1, h2]
  · have hc : ¬(-2 ≤ (ix : Int) - 2 ∧ (ix : Int) - 2 ≤ -1 ∧ -2 ≤ (iy : Int) - 2 ∧ (iy : Int) - 2 ≤ 2) := by omega
    simp only [hc, hlt, ↓reduceIte, extractHP15_testBit g (ix - 2) iy (by omega) hy]
    congr 1; apply Prod.ext <;> omega

private theorem step_overrideLeft10_eq_hpCell1 (g : Grid) (E : Nat) (ix iy : Nat)
    (hx1 : 1 ≤ ix) (hx2 : ix ≤ 3) (hy1 : 1 ≤ iy) (hy2 : iy ≤ 3) :
    step (overrideLeft10 g E) ((ix : Int) - 2, (iy : Int) - 2) = hpCell1 (extractHP15 g) E ix iy := by
  unfold step liveNeighbors coordAdd hpCell1 hpLifeCell
  dsimp only
  have r : ∀ (ax ay : Nat), ax < 5 → ay < 5 →
      overrideLeft10 g E ((ax : Int) - 2, (ay : Int) - 2) = hpCell0 (extractHP15 g) E ax ay :=
    overrideLeft10_eq_hpCell0 g E
  have cxm : (ix : Int) - 2 + -1 = ((ix - 1 : Nat) : Int) - 2 := by omega
  have cx0 : (ix : Int) - 2 + 0 = (ix : Int) - 2 := by omega
  have cxp : (ix : Int) - 2 + 1 = ((ix + 1 : Nat) : Int) - 2 := by omega
  have cym : (iy : Int) - 2 + -1 = ((iy - 1 : Nat) : Int) - 2 := by omega
  have cy0 : (iy : Int) - 2 + 0 = (iy : Int) - 2 := by omega
  have cyp : (iy : Int) - 2 + 1 = ((iy + 1 : Nat) : Int) - 2 := by omega
  rw [cxm, cx0, cxp, cym, cy0, cyp,
      r (ix - 1) (iy - 1) (by omega) (by omega), r ix (iy - 1) (by omega) (by omega),
      r (ix + 1) (iy - 1) (by omega) (by omega), r (ix - 1) iy (by omega) (by omega),
      r (ix + 1) iy (by omega) (by omega), r (ix - 1) (iy + 1) (by omega) (by omega),
      r ix (iy + 1) (by omega) (by omega), r (ix + 1) (iy + 1) (by omega) (by omega),
      r ix iy (by omega) (by omega)]
  congr 1; omega

private theorem evolve2_overrideLeft10_eq_hpEvalT2 (g : Grid) (E : Nat) :
    evolve (overrideLeft10 g E) 2 (0, 0) = hpEvalT2 (extractHP15 g) E := by
  have hev : evolve (overrideLeft10 g E) 2 (0, 0) = step (step (overrideLeft10 g E)) (0, 0) := rfl
  rw [hev]
  generalize hg1 : step (overrideLeft10 g E) = g1
  unfold step liveNeighbors coordAdd hpEvalT2 hpLifeCell
  dsimp only
  have s : ∀ (ix iy : Nat), 1 ≤ ix → ix ≤ 3 → 1 ≤ iy → iy ≤ 3 →
      g1 ((ix : Int) - 2, (iy : Int) - 2) = hpCell1 (extractHP15 g) E ix iy := by
    intro ix iy hx1 hx2 hy1 hy2
    rw [← hg1]
    exact step_overrideLeft10_eq_hpCell1 g E ix iy hx1 hx2 hy1 hy2
  have h00 : (0, 0) = (((2 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2) := rfl
  have h11 : ((0 : Int) + -1, (0 : Int) + -1) = (((1 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2) := rfl
  have h21 : ((0 : Int) + 0, (0 : Int) + -1) = (((2 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2) := rfl
  have h31 : ((0 : Int) + 1, (0 : Int) + -1) = (((3 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2) := rfl
  have h12 : ((0 : Int) + -1, (0 : Int) + 0) = (((1 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2) := rfl
  have h32 : ((0 : Int) + 1, (0 : Int) + 0) = (((3 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2) := rfl
  have h13 : ((0 : Int) + -1, (0 : Int) + 1) = (((1 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2) := rfl
  have h23 : ((0 : Int) + 0, (0 : Int) + 1) = (((2 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2) := rfl
  have h33 : ((0 : Int) + 1, (0 : Int) + 1) = (((3 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2) := rfl
  rw [h11, h21, h31, h12, h32, h13, h23, h33, h00,
      s 1 1 (by omega) (by omega) (by omega) (by omega),
      s 2 1 (by omega) (by omega) (by omega) (by omega),
      s 3 1 (by omega) (by omega) (by omega) (by omega),
      s 1 2 (by omega) (by omega) (by omega) (by omega),
      s 3 2 (by omega) (by omega) (by omega) (by omega),
      s 1 3 (by omega) (by omega) (by omega) (by omega),
      s 2 3 (by omega) (by omega) (by omega) (by omega),
      s 3 3 (by omega) (by omega) (by omega) (by omega),
      s 2 2 (by omega) (by omega) (by omega) (by omega)]
  congr 1; omega

/-! ## 二、半平面 2 步通用击杀、重燃、任意边界可控性与 `t = 1` 锐度主定理 -/

/-- **主定理 1（半平面 2 步通用击杀——仅 3 组固定外部模式！）**：
    对任意格局 `g`，均存在 `E ∈ [763, 169, 1]`，仅修改左外部 `[-2, -1] × [-2, 2]`
    （保持全部 `{x ≥ 0}` 不变），使 `evolve (overrideLeft10 g E) 2 (0, 0) = false`。 -/
theorem halfPlane_2step_universal_kill (g : Grid) :
    ∃ E ∈ hpKillPool3,
      (∀ p : Coord, p.1 ≥ 0 → overrideLeft10 g E p = g p) ∧
      evolve (overrideLeft10 g E) 2 (0, 0) = false := by
  have hlt := extractHP15_lt g
  have hhi : extractHP15 g / 256 < 2 ^ 7 := by omega
  have hlo : extractHP15 g % 256 < 256 := Nat.mod_lt _ (by omega)
  have hall := hpAllPow2_true 7 0 _ hpKill_all_32768 (extractHP15 g / 256) (Nat.zero_le _) hhi
  simp only [strictNat_eq] at hall
  have hcov := hpOrCover_sound _ (extractHP15 g % 256) hlo hpKillPool3 0 hall
  rcases hcov with hzero | ⟨E, hEmem, hEok⟩
  · simp at hzero
  · refine ⟨E, hEmem, overrideLeft10_agree_right g E, ?_⟩
    rw [evolve2_overrideLeft10_eq_hpEvalT2, ← hpVecEvalT2_testBit]
    unfold hpVecEvalT2
    simp only [strictNat_eq]
    rw [hpVecCell1_x3_indep _ E 1, hpVecCell1_x3_indep _ E 2, hpVecCell1_x3_indep _ E 3]
    unfold hpVecNot at hEok
    rw [Nat.testBit_xor, hpMask256_testBit _ hlo, Bool.true_xor] at hEok
    cases hv : (hpVecEvalT2Fast (extractHP15 g / 256) E
      (hpVecCell1 (extractHP15 g / 256) 0 3 1)
      (hpVecCell1 (extractHP15 g / 256) 0 3 2)
      (hpVecCell1 (extractHP15 g / 256) 0 3 3)).testBit (extractHP15 g % 256)
    · rfl
    · rw [hv] at hEok; cases hEok

/-- **主定理 2（半平面 2 步通用重燃——仅 17 组固定外部模式！）**：
    对任意格局 `g`，均存在 `E ∈ hpIgnitePool17`，仅修改左外部 `[-2, -1] × [-2, 2]`
    （保持全部 `{x ≥ 0}` 不变），使 `evolve (overrideLeft10 g E) 2 (0, 0) = true`。 -/
theorem halfPlane_2step_universal_reignite (g : Grid) :
    ∃ E ∈ hpIgnitePool17,
      (∀ p : Coord, p.1 ≥ 0 → overrideLeft10 g E p = g p) ∧
      evolve (overrideLeft10 g E) 2 (0, 0) = true := by
  have hlt := extractHP15_lt g
  have hhi : extractHP15 g / 256 < 2 ^ 7 := by omega
  have hlo : extractHP15 g % 256 < 256 := Nat.mod_lt _ (by omega)
  have hall := hpAllPow2_true 7 0 _ hpIgnite_all_32768 (extractHP15 g / 256) (Nat.zero_le _) hhi
  simp only [strictNat_eq] at hall
  have hcov := hpOrCover_sound _ (extractHP15 g % 256) hlo hpIgnitePool17 0 hall
  rcases hcov with hzero | ⟨E, hEmem, hEok⟩
  · simp at hzero
  · refine ⟨E, hEmem, overrideLeft10_agree_right g E, ?_⟩
    rw [evolve2_overrideLeft10_eq_hpEvalT2, ← hpVecEvalT2_testBit]
    unfold hpVecEvalT2
    simp only [strictNat_eq]
    rw [hpVecCell1_x3_indep _ E 1, hpVecCell1_x3_indep _ E 2, hpVecCell1_x3_indep _ E 3]
    exact hEok

/-- **主定理 3（任意半平面边界格 2 步完全可控性）**：
    对任意 `g : Grid`、任意边界格 `(x₀, y₀)` 及任意目标布尔值 `b : Bool`，
    存在仅在 `[x₀ - 2, x₀ - 1] × [y₀ - 2, y₀ + 2]` 内偏离 `g` 的格局 `g'`
    （特别地在整个 `{x ≥ x₀}` 上与 `g` 完全一致），使得 `evolve g' 2 (x₀, y₀) = b`。 -/
theorem halfPlane_2step_full_control_any_boundary (g : Grid) (x₀ y₀ : Int) (b : Bool) :
    ∃ g' : Grid,
      (∀ p : Coord, p.1 ≥ x₀ → g' p = g p) ∧
      (∀ p : Coord, ¬(x₀ - 2 ≤ p.1 ∧ p.1 ≤ x₀ - 1 ∧ y₀ - 2 ≤ p.2 ∧ p.2 ≤ y₀ + 2) → g' p = g p) ∧
      evolve g' 2 (x₀, y₀) = b := by
  let g0 : Grid := translate (x₀, y₀) g
  have hex : ∃ E : Nat, evolve (overrideLeft10 g0 E) 2 (0, 0) = b := by
    cases b
    · rcases halfPlane_2step_universal_kill g0 with ⟨E, _, _, hk⟩; exact ⟨E, hk⟩
    · rcases halfPlane_2step_universal_reignite g0 with ⟨E, _, _, hi⟩; exact ⟨E, hi⟩
  rcases hex with ⟨E, hE⟩
  refine ⟨translate (-x₀, -y₀) (overrideLeft10 g0 E), ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ hx
    unfold translate coordAdd overrideLeft10 g0; dsimp only
    simp only [show ¬(-2 ≤ x + -x₀ ∧ x + -x₀ ≤ -1 ∧ -2 ≤ y + -y₀ ∧ y + -y₀ ≤ 2) by omega, ↓reduceIte]
    unfold translate coordAdd; dsimp only
    congr 1; apply Prod.ext <;> omega
  · intro ⟨x, y⟩ hout
    unfold translate coordAdd overrideLeft10 g0; dsimp only
    simp only [show ¬(-2 ≤ x + -x₀ ∧ x + -x₀ ≤ -1 ∧ -2 ≤ y + -y₀ ∧ y + -y₀ ≤ 2) by omega, ↓reduceIte]
    unfold translate coordAdd; dsimp only
    congr 1; apply Prod.ext <;> omega
  · rw [evolve_translate (-x₀, -y₀) (overrideLeft10 g0 E) 2 (x₀, y₀)]
    have hc : coordAdd (x₀, y₀) (-x₀, -y₀) = (0, 0) := by unfold coordAdd; apply Prod.ext <;> omega
    rw [hc]; exact hE

/-- **主定理 4（`t = 1` 锐度定理）**：半平面通用重燃在 `t = 1` 时严格不成立——
    对全活右半平面 `g(x, y) = decide (x ≥ 0)`，任何保持 `{x ≥ 0}` 不变的格局 `g'`
    均满足 `step g' (0, 0) = false`（因 `(0, 0)` 在右半平面内已有 5 个活邻居）。 -/
theorem halfPlane_1step_cannot_reignite_sharp :
    let gSolid : Grid := fun p => decide (p.1 ≥ 0)
    ∀ g' : Grid, (∀ p : Coord, p.1 ≥ 0 → g' p = gSolid p) → step g' (0, 0) = false := by
  intro gSolid g' hagree
  unfold step liveNeighbors coordAdd
  dsimp only
  have h01 : g' (0, -1) = true := by rw [hagree (0, -1) (by omega)]; rfl
  have h11 : g' (1, -1) = true := by rw [hagree (1, -1) (by omega)]; rfl
  have h10 : g' (1, 0)  = true := by rw [hagree (1, 0)  (by omega)]; rfl
  have h0p : g' (0, 1)  = true := by rw [hagree (0, 1)  (by omega)]; rfl
  have h1p : g' (1, 1)  = true := by rw [hagree (1, 1)  (by omega)]; rfl
  simp only [Int.zero_add, h01, h11, h10, h0p, h1p, boolToNat]
  unfold lifeRule
  cases g' (0, 0) <;> cases h3 : (_ == 3) <;> cases h2 : (_ == 2) <;>
    simp_all <;> omega

/-! ## 三、任意可靠抽象解释域的半平面 `v ≥ c/2` 边际侵蚀障碍 -/

/-- 康威生命游戏上任意抽象解释域的通用可靠接口：
    `γ a g` 表示具体格局 `g` 属于抽象态 `a` 的具体化，`sound` 保证 `absStep` 是 `step` 的可靠过近似。 -/
structure SoundAbstractDomain where
  Abs : Type
  γ : Abs → Grid → Prop
  absStep : Abs → Abs
  sound : ∀ a g, γ a g → γ (absStep a) (step g)

/-- **主定理 5（任意可靠抽象域的半平面 `v ≥ c/2` 普遍侵蚀障碍）**：
    对**任何**可靠抽象解释域 `D`（无论 `K3`、`M_{2×2}`、`M_{3×3}`、`M_{k×k}` 或任意全局关系域），
    只要初始抽象态 `a₀` 涵盖全部与 `g` 在 `{x ≥ x₀}` 一致的格局，
    则经 2 步抽象演化 `a₂ = absStep (absStep a₀)` 后，对任意纵坐标 `y₀ ∈ ℤ`，
    `γ a₂` 必同时包含在 `(x₀, y₀)` 处为 `false` 与为 `true` 的具体格局——
    即任何可靠抽象域都不可能在 `t = 2` 时确定半平面边界上的任意单个细胞！ -/
theorem any_sound_abstract_domain_halfPlane_c2_erosion
    (D : SoundAbstractDomain) (g : Grid) (x₀ y₀ : Int) (a₀ : D.Abs)
    (hinit : ∀ g' : Grid, (∀ p : Coord, p.1 ≥ x₀ → g' p = g p) → D.γ a₀ g') :
    (∃ gF : Grid, D.γ (D.absStep (D.absStep a₀)) gF ∧ gF (x₀, y₀) = false) ∧
    (∃ gT : Grid, D.γ (D.absStep (D.absStep a₀)) gT ∧ gT (x₀, y₀) = true) := by
  rcases halfPlane_2step_full_control_any_boundary g x₀ y₀ false with ⟨g0, hagree0, _, hev0⟩
  rcases halfPlane_2step_full_control_any_boundary g x₀ y₀ true with ⟨g1, hagree1, _, hev1⟩
  refine ⟨⟨evolve g0 2, ?_, hev0⟩, ⟨evolve g1 2, ?_, hev1⟩⟩
  · exact D.sound _ _ (D.sound _ _ (hinit g0 hagree0))
  · exact D.sound _ _ (D.sound _ _ (hinit g1 hagree1))

/-! ## 四、四分之一平面 1 步角点全 16 态与邻边全 4 态具体可实现性及 `M_{2×2}` 光速 `v = c` 侵蚀 -/

/-- `[-2, 1]²` 网格（`ix, iy ∈ [0, 3]`）的位读取：`H` 编码 `[0, 1]²`（`ix ≥ 2 ∧ iy ≥ 2`，4 位），
    `E` 编码其余 12 个外部位（`0..11`）。 -/
def qp2x2Idx (ix iy : Nat) : Nat :=
  match iy, ix with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 2  | 0, 3 => 3
  | 1, 0 => 4  | 1, 1 => 5  | 1, 2 => 6  | 1, 3 => 7
  | 2, 0 => 8  | 2, 1 => 9  | 3, 0 => 10 | 3, 1 => 11
  | _, _ => 0

def qp2x2Cell (H E : Nat) (ix iy : Nat) : Bool :=
  if ix ≥ 2 && iy ≥ 2 then H.testBit ((iy - 2) * 2 + (ix - 2))
  else E.testBit (qp2x2Idx ix iy)

def qp2x2StepBit (H E : Nat) (ix iy : Nat) : Bool :=
  hpLifeCell (qp2x2Cell H E ix iy)
    (qp2x2Cell H E (ix - 1) (iy - 1)) (qp2x2Cell H E ix (iy - 1)) (qp2x2Cell H E (ix + 1) (iy - 1))
    (qp2x2Cell H E (ix - 1) iy)                                   (qp2x2Cell H E (ix + 1) iy)
    (qp2x2Cell H E (ix - 1) (iy + 1)) (qp2x2Cell H E ix (iy + 1)) (qp2x2Cell H E (ix + 1) (iy + 1))

def qp2x2OutMask (H E : Nat) : Nat :=
  boolToNat (qp2x2StepBit H E 1 1) |||
  (boolToNat (qp2x2StepBit H E 2 1) <<< 1) |||
  (boolToNat (qp2x2StepBit H E 1 2) <<< 2) |||
  (boolToNat (qp2x2StepBit H E 2 2) <<< 3)

/-- 全部 `16 × 16` 组 `(角点 H, 目标 2×2 掩码 T)` 的显式外部见证表（纯内核 `rfl` < 0.05s！）。 -/
def qp2x2WitnessTable : List (List Nat) :=
  [ [0, 7, 14, 15, 126, 112, 115, 114, 231, 230, 224, 225, 246, 250, 243, 240],
    [0, 3, 7, 6, 54, 48, 51, 50, 118, 162, 113, 112, 102, 106, 99, 96],
    [0, 15, 6, 7, 243, 242, 307, 240, 103, 102, 96, 97, 118, 122, 115, 112],
    [0, 6, 2, 3, 227, 224, 274, 280, 39, 34, 32, 33, 51, 50, 81, 48],
    [0, 7, 14, 15, 48, 49, 55, 54, 126, 112, 115, 114, 96, 97, 103, 98],
    [0, 3, 7, 6, 16, 17, 22, 26, 54, 48, 51, 50, 32, 33, 40, 34],
    [0, 15, 6, 7, 103, 102, 96, 97, 32, 38, 34, 35, 48, 49, 56, 50],
    [99, 98, 113, 96, 160, 161, 192, 193, 0, 6, 2, 3, 16, 17, 19, 18],
    [0, 7, 14, 15, 246, 250, 243, 240, 96, 97, 103, 98, 126, 112, 115, 114],
    [0, 3, 7, 6, 227, 226, 278, 224, 32, 33, 40, 34, 54, 48, 51, 50],
    [0, 15, 6, 7, 118, 122, 115, 112, 32, 38, 34, 35, 310, 304, 307, 306],
    [114, 120, 113, 112, 99, 98, 209, 96, 0, 6, 2, 3, 51, 50, 81, 48],
    [0, 7, 14, 15, 96, 97, 103, 98, 32, 35, 42, 38, 48, 49, 55, 54],
    [102, 106, 99, 96, 167, 162, 160, 161, 0, 3, 7, 6, 16, 17, 22, 26],
    [32, 38, 34, 35, 48, 49, 56, 50, 0, 15, 6, 7, 272, 273, 278, 282],
    [51, 50, 81, 48, 39, 34, 32, 33, 0, 6, 2, 3, 16, 17, 19, 18] ]

def qp2x2Lookup (H T : Nat) : Nat :=
  (qp2x2WitnessTable[H]?.getD [])[T]?.getD 0

private theorem qp2x2_all_256_ok :
    hpAllPow2 4 0 (fun H =>
      hpAllPow2 4 0 (fun T => qp2x2OutMask H (qp2x2Lookup H T) == T)) = true := rfl

/-- 提取四分之一平面 `[0, 1]²` 的 4-位编码。 -/
def extractQP4 (g : Grid) : Nat :=
  boolToNat (g (0, 0)) |||
  (boolToNat (g (1, 0)) <<< 1) |||
  (boolToNat (g (0, 1)) <<< 2) |||
  (boolToNat (g (1, 1)) <<< 3)

private theorem extractQP4_lt (g : Grid) : extractQP4 g < 2 ^ 4 := by
  unfold extractQP4
  cases g (0, 0) <;> cases g (1, 0) <;> cases g (0, 1) <;> cases g (1, 1) <;> decide

private theorem extractQP4_testBit (g : Grid) (dx dy : Nat) (hx : dx < 2) (hy : dy < 2) :
    (extractQP4 g).testBit (dy * 2 + dx) = g ((dx : Int), (dy : Int)) := by
  have hx' : dx = 0 ∨ dx = 1 := by omega
  have hy' : dy = 0 ∨ dy = 1 := by omega
  unfold extractQP4
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    cases g (0, 0) <;> cases g (1, 0) <;> cases g (0, 1) <;> cases g (1, 1) <;> rfl

/-- 在 `[-2, 1]² \ [0, 1]²` 内用 12-位掩码 `E` 覆盖四分之一平面外部（保持全部 `{x ≥ 0, y ≥ 0}` 不变）。 -/
def overrideQP12 (g : Grid) (E : Nat) : Grid :=
  fun p =>
    if -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 ≥ 0 ∧ p.2 ≥ 0) then
      E.testBit (qp2x2Idx (Int.toNat (p.1 + 2)) (Int.toNat (p.2 + 2)))
    else g p

theorem overrideQP12_agree_quadrant (g : Grid) (E : Nat) :
    ∀ p : Coord, p.1 ≥ 0 → p.2 ≥ 0 → overrideQP12 g E p = g p := by
  intro ⟨x, y⟩ hx hy
  unfold overrideQP12
  simp only [show ¬(-2 ≤ x ∧ x ≤ 1 ∧ -2 ≤ y ∧ y ≤ 1 ∧ ¬(x ≥ 0 ∧ y ≥ 0)) by omega, ↓reduceIte]

private theorem overrideQP12_eq_qp2x2Cell (g : Grid) (E : Nat) (ix iy : Nat) (hx : ix < 4) (hy : iy < 4) :
    overrideQP12 g E ((ix : Int) - 2, (iy : Int) - 2) = qp2x2Cell (extractQP4 g) E ix iy := by
  unfold overrideQP12 qp2x2Cell; dsimp only
  by_cases hin : ix ≥ 2 ∧ iy ≥ 2
  · have hcond : ¬(-2 ≤ (ix : Int) - 2 ∧ (ix : Int) - 2 ≤ 1 ∧ -2 ≤ (iy : Int) - 2 ∧ (iy : Int) - 2 ≤ 1 ∧
        ¬((ix : Int) - 2 ≥ 0 ∧ (iy : Int) - 2 ≥ 0)) := by omega
    have hbl : (decide (ix ≥ 2) && decide (iy ≥ 2)) = true := by simp [hin.1, hin.2]
    simp only [hcond, hbl, ↓reduceIte, extractQP4_testBit g (ix - 2) (iy - 2) (by omega) (by omega)]
    congr 1; apply Prod.ext <;> omega
  · have hcond : -2 ≤ (ix : Int) - 2 ∧ (ix : Int) - 2 ≤ 1 ∧ -2 ≤ (iy : Int) - 2 ∧ (iy : Int) - 2 ≤ 1 ∧
        ¬((ix : Int) - 2 ≥ 0 ∧ (iy : Int) - 2 ≥ 0) := by omega
    have hbl : (decide (ix ≥ 2) && decide (iy ≥ 2)) = false := by
      cases h1 : decide (ix ≥ 2) <;> cases h2 : decide (iy ≥ 2) <;> simp_all
      omega
    simp only [hcond, hbl, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte]
    have h1 : Int.toNat ((ix : Int) - 2 + 2) = ix := by omega
    have h2 : Int.toNat ((iy : Int) - 2 + 2) = iy := by omega
    rw [h1, h2]

private theorem step_overrideQP12_eq (g : Grid) (E : Nat) (ix iy : Nat)
    (hx1 : 1 ≤ ix) (hx2 : ix ≤ 2) (hy1 : 1 ≤ iy) (hy2 : iy ≤ 2) :
    step (overrideQP12 g E) ((ix : Int) - 2, (iy : Int) - 2) = qp2x2StepBit (extractQP4 g) E ix iy := by
  unfold step liveNeighbors coordAdd qp2x2StepBit hpLifeCell
  dsimp only
  have r := overrideQP12_eq_qp2x2Cell g E
  have cxm : (ix : Int) - 2 + -1 = ((ix - 1 : Nat) : Int) - 2 := by omega
  have cx0 : (ix : Int) - 2 + 0 = (ix : Int) - 2 := by omega
  have cxp : (ix : Int) - 2 + 1 = ((ix + 1 : Nat) : Int) - 2 := by omega
  have cym : (iy : Int) - 2 + -1 = ((iy - 1 : Nat) : Int) - 2 := by omega
  have cy0 : (iy : Int) - 2 + 0 = (iy : Int) - 2 := by omega
  have cyp : (iy : Int) - 2 + 1 = ((iy + 1 : Nat) : Int) - 2 := by omega
  rw [cxm, cx0, cxp, cym, cy0, cyp,
      r (ix - 1) (iy - 1) (by omega) (by omega), r ix (iy - 1) (by omega) (by omega),
      r (ix + 1) (iy - 1) (by omega) (by omega), r (ix - 1) iy (by omega) (by omega),
      r (ix + 1) iy (by omega) (by omega), r (ix - 1) (iy + 1) (by omega) (by omega),
      r ix (iy + 1) (by omega) (by omega), r (ix + 1) (iy + 1) (by omega) (by omega),
      r ix iy (by omega) (by omega)]
  congr 1; omega

/-- 提取任意格局在 `[-1, 0]²` 上的 4-位 `2×2` 块掩码。 -/
def cornerBlock2x2 (g : Grid) : Nat :=
  boolToNat (g (-1, -1)) |||
  (boolToNat (g (0, -1)) <<< 1) |||
  (boolToNat (g (-1, 0)) <<< 2) |||
  (boolToNat (g (0, 0)) <<< 3)

private theorem cornerBlock2x2_testBit (g : Grid) :
    (cornerBlock2x2 g).testBit 1 = g (0, -1) ∧
    (cornerBlock2x2 g).testBit 2 = g (-1, 0) ∧
    (cornerBlock2x2 g).testBit 3 = g (0, 0) := by
  unfold cornerBlock2x2
  cases g (-1, -1) <;> cases g (0, -1) <;> cases g (-1, 0) <;> cases g (0, 0) <;> decide

/-- **主定理 6A（四分之一平面 1 步角点 `[-1, 0]²` 全 16 种 `2×2` 联合态具体可实现性）**：
    对任意四分之一平面构型 `g` 及任意目标 4-位掩码 `T < 16`，均存在保持全部 `{x ≥ 0, y ≥ 0}` 不变的
    格局 `g'`，使得经仅 1 步演化后 `cornerBlock2x2 (step g') = T`！ -/
theorem quarterPlane_1step_full2x2_realizable (g : Grid) (T : Nat) (hT : T < 16) :
    ∃ g' : Grid,
      (∀ p : Coord, p.1 ≥ 0 → p.2 ≥ 0 → g' p = g p) ∧
      cornerBlock2x2 (step g') = T := by
  let H := extractQP4 g
  let E := qp2x2Lookup H T
  have h1 := hpAllPow2_true 4 0 _ qp2x2_all_256_ok H (Nat.zero_le _) (extractQP4_lt g)
  have h2 := beq_iff_eq.mp (hpAllPow2_true 4 0 _ h1 T (Nat.zero_le _) hT)
  refine ⟨overrideQP12 g E, overrideQP12_agree_quadrant g E, ?_⟩
  unfold cornerBlock2x2
  have s11 : step (overrideQP12 g E) (-1, -1) = qp2x2StepBit H E 1 1 :=
    step_overrideQP12_eq g E 1 1 (by omega) (by omega) (by omega) (by omega)
  have s21 : step (overrideQP12 g E) (0, -1) = qp2x2StepBit H E 2 1 :=
    step_overrideQP12_eq g E 2 1 (by omega) (by omega) (by omega) (by omega)
  have s12 : step (overrideQP12 g E) (-1, 0) = qp2x2StepBit H E 1 2 :=
    step_overrideQP12_eq g E 1 2 (by omega) (by omega) (by omega) (by omega)
  have s22 : step (overrideQP12 g E) (0, 0) = qp2x2StepBit H E 2 2 :=
    step_overrideQP12_eq g E 2 2 (by omega) (by omega) (by omega) (by omega)
  rw [s11, s21, s12, s22]
  exact h2

/-- **主定理 6B（四分之一平面相邻竖边 `{(0, -1), (0, 0)}` 全 4 态具体可实现性）**（主定理 6A 的直接推论）。 -/
theorem quarterPlane_1step_vertEdge_realizable (g : Grid) (b0 b1 : Bool) :
    ∃ g' : Grid,
      (∀ p : Coord, p.1 ≥ 0 → p.2 ≥ 0 → g' p = g p) ∧
      step g' (0, -1) = b0 ∧ step g' (0, 0) = b1 := by
  let T := (boolToNat b0 <<< 1) ||| (boolToNat b1 <<< 3)
  have hT : T < 16 := by cases b0 <;> cases b1 <;> decide
  rcases quarterPlane_1step_full2x2_realizable g T hT with ⟨g', hagree, heq⟩
  have hbits := cornerBlock2x2_testBit (step g')
  refine ⟨g', hagree, ?_, ?_⟩
  · rw [← hbits.1, heq]; dsimp only [T]; cases b0 <;> cases b1 <;> rfl
  · rw [← hbits.2.2, heq]; dsimp only [T]; cases b0 <;> cases b1 <;> rfl

/-- **主定理 6C（四分之一平面相邻横边 `{(-1, 0), (0, 0)}` 全 4 态具体可实现性）**（主定理 6A 的直接推论）。 -/
theorem quarterPlane_1step_horizEdge_realizable (g : Grid) (b0 b1 : Bool) :
    ∃ g' : Grid,
      (∀ p : Coord, p.1 ≥ 0 → p.2 ≥ 0 → g' p = g p) ∧
      step g' (-1, 0) = b0 ∧ step g' (0, 0) = b1 := by
  let T := (boolToNat b0 <<< 2) ||| (boolToNat b1 <<< 3)
  have hT : T < 16 := by cases b0 <;> cases b1 <;> decide
  rcases quarterPlane_1step_full2x2_realizable g T hT with ⟨g', hagree, heq⟩
  have hbits := cornerBlock2x2_testBit (step g')
  refine ⟨g', hagree, ?_, ?_⟩
  · rw [← hbits.2.1, heq]; dsimp only [T]; cases b0 <;> cases b1 <;> rfl
  · rw [← hbits.2.2, heq]; dsimp only [T]; cases b0 <;> cases b1 <;> rfl

/-- **主定理 6D（任意可靠 `M_{2×2}` 关系抽象域的四分之一平面角点光速 `v = c` 侵蚀障碍）**：
    对任意可靠抽象域 `D`，若其初始抽象态 `a₀` 涵盖全部与 `g` 在 `{x ≥ 0, y ≥ 0}` 一致的格局，
    则经仅 **1 步**抽象演化 `a₁ = absStep a₀` 后，其具体化 `γ a₁` 必包含 `[-1, 0]²` 上全部 16 种
    `2×2` 块格局（即任何可靠 `M_{2×2}` 关系抽象域的角点块必在 1 步内退化为完全未知 `⊤ = 0xFFFF`！）。 -/
theorem any_sound_m2x2_quarterPlane_corner_speed_c_erosion
    (D : SoundAbstractDomain) (g : Grid) (a₀ : D.Abs)
    (hinit : ∀ g' : Grid, (∀ p : Coord, p.1 ≥ 0 → p.2 ≥ 0 → g' p = g p) → D.γ a₀ g') :
    ∀ T : Nat, T < 16 → ∃ g₁ : Grid, D.γ (D.absStep a₀) g₁ ∧ cornerBlock2x2 g₁ = T := by
  intro T hT
  rcases quarterPlane_1step_full2x2_realizable g T hT with ⟨g', hagree, hblk⟩
  exact ⟨step g', D.sound a₀ g' (hinit g' hagree), hblk⟩

end IceNineLife
