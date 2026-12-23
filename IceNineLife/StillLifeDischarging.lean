/-
  IceNineLife/StillLifeDischarging.lean

  标准康威生命游戏（B3/S23）中无任何周期性假设的静物放电不变量、精确敏感度恒等式与
  周期-2 百叶窗（Venetian Blinds）全局刚性定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  本模块不作任何空间周期性或有限支撑前置假设（除专门的零边界误差有限静物版本外），
  对 `ℤ²` 上**任意**静物（有限静物、周期晶体、准晶体、多晶泡沫、非周期静物）统一证明：

  1. **Elkies (1998) 静物密度上界定理（纯 3×3 局部、分母 16 放电证书）**：
     - `stillLife_density_le_half_box`：对任意静物 `g` 与任意 `N`，
       `16 * countInBox (g · = true) N ≤ 8 * (2*N+1)² + 44 * (2*N+1)`，
       从而 `2 * countInBox (g · = true) N ≤ (2*N+1)² + 6 * (2*N+1)`；
     - `stillLife_no_density_gt_half`：任何静物均不可能具有严格大于 `1/2` 的下密度。

  2. **普遍 1 步脆弱度锐下界定理 `φ₁(S) ≥ ρ(S)`（纯 3×3 局部、分母 4 放电证书）**：
     - `stillLife_fragile1_ge_live_box`：对任意静物 `g` 与任意 `N`，
       `countInBox (g · = true) N ≤ countInBox (IsFragile1 g) N + 4 * (2*N+1)`；
     - `stillLife_finite_fragile1_ge_live`：对任意有限支撑静物（支撑在 `[-R, R]²` 内），
       取任意 `N ≥ R + 2` 有**零边界误差**精确不等式 `|F₁(S)| ≥ |S|`！
     - `hzGrid_sharp_fragile1` 与 `hbrickGrid_sharp_fragile1`：分别给出两个极端取等见证
       ——水平斑马纹 `HZ`（100% 活格脆弱、0% 死格脆弱）与水平砖墙 `HBrick`（0% 活格脆弱、100% 死格脆弱），
       证明常数 `1` 在全类静物上绝对最优（sharp）。

  3. **精确 Fubini 1 步敏感度恒等式**：
     - `stillLife_fubini_sensitivity_box` 与 `stillLife_finite_fubini_sensitivity`：
       `∑ |Δ₁(q)| = 3|S₂| + 5|S₃| + 7|D₂| + 4|D₄| ≥ 3|S| + 2|S₃|`（有限静物零误差，无穷静物显式 `24(2N+1)` 边界项）。

  4. **周期-2 百叶窗（VVB）双列全局唯一延拓刚性定理**：
     - `vvb_two_columns_force_plane`：任意 `p2` 振荡器（无周期假设！）只要存在相邻两列全死后一步全活，
       即被唯一刚性锁定为全平面 `ℤ²` 上的标准 `VVB` 百叶窗，不允许任何远场缺陷或平行晶界。
-/

import IceNineLife.GameOfLife
import IceNineLife.Density
import IceNineLife.SelfHealingObstructions

namespace IceNineLife

/-! ### 第一部分：一维/二维整数区间求和、一维裂项（Telescoping）与盒计数桥接 -/

/-- 从整数 `a` 开始连续 `m` 项的整数和：`∑_{i=0}^{m-1} h(a + i)`。 -/
def sumRange (a : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | m + 1, h => sumRange a m h + h (a + (m : Int))

/-- 正方形盒 `[-N, N] × [-N, N]` 上的二重整数和。 -/
def sumBox2D (f : Coord → Int) (N : Nat) : Int :=
  sumRange (-(N : Int)) (2 * N + 1) fun x =>
    sumRange (-(N : Int)) (2 * N + 1) fun y => f (x, y)

private theorem sumRange_add (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i + g i) = sumRange a m f + sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_sub (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i - g i) = sumRange a m f - sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_const (a : Int) (m : Nat) (c : Int) :
    sumRange a m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumRange_congr (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = g i) :
    sumRange a m f = sumRange a m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (a + (k : Int)) (by omega) (by omega)]

private theorem sumRange_le (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i ≤ g i) :
    sumRange a m f ≤ sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i h1 h2 => h i h1 (by omega))
    have h2 := h (a + (k : Int)) (by omega) (by omega)
    omega

private theorem sumRange_zero (a : Int) (m : Nat) (f : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = 0) :
    sumRange a m f = 0 := by
  have heq := sumRange_congr a m f (fun _ => 0) h
  rw [heq, sumRange_const]
  omega

/-- 核心一维裂项恒等式：`∑_{i=a}^{a+m-1} (h(i) - h(i-1)) = h(a+m-1) - h(a-1)`。 -/
private theorem sumRange_telescope_left (a : Int) (m : Nat) (h : Int → Int) :
    sumRange a m (fun i => h i - h (i - 1)) = h (a + (m : Int) - 1) - h (a - 1) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : a + ((k + 1 : Nat) : Int) - 1 = a + (k : Int) := by omega
    have h2 : a + (k : Int) - 1 = a + (k : Int) - 1 := rfl
    rw [h1]
    omega

/-- 反向一维裂项恒等式：`∑_{i=a}^{a+m-1} (h(i) - h(i+1)) = h(a) - h(a+m)`。 -/
private theorem sumRange_telescope_right (a : Int) (m : Nat) (h : Int → Int) :
    sumRange a m (fun i => h i - h (i + 1)) = h a - h (a + (m : Int)) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : a + ((k + 1 : Nat) : Int) = a + (k : Int) + 1 := by omega
    rw [h1]
    omega

/-- 有限二重和 Fubini 交换定理。 -/
private theorem sumRange_swap (ax ay : Int) (mx my : Nat) (f : Int → Int → Int) :
    sumRange ax mx (fun x => sumRange ay my (fun y => f x y)) =
    sumRange ay my (fun y => sumRange ax mx (fun x => f x y)) := by
  induction mx with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero ay my _ (fun _ _ _ => rfl)).symm
  | succ kx ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

private theorem sumBox2D_add (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p + g p) N = sumBox2D f N + sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) + g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) +
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact sumRange_add _ _ _ _
  rw [h, sumRange_add]

private theorem sumBox2D_sub (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p - g p) N = sumBox2D f N - sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) - g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) -
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact sumRange_sub _ _ _ _
  rw [h, sumRange_sub]

private theorem sumBox2D_const (c : Int) (N : Nat) :
    sumBox2D (fun _ => c) N = ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * c) := by
  unfold sumBox2D
  have h : (fun _ : Int => sumRange (-(N : Int)) (2 * N + 1) (fun _ => c)) =
      (fun _ : Int => ((2 * N + 1 : Nat) : Int) * c) := by
    funext _; exact sumRange_const _ _ _
  rw [h, sumRange_const]

private theorem sumBox2D_le (f g : Coord → Int) (N : Nat)
    (h : ∀ p : Coord, InBox N p → f p ≤ g p) :
    sumBox2D f N ≤ sumBox2D g N := by
  unfold sumBox2D
  apply sumRange_le
  intro x hx1 hx2
  apply sumRange_le
  intro y hy1 hy2
  exact h (x, y) ⟨by omega, by omega, by omega, by omega⟩

private theorem sumBox2D_congr (f g : Coord → Int) (N : Nat)
    (h : ∀ p : Coord, InBox N p → f p = g p) :
    sumBox2D f N = sumBox2D g N := by
  unfold sumBox2D
  apply sumRange_congr
  intro x hx1 hx2
  apply sumRange_congr
  intro y hy1 hy2
  exact h (x, y) ⟨by omega, by omega, by omega, by omega⟩

private theorem sumBox2D_mul_const (c : Int) (f : Coord → Int) (N : Nat) :
    sumBox2D (fun p => c * f p) N = c * sumBox2D f N := by
  have h1 : ∀ (a : Int) (m : Nat) (h : Int → Int),
      sumRange a m (fun i => c * h i) = c * sumRange a m h := by
    intro a m h
    induction m with
    | zero => simp [sumRange]
    | succ k ih => simp only [sumRange, ih, Int.mul_add]
  unfold sumBox2D
  have hx : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => c * f (x, y))) =
      (fun x => c * sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y))) := by
    funext x; exact h1 _ _ _
  rw [hx, h1]

/-- 二维盒裂项（方向 `(+1, 0)`）：`∑_{B_N} (φ(x,y) - φ(x-1,y)) = ∑_y (φ(N,y) - φ(-N-1,y))`。 -/
private theorem sumBox2D_diff_x (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) := by
  unfold sumBox2D
  rw [sumRange_swap]
  apply sumRange_congr
  intro y _ _
  rw [sumRange_telescope_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

/-- 二维盒裂项（方向 `(0, +1)`）：`∑_{B_N} (φ(x,y) - φ(x,y-1)) = ∑_x (φ(x,N) - φ(x,-N-1))`。 -/
private theorem sumBox2D_diff_y (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) := by
  unfold sumBox2D
  apply sumRange_congr
  intro x _ _
  rw [sumRange_telescope_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

/-- 二维盒裂项（对角方向 `(+1, +1)`）：拆分为两次一维裂项之和。 -/
private theorem sumBox2D_diff_pp (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 - 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) +
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, (N : Int)) - φ (x - 1, -(N : Int) - 1)) := by
  have hsplit : (fun p : Coord => φ p - φ (p.1 - 1, p.2 - 1)) =
      (fun p => (φ p - φ (p.1 - 1, p.2)) + (φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 - 1))) := by
    funext p; omega
  rw [hsplit, sumBox2D_add, sumBox2D_diff_x]
  have h2 := sumBox2D_diff_y (fun q => φ (q.1 - 1, q.2)) N
  simpa using congrArg (fun z => sumRange (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) + z) h2

/-- 二维盒裂项（反对角方向 `(+1, -1)`）：拆分为一次正向与一次反向一维裂项之和。 -/
private theorem sumBox2D_diff_pm (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 + 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) +
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) := by
  have hsplit : (fun p : Coord => φ p - φ (p.1 - 1, p.2 + 1)) =
      (fun p => (φ p - φ (p.1 - 1, p.2)) + (φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 + 1))) := by
    funext p; omega
  rw [hsplit, sumBox2D_add, sumBox2D_diff_x]
  have h2 : sumBox2D (fun p => φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 + 1)) N =
      sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) := by
    unfold sumBox2D
    apply sumRange_congr
    intro x _ _
    rw [sumRange_telescope_right]
    have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
    rw [hN]
  rw [h2]

/-- 若函数在全体格点上有界 `-B ≤ φ p ≤ B`，则四个方向裂项盒和的显式边界控制。 -/
private theorem sumBox2D_diff_x_le (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(2 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N ∧
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [sumBox2D_diff_x]
  constructor
  · have h := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
      (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y))
      (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
    rw [sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega
  · have h := sumRange_le (-(N : Int)) (2 * N + 1)
      (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
      (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
    rw [sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
    omega

private theorem sumBox2D_diff_y_le (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(2 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N ∧
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [sumBox2D_diff_y]
  constructor
  · have h := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
      (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1))
      (fun x _ _ => by have h1 := hb (x, (N : Int)); have h2 := hb (x, -(N : Int) - 1); omega)
    rw [sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega
  · have h := sumRange_le (-(N : Int)) (2 * N + 1)
      (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) (fun _ => 2 * B)
      (fun x _ _ => by have h1 := hb (x, (N : Int)); have h2 := hb (x, -(N : Int) - 1); omega)
    rw [sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
    omega

private theorem sumBox2D_diff_pp_le (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(4 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 - 1)) N ∧
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 - 1)) N ≤ 4 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [sumBox2D_diff_pp]
  have hx1 := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y))
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hx2 := sumRange_le (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hy1 := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
    (fun x => φ (x - 1, (N : Int)) - φ (x - 1, -(N : Int) - 1))
    (fun x _ _ => by have h1 := hb (x - 1, (N : Int)); have h2 := hb (x - 1, -(N : Int) - 1); omega)
  have hy2 := sumRange_le (-(N : Int)) (2 * N + 1)
    (fun x => φ (x - 1, (N : Int)) - φ (x - 1, -(N : Int) - 1)) (fun _ => 2 * B)
    (fun x _ _ => by have h1 := hb (x - 1, (N : Int)); have h2 := hb (x - 1, -(N : Int) - 1); omega)
  rw [sumRange_const] at hx1 hx2 hy1 hy2
  have hm : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  have hm' : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_neg, Int.mul_comm]
  have h4 : 4 * B * ((2 * N + 1 : Nat) : Int) = 2 * (2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]; omega
  omega

private theorem sumBox2D_diff_pm_le (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(4 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 + 1)) N ∧
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 + 1)) N ≤ 4 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [sumBox2D_diff_pm]
  have hx1 := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y))
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hx2 := sumRange_le (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hy1 := sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
    (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1))
    (fun x _ _ => by have h1 := hb (x - 1, -(N : Int)); have h2 := hb (x - 1, (N : Int) + 1); omega)
  have hy2 := sumRange_le (-(N : Int)) (2 * N + 1)
    (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) (fun _ => 2 * B)
    (fun x _ _ => by have h1 := hb (x - 1, -(N : Int)); have h2 := hb (x - 1, (N : Int) + 1); omega)
  rw [sumRange_const] at hx1 hx2 hy1 hy2
  have hm : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  have hm' : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_neg, Int.mul_comm]
  have h4 : 4 * B * ((2 * N + 1 : Nat) : Int) = 2 * (2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]; omega
  omega

/-! 桥接引理：将 `Density.lean` 中的 `countInBox` 精确化归为 `sumBox2D` 示性函数之和。 -/
section CountBridge
open Classical

private theorem countList_append (P : Coord → Prop) (A B : List Coord) :
    countList P (A ++ B) = countList P A + countList P B := by
  induction A with
  | nil => simp [countList]
  | cons a as ih => simp only [List.cons_append, countList, ih]; omega

private theorem countList_map_range (P : Coord → Prop) (a : Int) (f : Int → Coord) (m : Nat) :
    (countList P ((List.range m).map (fun i : Nat => f (a + (i : Int)))) : Int) =
    sumRange a m (fun z => if P (f z) then (1 : Int) else 0) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, countList_append]
    simp only [countList, Nat.add_zero, sumRange, Int.natCast_add, ih]
    by_cases h : P (f (a + (k : Int))) <;> simp [h]

private theorem sumBox2D_indicator_eq_countInBox_cl (P : Coord → Prop) (N : Nat) :
    sumBox2D (fun p => if P p then (1 : Int) else 0) N = (countInBox P N : Int) := by
  have hflat : ∀ (xs : List Int) (m : Nat),
      (countList P (xs.flatMap (fun x => (List.range m).map (fun j : Nat => (x, -(N : Int) + (j : Int))))) : Int) =
      (xs.foldl (fun acc x => acc + sumRange (-(N : Int)) m (fun y => if P (x, y) then (1 : Int) else 0)) 0) := by
    intro xs m
    have hfold : ∀ (l : List Int) (init : Int),
        l.foldl (fun acc x => acc + sumRange (-(N : Int)) m (fun y => if P (x, y) then (1 : Int) else 0)) init =
        init + (countList P (l.flatMap (fun x => (List.range m).map (fun j : Nat => (x, -(N : Int) + (j : Int))))) : Int) := by
      intro l
      induction l with
      | nil => intro init; simp [countList]
      | cons x xs' ih =>
        intro init
        simp only [List.foldl_cons, List.flatMap_cons, countList_append, Int.natCast_add]
        rw [ih, countList_map_range P (-(N : Int)) (fun y => (x, y)) m]
        omega
    have := hfold xs 0
    omega
  have hrange_fold : ∀ (m : Nat) (g : Int → Int),
      ((List.range m).map (fun i : Nat => -(N : Int) + (i : Int))).foldl (fun acc x => acc + g x) 0 =
      sumRange (-(N : Int)) m g := by
    intro m g
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, sumRange, ih]
  have hint : intRange N = (List.range (2 * N + 1)).map (fun i : Nat => -(N : Int) + (i : Int)) := by
    unfold intRange
    congr 1; funext i; omega
  unfold countInBox boxCoords sumBox2D
  rw [hint]
  have hmap : (fun (x : Int) => ((List.range (2 * N + 1)).map (fun i : Nat => -(N : Int) + (i : Int))).map (fun y => (x, y))) =
      (fun (x : Int) => (List.range (2 * N + 1)).map (fun j : Nat => (x, -(N : Int) + (j : Int)))) := by
    funext x
    rw [List.map_map]
    rfl
  rw [hmap, hflat, hrange_fold]

end CountBridge

private theorem sumBox2D_indicator_eq_countInBox (P : Coord → Prop) [∀ p, Decidable (P p)] (N : Nat) :
    sumBox2D (fun p => if P p then (1 : Int) else 0) N = (countInBox P N : Int) := by
  rw [← sumBox2D_indicator_eq_countInBox_cl P N]
  apply sumBox2D_congr
  intro p _
  by_cases h : P p <;> simp [h]

/-! ### 第二部分：纯 `3×3` 静物掩码抽象与合法性引理 -/

/-- 提取整数第 `i` 个二进制位（纯 GMP 除法/取模，内核常数时间）。 -/
private def bitK (n i : Nat) : Bool :=
  (n / 2 ^ i) % 2 == 1

private def b2n (b : Bool) : Nat := if b then 1 else 0

/-- 格点 `p` 周围 `3×3` 邻域的 9-比特掩码（位 `3*(dy+1) + (dx+1)` 对应 `p + (dx, dy)`）。 -/
def mask3x3 (g : Grid) (p : Coord) : Nat :=
  (if g (coordAdd p (-1, -1)) then 1 else 0) +
  (if g (coordAdd p ( 0, -1)) then 2 else 0) +
  (if g (coordAdd p ( 1, -1)) then 4 else 0) +
  (if g (coordAdd p (-1,  0)) then 8 else 0) +
  (if g (coordAdd p ( 0,  0)) then 16 else 0) +
  (if g (coordAdd p ( 1,  0)) then 32 else 0) +
  (if g (coordAdd p (-1,  1)) then 64 else 0) +
  (if g (coordAdd p ( 0,  1)) then 128 else 0) +
  (if g (coordAdd p ( 1,  1)) then 256 else 0)

private theorem mask3x3_lt (g : Grid) (p : Coord) : mask3x3 g p < 512 := by
  unfold mask3x3
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

private theorem bitK_mask3x3 (g : Grid) (p : Coord) :
    bitK (mask3x3 g p) 0 = g (coordAdd p (-1, -1)) ∧
    bitK (mask3x3 g p) 1 = g (coordAdd p ( 0, -1)) ∧
    bitK (mask3x3 g p) 2 = g (coordAdd p ( 1, -1)) ∧
    bitK (mask3x3 g p) 3 = g (coordAdd p (-1,  0)) ∧
    bitK (mask3x3 g p) 4 = g (coordAdd p ( 0,  0)) ∧
    bitK (mask3x3 g p) 5 = g (coordAdd p ( 1,  0)) ∧
    bitK (mask3x3 g p) 6 = g (coordAdd p (-1,  1)) ∧
    bitK (mask3x3 g p) 7 = g (coordAdd p ( 0,  1)) ∧
    bitK (mask3x3 g p) 8 = g (coordAdd p ( 1,  1)) := by
  unfold mask3x3 bitK
  generalize g (coordAdd p (-1, -1)) = b0
  generalize g (coordAdd p ( 0, -1)) = b1
  generalize g (coordAdd p ( 1, -1)) = b2
  generalize g (coordAdd p (-1,  0)) = b3
  generalize g (coordAdd p ( 0,  0)) = b4
  generalize g (coordAdd p ( 1,  0)) = b5
  generalize g (coordAdd p (-1,  1)) = b6
  generalize g (coordAdd p ( 0,  1)) = b7
  generalize g (coordAdd p ( 1,  1)) = b8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide

/-- 在 `3×3` 掩码 `m` 中，格点 `(x, y)`（`x, y ∈ {0, 1, 2}`）的框内活邻数（直接 9-分支纯算术）。 -/
private def inPatchNbrs (m : Nat) : Nat → Nat → Nat
  | 0, 0 => b2n (bitK m 1) + b2n (bitK m 3) + b2n (bitK m 4)
  | 1, 0 => b2n (bitK m 0) + b2n (bitK m 2) + b2n (bitK m 3) + b2n (bitK m 4) + b2n (bitK m 5)
  | 2, 0 => b2n (bitK m 1) + b2n (bitK m 4) + b2n (bitK m 5)
  | 0, 1 => b2n (bitK m 0) + b2n (bitK m 1) + b2n (bitK m 4) + b2n (bitK m 6) + b2n (bitK m 7)
  | 1, 1 => b2n (bitK m 0) + b2n (bitK m 1) + b2n (bitK m 2) + b2n (bitK m 3) +
            b2n (bitK m 5) + b2n (bitK m 6) + b2n (bitK m 7) + b2n (bitK m 8)
  | 2, 1 => b2n (bitK m 1) + b2n (bitK m 2) + b2n (bitK m 4) + b2n (bitK m 7) + b2n (bitK m 8)
  | 0, 2 => b2n (bitK m 3) + b2n (bitK m 4) + b2n (bitK m 7)
  | 1, 2 => b2n (bitK m 3) + b2n (bitK m 4) + b2n (bitK m 5) + b2n (bitK m 6) + b2n (bitK m 8)
  | 2, 2 => b2n (bitK m 4) + b2n (bitK m 5) + b2n (bitK m 7)
  | _, _ => 0

/-- `3×3` 静物局部合法性判别器（恰有 `259 / 512` 个合法掩码）：
    1. 中心满足静物规则（活格 2 或 3 邻，死格非 3 邻）；
    2. 框内每个活格在框内的活邻数均 `≤ 3`（因它在全平面中至多 3 个活邻）。 -/
def valid3x3 (m : Nat) : Bool :=
  let c := bitK m 4
  let cnt := inPatchNbrs m 1 1
  let centerOk := if c then (cnt == 2 || cnt == 3) else (cnt != 3)
  let noOvercrowd :=
    (!bitK m 0 || Nat.ble (inPatchNbrs m 0 0) 3) &&
    (!bitK m 1 || Nat.ble (inPatchNbrs m 1 0) 3) &&
    (!bitK m 2 || Nat.ble (inPatchNbrs m 2 0) 3) &&
    (!bitK m 3 || Nat.ble (inPatchNbrs m 0 1) 3) &&
    (!bitK m 4 || Nat.ble (inPatchNbrs m 1 1) 3) &&
    (!bitK m 5 || Nat.ble (inPatchNbrs m 2 1) 3) &&
    (!bitK m 6 || Nat.ble (inPatchNbrs m 0 2) 3) &&
    (!bitK m 7 || Nat.ble (inPatchNbrs m 1 2) 3) &&
    (!bitK m 8 || Nat.ble (inPatchNbrs m 2 2) 3)
  centerOk && noOvercrowd

private theorem stillLife_live_deg_bounds {g : Grid} (hstill : step g = g) (q : Coord)
    (hlive : g q = true) :
    liveNeighbors g q = 2 ∨ liveNeighbors g q = 3 := by
  have hq : step g q = true := by rw [hstill, hlive]
  unfold step at hq
  rw [hlive] at hq
  unfold lifeRule at hq
  cases hn : liveNeighbors g q with
  | zero => rw [hn] at hq; cases hq
  | succ n1 => cases n1 with
    | zero => rw [hn] at hq; cases hq
    | succ n2 => cases n2 with
      | zero => left; rfl
      | succ n3 => cases n3 with
        | zero => right; rfl
        | succ _ => rw [hn] at hq; cases hq

private theorem stillLife_dead_deg_ne3 {g : Grid} (hstill : step g = g) (q : Coord)
    (hdead : g q = false) :
    liveNeighbors g q ≠ 3 := by
  intro h3
  have hq : step g q = false := by rw [hstill, hdead]
  unfold step at hq
  rw [hdead, h3] at hq
  cases hq

/-- 对 `ℤ²` 上任意静物 `g` 与任意格点 `p`，其 `3×3` 掩码必满足 `valid3x3 (mask3x3 g p) = true`。 -/
theorem stillLife_valid3x3 {g : Grid} (hstill : step g = g) (p : Coord) :
    valid3x3 (mask3x3 g p) = true := by
  rcases bitK_mask3x3 g p with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hcoord : ∀ a b c d : Int,
      coordAdd (coordAdd p (a, b)) (c, d) = coordAdd p (a + c, b + d) := by
    intro a b c d; rcases p with ⟨px, py⟩
    apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  have hlive_le3 : ∀ dx dy : Int, g (coordAdd p (dx, dy)) = true →
      liveNeighbors g (coordAdd p (dx, dy)) ≤ 3 := by
    intro dx dy hl
    rcases stillLife_live_deg_bounds hstill (coordAdd p (dx, dy)) hl with h | h <;> omega
  have hbn : ∀ b : Bool, b2n b = boolToNat b := fun b => by cases b <;> rfl
  have hcenter_cnt : inPatchNbrs (mask3x3 g p) 1 1 = liveNeighbors g p := by
    unfold inPatchNbrs liveNeighbors
    rw [h0, h1, h2, h3, h5, h6, h7, h8]
    simp only [hbn]; omega
  have hcenterOk : (if bitK (mask3x3 g p) 4 then (inPatchNbrs (mask3x3 g p) 1 1 == 2 || inPatchNbrs (mask3x3 g p) 1 1 == 3)
      else (inPatchNbrs (mask3x3 g p) 1 1 != 3)) = true := by
    rw [h4, hcenter_cnt, coordAdd_zero]
    cases hgp : g p with
    | true =>
      rcases stillLife_live_deg_bounds hstill p hgp with h | h <;> simp [h]
    | false =>
      have hne := stillLife_dead_deg_ne3 hstill p hgp
      simp [hne]
  have hsub_le : ∀ (a b : Nat), a ≤ b → b ≤ 3 → Nat.ble a 3 = true := by
    intro a b h1 h2; exact Nat.ble_eq.mpr (Nat.le_trans h1 h2)
  have hb0 : (!bitK (mask3x3 g p) 0 || Nat.ble (inPatchNbrs (mask3x3 g p) 0 0) 3) = true := by
    rw [h0]; cases hv : g (coordAdd p (-1, -1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (-1, -1))) _ (hlive_le3 (-1) (-1) hv)
      unfold inPatchNbrs liveNeighbors
      rw [h1, h3, h4]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb1 : (!bitK (mask3x3 g p) 1 || Nat.ble (inPatchNbrs (mask3x3 g p) 1 0) 3) = true := by
    rw [h1]; cases hv : g (coordAdd p (0, -1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (0, -1))) _ (hlive_le3 0 (-1) hv)
      unfold inPatchNbrs liveNeighbors
      rw [h0, h2, h3, h4, h5]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb2 : (!bitK (mask3x3 g p) 2 || Nat.ble (inPatchNbrs (mask3x3 g p) 2 0) 3) = true := by
    rw [h2]; cases hv : g (coordAdd p (1, -1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (1, -1))) _ (hlive_le3 1 (-1) hv)
      unfold inPatchNbrs liveNeighbors
      rw [h1, h4, h5]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb3 : (!bitK (mask3x3 g p) 3 || Nat.ble (inPatchNbrs (mask3x3 g p) 0 1) 3) = true := by
    rw [h3]; cases hv : g (coordAdd p (-1, 0)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (-1, 0))) _ (hlive_le3 (-1) 0 hv)
      unfold inPatchNbrs liveNeighbors
      rw [h0, h1, h4, h6, h7]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb4 : (!bitK (mask3x3 g p) 4 || Nat.ble (inPatchNbrs (mask3x3 g p) 1 1) 3) = true := by
    rw [h4, hcenter_cnt, coordAdd_zero]
    cases hv : g p with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have hle := hlive_le3 0 0 (by simpa [coordAdd_zero] using hv)
      rw [coordAdd_zero] at hle
      exact Nat.ble_eq.mpr hle
  have hb5 : (!bitK (mask3x3 g p) 5 || Nat.ble (inPatchNbrs (mask3x3 g p) 2 1) 3) = true := by
    rw [h5]; cases hv : g (coordAdd p (1, 0)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (1, 0))) _ (hlive_le3 1 0 hv)
      unfold inPatchNbrs liveNeighbors
      rw [h1, h2, h4, h7, h8]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb6 : (!bitK (mask3x3 g p) 6 || Nat.ble (inPatchNbrs (mask3x3 g p) 0 2) 3) = true := by
    rw [h6]; cases hv : g (coordAdd p (-1, 1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (-1, 1))) _ (hlive_le3 (-1) 1 hv)
      unfold inPatchNbrs liveNeighbors
      rw [h3, h4, h7]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb7 : (!bitK (mask3x3 g p) 7 || Nat.ble (inPatchNbrs (mask3x3 g p) 1 2) 3) = true := by
    rw [h7]; cases hv : g (coordAdd p (0, 1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (0, 1))) _ (hlive_le3 0 1 hv)
      unfold inPatchNbrs liveNeighbors
      rw [h3, h4, h5, h6, h8]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  have hb8 : (!bitK (mask3x3 g p) 8 || Nat.ble (inPatchNbrs (mask3x3 g p) 2 2) 3) = true := by
    rw [h8]; cases hv : g (coordAdd p (1, 1)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      apply hsub_le _ (liveNeighbors g (coordAdd p (1, 1))) _ (hlive_le3 1 1 hv)
      unfold inPatchNbrs liveNeighbors
      rw [h4, h5, h7]; simp only [hcoord, hbn, Int.reduceAdd, Int.reduceNeg]; omega
  unfold valid3x3
  simp only [hcenterOk, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, Bool.and_true]

/-! ### 第三部分：Elkies (1998) 静物密度上界 `ρ(S) ≤ 1/2`（纯 3×3 局部、分母 16 放电证书） -/

/-- Elkies 分母-16 正交边流函数（11 个非零权中的正交部分）：
    参数 `(c0, c1, u1, u2, v1, v2)` 表示中心 `c0`、邻格 `c1` 及垂直两侧的 4 个共享邻格。 -/
private def elkiesOrthFlow (c0 c1 u1 u2 v1 v2 : Bool) : Int :=
  let sc := b2n u1 + b2n u2
  let sn := b2n v1 + b2n v2
  if c0 != c1 then
    let a := if c0 then sc else sn
    let b := if c0 then sn else sc
    let w : Int :=
      if a == 0 && b == 0 then 2
      else if a == 0 && b == 1 then 3
      else if a == 1 && b == 0 then 1
      else if a == 1 && b == 1 then (if u1 == v1 then 1 else 2)
      else if a == 1 && b == 2 then -2
      else 0
    if c0 then w else -w
  else
    if sc == sn then 0
    else
      let sgn : Int := if sc > sn then 1 else -1
      let hi := if sc > sn then sc else sn
      let lo := if sc > sn then sn else sc
      let w : Int :=
        if c0 then (if hi == 1 && lo == 0 then -2 else 0)
        else (if hi == 2 && lo == 1 then -1 else 0)
      sgn * w

/-- Elkies 分母-16 对角边流函数（`k ∈ {0, 1, 2}` 为两个公共正交邻格中的活格数）。 -/
private def elkiesDiagFlow (c0 c1 a1 a2 : Bool) : Int :=
  if c0 == c1 then 0
  else
    let w : Int := if a1 && a2 then 4 else 2
    if c0 then w else -w

private theorem elkiesOrthFlow_antisym (c0 c1 u1 u2 v1 v2 : Bool) :
    elkiesOrthFlow c0 c1 u1 u2 v1 v2 + elkiesOrthFlow c1 c0 v2 v1 u2 u1 = 0 := by
  cases c0 <;> cases c1 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl

private theorem elkiesDiagFlow_antisym (c0 c1 a1 a2 : Bool) :
    elkiesDiagFlow c0 c1 a1 a2 + elkiesDiagFlow c1 c0 a2 a1 = 0 := by
  cases c0 <;> cases c1 <;> cases a1 <;> cases a2 <;> rfl

private theorem elkiesOrthFlow_bound (c0 c1 u1 u2 v1 v2 : Bool) :
    -3 ≤ elkiesOrthFlow c0 c1 u1 u2 v1 v2 ∧ elkiesOrthFlow c0 c1 u1 u2 v1 v2 ≤ 3 := by
  cases c0 <;> cases c1 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide

private theorem elkiesDiagFlow_bound (c0 c1 a1 a2 : Bool) :
    -4 ≤ elkiesDiagFlow c0 c1 a1 a2 ∧ elkiesDiagFlow c0 c1 a1 a2 ≤ 4 := by
  cases c0 <;> cases c1 <;> cases a1 <;> cases a2 <;> decide

/-- 在 9-比特掩码 `m` 上直接计算中心 8 个方向的总净流出量（分母 16）。 -/
private def elkiesOutflowMask (m : Nat) : Int :=
  let b0 := bitK m 0; let b1 := bitK m 1; let b2 := bitK m 2
  let b3 := bitK m 3; let b4 := bitK m 4; let b5 := bitK m 5
  let b6 := bitK m 6; let b7 := bitK m 7; let b8 := bitK m 8
  -- (+1, 0): u=(0,1),(0,-1)=(b7,b1); v=(1,1),(1,-1)=(b8,b2)
  elkiesOrthFlow b4 b5 b7 b1 b8 b2 +
  -- (-1, 0): u=(0,-1),(0,1)=(b1,b7); v=(-1,-1),(-1,1)=(b0,b6)
  elkiesOrthFlow b4 b3 b1 b7 b0 b6 +
  -- (0, +1): u=(-1,0),(1,0)=(b3,b5); v=(-1,1),(1,1)=(b6,b8)
  elkiesOrthFlow b4 b7 b3 b5 b6 b8 +
  -- (0, -1): u=(1,0),(-1,0)=(b5,b3); v=(1,-1),(-1,-1)=(b2,b0)
  elkiesOrthFlow b4 b1 b5 b3 b2 b0 +
  -- (+1, +1), (+1, -1), (-1, +1), (-1, -1)
  elkiesDiagFlow b4 b8 b5 b7 +
  elkiesDiagFlow b4 b2 b5 b1 +
  elkiesDiagFlow b4 b6 b3 b7 +
  elkiesDiagFlow b4 b0 b3 b1

/-- 纯内核穷举验证：全部 259 个合法 `3×3` 静物掩码的最终电荷均 `≤ 8`（即 `≤ 8/16 = 1/2`）！ -/
private def checkElkiesChunk (lo n : Nat) : Bool :=
  (List.range n).all fun d =>
    let m := lo + d
    !valid3x3 m || decide ((if bitK m 4 then (16 : Int) else 0) - elkiesOutflowMask m ≤ 8)

private theorem checkElkies_c0 : checkElkiesChunk 0   128 = true := by decide
private theorem checkElkies_c1 : checkElkiesChunk 128 128 = true := by decide
private theorem checkElkies_c2 : checkElkiesChunk 256 128 = true := by decide
private theorem checkElkies_c3 : checkElkiesChunk 384 128 = true := by decide

private theorem elkies_local_discharge_mask (m : Nat) (hlt : m < 512) (hv : valid3x3 m = true) :
    (if bitK m 4 then (16 : Int) else 0) - elkiesOutflowMask m ≤ 8 := by
  have hall : (!valid3x3 m || decide ((if bitK m 4 then (16 : Int) else 0) - elkiesOutflowMask m ≤ 8)) = true := by
    by_cases h0 : m < 128
    · simpa using List.all_eq_true.mp checkElkies_c0 m (List.mem_range.mpr h0)
    · by_cases h1 : m < 256
      · have heq : 128 + (m - 128) = m := by omega
        simpa [heq] using List.all_eq_true.mp checkElkies_c1 (m - 128) (List.mem_range.mpr (by omega))
      · by_cases h2 : m < 384
        · have heq : 256 + (m - 256) = m := by omega
          simpa [heq] using List.all_eq_true.mp checkElkies_c2 (m - 256) (List.mem_range.mpr (by omega))
        · have heq : 384 + (m - 384) = m := by omega
          simpa [heq] using List.all_eq_true.mp checkElkies_c3 (m - 384) (List.mem_range.mpr (by omega))
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  exact hall

/-- 格点 `p` 沿四个正方向发射的 Elkies 边流。 -/
private def elkiesFlowE (g : Grid) (p : Coord) : Int :=
  elkiesOrthFlow (g p) (g (coordAdd p (1, 0)))
    (g (coordAdd p (0, 1))) (g (coordAdd p (0, -1)))
    (g (coordAdd p (1, 1))) (g (coordAdd p (1, -1)))

private def elkiesFlowN (g : Grid) (p : Coord) : Int :=
  elkiesOrthFlow (g p) (g (coordAdd p (0, 1)))
    (g (coordAdd p (-1, 0))) (g (coordAdd p (1, 0)))
    (g (coordAdd p (-1, 1))) (g (coordAdd p (1, 1)))

private def elkiesFlowNE (g : Grid) (p : Coord) : Int :=
  elkiesDiagFlow (g p) (g (coordAdd p (1, 1)))
    (g (coordAdd p (1, 0))) (g (coordAdd p (0, 1)))

private def elkiesFlowSE (g : Grid) (p : Coord) : Int :=
  elkiesDiagFlow (g p) (g (coordAdd p (1, -1)))
    (g (coordAdd p (1, 0))) (g (coordAdd p (0, -1)))

/-- 格点 `p` 处的总流出量 `elkiesOutflowMask (mask3x3 g p)` 精确等于四个方向的裂项差分和！ -/
private theorem elkiesOutflow_eq_diffs (g : Grid) (p : Coord) :
    elkiesOutflowMask (mask3x3 g p) =
      (elkiesFlowE g p - elkiesFlowE g (p.1 - 1, p.2)) +
      (elkiesFlowN g p - elkiesFlowN g (p.1, p.2 - 1)) +
      (elkiesFlowNE g p - elkiesFlowNE g (p.1 - 1, p.2 - 1)) +
      (elkiesFlowSE g p - elkiesFlowSE g (p.1 - 1, p.2 + 1)) := by
  rcases bitK_mask3x3 g p with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases p with ⟨px, py⟩
  have h00 : coordAdd (px, py) (0, 0) = (px, py) := coordAdd_zero (px, py)
  rw [h00] at h4
  unfold elkiesOutflowMask elkiesFlowE elkiesFlowN elkiesFlowNE elkiesFlowSE
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have ha1 : elkiesOrthFlow (g (px, py)) (g (coordAdd (px, py) (-1, 0)))
      (g (coordAdd (px, py) (0, -1))) (g (coordAdd (px, py) (0, 1)))
      (g (coordAdd (px, py) (-1, -1))) (g (coordAdd (px, py) (-1, 1))) =
      -elkiesOrthFlow (g (px - 1, py)) (g (coordAdd (px - 1, py) (1, 0)))
        (g (coordAdd (px - 1, py) (0, 1))) (g (coordAdd (px - 1, py) (0, -1)))
        (g (coordAdd (px - 1, py) (1, 1))) (g (coordAdd (px - 1, py) (1, -1))) := by
    have he := elkiesOrthFlow_antisym (g (px, py)) (g (px - 1, py))
      (g (px, py - 1)) (g (px, py + 1)) (g (px - 1, py - 1)) (g (px - 1, py + 1))
    have hc1 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px, py) (-1, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py) (1, 0) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc7 : coordAdd (px - 1, py) (0, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc8 : coordAdd (px - 1, py) (0, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc9 : coordAdd (px - 1, py) (1, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc10 : coordAdd (px - 1, py) (1, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]; omega
  have ha2 : elkiesOrthFlow (g (px, py)) (g (coordAdd (px, py) (0, -1)))
      (g (coordAdd (px, py) (1, 0))) (g (coordAdd (px, py) (-1, 0)))
      (g (coordAdd (px, py) (1, -1))) (g (coordAdd (px, py) (-1, -1))) =
      -elkiesOrthFlow (g (px, py - 1)) (g (coordAdd (px, py - 1) (0, 1)))
        (g (coordAdd (px, py - 1) (-1, 0))) (g (coordAdd (px, py - 1) (1, 0)))
        (g (coordAdd (px, py - 1) (-1, 1))) (g (coordAdd (px, py - 1) (1, 1))) := by
    have he := elkiesOrthFlow_antisym (g (px, py)) (g (px, py - 1))
      (g (px + 1, py)) (g (px - 1, py)) (g (px + 1, py - 1)) (g (px - 1, py - 1))
    have hc1 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (1, 0) = (px + 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px, py) (1, -1) = (px + 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px, py - 1) (0, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc7 : coordAdd (px, py - 1) (-1, 0) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc8 : coordAdd (px, py - 1) (1, 0) = (px + 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc9 : coordAdd (px, py - 1) (-1, 1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc10 : coordAdd (px, py - 1) (1, 1) = (px + 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]; omega
  have ha3 : elkiesDiagFlow (g (px, py)) (g (coordAdd (px, py) (-1, -1)))
      (g (coordAdd (px, py) (-1, 0))) (g (coordAdd (px, py) (0, -1))) =
      -elkiesDiagFlow (g (px - 1, py - 1)) (g (coordAdd (px - 1, py - 1) (1, 1)))
        (g (coordAdd (px - 1, py - 1) (1, 0))) (g (coordAdd (px - 1, py - 1) (0, 1))) := by
    have he := elkiesDiagFlow_antisym (g (px, py)) (g (px - 1, py - 1)) (g (px - 1, py)) (g (px, py - 1))
    have hc1 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px - 1, py - 1) (1, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px - 1, py - 1) (1, 0) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py - 1) (0, 1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6]; omega
  have ha4 : elkiesDiagFlow (g (px, py)) (g (coordAdd (px, py) (-1, 1)))
      (g (coordAdd (px, py) (-1, 0))) (g (coordAdd (px, py) (0, 1))) =
      -elkiesDiagFlow (g (px - 1, py + 1)) (g (coordAdd (px - 1, py + 1) (1, -1)))
        (g (coordAdd (px - 1, py + 1) (1, 0))) (g (coordAdd (px - 1, py + 1) (0, -1))) := by
    have he := elkiesDiagFlow_antisym (g (px, py)) (g (px - 1, py + 1)) (g (px - 1, py)) (g (px, py + 1))
    have hc1 : coordAdd (px, py) (-1, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px - 1, py + 1) (1, -1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px - 1, py + 1) (1, 0) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py + 1) (0, -1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6]; omega
  rw [ha1, ha2, ha3, ha4]; omega

/-- **主定理 1（Elkies 1998 普遍静物密度上界 `ρ(S) ≤ 1/2` — 零周期性假设）**：
    对 `ℤ²` 上**任意**静物 `g`（`step g = g`，无需任何周期性或有限支撑假设）与任意正方形盒 `[-N, N]²`：
    `16 * |S ∩ [-N, N]²| ≤ 8 * (2*N + 1)² + 44 * (2*N + 1)`，
    从而 `2 * |S ∩ [-N, N]²| ≤ (2*N + 1)² + 6 * (2*N + 1)`！ -/
theorem stillLife_density_le_half_box (g : Grid) (hstill : step g = g) (N : Nat) :
    16 * countInBox (fun p => g p = true) N ≤
      8 * ((2 * N + 1) * (2 * N + 1)) + 44 * (2 * N + 1) ∧
    2 * countInBox (fun p => g p = true) N ≤
      (2 * N + 1) * (2 * N + 1) + 6 * (2 * N + 1) := by
  have hpt : ∀ p : Coord,
      16 * (if g p = true then (1 : Int) else 0) ≤ 8 + elkiesOutflowMask (mask3x3 g p) := by
    intro p
    have hloc := elkies_local_discharge_mask (mask3x3 g p) (mask3x3_lt g p) (stillLife_valid3x3 hstill p)
    have hb4 := (bitK_mask3x3 g p).2.2.2.2.1
    rw [coordAdd_zero] at hb4
    rw [hb4] at hloc
    cases hgp : g p <;> simp [hgp] at hloc ⊢ <;> omega
  have hsum := sumBox2D_le _ _ N (fun p _ => hpt p)
  rw [sumBox2D_mul_const, sumBox2D_indicator_eq_countInBox, sumBox2D_add, sumBox2D_const] at hsum
  have hout : sumBox2D (fun p => elkiesOutflowMask (mask3x3 g p)) N ≤ 44 * ((2 * N + 1 : Nat) : Int) := by
    have heq : (fun p => elkiesOutflowMask (mask3x3 g p)) =
        (fun p => ((elkiesFlowE g p - elkiesFlowE g (p.1 - 1, p.2)) +
                   (elkiesFlowN g p - elkiesFlowN g (p.1, p.2 - 1))) +
                  ((elkiesFlowNE g p - elkiesFlowNE g (p.1 - 1, p.2 - 1)) +
                   (elkiesFlowSE g p - elkiesFlowSE g (p.1 - 1, p.2 + 1)))) := by
      funext p; rw [elkiesOutflow_eq_diffs]; omega
    rw [heq, sumBox2D_add, sumBox2D_add, sumBox2D_add]
    have hE := (sumBox2D_diff_x_le (elkiesFlowE g) 3 N (fun p => elkiesOrthFlow_bound _ _ _ _ _ _)).2
    have hN := (sumBox2D_diff_y_le (elkiesFlowN g) 3 N (fun p => elkiesOrthFlow_bound _ _ _ _ _ _)).2
    have hNE := (sumBox2D_diff_pp_le (elkiesFlowNE g) 4 N (fun p => elkiesDiagFlow_bound _ _ _ _)).2
    have hSE := (sumBox2D_diff_pm_le (elkiesFlowSE g) 4 N (fun p => elkiesDiagFlow_bound _ _ _ _)).2
    omega
  have hM : ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * 8) =
      8 * (((2 * N + 1) * (2 * N + 1) : Nat) : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm _ 8]
  have h1 : 16 * countInBox (fun p => g p = true) N ≤
      8 * ((2 * N + 1) * (2 * N + 1)) + 44 * (2 * N + 1) := by
    omega
  exact ⟨h1, by omega⟩

/-- **推论（无周期性假设：任何静物均不可能具有严格大于 `1/2` 的下密度）**：
    对任意静物 `g` 与任意分数 `a / b > 1 / 2`（即 `b > 0 ∧ 2 * a > b`），
    存在有限尺度 `N`，使 `|S ∩ [-N, N]²| / (2*N+1)² < a / b`（即不存在一致 `≥ a/b` 的渐近下密度）。 -/
theorem stillLife_no_density_gt_half (g : Grid) (hstill : step g = g)
    (a b : Nat) (hb : b > 0) (hgt : 2 * a > b) :
    ∀ N₀ : Nat, ∃ N : Nat, N ≥ N₀ ∧
      b * countInBox (fun p => g p = true) N < a * ((2 * N + 1) * (2 * N + 1)) := by
  intro N₀
  let N : Nat := N₀ + 3 * b + 1
  refine ⟨N, by omega, ?_⟩
  have hbound := (stillLife_density_le_half_box g hstill N).2
  have hmul : b * (2 * countInBox (fun p => g p = true) N) ≤
      b * ((2 * N + 1) * (2 * N + 1) + 6 * (2 * N + 1)) := Nat.mul_le_mul_left b hbound
  have h2a : 2 * a ≥ b + 1 := by omega
  have hstrict : b * ((2 * N + 1) * (2 * N + 1) + 6 * (2 * N + 1)) <
      (b + 1) * ((2 * N + 1) * (2 * N + 1)) := by
    rw [Nat.mul_add, Nat.add_mul b 1, Nat.one_mul]
    have h6b : b * (6 * (2 * N + 1)) < (2 * N + 1) * (2 * N + 1) := by
      have h1 : 6 * b < 2 * N + 1 := by dsimp only [N]; omega
      have h2 : b * (6 * (2 * N + 1)) = (6 * b) * (2 * N + 1) := by
        rw [Nat.mul_comm b, Nat.mul_assoc, Nat.mul_comm (2 * N + 1) b, ← Nat.mul_assoc]
      rw [h2]
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    exact Nat.add_lt_add_left h6b _
  have hle2 : (b + 1) * ((2 * N + 1) * (2 * N + 1)) ≤ 2 * a * ((2 * N + 1) * (2 * N + 1)) :=
    Nat.mul_le_mul_right _ h2a
  have hlt2 : 2 * (b * countInBox (fun p => g p = true) N) <
      2 * (a * ((2 * N + 1) * (2 * N + 1))) := by
    have hcomm1 : 2 * (b * countInBox (fun p => g p = true) N) =
        b * (2 * countInBox (fun p => g p = true) N) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]
    have hcomm2 : 2 * (a * ((2 * N + 1) * (2 * N + 1))) =
        2 * a * ((2 * N + 1) * (2 * N + 1)) := by
      rw [← Nat.mul_assoc]
    rw [hcomm1, hcomm2]
    exact Nat.lt_of_le_of_lt hmul (Nat.lt_of_lt_of_le hstrict hle2)
  omega

/-! ### 第四部分：普遍 1 步脆弱度锐下界 `φ₁(S) ≥ ρ(S)`（分母 4 放电证书 + 双极端取等见证） -/

/-- 格点 `q` 是格局 `g` 的 **1 步脆弱格点**：翻转 `q` 后一步演化即偏离 `step g`。 -/
def IsFragile1 (g : Grid) (q : Coord) : Prop :=
  step (flipCell g q) ≠ step g

private theorem step_flip_eq_outside (g : Grid) (q r : Coord)
    (hout : ¬ InBox 1 (coordSub r q)) :
    step (flipCell g q) r = step g r := by
  have hne : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      coordAdd r (dx, dy) ≠ q := by
    intro dx dy hx1 hx2 hy1 hy2 heq
    apply hout
    rcases r with ⟨rx, ry⟩; rcases q with ⟨qx, qy⟩
    simp only [coordAdd, Prod.mk.injEq] at heq
    simp only [InBox, coordSub]
    omega
  have hself : r ≠ q := by
    have := hne 0 0 (by omega) (by omega) (by omega) (by omega)
    simpa [coordAdd_zero] using this
  unfold step liveNeighbors flipCell
  simp only [hself,
    hne (-1) (-1) (by omega) (by omega) (by omega) (by omega),
    hne (-1) 0 (by omega) (by omega) (by omega) (by omega),
    hne (-1) 1 (by omega) (by omega) (by omega) (by omega),
    hne 0 (-1) (by omega) (by omega) (by omega) (by omega),
    hne 0 1 (by omega) (by omega) (by omega) (by omega),
    hne 1 (-1) (by omega) (by omega) (by omega) (by omega),
    hne 1 0 (by omega) (by omega) (by omega) (by omega),
    hne 1 1 (by omega) (by omega) (by omega) (by omega),
    ↓reduceIte]

/-- 辅助引理：若 `p` 是 `q` 的 8-邻格（`p = q + δ`），翻转 `q` 使 `p` 的活邻数精确增减 `1`。 -/
private theorem liveNeighbors_flip_nbr (g : Grid) (q p : Coord)
    (hdiff : InBox 1 (coordSub p q)) (hne : p ≠ q) :
    liveNeighbors (flipCell g q) p =
      if g q then liveNeighbors g p - 1 else liveNeighbors g p + 1 := by
  rcases q with ⟨qx, qy⟩; rcases p with ⟨px, py⟩
  simp only [InBox, coordSub] at hdiff
  have hdx : qx - px = -1 ∨ qx - px = 0 ∨ qx - px = 1 := by omega
  have hdy : qy - py = -1 ∨ qy - py = 0 ∨ qy - py = 1 := by omega
  have hneq : ∀ a b c d : Int, (a ≠ c ∨ b ≠ d) → (px + a, py + b) ≠ (px + c, py + d) := by
    intro a b c d h heq; simp only [Prod.mk.injEq] at heq; omega
  rcases hdx with hx | hx | hx <;> rcases hdy with hy | hy | hy
  · have hq : (qx, qy) = (px + (-1), py + (-1)) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) 0 (-1) (-1) (Or.inr (by omega)), hneq (-1) 1 (-1) (-1) (Or.inr (by omega)),
      hneq 0 (-1) (-1) (-1) (Or.inl (by omega)), hneq 0 1 (-1) (-1) (Or.inl (by omega)),
      hneq 1 (-1) (-1) (-1) (Or.inl (by omega)), hneq 1 0 (-1) (-1) (Or.inl (by omega)),
      hneq 1 1 (-1) (-1) (Or.inl (by omega))]
    cases g (px + -1, py + -1) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + (-1), py + 0) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) (-1) 0 (Or.inr (by omega)), hneq (-1) 1 (-1) 0 (Or.inr (by omega)),
      hneq 0 (-1) (-1) 0 (Or.inl (by omega)), hneq 0 1 (-1) 0 (Or.inl (by omega)),
      hneq 1 (-1) (-1) 0 (Or.inl (by omega)), hneq 1 0 (-1) 0 (Or.inl (by omega)),
      hneq 1 1 (-1) 0 (Or.inl (by omega))]
    cases g (px + -1, py + 0) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + (-1), py + 1) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) (-1) 1 (Or.inr (by omega)), hneq (-1) 0 (-1) 1 (Or.inr (by omega)),
      hneq 0 (-1) (-1) 1 (Or.inl (by omega)), hneq 0 1 (-1) 1 (Or.inl (by omega)),
      hneq 1 (-1) (-1) 1 (Or.inl (by omega)), hneq 1 0 (-1) 1 (Or.inl (by omega)),
      hneq 1 1 (-1) 1 (Or.inl (by omega))]
    cases g (px + -1, py + 1) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + 0, py + (-1)) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) 0 (-1) (Or.inl (by omega)), hneq (-1) 0 0 (-1) (Or.inl (by omega)),
      hneq (-1) 1 0 (-1) (Or.inl (by omega)), hneq 0 1 0 (-1) (Or.inr (by omega)),
      hneq 1 (-1) 0 (-1) (Or.inl (by omega)), hneq 1 0 0 (-1) (Or.inl (by omega)),
      hneq 1 1 0 (-1) (Or.inl (by omega))]
    cases g (px + 0, py + -1) <;> simp [boolToNat] <;> omega
  · exfalso; apply hne; apply Prod.ext <;> omega
  · have hq : (qx, qy) = (px + 0, py + 1) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) 0 1 (Or.inl (by omega)), hneq (-1) 0 0 1 (Or.inl (by omega)),
      hneq (-1) 1 0 1 (Or.inl (by omega)), hneq 0 (-1) 0 1 (Or.inr (by omega)),
      hneq 1 (-1) 0 1 (Or.inl (by omega)), hneq 1 0 0 1 (Or.inl (by omega)),
      hneq 1 1 0 1 (Or.inl (by omega))]
    cases g (px + 0, py + 1) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + 1, py + (-1)) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) 1 (-1) (Or.inl (by omega)), hneq (-1) 0 1 (-1) (Or.inl (by omega)),
      hneq (-1) 1 1 (-1) (Or.inl (by omega)), hneq 0 (-1) 1 (-1) (Or.inl (by omega)),
      hneq 0 1 1 (-1) (Or.inl (by omega)), hneq 1 0 1 (-1) (Or.inr (by omega)),
      hneq 1 1 1 (-1) (Or.inr (by omega))]
    cases g (px + 1, py + -1) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + 1, py + 0) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) 1 0 (Or.inl (by omega)), hneq (-1) 0 1 0 (Or.inl (by omega)),
      hneq (-1) 1 1 0 (Or.inl (by omega)), hneq 0 (-1) 1 0 (Or.inl (by omega)),
      hneq 0 1 1 0 (Or.inl (by omega)), hneq 1 (-1) 1 0 (Or.inr (by omega)),
      hneq 1 1 1 0 (Or.inr (by omega))]
    cases g (px + 1, py + 0) <;> simp [boolToNat] <;> omega
  · have hq : (qx, qy) = (px + 1, py + 1) := by apply Prod.ext <;> omega
    rw [hq]; unfold liveNeighbors flipCell coordAdd
    simp only [↓reduceIte,
      hneq (-1) (-1) 1 1 (Or.inl (by omega)), hneq (-1) 0 1 1 (Or.inl (by omega)),
      hneq (-1) 1 1 1 (Or.inl (by omega)), hneq 0 (-1) 1 1 (Or.inl (by omega)),
      hneq 0 1 1 1 (Or.inl (by omega)), hneq 1 (-1) 1 1 (Or.inr (by omega)),
      hneq 1 0 1 1 (Or.inr (by omega))]
    cases g (px + 1, py + 1) <;> simp [boolToNat] <;> omega

private theorem liveNeighbors_flip_self' (g : Grid) (p : Coord) :
    liveNeighbors (flipCell g p) p = liveNeighbors g p := by
  have hne : ∀ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) → coordAdd p (dx, dy) ≠ p := by
    intro dx dy h heq
    rcases p with ⟨px, py⟩; simp only [coordAdd, Prod.mk.injEq] at heq; omega
  simp only [liveNeighbors, flipCell,
    hne (-1) (-1) (Or.inl (by omega)), hne (-1) 0 (Or.inl (by omega)), hne (-1) 1 (Or.inl (by omega)),
    hne 0 (-1) (Or.inr (by omega)), hne 0 1 (Or.inr (by omega)),
    hne 1 (-1) (Or.inl (by omega)), hne 1 0 (Or.inl (by omega)), hne 1 1 (Or.inl (by omega)),
    ↓reduceIte]

/-- 在任意静物中，所有 2-邻活格 `S₂` 必然 1 步脆弱（翻转自身后死亡）。 -/
private theorem stillLife_S2_isFragile1 {g : Grid} (hstill : step g = g) {p : Coord}
    (hlive : g p = true) (hdeg : liveNeighbors g p = 2) :
    IsFragile1 g p := by
  intro heq
  have hp := congrFun heq p
  rw [hstill, hlive] at hp
  unfold step at hp
  rw [liveNeighbors_flip_self', hdeg] at hp
  simp only [flipCell, ↓reduceIte, hlive, Bool.not_true] at hp
  cases hp

/-- 在任意静物中，凡有 3-邻活邻 `u ∈ S₃` 的死格 `q` 必然 1 步脆弱（翻转 `q` 使 `u` 过度拥挤致死）。 -/
private theorem stillLife_dead_adj_S3_isFragile1 {g : Grid} (hstill : step g = g) {q u : Coord}
    (hdead : g q = false) (hdiff : InBox 1 (coordSub u q)) (hne : u ≠ q)
    (hu_live : g u = true) (hu_deg : liveNeighbors g u = 3) :
    IsFragile1 g q := by
  intro heq
  have hu := congrFun heq u
  rw [hstill, hu_live] at hu
  unfold step at hu
  rw [liveNeighbors_flip_nbr g q u hdiff hne, hdead, hu_deg] at hu
  simp only [flipCell, hne, ↓reduceIte, hu_live] at hu
  cases hu

/-- 在任意静物中，凡有 2-邻活邻 `u ∈ S₂` 的活格 `q` 必然 1 步脆弱（翻转 `q` 使 `u` 孤独致死）。 -/
private theorem stillLife_live_adj_S2_isFragile1 {g : Grid} (hstill : step g = g) {q u : Coord}
    (hlive : g q = true) (hdiff : InBox 1 (coordSub u q)) (hne : u ≠ q)
    (hu_live : g u = true) (hu_deg : liveNeighbors g u = 2) :
    IsFragile1 g q := by
  intro heq
  have hu := congrFun heq u
  rw [hstill, hu_live] at hu
  unfold step at hu
  rw [liveNeighbors_flip_nbr g q u hdiff hne, hlive, hu_deg] at hu
  simp only [flipCell, hne, ↓reduceIte, hu_live] at hu
  cases hu

/-- 判别格点 `p` 是否属于 `S₃`（活且恰好有 3 个活邻）。 -/
private def isS3 (g : Grid) (p : Coord) : Bool :=
  g p && (liveNeighbors g p == 3)

/-- 锐下界 `φ₁(S) ≥ ρ(S)` 的分母-4 正交 LD 权重表（仅 7 个非零 LD 权，全非负）。 -/
private def fragLDOrthWeight (a b : Nat) (sameSide : Bool) : Int :=
  if a == 0 && b == 0 then 2
  else if a == 0 && b == 1 then 2
  else if a == 1 && b == 0 then 1
  else if a == 1 && b == 1 then (if sameSide then 2 else 1)
  else if a == 2 && b == 1 then 1
  else 0

/-- 锐下界 `φ₁(S) ≥ ρ(S)` 的分母-4 对角 LD 权重表（`k = 1` 时为 `1`，其余为 `0`）。 -/
private def fragLDDiagWeight (a1 a2 : Bool) : Int :=
  if a1 != a2 then 1 else 0

/-- 锐下界 `φ₁(S) ≥ ρ(S)` 的正交边流函数（分母 4）：
    1. `S₃ ↔ Dead` 边：从 `S₃` 指向死格的 `fragLDOrthWeight ≥ 0`；
    2. `S₃ ↔ S₃` 边：当侧向活邻数为 `2 > 0` 时流 `+2`，`0 < 2` 时流 `-2`；
    3. 其余一切边（包括含 `S₂` 的边、死-死边）：流恒为 `0`。 -/
private def fragOrthFlow (c0 s0 c1 s1 u1 u2 v1 v2 : Bool) : Int :=
  let sc := b2n u1 + b2n u2
  let sn := b2n v1 + b2n v2
  if s0 && !c1 then
    fragLDOrthWeight sc sn (u1 == v1)
  else if !c0 && s1 then
    -(fragLDOrthWeight sn sc (u1 == v1))
  else if s0 && s1 then
    if sc == 2 && sn == 0 then 2
    else if sc == 0 && sn == 2 then -2
    else 0
  else 0

/-- 锐下界 `φ₁(S) ≥ ρ(S)` 的对角边流函数（分母 4，仅在 `S₃ ↔ Dead` 边上非零）。 -/
private def fragDiagFlow (c0 s0 c1 s1 a1 a2 : Bool) : Int :=
  if s0 && !c1 then fragLDDiagWeight a1 a2
  else if !c0 && s1 then -(fragLDDiagWeight a1 a2)
  else 0

private theorem fragOrthFlow_antisym (c0 s0 c1 s1 u1 u2 v1 v2 : Bool)
    (hs0 : s0 = true → c0 = true) (hs1 : s1 = true → c1 = true) :
    fragOrthFlow c0 s0 c1 s1 u1 u2 v1 v2 + fragOrthFlow c1 s1 c0 s0 v2 v1 u2 u1 = 0 := by
  cases c0 <;> cases s0 <;> cases c1 <;> cases s1 <;>
    cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;>
    first | rfl | (exfalso; exact Bool.false_ne_true (hs0 rfl))
          | (exfalso; exact Bool.false_ne_true (hs1 rfl))

private theorem fragDiagFlow_antisym (c0 s0 c1 s1 a1 a2 : Bool)
    (hs0 : s0 = true → c0 = true) (hs1 : s1 = true → c1 = true) :
    fragDiagFlow c0 s0 c1 s1 a1 a2 + fragDiagFlow c1 s1 c0 s0 a2 a1 = 0 := by
  cases c0 <;> cases s0 <;> cases c1 <;> cases s1 <;>
    cases a1 <;> cases a2 <;>
    first | rfl | (exfalso; exact Bool.false_ne_true (hs0 rfl))
          | (exfalso; exact Bool.false_ne_true (hs1 rfl))

private theorem fragOrthFlow_bound (c0 s0 c1 s1 u1 u2 v1 v2 : Bool) :
    -2 ≤ fragOrthFlow c0 s0 c1 s1 u1 u2 v1 v2 ∧ fragOrthFlow c0 s0 c1 s1 u1 u2 v1 v2 ≤ 2 := by
  cases c0 <;> cases s0 <;> cases c1 <;> cases s1 <;>
    cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide

private theorem fragDiagFlow_bound (c0 s0 c1 s1 a1 a2 : Bool) :
    -1 ≤ fragDiagFlow c0 s0 c1 s1 a1 a2 ∧ fragDiagFlow c0 s0 c1 s1 a1 a2 ≤ 1 := by
  cases c0 <;> cases s0 <;> cases c1 <;> cases s1 <;>
    cases a1 <;> cases a2 <;> decide

/-- 在 9-比特掩码 `m` 与 4-比特正交 `S₃`-邻格指示 `sub`（`0..15`）上计算 `S₃` 格的净流出量。 -/
private def fragS3OutMask (m sub : Nat) : Int :=
  let b0 := bitK m 0; let b1 := bitK m 1; let b2 := bitK m 2
  let b3 := bitK m 3; let b5 := bitK m 5
  let b6 := bitK m 6; let b7 := bitK m 7; let b8 := bitK m 8
  let sE := b5 && bitK sub 0
  let sW := b3 && bitK sub 1
  let sN := b7 && bitK sub 2
  let sS := b1 && bitK sub 3
  fragOrthFlow true true b5 sE b7 b1 b8 b2 +
  fragOrthFlow true true b3 sW b1 b7 b0 b6 +
  fragOrthFlow true true b7 sN b3 b5 b6 b8 +
  fragOrthFlow true true b1 sS b5 b3 b2 b0 +
  fragDiagFlow true true b8 false b5 b7 +
  fragDiagFlow true true b2 false b5 b1 +
  fragDiagFlow true true b6 false b3 b7 +
  fragDiagFlow true true b0 false b3 b1

/-- 在 9-比特掩码 `m`（中心为死）上计算最大可能流入量（假设全部活邻皆为 `S₃`）。 -/
private def fragDeadMaxInMask (m : Nat) : Int :=
  let b0 := bitK m 0; let b1 := bitK m 1; let b2 := bitK m 2
  let b3 := bitK m 3; let b5 := bitK m 5
  let b6 := bitK m 6; let b7 := bitK m 7; let b8 := bitK m 8
  (if b5 then fragLDOrthWeight (b2n b8 + b2n b2) (b2n b7 + b2n b1) (b7 == b8) else 0) +
  (if b3 then fragLDOrthWeight (b2n b0 + b2n b6) (b2n b1 + b2n b7) (b1 == b0) else 0) +
  (if b7 then fragLDOrthWeight (b2n b6 + b2n b8) (b2n b3 + b2n b5) (b3 == b6) else 0) +
  (if b1 then fragLDOrthWeight (b2n b2 + b2n b0) (b2n b5 + b2n b3) (b5 == b2) else 0) +
  (if b8 then fragLDDiagWeight b5 b7 else 0) +
  (if b2 then fragLDDiagWeight b5 b1 else 0) +
  (if b6 then fragLDDiagWeight b3 b7 else 0) +
  (if b0 then fragLDDiagWeight b3 b1 else 0)

/-- 纯内核穷举验证分母-4 锐放电证书的全部三条局部不等式：
    1. 每个合法死格掩码的最大流入量 `≤ 4`；
    2. 每个合法 `S₃*` 掩码（`sub = 15`，全部正交活邻为 `S₃`）的净流出量 `≥ 4`；
    3. 每个合法 `S₃` 掩码在任意正交 `S₃`-邻格子集 `sub ∈ 0..15` 下的净流出量 `≥ 0`！ -/
private def checkFragChunk (lo n : Nat) : Bool :=
  (List.range n).all fun d =>
    let m := lo + d
    if !valid3x3 m then true
    else if !bitK m 4 then
      decide (fragDeadMaxInMask m ≤ 4)
    else if inPatchNbrs m 1 1 == 3 then
      decide (4 ≤ fragS3OutMask m 15) &&
      (List.range 16).all (fun sub => decide (0 ≤ fragS3OutMask m sub))
    else true

private theorem checkFrag_c0 : checkFragChunk 0   128 = true := by decide
private theorem checkFrag_c1 : checkFragChunk 128 128 = true := by decide
private theorem checkFrag_c2 : checkFragChunk 256 128 = true := by decide
private theorem checkFrag_c3 : checkFragChunk 384 128 = true := by decide

private theorem checkFrag_all (m : Nat) (hlt : m < 512) (hv : valid3x3 m = true) :
    (bitK m 4 = false → fragDeadMaxInMask m ≤ 4) ∧
    (bitK m 4 = true → inPatchNbrs m 1 1 = 3 →
      4 ≤ fragS3OutMask m 15 ∧ ∀ sub < 16, 0 ≤ fragS3OutMask m sub) := by
  have hall : (if !valid3x3 m then true
      else if !bitK m 4 then decide (fragDeadMaxInMask m ≤ 4)
      else if inPatchNbrs m 1 1 == 3 then
        decide (4 ≤ fragS3OutMask m 15) &&
        (List.range 16).all (fun sub => decide (0 ≤ fragS3OutMask m sub))
      else true) = true := by
    by_cases h0 : m < 128
    · simpa using List.all_eq_true.mp checkFrag_c0 m (List.mem_range.mpr h0)
    · by_cases h1 : m < 256
      · have heq : 128 + (m - 128) = m := by omega
        simpa [heq] using List.all_eq_true.mp checkFrag_c1 (m - 128) (List.mem_range.mpr (by omega))
      · by_cases h2 : m < 384
        · have heq : 256 + (m - 256) = m := by omega
          simpa [heq] using List.all_eq_true.mp checkFrag_c2 (m - 256) (List.mem_range.mpr (by omega))
        · have heq : 384 + (m - 384) = m := by omega
          simpa [heq] using List.all_eq_true.mp checkFrag_c3 (m - 384) (List.mem_range.mpr (by omega))
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
  constructor
  · intro hf
    simp only [hf, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hall
    exact hall
  · intro ht h3
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, beq_self_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, fun sub hsub => of_decide_eq_true (List.all_eq_true.mp hall.2 sub (List.mem_range.mpr hsub))⟩

/-- 格点 `p` 沿四个正方向发射的脆弱度放电边流。 -/
private def fragFlowE (g : Grid) (p : Coord) : Int :=
  fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (1, 0))) (isS3 g (coordAdd p (1, 0)))
    (g (coordAdd p (0, 1))) (g (coordAdd p (0, -1)))
    (g (coordAdd p (1, 1))) (g (coordAdd p (1, -1)))

private def fragFlowN (g : Grid) (p : Coord) : Int :=
  fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (0, 1))) (isS3 g (coordAdd p (0, 1)))
    (g (coordAdd p (-1, 0))) (g (coordAdd p (1, 0)))
    (g (coordAdd p (-1, 1))) (g (coordAdd p (1, 1)))

private def fragFlowNE (g : Grid) (p : Coord) : Int :=
  fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (1, 1))) (isS3 g (coordAdd p (1, 1)))
    (g (coordAdd p (1, 0))) (g (coordAdd p (0, 1)))

private def fragFlowSE (g : Grid) (p : Coord) : Int :=
  fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (1, -1))) (isS3 g (coordAdd p (1, -1)))
    (g (coordAdd p (1, 0))) (g (coordAdd p (0, -1)))

private def fragNetOut (g : Grid) (p : Coord) : Int :=
  (fragFlowE g p - fragFlowE g (p.1 - 1, p.2)) +
  (fragFlowN g p - fragFlowN g (p.1, p.2 - 1)) +
  (fragFlowNE g p - fragFlowNE g (p.1 - 1, p.2 - 1)) +
  (fragFlowSE g p - fragFlowSE g (p.1 - 1, p.2 + 1))

private theorem isS3_imp_live (g : Grid) (p : Coord) (h : isS3 g p = true) : g p = true := by
  unfold isS3 at h; exact (Bool.and_eq_true _ _).mp h |>.1

/-- 格点 `p` 处总流出量 `fragNetOut g p` 精确等于 8 条邻边流出之和。 -/
private theorem fragNetOut_eq_sum8 (g : Grid) (p : Coord) :
    fragNetOut g p =
      fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (1, 0))) (isS3 g (coordAdd p (1, 0)))
        (g (coordAdd p (0, 1))) (g (coordAdd p (0, -1))) (g (coordAdd p (1, 1))) (g (coordAdd p (1, -1))) +
      fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (-1, 0))) (isS3 g (coordAdd p (-1, 0)))
        (g (coordAdd p (0, -1))) (g (coordAdd p (0, 1))) (g (coordAdd p (-1, -1))) (g (coordAdd p (-1, 1))) +
      fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (0, 1))) (isS3 g (coordAdd p (0, 1)))
        (g (coordAdd p (-1, 0))) (g (coordAdd p (1, 0))) (g (coordAdd p (-1, 1))) (g (coordAdd p (1, 1))) +
      fragOrthFlow (g p) (isS3 g p) (g (coordAdd p (0, -1))) (isS3 g (coordAdd p (0, -1)))
        (g (coordAdd p (1, 0))) (g (coordAdd p (-1, 0))) (g (coordAdd p (1, -1))) (g (coordAdd p (-1, -1))) +
      fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (1, 1))) (isS3 g (coordAdd p (1, 1)))
        (g (coordAdd p (1, 0))) (g (coordAdd p (0, 1))) +
      fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (1, -1))) (isS3 g (coordAdd p (1, -1)))
        (g (coordAdd p (1, 0))) (g (coordAdd p (0, -1))) +
      fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (-1, 1))) (isS3 g (coordAdd p (-1, 1)))
        (g (coordAdd p (-1, 0))) (g (coordAdd p (0, 1))) +
      fragDiagFlow (g p) (isS3 g p) (g (coordAdd p (-1, -1))) (isS3 g (coordAdd p (-1, -1)))
        (g (coordAdd p (-1, 0))) (g (coordAdd p (0, -1))) := by
  rcases p with ⟨px, py⟩
  unfold fragNetOut fragFlowE fragFlowN fragFlowNE fragFlowSE
  have ha1 : -fragOrthFlow (g (px - 1, py)) (isS3 g (px - 1, py))
      (g (coordAdd (px - 1, py) (1, 0))) (isS3 g (coordAdd (px - 1, py) (1, 0)))
      (g (coordAdd (px - 1, py) (0, 1))) (g (coordAdd (px - 1, py) (0, -1)))
      (g (coordAdd (px - 1, py) (1, 1))) (g (coordAdd (px - 1, py) (1, -1))) =
      fragOrthFlow (g (px, py)) (isS3 g (px, py))
        (g (coordAdd (px, py) (-1, 0))) (isS3 g (coordAdd (px, py) (-1, 0)))
        (g (coordAdd (px, py) (0, -1))) (g (coordAdd (px, py) (0, 1)))
        (g (coordAdd (px, py) (-1, -1))) (g (coordAdd (px, py) (-1, 1))) := by
    have he := fragOrthFlow_antisym (g (px, py)) (isS3 g (px, py))
      (g (px - 1, py)) (isS3 g (px - 1, py))
      (g (px, py - 1)) (g (px, py + 1)) (g (px - 1, py - 1)) (g (px - 1, py + 1))
      (isS3_imp_live g _) (isS3_imp_live g _)
    have hc1 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px, py) (-1, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py) (1, 0) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc7 : coordAdd (px - 1, py) (0, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc8 : coordAdd (px - 1, py) (0, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc9 : coordAdd (px - 1, py) (1, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc10 : coordAdd (px - 1, py) (1, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]; omega
  have ha2 : -fragOrthFlow (g (px, py - 1)) (isS3 g (px, py - 1))
      (g (coordAdd (px, py - 1) (0, 1))) (isS3 g (coordAdd (px, py - 1) (0, 1)))
      (g (coordAdd (px, py - 1) (-1, 0))) (g (coordAdd (px, py - 1) (1, 0)))
      (g (coordAdd (px, py - 1) (-1, 1))) (g (coordAdd (px, py - 1) (1, 1))) =
      fragOrthFlow (g (px, py)) (isS3 g (px, py))
        (g (coordAdd (px, py) (0, -1))) (isS3 g (coordAdd (px, py) (0, -1)))
        (g (coordAdd (px, py) (1, 0))) (g (coordAdd (px, py) (-1, 0)))
        (g (coordAdd (px, py) (1, -1))) (g (coordAdd (px, py) (-1, -1))) := by
    have he := fragOrthFlow_antisym (g (px, py)) (isS3 g (px, py))
      (g (px, py - 1)) (isS3 g (px, py - 1))
      (g (px + 1, py)) (g (px - 1, py)) (g (px + 1, py - 1)) (g (px - 1, py - 1))
      (isS3_imp_live g _) (isS3_imp_live g _)
    have hc1 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (1, 0) = (px + 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px, py) (1, -1) = (px + 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px, py - 1) (0, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc7 : coordAdd (px, py - 1) (-1, 0) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc8 : coordAdd (px, py - 1) (1, 0) = (px + 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc9 : coordAdd (px, py - 1) (-1, 1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc10 : coordAdd (px, py - 1) (1, 1) = (px + 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]; omega
  have ha3 : -fragDiagFlow (g (px - 1, py - 1)) (isS3 g (px - 1, py - 1))
      (g (coordAdd (px - 1, py - 1) (1, 1))) (isS3 g (coordAdd (px - 1, py - 1) (1, 1)))
      (g (coordAdd (px - 1, py - 1) (1, 0))) (g (coordAdd (px - 1, py - 1) (0, 1))) =
      fragDiagFlow (g (px, py)) (isS3 g (px, py))
        (g (coordAdd (px, py) (-1, -1))) (isS3 g (coordAdd (px, py) (-1, -1)))
        (g (coordAdd (px, py) (-1, 0))) (g (coordAdd (px, py) (0, -1))) := by
    have he := fragDiagFlow_antisym (g (px, py)) (isS3 g (px, py))
      (g (px - 1, py - 1)) (isS3 g (px - 1, py - 1)) (g (px - 1, py)) (g (px, py - 1))
      (isS3_imp_live g _) (isS3_imp_live g _)
    have hc1 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px - 1, py - 1) (1, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px - 1, py - 1) (1, 0) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py - 1) (0, 1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6]; omega
  have ha4 : -fragDiagFlow (g (px - 1, py + 1)) (isS3 g (px - 1, py + 1))
      (g (coordAdd (px - 1, py + 1) (1, -1))) (isS3 g (coordAdd (px - 1, py + 1) (1, -1)))
      (g (coordAdd (px - 1, py + 1) (1, 0))) (g (coordAdd (px - 1, py + 1) (0, -1))) =
      fragDiagFlow (g (px, py)) (isS3 g (px, py))
        (g (coordAdd (px, py) (-1, 1))) (isS3 g (coordAdd (px, py) (-1, 1)))
        (g (coordAdd (px, py) (-1, 0))) (g (coordAdd (px, py) (0, 1))) := by
    have he := fragDiagFlow_antisym (g (px, py)) (isS3 g (px, py))
      (g (px - 1, py + 1)) (isS3 g (px - 1, py + 1)) (g (px - 1, py)) (g (px, py + 1))
      (isS3_imp_live g _) (isS3_imp_live g _)
    have hc1 : coordAdd (px, py) (-1, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc2 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc3 : coordAdd (px, py) (0, 1) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc4 : coordAdd (px - 1, py + 1) (1, -1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc5 : coordAdd (px - 1, py + 1) (1, 0) = (px, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    have hc6 : coordAdd (px - 1, py + 1) (0, -1) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6]; omega
  dsimp only
  omega

section FragClassical
open Classical

/-- 核心逐点局部不等式（分母 4）：对任意静物 `g` 与任意格点 `p`，
    `4 * [p 活] - 4 * [p 1 步脆弱] ≤ fragNetOut g p`！ -/
private theorem frag_pointwise_le (g : Grid) (hstill : step g = g) (p : Coord) :
    (if g p = true then (4 : Int) else 0) - (if IsFragile1 g p then (4 : Int) else 0)
      ≤ fragNetOut g p := by
  have hm := stillLife_valid3x3 hstill p
  have hmlt := mask3x3_lt g p
  have hchk := checkFrag_all (mask3x3 g p) hmlt hm
  rcases bitK_mask3x3 g p with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [coordAdd_zero] at h4
  have hbn : ∀ b : Bool, b2n b = boolToNat b := fun b => by cases b <;> rfl
  have hdeg_eq : inPatchNbrs (mask3x3 g p) 1 1 = liveNeighbors g p := by
    unfold inPatchNbrs liveNeighbors
    rw [h0, h1, h2, h3, h5, h6, h7, h8]; simp only [hbn]; omega
  have hld_nonneg : ∀ a b s, 0 ≤ fragLDOrthWeight a b s := by
    intro a b s; unfold fragLDOrthWeight; repeat (split <;> try omega)
  have hdiag_nonneg : ∀ a1 a2, 0 ≤ fragLDDiagWeight a1 a2 := by
    intro a1 a2; unfold fragLDDiagWeight; split <;> omega
  cases hgp : g p with
  | false =>
    have hs3p : isS3 g p = false := by simp [isS3, hgp]
    rw [fragNetOut_eq_sum8, hgp, hs3p]
    by_cases hadj :
        isS3 g (coordAdd p (1, 0)) = true ∨ isS3 g (coordAdd p (-1, 0)) = true ∨
        isS3 g (coordAdd p (0, 1)) = true ∨ isS3 g (coordAdd p (0, -1)) = true ∨
        isS3 g (coordAdd p (1, 1)) = true ∨ isS3 g (coordAdd p (1, -1)) = true ∨
        isS3 g (coordAdd p (-1, 1)) = true ∨ isS3 g (coordAdd p (-1, -1)) = true
    · have hfrag : IsFragile1 g p := by
        have hgo : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
            isS3 g (coordAdd p (dx, dy)) = true → IsFragile1 g p := by
          intro dx dy hx1 hx2 hy1 hy2 hne hs3
          unfold isS3 at hs3
          rcases (Bool.and_eq_true _ _).mp hs3 with ⟨hl, hd⟩
          have hd3 : liveNeighbors g (coordAdd p (dx, dy)) = 3 := beq_iff_eq.mp hd
          apply stillLife_dead_adj_S3_isFragile1 hstill hgp _ _ hl hd3
          · rcases p with ⟨px, py⟩; simp only [InBox, coordSub, coordAdd]; omega
          · rcases p with ⟨px, py⟩; intro h; simp only [coordAdd, Prod.mk.injEq] at h; omega
        rcases hadj with h | h | h | h | h | h | h | h
        · exact hgo 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
        · exact hgo (-1) 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
        · exact hgo 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h
        · exact hgo 0 (-1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h
        · exact hgo 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
        · exact hgo 1 (-1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
        · exact hgo (-1) 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
        · exact hgo (-1) (-1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h
      have hmax4 : fragDeadMaxInMask (mask3x3 g p) ≤ 4 := hchk.1 (by rw [h4, hgp])
      unfold fragDeadMaxInMask at hmax4
      dsimp only at hmax4
      rw [h0, h1, h2, h3, h5, h6, h7, h8] at hmax4
      have hle_orth_b : ∀ (c1 s1 u1 u2 v1 v2 : Bool), (s1 = true → c1 = true) →
          -(if c1 then fragLDOrthWeight (b2n v1 + b2n v2) (b2n u1 + b2n u2) (u1 == v1) else 0) ≤
          fragOrthFlow false false c1 s1 u1 u2 v1 v2 := by
        intro c1 s1 u1 u2 v1 v2 h
        cases c1 <;> cases s1 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;>
          first | decide | (have hc := h rfl; cases hc)
      have hle_diag_b : ∀ (c1 s1 a1 a2 : Bool), (s1 = true → c1 = true) →
          -(if c1 then fragLDDiagWeight a1 a2 else 0) ≤
          fragDiagFlow false false c1 s1 a1 a2 := by
        intro c1 s1 a1 a2 h
        cases c1 <;> cases s1 <;> cases a1 <;> cases a2 <;>
          first | decide | (have hc := h rfl; cases hc)
      have e1 := hle_orth_b (g (coordAdd p (1, 0))) (isS3 g (coordAdd p (1, 0))) (g (coordAdd p (0, 1))) (g (coordAdd p (0, -1))) (g (coordAdd p (1, 1))) (g (coordAdd p (1, -1))) (isS3_imp_live g _)
      have e2 := hle_orth_b (g (coordAdd p (-1, 0))) (isS3 g (coordAdd p (-1, 0))) (g (coordAdd p (0, -1))) (g (coordAdd p (0, 1))) (g (coordAdd p (-1, -1))) (g (coordAdd p (-1, 1))) (isS3_imp_live g _)
      have e3 := hle_orth_b (g (coordAdd p (0, 1))) (isS3 g (coordAdd p (0, 1))) (g (coordAdd p (-1, 0))) (g (coordAdd p (1, 0))) (g (coordAdd p (-1, 1))) (g (coordAdd p (1, 1))) (isS3_imp_live g _)
      have e4 := hle_orth_b (g (coordAdd p (0, -1))) (isS3 g (coordAdd p (0, -1))) (g (coordAdd p (1, 0))) (g (coordAdd p (-1, 0))) (g (coordAdd p (1, -1))) (g (coordAdd p (-1, -1))) (isS3_imp_live g _)
      have e5 := hle_diag_b (g (coordAdd p (1, 1))) (isS3 g (coordAdd p (1, 1))) (g (coordAdd p (1, 0))) (g (coordAdd p (0, 1))) (isS3_imp_live g _)
      have e6 := hle_diag_b (g (coordAdd p (1, -1))) (isS3 g (coordAdd p (1, -1))) (g (coordAdd p (1, 0))) (g (coordAdd p (0, -1))) (isS3_imp_live g _)
      have e7 := hle_diag_b (g (coordAdd p (-1, 1))) (isS3 g (coordAdd p (-1, 1))) (g (coordAdd p (-1, 0))) (g (coordAdd p (0, 1))) (isS3_imp_live g _)
      have e8 := hle_diag_b (g (coordAdd p (-1, -1))) (isS3 g (coordAdd p (-1, -1))) (g (coordAdd p (-1, 0))) (g (coordAdd p (0, -1))) (isS3_imp_live g _)
      simp only [hfrag, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hn1 : isS3 g (coordAdd p (1, 0)) = false := by cases h : isS3 g (coordAdd p (1, 0)); rfl; exact False.elim (hadj (Or.inl h))
      have hn2 : isS3 g (coordAdd p (-1, 0)) = false := by cases h : isS3 g (coordAdd p (-1, 0)); rfl; exact False.elim (hadj (Or.inr (Or.inl h)))
      have hn3 : isS3 g (coordAdd p (0, 1)) = false := by cases h : isS3 g (coordAdd p (0, 1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inl h))))
      have hn4 : isS3 g (coordAdd p (0, -1)) = false := by cases h : isS3 g (coordAdd p (0, -1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hn5 : isS3 g (coordAdd p (1, 1)) = false := by cases h : isS3 g (coordAdd p (1, 1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have hn6 : isS3 g (coordAdd p (1, -1)) = false := by cases h : isS3 g (coordAdd p (1, -1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      have hn7 : isS3 g (coordAdd p (-1, 1)) = false := by cases h : isS3 g (coordAdd p (-1, 1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      have hn8 : isS3 g (coordAdd p (-1, -1)) = false := by cases h : isS3 g (coordAdd p (-1, -1)); rfl; exact False.elim (hadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      have hz_o : ∀ c1 u1 u2 v1 v2, fragOrthFlow false false c1 false u1 u2 v1 v2 = 0 := by
        intro c1 u1 u2 v1 v2; cases c1 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
      have hz_d : ∀ c1 a1 a2, fragDiagFlow false false c1 false a1 a2 = 0 := by
        intro c1 a1 a2; cases c1 <;> cases a1 <;> cases a2 <;> rfl
      rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
      simp only [hz_o, hz_d, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
  | true =>
    rcases stillLife_live_deg_bounds hstill p hgp with hdeg2 | hdeg3
    · have hfrag : IsFragile1 g p := stillLife_S2_isFragile1 hstill hgp hdeg2
      have hs3p : isS3 g p = false := by simp [isS3, hgp, hdeg2]
      have hz_o : ∀ c1 s1 u1 u2 v1 v2, fragOrthFlow true false c1 s1 u1 u2 v1 v2 = 0 := by
        intro c1 s1 u1 u2 v1 v2; cases c1 <;> cases s1 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
      have hz_d : ∀ c1 s1 a1 a2, fragDiagFlow true false c1 s1 a1 a2 = 0 := by
        intro c1 s1 a1 a2; cases c1 <;> cases s1 <;> cases a1 <;> cases a2 <;> rfl
      rw [fragNetOut_eq_sum8, hgp, hs3p]
      simp only [hfrag, hz_o, hz_d, ↓reduceIte]
      omega
    · have hs3p : isS3 g p = true := by simp [isS3, hgp, hdeg3]
      rcases hchk.2 (by rw [h4, hgp]) (by rw [hdeg_eq, hdeg3]) with ⟨hs3star_ge4, hs3sub_ge0⟩
      let sub : Nat :=
        (if isS3 g (coordAdd p ( 1,  0)) then 1 else 0) +
        (if isS3 g (coordAdd p (-1,  0)) then 2 else 0) +
        (if isS3 g (coordAdd p ( 0,  1)) then 4 else 0) +
        (if isS3 g (coordAdd p ( 0, -1)) then 8 else 0)
      have hsub_lt : sub < 16 := by
        dsimp only [sub]; split <;> split <;> split <;> split <;> omega
      have hsub_bits :
          (g (coordAdd p (1, 0)) && bitK sub 0) = isS3 g (coordAdd p (1, 0)) ∧
          (g (coordAdd p (-1, 0)) && bitK sub 1) = isS3 g (coordAdd p (-1, 0)) ∧
          (g (coordAdd p (0, 1)) && bitK sub 2) = isS3 g (coordAdd p (0, 1)) ∧
          (g (coordAdd p (0, -1)) && bitK sub 3) = isS3 g (coordAdd p (0, -1)) := by
        have hb : bitK sub 0 = isS3 g (coordAdd p (1, 0)) ∧
                  bitK sub 1 = isS3 g (coordAdd p (-1, 0)) ∧
                  bitK sub 2 = isS3 g (coordAdd p (0, 1)) ∧
                  bitK sub 3 = isS3 g (coordAdd p (0, -1)) := by
          dsimp only [sub, bitK]
          cases isS3 g (coordAdd p (1, 0)) <;> cases isS3 g (coordAdd p (-1, 0)) <;>
          cases isS3 g (coordAdd p (0, 1)) <;> cases isS3 g (coordAdd p (0, -1)) <;> decide
        rcases hb with ⟨k0, k1, k2, k3⟩
        rw [k0, k1, k2, k3]
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases h : isS3 g (coordAdd p (1, 0)) with
          | false => simp
          | true => simp [isS3_imp_live g _ h]
        · cases h : isS3 g (coordAdd p (-1, 0)) with
          | false => simp
          | true => simp [isS3_imp_live g _ h]
        · cases h : isS3 g (coordAdd p (0, 1)) with
          | false => simp
          | true => simp [isS3_imp_live g _ h]
        · cases h : isS3 g (coordAdd p (0, -1)) with
          | false => simp
          | true => simp [isS3_imp_live g _ h]
      have hdiag_ign : ∀ (c1 s1 a1 a2 : Bool),
          fragDiagFlow true true c1 s1 a1 a2 = fragDiagFlow true true c1 false a1 a2 := by
        intro c1 s1 a1 a2; cases c1 <;> cases s1 <;> rfl
      have hnet_eq : fragNetOut g p = fragS3OutMask (mask3x3 g p) sub := by
        rw [fragNetOut_eq_sum8, hgp, hs3p]
        unfold fragS3OutMask; dsimp only
        rw [h0, h1, h2, h3, h5, h6, h7, h8]
        rw [hsub_bits.1, hsub_bits.2.1, hsub_bits.2.2.1, hsub_bits.2.2.2]
        rw [hdiag_ign _ (isS3 g (coordAdd p (1, 1))),
            hdiag_ign _ (isS3 g (coordAdd p (1, -1))),
            hdiag_ign _ (isS3 g (coordAdd p (-1, 1))),
            hdiag_ign _ (isS3 g (coordAdd p (-1, -1)))]
      by_cases hfrag : IsFragile1 g p
      · rw [hnet_eq]; simp only [hfrag, ↓reduceIte]
        have hge0 := hs3sub_ge0 sub hsub_lt; omega
      · have hall_orth_s3 : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
            g (coordAdd p (dx, dy)) = true → isS3 g (coordAdd p (dx, dy)) = true := by
          intro dx dy hx1 hx2 hy1 hy2 hne hl
          rcases stillLife_live_deg_bounds hstill (coordAdd p (dx, dy)) hl with hd2 | hd3
          · exfalso; apply hfrag
            apply stillLife_live_adj_S2_isFragile1 hstill hgp _ _ hl hd2
            · rcases p with ⟨px, py⟩; simp only [InBox, coordSub, coordAdd]; omega
            · rcases p with ⟨px, py⟩; intro h; simp only [coordAdd, Prod.mk.injEq] at h; omega
          · simp [isS3, hl, hd3]
        have h15_eq : fragS3OutMask (mask3x3 g p) sub = fragS3OutMask (mask3x3 g p) 15 := by
          have hb15 : bitK 15 0 = true ∧ bitK 15 1 = true ∧ bitK 15 2 = true ∧ bitK 15 3 = true := by decide
          unfold fragS3OutMask; dsimp only
          rw [h0, h1, h2, h3, h5, h6, h7, h8, hb15.1, hb15.2.1, hb15.2.2.1, hb15.2.2.2]
          rw [hsub_bits.1, hsub_bits.2.1, hsub_bits.2.2.1, hsub_bits.2.2.2]
          have hEq : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
              isS3 g (coordAdd p (dx, dy)) = (g (coordAdd p (dx, dy)) && true) := by
            intro dx dy h1 h2 h3 h4 h5
            cases hv : g (coordAdd p (dx, dy)) with
            | false => simp [isS3, hv]
            | true => simp [hall_orth_s3 dx dy h1 h2 h3 h4 h5 hv]
          rw [hEq 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
              hEq (-1) 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
              hEq 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
              hEq 0 (-1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
        rw [hnet_eq, h15_eq]; simp only [hfrag, ↓reduceIte]; omega

/-- **主定理 2A（普遍 1 步脆弱度锐下界 `φ₁(S) ≥ ρ(S)` — 零周期性假设）**：
    对 `ℤ²` 上**任意**静物 `g`（`step g = g`，无论有限、周期、准晶体或多晶）与任意正方形盒 `[-N, N]²`：
    `|S ∩ [-N, N]²| ≤ |F₁(S) ∩ [-N, N]²| + 4 * (2*N + 1)`！ -/
theorem stillLife_fragile1_ge_live_box (g : Grid) (hstill : step g = g) (N : Nat) :
    countInBox (fun p => g p = true) N ≤
      countInBox (IsFragile1 g) N + 4 * (2 * N + 1) := by
  have hpt : ∀ p : Coord,
      4 * (if g p = true then (1 : Int) else 0) - 4 * (if IsFragile1 g p then (1 : Int) else 0)
        ≤ fragNetOut g p := by
    intro p
    have h := frag_pointwise_le g hstill p
    by_cases hf : IsFragile1 g p <;> cases hgp : g p <;> simp [hf, hgp] at h ⊢ <;> omega
  have hsum := sumBox2D_le _ _ N (fun p _ => hpt p)
  rw [sumBox2D_sub, sumBox2D_mul_const, sumBox2D_mul_const,
      sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox_cl] at hsum
  have hout : sumBox2D (fragNetOut g) N ≤ 16 * ((2 * N + 1 : Nat) : Int) := by
    have heq : fragNetOut g =
        (fun p => ((fragFlowE g p - fragFlowE g (p.1 - 1, p.2)) +
                   (fragFlowN g p - fragFlowN g (p.1, p.2 - 1))) +
                  ((fragFlowNE g p - fragFlowNE g (p.1 - 1, p.2 - 1)) +
                   (fragFlowSE g p - fragFlowSE g (p.1 - 1, p.2 + 1)))) := by
      funext p; unfold fragNetOut; omega
    rw [heq, sumBox2D_add, sumBox2D_add, sumBox2D_add]
    have hE := (sumBox2D_diff_x_le (fragFlowE g) 2 N (fun p => fragOrthFlow_bound _ _ _ _ _ _ _ _)).2
    have hN := (sumBox2D_diff_y_le (fragFlowN g) 2 N (fun p => fragOrthFlow_bound _ _ _ _ _ _ _ _)).2
    have hNE := (sumBox2D_diff_pp_le (fragFlowNE g) 1 N (fun p => fragDiagFlow_bound _ _ _ _ _ _)).2
    have hSE := (sumBox2D_diff_pm_le (fragFlowSE g) 1 N (fun p => fragDiagFlow_bound _ _ _ _ _ _)).2
    omega
  omega

/-- **主定理 2B（任意有限静物零边界误差精确脆弱度定理 `|F₁(S)| ≥ |S|`）**：
    对任意支撑于 `[-R, R]²` 内的有限静物 `g` 与任意 `N ≥ R + 2`，
    边界流出严格为零，从而有精确无误差不等式 `|F₁(S) ∩ [-N, N]²| ≥ |S ∩ [-N, N]²|`！ -/
theorem stillLife_finite_fragile1_ge_live (g : Grid) (hstill : step g = g)
    (R N : Nat) (hsupp : ∀ p : Coord, ¬ InBox R p → g p = false) (hN : N ≥ R + 2) :
    countInBox (fun p => g p = true) N ≤ countInBox (IsFragile1 g) N := by
  have hpt : ∀ p : Coord,
      4 * (if g p = true then (1 : Int) else 0) - 4 * (if IsFragile1 g p then (1 : Int) else 0)
        ≤ fragNetOut g p := by
    intro p
    have h := frag_pointwise_le g hstill p
    by_cases hf : IsFragile1 g p <;> cases hgp : g p <;> simp [hf, hgp] at h ⊢ <;> omega
  have hsum := sumBox2D_le _ _ N (fun p _ => hpt p)
  rw [sumBox2D_sub, sumBox2D_mul_const, sumBox2D_mul_const,
      sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox_cl] at hsum
  have hdead_out : ∀ x y : Int, (x > (R : Int) ∨ x < -(R : Int) ∨ y > (R : Int) ∨ y < -(R : Int)) →
      g (x, y) = false ∧ isS3 g (x, y) = false := by
    intro x y hout
    have hg : g (x, y) = false := hsupp (x, y) (by simp only [InBox]; omega)
    exact ⟨hg, by simp [isS3, hg]⟩
  have hzero_E : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1) → fragFlowE g (x, y) = 0 := by
    intro x y hx
    have h1 := hdead_out x y (by omega)
    have h2 := hdead_out (x + 1) y (by omega)
    have hc : coordAdd (x, y) (1, 0) = (x + 1, y) := by simp [coordAdd]
    unfold fragFlowE; rw [hc, h1.1, h1.2, h2.1, h2.2]; rfl
  have hzero_N : ∀ x y : Int, (y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) → fragFlowN g (x, y) = 0 := by
    intro x y hy
    have h1 := hdead_out x y (by omega)
    have h2 := hdead_out x (y + 1) (by omega)
    have hc : coordAdd (x, y) (0, 1) = (x, y + 1) := by simp [coordAdd]
    unfold fragFlowN; rw [hc, h1.1, h1.2, h2.1, h2.2]; rfl
  have hzero_NE : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) →
      fragFlowNE g (x, y) = 0 := by
    intro x y hxy
    have h1 := hdead_out x y (by omega)
    have h2 := hdead_out (x + 1) (y + 1) (by omega)
    have hc : coordAdd (x, y) (1, 1) = (x + 1, y + 1) := rfl
    unfold fragFlowNE; rw [hc, h1.1, h1.2, h2.1, h2.2]; rfl
  have hzero_SE : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) + 1 ∨ y ≤ -(N : Int)) →
      fragFlowSE g (x, y) = 0 := by
    intro x y hxy
    have h1 := hdead_out x y (by omega)
    have h2 := hdead_out (x + 1) (y - 1) (by omega)
    have hc : coordAdd (x, y) (1, -1) = (x + 1, y - 1) := by unfold coordAdd; apply Prod.ext; rfl; omega
    unfold fragFlowSE; rw [hc, h1.1, h1.2, h2.1, h2.2]; rfl
  have hout0 : sumBox2D (fragNetOut g) N = 0 := by
    have heq : fragNetOut g =
        (fun p => ((fragFlowE g p - fragFlowE g (p.1 - 1, p.2)) +
                   (fragFlowN g p - fragFlowN g (p.1, p.2 - 1))) +
                  ((fragFlowNE g p - fragFlowNE g (p.1 - 1, p.2 - 1)) +
                   (fragFlowSE g p - fragFlowSE g (p.1 - 1, p.2 + 1)))) := by
      funext p; unfold fragNetOut; omega
    rw [heq, sumBox2D_add, sumBox2D_add, sumBox2D_add,
        sumBox2D_diff_x, sumBox2D_diff_y, sumBox2D_diff_pp, sumBox2D_diff_pm]
    rw [sumRange_zero _ _ _ (fun y _ _ => by rw [hzero_E _ y (Or.inl (by omega)), hzero_E _ y (Or.inr (by omega))]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hzero_N x _ (Or.inl (by omega)), hzero_N x _ (Or.inr (by omega))]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hzero_NE _ y (Or.inl (by omega)), hzero_NE _ y (Or.inr (Or.inl (by omega)))]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hzero_NE _ _ (Or.inr (Or.inr (Or.inl (by omega)))), hzero_NE _ _ (Or.inr (Or.inr (Or.inr (by omega))))]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hzero_SE _ y (Or.inl (by omega)), hzero_SE _ y (Or.inr (Or.inl (by omega)))]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hzero_SE _ _ (Or.inr (Or.inr (Or.inr (by omega)))), hzero_SE _ _ (Or.inr (Or.inr (Or.inl (by omega))))]; rfl)]
    omega
  omega

end FragClassical

/-- 极端取等见证 1：水平斑马纹 `HZ`（偶数行全活、奇数行全死）。 -/
def hzGrid : Grid := fun p => decide (p.2 % 2 = 0)

/-- 极端取等见证 2：水平砖墙 `HBrick`（`..## / ##..`，即 `(x + 2*y) % 4 ∈ {0, 1}`）。 -/
def hbrickGrid : Grid := fun p => decide ((p.1 + 2 * p.2) % 4 = 0 ∨ (p.1 + 2 * p.2) % 4 = 1)

theorem hzGrid_stillLife : step hzGrid = hzGrid := by
  funext ⟨x, y⟩
  unfold step liveNeighbors hzGrid coordAdd
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hy with h0 | h1
  · have hm : (y + -1) % 2 = 1 ∧ (y + 1) % 2 = 1 := by omega
    simp [h0, hm.1, hm.2, boolToNat, lifeRule]
  · have hm : (y + -1) % 2 = 0 ∧ (y + 1) % 2 = 0 := by omega
    simp [h1, hm.1, hm.2, boolToNat, lifeRule]

/-- **锐性见证 1**：在 `HZ` 中，**恰有全部活格是 1 步脆弱格点，全部死格皆非 1 步脆弱格点**（`φ₁ = ρ = 1/2`）！ -/
theorem hzGrid_sharp_fragile1 (p : Coord) :
    IsFragile1 hzGrid p ↔ hzGrid p = true := by
  rcases p with ⟨px, py⟩
  have hy : py % 2 = 0 ∨ py % 2 = 1 := by omega
  rcases hy with h0 | h1
  · constructor
    · intro _; simp [hzGrid, h0]
    · intro _
      apply stillLife_S2_isFragile1 hzGrid_stillLife (by simp [hzGrid, h0])
      unfold liveNeighbors hzGrid coordAdd
      have hm : (py + -1) % 2 = 1 ∧ (py + 1) % 2 = 1 := by omega
      simp [h0, hm.1, hm.2, boolToNat]
  · constructor
    · intro hfrag
      exfalso; apply hfrag
      funext r
      rw [hzGrid_stillLife]
      by_cases hin : InBox 1 (coordSub r (px, py))
      · by_cases heq : r = (px, py)
        · subst heq
          unfold step
          rw [liveNeighbors_flip_self']
          have hdeg : liveNeighbors hzGrid (px, py) = 6 := by
            unfold liveNeighbors hzGrid coordAdd
            have hm : (py + -1) % 2 = 0 ∧ (py + 1) % 2 = 0 := by omega
            simp [h1, hm.1, hm.2, boolToNat]
          rw [hdeg]; simp [flipCell, hzGrid, h1, lifeRule]
        · unfold step
          rw [liveNeighbors_flip_nbr hzGrid (px, py) r hin heq]
          have hfp : flipCell hzGrid (px, py) r = hzGrid r := by simp [flipCell, heq]
          have hp0 : hzGrid (px, py) = false := by simp [hzGrid, h1]
          rw [hfp, hp0]
          rcases r with ⟨rx, ry⟩
          have hry : ry % 2 = 0 ∨ ry % 2 = 1 := by omega
          rcases hry with r0 | r1
          · have hdeg : liveNeighbors hzGrid (rx, ry) = 2 := by
              unfold liveNeighbors hzGrid coordAdd
              have hm : (ry + -1) % 2 = 1 ∧ (ry + 1) % 2 = 1 := by omega
              simp [r0, hm.1, hm.2, boolToNat]
            rw [hdeg]; simp [hzGrid, r0, lifeRule]
          · have hdeg : liveNeighbors hzGrid (rx, ry) = 6 := by
              unfold liveNeighbors hzGrid coordAdd
              have hm : (ry + -1) % 2 = 0 ∧ (ry + 1) % 2 = 0 := by omega
              simp [r1, hm.1, hm.2, boolToNat]
            rw [hdeg]; simp [hzGrid, r1, lifeRule]
      · rw [step_flip_eq_outside hzGrid (px, py) r hin, hzGrid_stillLife]
    · intro hl; simp [hzGrid, h1] at hl

private theorem hbrickGrid_deg (p : Coord) :
    (hbrickGrid p = true ∧ liveNeighbors hbrickGrid p = 3) ∨
    (hbrickGrid p = false ∧ liveNeighbors hbrickGrid p = 5) := by
  rcases p with ⟨x, y⟩
  have hm : (x + 2 * y) % 4 = 0 ∨ (x + 2 * y) % 4 = 1 ∨ (x + 2 * y) % 4 = 2 ∨ (x + 2 * y) % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · left; constructor
    · simp [hbrickGrid, h]
    · unfold liveNeighbors hbrickGrid coordAdd; dsimp only
      have h0 : (x + -1 + 2 * (y + -1)) % 4 = 1 := by omega
      have h1 : (x + -1 + 2 * (y + 0)) % 4 = 3 := by omega
      have h2 : (x + -1 + 2 * (y + 1)) % 4 = 1 := by omega
      have h3 : (x + 0 + 2 * (y + -1)) % 4 = 2 := by omega
      have h4 : (x + 0 + 2 * (y + 1)) % 4 = 2 := by omega
      have h5 : (x + 1 + 2 * (y + -1)) % 4 = 3 := by omega
      have h6 : (x + 1 + 2 * (y + 0)) % 4 = 1 := by omega
      have h7 : (x + 1 + 2 * (y + 1)) % 4 = 3 := by omega
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  · left; constructor
    · simp [hbrickGrid, h]
    · unfold liveNeighbors hbrickGrid coordAdd; dsimp only
      have h0 : (x + -1 + 2 * (y + -1)) % 4 = 2 := by omega
      have h1 : (x + -1 + 2 * (y + 0)) % 4 = 0 := by omega
      have h2 : (x + -1 + 2 * (y + 1)) % 4 = 2 := by omega
      have h3 : (x + 0 + 2 * (y + -1)) % 4 = 3 := by omega
      have h4 : (x + 0 + 2 * (y + 1)) % 4 = 3 := by omega
      have h5 : (x + 1 + 2 * (y + -1)) % 4 = 0 := by omega
      have h6 : (x + 1 + 2 * (y + 0)) % 4 = 2 := by omega
      have h7 : (x + 1 + 2 * (y + 1)) % 4 = 0 := by omega
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  · right; constructor
    · simp [hbrickGrid, h]
    · unfold liveNeighbors hbrickGrid coordAdd; dsimp only
      have h0 : (x + -1 + 2 * (y + -1)) % 4 = 3 := by omega
      have h1 : (x + -1 + 2 * (y + 0)) % 4 = 1 := by omega
      have h2 : (x + -1 + 2 * (y + 1)) % 4 = 3 := by omega
      have h3 : (x + 0 + 2 * (y + -1)) % 4 = 0 := by omega
      have h4 : (x + 0 + 2 * (y + 1)) % 4 = 0 := by omega
      have h5 : (x + 1 + 2 * (y + -1)) % 4 = 1 := by omega
      have h6 : (x + 1 + 2 * (y + 0)) % 4 = 3 := by omega
      have h7 : (x + 1 + 2 * (y + 1)) % 4 = 1 := by omega
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  · right; constructor
    · simp [hbrickGrid, h]
    · unfold liveNeighbors hbrickGrid coordAdd; dsimp only
      have h0 : (x + -1 + 2 * (y + -1)) % 4 = 0 := by omega
      have h1 : (x + -1 + 2 * (y + 0)) % 4 = 2 := by omega
      have h2 : (x + -1 + 2 * (y + 1)) % 4 = 0 := by omega
      have h3 : (x + 0 + 2 * (y + -1)) % 4 = 1 := by omega
      have h4 : (x + 0 + 2 * (y + 1)) % 4 = 1 := by omega
      have h5 : (x + 1 + 2 * (y + -1)) % 4 = 2 := by omega
      have h6 : (x + 1 + 2 * (y + 0)) % 4 = 0 := by omega
      have h7 : (x + 1 + 2 * (y + 1)) % 4 = 2 := by omega
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl

theorem hbrickGrid_stillLife : step hbrickGrid = hbrickGrid := by
  funext p
  rcases hbrickGrid_deg p with ⟨hl, hd⟩ | ⟨hd0, hd5⟩
  · unfold step; rw [hl, hd]; rfl
  · unfold step; rw [hd0, hd5]; rfl

/-- **锐性见证 2**：在 `HBrick` 中，**恰有全部死格是 1 步脆弱格点，全部活格皆非 1 步脆弱格点**（`φ₁ = 1 - ρ = ρ = 1/2`）！ -/
theorem hbrickGrid_sharp_fragile1 (p : Coord) :
    IsFragile1 hbrickGrid p ↔ hbrickGrid p = false := by
  rcases hbrickGrid_deg p with ⟨hl, hd3⟩ | ⟨hd0, _⟩
  · constructor
    · intro hfrag
      exfalso; apply hfrag
      funext r
      rw [hbrickGrid_stillLife]
      by_cases hin : InBox 1 (coordSub r p)
      · by_cases heq : r = p
        · subst heq
          unfold step; rw [liveNeighbors_flip_self', hd3]; simp [flipCell, hl, lifeRule]
        · unfold step
          rw [liveNeighbors_flip_nbr hbrickGrid p r hin heq, hl]
          have hfp : flipCell hbrickGrid p r = hbrickGrid r := by simp [flipCell, heq]
          rw [hfp]
          rcases hbrickGrid_deg r with ⟨hrl, hrd⟩ | ⟨hrd0, hrd5⟩
          · rw [hrl, hrd]; rfl
          · rw [hrd0, hrd5]; rfl
      · rw [step_flip_eq_outside hbrickGrid p r hin, hbrickGrid_stillLife]
    · intro hf; rw [hl] at hf; cases hf
  · constructor
    · intro _; exact hd0
    · intro _
      -- 任一死格 `p` 至少有一个活邻（因 `liveNeighbors = 5 > 0`），且该活邻在 `S₃` 中！
      rcases p with ⟨x, y⟩
      have hm : (x + 2 * y) % 4 = 2 ∨ (x + 2 * y) % 4 = 3 := by
        simp only [hbrickGrid, decide_eq_false_iff_not, not_or] at hd0; omega
      rcases hm with h2 | h3
      · have hu : hbrickGrid (x - 1, y) = true := by
          simp only [hbrickGrid, decide_eq_true_eq]; omega
        have hud : liveNeighbors hbrickGrid (x - 1, y) = 3 := by
          rcases hbrickGrid_deg (x - 1, y) with ⟨_, hd⟩ | ⟨hf, _⟩
          · exact hd
          · rw [hu] at hf; cases hf
        exact stillLife_dead_adj_S3_isFragile1 hbrickGrid_stillLife hd0
          (by simp only [InBox, coordSub]; omega)
          (by intro h; have h1 := congrArg Prod.fst h; dsimp at h1; omega) hu hud
      · have hu : hbrickGrid (x + 1, y) = true := by
          simp only [hbrickGrid, decide_eq_true_eq]; omega
        have hud : liveNeighbors hbrickGrid (x + 1, y) = 3 := by
          rcases hbrickGrid_deg (x + 1, y) with ⟨_, hd⟩ | ⟨hf, _⟩
          · exact hd
          · rw [hu] at hf; cases hf
        exact stillLife_dead_adj_S3_isFragile1 hbrickGrid_stillLife hd0
          (by simp only [InBox, coordSub]; omega)
          (by intro h; have h1 := congrArg Prod.fst h; dsimp at h1; omega) hu hud

/-! ### 第五部分：精确 Fubini 1 步敏感度恒等式 -/

/-- 翻转格点 `q` 在 1 步后对 `q + [-1, 1]²` 造成的差异格总数 `|Δ₁(q)|`。 -/
def damage1 (g : Grid) (q : Coord) : Nat :=
  (boxCoords 1).countP fun δ => step (flipCell g q) (coordAdd q δ) != g (coordAdd q δ)

/-- 格点 `p` 对偶受到周围 9 个单点翻转影响的总次数 `sens₁(p)`。 -/
def sens1 (g : Grid) (p : Coord) : Nat :=
  (boxCoords 1).countP fun δ => step (flipCell g (coordAdd p δ)) p != g p

private def indChange (g : Grid) (q p : Coord) : Int :=
  if step (flipCell g q) p != g p then 1 else 0

private theorem damage1_eq_sum9 (g : Grid) (q : Coord) :
    (damage1 g q : Int) =
      indChange g q (coordAdd q (-1, -1)) + indChange g q (coordAdd q (-1, 0)) + indChange g q (coordAdd q (-1, 1)) +
      indChange g q (coordAdd q ( 0, -1)) + indChange g q (coordAdd q ( 0, 0)) + indChange g q (coordAdd q ( 0, 1)) +
      indChange g q (coordAdd q ( 1, -1)) + indChange g q (coordAdd q ( 1, 0)) + indChange g q (coordAdd q ( 1, 1)) := by
  have hbox : boxCoords 1 = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)] := by decide
  unfold damage1 indChange
  rw [hbox]
  simp only [List.countP_cons, List.countP_nil]
  repeat (split <;> try omega)
  all_goals omega

private theorem sens1_eq_sum9 (g : Grid) (p : Coord) :
    (sens1 g p : Int) =
      indChange g (coordAdd p (-1, -1)) p + indChange g (coordAdd p (-1, 0)) p + indChange g (coordAdd p (-1, 1)) p +
      indChange g (coordAdd p ( 0, -1)) p + indChange g (coordAdd p ( 0, 0)) p + indChange g (coordAdd p ( 0, 1)) p +
      indChange g (coordAdd p ( 1, -1)) p + indChange g (coordAdd p ( 1, 0)) p + indChange g (coordAdd p ( 1, 1)) p := by
  have hbox : boxCoords 1 = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)] := by decide
  unfold sens1 indChange
  rw [hbox]
  simp only [List.countP_cons, List.countP_nil]
  repeat (split <;> try omega)
  all_goals omega

/-- 在任意静物中，`sens₁(p)` 精确等于 `3[p ∈ S₂] + 5[p ∈ S₃] + 7[p ∈ D₂] + 4[p ∈ D₄]`！ -/
theorem stillLife_sens1_exact {g : Grid} (hstill : step g = g) (p : Coord) :
    (sens1 g p : Int) =
      (if g p = true ∧ liveNeighbors g p = 2 then 3 else 0) +
      (if g p = true ∧ liveNeighbors g p = 3 then 5 else 0) +
      (if g p = false ∧ liveNeighbors g p = 2 then 7 else 0) +
      (if g p = false ∧ liveNeighbors g p = 4 then 4 else 0) := by
  rw [sens1_eq_sum9]
  have hself : indChange g (coordAdd p (0, 0)) p =
      if lifeRule (!(g p)) (liveNeighbors g p) != g p then 1 else 0 := by
    unfold indChange step
    rw [coordAdd_zero, liveNeighbors_flip_self']
    simp [flipCell]
  have hnbr : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
      indChange g (coordAdd p (dx, dy)) p =
        if lifeRule (g p) (if g (coordAdd p (dx, dy)) then liveNeighbors g p - 1 else liveNeighbors g p + 1) != g p
        then 1 else 0 := by
    intro dx dy h1 h2 h3 h4 hne
    have hneq : p ≠ coordAdd p (dx, dy) := by
      rcases p with ⟨px, py⟩; intro h; simp only [coordAdd, Prod.mk.injEq] at h; omega
    have hin : InBox 1 (coordSub p (coordAdd p (dx, dy))) := by
      rcases p with ⟨px, py⟩; simp only [InBox, coordSub, coordAdd]; omega
    unfold indChange step
    rw [liveNeighbors_flip_nbr g (coordAdd p (dx, dy)) p hin hneq]
    simp [flipCell, hneq]
  rw [hself,
      hnbr (-1) (-1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hnbr (-1) 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hnbr (-1) 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hnbr 0 (-1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
      hnbr 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
      hnbr 1 (-1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hnbr 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hnbr 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
  have hsum_nbrs :
      (if g (coordAdd p (-1, -1)) then (1 : Int) else 0) +
      (if g (coordAdd p (-1,  0)) then (1 : Int) else 0) +
      (if g (coordAdd p (-1,  1)) then (1 : Int) else 0) +
      (if g (coordAdd p ( 0, -1)) then (1 : Int) else 0) +
      (if g (coordAdd p ( 0,  1)) then (1 : Int) else 0) +
      (if g (coordAdd p ( 1, -1)) then (1 : Int) else 0) +
      (if g (coordAdd p ( 1,  0)) then (1 : Int) else 0) +
      (if g (coordAdd p ( 1,  1)) then (1 : Int) else 0) = (liveNeighbors g p : Int) := by
    unfold liveNeighbors
    have hbn : ∀ b : Bool, (boolToNat b : Int) = if b then 1 else 0 := fun b => by cases b <;> rfl
    simp only [Int.natCast_add, hbn]
  cases hgp : g p with
  | true =>
    rcases stillLife_live_deg_bounds hstill p hgp with hd | hd
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!true) 2 != true then (1 : Int) else 0) = 1 := rfl
      have hite : ∀ b : Bool, (if lifeRule true (if b then 2 - 1 else 2 + 1) != true then (1 : Int) else 0) = if b then 1 else 0 :=
        fun b => by cases b <;> rfl
      simp only [hs, hite, true_and, Bool.true_eq_false, false_and, ↓reduceIte, Nat.reduceEqDiff]
      omega
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!true) 3 != true then (1 : Int) else 0) = 0 := rfl
      have hite : ∀ b : Bool, (if lifeRule true (if b then 3 - 1 else 3 + 1) != true then (1 : Int) else 0) = 1 - (if b then 1 else 0) :=
        fun b => by cases b <;> rfl
      simp only [hs, hite, true_and, Bool.true_eq_false, false_and, ↓reduceIte, Nat.reduceEqDiff]
      omega
  | false =>
    have hne3 := stillLife_dead_deg_ne3 hstill p hgp
    have hle8 : liveNeighbors g p ≤ 8 := by
      unfold liveNeighbors; have hb : ∀ b, boolToNat b ≤ 1 := fun b => by cases b <;> decide
      have := hb (g (coordAdd p (-1, -1))); have := hb (g (coordAdd p (-1, 0)))
      have := hb (g (coordAdd p (-1, 1))); have := hb (g (coordAdd p (0, -1)))
      have := hb (g (coordAdd p (0, 1))); have := hb (g (coordAdd p (1, -1)))
      have := hb (g (coordAdd p (1, 0))); have := hb (g (coordAdd p (1, 1))); omega
    have hcases : liveNeighbors g p = 0 ∨ liveNeighbors g p = 1 ∨ liveNeighbors g p = 2 ∨
        liveNeighbors g p = 4 ∨ liveNeighbors g p = 5 ∨ liveNeighbors g p = 6 ∨
        liveNeighbors g p = 7 ∨ liveNeighbors g p = 8 := by omega
    rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 0 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 0 - 1 else 0 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 1 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 1 - 1 else 1 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 2 != false then (1 : Int) else 0) = 1 := rfl
      have hite : ∀ b : Bool, (if lifeRule false (if b then 2 - 1 else 2 + 1) != false then (1 : Int) else 0) = 1 - (if b then 1 else 0) := fun b => by cases b <;> rfl
      simp only [hs, hite, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; omega
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 4 != false then (1 : Int) else 0) = 0 := rfl
      have hite : ∀ b : Bool, (if lifeRule false (if b then 4 - 1 else 4 + 1) != false then (1 : Int) else 0) = if b then 1 else 0 := fun b => by cases b <;> rfl
      simp only [hs, hite, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; omega
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 5 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 5 - 1 else 5 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 6 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 6 - 1 else 6 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 7 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 7 - 1 else 7 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl
    · rw [hd] at hsum_nbrs ⊢
      have hs : (if lifeRule (!false) 8 != false then (1 : Int) else 0) = 0 := rfl
      have h0 : ∀ b : Bool, (if lifeRule false (if b then 8 - 1 else 8 + 1) != false then (1 : Int) else 0) = 0 := fun b => by cases b <;> rfl
      simp only [hs, h0, true_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.reduceEqDiff]; rfl

/-- 单个偏移 `δ ∈ [-1, 1]²` 下 `damage1` 项与 `sens1` 项之差的精确 1D/2D 裂项界。 -/
private theorem damage_minus_sens_eq_diffs (g : Grid) (p : Coord) :
    (damage1 g p : Int) - (sens1 g p : Int) =
      let fE q := indChange g q (coordAdd q (1, 0))
      let fW q := indChange g (coordAdd q (1, 0)) q
      let fN q := indChange g q (coordAdd q (0, 1))
      let fS q := indChange g (coordAdd q (0, 1)) q
      let fNE q := indChange g q (coordAdd q (1, 1))
      let fSW q := indChange g (coordAdd q (1, 1)) q
      let fSE q := indChange g q (coordAdd q (1, -1))
      let fNW q := indChange g (coordAdd q (1, -1)) q
      (fE p - fE (p.1 - 1, p.2)) - (fW p - fW (p.1 - 1, p.2)) +
      (fN p - fN (p.1, p.2 - 1)) - (fS p - fS (p.1, p.2 - 1)) +
      (fNE p - fNE (p.1 - 1, p.2 - 1)) - (fSW p - fSW (p.1 - 1, p.2 - 1)) +
      (fSE p - fSE (p.1 - 1, p.2 + 1)) - (fNW p - fNW (p.1 - 1, p.2 + 1)) := by
  rw [damage1_eq_sum9, sens1_eq_sum9]
  rcases p with ⟨px, py⟩
  have h1 : coordAdd (px - 1, py) (1, 0) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h2 : coordAdd (px, py - 1) (0, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h3 : coordAdd (px - 1, py - 1) (1, 1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h4 : coordAdd (px - 1, py + 1) (1, -1) = (px, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h5 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h6 : coordAdd (px, py) (0, -1) = (px, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h7 : coordAdd (px, py) (-1, -1) = (px - 1, py - 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h8 : coordAdd (px, py) (-1, 1) = (px - 1, py + 1) := by dsimp [coordAdd]; apply Prod.ext <;> omega
  have h0 : coordAdd (px, py) (0, 0) = (px, py) := coordAdd_zero (px, py)
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

/-- **主定理 3A（普遍 Fubini 1 步敏感度恒等式 — 零周期性假设）**：
    对 `ℤ²` 上任意静物 `g` 与任意 `N`，盒内总 1 步破坏度 `∑_{q ∈ B_N} |Δ₁(q)|` 与
    `3|S₂| + 5|S₃| + 7|D₂| + 4|D₄|` 的绝对偏差至多为 `24 * (2*N + 1)`！ -/
theorem stillLife_fubini_sensitivity_box (g : Grid) (hstill : step g = g) (N : Nat) :
    let rhs : Int :=
      3 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 2) N : Int) +
      5 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 3) N : Int) +
      7 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 2) N : Int) +
      4 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 4) N : Int)
    rhs - 24 * ((2 * N + 1 : Nat) : Int) ≤ sumBox2D (fun q => (damage1 g q : Int)) N ∧
    sumBox2D (fun q => (damage1 g q : Int)) N ≤ rhs + 24 * ((2 * N + 1 : Nat) : Int) := by
  intro rhs
  have hsens_eq : sumBox2D (fun p => (sens1 g p : Int)) N = rhs := by
    have hfn : (fun p => (sens1 g p : Int)) =
        (fun p =>
          (3 * (if g p = true ∧ liveNeighbors g p = 2 then (1 : Int) else 0) +
           5 * (if g p = true ∧ liveNeighbors g p = 3 then (1 : Int) else 0)) +
          (7 * (if g p = false ∧ liveNeighbors g p = 2 then (1 : Int) else 0) +
           4 * (if g p = false ∧ liveNeighbors g p = 4 then (1 : Int) else 0))) := by
      funext p
      rw [stillLife_sens1_exact hstill p]
      split <;> split <;> split <;> split <;> omega
    rw [hfn, sumBox2D_add, sumBox2D_add, sumBox2D_add,
        sumBox2D_mul_const, sumBox2D_mul_const, sumBox2D_mul_const, sumBox2D_mul_const,
        sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox,
        sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox]
    dsimp only [rhs]; omega
  have hind_b : ∀ a b, (-1 : Int) ≤ indChange g a b ∧ indChange g a b ≤ 1 := by
    intro a b; unfold indChange; split <;> omega
  have hdiff_eq : sumBox2D (fun q => (damage1 g q : Int)) N - sumBox2D (fun p => (sens1 g p : Int)) N =
      sumBox2D (fun p => (damage1 g p : Int) - (sens1 g p : Int)) N := (sumBox2D_sub _ _ N).symm
  let fE : Coord → Int := fun q => indChange g q (coordAdd q (1, 0))
  let fW : Coord → Int := fun q => indChange g (coordAdd q (1, 0)) q
  let fN : Coord → Int := fun q => indChange g q (coordAdd q (0, 1))
  let fS : Coord → Int := fun q => indChange g (coordAdd q (0, 1)) q
  let fNE : Coord → Int := fun q => indChange g q (coordAdd q (1, 1))
  let fSW : Coord → Int := fun q => indChange g (coordAdd q (1, 1)) q
  let fSE : Coord → Int := fun q => indChange g q (coordAdd q (1, -1))
  let fNW : Coord → Int := fun q => indChange g (coordAdd q (1, -1)) q
  let dE : Coord → Int := fun p => fE p - fE (p.1 - 1, p.2)
  let dW : Coord → Int := fun p => fW p - fW (p.1 - 1, p.2)
  let dN : Coord → Int := fun p => fN p - fN (p.1, p.2 - 1)
  let dS : Coord → Int := fun p => fS p - fS (p.1, p.2 - 1)
  let dNE : Coord → Int := fun p => fNE p - fNE (p.1 - 1, p.2 - 1)
  let dSW : Coord → Int := fun p => fSW p - fSW (p.1 - 1, p.2 - 1)
  let dSE : Coord → Int := fun p => fSE p - fSE (p.1 - 1, p.2 + 1)
  let dNW : Coord → Int := fun p => fNW p - fNW (p.1 - 1, p.2 + 1)
  have hfun : (fun p => (damage1 g p : Int) - (sens1 g p : Int)) =
      (fun p => ((dE p - dW p) + (dN p - dS p)) + ((dNE p - dSW p) + (dSE p - dNW p))) := by
    funext p; rw [damage_minus_sens_eq_diffs]
    dsimp only [dE, dW, dN, dS, dNE, dSW, dSE, dNW, fE, fW, fN, fS, fNE, fSW, fSE, fNW]; omega
  rw [hfun, sumBox2D_add, sumBox2D_add, sumBox2D_add,
      sumBox2D_sub dE dW, sumBox2D_sub dN dS, sumBox2D_sub dNE dSW, sumBox2D_sub dSE dNW] at hdiff_eq
  have bE := sumBox2D_diff_x_le fE 1 N (fun q => hind_b _ _)
  have bW := sumBox2D_diff_x_le fW 1 N (fun q => hind_b _ _)
  have bN := sumBox2D_diff_y_le fN 1 N (fun q => hind_b _ _)
  have bS := sumBox2D_diff_y_le fS 1 N (fun q => hind_b _ _)
  have bNE := sumBox2D_diff_pp_le fNE 1 N (fun q => hind_b _ _)
  have bSW := sumBox2D_diff_pp_le fSW 1 N (fun q => hind_b _ _)
  have bSE := sumBox2D_diff_pm_le fSE 1 N (fun q => hind_b _ _)
  have bNW := sumBox2D_diff_pm_le fNW 1 N (fun q => hind_b _ _)
  rw [hsens_eq] at hdiff_eq
  dsimp only [dE, dW, dN, dS, dNE, dSW, dSE, dNW] at hdiff_eq
  omega

/-- **主定理 3B（任意有限静物零误差精确 Fubini 1 步敏感度恒等式）**：
    对支撑于 `[-R, R]²` 内的任意有限静物 `g` 与任意 `N ≥ R + 3`，
    `∑_{q ∈ B_N} |Δ₁(q)| = 3|S₂| + 5|S₃| + 7|D₂| + 4|D₄| ≥ 3|S| + 2|S₃|` 精确成立（零边界误差）！ -/
theorem stillLife_finite_fubini_sensitivity (g : Grid) (hstill : step g = g)
    (R N : Nat) (hsupp : ∀ p : Coord, ¬ InBox R p → g p = false) (hN : N ≥ R + 3) :
    sumBox2D (fun q => (damage1 g q : Int)) N =
      3 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 2) N : Int) +
      5 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 3) N : Int) +
      7 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 2) N : Int) +
      4 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 4) N : Int) := by
  have hsens_eq : sumBox2D (fun p => (sens1 g p : Int)) N =
      3 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 2) N : Int) +
      5 * (countInBox (fun p => g p = true ∧ liveNeighbors g p = 3) N : Int) +
      7 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 2) N : Int) +
      4 * (countInBox (fun p => g p = false ∧ liveNeighbors g p = 4) N : Int) := by
    have hfn : (fun p => (sens1 g p : Int)) =
        (fun p =>
          (3 * (if g p = true ∧ liveNeighbors g p = 2 then (1 : Int) else 0) +
           5 * (if g p = true ∧ liveNeighbors g p = 3 then (1 : Int) else 0)) +
          (7 * (if g p = false ∧ liveNeighbors g p = 2 then (1 : Int) else 0) +
           4 * (if g p = false ∧ liveNeighbors g p = 4 then (1 : Int) else 0))) := by
      funext p; rw [stillLife_sens1_exact hstill p]
      split <;> split <;> split <;> split <;> omega
    rw [hfn, sumBox2D_add, sumBox2D_add, sumBox2D_add,
        sumBox2D_mul_const, sumBox2D_mul_const, sumBox2D_mul_const, sumBox2D_mul_const,
        sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox,
        sumBox2D_indicator_eq_countInBox, sumBox2D_indicator_eq_countInBox]
    omega
  have hind_zero : ∀ q p : Coord,
      (p.1 > (R : Int) + 1 ∨ p.1 < -(R : Int) - 1 ∨ p.2 > (R : Int) + 1 ∨ p.2 < -(R : Int) - 1) →
      indChange g q p = 0 := by
    intro q p hp
    have hdead_nbr : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        g (coordAdd p (dx, dy)) = false := by
      intro dx dy h1 h2 h3 h4
      exact hsupp (coordAdd p (dx, dy)) (by rcases p with ⟨px, py⟩; simp only [InBox, coordAdd]; omega)
    have hgp : g p = false := by
      have := hdead_nbr 0 0 (by omega) (by omega) (by omega) (by omega)
      simpa [coordAdd_zero] using this
    have hln_le1 : liveNeighbors (flipCell g q) p ≤ 1 := by
      have hcell : ∀ a b : Int, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
          boolToNat (flipCell g q (coordAdd p (a, b))) = if coordAdd p (a, b) = q then 1 else 0 := by
        intro a b h1 h2 h3 h4
        unfold flipCell
        rw [hdead_nbr a b h1 h2 h3 h4]
        split <;> rfl
      unfold liveNeighbors
      rw [hcell (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hcell (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hcell (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hcell 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hcell 0 1 (by omega) (by omega) (by omega) (by omega),
          hcell 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hcell 1 0 (by omega) (by omega) (by omega) (by omega),
          hcell 1 1 (by omega) (by omega) (by omega) (by omega)]
      have hne : ∀ a b c d : Int, (a ≠ c ∨ b ≠ d) → coordAdd p (a, b) ≠ coordAdd p (c, d) := by
        intro a b c d h heq; rcases p with ⟨px, py⟩; simp only [coordAdd, Prod.mk.injEq] at heq; omega
      have hzero : ∀ a b c d : Int, (a ≠ c ∨ b ≠ d) → coordAdd p (c, d) = q →
          (if coordAdd p (a, b) = q then (1 : Nat) else 0) = 0 := by
        intro a b c d h hq; rw [← hq]; simp [hne a b c d h]
      by_cases c1 : coordAdd p (-1, -1) = q
      · rw [hzero (-1) 0 (-1) (-1) (Or.inr (by omega)) c1, hzero (-1) 1 (-1) (-1) (Or.inr (by omega)) c1,
            hzero 0 (-1) (-1) (-1) (Or.inl (by omega)) c1, hzero 0 1 (-1) (-1) (Or.inl (by omega)) c1,
            hzero 1 (-1) (-1) (-1) (Or.inl (by omega)) c1, hzero 1 0 (-1) (-1) (Or.inl (by omega)) c1,
            hzero 1 1 (-1) (-1) (Or.inl (by omega)) c1]; simp only [c1, ↓reduceIte]; omega
      · by_cases c2 : coordAdd p (-1, 0) = q
        · rw [hzero (-1) 1 (-1) 0 (Or.inr (by omega)) c2,
              hzero 0 (-1) (-1) 0 (Or.inl (by omega)) c2, hzero 0 1 (-1) 0 (Or.inl (by omega)) c2,
              hzero 1 (-1) (-1) 0 (Or.inl (by omega)) c2, hzero 1 0 (-1) 0 (Or.inl (by omega)) c2,
              hzero 1 1 (-1) 0 (Or.inl (by omega)) c2]; simp only [c1, c2, ↓reduceIte]; omega
        · by_cases c3 : coordAdd p (-1, 1) = q
          · rw [hzero 0 (-1) (-1) 1 (Or.inl (by omega)) c3, hzero 0 1 (-1) 1 (Or.inl (by omega)) c3,
                hzero 1 (-1) (-1) 1 (Or.inl (by omega)) c3, hzero 1 0 (-1) 1 (Or.inl (by omega)) c3,
                hzero 1 1 (-1) 1 (Or.inl (by omega)) c3]; simp only [c1, c2, c3, ↓reduceIte]; omega
          · by_cases c4 : coordAdd p (0, -1) = q
            · rw [hzero 0 1 0 (-1) (Or.inr (by omega)) c4, hzero 1 (-1) 0 (-1) (Or.inl (by omega)) c4,
                  hzero 1 0 0 (-1) (Or.inl (by omega)) c4, hzero 1 1 0 (-1) (Or.inl (by omega)) c4]
              simp only [c1, c2, c3, c4, ↓reduceIte]; omega
            · by_cases c5 : coordAdd p (0, 1) = q
              · rw [hzero 1 (-1) 0 1 (Or.inl (by omega)) c5, hzero 1 0 0 1 (Or.inl (by omega)) c5,
                    hzero 1 1 0 1 (Or.inl (by omega)) c5]
                simp only [c1, c2, c3, c4, c5, ↓reduceIte]; omega
              · by_cases c6 : coordAdd p (1, -1) = q
                · rw [hzero 1 0 1 (-1) (Or.inr (by omega)) c6, hzero 1 1 1 (-1) (Or.inr (by omega)) c6]
                  simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]; omega
                · by_cases c7 : coordAdd p (1, 0) = q
                  · rw [hzero 1 1 1 0 (Or.inr (by omega)) c7]
                    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; omega
                  · simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; split <;> omega
    have hst : step (flipCell g q) p = false := by
      unfold step
      have h01 : liveNeighbors (flipCell g q) p = 0 ∨ liveNeighbors (flipCell g q) p = 1 := by omega
      cases flipCell g q p <;> (rcases h01 with h | h <;> rw [h] <;> rfl)
    unfold indChange; rw [hst, hgp]; rfl
  have hdiff0 : sumBox2D (fun q => (damage1 g q : Int)) N - sumBox2D (fun p => (sens1 g p : Int)) N = 0 := by
    rw [← sumBox2D_sub]
    let fE : Coord → Int := fun q => indChange g q (coordAdd q (1, 0))
    let fW : Coord → Int := fun q => indChange g (coordAdd q (1, 0)) q
    let fN : Coord → Int := fun q => indChange g q (coordAdd q (0, 1))
    let fS : Coord → Int := fun q => indChange g (coordAdd q (0, 1)) q
    let fNE : Coord → Int := fun q => indChange g q (coordAdd q (1, 1))
    let fSW : Coord → Int := fun q => indChange g (coordAdd q (1, 1)) q
    let fSE : Coord → Int := fun q => indChange g q (coordAdd q (1, -1))
    let fNW : Coord → Int := fun q => indChange g (coordAdd q (1, -1)) q
    let dE : Coord → Int := fun p => fE p - fE (p.1 - 1, p.2)
    let dW : Coord → Int := fun p => fW p - fW (p.1 - 1, p.2)
    let dN : Coord → Int := fun p => fN p - fN (p.1, p.2 - 1)
    let dS : Coord → Int := fun p => fS p - fS (p.1, p.2 - 1)
    let dNE : Coord → Int := fun p => fNE p - fNE (p.1 - 1, p.2 - 1)
    let dSW : Coord → Int := fun p => fSW p - fSW (p.1 - 1, p.2 - 1)
    let dSE : Coord → Int := fun p => fSE p - fSE (p.1 - 1, p.2 + 1)
    let dNW : Coord → Int := fun p => fNW p - fNW (p.1 - 1, p.2 + 1)
    have hfun : (fun p => (damage1 g p : Int) - (sens1 g p : Int)) =
        (fun p => ((dE p - dW p) + (dN p - dS p)) + ((dNE p - dSW p) + (dSE p - dNW p))) := by
      funext p; rw [damage_minus_sens_eq_diffs]
      dsimp only [dE, dW, dN, dS, dNE, dSW, dSE, dNW, fE, fW, fN, fS, fNE, fSW, fSE, fNW]; omega
    rw [hfun, sumBox2D_add, sumBox2D_add, sumBox2D_add,
        sumBox2D_sub dE dW, sumBox2D_sub dN dS, sumBox2D_sub dNE dSW, sumBox2D_sub dSE dNW]
    dsimp only [dE, dW, dN, dS, dNE, dSW, dSE, dNW]
    rw [sumBox2D_diff_x, sumBox2D_diff_x, sumBox2D_diff_y, sumBox2D_diff_y,
        sumBox2D_diff_pp, sumBox2D_diff_pp, sumBox2D_diff_pm, sumBox2D_diff_pm]
    dsimp only [fE, fW, fN, fS, fNE, fSW, fSE, fNW, coordAdd]
    rw [sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun y _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl),
        sumRange_zero _ _ _ (fun x _ _ => by rw [hind_zero _ _ (by omega), hind_zero _ _ (by omega)]; rfl)]
    omega
  omega

/-! ### 第六部分：周期-2 竖直百叶窗（VVB）双列全局刚性唯一延拓定理（零周期性假设） -/

/-- 标准周期-2 竖直百叶窗 `VVB`（相对偏移 `x₀`：`t=0` 时 `(x - x₀) % 4 ∈ {0, 1}` 活，`{2, 3}` 死）。 -/
def vvbGrid (x₀ : Int) : Grid :=
  fun p => decide ((p.1 - x₀) % 4 = 0 ∨ (p.1 - x₀) % 4 = 1)

/-- 核心单步推进引理（纯局部、无任何周期性假设）：
    对任意周期-2 振荡器 `(g₀, g₁)`（`step g₀ = g₁ ∧ step g₁ = g₀`），
    只要在相邻两列 `x₀ - 2, x₀ - 1` 上 `g₀ = false` 且 `g₁ = true`，
    则相邻右方两列 `x₀, x₀ + 1` 被唯一强制为 `g₀ = true` 且 `g₁ = false`！ -/
private theorem vvb_push_two_cols_right {g₀ g₁ : Grid}
    (h01 : step g₀ = g₁) (h10 : step g₁ = g₀) (x₀ : Int)
    (hm2_0 : ∀ y, g₀ (x₀ - 2, y) = false) (_hm2_1 : ∀ y, g₁ (x₀ - 2, y) = true)
    (hm1_0 : ∀ y, g₀ (x₀ - 1, y) = false) (hm1_1 : ∀ y, g₁ (x₀ - 1, y) = true) :
    (∀ y, g₀ (x₀, y) = true) ∧ (∀ y, g₁ (x₀, y) = false) ∧
    (∀ y, g₀ (x₀ + 1, y) = true) ∧ (∀ y, g₁ (x₀ + 1, y) = false) := by
  have hx0_0 : ∀ y : Int, g₀ (x₀, y) = true := by
    intro y
    have hstep : step g₀ (x₀ - 1, y) = true := by rw [h01, hm1_1 y]
    unfold step liveNeighbors coordAdd at hstep
    have h0 : g₀ (x₀ - 1, y) = false := hm1_0 y
    have h1 : g₀ (x₀ - 1 + -1, y + -1) = false := by have := hm2_0 (y - 1); rwa [show x₀ - 1 + -1 = x₀ - 2 by omega, show y + -1 = y - 1 by omega]
    have h2 : g₀ (x₀ - 1 + -1, y + 0) = false := by have := hm2_0 y; rwa [show x₀ - 1 + -1 = x₀ - 2 by omega, show y + 0 = y by omega]
    have h3 : g₀ (x₀ - 1 + -1, y + 1) = false := by have := hm2_0 (y + 1); rwa [show x₀ - 1 + -1 = x₀ - 2 by omega]
    have h4 : g₀ (x₀ - 1 + 0, y + -1) = false := by have := hm1_0 (y - 1); rwa [show x₀ - 1 + 0 = x₀ - 1 by omega, show y + -1 = y - 1 by omega]
    have h5 : g₀ (x₀ - 1 + 0, y + 1) = false := by have := hm1_0 (y + 1); rwa [show x₀ - 1 + 0 = x₀ - 1 by omega]
    rw [h0, h1, h2, h3, h4, h5] at hstep
    have hc : x₀ - 1 + 1 = x₀ := by omega
    have hy0 : y + 0 = y := by omega
    rw [hc, hy0] at hstep
    cases hgy : g₀ (x₀, y) with
    | true => rfl
    | false =>
      rw [hgy] at hstep
      cases ha : g₀ (x₀, y + -1) <;> cases hb : g₀ (x₀, y + 1) <;> rw [ha, hb] at hstep <;> cases hstep
  have hx0_1_and_x1_1 : ∀ y : Int, g₁ (x₀, y) = false ∧ g₁ (x₀ + 1, y) = false := by
    intro y
    have h1 : g₁ (x₀ + -1, y + 1 + -1) = true := by
      have := hm1_1 y; rwa [show x₀ + -1 = x₀ - 1 by omega, show y + 1 + -1 = y by omega]
    have h2 : g₁ (x₀ + -1, y + 1 + 0) = true := by
      have := hm1_1 (y + 1); rwa [show x₀ + -1 = x₀ - 1 by omega, show y + 1 + 0 = y + 1 by omega]
    have h3 : g₁ (x₀ + -1, y + 1 + 1) = true := by
      have := hm1_1 (y + 2); rwa [show x₀ + -1 = x₀ - 1 by omega, show y + 1 + 1 = y + 2 by omega]
    have hle3 : liveNeighbors g₁ (x₀, y + 1) ≤ 3 := by
      have hst : step g₁ (x₀, y + 1) = true := by rw [h10, hx0_0 (y + 1)]
      unfold step at hst
      cases hln : liveNeighbors g₁ (x₀, y + 1) with
      | zero => omega
      | succ n1 => cases n1 with
        | zero => omega
        | succ n2 => cases n2 with
          | zero => omega
          | succ n3 => cases n3 with
            | zero => omega
            | succ _ => rw [hln] at hst; cases hc : g₁ (x₀, y + 1) <;> rw [hc] at hst <;> cases hst
    unfold liveNeighbors coordAdd at hle3
    have hc1 : x₀ + 0 = x₀ := by omega
    have hc2 : y + 1 + -1 = y := by omega
    rw [h1, h2, h3, hc1, hc2] at hle3
    constructor
    · cases hv : g₁ (x₀, y) with
      | false => rfl
      | true => rw [hv] at hle3; simp only [boolToNat, ↓reduceIte] at hle3; omega
    · cases hv : g₁ (x₀ + 1, y) with
      | false => rfl
      | true => rw [hv] at hle3; simp only [boolToNat, ↓reduceIte] at hle3; omega
  have hx0_1 : ∀ y : Int, g₁ (x₀, y) = false := fun y => (hx0_1_and_x1_1 y).1
  have hx1_1 : ∀ y : Int, g₁ (x₀ + 1, y) = false := fun y => (hx0_1_and_x1_1 y).2
  have hx1_0 : ∀ y : Int, g₀ (x₀ + 1, y) = true := by
    intro y
    cases hv : g₀ (x₀ + 1, y) with
    | true => rfl
    | false =>
      exfalso
      have hdie : step g₀ (x₀, y) = false := by rw [h01, hx0_1 y]
      unfold step liveNeighbors coordAdd at hdie
      have hl1 : g₀ (x₀ + -1, y + -1) = false := by have := hm1_0 (y - 1); rwa [show x₀ + -1 = x₀ - 1 by omega, show y + -1 = y - 1 by omega]
      have hl2 : g₀ (x₀ + -1, y + 0) = false := by have := hm1_0 y; rwa [show x₀ + -1 = x₀ - 1 by omega, show y + 0 = y by omega]
      have hl3 : g₀ (x₀ + -1, y + 1) = false := by have := hm1_0 (y + 1); rwa [show x₀ + -1 = x₀ - 1 by omega]
      have hc0 : g₀ (x₀, y) = true := hx0_0 y
      have hc1 : g₀ (x₀ + 0, y + -1) = true := by have := hx0_0 (y - 1); rwa [show x₀ + 0 = x₀ by omega, show y + -1 = y - 1 by omega]
      have hc2 : g₀ (x₀ + 0, y + 1) = true := by have := hx0_0 (y + 1); rwa [show x₀ + 0 = x₀ by omega]
      rw [hl1, hl2, hl3, hc0, hc1, hc2, show y + 0 = y by omega, hv] at hdie
      have hboth : g₀ (x₀ + 1, y - 1) = true ∧ g₀ (x₀ + 1, y + 1) = true := by
        rw [show y + -1 = y - 1 by omega] at hdie
        cases ha : g₀ (x₀ + 1, y - 1) <;> cases hb : g₀ (x₀ + 1, y + 1) <;>
          rw [ha, hb] at hdie <;> first | exact ⟨rfl, rfl⟩ | cases hdie
      have hbirth_right : ∀ z : Int, g₀ (x₀ + 1, z) = true →
          g₁ (x₀ + 2, z - 1) = true ∧ g₁ (x₀ + 2, z) = true ∧ g₁ (x₀ + 2, z + 1) = true := by
        intro z hz
        have hst : step g₁ (x₀ + 1, z) = true := by rw [h10, hz]
        unfold step liveNeighbors coordAdd at hst
        have z0 : g₁ (x₀ + 1, z) = false := hx1_1 z
        have z1 : g₁ (x₀ + 1 + -1, z + -1) = false := by have := hx0_1 (z - 1); rwa [show x₀ + 1 + -1 = x₀ by omega, show z + -1 = z - 1 by omega]
        have z2 : g₁ (x₀ + 1 + -1, z + 0) = false := by have := hx0_1 z; rwa [show x₀ + 1 + -1 = x₀ by omega, show z + 0 = z by omega]
        have z3 : g₁ (x₀ + 1 + -1, z + 1) = false := by have := hx0_1 (z + 1); rwa [show x₀ + 1 + -1 = x₀ by omega]
        have z4 : g₁ (x₀ + 1 + 0, z + -1) = false := by have := hx1_1 (z - 1); rwa [show x₀ + 1 + 0 = x₀ + 1 by omega, show z + -1 = z - 1 by omega]
        have z5 : g₁ (x₀ + 1 + 0, z + 1) = false := by have := hx1_1 (z + 1); rwa [show x₀ + 1 + 0 = x₀ + 1 by omega]
        rw [z0, z1, z2, z3, z4, z5, show x₀ + 1 + 1 = x₀ + 2 by omega,
            show z + -1 = z - 1 by omega, show z + 0 = z by omega] at hst
        cases a1 : g₁ (x₀ + 2, z - 1) <;> cases a2 : g₁ (x₀ + 2, z) <;> cases a3 : g₁ (x₀ + 2, z + 1) <;>
          rw [a1, a2, a3] at hst <;> first | exact ⟨rfl, rfl, rfl⟩ | cases hst
      have hr1 := hbirth_right (y - 1) hboth.1
      have hr2 := hbirth_right (y + 1) hboth.2
      have hborn : step g₁ (x₀ + 1, y) = true := by
        unfold step liveNeighbors coordAdd
        have z0 : g₁ (x₀ + 1, y) = false := hx1_1 y
        have z1 : g₁ (x₀ + 1 + -1, y + -1) = false := by have := hx0_1 (y - 1); rwa [show x₀ + 1 + -1 = x₀ by omega, show y + -1 = y - 1 by omega]
        have z2 : g₁ (x₀ + 1 + -1, y + 0) = false := by have := hx0_1 y; rwa [show x₀ + 1 + -1 = x₀ by omega, show y + 0 = y by omega]
        have z3 : g₁ (x₀ + 1 + -1, y + 1) = false := by have := hx0_1 (y + 1); rwa [show x₀ + 1 + -1 = x₀ by omega]
        have z4 : g₁ (x₀ + 1 + 0, y + -1) = false := by have := hx1_1 (y - 1); rwa [show x₀ + 1 + 0 = x₀ + 1 by omega, show y + -1 = y - 1 by omega]
        have z5 : g₁ (x₀ + 1 + 0, y + 1) = false := by have := hx1_1 (y + 1); rwa [show x₀ + 1 + 0 = x₀ + 1 by omega]
        have w1 : g₁ (x₀ + 1 + 1, y + -1) = true := by have := hr1.2.1; rwa [show x₀ + 1 + 1 = x₀ + 2 by omega, show y + -1 = y - 1 by omega]
        have w2 : g₁ (x₀ + 1 + 1, y + 0) = true := by
          have := hr1.2.2
          rw [show y - 1 + 1 = y by omega] at this
          rwa [show x₀ + 1 + 1 = x₀ + 2 by omega, show y + 0 = y by omega]
        have w3 : g₁ (x₀ + 1 + 1, y + 1) = true := by have := hr2.2.1; rwa [show x₀ + 1 + 1 = x₀ + 2 by omega]
        rw [z0, z1, z2, z3, z4, z5, w1, w2, w3]; rfl
      rw [h10, hv] at hborn
      cases hborn
  exact ⟨hx0_0, hx0_1, hx1_0, hx1_1⟩

/-- 向右全半平面归纳延拓：`col(x₀ - 2), col(x₀ - 1)` 锁定全部 `x ≥ x₀ - 2`。 -/
private theorem vvb_push_right_all {g₀ g₁ : Grid}
    (h01 : step g₀ = g₁) (h10 : step g₁ = g₀) (x₀ : Int)
    (hm2_0 : ∀ y, g₀ (x₀ - 2, y) = false) (hm2_1 : ∀ y, g₁ (x₀ - 2, y) = true)
    (hm1_0 : ∀ y, g₀ (x₀ - 1, y) = false) (hm1_1 : ∀ y, g₁ (x₀ - 1, y) = true) :
    ∀ (k : Nat) (y : Int),
      g₀ (x₀ + (k : Int), y) = vvbGrid x₀ (x₀ + (k : Int), y) ∧
      g₁ (x₀ + (k : Int), y) = !(vvbGrid x₀ (x₀ + (k : Int), y)) := by
  have hind : ∀ n : Nat,
      (∀ y, g₀ (x₀ + 4 * (n : Int) - 2, y) = false) ∧ (∀ y, g₁ (x₀ + 4 * (n : Int) - 2, y) = true) ∧
      (∀ y, g₀ (x₀ + 4 * (n : Int) - 1, y) = false) ∧ (∀ y, g₁ (x₀ + 4 * (n : Int) - 1, y) = true) := by
    intro n
    induction n with
    | zero => simpa using ⟨hm2_0, hm2_1, hm1_0, hm1_1⟩
    | succ m ih =>
      rcases ih with ⟨a0, a1, b0, b1⟩
      have h1 := vvb_push_two_cols_right h01 h10 (x₀ + 4 * (m : Int)) a0 a1 b0 b1
      rcases h1 with ⟨c0, c1, d0, d1⟩
      have h2 := vvb_push_two_cols_right h10 h01 (x₀ + 4 * (m : Int) + 2)
        (fun y => by simpa [show x₀ + 4 * (m : Int) + 2 - 2 = x₀ + 4 * (m : Int) by omega] using c1 y)
        (fun y => by simpa [show x₀ + 4 * (m : Int) + 2 - 2 = x₀ + 4 * (m : Int) by omega] using c0 y)
        (fun y => by simpa [show x₀ + 4 * (m : Int) + 2 - 1 = x₀ + 4 * (m : Int) + 1 by omega] using d1 y)
        (fun y => by simpa [show x₀ + 4 * (m : Int) + 2 - 1 = x₀ + 4 * (m : Int) + 1 by omega] using d0 y)
      rcases h2 with ⟨e1, e0, f1, f0⟩
      refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
      · have := e0 y; rwa [show x₀ + 4 * ((m + 1 : Nat) : Int) - 2 = x₀ + 4 * (m : Int) + 2 by omega]
      · have := e1 y; rwa [show x₀ + 4 * ((m + 1 : Nat) : Int) - 2 = x₀ + 4 * (m : Int) + 2 by omega]
      · have := f0 y; rwa [show x₀ + 4 * ((m + 1 : Nat) : Int) - 1 = x₀ + 4 * (m : Int) + 2 + 1 by omega]
      · have := f1 y; rwa [show x₀ + 4 * ((m + 1 : Nat) : Int) - 1 = x₀ + 4 * (m : Int) + 2 + 1 by omega]
  intro k y
  let n := k / 4
  let r := k % 4
  have hk : k = 4 * n + r := by dsimp [n, r]; omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp [r]; omega
  rcases hind n with ⟨a0, a1, b0, b1⟩
  rcases vvb_push_two_cols_right h01 h10 (x₀ + 4 * (n : Int)) a0 a1 b0 b1 with ⟨c0, c1, d0, d1⟩
  rcases hind (n + 1) with ⟨e0, e1, f0, f1⟩
  rcases hr with hr0 | hr1 | hr2 | hr3
  · have hxk : x₀ + (k : Int) = x₀ + 4 * (n : Int) := by omega
    rw [hxk, c0 y, c1 y]; unfold vvbGrid; simp only [show x₀ + 4 * (n : Int) - x₀ = 4 * (n : Int) by omega]
    have hm : (4 * (n : Int)) % 4 = 0 := by omega
    simp [hm]
  · have hxk : x₀ + (k : Int) = x₀ + 4 * (n : Int) + 1 := by omega
    rw [hxk, d0 y, d1 y]; unfold vvbGrid; simp only [show x₀ + 4 * (n : Int) + 1 - x₀ = 4 * (n : Int) + 1 by omega]
    have hm : (4 * (n : Int) + 1) % 4 = 1 := by omega
    simp [hm]
  · have hxk : x₀ + (k : Int) = x₀ + 4 * ((n + 1 : Nat) : Int) - 2 := by omega
    rw [hxk, e0 y, e1 y]; unfold vvbGrid; simp only [show x₀ + 4 * ((n + 1 : Nat) : Int) - 2 - x₀ = 4 * (n : Int) + 2 by omega]
    have hm : (4 * (n : Int) + 2) % 4 = 2 := by omega
    simp [hm]
  · have hxk : x₀ + (k : Int) = x₀ + 4 * ((n + 1 : Nat) : Int) - 1 := by omega
    rw [hxk, f0 y, f1 y]; unfold vvbGrid; simp only [show x₀ + 4 * ((n + 1 : Nat) : Int) - 1 - x₀ = 4 * (n : Int) + 3 by omega]
    have hm : (4 * (n : Int) + 3) % 4 = 3 := by omega
    simp [hm]

/-- **主定理 4（周期-2 百叶窗双列全局唯一延拓刚性定理 — 零周期性假设）**：
    设 `g` 为标准 `B3/S23` 中的**任意**周期-2 振荡器（`step (step g) = g`，无需任何空间周期性假设！）。
    只要存在相邻两列 `x₀ - 2` 与 `x₀ - 1` 满足在 `t = 0` 全死而在 `t = 1` 全活，
    则 `g` 在**整个无限平面 `ℤ²`** 上被唯一锁定为 `vvbGrid x₀`！ -/
theorem vvb_two_columns_force_plane (g : Grid) (hp2 : step (step g) = g) (x₀ : Int)
    (hm2_0 : ∀ y, g (x₀ - 2, y) = false) (hm2_1 : ∀ y, step g (x₀ - 2, y) = true)
    (hm1_0 : ∀ y, g (x₀ - 1, y) = false) (hm1_1 : ∀ y, step g (x₀ - 1, y) = true) :
    g = vvbGrid x₀ := by
  funext ⟨x, y⟩
  by_cases hx : x₀ ≤ x
  · have hk : x = x₀ + ((x - x₀).toNat : Int) := by omega
    rw [hk]
    exact (vvb_push_right_all rfl hp2 x₀ hm2_0 hm2_1 hm1_0 hm1_1 (x - x₀).toNat y).1
  · let gR : Grid := fun p => g (-p.1, p.2)
    have hstepR : ∀ h : Grid, step (fun p => h (-p.1, p.2)) = fun p => step h (-p.1, p.2) := by
      intro h; funext ⟨ax, ay⟩
      unfold step liveNeighbors coordAdd
      dsimp only
      have h1 : -ax + -1 = -(ax + 1) := by omega
      have h2 : -ax + 0 = -(ax + 0) := by omega
      have h3 : -ax + 1 = -(ax + -1) := by omega
      rw [h1, h2, h3]
      congr 1; omega
    have hp2R : step (step gR) = gR := by
      dsimp only [gR]; rw [hstepR, hstepR, hp2]
    let x₀R : Int := -(x₀ - 3)
    have hr_m2_0 : ∀ z, gR (x₀R - 2, z) = false := fun z => by
      dsimp only [gR, x₀R]; rw [show -(-(x₀ - 3) - 2) = x₀ - 1 by omega]; exact hm1_0 z
    have hr_m2_1 : ∀ z, step gR (x₀R - 2, z) = true := fun z => by
      have hs := congrFun (hstepR g) (x₀R - 2, z)
      change step gR (x₀R - 2, z) = step g (-(x₀R - 2), z) at hs
      rw [hs]; dsimp only [x₀R]; rw [show -(-(x₀ - 3) - 2) = x₀ - 1 by omega]; exact hm1_1 z
    have hr_m1_0 : ∀ z, gR (x₀R - 1, z) = false := fun z => by
      dsimp only [gR, x₀R]; rw [show -(-(x₀ - 3) - 1) = x₀ - 2 by omega]; exact hm2_0 z
    have hr_m1_1 : ∀ z, step gR (x₀R - 1, z) = true := fun z => by
      have hs := congrFun (hstepR g) (x₀R - 1, z)
      change step gR (x₀R - 1, z) = step g (-(x₀R - 1), z) at hs
      rw [hs]; dsimp only [x₀R]; rw [show -(-(x₀ - 3) - 1) = x₀ - 2 by omega]; exact hm2_1 z
    by_cases hmid : x = x₀ - 1 ∨ x = x₀ - 2
    · rcases hmid with rfl | rfl
      · rw [hm1_0 y]; unfold vvbGrid; simp only [show x₀ - 1 - x₀ = -1 by omega]; decide
      · rw [hm2_0 y]; unfold vvbGrid; simp only [show x₀ - 2 - x₀ = -2 by omega]; decide
    · have hle : x₀R ≤ -x := by dsimp only [x₀R]; omega
      have hres := (vvb_push_right_all rfl hp2R x₀R hr_m2_0 hr_m2_1 hr_m1_0 hr_m1_1 (-x - x₀R).toNat y).1
      have heqx : x₀R + ((-x - x₀R).toNat : Int) = -x := by omega
      rw [heqx] at hres
      dsimp only [gR] at hres
      rw [Int.neg_neg] at hres
      rw [hres]
      unfold vvbGrid
      dsimp only [x₀R]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

/-- **推论（VVB 半平面唯一延拓定理）**：
    任意周期-2 振荡器若在任意左半平面 `{ (x, y) | x < x_cut }` 上与 `vvbGrid 0` 同步一致，
    则在全平面 `ℤ²` 上必恒等于 `vvbGrid 0`！ -/
theorem vvb_halfplane_unique_continuation (g : Grid) (hp2 : step (step g) = g) (x_cut : Int)
    (hleft0 : ∀ x y : Int, x < x_cut → g (x, y) = vvbGrid 0 (x, y))
    (hleft1 : ∀ x y : Int, x < x_cut → step g (x, y) = !(vvbGrid 0 (x, y))) :
    g = vvbGrid 0 := by
  let x₀ : Int := x_cut - (x_cut % 4)
  have hx0_mod : x₀ % 4 = 0 := by dsimp only [x₀]; omega
  have hx0_le : x₀ ≤ x_cut := by dsimp only [x₀]; omega
  have hm2_0 : ∀ y, g (x₀ - 2, y) = false := fun y => by
    rw [hleft0 (x₀ - 2) y (by omega)]; unfold vvbGrid; simp only [Int.sub_zero]
    have : (x₀ - 2) % 4 = 2 := by omega
    simp [this]
  have hm2_1 : ∀ y, step g (x₀ - 2, y) = true := fun y => by
    rw [hleft1 (x₀ - 2) y (by omega)]; unfold vvbGrid; simp only [Int.sub_zero]
    have : (x₀ - 2) % 4 = 2 := by omega
    simp [this]
  have hm1_0 : ∀ y, g (x₀ - 1, y) = false := fun y => by
    rw [hleft0 (x₀ - 1) y (by omega)]; unfold vvbGrid; simp only [Int.sub_zero]
    have : (x₀ - 1) % 4 = 3 := by omega
    simp [this]
  have hm1_1 : ∀ y, step g (x₀ - 1, y) = true := fun y => by
    rw [hleft1 (x₀ - 1) y (by omega)]; unfold vvbGrid; simp only [Int.sub_zero]
    have : (x₀ - 1) % 4 = 3 := by omega
    simp [this]
  have heq := vvb_two_columns_force_plane g hp2 x₀ hm2_0 hm2_1 hm1_0 hm1_1
  rw [heq]
  funext ⟨x, y⟩
  unfold vvbGrid
  have hiff : (x - x₀) % 4 = 0 ∨ (x - x₀) % 4 = 1 ↔ (x - 0) % 4 = 0 ∨ (x - 0) % 4 = 1 := by omega
  simp [hiff]

end IceNineLife
