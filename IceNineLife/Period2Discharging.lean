/-
  IceNineLife/Period2Discharging.lean

  标准康威生命游戏（B3/S23）中无任何空间周期性或有限支撑假设的
  一般周期-2 振荡器（`step (step g) = g`）两条零 SAT 信任全局放电主定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  本模块基于 `Period2DischargingCert.lean` 与四个并行分片 `Period2DischargingCheckA..D.lean`
  中由 Lean 4 纯内核 `rfl` 零信任核验的打包 3×3 局部放电证书（覆盖全部 `44,919` 个
  3×3 局部相容周期-2 对），对 `ℤ²` 上**任意**周期-2 振荡器 `g`（有限振荡器、周期晶体、
  准晶体、多晶泡沫、任意非周期无穷周期-2 格局）统一严格证明：

  1. **普遍周期-2 振荡器平均密度上界 `ρ_avg(g) ≤ 16/31`（零周期性假设）**：
     - `p2_density_le_16_31_box`：对任意 `step (step g) = g` 与任意 `N`，
       `31 * (|G₀ ∩ B_N| + |G₁ ∩ B_N|) ≤ 32 * (2*N+1)² + 161 * (2*N+1)`；
     - `p2_no_avg_density_gt_16_31`：任何周期-2 振荡器均不可能具有严格大于 `16/31` 的平均下密度。

  2. **普遍周期-2 振荡器 1 步脆弱度锐下界 `φ₁^(p2)(g) ≥ ρ_avg(g)`（零周期性假设，常数 `1` 锐紧）**：
     - `p2_fragile1_ge_avg_live_box`：对任意 `step (step g) = g` 与任意 `N`，
       `|G₀ ∩ B_N| + |G₁ ∩ B_N| ≤ |F₁(G₀) ∩ B_N| + |F₁(G₁) ∩ B_N| + 18 * (2*N+1)`；
     - `p2_finite_fragile1_ge_avg_live`：对任意有限支撑周期-2 振荡器（`G₀` 支撑在 `[-R, R]²` 内），
       取任意 `N ≥ R + 4` 有**零边界误差**精确不等式
       `|G₀ ∩ B_N| + |G₁ ∩ B_N| ≤ |F₁(G₀) ∩ B_N| + |F₁(G₁) ∩ B_N|`！
-/

import IceNineLife.GameOfLife
import IceNineLife.Density
import IceNineLife.StillLifeDischarging
import IceNineLife.Period2DischargingCert
import IceNineLife.Period2DischargingCheckA
import IceNineLife.Period2DischargingCheckB
import IceNineLife.Period2DischargingCheckC
import IceNineLife.Period2DischargingCheckD

namespace IceNineLife

/-! ### 第一部分：二维盒裂项（Telescoping）与 `countInBox` 桥接辅助引理 -/

private theorem p2_sumRange_add (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i + g i) = sumRange a m f + sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem p2_sumRange_sub (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i - g i) = sumRange a m f - sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem p2_sumRange_const (a : Int) (m : Nat) (c : Int) :
    sumRange a m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem p2_sumRange_congr (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = g i) :
    sumRange a m f = sumRange a m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (a + (k : Int)) (by omega) (by omega)]

private theorem p2_sumRange_le (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i ≤ g i) :
    sumRange a m f ≤ sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i h1 h2 => h i h1 (by omega))
    have h2 := h (a + (k : Int)) (by omega) (by omega)
    omega

private theorem p2_sumRange_zero (a : Int) (m : Nat) (f : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = 0) :
    sumRange a m f = 0 := by
  rw [p2_sumRange_congr a m f (fun _ => 0) h, p2_sumRange_const]; omega

private theorem p2_sumRange_tel_left (a : Int) (m : Nat) (h : Int → Int) :
    sumRange a m (fun i => h i - h (i - 1)) = h (a + (m : Int) - 1) - h (a - 1) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : a + ((k + 1 : Nat) : Int) - 1 = a + (k : Int) := by omega
    rw [h1]; omega

private theorem p2_sumRange_tel_right (a : Int) (m : Nat) (h : Int → Int) :
    sumRange a m (fun i => h i - h (i + 1)) = h a - h (a + (m : Int)) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : a + ((k + 1 : Nat) : Int) = a + (k : Int) + 1 := by omega
    rw [h1]; omega

private theorem p2_sumRange_swap (ax ay : Int) (mx my : Nat) (f : Int → Int → Int) :
    sumRange ax mx (fun x => sumRange ay my (fun y => f x y)) =
    sumRange ay my (fun y => sumRange ax mx (fun x => f x y)) := by
  induction mx with
  | zero =>
    simp only [sumRange]
    exact (p2_sumRange_zero ay my _ (fun _ _ _ => rfl)).symm
  | succ kx ih =>
    simp only [sumRange, ih]
    rw [← p2_sumRange_add]

private theorem p2_sumBox2D_add (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p + g p) N = sumBox2D f N + sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) + g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) +
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact p2_sumRange_add _ _ _ _
  rw [h, p2_sumRange_add]

private theorem p2_sumBox2D_sub (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p - g p) N = sumBox2D f N - sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) - g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) -
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact p2_sumRange_sub _ _ _ _
  rw [h, p2_sumRange_sub]

private theorem p2_sumBox2D_const (c : Int) (N : Nat) :
    sumBox2D (fun _ => c) N = ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * c) := by
  unfold sumBox2D
  have h : (fun _ : Int => sumRange (-(N : Int)) (2 * N + 1) (fun _ => c)) =
      (fun _ : Int => ((2 * N + 1 : Nat) : Int) * c) := by
    funext _; exact p2_sumRange_const _ _ _
  rw [h, p2_sumRange_const]

private theorem p2_sumBox2D_le (f g : Coord → Int) (N : Nat)
    (h : ∀ p : Coord, InBox N p → f p ≤ g p) :
    sumBox2D f N ≤ sumBox2D g N := by
  unfold sumBox2D
  apply p2_sumRange_le; intro x hx1 hx2
  apply p2_sumRange_le; intro y hy1 hy2
  exact h (x, y) ⟨by omega, by omega, by omega, by omega⟩

private theorem p2_sumBox2D_mul_const (c : Int) (f : Coord → Int) (N : Nat) :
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

private theorem p2_sumBox2D_diff_x (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) := by
  unfold sumBox2D; rw [p2_sumRange_swap]
  apply p2_sumRange_congr; intro y _ _
  rw [p2_sumRange_tel_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

private theorem p2_sumBox2D_diff_y (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) := by
  unfold sumBox2D
  apply p2_sumRange_congr; intro x _ _
  rw [p2_sumRange_tel_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

private theorem p2_sumBox2D_diff_pp (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 - 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) +
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, (N : Int)) - φ (x - 1, -(N : Int) - 1)) := by
  have hsplit : (fun p : Coord => φ p - φ (p.1 - 1, p.2 - 1)) =
      (fun p => (φ p - φ (p.1 - 1, p.2)) + (φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 - 1))) := by
    funext p; omega
  rw [hsplit, p2_sumBox2D_add, p2_sumBox2D_diff_x]
  have h2 := p2_sumBox2D_diff_y (fun q => φ (q.1 - 1, q.2)) N
  simpa using congrArg (fun z => sumRange (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) + z) h2

private theorem p2_sumBox2D_diff_pm (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 + 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) +
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) := by
  have hsplit : (fun p : Coord => φ p - φ (p.1 - 1, p.2 + 1)) =
      (fun p => (φ p - φ (p.1 - 1, p.2)) + (φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 + 1))) := by
    funext p; omega
  rw [hsplit, p2_sumBox2D_add, p2_sumBox2D_diff_x]
  have h2 : sumBox2D (fun p => φ (p.1 - 1, p.2) - φ (p.1 - 1, p.2 + 1)) N =
      sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) := by
    unfold sumBox2D
    apply p2_sumRange_congr; intro x _ _
    rw [p2_sumRange_tel_right]
    have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
    rw [hN]
  rw [h2]

private theorem p2_sumBox2D_diff_x_upper (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [p2_sumBox2D_diff_x]
  have h := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  rw [p2_sumRange_const] at h
  have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  omega

private theorem p2_sumBox2D_diff_y_upper (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [p2_sumBox2D_diff_y]
  have h := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) (fun _ => 2 * B)
    (fun x _ _ => by have h1 := hb (x, (N : Int)); have h2 := hb (x, -(N : Int) - 1); omega)
  rw [p2_sumRange_const] at h
  have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  omega

private theorem p2_sumBox2D_diff_pp_upper (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 - 1)) N ≤ 4 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [p2_sumBox2D_diff_pp]
  have hx := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hy := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun x => φ (x - 1, (N : Int)) - φ (x - 1, -(N : Int) - 1)) (fun _ => 2 * B)
    (fun x _ _ => by have h1 := hb (x - 1, (N : Int)); have h2 := hb (x - 1, -(N : Int) - 1); omega)
  rw [p2_sumRange_const] at hx hy
  have hm : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  have h4 : 4 * B * ((2 * N + 1 : Nat) : Int) = 2 * (2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]; omega
  omega

private theorem p2_sumBox2D_diff_pm_upper (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2 + 1)) N ≤ 4 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [p2_sumBox2D_diff_pm]
  have hx := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
    (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
  have hy := p2_sumRange_le (-(N : Int)) (2 * N + 1)
    (fun x => φ (x - 1, -(N : Int)) - φ (x - 1, (N : Int) + 1)) (fun _ => 2 * B)
    (fun x _ _ => by have h1 := hb (x - 1, -(N : Int)); have h2 := hb (x - 1, (N : Int) + 1); omega)
  rw [p2_sumRange_const] at hx hy
  have hm : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
  have h4 : 4 * B * ((2 * N + 1 : Nat) : Int) = 2 * (2 * B * ((2 * N + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]; omega
  omega

section P2CountBridge
open Classical

private theorem p2_countList_append (P : Coord → Prop) (A B : List Coord) :
    countList P (A ++ B) = countList P A + countList P B := by
  induction A with
  | nil => simp [countList]
  | cons a as ih => simp only [List.cons_append, countList, ih]; omega

private theorem p2_countList_map_range (P : Coord → Prop) (a : Int) (f : Int → Coord) (m : Nat) :
    (countList P ((List.range m).map (fun i : Nat => f (a + (i : Int)))) : Int) =
    sumRange a m (fun z => if P (f z) then (1 : Int) else 0) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, p2_countList_append]
    simp only [countList, Nat.add_zero, sumRange, Int.natCast_add, ih]
    by_cases h : P (f (a + (k : Int))) <;> simp [h]

private theorem p2_sumBox2D_ind_eq_countInBox_cl (P : Coord → Prop) (N : Nat) :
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
        simp only [List.foldl_cons, List.flatMap_cons, p2_countList_append, Int.natCast_add]
        rw [ih, p2_countList_map_range P (-(N : Int)) (fun y => (x, y)) m]; omega
    have := hfold xs 0; omega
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
    unfold intRange; congr 1; funext i; omega
  unfold countInBox boxCoords sumBox2D
  rw [hint]
  have hmap : (fun (x : Int) => ((List.range (2 * N + 1)).map (fun i : Nat => -(N : Int) + (i : Int))).map (fun y => (x, y))) =
      (fun (x : Int) => (List.range (2 * N + 1)).map (fun j : Nat => (x, -(N : Int) + (j : Int)))) := by
    funext x; rw [List.map_map]; rfl
  rw [hmap, hflat, hrange_fold]

end P2CountBridge

private theorem p2_sumBox2D_ind_eq_countInBox (P : Coord → Prop) [DecidablePred P] (N : Nat) :
    sumBox2D (fun p => if P p then (1 : Int) else 0) N = (countInBox P N : Int) := by
  rw [← p2_sumBox2D_ind_eq_countInBox_cl P N]
  congr 1; funext p; by_cases h : P p <;> simp [h]

/-! ### 第二部分：纯 `Nat` 证书性质提取与三生成元 `D₄` 归约（将 `102` 规范桶提升至全 `512 × 512` 对） -/

private theorem p2Orth1_props (c : Nat) (hc : c < 4096) :
    p2Orth1 c + p2Orth1 (p2SwapOrth c) = 0 ∧
    p2Orth1U (p2FlipLROrth c) = p2Orth1U c ∧
    (-2888 ≤ p2Orth1 c ∧ p2Orth1 c ≤ 2888) := by
  have hall : p2CheckOrthEntryU p2Orth1U 29880 35656 c = true := by
    by_cases h0 : c < 1024
    · exact p2AllPow_true 10 0 _ p2Orth1_sym_0 c (by omega) h0
    · by_cases h1 : c < 2048
      · exact p2AllPow_true 10 1024 _ p2Orth1_sym_1 c (by omega) h1
      · by_cases h2 : c < 3072
        · exact p2AllPow_true 10 2048 _ p2Orth1_sym_2 c (by omega) h2
        · exact p2AllPow_true 10 3072 _ p2Orth1_sym_3 c (by omega) hc
  unfold p2CheckOrthEntryU at hall
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hall
  unfold p2Orth1
  exact ⟨by omega, hall.1.1.2, by omega, by omega⟩

private theorem p2Diag1_props (c : Nat) (hc : c < 256) :
    p2Diag1 c + p2Diag1 (p2SwapDiag c) = 0 ∧
    p2Diag1U (p2FlipLRDiag c) = p2Diag1U c ∧
    (-1209 ≤ p2Diag1 c ∧ p2Diag1 c ≤ 1209) := by
  have hall := p2AllPow_true 8 0 _ p2Diag1_sym c (by omega) hc
  unfold p2CheckDiagEntryU at hall
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hall
  unfold p2Diag1
  exact ⟨by omega, hall.1.1.2, by omega, by omega⟩

private theorem p2Orth2_props (c : Nat) (hc : c < 4096) :
    p2Orth2 c + p2Orth2 (p2SwapOrth c) = 0 ∧
    p2Orth2U (p2FlipLROrth c) = p2Orth2U c ∧
    (-11594 ≤ p2Orth2 c ∧ p2Orth2 c ≤ 11594) := by
  have hall : p2CheckOrthEntryU p2Orth2U 21174 44362 c = true := by
    by_cases h0 : c < 1024
    · exact p2AllPow_true 10 0 _ p2Orth2_sym_0 c (by omega) h0
    · by_cases h1 : c < 2048
      · exact p2AllPow_true 10 1024 _ p2Orth2_sym_1 c (by omega) h1
      · by_cases h2 : c < 3072
        · exact p2AllPow_true 10 2048 _ p2Orth2_sym_2 c (by omega) h2
        · exact p2AllPow_true 10 3072 _ p2Orth2_sym_3 c (by omega) hc
  unfold p2CheckOrthEntryU at hall
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hall
  unfold p2Orth2
  exact ⟨by omega, hall.1.1.2, by omega, by omega⟩

private theorem p2Diag2_props (c : Nat) (hc : c < 256) :
    p2Diag2 c + p2Diag2 (p2SwapDiag c) = 0 ∧
    p2Diag2U (p2FlipLRDiag c) = p2Diag2U c ∧
    (-14694 ≤ p2Diag2 c ∧ p2Diag2 c ≤ 14694) := by
  have hall := p2AllPow_true 8 0 _ p2Diag2_sym c (by omega) hc
  unfold p2CheckDiagEntryU at hall
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hall
  unfold p2Diag2
  exact ⟨by omega, hall.1.1.2, by omega, by omega⟩

private theorem p2Wf1_props (k : Nat) (hk : k < 52) :
    0 ≤ p2Wf1 k ∧ p2Wf1 k ≤ 3004 := by
  have h := List.all_eq_true.mp p2Wf1_bound k (List.mem_range.mpr hk)
  rw [Nat.ble_eq] at h
  unfold p2Wf1; omega

private theorem p2ZSum_eq_U1 (m0 m1 : Nat) :
    p2ZSum p2Orth1 p2Diag1 m0 m1 = (p2ZSumU p2Orth1U p2Diag1U m0 m1 : Int) - 262144 := by
  unfold p2ZSum p2ZSumU p2Orth1 p2Diag1; omega

private theorem p2ZSum_eq_U2 (m0 m1 : Nat) :
    p2ZSum p2Orth2 p2Diag2 m0 m1 = (p2ZSumU p2Orth2U p2Diag2U m0 m1 : Int) - 262144 := by
  unfold p2ZSum p2ZSumU p2Orth2 p2Diag2; omega

private theorem p2Bit_lt2 (m idx : Nat) : p2Bit m idx < 2 := by
  unfold p2Bit; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)

private theorem p2OrthCode_lt (m0 m1 v uL uR vL vR : Nat) :
    p2OrthCode m0 m1 v uL uR vL vR < 4096 := by
  have hlt : ∀ a b : Nat, a < 2 → b < 12 → a <<< b < 4096 := by
    intro a b ha hb
    rw [Nat.shiftLeft_eq]
    have h1 : a ≤ 1 := by omega
    have h2 : 2 ^ b ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : a * 2 ^ b ≤ 1 * 2 ^ 11 := Nat.mul_le_mul h1 h2
    omega
  unfold p2OrthCode
  have h0 : p2Bit m0 4 < 4096 := Nat.lt_trans (p2Bit_lt2 m0 4) (by omega)
  repeat first | apply Nat.or_lt_two_pow (n := 12) | exact hlt _ _ (p2Bit_lt2 _ _) (by omega) | exact h0

private theorem p2DiagCode_lt (m0 m1 v s1 s2 : Nat) :
    p2DiagCode m0 m1 v s1 s2 < 256 := by
  have hlt : ∀ a b : Nat, a < 2 → b < 8 → a <<< b < 256 := by
    intro a b ha hb
    rw [Nat.shiftLeft_eq]
    have h1 : a ≤ 1 := by omega
    have h2 : 2 ^ b ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : a * 2 ^ b ≤ 1 * 2 ^ 7 := Nat.mul_le_mul h1 h2
    omega
  unfold p2DiagCode
  have h0 : p2Bit m0 4 < 256 := Nat.lt_trans (p2Bit_lt2 m0 4) (by omega)
  repeat first | apply Nat.or_lt_two_pow (n := 8) | exact hlt _ _ (p2Bit_lt2 _ _) (by omega) | exact h0

private theorem p2OrthCode_flipLR (m0 m1 v uL uR vL vR : Nat) :
    p2FlipLROrth (p2OrthCode m0 m1 v uL uR vL vR) = p2OrthCode m0 m1 v uR uL vR vL := by
  have h1 : ∀ j, Nat.testBit 1 j = decide (j = 0) := by
    intro j; cases j with
    | zero => rfl
    | succ j' =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j' + 1)))
      simp [hdiv]
  have hbit : ∀ x, x < 2 → ∀ j, x.testBit j = (decide (j = 0) && decide (x = 1)) := by
    intro x hx j; have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp [h1]
  unfold p2FlipLROrth p2OrthCode
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hk : k < 12
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hbit _ (p2Bit_lt2 _ _), h1]
  · have hge : ∀ i < 12, ¬ (k - i = 0) := fun i hi => by omega
    have hne0 : k ≠ 0 := by omega
    simp [hbit _ (p2Bit_lt2 _ _), h1, hge, hne0]

private theorem p2DiagCode_flipLR (m0 m1 v s1 s2 : Nat) :
    p2FlipLRDiag (p2DiagCode m0 m1 v s1 s2) = p2DiagCode m0 m1 v s2 s1 := by
  have h1 : ∀ j, Nat.testBit 1 j = decide (j = 0) := by
    intro j; cases j with
    | zero => rfl
    | succ j' =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j' + 1)))
      simp [hdiv]
  have hbit : ∀ x, x < 2 → ∀ j, x.testBit j = (decide (j = 0) && decide (x = 1)) := by
    intro x hx j; have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp [h1]
  unfold p2FlipLRDiag p2DiagCode
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hk : k < 8
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hbit _ (p2Bit_lt2 _ _), h1]
  · have hge : ∀ i < 8, ¬ (k - i = 0) := fun i hi => by omega
    have hne0 : k ≠ 0 := by omega
    simp [hbit _ (p2Bit_lt2 _ _), h1, hge, hne0]

private theorem p2Orth10_flipLR (a u1 u2 v1 v2 : Nat) (flipAB : Bool) :
    p2Orth10 a u2 u1 v2 v1 flipAB = p2Orth10 a u1 u2 v1 v2 flipAB := by
  unfold p2Orth10
  have hb : ∀ x, x < 2 → x = 0 ∨ x = 1 := fun x hx => by omega
  rcases hb _ (p2Bit_lt2 a u1) with e1 | e1 <;> rcases hb _ (p2Bit_lt2 a u2) with e2 | e2 <;>
  rcases hb _ (p2Bit_lt2 a v1) with e3 | e3 <;> rcases hb _ (p2Bit_lt2 a v2) with e4 | e4 <;>
  cases flipAB <;> simp [e1, e2, e3, e4]

private theorem p2D4Mask_lt512 (m t : Nat) : p2D4Mask m t < 512 := by
  have hsh : ∀ a s : Nat, a < 2 → s ≤ 8 → a <<< s < 512 := by
    intro a s ha hs
    rw [Nat.shiftLeft_eq]
    have h1 : a ≤ 1 := by omega
    have h2 : 2 ^ s ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega : 0 < 2) hs
    have h3 : a * 2 ^ s ≤ 1 * 2 ^ 8 := Nat.mul_le_mul h1 h2
    omega
  have hbit_lt : ∀ x y : Nat, x < 3 → y < 3 →
      let nx0 := match Nat.beq (t &&& 1) 1 with | true => y | false => x
      let ny0 := match Nat.beq (t &&& 1) 1 with | true => x | false => y
      let nx  := match Nat.beq (t &&& 2) 2 with | true => 2 - nx0 | false => nx0
      let ny  := match Nat.beq (t &&& 4) 4 with | true => 2 - ny0 | false => ny0
      p2Bit m (y * 3 + x) <<< (ny * 3 + nx) < 512 := by
    intro x y hx hy; dsimp only
    have hx' : 2 - x ≤ 2 := Nat.sub_le 2 x
    have hy' : 2 - y ≤ 2 := Nat.sub_le 2 y
    cases Nat.beq (t &&& 1) 1 <;> cases Nat.beq (t &&& 2) 2 <;> cases Nat.beq (t &&& 4) 4 <;>
      (dsimp only; exact hsh _ _ (p2Bit_lt2 m _) (by omega))
  unfold p2D4Mask
  repeat first | apply Nat.or_lt_two_pow (n := 9) | exact hbit_lt _ _ (by omega) (by omega)

private theorem p2Bit_pack9_nat (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)
    (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (h4 : a4 < 2)
    (h5 : a5 < 2) (h6 : a6 < 2) (h7 : a7 < 2) (h8 : a8 < 2) :
    let w := (a0 <<< 0) ||| (a1 <<< 1) ||| (a2 <<< 2) ||| (a3 <<< 3) ||| (a4 <<< 4) |||
             (a5 <<< 5) ||| (a6 <<< 6) ||| (a7 <<< 7) ||| (a8 <<< 8)
    p2Bit w 0 = a0 ∧ p2Bit w 1 = a1 ∧ p2Bit w 2 = a2 ∧
    p2Bit w 3 = a3 ∧ p2Bit w 4 = a4 ∧ p2Bit w 5 = a5 ∧
    p2Bit w 6 = a6 ∧ p2Bit w 7 = a7 ∧ p2Bit w 8 = a8 := by
  have hbit1 : ∀ j, Nat.testBit 1 j = decide (j = 0) := by
    intro j; cases j with
    | zero => rfl
    | succ j' =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j' + 1)))
      simp [hdiv]
  have hget : ∀ k x, x < 2 → ∀ j,
      (x <<< j).testBit k = (decide (j ≤ k) && decide (k - j = 0) && decide (x = 1)) := by
    intro k x hx j; rw [Nat.testBit_shiftLeft]
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp [hbit1]
  have htest : ∀ (w a : Nat) (k : Nat), a < 2 → w.testBit k = decide (a = 1) → p2Bit w k = a := by
    intro w a k ha htb
    unfold p2Bit; rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (w / 2 ^ k) % 2 = 0 ∨ (w / 2 ^ k) % 2 = 1 := by omega
    have ha2 : a = 0 ∨ a = 1 := by omega
    rcases hmod with hm | hm <;> rcases ha2 with rfl | rfl <;> simp [hm] at htb ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply htest _ _ _ (by assumption) <;>
    simp only [Nat.testBit_or, hget _ _ h0, hget _ _ h1, hget _ _ h2, hget _ _ h3,
               hget _ _ h4, hget _ _ h5, hget _ _ h6, hget _ _ h7, hget _ _ h8] <;>
    simp

private theorem p2Bit_d4_gen (m : Nat) :
    (p2Bit (p2D4Mask m 0) 0 = p2Bit m 0 ∧ p2Bit (p2D4Mask m 0) 1 = p2Bit m 1 ∧ p2Bit (p2D4Mask m 0) 2 = p2Bit m 2 ∧
     p2Bit (p2D4Mask m 0) 3 = p2Bit m 3 ∧ p2Bit (p2D4Mask m 0) 4 = p2Bit m 4 ∧ p2Bit (p2D4Mask m 0) 5 = p2Bit m 5 ∧
     p2Bit (p2D4Mask m 0) 6 = p2Bit m 6 ∧ p2Bit (p2D4Mask m 0) 7 = p2Bit m 7 ∧ p2Bit (p2D4Mask m 0) 8 = p2Bit m 8) ∧
    (p2Bit (p2D4Mask m 1) 0 = p2Bit m 0 ∧ p2Bit (p2D4Mask m 1) 1 = p2Bit m 3 ∧ p2Bit (p2D4Mask m 1) 2 = p2Bit m 6 ∧
     p2Bit (p2D4Mask m 1) 3 = p2Bit m 1 ∧ p2Bit (p2D4Mask m 1) 4 = p2Bit m 4 ∧ p2Bit (p2D4Mask m 1) 5 = p2Bit m 7 ∧
     p2Bit (p2D4Mask m 1) 6 = p2Bit m 2 ∧ p2Bit (p2D4Mask m 1) 7 = p2Bit m 5 ∧ p2Bit (p2D4Mask m 1) 8 = p2Bit m 8) ∧
    (p2Bit (p2D4Mask m 2) 0 = p2Bit m 2 ∧ p2Bit (p2D4Mask m 2) 1 = p2Bit m 1 ∧ p2Bit (p2D4Mask m 2) 2 = p2Bit m 0 ∧
     p2Bit (p2D4Mask m 2) 3 = p2Bit m 5 ∧ p2Bit (p2D4Mask m 2) 4 = p2Bit m 4 ∧ p2Bit (p2D4Mask m 2) 5 = p2Bit m 3 ∧
     p2Bit (p2D4Mask m 2) 6 = p2Bit m 8 ∧ p2Bit (p2D4Mask m 2) 7 = p2Bit m 7 ∧ p2Bit (p2D4Mask m 2) 8 = p2Bit m 6) ∧
    (p2Bit (p2D4Mask m 4) 0 = p2Bit m 6 ∧ p2Bit (p2D4Mask m 4) 1 = p2Bit m 7 ∧ p2Bit (p2D4Mask m 4) 2 = p2Bit m 8 ∧
     p2Bit (p2D4Mask m 4) 3 = p2Bit m 3 ∧ p2Bit (p2D4Mask m 4) 4 = p2Bit m 4 ∧ p2Bit (p2D4Mask m 4) 5 = p2Bit m 5 ∧
     p2Bit (p2D4Mask m 4) 6 = p2Bit m 0 ∧ p2Bit (p2D4Mask m 4) 7 = p2Bit m 1 ∧ p2Bit (p2D4Mask m 4) 8 = p2Bit m 2) := by
  have hperm : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat),
      x0 < 2 → x1 < 2 → x2 < 2 → x3 < 2 → x4 < 2 → x5 < 2 → x6 < 2 → x7 < 2 → x8 < 2 →
      ∀ w : Nat,
      (∀ k, w.testBit k = ((x0 <<< 0) ||| (x1 <<< 1) ||| (x2 <<< 2) ||| (x3 <<< 3) ||| (x4 <<< 4) |||
                           (x5 <<< 5) ||| (x6 <<< 6) ||| (x7 <<< 7) ||| (x8 <<< 8)).testBit k) →
      p2Bit w 0 = x0 ∧ p2Bit w 1 = x1 ∧ p2Bit w 2 = x2 ∧
      p2Bit w 3 = x3 ∧ p2Bit w 4 = x4 ∧ p2Bit w 5 = x5 ∧
      p2Bit w 6 = x6 ∧ p2Bit w 7 = x7 ∧ p2Bit w 8 = x8 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 q0 q1 q2 q3 q4 q5 q6 q7 q8 w hw
    rw [Nat.eq_of_testBit_eq hw]
    exact p2Bit_pack9_nat x0 x1 x2 x3 x4 x5 x6 x7 x8 q0 q1 q2 q3 q4 q5 q6 q7 q8
  have h0 := p2Bit_lt2 m 0; have h1 := p2Bit_lt2 m 1; have h2 := p2Bit_lt2 m 2
  have h3 := p2Bit_lt2 m 3; have h4 := p2Bit_lt2 m 4; have h5 := p2Bit_lt2 m 5
  have h6 := p2Bit_lt2 m 6; have h7 := p2Bit_lt2 m 7; have h8 := p2Bit_lt2 m 8
  have heq0 : p2D4Mask m 0 =
      (p2Bit m 0 <<< 0) ||| (p2Bit m 1 <<< 1) ||| (p2Bit m 2 <<< 2) |||
      (p2Bit m 3 <<< 3) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 5) |||
      (p2Bit m 6 <<< 6) ||| (p2Bit m 7 <<< 7) ||| (p2Bit m 8 <<< 8) := rfl
  have heq1 : p2D4Mask m 1 =
      (p2Bit m 0 <<< 0) ||| (p2Bit m 1 <<< 3) ||| (p2Bit m 2 <<< 6) |||
      (p2Bit m 3 <<< 1) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 7) |||
      (p2Bit m 6 <<< 2) ||| (p2Bit m 7 <<< 5) ||| (p2Bit m 8 <<< 8) := rfl
  have heq2 : p2D4Mask m 2 =
      (p2Bit m 0 <<< 2) ||| (p2Bit m 1 <<< 1) ||| (p2Bit m 2 <<< 0) |||
      (p2Bit m 3 <<< 5) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 3) |||
      (p2Bit m 6 <<< 8) ||| (p2Bit m 7 <<< 7) ||| (p2Bit m 8 <<< 6) := rfl
  have heq4 : p2D4Mask m 4 =
      (p2Bit m 0 <<< 6) ||| (p2Bit m 1 <<< 7) ||| (p2Bit m 2 <<< 8) |||
      (p2Bit m 3 <<< 3) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 5) |||
      (p2Bit m 6 <<< 0) ||| (p2Bit m 7 <<< 1) ||| (p2Bit m 8 <<< 2) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq0]; exact p2Bit_pack9_nat _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8
  · rw [heq1]; apply hperm _ _ _ _ _ _ _ _ _ h0 h3 h6 h1 h4 h7 h2 h5 h8; intro k; simp only [Nat.testBit_or]; ac_rfl
  · rw [heq2]; apply hperm _ _ _ _ _ _ _ _ _ h2 h1 h0 h5 h4 h3 h8 h7 h6; intro k; simp only [Nat.testBit_or]; ac_rfl
  · rw [heq4]; apply hperm _ _ _ _ _ _ _ _ _ h6 h7 h8 h3 h4 h5 h0 h1 h2; intro k; simp only [Nat.testBit_or]; ac_rfl

private theorem p2D4Mask_eq_of_bits (a b : Nat) (ha : a < 512) (hb : b < 512)
    (h0 : p2Bit a 0 = p2Bit b 0) (h1 : p2Bit a 1 = p2Bit b 1) (h2 : p2Bit a 2 = p2Bit b 2)
    (h3 : p2Bit a 3 = p2Bit b 3) (h4 : p2Bit a 4 = p2Bit b 4) (h5 : p2Bit a 5 = p2Bit b 5)
    (h6 : p2Bit a 6 = p2Bit b 6) (h7 : p2Bit a 7 = p2Bit b 7) (h8 : p2Bit a 8 = p2Bit b 8) :
    a = b := by
  have htb : ∀ k, p2Bit a k = p2Bit b k → a.testBit k = b.testBit k := by
    intro k hk; unfold p2Bit at hk
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hk
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hk]
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htb 0 h0
    · exact htb 1 h1
    · exact htb 2 h2
    · exact htb 3 h3
    · exact htb 4 h4
    · exact htb 5 h5
    · exact htb 6 h6
    · exact htb 7 h7
    · exact htb 8 h8
  · have hpow : 512 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 9 ≤ k)
    have ha' : a.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)
    have hb' : b.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)
    rw [ha', hb']

private theorem p2D4Mask_decomp (m : Nat) (hm : m < 512) :
    p2D4Mask m 0 = m ∧
    p2D4Mask m 3 = p2D4Mask (p2D4Mask m 1) 2 ∧
    p2D4Mask m 5 = p2D4Mask (p2D4Mask m 1) 4 ∧
    p2D4Mask m 6 = p2D4Mask (p2D4Mask m 2) 4 ∧
    p2D4Mask m 7 = p2D4Mask (p2D4Mask (p2D4Mask m 1) 2) 4 := by
  have hg := p2Bit_d4_gen m
  have hlt : ∀ t, p2D4Mask m t < 512 := fun t => p2D4Mask_lt512 m t
  have hbits_t : ∀ t, (t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7) →
      let w := p2D4Mask m t
      match t with
      | 3 => p2Bit w 0 = p2Bit m 6 ∧ p2Bit w 1 = p2Bit m 3 ∧ p2Bit w 2 = p2Bit m 0 ∧
             p2Bit w 3 = p2Bit m 7 ∧ p2Bit w 4 = p2Bit m 4 ∧ p2Bit w 5 = p2Bit m 1 ∧
             p2Bit w 6 = p2Bit m 8 ∧ p2Bit w 7 = p2Bit m 5 ∧ p2Bit w 8 = p2Bit m 2
      | 5 => p2Bit w 0 = p2Bit m 2 ∧ p2Bit w 1 = p2Bit m 5 ∧ p2Bit w 2 = p2Bit m 8 ∧
             p2Bit w 3 = p2Bit m 1 ∧ p2Bit w 4 = p2Bit m 4 ∧ p2Bit w 5 = p2Bit m 7 ∧
             p2Bit w 6 = p2Bit m 0 ∧ p2Bit w 7 = p2Bit m 3 ∧ p2Bit w 8 = p2Bit m 6
      | 6 => p2Bit w 0 = p2Bit m 8 ∧ p2Bit w 1 = p2Bit m 7 ∧ p2Bit w 2 = p2Bit m 6 ∧
             p2Bit w 3 = p2Bit m 5 ∧ p2Bit w 4 = p2Bit m 4 ∧ p2Bit w 5 = p2Bit m 3 ∧
             p2Bit w 6 = p2Bit m 2 ∧ p2Bit w 7 = p2Bit m 1 ∧ p2Bit w 8 = p2Bit m 0
      | _ => p2Bit w 0 = p2Bit m 8 ∧ p2Bit w 1 = p2Bit m 5 ∧ p2Bit w 2 = p2Bit m 2 ∧
             p2Bit w 3 = p2Bit m 7 ∧ p2Bit w 4 = p2Bit m 4 ∧ p2Bit w 5 = p2Bit m 1 ∧
             p2Bit w 6 = p2Bit m 6 ∧ p2Bit w 7 = p2Bit m 3 ∧ p2Bit w 8 = p2Bit m 0 := by
    intro t ht
    have hperm : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat),
        x0 < 2 → x1 < 2 → x2 < 2 → x3 < 2 → x4 < 2 → x5 < 2 → x6 < 2 → x7 < 2 → x8 < 2 →
        ∀ w : Nat,
        (∀ k, w.testBit k = ((x0 <<< 0) ||| (x1 <<< 1) ||| (x2 <<< 2) ||| (x3 <<< 3) ||| (x4 <<< 4) |||
                             (x5 <<< 5) ||| (x6 <<< 6) ||| (x7 <<< 7) ||| (x8 <<< 8)).testBit k) →
        p2Bit w 0 = x0 ∧ p2Bit w 1 = x1 ∧ p2Bit w 2 = x2 ∧
        p2Bit w 3 = x3 ∧ p2Bit w 4 = x4 ∧ p2Bit w 5 = x5 ∧
        p2Bit w 6 = x6 ∧ p2Bit w 7 = x7 ∧ p2Bit w 8 = x8 := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 q0 q1 q2 q3 q4 q5 q6 q7 q8 w hw
      rw [Nat.eq_of_testBit_eq hw]
      exact p2Bit_pack9_nat x0 x1 x2 x3 x4 x5 x6 x7 x8 q0 q1 q2 q3 q4 q5 q6 q7 q8
    have h0 := p2Bit_lt2 m 0; have h1 := p2Bit_lt2 m 1; have h2 := p2Bit_lt2 m 2
    have h3 := p2Bit_lt2 m 3; have h4 := p2Bit_lt2 m 4; have h5 := p2Bit_lt2 m 5
    have h6 := p2Bit_lt2 m 6; have h7 := p2Bit_lt2 m 7; have h8 := p2Bit_lt2 m 8
    have heq3 : p2D4Mask m 3 =
        (p2Bit m 0 <<< 2) ||| (p2Bit m 1 <<< 5) ||| (p2Bit m 2 <<< 8) |||
        (p2Bit m 3 <<< 1) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 7) |||
        (p2Bit m 6 <<< 0) ||| (p2Bit m 7 <<< 3) ||| (p2Bit m 8 <<< 6) := rfl
    have heq5 : p2D4Mask m 5 =
        (p2Bit m 0 <<< 6) ||| (p2Bit m 1 <<< 3) ||| (p2Bit m 2 <<< 0) |||
        (p2Bit m 3 <<< 7) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 1) |||
        (p2Bit m 6 <<< 8) ||| (p2Bit m 7 <<< 5) ||| (p2Bit m 8 <<< 2) := rfl
    have heq6 : p2D4Mask m 6 =
        (p2Bit m 0 <<< 8) ||| (p2Bit m 1 <<< 7) ||| (p2Bit m 2 <<< 6) |||
        (p2Bit m 3 <<< 5) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 3) |||
        (p2Bit m 6 <<< 2) ||| (p2Bit m 7 <<< 1) ||| (p2Bit m 8 <<< 0) := rfl
    have heq7 : p2D4Mask m 7 =
        (p2Bit m 0 <<< 8) ||| (p2Bit m 1 <<< 5) ||| (p2Bit m 2 <<< 2) |||
        (p2Bit m 3 <<< 7) ||| (p2Bit m 4 <<< 4) ||| (p2Bit m 5 <<< 1) |||
        (p2Bit m 6 <<< 6) ||| (p2Bit m 7 <<< 3) ||| (p2Bit m 8 <<< 0) := rfl
    rcases ht with rfl | rfl | rfl | rfl
    · dsimp only; rw [heq3]; apply hperm _ _ _ _ _ _ _ _ _ h6 h3 h0 h7 h4 h1 h8 h5 h2; intro k; simp only [Nat.testBit_or]; ac_rfl
    · dsimp only; rw [heq5]; apply hperm _ _ _ _ _ _ _ _ _ h2 h5 h8 h1 h4 h7 h0 h3 h6; intro k; simp only [Nat.testBit_or]; ac_rfl
    · dsimp only; rw [heq6]; apply hperm _ _ _ _ _ _ _ _ _ h8 h7 h6 h5 h4 h3 h2 h1 h0; intro k; simp only [Nat.testBit_or]; ac_rfl
    · dsimp only; rw [heq7]; apply hperm _ _ _ _ _ _ _ _ _ h8 h5 h2 h7 h4 h1 h6 h3 h0; intro k; simp only [Nat.testBit_or]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact p2D4Mask_eq_of_bits _ _ (hlt 0) hm hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1
      hg.1.2.2.2.2.1 hg.1.2.2.2.2.2.1 hg.1.2.2.2.2.2.2.1 hg.1.2.2.2.2.2.2.2.1 hg.1.2.2.2.2.2.2.2.2
  · have h3 := hbits_t 3 (Or.inl rfl); dsimp only at h3
    have g1 := (p2Bit_d4_gen m).2.1
    have g2 := (p2Bit_d4_gen (p2D4Mask m 1)).2.2.1
    exact p2D4Mask_eq_of_bits _ _ (hlt 3) (p2D4Mask_lt512 _ 2)
      (by rw [h3.1, g2.1, g1.2.2.1]) (by rw [h3.2.1, g2.2.1, g1.2.1]) (by rw [h3.2.2.1, g2.2.2.1, g1.1])
      (by rw [h3.2.2.2.1, g2.2.2.2.1, g1.2.2.2.2.2.1]) (by rw [h3.2.2.2.2.1, g2.2.2.2.2.1, g1.2.2.2.2.1])
      (by rw [h3.2.2.2.2.2.1, g2.2.2.2.2.2.1, g1.2.2.2.1]) (by rw [h3.2.2.2.2.2.2.1, g2.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2.2])
      (by rw [h3.2.2.2.2.2.2.2.1, g2.2.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2.1]) (by rw [h3.2.2.2.2.2.2.2.2, g2.2.2.2.2.2.2.2.2, g1.2.2.2.2.2.2.1])
  · have h5 := hbits_t 5 (Or.inr (Or.inl rfl)); dsimp only at h5
    have g1 := (p2Bit_d4_gen m).2.1
    have g4 := (p2Bit_d4_gen (p2D4Mask m 1)).2.2.2
    exact p2D4Mask_eq_of_bits _ _ (hlt 5) (p2D4Mask_lt512 _ 4)
      (by rw [h5.1, g4.1, g1.2.2.2.2.2.2.1]) (by rw [h5.2.1, g4.2.1, g1.2.2.2.2.2.2.2.1]) (by rw [h5.2.2.1, g4.2.2.1, g1.2.2.2.2.2.2.2.2])
      (by rw [h5.2.2.2.1, g4.2.2.2.1, g1.2.2.2.1]) (by rw [h5.2.2.2.2.1, g4.2.2.2.2.1, g1.2.2.2.2.1])
      (by rw [h5.2.2.2.2.2.1, g4.2.2.2.2.2.1, g1.2.2.2.2.2.1]) (by rw [h5.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.1, g1.1])
      (by rw [h5.2.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.2.1, g1.2.1]) (by rw [h5.2.2.2.2.2.2.2.2, g4.2.2.2.2.2.2.2.2, g1.2.2.1])
  · have h6 := hbits_t 6 (Or.inr (Or.inr (Or.inl rfl))); dsimp only at h6
    have g2 := (p2Bit_d4_gen m).2.2.1
    have g4 := (p2Bit_d4_gen (p2D4Mask m 2)).2.2.2
    exact p2D4Mask_eq_of_bits _ _ (hlt 6) (p2D4Mask_lt512 _ 4)
      (by rw [h6.1, g4.1, g2.2.2.2.2.2.2.1]) (by rw [h6.2.1, g4.2.1, g2.2.2.2.2.2.2.2.1]) (by rw [h6.2.2.1, g4.2.2.1, g2.2.2.2.2.2.2.2.2])
      (by rw [h6.2.2.2.1, g4.2.2.2.1, g2.2.2.2.1]) (by rw [h6.2.2.2.2.1, g4.2.2.2.2.1, g2.2.2.2.2.1])
      (by rw [h6.2.2.2.2.2.1, g4.2.2.2.2.2.1, g2.2.2.2.2.2.1]) (by rw [h6.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.1, g2.1])
      (by rw [h6.2.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.2.1, g2.2.1]) (by rw [h6.2.2.2.2.2.2.2.2, g4.2.2.2.2.2.2.2.2, g2.2.2.1])
  · have h7 := hbits_t 7 (Or.inr (Or.inr (Or.inr rfl))); dsimp only at h7
    have g1 := (p2Bit_d4_gen m).2.1
    have g2 := (p2Bit_d4_gen (p2D4Mask m 1)).2.2.1
    have g4 := (p2Bit_d4_gen (p2D4Mask (p2D4Mask m 1) 2)).2.2.2
    exact p2D4Mask_eq_of_bits _ _ (hlt 7) (p2D4Mask_lt512 _ 4)
      (by rw [h7.1, g4.1, g2.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2.2])
      (by rw [h7.2.1, g4.2.1, g2.2.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2.1])
      (by rw [h7.2.2.1, g4.2.2.1, g2.2.2.2.2.2.2.2.2, g1.2.2.2.2.2.2.1])
      (by rw [h7.2.2.2.1, g4.2.2.2.1, g2.2.2.2.1, g1.2.2.2.2.2.1])
      (by rw [h7.2.2.2.2.1, g4.2.2.2.2.1, g2.2.2.2.2.1, g1.2.2.2.2.1])
      (by rw [h7.2.2.2.2.2.1, g4.2.2.2.2.2.1, g2.2.2.2.2.2.1, g1.2.2.2.1])
      (by rw [h7.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.1, g2.1, g1.2.2.1])
      (by rw [h7.2.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.2.1, g2.2.1, g1.2.1])
      (by rw [h7.2.2.2.2.2.2.2.2, g4.2.2.2.2.2.2.2.2, g2.2.2.1, g1.1])

/-- 对单个 `D₄` 生成元（`g ∈ {1, 2, 4}`，即转置 `T`、水平翻转 `X`、竖直翻转 `Y`）证明全部不变量！ -/
private theorem p2_d4_gen_invariants (m0 m1 g : Nat) (hg : g = 1 ∨ g = 2 ∨ g = 4)
    (fOrth fDiag : Nat → Nat)
    (hOrthLR : ∀ c < 4096, fOrth (p2FlipLROrth c) = fOrth c)
    (hDiagLR : ∀ c < 256, fDiag (p2FlipLRDiag c) = fDiag c) :
    p2Bit (p2D4Mask m0 g) 4 = p2Bit m0 4 ∧
    p2Bit (p2D4Mask m1 g) 4 = p2Bit m1 4 ∧
    p2LifeMask (p2D4Mask m0 g) = p2LifeMask m0 ∧
    p2LifeMask (p2D4Mask m1 g) = p2LifeMask m1 ∧
    p2ConsistentPair (p2D4Mask m0 g) (p2D4Mask m1 g) = p2ConsistentPair m0 m1 ∧
    p2ZSumU fOrth fDiag (p2D4Mask m0 g) (p2D4Mask m1 g) = p2ZSumU fOrth fDiag m0 m1 ∧
    p2PhaseTermsU (p2D4Mask m0 g) (p2D4Mask m1 g) = p2PhaseTermsU m0 m1 := by
  have hOLR : ∀ a b v uL uR vL vR, fOrth (p2OrthCode a b v uR uL vR vL) = fOrth (p2OrthCode a b v uL uR vL vR) := by
    intro a b v uL uR vL vR; rw [← p2OrthCode_flipLR, hOrthLR _ (p2OrthCode_lt _ _ _ _ _ _ _)]
  have hDLR : ∀ a b v s1 s2, fDiag (p2DiagCode a b v s2 s1) = fDiag (p2DiagCode a b v s1 s2) := by
    intro a b v s1 s2; rw [← p2DiagCode_flipLR, hDiagLR _ (p2DiagCode_lt _ _ _ _ _)]
  have hO : ∀ v uL uR vL vR,
      fOrth (p2Bit m0 4 ||| (p2Bit m1 4 <<< 1) ||| (p2Bit m0 v <<< 2) ||| (p2Bit m1 v <<< 3) |||
        (p2Bit m0 uR <<< 4) ||| (p2Bit m0 uL <<< 5) ||| (p2Bit m0 vR <<< 6) ||| (p2Bit m0 vL <<< 7) |||
        (p2Bit m1 uR <<< 8) ||| (p2Bit m1 uL <<< 9) ||| (p2Bit m1 vR <<< 10) ||| (p2Bit m1 vL <<< 11)) =
      fOrth (p2Bit m0 4 ||| (p2Bit m1 4 <<< 1) ||| (p2Bit m0 v <<< 2) ||| (p2Bit m1 v <<< 3) |||
        (p2Bit m0 uL <<< 4) ||| (p2Bit m0 uR <<< 5) ||| (p2Bit m0 vL <<< 6) ||| (p2Bit m0 vR <<< 7) |||
        (p2Bit m1 uL <<< 8) ||| (p2Bit m1 uR <<< 9) ||| (p2Bit m1 vL <<< 10) ||| (p2Bit m1 vR <<< 11)) :=
    fun v uL uR vL vR => hOLR m0 m1 v uL uR vL vR
  have hD : ∀ v s1 s2,
      fDiag (p2Bit m0 4 ||| (p2Bit m1 4 <<< 1) ||| (p2Bit m0 v <<< 2) ||| (p2Bit m1 v <<< 3) |||
        (p2Bit m0 s2 <<< 4) ||| (p2Bit m0 s1 <<< 5) ||| (p2Bit m1 s2 <<< 6) ||| (p2Bit m1 s1 <<< 7)) =
      fDiag (p2Bit m0 4 ||| (p2Bit m1 4 <<< 1) ||| (p2Bit m0 v <<< 2) ||| (p2Bit m1 v <<< 3) |||
        (p2Bit m0 s1 <<< 4) ||| (p2Bit m0 s2 <<< 5) ||| (p2Bit m1 s1 <<< 6) ||| (p2Bit m1 s2 <<< 7)) :=
    fun v s1 s2 => hDLR m0 m1 v s1 s2
  have hOF : ∀ u1 u2 v1 v2 fl, p2Orth10 m0 u2 u1 v2 v1 fl = p2Orth10 m0 u1 u2 v1 v2 fl :=
    fun u1 u2 v1 v2 fl => p2Orth10_flipLR m0 u1 u2 v1 v2 fl
  rcases hg with rfl | rfl | rfl
  · -- g = 1: Transpose (0↦0, 1↔3, 2↔6, 4↦4, 5↔7, 8↦8)
    rcases (p2Bit_d4_gen m0).2.1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    rcases (p2Bit_d4_gen m1).2.1 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    have hdeg0 : p2Bit m0 0 + p2Bit m0 3 + p2Bit m0 6 + p2Bit m0 1 + p2Bit m0 7 + p2Bit m0 2 + p2Bit m0 5 + p2Bit m0 8 =
        p2Bit m0 0 + p2Bit m0 1 + p2Bit m0 2 + p2Bit m0 3 + p2Bit m0 5 + p2Bit m0 6 + p2Bit m0 7 + p2Bit m0 8 := by omega
    have hdeg1 : p2Bit m1 0 + p2Bit m1 3 + p2Bit m1 6 + p2Bit m1 1 + p2Bit m1 7 + p2Bit m1 2 + p2Bit m1 5 + p2Bit m1 8 =
        p2Bit m1 0 + p2Bit m1 1 + p2Bit m1 2 + p2Bit m1 3 + p2Bit m1 5 + p2Bit m1 6 + p2Bit m1 7 + p2Bit m1 8 := by omega
    have hl0 : p2LifeMask (p2D4Mask m0 1) = p2LifeMask m0 := by
      unfold p2LifeMask; rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, hdeg0]
    have hl1 : p2LifeMask (p2D4Mask m1 1) = p2LifeMask m1 := by
      unfold p2LifeMask; rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, hdeg1]
    have hin0 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m0 1) i = p2InLive m0 (match i with | 1 => 3 | 3 => 1 | 2 => 6 | 6 => 2 | 5 => 7 | 7 => 5 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, a0, a1, a2, a3, a4, a5, a6, a7, a8]; try omega)
    have hin1 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m1 1) i = p2InLive m1 (match i with | 1 => 3 | 3 => 1 | 2 => 6 | 6 => 2 | 5 => 7 | 7 => 5 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, b0, b1, b2, b3, b4, b5, b6, b7, b8]; try omega)
    have hedg : ∀ i fl, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2Edge13 (p2D4Mask m0 1) i fl = p2Edge13 m0 (match i with | 1 => 3 | 3 => 1 | 2 => 6 | 6 => 2 | 5 => 7 | 7 => 5 | k => k) fl := by
      intro i fl hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [p2Edge13, a1, a3]; omega
      · simp only [p2Edge13]; rw [← hOF 1 7 0 6 fl]; unfold p2Orth10; rw [a5, a3, a2, a0]
      · simp only [p2Edge13, a5, a1]; omega
      · simp only [p2Edge13]; rw [← hOF 5 3 2 0 fl]; unfold p2Orth10; rw [a1, a7, a0, a6]
      · simp only [p2Edge13]; rw [← hOF 3 5 6 8 fl]; unfold p2Orth10; rw [a7, a1, a8, a2]
      · simp only [p2Edge13, a3, a7]; omega
      · simp only [p2Edge13]; rw [← hOF 7 1 8 2 fl]; unfold p2Orth10; rw [a3, a5, a6, a8]
      · simp only [p2Edge13, a5, a7]; omega
    refine ⟨a4, b4, hl0, hl1, ?_, ?_, ?_⟩
    · unfold p2ConsistentPair
      rw [hl0, hl1,
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp),
          hin1 0 (by simp), hin1 1 (by simp), hin1 2 (by simp), hin1 3 (by simp),
          hin1 5 (by simp), hin1 6 (by simp), hin1 7 (by simp), hin1 8 (by simp)]
      unfold p2OuterOk
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      simp only; ac_rfl
    · unfold p2ZSumU p2OrthCode p2DiagCode
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      rw [hO 7 3 5 6 8, hO 1 5 3 2 0, hO 5 7 1 8 2, hO 3 1 7 0 6,
          hD 0 3 1, hD 6 3 7, hD 2 5 1, hD 8 5 7]
      omega
    · unfold p2PhaseTermsU
      dsimp only
      rw [hedg 0 false (by simp), hedg 1 false (by simp), hedg 2 false (by simp), hedg 3 false (by simp),
          hedg 5 false (by simp), hedg 6 false (by simp), hedg 7 false (by simp), hedg 8 false (by simp),
          hedg 0 true (by simp), hedg 1 true (by simp), hedg 2 true (by simp), hedg 3 true (by simp),
          hedg 5 true (by simp), hedg 6 true (by simp), hedg 7 true (by simp), hedg 8 true (by simp),
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp)]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b5, b6, b7, b8, hdeg0]
      simp only [p2OutCnt]
      refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))
  · -- g = 2: FlipX (0↔2, 1↦1, 3↔5, 4↦4, 6↔8, 7↦7)
    rcases (p2Bit_d4_gen m0).2.2.1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    rcases (p2Bit_d4_gen m1).2.2.1 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    have hdeg0 : p2Bit m0 2 + p2Bit m0 1 + p2Bit m0 0 + p2Bit m0 5 + p2Bit m0 3 + p2Bit m0 8 + p2Bit m0 7 + p2Bit m0 6 =
        p2Bit m0 0 + p2Bit m0 1 + p2Bit m0 2 + p2Bit m0 3 + p2Bit m0 5 + p2Bit m0 6 + p2Bit m0 7 + p2Bit m0 8 := by omega
    have hdeg1 : p2Bit m1 2 + p2Bit m1 1 + p2Bit m1 0 + p2Bit m1 5 + p2Bit m1 3 + p2Bit m1 8 + p2Bit m1 7 + p2Bit m1 6 =
        p2Bit m1 0 + p2Bit m1 1 + p2Bit m1 2 + p2Bit m1 3 + p2Bit m1 5 + p2Bit m1 6 + p2Bit m1 7 + p2Bit m1 8 := by omega
    have hl0 : p2LifeMask (p2D4Mask m0 2) = p2LifeMask m0 := by
      unfold p2LifeMask; rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, hdeg0]
    have hl1 : p2LifeMask (p2D4Mask m1 2) = p2LifeMask m1 := by
      unfold p2LifeMask; rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, hdeg1]
    have hin0 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m0 2) i = p2InLive m0 (match i with | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, a0, a1, a2, a3, a4, a5, a6, a7, a8]; omega)
    have hin1 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m1 2) i = p2InLive m1 (match i with | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, b0, b1, b2, b3, b4, b5, b6, b7, b8]; omega)
    have hedg : ∀ i fl, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2Edge13 (p2D4Mask m0 2) i fl = p2Edge13 m0 (match i with | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | k => k) fl := by
      intro i fl hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [p2Edge13, a3, a1]
      · simp only [p2Edge13]; rw [← hOF 5 3 2 0 fl]; unfold p2Orth10; rw [a5, a3, a2, a0]
      · simp only [p2Edge13, a5, a1]
      · simp only [p2Edge13]; rw [← hOF 7 1 8 2 fl]; unfold p2Orth10; rw [a1, a7, a0, a6]
      · simp only [p2Edge13]; rw [← hOF 1 7 0 6 fl]; unfold p2Orth10; rw [a7, a1, a8, a2]
      · simp only [p2Edge13, a3, a7]
      · simp only [p2Edge13]; rw [← hOF 3 5 6 8 fl]; unfold p2Orth10; rw [a3, a5, a6, a8]
      · simp only [p2Edge13, a5, a7]
    refine ⟨a4, b4, hl0, hl1, ?_, ?_, ?_⟩
    · unfold p2ConsistentPair
      rw [hl0, hl1,
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp),
          hin1 0 (by simp), hin1 1 (by simp), hin1 2 (by simp), hin1 3 (by simp),
          hin1 5 (by simp), hin1 6 (by simp), hin1 7 (by simp), hin1 8 (by simp)]
      unfold p2OuterOk
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      simp only; ac_rfl
    · unfold p2ZSumU p2OrthCode p2DiagCode
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      rw [hO 3 1 7 0 6, hO 5 7 1 8 2, hO 7 3 5 6 8, hO 1 5 3 2 0]
      omega
    · unfold p2PhaseTermsU
      dsimp only
      rw [hedg 0 false (by simp), hedg 1 false (by simp), hedg 2 false (by simp), hedg 3 false (by simp),
          hedg 5 false (by simp), hedg 6 false (by simp), hedg 7 false (by simp), hedg 8 false (by simp),
          hedg 0 true (by simp), hedg 1 true (by simp), hedg 2 true (by simp), hedg 3 true (by simp),
          hedg 5 true (by simp), hedg 6 true (by simp), hedg 7 true (by simp), hedg 8 true (by simp),
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp)]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b5, b6, b7, b8, hdeg0]
      simp only [p2OutCnt]
      refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))
  · -- g = 4: FlipY (0↔6, 1↔7, 2↔8, 3↦3, 4↦4, 5↦5)
    rcases (p2Bit_d4_gen m0).2.2.2 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    rcases (p2Bit_d4_gen m1).2.2.2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    have hdeg0 : p2Bit m0 6 + p2Bit m0 7 + p2Bit m0 8 + p2Bit m0 3 + p2Bit m0 5 + p2Bit m0 0 + p2Bit m0 1 + p2Bit m0 2 =
        p2Bit m0 0 + p2Bit m0 1 + p2Bit m0 2 + p2Bit m0 3 + p2Bit m0 5 + p2Bit m0 6 + p2Bit m0 7 + p2Bit m0 8 := by omega
    have hdeg1 : p2Bit m1 6 + p2Bit m1 7 + p2Bit m1 8 + p2Bit m1 3 + p2Bit m1 5 + p2Bit m1 0 + p2Bit m1 1 + p2Bit m1 2 =
        p2Bit m1 0 + p2Bit m1 1 + p2Bit m1 2 + p2Bit m1 3 + p2Bit m1 5 + p2Bit m1 6 + p2Bit m1 7 + p2Bit m1 8 := by omega
    have hl0 : p2LifeMask (p2D4Mask m0 4) = p2LifeMask m0 := by
      unfold p2LifeMask; rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, hdeg0]
    have hl1 : p2LifeMask (p2D4Mask m1 4) = p2LifeMask m1 := by
      unfold p2LifeMask; rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, hdeg1]
    have hin0 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m0 4) i = p2InLive m0 (match i with | 0 => 6 | 6 => 0 | 1 => 7 | 7 => 1 | 2 => 8 | 8 => 2 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, a0, a1, a2, a3, a4, a5, a6, a7, a8]; omega)
    have hin1 : ∀ i, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2InLive (p2D4Mask m1 4) i = p2InLive m1 (match i with | 0 => 6 | 6 => 0 | 1 => 7 | 7 => 1 | 2 => 8 | 8 => 2 | k => k) := by
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [p2InLive, b0, b1, b2, b3, b4, b5, b6, b7, b8]; omega)
    have hedg : ∀ i fl, i ∈ [0, 1, 2, 3, 5, 6, 7, 8] →
        p2Edge13 (p2D4Mask m0 4) i fl = p2Edge13 m0 (match i with | 0 => 6 | 6 => 0 | 1 => 7 | 7 => 1 | 2 => 8 | 8 => 2 | k => k) fl := by
      intro i fl hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [p2Edge13, a3, a1]
      · simp only [p2Edge13]; rw [← hOF 3 5 6 8 fl]; unfold p2Orth10; rw [a5, a3, a2, a0]
      · simp only [p2Edge13, a5, a1]
      · simp only [p2Edge13]; rw [← hOF 1 7 0 6 fl]; unfold p2Orth10; rw [a1, a7, a0, a6]
      · simp only [p2Edge13]; rw [← hOF 7 1 8 2 fl]; unfold p2Orth10; rw [a7, a1, a8, a2]
      · simp only [p2Edge13, a3, a7]
      · simp only [p2Edge13]; rw [← hOF 5 3 2 0 fl]; unfold p2Orth10; rw [a3, a5, a6, a8]
      · simp only [p2Edge13, a5, a7]
    refine ⟨a4, b4, hl0, hl1, ?_, ?_, ?_⟩
    · unfold p2ConsistentPair
      rw [hl0, hl1,
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp),
          hin1 0 (by simp), hin1 1 (by simp), hin1 2 (by simp), hin1 3 (by simp),
          hin1 5 (by simp), hin1 6 (by simp), hin1 7 (by simp), hin1 8 (by simp)]
      unfold p2OuterOk
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      simp only; ac_rfl
    · unfold p2ZSumU p2OrthCode p2DiagCode
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]
      rw [hO 5 7 1 8 2, hO 3 1 7 0 6, hO 1 5 3 2 0, hO 7 3 5 6 8]
      omega
    · unfold p2PhaseTermsU
      dsimp only
      rw [hedg 0 false (by simp), hedg 1 false (by simp), hedg 2 false (by simp), hedg 3 false (by simp),
          hedg 5 false (by simp), hedg 6 false (by simp), hedg 7 false (by simp), hedg 8 false (by simp),
          hedg 0 true (by simp), hedg 1 true (by simp), hedg 2 true (by simp), hedg 3 true (by simp),
          hedg 5 true (by simp), hedg 6 true (by simp), hedg 7 true (by simp), hedg 8 true (by simp),
          hin0 0 (by simp), hin0 1 (by simp), hin0 2 (by simp), hin0 3 (by simp),
          hin0 5 (by simp), hin0 6 (by simp), hin0 7 (by simp), hin0 8 (by simp)]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b5, b6, b7, b8, hdeg0]
      simp only [p2OutCnt]
      refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))

private theorem p2CheckPairBoth_gen (m0 m1 g : Nat) (hg : g = 1 ∨ g = 2 ∨ g = 4) :
    p2ConsistentPair (p2D4Mask m0 g) (p2D4Mask m1 g) = p2ConsistentPair m0 m1 ∧
    p2CheckPairBoth (p2D4Mask m0 g) (p2D4Mask m1 g) = p2CheckPairBoth m0 m1 := by
  have h1 := p2_d4_gen_invariants m0 m1 g hg p2Orth1U p2Diag1U
    (fun c hc => (p2Orth1_props c hc).2.1) (fun c hc => (p2Diag1_props c hc).2.1)
  have h2 := p2_d4_gen_invariants m0 m1 g hg p2Orth2U p2Diag2U
    (fun c hc => (p2Orth2_props c hc).2.1) (fun c hc => (p2Diag2_props c hc).2.1)
  have h1' := p2_d4_gen_invariants m1 m0 g hg p2Orth1U p2Diag1U
    (fun c hc => (p2Orth1_props c hc).2.1) (fun c hc => (p2Diag1_props c hc).2.1)
  refine ⟨h1.2.2.2.2.1, ?_⟩
  unfold p2CheckPairBoth
  rw [h1.2.2.2.2.1, h1.1, h1.2.1, h2.2.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h1'.2.2.2.2.2.2]

private theorem p2CheckPairBoth_d4 (m0 m1 t : Nat) (hm0 : m0 < 512) (hm1 : m1 < 512) (ht : t < 8) :
    p2ConsistentPair (p2D4Mask m0 t) (p2D4Mask m1 t) = p2ConsistentPair m0 m1 ∧
    p2CheckPairBoth (p2D4Mask m0 t) (p2D4Mask m1 t) = p2CheckPairBoth m0 m1 := by
  have d0 := p2D4Mask_decomp m0 hm0
  have d1 := p2D4Mask_decomp m1 hm1
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [d0.1, d1.1]; exact ⟨rfl, rfl⟩
  · exact p2CheckPairBoth_gen m0 m1 1 (Or.inl rfl)
  · exact p2CheckPairBoth_gen m0 m1 2 (Or.inr (Or.inl rfl))
  · rw [d0.2.1, d1.2.1]
    have a := p2CheckPairBoth_gen (p2D4Mask m0 1) (p2D4Mask m1 1) 2 (Or.inr (Or.inl rfl))
    have b := p2CheckPairBoth_gen m0 m1 1 (Or.inl rfl)
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · exact p2CheckPairBoth_gen m0 m1 4 (Or.inr (Or.inr rfl))
  · rw [d0.2.2.1, d1.2.2.1]
    have a := p2CheckPairBoth_gen (p2D4Mask m0 1) (p2D4Mask m1 1) 4 (Or.inr (Or.inr rfl))
    have b := p2CheckPairBoth_gen m0 m1 1 (Or.inl rfl)
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · rw [d0.2.2.2.1, d1.2.2.2.1]
    have a := p2CheckPairBoth_gen (p2D4Mask m0 2) (p2D4Mask m1 2) 4 (Or.inr (Or.inr rfl))
    have b := p2CheckPairBoth_gen m0 m1 2 (Or.inr (Or.inl rfl))
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · rw [d0.2.2.2.2, d1.2.2.2.2]
    have a := p2CheckPairBoth_gen (p2D4Mask (p2D4Mask m0 1) 2) (p2D4Mask (p2D4Mask m1 1) 2) 4 (Or.inr (Or.inr rfl))
    have b := p2CheckPairBoth_gen (p2D4Mask m0 1) (p2D4Mask m1 1) 2 (Or.inr (Or.inl rfl))
    have c := p2CheckPairBoth_gen m0 m1 1 (Or.inl rfl)
    exact ⟨a.1.trans (b.1.trans c.1), a.2.trans (b.2.trans c.2)⟩

private theorem p2Canon_all_ok (m0 : Nat) (hm : m0 ∈ p2CanonList) :
    p2CheckCanonOne m0 = true := by
  have hsplit : p2CanonList =
      p2CanonList.take 26 ++ (p2CanonList.drop 26).take 26 ++
      (p2CanonList.drop 52).take 25 ++ p2CanonList.drop 77 := by decide
  rw [hsplit] at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h0 | h1) | h2) | h3
  · exact List.all_eq_true.mp p2Cert_chunk_0 m0 h0
  · exact List.all_eq_true.mp p2Cert_chunk_1 m0 h1
  · exact List.all_eq_true.mp p2Cert_chunk_2 m0 h2
  · exact List.all_eq_true.mp p2Cert_chunk_3 m0 h3

/-- **全 `512 × 512` 3×3 周期-2 局部相容对主证书定理**：
    任意局部相容对 `(m0, m1) ∈ [0, 512)²` 均满足 `p2CheckPairBoth m0 m1 = true`！ -/
private theorem p2CheckPairBoth_all (m0 m1 : Nat) (hm0 : m0 < 512) (hm1 : m1 < 512) :
    p2CheckPairBoth m0 m1 = true := by
  by_cases hcons : p2ConsistentPair m0 m1 = true
  · have hd4 := p2AllPow_true 9 0 _ p2D4_covers_all512 m0 (by omega) hm0
    rcases List.any_eq_true.mp hd4 with ⟨t, ht_mem, ht_in⟩
    have ht : t < 8 := List.mem_range.mp ht_mem
    have hcanon : p2D4Mask m0 t ∈ p2CanonList := List.contains_iff_mem.mp ht_in
    let m0' := p2D4Mask m0 t
    let m1' := p2D4Mask m1 t
    have hm1'_lt : m1' < 512 := p2D4Mask_lt512 m1 t
    have hinv := p2CheckPairBoth_d4 m0 m1 t hm0 hm1 ht
    have hcons' : p2ConsistentPair m0' m1' = true := by rw [hinv.1]; exact hcons
    have hmatch : p2LifeMask m0' = p2Bit m1' 4 ∧ p2LifeMask m1' = p2Bit m0' 4 := by
      unfold p2ConsistentPair at hcons'
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcons'
      exact ⟨hcons'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hcons'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
    have hbkt := p2AllPow_true 9 0 _ p2Buckets_cover_all512 m1' (by omega) hm1'_lt
    have hchk_one := p2Canon_all_ok m0' hcanon
    unfold p2CheckCanonOne at hchk_one
    rw [hmatch.1, ← hmatch.2] at hchk_one
    have hm1'_in : m1' ∈
        (match Nat.beq (p2Bit m1' 4) 0 with
         | true => match Nat.beq (p2LifeMask m1') 0 with | true => p2Bucket00 | false => p2Bucket01
         | false => match Nat.beq (p2LifeMask m1') 0 with | true => p2Bucket10 | false => p2Bucket11) := by
      dsimp only at hbkt
      cases hc : Nat.beq (p2Bit m1' 4) 0 <;> cases hn : Nat.beq (p2LifeMask m1') 0 <;>
        (simp only [hc, hn] at hbkt ⊢; exact List.contains_iff_mem.mp hbkt)
    have hboth' : p2CheckPairBoth m0' m1' = true := List.all_eq_true.mp hchk_one m1' hm1'_in
    rwa [hinv.2] at hboth'
  · unfold p2CheckPairBoth; simp [hcons]

/-! ### 第三部分：格点 3×3 掩码编码、局部相容性与双向零和边流裂项 -/

private theorem nat_beq_false_of_ne {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

/-- 将格点 `p` 的 `3×3` 邻域打包为 9-比特掩码（位 `0..8` 依次对应 `(-1,-1)..(1,1)`）。 -/
def p2Mask (g : Grid) (p : Coord) : Nat :=
  (boolToNat (g (coordAdd p (-1, -1))) <<< 0) |||
  (boolToNat (g (coordAdd p (0, -1)))  <<< 1) |||
  (boolToNat (g (coordAdd p (1, -1)))  <<< 2) |||
  (boolToNat (g (coordAdd p (-1, 0)))  <<< 3) |||
  (boolToNat (g (coordAdd p (0, 0)))   <<< 4) |||
  (boolToNat (g (coordAdd p (1, 0)))   <<< 5) |||
  (boolToNat (g (coordAdd p (-1, 1)))  <<< 6) |||
  (boolToNat (g (coordAdd p (0, 1)))   <<< 7) |||
  (boolToNat (g (coordAdd p (1, 1)))   <<< 8)

private theorem p2Mask_bits (g : Grid) (p : Coord) :
    p2Mask g p < 512 ∧
    p2Bit (p2Mask g p) 0 = boolToNat (g (coordAdd p (-1, -1))) ∧
    p2Bit (p2Mask g p) 1 = boolToNat (g (coordAdd p (0, -1))) ∧
    p2Bit (p2Mask g p) 2 = boolToNat (g (coordAdd p (1, -1))) ∧
    p2Bit (p2Mask g p) 3 = boolToNat (g (coordAdd p (-1, 0))) ∧
    p2Bit (p2Mask g p) 4 = boolToNat (g p) ∧
    p2Bit (p2Mask g p) 5 = boolToNat (g (coordAdd p (1, 0))) ∧
    p2Bit (p2Mask g p) 6 = boolToNat (g (coordAdd p (-1, 1))) ∧
    p2Bit (p2Mask g p) 7 = boolToNat (g (coordAdd p (0, 1))) ∧
    p2Bit (p2Mask g p) 8 = boolToNat (g (coordAdd p (1, 1))) := by
  have hlt : ∀ b : Bool, ∀ j < 9, boolToNat b <<< j < 512 := by
    intro b j hj; rw [Nat.shiftLeft_eq]
    have h1 : boolToNat b ≤ 1 := by cases b <;> decide
    have h2 : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := Nat.mul_le_mul h1 h2; omega
  have hb2 : ∀ b : Bool, boolToNat b < 2 := fun b => by cases b <;> decide
  have hm_lt : p2Mask g p < 512 := by
    unfold p2Mask
    repeat first | apply Nat.or_lt_two_pow (n := 9) | exact hlt _ _ (by omega)
  have hbits :
      p2Bit (p2Mask g p) 0 = boolToNat (g (coordAdd p (-1, -1))) ∧
      p2Bit (p2Mask g p) 1 = boolToNat (g (coordAdd p (0, -1))) ∧
      p2Bit (p2Mask g p) 2 = boolToNat (g (coordAdd p (1, -1))) ∧
      p2Bit (p2Mask g p) 3 = boolToNat (g (coordAdd p (-1, 0))) ∧
      p2Bit (p2Mask g p) 4 = boolToNat (g (coordAdd p (0, 0))) ∧
      p2Bit (p2Mask g p) 5 = boolToNat (g (coordAdd p (1, 0))) ∧
      p2Bit (p2Mask g p) 6 = boolToNat (g (coordAdd p (-1, 1))) ∧
      p2Bit (p2Mask g p) 7 = boolToNat (g (coordAdd p (0, 1))) ∧
      p2Bit (p2Mask g p) 8 = boolToNat (g (coordAdd p (1, 1))) :=
    p2Bit_pack9_nat
      (boolToNat (g (coordAdd p (-1, -1)))) (boolToNat (g (coordAdd p (0, -1)))) (boolToNat (g (coordAdd p (1, -1))))
      (boolToNat (g (coordAdd p (-1, 0))))  (boolToNat (g (coordAdd p (0, 0))))  (boolToNat (g (coordAdd p (1, 0))))
      (boolToNat (g (coordAdd p (-1, 1))))  (boolToNat (g (coordAdd p (0, 1))))  (boolToNat (g (coordAdd p (1, 1))))
      (hb2 _) (hb2 _) (hb2 _) (hb2 _) (hb2 _) (hb2 _) (hb2 _) (hb2 _) (hb2 _)
  rw [coordAdd_zero] at hbits
  exact ⟨hm_lt, hbits⟩

private theorem p2Mask_deg (g : Grid) (p : Coord) :
    p2Bit (p2Mask g p) 0 + p2Bit (p2Mask g p) 1 + p2Bit (p2Mask g p) 2 + p2Bit (p2Mask g p) 3 +
    p2Bit (p2Mask g p) 5 + p2Bit (p2Mask g p) 6 + p2Bit (p2Mask g p) 7 + p2Bit (p2Mask g p) 8 =
    liveNeighbors g p := by
  have hb := p2Mask_bits g p
  rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2]
  unfold liveNeighbors; omega

private theorem p2LifeMask_eq_step (g : Grid) (p : Coord) :
    p2LifeMask (p2Mask g p) = boolToNat (step g p) := by
  unfold p2LifeMask
  rw [p2Mask_deg g p, (p2Mask_bits g p).2.2.2.2.2.1]
  unfold step lifeRule
  cases g p <;> simp only [boolToNat] <;>
    (by_cases h3 : liveNeighbors g p = 3
     · simp [h3]
     · by_cases h2 : liveNeighbors g p = 2
       · simp [h2]; try rfl
       · simp [h2, h3, nat_beq_false_of_ne h2, nat_beq_false_of_ne h3])

/-- 8 个外周邻格索引对应的相对坐标偏移 `Δ(idx)`。 -/
private def p2Off (idx : Nat) : Coord :=
  match idx with
  | 0 => (-1, -1) | 1 => (0, -1) | 2 => (1, -1)
  | 3 => (-1, 0)  | 5 => (1, 0)
  | 6 => (-1, 1)  | 7 => (0, 1)  | 8 => (1, 1)
  | _ => (0, 0)

private theorem p2InLive_bounds (g : Grid) (p : Coord) (idx : Nat)
    (hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8) :
    p2InLive (p2Mask g p) idx ≤ liveNeighbors g (coordAdd p (p2Off idx)) ∧
    liveNeighbors g (coordAdd p (p2Off idx)) ≤ p2InLive (p2Mask g p) idx + p2OutCnt idx := by
  have hb := p2Mask_bits g p
  have hle1 : ∀ c : Coord, boolToNat (g c) ≤ 1 := fun c => by cases g c <;> decide
  rcases p with ⟨px, py⟩
  have hnorm : ∀ (a b : Int), px + a + b = px + (a + b) := fun a b => Int.add_assoc px a b
  have hnorm' : ∀ (a b : Int), py + a + b = py + (a + b) := fun a b => Int.add_assoc py a b
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold p2InLive p2OutCnt p2Off liveNeighbors
    rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2]
    unfold coordAdd; dsimp only
    simp only [hnorm, hnorm', Int.reduceAdd, Int.reduceNeg, Int.add_zero]
    have := hle1 (px + -2, py + -2); have := hle1 (px + -2, py + -1); have := hle1 (px + -2, py)
    have := hle1 (px + -2, py + 1); have := hle1 (px + -2, py + 2)
    have := hle1 (px + -1, py + -2); have := hle1 (px + -1, py + 2)
    have := hle1 (px, py + -2); have := hle1 (px, py + 2)
    have := hle1 (px + 1, py + -2); have := hle1 (px + 1, py + 2)
    have := hle1 (px + 2, py + -2); have := hle1 (px + 2, py + -1); have := hle1 (px + 2, py)
    have := hle1 (px + 2, py + 1); have := hle1 (px + 2, py + 2)
    omega

private theorem p2OuterOk_of_step (a b : Grid) (hstep : step a = b) (p : Coord) (idx : Nat)
    (hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8) :
    p2OuterOk (p2Mask a p) (p2Mask b p) (p2InLive (p2Mask a p) idx) (p2OutCnt idx) idx = true := by
  have hb := p2InLive_bounds a p idx hidx
  have hba := p2Mask_bits a p
  have hbb := p2Mask_bits b p
  have hbit_a : p2Bit (p2Mask a p) idx = boolToNat (a (coordAdd p (p2Off idx))) := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hba.2.1
    · exact hba.2.2.1
    · exact hba.2.2.2.1
    · exact hba.2.2.2.2.1
    · exact hba.2.2.2.2.2.2.1
    · exact hba.2.2.2.2.2.2.2.1
    · exact hba.2.2.2.2.2.2.2.2.1
    · exact hba.2.2.2.2.2.2.2.2.2
  have hbit_b : p2Bit (p2Mask b p) idx = boolToNat (b (coordAdd p (p2Off idx))) := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbb.2.1
    · exact hbb.2.2.1
    · exact hbb.2.2.2.1
    · exact hbb.2.2.2.2.1
    · exact hbb.2.2.2.2.2.2.1
    · exact hbb.2.2.2.2.2.2.2.1
    · exact hbb.2.2.2.2.2.2.2.2.1
    · exact hbb.2.2.2.2.2.2.2.2.2
  have hq : b (coordAdd p (p2Off idx)) = lifeRule (a (coordAdd p (p2Off idx))) (liveNeighbors a (coordAdd p (p2Off idx))) := by
    rw [← hstep]; rfl
  unfold p2OuterOk
  rw [hbit_a, hbit_b, hq]
  cases ha : a (coordAdd p (p2Off idx))
  · unfold lifeRule; simp only [boolToNat]
    by_cases h3 : liveNeighbors a (coordAdd p (p2Off idx)) = 3
    · simp [h3, Nat.ble_eq]; omega
    · have hne3 : Nat.beq (p2InLive (p2Mask a p) idx) 3 = false ∨
                  Nat.beq (p2InLive (p2Mask a p) idx + p2OutCnt idx) 3 = false := by
        by_cases hlo : p2InLive (p2Mask a p) idx = 3
        · exact Or.inr (nat_beq_false_of_ne (by omega))
        · exact Or.inl (nat_beq_false_of_ne hlo)
      rcases hne3 with h | h <;> simp [h3, h]
  · unfold lifeRule; simp only [boolToNat]
    by_cases h23 : liveNeighbors a (coordAdd p (p2Off idx)) = 2 ∨ liveNeighbors a (coordAdd p (p2Off idx)) = 3
    · have hcond : (liveNeighbors a (coordAdd p (p2Off idx)) == 2 || liveNeighbors a (coordAdd p (p2Off idx)) == 3) = true := by
        rcases h23 with h | h <;> simp [h]
      simp [hcond, Nat.ble_eq]; omega
    · have hcond : (liveNeighbors a (coordAdd p (p2Off idx)) == 2 || liveNeighbors a (coordAdd p (p2Off idx)) == 3) = false := by
        have h2 : liveNeighbors a (coordAdd p (p2Off idx)) ≠ 2 := fun h => h23 (Or.inl h)
        have h3 : liveNeighbors a (coordAdd p (p2Off idx)) ≠ 3 := fun h => h23 (Or.inr h)
        simp [h2, h3]
      simp [hcond, Nat.ble_eq]; omega

private theorem p2ConsistentPair_of_p2 (g : Grid) (hp2 : step (step g) = g) (p : Coord) :
    p2ConsistentPair (p2Mask g p) (p2Mask (step g) p) = true := by
  unfold p2ConsistentPair
  have hl0 : p2LifeMask (p2Mask g p) = p2Bit (p2Mask (step g) p) 4 := by
    rw [p2LifeMask_eq_step g p, (p2Mask_bits (step g) p).2.2.2.2.2.1]
  have hl1 : p2LifeMask (p2Mask (step g) p) = p2Bit (p2Mask g p) 4 := by
    rw [p2LifeMask_eq_step (step g) p, hp2, (p2Mask_bits g p).2.2.2.2.2.1]
  have h00 := p2OuterOk_of_step g (step g) rfl p 0 (by simp)
  have h01 := p2OuterOk_of_step (step g) g hp2 p 0 (by simp)
  have h10 := p2OuterOk_of_step g (step g) rfl p 1 (by simp)
  have h11 := p2OuterOk_of_step (step g) g hp2 p 1 (by simp)
  have h20 := p2OuterOk_of_step g (step g) rfl p 2 (by simp)
  have h21 := p2OuterOk_of_step (step g) g hp2 p 2 (by simp)
  have h30 := p2OuterOk_of_step g (step g) rfl p 3 (by simp)
  have h31 := p2OuterOk_of_step (step g) g hp2 p 3 (by simp)
  have h50 := p2OuterOk_of_step g (step g) rfl p 5 (by simp)
  have h51 := p2OuterOk_of_step (step g) g hp2 p 5 (by simp)
  have h60 := p2OuterOk_of_step g (step g) rfl p 6 (by simp)
  have h61 := p2OuterOk_of_step (step g) g hp2 p 6 (by simp)
  have h70 := p2OuterOk_of_step g (step g) rfl p 7 (by simp)
  have h71 := p2OuterOk_of_step (step g) g hp2 p 7 (by simp)
  have h80 := p2OuterOk_of_step g (step g) rfl p 8 (by simp)
  have h81 := p2OuterOk_of_step (step g) g hp2 p 8 (by simp)
  simp only [p2OutCnt] at h00 h01 h10 h11 h20 h21 h30 h31 h50 h51 h60 h61 h70 h71 h80 h81
  simp only [hl0, hl1, Nat.beq_refl, h00, h01, h10, h11, h20, h21, h30, h31,
             h50, h51, h60, h61, h70, h71, h80, h81, Bool.and_true]

/-- 格点 `p` 沿 4 个正向（东、北、东北、东南）发射的反对称零和边流。 -/
private def p2FlowE (fOrth : Nat → Int) (g0 g1 : Grid) (p : Coord) : Int :=
  fOrth (p2OrthCode (p2Mask g0 p) (p2Mask g1 p) 5 7 1 8 2)

private def p2FlowN (fOrth : Nat → Int) (g0 g1 : Grid) (p : Coord) : Int :=
  fOrth (p2OrthCode (p2Mask g0 p) (p2Mask g1 p) 7 3 5 6 8)

private def p2FlowNE (fDiag : Nat → Int) (g0 g1 : Grid) (p : Coord) : Int :=
  fDiag (p2DiagCode (p2Mask g0 p) (p2Mask g1 p) 8 5 7)

private def p2FlowSE (fDiag : Nat → Int) (g0 g1 : Grid) (p : Coord) : Int :=
  fDiag (p2DiagCode (p2Mask g0 p) (p2Mask g1 p) 2 5 1)

private theorem p2SwapOrth_code (m0 m1 m0' m1' : Nat)
    (v uL uR vL vR v' uL' uR' vL' vR' : Nat)
    (h1 : p2Bit m0 4 = p2Bit m0' v') (h2 : p2Bit m1 4 = p2Bit m1' v')
    (h3 : p2Bit m0 v = p2Bit m0' 4)  (h4 : p2Bit m1 v = p2Bit m1' 4)
    (h5 : p2Bit m0 uL = p2Bit m0' vR') (h6 : p2Bit m0 uR = p2Bit m0' vL')
    (h7 : p2Bit m0 vL = p2Bit m0' uR') (h8 : p2Bit m0 vR = p2Bit m0' uL')
    (h9 : p2Bit m1 uL = p2Bit m1' vR') (h10 : p2Bit m1 uR = p2Bit m1' vL')
    (h11 : p2Bit m1 vL = p2Bit m1' uR') (h12 : p2Bit m1 vR = p2Bit m1' uL') :
    p2OrthCode m0' m1' v' uL' uR' vL' vR' = p2SwapOrth (p2OrthCode m0 m1 v uL uR vL vR) := by
  unfold p2SwapOrth p2OrthCode
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  have hbit : ∀ x, x < 2 → ∀ j, x.testBit j = (decide (j = 0) && decide (x = 1)) := by
    intro x hx j; have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · cases j with
      | zero => rfl
      | succ j' =>
        have h1lt : (1 : Nat) < 2 ^ (j' + 1) :=
          Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow h1lt]
  have h1bit : ∀ j, (1 : Nat).testBit j = decide (j = 0) := fun j => by
    simpa using hbit 1 (by omega) j
  by_cases hk : k < 12
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hbit _ (p2Bit_lt2 _ _), h1bit]
  · have hge : ∀ i < 12, k - i ≠ 0 := fun i hi => by omega
    have hk0 : k ≠ 0 := by omega
    simp [hbit _ (p2Bit_lt2 _ _), h1bit, hge, hk0]

private theorem p2SwapDiag_code (m0 m1 m0' m1' : Nat)
    (v s1 s2 v' s1' s2' : Nat)
    (h1 : p2Bit m0 4 = p2Bit m0' v') (h2 : p2Bit m1 4 = p2Bit m1' v')
    (h3 : p2Bit m0 v = p2Bit m0' 4)  (h4 : p2Bit m1 v = p2Bit m1' 4)
    (h5 : p2Bit m0 s1 = p2Bit m0' s2') (h6 : p2Bit m0 s2 = p2Bit m0' s1')
    (h7 : p2Bit m1 s1 = p2Bit m1' s2') (h8 : p2Bit m1 s2 = p2Bit m1' s1') :
    p2DiagCode m0' m1' v' s1' s2' = p2SwapDiag (p2DiagCode m0 m1 v s1 s2) := by
  unfold p2SwapDiag p2DiagCode
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  have hbit : ∀ x, x < 2 → ∀ j, x.testBit j = (decide (j = 0) && decide (x = 1)) := by
    intro x hx j; have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · cases j with
      | zero => rfl
      | succ j' =>
        have h1lt : (1 : Nat) < 2 ^ (j' + 1) :=
          Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow h1lt]
  have h1bit : ∀ j, (1 : Nat).testBit j = decide (j = 0) := fun j => by
    simpa using hbit 1 (by omega) j
  by_cases hk : k < 8
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hbit _ (p2Bit_lt2 _ _), h1bit]
  · have hge : ∀ i < 8, k - i ≠ 0 := fun i hi => by omega
    have hk0 : k ≠ 0 := by omega
    simp [hbit _ (p2Bit_lt2 _ _), h1bit, hge, hk0]

/-- `p2ZSum` 在全格点上精确分解为四个方向的差分裂项和！ -/
private theorem p2ZSum_eq_diffs (fOrth fDiag : Nat → Int)
    (hO : ∀ c < 4096, fOrth c + fOrth (p2SwapOrth c) = 0)
    (hD : ∀ c < 256, fDiag c + fDiag (p2SwapDiag c) = 0)
    (g0 g1 : Grid) (p : Coord) :
    p2ZSum fOrth fDiag (p2Mask g0 p) (p2Mask g1 p) =
      ((p2FlowE fOrth g0 g1 p - p2FlowE fOrth g0 g1 (p.1 - 1, p.2)) +
       (p2FlowN fOrth g0 g1 p - p2FlowN fOrth g0 g1 (p.1, p.2 - 1))) +
      ((p2FlowNE fDiag g0 g1 p - p2FlowNE fDiag g0 g1 (p.1 - 1, p.2 - 1)) +
       (p2FlowSE fDiag g0 g1 p - p2FlowSE fDiag g0 g1 (p.1 - 1, p.2 + 1))) := by
  rcases p with ⟨px, py⟩
  have hW : p2OrthCode (p2Mask g0 (px, py)) (p2Mask g1 (px, py)) 3 1 7 0 6 =
      p2SwapOrth (p2OrthCode (p2Mask g0 (px - 1, py)) (p2Mask g1 (px - 1, py)) 5 7 1 8 2) := by
    apply p2SwapOrth_code <;>
      simp only [p2Mask_bits, coordAdd] <;> congr 2 <;> apply Prod.ext <;> omega
  have hS : p2OrthCode (p2Mask g0 (px, py)) (p2Mask g1 (px, py)) 1 5 3 2 0 =
      p2SwapOrth (p2OrthCode (p2Mask g0 (px, py - 1)) (p2Mask g1 (px, py - 1)) 7 3 5 6 8) := by
    apply p2SwapOrth_code <;>
      simp only [p2Mask_bits, coordAdd] <;> congr 2 <;> apply Prod.ext <;> omega
  have hSW : p2DiagCode (p2Mask g0 (px, py)) (p2Mask g1 (px, py)) 0 3 1 =
      p2SwapDiag (p2DiagCode (p2Mask g0 (px - 1, py - 1)) (p2Mask g1 (px - 1, py - 1)) 8 5 7) := by
    apply p2SwapDiag_code <;>
      simp only [p2Mask_bits, coordAdd] <;> congr 2 <;> apply Prod.ext <;> omega
  have hNW : p2DiagCode (p2Mask g0 (px, py)) (p2Mask g1 (px, py)) 6 3 7 =
      p2SwapDiag (p2DiagCode (p2Mask g0 (px - 1, py + 1)) (p2Mask g1 (px - 1, py + 1)) 2 5 1) := by
    apply p2SwapDiag_code <;>
      simp only [p2Mask_bits, coordAdd] <;> congr 2 <;> apply Prod.ext <;> omega
  have eW := hO _ (p2OrthCode_lt (p2Mask g0 (px - 1, py)) (p2Mask g1 (px - 1, py)) 5 7 1 8 2)
  have eS := hO _ (p2OrthCode_lt (p2Mask g0 (px, py - 1)) (p2Mask g1 (px, py - 1)) 7 3 5 6 8)
  have eSW := hD _ (p2DiagCode_lt (p2Mask g0 (px - 1, py - 1)) (p2Mask g1 (px - 1, py - 1)) 8 5 7)
  have eNW := hD _ (p2DiagCode_lt (p2Mask g0 (px - 1, py + 1)) (p2Mask g1 (px - 1, py + 1)) 2 5 1)
  unfold p2ZSum p2FlowE p2FlowN p2FlowNE p2FlowSE; dsimp only
  rw [hW, hS, hSW, hNW]; omega

/-! ### 第四部分：主定理 B — 任意周期-2 振荡器普遍平均密度上界 `ρ_avg ≤ 16/31` -/

/-- **主定理 B1（普遍周期-2 振荡器平均密度上界 `ρ_avg ≤ 16/31` — 零周期性假设）**：
    对 `ℤ²` 上**任意**周期-2 振荡器 `g`（`step (step g) = g`，无需任何空间周期性或有限支撑假设）
    与任意正方形盒 `[-N, N]²`：
    `31 * (|G₀ ∩ B_N| + |G₁ ∩ B_N|) ≤ 32 * (2*N + 1)² + 161 * (2*N + 1)`！ -/
theorem p2_density_le_16_31_box (g : Grid) (hp2 : step (step g) = g) (N : Nat) :
    31 * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N) ≤
      32 * ((2 * N + 1) * (2 * N + 1)) + 161 * (2 * N + 1) := by
  have hpt : ∀ p : Coord,
      31744 * ((if g p = true then (1 : Int) else 0) + (if step g p = true then (1 : Int) else 0)) ≤
      32768 + p2ZSum p2Orth2 p2Diag2 (p2Mask g p) (p2Mask (step g) p) := by
    intro p
    have hcons := p2ConsistentPair_of_p2 g hp2 p
    have hchk := p2CheckPairBoth_all (p2Mask g p) (p2Mask (step g) p)
      (p2Mask_bits g p).1 (p2Mask_bits (step g) p).1
    unfold p2CheckPairBoth at hchk
    rw [hcons] at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
    have hB := hchk.1.1.1.1
    rw [(p2Mask_bits g p).2.2.2.2.2.1, (p2Mask_bits (step g) p).2.2.2.2.2.1] at hB
    rw [p2ZSum_eq_U2]
    cases h0 : g p <;> cases h1 : step g p <;> simp [h0, h1, boolToNat] at hB ⊢ <;> omega
  have hsum := p2_sumBox2D_le _ _ N (fun p _ => hpt p)
  rw [p2_sumBox2D_mul_const, p2_sumBox2D_add,
      p2_sumBox2D_ind_eq_countInBox, p2_sumBox2D_ind_eq_countInBox,
      p2_sumBox2D_add, p2_sumBox2D_const] at hsum
  have hz : sumBox2D (fun p => p2ZSum p2Orth2 p2Diag2 (p2Mask g p) (p2Mask (step g) p)) N ≤
      163928 * ((2 * N + 1 : Nat) : Int) := by
    have heq : (fun p => p2ZSum p2Orth2 p2Diag2 (p2Mask g p) (p2Mask (step g) p)) =
        (fun p => ((p2FlowE p2Orth2 g (step g) p - p2FlowE p2Orth2 g (step g) (p.1 - 1, p.2)) +
                   (p2FlowN p2Orth2 g (step g) p - p2FlowN p2Orth2 g (step g) (p.1, p.2 - 1))) +
                  ((p2FlowNE p2Diag2 g (step g) p - p2FlowNE p2Diag2 g (step g) (p.1 - 1, p.2 - 1)) +
                   (p2FlowSE p2Diag2 g (step g) p - p2FlowSE p2Diag2 g (step g) (p.1 - 1, p.2 + 1)))) := by
      funext p
      exact p2ZSum_eq_diffs p2Orth2 p2Diag2
        (fun c hc => (p2Orth2_props c hc).1) (fun c hc => (p2Diag2_props c hc).1) g (step g) p
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add, p2_sumBox2D_add]
    have hE := p2_sumBox2D_diff_x_upper (p2FlowE p2Orth2 g (step g)) 11594 N
      (fun p => (p2Orth2_props _ (p2OrthCode_lt _ _ _ _ _ _ _)).2.2)
    have hN := p2_sumBox2D_diff_y_upper (p2FlowN p2Orth2 g (step g)) 11594 N
      (fun p => (p2Orth2_props _ (p2OrthCode_lt _ _ _ _ _ _ _)).2.2)
    have hNE := p2_sumBox2D_diff_pp_upper (p2FlowNE p2Diag2 g (step g)) 14694 N
      (fun p => (p2Diag2_props _ (p2DiagCode_lt _ _ _ _ _)).2.2)
    have hSE := p2_sumBox2D_diff_pm_upper (p2FlowSE p2Diag2 g (step g)) 14694 N
      (fun p => (p2Diag2_props _ (p2DiagCode_lt _ _ _ _ _)).2.2)
    omega
  have hM : ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * 32768) =
      32768 * (((2 * N + 1) * (2 * N + 1) : Nat) : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm _ 32768]
  omega

/-- **推论 B2（无周期性假设：任何周期-2 振荡器均不可能具有严格大于 `16/31` 的平均下密度）**：
    对任意周期-2 振荡器 `g`（`step (step g) = g`）与任意分数 `a / b > 16 / 31`
    （即 `b > 0 ∧ 31 * a > 16 * b`），存在有限尺度 `N`，使
    `(|G₀ ∩ B_N| + |G₁ ∩ B_N|) / (2 * (2*N+1)²) < a / b`！ -/
theorem p2_no_avg_density_gt_16_31 (g : Grid) (hp2 : step (step g) = g)
    (a b : Nat) (hb : b > 0) (hgt : 31 * a > 16 * b) :
    ∃ N : Nat,
      b * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N) <
        2 * a * ((2 * N + 1) * (2 * N + 1)) := by
  let N : Nat := 161 * b
  refine ⟨N, ?_⟩
  have hbox := p2_density_le_16_31_box g hp2 N
  let M : Nat := 2 * N + 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hM_gt : 161 * b < M := by dsimp [M, N]; omega
  have h1 : 31 * (b * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N)) ≤
      b * (32 * (M * M) + 161 * M) := by
    have hmul := Nat.mul_le_mul_left b hbox
    have hcomm : 31 * (b * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N)) =
        b * (31 * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 31 b, Nat.mul_assoc]
    rw [hcomm]; exact hmul
  have h2 : b * (32 * (M * M) + 161 * M) < 31 * (2 * a * (M * M)) := by
    have hdiff : 32 * b + 1 ≤ 62 * a := by omega
    have h161 : b * (161 * M) < M * M := by
      have hcomm : b * (161 * M) = (161 * b) * M := by rw [← Nat.mul_assoc, Nat.mul_comm b 161]
      rw [hcomm]; exact Nat.mul_lt_mul_of_pos_right hM_gt hM_pos
    have hexp : b * (32 * (M * M) + 161 * M) = (32 * b) * (M * M) + b * (161 * M) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 32]
    have hrhs : 31 * (2 * a * (M * M)) = (62 * a) * (M * M) := by
      calc 31 * (2 * a * (M * M))
          = (31 * 2) * a * (M * M) := by simp only [Nat.mul_assoc]
        _ = (62 * a) * (M * M) := rfl
    have hle : (32 * b + 1) * (M * M) ≤ (62 * a) * (M * M) := Nat.mul_le_mul_right _ hdiff
    have hadd : (32 * b + 1) * (M * M) = (32 * b) * (M * M) + M * M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 : 31 * (b * (countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N)) <
      31 * (2 * a * (M * M)) := Nat.lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_left h3

/-! ### 第五部分：定向脆弱度流、1 步脆弱度充要判定与主定理 A（`φ₁^(p2) ≥ ρ_avg`） -/

private theorem p2_liveNeighbors_flip_self (g : Grid) (q : Coord) :
    liveNeighbors (flipCell g q) q = liveNeighbors g q := by
  have hne : ∀ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) → coordAdd q (dx, dy) ≠ q := by
    intro dx dy h r; rcases q with ⟨qx, qy⟩; simp [coordAdd] at r; omega
  unfold liveNeighbors flipCell
  simp only [hne (-1) (-1) (Or.inl (by omega)), hne (-1) 0 (Or.inl (by omega)),
             hne (-1) 1 (Or.inl (by omega)), hne 0 (-1) (Or.inr (by omega)),
             hne 0 1 (Or.inr (by omega)), hne 1 (-1) (Or.inl (by omega)),
             hne 1 0 (Or.inl (by omega)), hne 1 1 (Or.inl (by omega)), ↓reduceIte]

private theorem p2_liveNeighbors_flip_nbr (g : Grid) (q r : Coord)
    (hdiff : InBox 1 (coordSub r q)) (hne : r ≠ q) :
    liveNeighbors (flipCell g q) r =
      if g q then liveNeighbors g r - 1 else liveNeighbors g r + 1 := by
  rcases q with ⟨qx, qy⟩; rcases r with ⟨rx, ry⟩
  simp only [InBox, coordSub] at hdiff
  have hcell : ∀ a b : Int,
      boolToNat (flipCell g (qx, qy) (rx + a, ry + b)) =
      if rx + a = qx ∧ ry + b = qy then (if g (qx, qy) then 0 else 1)
      else boolToNat (g (rx + a, ry + b)) := by
    intro a b; unfold flipCell
    by_cases hp : (rx + a, ry + b) = (qx, qy)
    · have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp only at h1 h2
      simp only [h1, h2, and_self, ↓reduceIte]; cases g (qx, qy) <;> rfl
    · have hnp : ¬ (rx + a = qx ∧ ry + b = qy) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      simp only [hp, hnp, ↓reduceIte]
  unfold liveNeighbors coordAdd; dsimp only
  rw [hcell (-1) (-1), hcell (-1) 0, hcell (-1) 1, hcell 0 (-1),
      hcell 0 1, hcell 1 (-1), hcell 1 0, hcell 1 1]
  have hdx : qx - rx = -1 ∨ qx - rx = 0 ∨ qx - rx = 1 := by omega
  have hdy : qy - ry = -1 ∨ qy - ry = 0 ∨ qy - ry = 1 := by omega
  have hne' : qx ≠ rx ∨ qy ≠ ry := by
    by_cases h1 : qx = rx
    · by_cases h2 : qy = ry
      · exact absurd (Prod.ext h1.symm h2.symm) hne
      · exact Or.inr h2
    · exact Or.inl h1
  have h_one : ∀ a b : Int, qx - rx = a → qy - ry = b → (rx + a, ry + b) = (qx, qy) := by
    intro a b ha hb; apply Prod.ext <;> omega
  have hx_m1 : rx + -1 = qx ↔ qx - rx = -1 := by omega
  have hx_0  : rx = qx ↔ qx - rx = 0 := by omega
  have hx_1  : rx + 1 = qx ↔ qx - rx = 1 := by omega
  have hy_m1 : ry + -1 = qy ↔ qy - ry = -1 := by omega
  have hy_0  : ry = qy ↔ qy - ry = 0 := by omega
  have hy_1  : ry + 1 = qy ↔ qy - ry = 1 := by omega
  rcases hdx with hx | hx | hx <;> rcases hdy with hy | hy | hy
  · cases hv : g (qx, qy) <;> (rw [h_one (-1) (-1) hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one (-1) 0 hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one (-1) 1 hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one 0 (-1) hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · exfalso; omega
  · cases hv : g (qx, qy) <;> (rw [h_one 0 1 hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one 1 (-1) hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one 1 0 hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)
  · cases hv : g (qx, qy) <;> (rw [h_one 1 1 hx hy, hv]; simp [hx_m1, hx_0, hx_1, hy_m1, hy_0, hy_1, hx, hy, boolToNat]; try omega)

private theorem p2_deg2_isFragile1 (a : Grid) (p : Coord) (hd : liveNeighbors a p = 2) :
    IsFragile1 a p := by
  intro heq
  have hp := congrFun heq p
  unfold step at hp
  rw [p2_liveNeighbors_flip_self, hd] at hp
  unfold flipCell at hp
  simp only [↓reduceIte] at hp
  cases h : a p <;> simp [h, lifeRule] at hp

private theorem p2_nbr_dead3_isFragile1 (a : Grid) (p q : Coord)
    (hdiff : InBox 1 (coordSub q p)) (hne : q ≠ p)
    (hq0 : a q = false) (hd : liveNeighbors a q = 3) : IsFragile1 a p := by
  intro heq
  have hst := congrFun heq q
  unfold step at hst
  rw [p2_liveNeighbors_flip_nbr a p q hdiff hne, hd] at hst
  unfold flipCell at hst
  simp only [hne, ↓reduceIte, hq0] at hst
  cases hp : a p <;> simp [hp, lifeRule] at hst

private theorem p2_dead_nbr_live3_isFragile1 (a : Grid) (p q : Coord)
    (hdiff : InBox 1 (coordSub q p)) (hne : q ≠ p)
    (hp0 : a p = false) (hq1 : a q = true) (hd : liveNeighbors a q = 3) : IsFragile1 a p := by
  intro heq
  have hst := congrFun heq q
  unfold step at hst
  rw [p2_liveNeighbors_flip_nbr a p q hdiff hne, hp0, hd] at hst
  unfold flipCell at hst
  simp only [hne, ↓reduceIte, hq1] at hst
  simp [lifeRule] at hst

private theorem p2_live_nbr_live2_isFragile1 (a : Grid) (p q : Coord)
    (hdiff : InBox 1 (coordSub q p)) (hne : q ≠ p)
    (hp1 : a p = true) (hq1 : a q = true) (hd : liveNeighbors a q = 2) : IsFragile1 a p := by
  intro heq
  have hst := congrFun heq q
  unfold step at hst
  rw [p2_liveNeighbors_flip_nbr a p q hdiff hne, hp1, hd] at hst
  unfold flipCell at hst
  simp only [hne, ↓reduceIte, hq1] at hst
  simp [lifeRule] at hst

private def p2OppIdx (idx : Nat) : Nat :=
  match idx with
  | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5
  | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 0
  | _ => 4

private theorem p2Edge13_opp (a : Grid) (p : Coord) (idx : Nat)
    (hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8) :
    p2Edge13 (p2Mask a (coordAdd p (p2Off idx))) (p2OppIdx idx) false =
    p2Edge13 (p2Mask a p) idx true := by
  rcases p with ⟨px, py⟩
  have horth : ∀ (b1 b2 c1 c2 : Bool),
      let b1' := boolToNat c2; let b2' := boolToNat c1
      let c1' := boolToNat b2; let c2' := boolToNat b1
      (let sc := b1' + b2'; let sn := c1' + c2'
       match Nat.beq sc 1 && Nat.beq sn 1 with
       | true => match Nat.beq b1' c1' with | true => 4 | false => 9
       | false => sc * 3 + sn) =
      (let sc := boolToNat b1 + boolToNat b2; let sn := boolToNat c1 + boolToNat c2
       match Nat.beq sn 1 && Nat.beq sc 1 with
       | true => match Nat.beq (boolToNat b1) (boolToNat c1) with | true => 4 | false => 9
       | false => sn * 3 + sc) := by
    intro b1 b2 c1 c2; cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold p2Edge13 p2OppIdx p2Off
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + -1 + 1, py + -1 + 0) = (px + 0, py + -1) := by apply Prod.ext <;> omega
    have h2 : (px + -1 + 0, py + -1 + 1) = (px + -1, py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2]; omega
  · unfold p2Edge13 p2OppIdx p2Off p2Orth10; dsimp only
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + 0 + -1, py + -1 + 0) = (px + -1, py + -1) := by apply Prod.ext <;> omega
    have h2 : (px + 0 + 1,  py + -1 + 0) = (px + 1,  py + -1) := by apply Prod.ext <;> omega
    have h3 : (px + 0 + -1, py + -1 + 1) = (px + -1, py + 0) := by apply Prod.ext <;> omega
    have h4 : (px + 0 + 1,  py + -1 + 1) = (px + 1,  py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2, h3, h4]
    exact horth (a (px + 1, py + 0)) (a (px + -1, py + 0)) (a (px + 1, py + -1)) (a (px + -1, py + -1))
  · unfold p2Edge13 p2OppIdx p2Off
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + 1 + -1, py + -1 + 0) = (px + 0, py + -1) := by apply Prod.ext <;> omega
    have h2 : (px + 1 + 0,  py + -1 + 1) = (px + 1, py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2]; omega
  · unfold p2Edge13 p2OppIdx p2Off p2Orth10; dsimp only
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + -1 + 0, py + 0 + 1)  = (px + -1, py + 1) := by apply Prod.ext <;> omega
    have h2 : (px + -1 + 0, py + 0 + -1) = (px + -1, py + -1) := by apply Prod.ext <;> omega
    have h3 : (px + -1 + 1, py + 0 + 1)  = (px + 0,  py + 1) := by apply Prod.ext <;> omega
    have h4 : (px + -1 + 1, py + 0 + -1) = (px + 0,  py + -1) := by apply Prod.ext <;> omega
    rw [h1, h2, h3, h4]
    exact horth (a (px + 0, py + -1)) (a (px + 0, py + 1)) (a (px + -1, py + -1)) (a (px + -1, py + 1))
  · unfold p2Edge13 p2OppIdx p2Off p2Orth10; dsimp only
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + 1 + 0,  py + 0 + -1) = (px + 1, py + -1) := by apply Prod.ext <;> omega
    have h2 : (px + 1 + 0,  py + 0 + 1)  = (px + 1, py + 1) := by apply Prod.ext <;> omega
    have h3 : (px + 1 + -1, py + 0 + -1) = (px + 0, py + -1) := by apply Prod.ext <;> omega
    have h4 : (px + 1 + -1, py + 0 + 1)  = (px + 0, py + 1) := by apply Prod.ext <;> omega
    rw [h1, h2, h3, h4]
    exact horth (a (px + 0, py + 1)) (a (px + 0, py + -1)) (a (px + 1, py + 1)) (a (px + 1, py + -1))
  · unfold p2Edge13 p2OppIdx p2Off
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + -1 + 1, py + 1 + 0)  = (px + 0,  py + 1) := by apply Prod.ext <;> omega
    have h2 : (px + -1 + 0, py + 1 + -1) = (px + -1, py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2]; omega
  · unfold p2Edge13 p2OppIdx p2Off p2Orth10; dsimp only
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + 0 + 1,  py + 1 + 0)  = (px + 1,  py + 1) := by apply Prod.ext <;> omega
    have h2 : (px + 0 + -1, py + 1 + 0)  = (px + -1, py + 1) := by apply Prod.ext <;> omega
    have h3 : (px + 0 + 1,  py + 1 + -1) = (px + 1,  py + 0) := by apply Prod.ext <;> omega
    have h4 : (px + 0 + -1, py + 1 + -1) = (px + -1, py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2, h3, h4]
    exact horth (a (px + -1, py + 0)) (a (px + 1, py + 0)) (a (px + -1, py + 1)) (a (px + 1, py + 1))
  · unfold p2Edge13 p2OppIdx p2Off
    simp only [p2Mask_bits, coordAdd]
    have h1 : (px + 1 + -1, py + 1 + 0)  = (px + 0, py + 1) := by apply Prod.ext <;> omega
    have h2 : (px + 1 + 0,  py + 1 + -1) = (px + 1, py + 0) := by apply Prod.ext <;> omega
    rw [h1, h2]; omega

private theorem p2Edge13_lt13 (m idx : Nat) (fl : Bool) : p2Edge13 m idx fl < 13 := by
  have h10 : ∀ u1 u2 v1 v2, p2Orth10 m u1 u2 v1 v2 fl < 10 := by
    intro u1 u2 v1 v2; unfold p2Orth10
    have h1 : p2Bit m u1 = 0 ∨ p2Bit m u1 = 1 := by have := p2Bit_lt2 m u1; omega
    have h2 : p2Bit m u2 = 0 ∨ p2Bit m u2 = 1 := by have := p2Bit_lt2 m u2; omega
    have h3 : p2Bit m v1 = 0 ∨ p2Bit m v1 = 1 := by have := p2Bit_lt2 m v1; omega
    have h4 : p2Bit m v2 = 0 ∨ p2Bit m v2 = 1 := by have := p2Bit_lt2 m v2; omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    cases fl <;> simp only [h1, h2, h3, h4] <;> decide
  cases idx with
  | zero => show 10 + p2Bit m 3 + p2Bit m 1 < 13; have := p2Bit_lt2 m 3; have := p2Bit_lt2 m 1; omega
  | succ i1 => cases i1 with
    | zero => exact Nat.lt_trans (h10 5 3 2 0) (by omega)
    | succ i2 => cases i2 with
      | zero => show 10 + p2Bit m 5 + p2Bit m 1 < 13; have := p2Bit_lt2 m 5; have := p2Bit_lt2 m 1; omega
      | succ i3 => cases i3 with
        | zero => exact Nat.lt_trans (h10 1 7 0 6) (by omega)
        | succ i4 => cases i4 with
          | zero => show 0 < 13; omega
          | succ i5 => cases i5 with
            | zero => exact Nat.lt_trans (h10 7 1 8 2) (by omega)
            | succ i6 => cases i6 with
              | zero => show 10 + p2Bit m 3 + p2Bit m 7 < 13; have := p2Bit_lt2 m 3; have := p2Bit_lt2 m 7; omega
              | succ i7 => cases i7 with
                | zero => exact Nat.lt_trans (h10 3 5 6 8) (by omega)
                | succ i8 => cases i8 with
                  | zero => show 10 + p2Bit m 5 + p2Bit m 7 < 13; have := p2Bit_lt2 m 5; have := p2Bit_lt2 m 7; omega
                  | succ _ => show 0 < 13; omega

/-- 相位 `a` 下格点 `p` 沿方向 `idx` 向邻格 `p + Δ(idx)` 发送的非负定向脆弱度流（`Nat`）。 -/
private def p2DirFlowU (a : Grid) (p : Coord) (idx : Nat) : Nat :=
  let m := p2Mask a p
  let c := p2Bit m 4
  let deg := p2Bit m 0 + p2Bit m 1 + p2Bit m 2 + p2Bit m 3 +
             p2Bit m 5 + p2Bit m 6 + p2Bit m 7 + p2Bit m 8
  let an := p2Bit m idx
  let ev := p2Edge13 m idx false
  match Nat.beq c 1 && Nat.beq deg 3 && Nat.beq an 0 with
  | true => p2Wf1U ev
  | false =>
    match Nat.beq c 0 && Nat.beq deg 3 with
    | true => p2Wf1U ((match Nat.beq an 0 with | true => 13 | false => 26) + ev)
    | false =>
      match Nat.beq c 1 && Nat.beq deg 2 && Nat.beq an 1 with
      | true => p2Wf1U (39 + ev)
      | false => 0

private def p2DirFlow (a : Grid) (p : Coord) (idx : Nat) : Int :=
  (p2DirFlowU a p idx : Int)

private theorem p2DirFlow_bounds (a : Grid) (p : Coord) (idx : Nat) :
    0 ≤ p2DirFlow a p idx ∧ p2DirFlow a p idx ≤ 3004 := by
  unfold p2DirFlow p2DirFlowU; dsimp only
  have hev := p2Edge13_lt13 (p2Mask a p) idx false
  split
  · exact p2Wf1_props _ (by omega)
  · split
    · split
      · exact p2Wf1_props _ (by omega)
      · exact p2Wf1_props _ (by omega)
    · split
      · exact p2Wf1_props _ (by omega)
      · exact ⟨by omega, by omega⟩

private def p2DirNetIn (a : Grid) (p : Coord) : Int :=
  (p2DirFlow a (coordAdd p (-1, -1)) 8 - p2DirFlow a p 0) +
  (p2DirFlow a (coordAdd p (0, -1))  7 - p2DirFlow a p 1) +
  (p2DirFlow a (coordAdd p (1, -1))  6 - p2DirFlow a p 2) +
  (p2DirFlow a (coordAdd p (-1, 0))  5 - p2DirFlow a p 3) +
  (p2DirFlow a (coordAdd p (1, 0))   3 - p2DirFlow a p 5) +
  (p2DirFlow a (coordAdd p (-1, 1))  2 - p2DirFlow a p 6) +
  (p2DirFlow a (coordAdd p (0, 1))   1 - p2DirFlow a p 7) +
  (p2DirFlow a (coordAdd p (1, 1))   0 - p2DirFlow a p 8)

private def p2DirPhiE (a : Grid) (p : Coord) : Int :=
  p2DirFlow a p 5 - p2DirFlow a (p.1 + 1, p.2) 3

private def p2DirPhiN (a : Grid) (p : Coord) : Int :=
  p2DirFlow a p 7 - p2DirFlow a (p.1, p.2 + 1) 1

private def p2DirPhiNE (a : Grid) (p : Coord) : Int :=
  p2DirFlow a p 8 - p2DirFlow a (p.1 + 1, p.2 + 1) 0

private def p2DirPhiSE (a : Grid) (p : Coord) : Int :=
  p2DirFlow a p 2 - p2DirFlow a (p.1 + 1, p.2 - 1) 6

private theorem p2DirNetIn_neg_eq_diffs (a : Grid) (p : Coord) :
    -(p2DirNetIn a p) =
      ((p2DirPhiE a p - p2DirPhiE a (p.1 - 1, p.2)) +
       (p2DirPhiN a p - p2DirPhiN a (p.1, p.2 - 1))) +
      ((p2DirPhiNE a p - p2DirPhiNE a (p.1 - 1, p.2 - 1)) +
       (p2DirPhiSE a p - p2DirPhiSE a (p.1 - 1, p.2 + 1))) := by
  rcases p with ⟨px, py⟩
  unfold p2DirNetIn p2DirPhiE p2DirPhiN p2DirPhiNE p2DirPhiSE coordAdd; dsimp only
  have h1 : px - 1 + 1 = px := by omega
  have h2 : py - 1 + 1 = py := by omega
  have h3 : py + 1 - 1 = py := by omega
  have h4 : px + -1 = px - 1 := by omega
  have h5 : py + -1 = py - 1 := by omega
  have h6 : px + 0 = px := by omega
  have h7 : py + 0 = py := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

private theorem p2DirPhi_bounds (a : Grid) (p : Coord) :
    (-3004 ≤ p2DirPhiE a p  ∧ p2DirPhiE a p  ≤ 3004) ∧
    (-3004 ≤ p2DirPhiN a p  ∧ p2DirPhiN a p  ≤ 3004) ∧
    (-3004 ≤ p2DirPhiNE a p ∧ p2DirPhiNE a p ≤ 3004) ∧
    (-3004 ≤ p2DirPhiSE a p ∧ p2DirPhiSE a p ≤ 3004) := by
  unfold p2DirPhiE p2DirPhiN p2DirPhiNE p2DirPhiSE
  have h1 := p2DirFlow_bounds a p 5; have h2 := p2DirFlow_bounds a (p.1 + 1, p.2) 3
  have h3 := p2DirFlow_bounds a p 7; have h4 := p2DirFlow_bounds a (p.1, p.2 + 1) 1
  have h5 := p2DirFlow_bounds a p 8; have h6 := p2DirFlow_bounds a (p.1 + 1, p.2 + 1) 0
  have h7 := p2DirFlow_bounds a p 2; have h8 := p2DirFlow_bounds a (p.1 + 1, p.2 - 1) 6
  omega

/-- 核心桥接引理：在任意相位 `a` 与 `b = step a` 下，`p2PhaseTermsU` 精确控制 `p2DirNetIn` 与 `IsFragile1 a p`！ -/
private theorem p2PhaseTermsU_sound (a b : Grid) (hstep : step a = b) (p : Coord) :
    let t := p2PhaseTermsU (p2Mask a p) (p2Mask b p)
    (t.2.2.2 = true → IsFragile1 a p) ∧
    (IsFragile1 a p → p2DirNetIn a p ≤ (t.1 : Int) - (t.2.1 : Int) + (t.2.2.1 : Int)) ∧
    (¬ IsFragile1 a p → p2DirNetIn a p ≤ (t.1 : Int) - (t.2.1 : Int)) := by
  let ma := p2Mask a p
  let mb := p2Mask b p
  have hba := p2Mask_bits a p
  have hbb := p2Mask_bits b p
  have hdeg_p := p2Mask_deg a p
  have hnbr : ∀ (idx : Nat),
      (idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8) →
      let q := coordAdd p (p2Off idx)
      let c := p2Bit ma 4
      let ay := p2Bit ma idx; let by_ := p2Bit mb idx
      let ev := p2Edge13 ma idx true
      let lo := p2InLive ma idx
      let hi := lo + p2OutCnt idx
      let res : Nat × Nat × Bool :=
        match Nat.beq ay 0 && Nat.beq by_ 1 with
        | true => (p2Wf1U ((match Nat.beq c 0 with | true => 13 | false => 26) + ev), 0, true)
        | false =>
          match Nat.beq ay 1 && Nat.beq by_ 1 with
          | true =>
            let cdv :=
              (match Nat.beq c 0 && Nat.ble lo 3 && Nat.ble 3 hi with | true => p2Wf1U ev | false => 0) +
              (match Nat.beq c 1 && Nat.ble lo 2 && Nat.ble 2 hi with | true => p2Wf1U (39 + ev) | false => 0)
            let efv := (Nat.beq c 0 && Nat.beq lo 3) || (Nat.beq c 1 && Nat.beq hi 2)
            (0, cdv, efv)
          | false => (0, 0, false)
      (res.2.2 = true → IsFragile1 a p) ∧
      (IsFragile1 a p → p2DirFlowU a q (p2OppIdx idx) ≤ res.1 + res.2.1) ∧
      (¬ IsFragile1 a p → p2DirFlowU a q (p2OppIdx idx) ≤ res.1) := by
    intro idx hidx
    let q := coordAdd p (p2Off idx)
    have hdiff : InBox 1 (coordSub q p) := by
      rcases p with ⟨px, py⟩
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [q, p2Off, coordAdd, coordSub, InBox]; omega)
    have hne : q ≠ p := by
      rcases p with ⟨px, py⟩
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; simp only [q, p2Off, coordAdd] at h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega)
    have hqp : coordAdd q (p2Off (p2OppIdx idx)) = p := by
      rcases p with ⟨px, py⟩
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [q, p2Off, p2OppIdx, coordAdd]; apply Prod.ext <;> omega)
    have hbit_ay : p2Bit ma idx = boolToNat (a q) := by
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hba.2.1
      · exact hba.2.2.1
      · exact hba.2.2.2.1
      · exact hba.2.2.2.2.1
      · exact hba.2.2.2.2.2.2.1
      · exact hba.2.2.2.2.2.2.2.1
      · exact hba.2.2.2.2.2.2.2.2.1
      · exact hba.2.2.2.2.2.2.2.2.2
    have hbit_by : p2Bit mb idx = boolToNat (b q) := by
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbb.2.1
      · exact hbb.2.2.1
      · exact hbb.2.2.2.1
      · exact hbb.2.2.2.2.1
      · exact hbb.2.2.2.2.2.2.1
      · exact hbb.2.2.2.2.2.2.2.1
      · exact hbb.2.2.2.2.2.2.2.2.1
      · exact hbb.2.2.2.2.2.2.2.2.2
    have hbit_q_p : p2Bit (p2Mask a q) (p2OppIdx idx) = boolToNat (a p) := by
      have hbq := p2Mask_bits a q
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.2.2.2.2.2.2
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.2.2.2.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.2.2.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.2.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.2.1
      · simp only [p2OppIdx, p2Off] at hqp ⊢; rw [← hqp]; exact hbq.2.1
    have hlo_hi : p2InLive ma idx ≤ liveNeighbors a q ∧ liveNeighbors a q ≤ p2InLive ma idx + p2OutCnt idx :=
      p2InLive_bounds a p idx hidx
    have hev_eq := p2Edge13_opp a p idx hidx
    have hdeg_q := p2Mask_deg a q
    have hq_step : b q = lifeRule (a q) (liveNeighbors a q) := by rw [← hstep]; rfl
    have hflow_q : p2DirFlowU a q (p2OppIdx idx) =
        let c := boolToNat (a q); let deg := liveNeighbors a q
        let an := boolToNat (a p); let ev := p2Edge13 ma idx true
        match Nat.beq c 1 && Nat.beq deg 3 && Nat.beq an 0 with
        | true => p2Wf1U ev
        | false =>
          match Nat.beq c 0 && Nat.beq deg 3 with
          | true => p2Wf1U ((match Nat.beq an 0 with | true => 13 | false => 26) + ev)
          | false =>
            match Nat.beq c 1 && Nat.beq deg 2 && Nat.beq an 1 with
            | true => p2Wf1U (39 + ev)
            | false => 0 := by
      unfold p2DirFlowU; dsimp only
      rw [(p2Mask_bits a q).2.2.2.2.2.1, hdeg_q, hbit_q_p, hev_eq]
    dsimp only
    rw [hba.2.2.2.2.2.1, hbit_ay, hbit_by, hflow_q]
    cases haq : a q with
    | false =>
      cases hbq_v : b q with
      | false =>
        rw [haq, lifeRule] at hq_step
        have hdne3 : liveNeighbors a q ≠ 3 := by intro h; rw [h] at hq_step; simp [hbq_v] at hq_step
        have hbeq3 : Nat.beq (liveNeighbors a q) 3 = false := nat_beq_false_of_ne hdne3
        simp [boolToNat, hbeq3, Nat.beq]
      | true =>
        rw [haq, lifeRule] at hq_step
        have hd3 : liveNeighbors a q = 3 := by
          have : (liveNeighbors a q == 3) = true := by simpa [hbq_v] using hq_step.symm
          exact beq_iff_eq.mp this
        have hfr : IsFragile1 a p := p2_nbr_dead3_isFragile1 a p q hdiff hne haq hd3
        cases hap : a p <;> simp [boolToNat, hd3, hfr, Nat.beq]
    | true =>
      cases hbq_v : b q with
      | false =>
        rw [haq, lifeRule] at hq_step
        have hne23 : liveNeighbors a q ≠ 2 ∧ liveNeighbors a q ≠ 3 := by
          have : (liveNeighbors a q == 2 || liveNeighbors a q == 3) = false := by
            simpa [hbq_v] using hq_step.symm
          rw [Bool.or_eq_false_iff] at this
          exact ⟨beq_eq_false_iff_ne.mp this.1, beq_eq_false_iff_ne.mp this.2⟩
        have hb2 : Nat.beq (liveNeighbors a q) 2 = false := nat_beq_false_of_ne hne23.1
        have hb3 : Nat.beq (liveNeighbors a q) 3 = false := nat_beq_false_of_ne hne23.2
        simp [boolToNat, hb2, hb3, Nat.beq]
      | true =>
        rw [haq, lifeRule] at hq_step
        have hd23 : liveNeighbors a q = 2 ∨ liveNeighbors a q = 3 := by
          have : (liveNeighbors a q == 2 || liveNeighbors a q == 3) = true := by
            simpa [hbq_v] using hq_step.symm
          rw [Bool.or_eq_true] at this
          rcases this with h2 | h3
          · exact Or.inl (beq_iff_eq.mp h2)
          · exact Or.inr (beq_iff_eq.mp h3)
        cases hap : a p with
        | false =>
          refine ⟨?_, ?_, ?_⟩
          · intro hef
            change (Nat.beq (p2InLive ma idx) 3 || false) = true at hef
            rw [Bool.or_false, Nat.beq_eq] at hef
            have hd3 : liveNeighbors a q = 3 := by omega
            exact p2_dead_nbr_live3_isFragile1 a p q hdiff hne hap haq hd3
          · intro _
            rcases hd23 with hd2 | hd3
            · simp [boolToNat, hd2, Nat.beq]
            · have hlo : Nat.ble (p2InLive ma idx) 3 = true := Nat.ble_eq.mpr (by omega)
              have hhi : Nat.ble 3 (p2InLive ma idx + p2OutCnt idx) = true := Nat.ble_eq.mpr (by omega)
              simp [boolToNat, hd3, hlo, hhi, Nat.beq]
          · intro hnf
            rcases hd23 with hd2 | hd3
            · simp [boolToNat, hd2, Nat.beq]
            · exfalso; exact hnf (p2_dead_nbr_live3_isFragile1 a p q hdiff hne hap haq hd3)
        | true =>
          refine ⟨?_, ?_, ?_⟩
          · intro hef
            change Nat.beq (p2InLive ma idx + p2OutCnt idx) 2 = true at hef
            rw [Nat.beq_eq] at hef
            have hd2 : liveNeighbors a q = 2 := by omega
            exact p2_live_nbr_live2_isFragile1 a p q hdiff hne hap haq hd2
          · intro _
            rcases hd23 with hd2 | hd3
            · have hlo : Nat.ble (p2InLive ma idx) 2 = true := Nat.ble_eq.mpr (by omega)
              have hhi : Nat.ble 2 (p2InLive ma idx + p2OutCnt idx) = true := Nat.ble_eq.mpr (by omega)
              simp [boolToNat, hd2, hlo, hhi, Nat.beq]
            · simp [boolToNat, hd3, Nat.beq]
          · intro hnf
            rcases hd23 with hd2 | hd3
            · exfalso; exact hnf (p2_live_nbr_live2_isFragile1 a p q hdiff hne hap haq hd2)
            · simp [boolToNat, hd3, Nat.beq]
  have h0 := hnbr 0 (by simp); have h1 := hnbr 1 (by simp)
  have h2 := hnbr 2 (by simp); have h3 := hnbr 3 (by simp)
  have h5 := hnbr 5 (by simp); have h6 := hnbr 6 (by simp)
  have h7 := hnbr 7 (by simp); have h8 := hnbr 8 (by simp)
  have hsum_le1 : ∀ (f0 f1 f2 f3 f5 f6 f7 f8 r0 r1 r2 r3 r5 r6 r7 r8 c0 c1 c2 c3 c5 c6 c7 c8 o0 o1 o2 o3 o5 o6 o7 o8 : Nat),
      f0 ≤ r0 + c0 → f1 ≤ r1 + c1 → f2 ≤ r2 + c2 → f3 ≤ r3 + c3 →
      f5 ≤ r5 + c5 → f6 ≤ r6 + c6 → f7 ≤ r7 + c7 → f8 ≤ r8 + c8 →
      ((f0 : Int) - (o0 : Int)) + ((f1 : Int) - (o1 : Int)) + ((f2 : Int) - (o2 : Int)) +
      ((f3 : Int) - (o3 : Int)) + ((f5 : Int) - (o5 : Int)) + ((f6 : Int) - (o6 : Int)) +
      ((f7 : Int) - (o7 : Int)) + ((f8 : Int) - (o8 : Int)) ≤
      ((r0 + r1 + r2 + r3 + r5 + r6 + r7 + r8 : Nat) : Int) -
      ((o0 + o1 + o2 + o3 + o5 + o6 + o7 + o8 : Nat) : Int) +
      ((c0 + c1 + c2 + c3 + c5 + c6 + c7 + c8 : Nat) : Int) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
  have hsum_le0 : ∀ (f0 f1 f2 f3 f5 f6 f7 f8 r0 r1 r2 r3 r5 r6 r7 r8 o0 o1 o2 o3 o5 o6 o7 o8 : Nat),
      f0 ≤ r0 → f1 ≤ r1 → f2 ≤ r2 → f3 ≤ r3 → f5 ≤ r5 → f6 ≤ r6 → f7 ≤ r7 → f8 ≤ r8 →
      ((f0 : Int) - (o0 : Int)) + ((f1 : Int) - (o1 : Int)) + ((f2 : Int) - (o2 : Int)) +
      ((f3 : Int) - (o3 : Int)) + ((f5 : Int) - (o5 : Int)) + ((f6 : Int) - (o6 : Int)) +
      ((f7 : Int) - (o7 : Int)) + ((f8 : Int) - (o8 : Int)) ≤
      ((r0 + r1 + r2 + r3 + r5 + r6 + r7 + r8 : Nat) : Int) -
      ((o0 + o1 + o2 + o3 + o5 + o6 + o7 + o8 : Nat) : Int) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
  unfold p2PhaseTermsU p2DirNetIn p2DirFlow
  dsimp only [p2Off, p2OppIdx] at h0 h1 h2 h3 h5 h6 h7 h8 ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro hef
    simp only [Bool.or_eq_true, Nat.beq_eq] at hef
    rcases hef with (((((((hd2 | e0) | e1) | e2) | e3) | e5) | e6) | e7) | e8
    · exact p2_deg2_isFragile1 a p (by rw [← hdeg_p]; exact hd2)
    · exact h0.1 e0
    · exact h1.1 e1
    · exact h2.1 e2
    · exact h3.1 e3
    · exact h5.1 e5
    · exact h6.1 e6
    · exact h7.1 e7
    · exact h8.1 e8
  · intro hfr
    exact hsum_le1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h0.2.1 hfr) (h1.2.1 hfr) (h2.2.1 hfr) (h3.2.1 hfr)
      (h5.2.1 hfr) (h6.2.1 hfr) (h7.2.1 hfr) (h8.2.1 hfr)
  · intro hnf
    exact hsum_le0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h0.2.2 hnf) (h1.2.2 hnf) (h2.2.2 hnf) (h3.2.2 hnf)
      (h5.2.2 hnf) (h6.2.2 hnf) (h7.2.2 hnf) (h8.2.2 hnf)

section P2FragClassical
open Classical

private theorem p2_frag_pointwise_le (g : Grid) (hp2 : step (step g) = g) (p : Coord) :
    5288 * ((if g p = true then (1 : Int) else 0) + (if step g p = true then (1 : Int) else 0)) -
    5288 * ((if IsFragile1 g p then (1 : Int) else 0) + (if IsFragile1 (step g) p then (1 : Int) else 0)) ≤
      p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) -
      p2DirNetIn g p - p2DirNetIn (step g) p := by
  have hcons := p2ConsistentPair_of_p2 g hp2 p
  have hchk := p2CheckPairBoth_all (p2Mask g p) (p2Mask (step g) p)
    (p2Mask_bits g p).1 (p2Mask_bits (step g) p).1
  unfold p2CheckPairBoth at hchk
  rw [hcons] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  have hs0 := p2PhaseTermsU_sound g (step g) rfl p
  have hs1 := p2PhaseTermsU_sound (step g) g hp2 p
  have hchk_ff := hchk.1.1.1.2
  have hchk_ft := hchk.1.1.2
  have hchk_tf := hchk.1.2
  have hchk_tt := hchk.2
  have hbit0 := (p2Mask_bits g p).2.2.2.2.2.1
  have hbit1 := (p2Mask_bits (step g) p).2.2.2.2.2.1
  rw [p2ZSum_eq_U1]
  by_cases hf0 : IsFragile1 g p <;> by_cases hf1 : IsFragile1 (step g) p
  · simp only [Bool.not_true, Bool.false_and, Bool.or_self, Nat.ble_eq] at hchk_tt
    rw [hbit0, hbit1] at hchk_tt
    have d0 := hs0.2.1 hf0; have d1 := hs1.2.1 hf1
    cases h0 : g p <;> cases h1 : step g p <;> simp [hf0, hf1, h0, h1, boolToNat] at hchk_tt ⊢ <;> omega
  · have hef1 : (p2PhaseTermsU (p2Mask (step g) p) (p2Mask g p)).2.2.2 = false := by
      cases h : (p2PhaseTermsU (p2Mask (step g) p) (p2Mask g p)).2.2.2
      · rfl
      · exfalso; exact hf1 (hs1.1 h)
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, hef1,
               Bool.or_self, Nat.ble_eq] at hchk_tf
    rw [hbit0, hbit1] at hchk_tf
    have d0 := hs0.2.1 hf0; have d1 := hs1.2.2 hf1
    cases h0 : g p <;> cases h1 : step g p <;> simp [hf0, hf1, h0, h1, boolToNat] at hchk_tf ⊢ <;> omega
  · have hef0 : (p2PhaseTermsU (p2Mask g p) (p2Mask (step g) p)).2.2.2 = false := by
      cases h : (p2PhaseTermsU (p2Mask g p) (p2Mask (step g) p)).2.2.2
      · rfl
      · exfalso; exact hf0 (hs0.1 h)
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, hef0,
               Bool.or_self, Nat.ble_eq] at hchk_ft
    rw [hbit0, hbit1] at hchk_ft
    have d0 := hs0.2.2 hf0; have d1 := hs1.2.1 hf1
    cases h0 : g p <;> cases h1 : step g p <;> simp [hf0, hf1, h0, h1, boolToNat] at hchk_ft ⊢ <;> omega
  · have hef0 : (p2PhaseTermsU (p2Mask g p) (p2Mask (step g) p)).2.2.2 = false := by
      cases h : (p2PhaseTermsU (p2Mask g p) (p2Mask (step g) p)).2.2.2
      · rfl
      · exfalso; exact hf0 (hs0.1 h)
    have hef1 : (p2PhaseTermsU (p2Mask (step g) p) (p2Mask g p)).2.2.2 = false := by
      cases h : (p2PhaseTermsU (p2Mask (step g) p) (p2Mask g p)).2.2.2
      · rfl
      · exfalso; exact hf1 (hs1.1 h)
    simp only [Bool.not_false, Bool.true_and, hef0, hef1, Bool.or_self, Nat.ble_eq] at hchk_ff
    rw [hbit0, hbit1] at hchk_ff
    have d0 := hs0.2.2 hf0; have d1 := hs1.2.2 hf1
    cases h0 : g p <;> cases h1 : step g p <;> simp [hf0, hf1, h0, h1, boolToNat] at hchk_ff ⊢ <;> omega

/-- **主定理 A1（普遍周期-2 振荡器 1 步脆弱度锐下界 `φ₁^(p2)(g) ≥ ρ_avg(g)` — 零周期性假设）**：
    对 `ℤ²` 上**任意**周期-2 振荡器 `g`（`step (step g) = g`，无论有限、周期、准晶体或多晶）
    与任意正方形盒 `[-N, N]²`：
    `|G₀ ∩ B_N| + |G₁ ∩ B_N| ≤ |F₁(G₀) ∩ B_N| + |F₁(G₁) ∩ B_N| + 18 * (2*N + 1)`！ -/
theorem p2_fragile1_ge_avg_live_box (g : Grid) (hp2 : step (step g) = g) (N : Nat) :
    countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N ≤
      countInBox (IsFragile1 g) N + countInBox (IsFragile1 (step g)) N + 18 * (2 * N + 1) := by
  have hsum := p2_sumBox2D_le _ _ N (fun p _ => p2_frag_pointwise_le g hp2 p)
  rw [p2_sumBox2D_sub, p2_sumBox2D_mul_const, p2_sumBox2D_mul_const,
      p2_sumBox2D_add, p2_sumBox2D_add,
      p2_sumBox2D_ind_eq_countInBox, p2_sumBox2D_ind_eq_countInBox,
      p2_sumBox2D_ind_eq_countInBox_cl, p2_sumBox2D_ind_eq_countInBox_cl] at hsum
  have hrhs_split :
      sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) -
                         p2DirNetIn g p - p2DirNetIn (step g) p) N =
      sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) N +
      sumBox2D (fun p => -(p2DirNetIn g p)) N +
      sumBox2D (fun p => -(p2DirNetIn (step g) p)) N := by
    have heq : (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) -
                         p2DirNetIn g p - p2DirNetIn (step g) p) =
        (fun p => (p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) + -(p2DirNetIn g p)) +
                  -(p2DirNetIn (step g) p)) := by funext p; omega
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add]
  have hz1 : sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) N ≤
      21224 * ((2 * N + 1 : Nat) : Int) := by
    have heq : (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) =
        (fun p => ((p2FlowE p2Orth1 g (step g) p - p2FlowE p2Orth1 g (step g) (p.1 - 1, p.2)) +
                   (p2FlowN p2Orth1 g (step g) p - p2FlowN p2Orth1 g (step g) (p.1, p.2 - 1))) +
                  ((p2FlowNE p2Diag1 g (step g) p - p2FlowNE p2Diag1 g (step g) (p.1 - 1, p.2 - 1)) +
                   (p2FlowSE p2Diag1 g (step g) p - p2FlowSE p2Diag1 g (step g) (p.1 - 1, p.2 + 1)))) := by
      funext p
      exact p2ZSum_eq_diffs p2Orth1 p2Diag1
        (fun c hc => (p2Orth1_props c hc).1) (fun c hc => (p2Diag1_props c hc).1) g (step g) p
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add, p2_sumBox2D_add]
    have hE := p2_sumBox2D_diff_x_upper (p2FlowE p2Orth1 g (step g)) 2888 N
      (fun p => (p2Orth1_props _ (p2OrthCode_lt _ _ _ _ _ _ _)).2.2)
    have hN := p2_sumBox2D_diff_y_upper (p2FlowN p2Orth1 g (step g)) 2888 N
      (fun p => (p2Orth1_props _ (p2OrthCode_lt _ _ _ _ _ _ _)).2.2)
    have hNE := p2_sumBox2D_diff_pp_upper (p2FlowNE p2Diag1 g (step g)) 1209 N
      (fun p => (p2Diag1_props _ (p2DiagCode_lt _ _ _ _ _)).2.2)
    have hSE := p2_sumBox2D_diff_pm_upper (p2FlowSE p2Diag1 g (step g)) 1209 N
      (fun p => (p2Diag1_props _ (p2DiagCode_lt _ _ _ _ _)).2.2)
    omega
  have hdir_le : ∀ a : Grid, sumBox2D (fun p => -(p2DirNetIn a p)) N ≤ 36048 * ((2 * N + 1 : Nat) : Int) := by
    intro a
    have heq : (fun p => -(p2DirNetIn a p)) =
        (fun p => ((p2DirPhiE a p - p2DirPhiE a (p.1 - 1, p.2)) +
                   (p2DirPhiN a p - p2DirPhiN a (p.1, p.2 - 1))) +
                  ((p2DirPhiNE a p - p2DirPhiNE a (p.1 - 1, p.2 - 1)) +
                   (p2DirPhiSE a p - p2DirPhiSE a (p.1 - 1, p.2 + 1)))) := by
      funext p; exact p2DirNetIn_neg_eq_diffs a p
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add, p2_sumBox2D_add]
    have hE := p2_sumBox2D_diff_x_upper (p2DirPhiE a) 3004 N (fun p => (p2DirPhi_bounds a p).1)
    have hN := p2_sumBox2D_diff_y_upper (p2DirPhiN a) 3004 N (fun p => (p2DirPhi_bounds a p).2.1)
    have hNE := p2_sumBox2D_diff_pp_upper (p2DirPhiNE a) 3004 N (fun p => (p2DirPhi_bounds a p).2.2.1)
    have hSE := p2_sumBox2D_diff_pm_upper (p2DirPhiSE a) 3004 N (fun p => (p2DirPhi_bounds a p).2.2.2)
    omega
  have hd0 := hdir_le g
  have hd1 := hdir_le (step g)
  rw [hrhs_split] at hsum
  omega

/-- **主定理 A2（任意有限支撑周期-2 振荡器零边界误差精确脆弱度定理 `|F₁(G₀)| + |F₁(G₁)| ≥ |G₀| + |G₁|`）**：
    对任意支撑于 `[-R, R]²` 内的有限周期-2 振荡器 `g`（`step (step g) = g`）与任意 `N ≥ R + 4`，
    所有双向边流与定向流在 `[-N, N]²` 边界处严格为零，从而有**零边界误差**精确不等式：
    `|G₀ ∩ B_N| + |G₁ ∩ B_N| ≤ |F₁(G₀) ∩ B_N| + |F₁(G₁) ∩ B_N|`！ -/
theorem p2_finite_fragile1_ge_avg_live (g : Grid) (hp2 : step (step g) = g)
    (R N : Nat) (hsupp : ∀ p : Coord, ¬ InBox R p → g p = false) (hN : N ≥ R + 4) :
    countInBox (fun p => g p = true) N + countInBox (fun p => step g p = true) N ≤
      countInBox (IsFragile1 g) N + countInBox (IsFragile1 (step g)) N := by
  have hsupp1 : ∀ p : Coord, ¬ InBox (R + 1) p → step g p = false := by
    intro ⟨px, py⟩ hout
    apply step_uniform_neighborhood g (px, py) false
    intro dx dy hx1 hx2 hy1 hy2
    apply hsupp
    simp only [InBox, coordAdd] at hout ⊢; omega
  have hmask0 : ∀ a : Grid, (∀ p, ¬ InBox (R + 1) p → a p = false) →
      ∀ x y : Int, (x ≥ (R : Int) + 3 ∨ x ≤ -((R : Int) + 3) ∨ y ≥ (R : Int) + 3 ∨ y ≤ -((R : Int) + 3)) →
      p2Mask a (x, y) = 0 := by
    intro a ha x y hout
    have hnb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → a (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy h1 h2 h3 h4; apply ha; simp only [InBox, coordAdd]; omega
    unfold p2Mask
    rw [hnb (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hnb 0 (-1) (by omega) (by omega) (by omega) (by omega),
        hnb 1 (-1) (by omega) (by omega) (by omega) (by omega),
        hnb (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hnb 0 0 (by omega) (by omega) (by omega) (by omega),
        hnb 1 0 (by omega) (by omega) (by omega) (by omega),
        hnb (-1) 1 (by omega) (by omega) (by omega) (by omega),
        hnb 0 1 (by omega) (by omega) (by omega) (by omega),
        hnb 1 1 (by omega) (by omega) (by omega) (by omega)]
    rfl
  have hsupp0' : ∀ p : Coord, ¬ InBox (R + 1) p → g p = false := fun p hp =>
    hsupp p (fun h => hp (by simp only [InBox] at h ⊢; omega))
  have hm0_0 := hmask0 g hsupp0'
  have hm1_0 := hmask0 (step g) hsupp1
  have hz_zero : sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) N = 0 := by
    have heq : (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) =
        (fun p => ((p2FlowE p2Orth1 g (step g) p - p2FlowE p2Orth1 g (step g) (p.1 - 1, p.2)) +
                   (p2FlowN p2Orth1 g (step g) p - p2FlowN p2Orth1 g (step g) (p.1, p.2 - 1))) +
                  ((p2FlowNE p2Diag1 g (step g) p - p2FlowNE p2Diag1 g (step g) (p.1 - 1, p.2 - 1)) +
                   (p2FlowSE p2Diag1 g (step g) p - p2FlowSE p2Diag1 g (step g) (p.1 - 1, p.2 + 1)))) := by
      funext p
      exact p2ZSum_eq_diffs p2Orth1 p2Diag1
        (fun c hc => (p2Orth1_props c hc).1) (fun c hc => (p2Diag1_props c hc).1) g (step g) p
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add, p2_sumBox2D_add,
        p2_sumBox2D_diff_x, p2_sumBox2D_diff_y, p2_sumBox2D_diff_pp, p2_sumBox2D_diff_pm]
    have hE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1) → p2FlowE p2Orth1 g (step g) (x, y) = 0 := by
      intro x y hx; unfold p2FlowE
      rw [hm0_0 x y (by omega), hm1_0 x y (by omega)]; exact p2Orth1_zero
    have hN0 : ∀ x y : Int, (y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) → p2FlowN p2Orth1 g (step g) (x, y) = 0 := by
      intro x y hy; unfold p2FlowN
      rw [hm0_0 x y (by omega), hm1_0 x y (by omega)]; exact p2Orth1_zero
    have hNE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) →
        p2FlowNE p2Diag1 g (step g) (x, y) = 0 := by
      intro x y hxy; unfold p2FlowNE
      rw [hm0_0 x y (by omega), hm1_0 x y (by omega)]; exact p2Diag1_zero
    have hSE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) + 1 ∨ y ≤ -(N : Int)) →
        p2FlowSE p2Diag1 g (step g) (x, y) = 0 := by
      intro x y hxy; unfold p2FlowSE
      rw [hm0_0 x y (by omega), hm1_0 x y (by omega)]; exact p2Diag1_zero
    rw [p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hE0 _ y (Or.inl (by omega)), hE0 _ y (Or.inr (by omega))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hN0 x _ (Or.inl (by omega)), hN0 x _ (Or.inr (by omega))]; rfl),
        p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hNE0 _ y (Or.inl (by omega)), hNE0 _ y (Or.inr (Or.inl (by omega)))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hNE0 _ _ (Or.inr (Or.inr (Or.inl (by omega)))), hNE0 _ _ (Or.inr (Or.inr (Or.inr (by omega))))]; rfl),
        p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hSE0 _ y (Or.inl (by omega)), hSE0 _ y (Or.inr (Or.inl (by omega)))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hSE0 _ _ (Or.inr (Or.inr (Or.inr (by omega)))), hSE0 _ _ (Or.inr (Or.inr (Or.inl (by omega))))]; rfl)]
    omega
  have hdir_zero : ∀ a : Grid, (∀ p, ¬ InBox (R + 1) p → a p = false) →
      sumBox2D (fun p => -(p2DirNetIn a p)) N = 0 := by
    intro a ha
    have hma := hmask0 a ha
    have hdf0 : ∀ x y : Int, (x ≥ (R : Int) + 3 ∨ x ≤ -((R : Int) + 3) ∨ y ≥ (R : Int) + 3 ∨ y ≤ -((R : Int) + 3)) →
        ∀ idx, p2DirFlow a (x, y) idx = 0 := by
      intro x y hout idx; unfold p2DirFlow p2DirFlowU; rw [hma x y hout]; rfl
    have heq : (fun p => -(p2DirNetIn a p)) =
        (fun p => ((p2DirPhiE a p - p2DirPhiE a (p.1 - 1, p.2)) +
                   (p2DirPhiN a p - p2DirPhiN a (p.1, p.2 - 1))) +
                  ((p2DirPhiNE a p - p2DirPhiNE a (p.1 - 1, p.2 - 1)) +
                   (p2DirPhiSE a p - p2DirPhiSE a (p.1 - 1, p.2 + 1)))) := by
      funext p; exact p2DirNetIn_neg_eq_diffs a p
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add, p2_sumBox2D_add,
        p2_sumBox2D_diff_x, p2_sumBox2D_diff_y, p2_sumBox2D_diff_pp, p2_sumBox2D_diff_pm]
    have hE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1) → p2DirPhiE a (x, y) = 0 := by
      intro x y hx; unfold p2DirPhiE; rw [hdf0 x y (by omega), hdf0 (x + 1) y (by omega)]; rfl
    have hN0 : ∀ x y : Int, (y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) → p2DirPhiN a (x, y) = 0 := by
      intro x y hy; unfold p2DirPhiN; rw [hdf0 x y (by omega), hdf0 x (y + 1) (by omega)]; rfl
    have hNE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) →
        p2DirPhiNE a (x, y) = 0 := by
      intro x y hxy; unfold p2DirPhiNE; rw [hdf0 x y (by omega), hdf0 (x + 1) (y + 1) (by omega)]; rfl
    have hSE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1 ∨ y ≥ (N : Int) + 1 ∨ y ≤ -(N : Int)) →
        p2DirPhiSE a (x, y) = 0 := by
      intro x y hxy; unfold p2DirPhiSE; rw [hdf0 x y (by omega), hdf0 (x + 1) (y - 1) (by omega)]; rfl
    rw [p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hE0 _ y (Or.inl (by omega)), hE0 _ y (Or.inr (by omega))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hN0 x _ (Or.inl (by omega)), hN0 x _ (Or.inr (by omega))]; rfl),
        p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hNE0 _ y (Or.inl (by omega)), hNE0 _ y (Or.inr (Or.inl (by omega)))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hNE0 _ _ (Or.inr (Or.inr (Or.inl (by omega)))), hNE0 _ _ (Or.inr (Or.inr (Or.inr (by omega))))]; rfl),
        p2_sumRange_zero _ _ _ (fun y _ _ => by rw [hSE0 _ y (Or.inl (by omega)), hSE0 _ y (Or.inr (Or.inl (by omega)))]; rfl),
        p2_sumRange_zero _ _ _ (fun x _ _ => by rw [hSE0 _ _ (Or.inr (Or.inr (Or.inr (by omega)))), hSE0 _ _ (Or.inr (Or.inr (Or.inl (by omega))))]; rfl)]
    omega
  have hsum := p2_sumBox2D_le _ _ N (fun p _ => p2_frag_pointwise_le g hp2 p)
  rw [p2_sumBox2D_sub, p2_sumBox2D_mul_const, p2_sumBox2D_mul_const,
      p2_sumBox2D_add, p2_sumBox2D_add,
      p2_sumBox2D_ind_eq_countInBox, p2_sumBox2D_ind_eq_countInBox,
      p2_sumBox2D_ind_eq_countInBox_cl, p2_sumBox2D_ind_eq_countInBox_cl] at hsum
  have hrhs_split :
      sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) -
                         p2DirNetIn g p - p2DirNetIn (step g) p) N =
      sumBox2D (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p)) N +
      sumBox2D (fun p => -(p2DirNetIn g p)) N +
      sumBox2D (fun p => -(p2DirNetIn (step g) p)) N := by
    have heq : (fun p => p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) -
                         p2DirNetIn g p - p2DirNetIn (step g) p) =
        (fun p => (p2ZSum p2Orth1 p2Diag1 (p2Mask g p) (p2Mask (step g) p) + -(p2DirNetIn g p)) +
                  -(p2DirNetIn (step g) p)) := by funext p; omega
    rw [heq, p2_sumBox2D_add, p2_sumBox2D_add]
  rw [hrhs_split, hz_zero, hdir_zero g hsupp0', hdir_zero (step g) hsupp1] at hsum
  omega

end P2FragClassical

end IceNineLife
