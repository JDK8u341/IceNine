/-
  IceNineLife/PolycrystallineDefectEnergy.lean

  标准康威生命游戏（B3/S23）中无任何周期性假设的多晶静物缺陷能量不等式与
  4-权分母-2 普遍 2 步脆弱度锐下界定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  本模块不作任何空间周期性或有限支撑前置假设（除专门的零边界误差有限静物版本外），
  直接面向核心问题 4（多晶晶界缺陷密度与密度惩罚）与核心问题 5（2 步自修复脆弱度障碍），
  对 `ℤ²` 上**任意**静物（有限静物、周期晶体、准晶体、多晶泡沫、非周期静物）统一证明：

  1. **定量 Elkies 3×3 晶界缺陷能量不等式 `ρ(S) ≤ 1/2 - (1/10) · ρ(D_GB^(3×3)(S))`（绝对锐利！）**：
     - 精确刻画 259 个合法 `3×3` 静物掩码的严格二分：144 个紧致 Elkies 掩码 `E_SL^(3×3)` 与
       115 个严格晶界/位错/缺陷掩码 `D_GB^(3×3)`；
     - 仅用 **10 个非零 2×3 条带边流权**（最大绝对值 5，仅水平+垂直裂项、零对角边流！），证明：
       - `stillLife_defect_energy_3x3_box`：对任意静物 `g` 与任意 `N`，
         `10 * |S ∩ B_N| + |D_GB^(3×3)(S) ∩ B_N| ≤ 5 * (2*N + 1)² + 10 * (2*N + 1)`；
       - `stillLife_defect_energy_no_density_gt`：若静物的 `3×3` 晶界缺陷具有正下密度 `≥ d_num / d_den`，
         则其活细胞下密度绝不可能严格超过 `1/2 - (1/10) * (d_num / d_den)`；
       - `pitch3BlocksGrid_stillLife` 与 `pitch3BlocksGrid_sharp_defect_energy`：
         Pitch-3 方块晶格（`ρ = 4/9`, `ρ(D_GB) = 5/9`）在每个 `3×3` 晶胞精确取等
         `10 * 4 + 5 = 45 = 5 * 9`，证明常数 `1/10` 在全类静物上绝对最优（sharp）！

  2. **里程碑 4-权分母-2 普遍 2 步脆弱度锐下界 `φ₂(S) ≥ 1 · ρ(S)`（零周期性、零 SAT 信任！）**：
     - 全证明仅需 **4 个非零权重，且全部等于 `+1/2`**（分母 `D = 2`）：
       - 1 个定向流权：`w(Dead_F2 → Live, 正交) = +1/2`；
       - 3 个反对称 `2×3` 条带边流权：`key ∈ {25, 27, 29}` 各 `+1/2`；
     - 死中心纯由 `3×3` 掩码（259 个）瞬间核验；活中心经 `D₄` 等变归约至仅 **16 个规范活 `3×3` 掩码**，
       通过 8 阶段内 `3×3` 精确静物剪枝（全空间共 35,738 个叶节点）在纯 Lean 4 内核完整认证；
     - `stillLife_fragile2_ge_live_box`：对任意静物 `g` 与任意 `N`，
       `|S ∩ B_N| ≤ |F₂(S) ∩ B_N| + 4 * (2*N + 1)`；
     - `stillLife_finite_fragile2_ge_live`：对任意支撑于 `[-R, R]²` 的有限静物与 `N ≥ R + 3`，
       **零边界误差**精确不等式 `|F₂(S) ∩ B_N| ≥ |S ∩ B_N|`！
     - `hzGrid_sharp_fragile2` 与 `hbrickGrid_sharp_fragile2`：
       水平斑马纹 `HZ`（100% 活格 2 步脆弱、0% 死格脆弱）与水平砖墙 `HBrick`（0% 活格脆弱、100% 死格脆弱）
       均精确取等 `φ₂ = ρ = 1/2`，证明常数 `1` 在全类静物上绝对最优（sharp）！
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Density
import IceNineLife.SelfHealingObstructions
import IceNineLife.StillLifeDischarging
import IceNineLife.PolycrystallineDefectEnergyCert
import IceNineLife.PolycrystallineDefectEnergyCheckA
import IceNineLife.PolycrystallineDefectEnergyCheckB
import IceNineLife.PolycrystallineDefectEnergyCheckC
import IceNineLife.PolycrystallineDefectEnergyCheckD

namespace IceNineLife

/-! ### 第一部分：轻量级 2D 盒裂项引理（仅水平/垂直方向）与 `2×3` 条带提取 -/

private theorem pde_sumRange_add (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i + g i) = sumRange a m f + sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem pde_sumRange_sub (a : Int) (m : Nat) (f g : Int → Int) :
    sumRange a m (fun i => f i - g i) = sumRange a m f - sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem pde_sumRange_const (a : Int) (m : Nat) (c : Int) :
    sumRange a m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem pde_sumRange_congr (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = g i) :
    sumRange a m f = sumRange a m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (a + (k : Int)) (by omega) (by omega)]

private theorem pde_sumRange_le (a : Int) (m : Nat) (f g : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i ≤ g i) :
    sumRange a m f ≤ sumRange a m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i h1 h2 => h i h1 (by omega))
    have h2 := h (a + (k : Int)) (by omega) (by omega)
    omega

private theorem pde_sumRange_zero (a : Int) (m : Nat) (f : Int → Int)
    (h : ∀ i : Int, a ≤ i → i < a + (m : Int) → f i = 0) :
    sumRange a m f = 0 := by
  have heq := pde_sumRange_congr a m f (fun _ => 0) h
  rw [heq, pde_sumRange_const]; omega

private theorem pde_sumRange_telescope_left (a : Int) (m : Nat) (h : Int → Int) :
    sumRange a m (fun i => h i - h (i - 1)) = h (a + (m : Int) - 1) - h (a - 1) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : a + ((k + 1 : Nat) : Int) - 1 = a + (k : Int) := by omega
    rw [h1]; omega

private theorem pde_sumRange_swap (ax ay : Int) (mx my : Nat) (f : Int → Int → Int) :
    sumRange ax mx (fun x => sumRange ay my (fun y => f x y)) =
    sumRange ay my (fun y => sumRange ax mx (fun x => f x y)) := by
  induction mx with
  | zero =>
    simp only [sumRange]
    exact (pde_sumRange_zero ay my _ (fun _ _ _ => rfl)).symm
  | succ kx ih =>
    simp only [sumRange, ih]
    rw [← pde_sumRange_add]

private theorem pde_sumBox2D_add (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p + g p) N = sumBox2D f N + sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) + g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) +
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact pde_sumRange_add _ _ _ _
  rw [h, pde_sumRange_add]

private theorem pde_sumBox2D_sub (f g : Coord → Int) (N : Nat) :
    sumBox2D (fun p => f p - g p) N = sumBox2D f N - sumBox2D g N := by
  unfold sumBox2D
  have h : (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y) - g (x, y))) =
      (fun x => sumRange (-(N : Int)) (2 * N + 1) (fun y => f (x, y)) -
                sumRange (-(N : Int)) (2 * N + 1) (fun y => g (x, y))) := by
    funext x; exact pde_sumRange_sub _ _ _ _
  rw [h, pde_sumRange_sub]

private theorem pde_sumBox2D_const (c : Int) (N : Nat) :
    sumBox2D (fun _ => c) N = ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * c) := by
  unfold sumBox2D
  have h : (fun _ : Int => sumRange (-(N : Int)) (2 * N + 1) (fun _ => c)) =
      (fun _ : Int => ((2 * N + 1 : Nat) : Int) * c) := by
    funext _; exact pde_sumRange_const _ _ _
  rw [h, pde_sumRange_const]

private theorem pde_sumBox2D_le (f g : Coord → Int) (N : Nat)
    (h : ∀ p : Coord, InBox N p → f p ≤ g p) :
    sumBox2D f N ≤ sumBox2D g N := by
  unfold sumBox2D
  apply pde_sumRange_le; intro x hx1 hx2
  apply pde_sumRange_le; intro y hy1 hy2
  exact h (x, y) ⟨by omega, by omega, by omega, by omega⟩

private theorem pde_sumBox2D_mul_const (c : Int) (f : Coord → Int) (N : Nat) :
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

private theorem pde_sumBox2D_diff_x (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) := by
  unfold sumBox2D; rw [pde_sumRange_swap]
  apply pde_sumRange_congr; intro y _ _
  rw [pde_sumRange_telescope_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

private theorem pde_sumBox2D_diff_y (φ : Coord → Int) (N : Nat) :
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N =
    sumRange (-(N : Int)) (2 * N + 1) (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) := by
  unfold sumBox2D
  apply pde_sumRange_congr; intro x _ _
  rw [pde_sumRange_telescope_left]
  have hN : -(N : Int) + ((2 * N + 1 : Nat) : Int) - 1 = (N : Int) := by omega
  rw [hN]

private theorem pde_sumBox2D_diff_x_bounds (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(2 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N ∧
    sumBox2D (fun p => φ p - φ (p.1 - 1, p.2)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [pde_sumBox2D_diff_x]
  constructor
  · have h := pde_sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
      (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y))
      (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
    rw [pde_sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega
  · have h := pde_sumRange_le (-(N : Int)) (2 * N + 1)
      (fun y => φ ((N : Int), y) - φ (-(N : Int) - 1, y)) (fun _ => 2 * B)
      (fun y _ _ => by have h1 := hb ((N : Int), y); have h2 := hb (-(N : Int) - 1, y); omega)
    rw [pde_sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
    omega

private theorem pde_sumBox2D_diff_y_bounds (φ : Coord → Int) (B : Int) (N : Nat)
    (hb : ∀ p, -B ≤ φ p ∧ φ p ≤ B) :
    -(2 * B * ((2 * N + 1 : Nat) : Int)) ≤ sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N ∧
    sumBox2D (fun p => φ p - φ (p.1, p.2 - 1)) N ≤ 2 * B * ((2 * N + 1 : Nat) : Int) := by
  rw [pde_sumBox2D_diff_y]
  constructor
  · have h := pde_sumRange_le (-(N : Int)) (2 * N + 1) (fun _ => -(2 * B))
      (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1))
      (fun x _ _ => by have h1 := hb (x, (N : Int)); have h2 := hb (x, -(N : Int) - 1); omega)
    rw [pde_sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * -(2 * B) = -(2 * B * ((2 * N + 1 : Nat) : Int)) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega
  · have h := pde_sumRange_le (-(N : Int)) (2 * N + 1)
      (fun x => φ (x, (N : Int)) - φ (x, -(N : Int) - 1)) (fun _ => 2 * B)
      (fun x _ _ => by have h1 := hb (x, (N : Int)); have h2 := hb (x, -(N : Int) - 1); omega)
    rw [pde_sumRange_const] at h
    have heq : ((2 * N + 1 : Nat) : Int) * (2 * B) = 2 * B * ((2 * N + 1 : Nat) : Int) := Int.mul_comm _ _
    omega

section PDECountBridge
open Classical

private theorem pde_countList_append (P : Coord → Prop) (A B : List Coord) :
    countList P (A ++ B) = countList P A + countList P B := by
  induction A with
  | nil => simp [countList]
  | cons a as ih => simp only [List.cons_append, countList, ih]; omega

private theorem pde_countList_map_range (P : Coord → Prop) (a : Int) (f : Int → Coord) (m : Nat) :
    (countList P ((List.range m).map (fun i : Nat => f (a + (i : Int)))) : Int) =
    sumRange a m (fun z => if P (f z) then (1 : Int) else 0) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, pde_countList_append]
    simp only [countList, Nat.add_zero, sumRange, Int.natCast_add, ih]
    by_cases h : P (f (a + (k : Int))) <;> simp [h]

private theorem pde_sumBox2D_ind_eq_countInBox_cl (P : Coord → Prop) (N : Nat) :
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
        simp only [List.foldl_cons, List.flatMap_cons, pde_countList_append, Int.natCast_add]
        rw [ih, pde_countList_map_range P (-(N : Int)) (fun y => (x, y)) m]; omega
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

end PDECountBridge

private theorem pde_sumBox2D_ind_eq_countInBox (P : Coord → Prop) [DecidablePred P] (N : Nat) :
    sumBox2D (fun p => if P p then (1 : Int) else 0) N = (countInBox P N : Int) := by
  rw [← pde_sumBox2D_ind_eq_countInBox_cl P N]
  congr 1; funext p; by_cases h : P p <;> simp [h]

/-! ### 通用 `2×3` 条带提取（无需反对称性即自动沿 `x`/`y` 精确裂项！） -/

private def pdeBit (n i : Nat) : Nat := (n >>> i) &&& 1

private theorem pdeBit_mask3x3 (g : Grid) (p : Coord) :
    mask3x3 g p < 512 ∧
    pdeBit (mask3x3 g p) 0 = boolToNat (g (coordAdd p (-1, -1))) ∧
    pdeBit (mask3x3 g p) 1 = boolToNat (g (coordAdd p ( 0, -1))) ∧
    pdeBit (mask3x3 g p) 2 = boolToNat (g (coordAdd p ( 1, -1))) ∧
    pdeBit (mask3x3 g p) 3 = boolToNat (g (coordAdd p (-1,  0))) ∧
    pdeBit (mask3x3 g p) 4 = boolToNat (g p) ∧
    pdeBit (mask3x3 g p) 5 = boolToNat (g (coordAdd p ( 1,  0))) ∧
    pdeBit (mask3x3 g p) 6 = boolToNat (g (coordAdd p (-1,  1))) ∧
    pdeBit (mask3x3 g p) 7 = boolToNat (g (coordAdd p ( 0,  1))) ∧
    pdeBit (mask3x3 g p) 8 = boolToNat (g (coordAdd p ( 1,  1))) := by
  have h00 : coordAdd p (0, 0) = p := coordAdd_zero p
  unfold mask3x3 pdeBit boolToNat
  rw [h00]
  generalize g (coordAdd p (-1, -1)) = b0
  generalize g (coordAdd p ( 0, -1)) = b1
  generalize g (coordAdd p ( 1, -1)) = b2
  generalize g (coordAdd p (-1,  0)) = b3
  generalize g p = b4
  generalize g (coordAdd p ( 1,  0)) = b5
  generalize g (coordAdd p (-1,  1)) = b6
  generalize g (coordAdd p ( 0,  1)) = b7
  generalize g (coordAdd p ( 1,  1)) = b8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide

/-- 从 `3×3` 掩码 `m` 提取左/右/上/下四个 6-比特 `2×3` 条带。 -/
private def stripL (m : Nat) : Nat :=
  pdeBit m 0 ||| (pdeBit m 1 <<< 1) ||| (pdeBit m 3 <<< 2) |||
  (pdeBit m 4 <<< 3) ||| (pdeBit m 6 <<< 4) ||| (pdeBit m 7 <<< 5)

private def stripR (m : Nat) : Nat :=
  pdeBit m 1 ||| (pdeBit m 2 <<< 1) ||| (pdeBit m 4 <<< 2) |||
  (pdeBit m 5 <<< 3) ||| (pdeBit m 7 <<< 4) ||| (pdeBit m 8 <<< 5)

private def stripT (m : Nat) : Nat :=
  pdeBit m 0 ||| (pdeBit m 3 <<< 1) ||| (pdeBit m 1 <<< 2) |||
  (pdeBit m 4 <<< 3) ||| (pdeBit m 2 <<< 4) ||| (pdeBit m 5 <<< 5)

private def stripB (m : Nat) : Nat :=
  pdeBit m 3 ||| (pdeBit m 6 <<< 1) ||| (pdeBit m 4 <<< 2) |||
  (pdeBit m 7 <<< 3) ||| (pdeBit m 5 <<< 4) ||| (pdeBit m 8 <<< 5)

private theorem stripL_eq_stripR_left (g : Grid) (p : Coord) :
    stripL (mask3x3 g p) = stripR (mask3x3 g (p.1 - 1, p.2)) := by
  rcases p with ⟨px, py⟩
  have h1 := pdeBit_mask3x3 g (px, py)
  have h2 := pdeBit_mask3x3 g (px - 1, py)
  unfold stripL stripR
  rw [h1.2.1, h1.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
      h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2]
  have c0 : coordAdd (px, py) (-1, -1) = coordAdd (px - 1, py) (0, -1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c1 : coordAdd (px, py) ( 0, -1) = coordAdd (px - 1, py) (1, -1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c2 : coordAdd (px, py) (-1,  0) = (px - 1, py)                  := by unfold coordAdd; apply Prod.ext <;> omega
  have c4 : coordAdd (px, py) (-1,  1) = coordAdd (px - 1, py) (0,  1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c5 : coordAdd (px, py) ( 0,  1) = coordAdd (px - 1, py) (1,  1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c3 : (px, py)                   = coordAdd (px - 1, py) (1,  0) := by unfold coordAdd; apply Prod.ext <;> omega
  rw [c0, c1, c2, c4, c5, c3]

private theorem stripT_eq_stripB_down (g : Grid) (p : Coord) :
    stripT (mask3x3 g p) = stripB (mask3x3 g (p.1, p.2 - 1)) := by
  rcases p with ⟨px, py⟩
  have h1 := pdeBit_mask3x3 g (px, py)
  have h2 := pdeBit_mask3x3 g (px, py - 1)
  unfold stripT stripB
  rw [h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
      h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2]
  have c0 : coordAdd (px, py) (-1, -1) = coordAdd (px, py - 1) (-1, 0) := by unfold coordAdd; apply Prod.ext <;> omega
  have c1 : coordAdd (px, py) (-1,  0) = coordAdd (px, py - 1) (-1, 1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c2 : coordAdd (px, py) ( 0, -1) = (px, py - 1)                  := by unfold coordAdd; apply Prod.ext <;> omega
  have c4 : coordAdd (px, py) ( 1, -1) = coordAdd (px, py - 1) ( 1, 0) := by unfold coordAdd; apply Prod.ext <;> omega
  have c5 : coordAdd (px, py) ( 1,  0) = coordAdd (px, py - 1) ( 1, 1) := by unfold coordAdd; apply Prod.ext <;> omega
  have c3 : (px, py)                   = coordAdd (px, py - 1) ( 0, 1) := by unfold coordAdd; apply Prod.ext <;> omega
  rw [c0, c1, c2, c4, c5, c3]

/-- 2×3 6-比特条带的水平镜像（左右交换）与垂直镜像（上下交换）。 -/
private def flipX2x3 (s : Nat) : Nat :=
  (pdeBit s 1) ||| (pdeBit s 0 <<< 1) |||
  (pdeBit s 3 <<< 2) ||| (pdeBit s 2 <<< 3) |||
  (pdeBit s 5 <<< 4) ||| (pdeBit s 4 <<< 5)

private def flipY2x3 (s : Nat) : Nat :=
  (pdeBit s 4) ||| (pdeBit s 5 <<< 1) |||
  (pdeBit s 2 <<< 2) ||| (pdeBit s 3 <<< 3) |||
  (pdeBit s 0 <<< 4) ||| (pdeBit s 1 <<< 5)

private def stripCanonKey (s : Nat) : Nat × Int :=
  let kp := min s (flipY2x3 s)
  let sf := flipX2x3 s
  let kn := min sf (flipY2x3 sf)
  if kp < kn then (kp, 1)
  else if kn < kp then (kn, -1)
  else (0, 0)

/-- 深度仅 `k` 的二分全称检验器（512 项仅需深度 9，杜绝默认递归深度上限）。 -/
private def pdeAllPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => pdeAllPow2 k lo f && pdeAllPow2 k (lo + 2 ^ k) f

private theorem pdeAllPow2_true : ∀ (k lo : Nat) (f : Nat → Bool),
    pdeAllPow2 k lo f = true → ∀ m, lo ≤ m → m < lo + 2 ^ k → f m = true
  | 0, lo, f, h, m, hlo, hhi => by
    have : m = lo := by omega
    subst this; exact h
  | k + 1, lo, f, h, m, hlo, hhi => by
    simp only [pdeAllPow2, Bool.and_eq_true] at h
    by_cases hlt : m < lo + 2 ^ k
    · exact pdeAllPow2_true k lo f h.1 m hlo hlt
    · exact pdeAllPow2_true k (lo + 2 ^ k) f h.2 m (by omega) (by rw [Nat.pow_succ] at hhi; omega)

/-! ### 第二部分：定量 Elkies 3×3 晶界缺陷能量不等式 `ρ(S) ≤ 1/2 - (1/10)·ρ(D_GB^(3×3)(S))` -/

/-- 精确 144 个紧致 Elkies `3×3` 静物掩码列表 `E_SL^(3×3)`（其余 115 个合法静物掩码均为严格缺陷/晶界掩码 `D_GB^(3×3)`）。 -/
def elkiesTight3x3Masks : List Nat :=
  [23, 26, 27, 29, 30, 50, 51, 53, 54, 56, 57, 58, 60, 78, 79, 83, 85, 89, 90,
   99, 102, 103, 105, 106, 107, 108, 109, 110, 113, 114, 120, 135, 141, 142, 143,
   146, 147, 149, 150, 152, 153, 154, 156, 163, 165, 167, 169, 172, 173, 176, 177,
   178, 180, 184, 198, 199, 204, 205, 206, 209, 210, 216, 225, 226, 227, 228, 229,
   230, 231, 233, 236, 237, 240, 267, 270, 271, 277, 278, 282, 284, 291, 295, 297,
   298, 299, 300, 301, 302, 306, 308, 312, 330, 331, 334, 335, 337, 338, 340, 344,
   354, 355, 358, 359, 361, 362, 363, 364, 365, 366, 368, 387, 391, 393, 394, 395,
   396, 397, 398, 399, 402, 404, 408, 417, 419, 421, 425, 428, 429, 432, 450, 451,
   454, 455, 457, 458, 460, 461, 462, 464, 481, 482, 483, 484, 485]

/-- 格点 `p` 在格局 `g` 中是否为 `3×3` Elkies 晶界/缺陷格点（即 `mask3x3 g p ∉ E_SL^(3×3)`）。 -/
def isElkiesGBDefect3x3 (g : Grid) (p : Coord) : Bool :=
  !(elkiesTight3x3Masks.contains (mask3x3 g p))

/-- 仅 10 个非零权（全部属于 `{-2, -5}`）的 `2×3` 条带势能函数（分母 `20`）。 -/
private def defectStripWeight (k : Nat) : Int :=
  match k with
  | 1  | 17 => -2
  | 4  | 5  | 6  | 7  | 21 | 22 | 23 | 29 => -5
  | _  => 0

private def defectStripVal (s : Nat) : Int :=
  let (k, sg) := stripCanonKey s
  sg * defectStripWeight k

private theorem defectStripVal_bound (s : Nat) :
    -5 ≤ defectStripVal s ∧ defectStripVal s ≤ 5 := by
  unfold defectStripVal stripCanonKey defectStripWeight
  dsimp only
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega

private def defectFlowMask (m : Nat) : Int :=
  defectStripVal (stripR m) - defectStripVal (stripL m) +
  defectStripVal (stripB m) - defectStripVal (stripT m)

/-- 纯内核穷举验证：全部 259 个合法 `3×3` 静物掩码均满足
    `20 * I[center=1] + 2 * I[m ∉ E_SL] + defectFlowMask m ≤ 10`！ -/
private theorem checkDefectEnergy_all :
    pdeAllPow2 9 0 (fun m =>
      let c : Int := if pdeBit m 4 == 1 then 1 else 0
      let dgb : Int := if elkiesTight3x3Masks.contains m then 0 else 1
      !valid3x3 m || decide (20 * c + 2 * dgb + defectFlowMask m ≤ 10)) = true := rfl

private theorem defectEnergy_local_mask (m : Nat) (hlt : m < 512) (hv : valid3x3 m = true) :
    20 * (if pdeBit m 4 == 1 then (1 : Int) else 0) +
    2 * (if elkiesTight3x3Masks.contains m then (0 : Int) else 1) +
    defectFlowMask m ≤ 10 := by
  have hall := pdeAllPow2_true 9 0 _ checkDefectEnergy_all m (Nat.zero_le _) hlt
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  exact hall

/-- **主定理 1A（定量 Elkies 3×3 晶界缺陷能量不等式 — 零周期性假设！）**：
    对 `ℤ²` 上**任意**静物 `g`（`step g = g`，无论有限、周期、准晶体或多晶泡沫）与任意盒 `[-N, N]²`：
    `10 * |S ∩ B_N| + |D_GB^(3×3)(S) ∩ B_N| ≤ 5 * (2*N + 1)² + 10 * (2*N + 1)`，
    即渐近密度恒满足 **`ρ(S) ≤ 1/2 - (1/10) · ρ(D_GB^(3×3)(S))`**！ -/
theorem stillLife_defect_energy_3x3_box (g : Grid) (hstill : step g = g) (N : Nat) :
    10 * countInBox (fun p => g p = true) N +
      countInBox (fun p => isElkiesGBDefect3x3 g p = true) N ≤
      5 * ((2 * N + 1) * (2 * N + 1)) + 10 * (2 * N + 1) := by
  have hpt : ∀ p : Coord,
      20 * (if g p = true then (1 : Int) else 0) +
      2 * (if isElkiesGBDefect3x3 g p = true then (1 : Int) else 0) ≤
        10 + (-(defectStripVal (stripR (mask3x3 g p))) - -(defectStripVal (stripR (mask3x3 g (p.1 - 1, p.2))))) +
             (-(defectStripVal (stripB (mask3x3 g p))) - -(defectStripVal (stripB (mask3x3 g (p.1, p.2 - 1))))) := by
    intro p
    have hloc := defectEnergy_local_mask (mask3x3 g p) (pdeBit_mask3x3 g p).1 (stillLife_valid3x3 hstill p)
    have hb4 := (pdeBit_mask3x3 g p).2.2.2.2.2.1
    have hL := stripL_eq_stripR_left g p
    have hT := stripT_eq_stripB_down g p
    unfold defectFlowMask at hloc
    rw [hb4, hL, hT] at hloc
    unfold isElkiesGBDefect3x3
    cases hgp : g p <;> cases hc : elkiesTight3x3Masks.contains (mask3x3 g p)
    all_goals simp only [hgp, hc, boolToNat, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                         ↓reduceIte, beq_iff_eq, Nat.zero_ne_one] at hloc ⊢ <;> omega
  have hsum := pde_sumBox2D_le _ _ N (fun p _ => hpt p)
  rw [pde_sumBox2D_add, pde_sumBox2D_mul_const, pde_sumBox2D_mul_const,
      pde_sumBox2D_ind_eq_countInBox, pde_sumBox2D_ind_eq_countInBox] at hsum
  have hrhs_split :
      sumBox2D (fun p => 10 + (-(defectStripVal (stripR (mask3x3 g p))) - -(defectStripVal (stripR (mask3x3 g (p.1 - 1, p.2))))) +
                              (-(defectStripVal (stripB (mask3x3 g p))) - -(defectStripVal (stripB (mask3x3 g (p.1, p.2 - 1)))))) N =
      sumBox2D (fun _ => (10 : Int)) N +
      sumBox2D (fun p => -(defectStripVal (stripR (mask3x3 g p))) - -(defectStripVal (stripR (mask3x3 g (p.1 - 1, p.2))))) N +
      sumBox2D (fun p => -(defectStripVal (stripB (mask3x3 g p))) - -(defectStripVal (stripB (mask3x3 g (p.1, p.2 - 1))))) N := by
    rw [pde_sumBox2D_add, pde_sumBox2D_add]
  rw [hrhs_split, pde_sumBox2D_const] at hsum
  have hx := (pde_sumBox2D_diff_x_bounds (fun q => -(defectStripVal (stripR (mask3x3 g q)))) 5 N
    (fun q => by have hb := defectStripVal_bound (stripR (mask3x3 g q)); omega)).2
  have hy := (pde_sumBox2D_diff_y_bounds (fun q => -(defectStripVal (stripB (mask3x3 g q)))) 5 N
    (fun q => by have hb := defectStripVal_bound (stripB (mask3x3 g q)); omega)).2
  have hM : ((2 * N + 1 : Nat) : Int) * (((2 * N + 1 : Nat) : Int) * 10) =
      10 * (((2 * N + 1) * (2 * N + 1) : Nat) : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm _ 10]
  omega

/-- **推论 1B（正密度晶界缺陷强制严格密度亏缺）**：
    对任意静物 `g`，若其 `3×3` 晶界缺陷具有一致下密度 `≥ d_num / d_den`（`d_den > 0`），
    则对任意满足 `10 * a * d_den + b * d_num > 5 * b * d_den`（即 `a/b > 1/2 - (1/10)*(d_num/d_den)`）
    的分数 `a / b`，总存在任意大尺度 `N` 使得 `|S ∩ B_N| / (2N+1)² < a / b`！ -/
theorem stillLife_defect_energy_no_density_gt (g : Grid) (hstill : step g = g)
    (d_num d_den a b : Nat) (hd : d_den > 0) (hb : b > 0)
    (hdef : ∃ N_d : Nat, ∀ N ≥ N_d,
      d_den * countInBox (fun p => isElkiesGBDefect3x3 g p = true) N ≥
        d_num * ((2 * N + 1) * (2 * N + 1)))
    (hgt : 10 * a * d_den + b * d_num > 5 * b * d_den) :
    ∀ N₀ : Nat, ∃ N : Nat, N ≥ N₀ ∧
      b * countInBox (fun p => g p = true) N < a * ((2 * N + 1) * (2 * N + 1)) := by
  rcases hdef with ⟨N_d, hNd⟩
  intro N₀
  let bd : Nat := b * d_den
  let N : Nat := N₀ + N_d + 5 * bd + 1
  refine ⟨N, by dsimp only [N]; omega, ?_⟩
  have hbox := stillLife_defect_energy_3x3_box g hstill N
  have hdn := hNd N (by dsimp only [N]; omega)
  let M : Nat := (2 * N + 1) * (2 * N + 1)
  have hside : 10 * bd < 2 * N + 1 := by dsimp only [N]; omega
  have hbd_mul : 10 * bd * (2 * N + 1) < M := by
    dsimp only [M]
    exact Nat.mul_lt_mul_of_pos_right hside (by omega)
  have h1 : 10 * d_den * countInBox (fun p => g p = true) N + d_num * M ≤
      5 * d_den * M + 10 * d_den * (2 * N + 1) := by
    have hm := Nat.mul_le_mul_left d_den hbox
    have hL1 : d_den * (10 * countInBox (fun p => g p = true) N +
        countInBox (fun p => isElkiesGBDefect3x3 g p = true) N) =
        10 * d_den * countInBox (fun p => g p = true) N +
        d_den * countInBox (fun p => isElkiesGBDefect3x3 g p = true) N := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d_den 10]
    have hR1 : d_den * (5 * M + 10 * (2 * N + 1)) = 5 * d_den * M + 10 * d_den * (2 * N + 1) := by
      rw [Nat.mul_add]
      have ha1 : d_den * (5 * M) = 5 * d_den * M := by rw [← Nat.mul_assoc, Nat.mul_comm d_den 5]
      have ha2 : d_den * (10 * (2 * N + 1)) = 10 * d_den * (2 * N + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm d_den 10]
      rw [ha1, ha2]
    dsimp only [M] at hm hL1 hR1 ⊢
    omega
  have h2 := Nat.mul_le_mul_left b h1
  have hL2 : b * (10 * d_den * countInBox (fun p => g p = true) N + d_num * M) =
      10 * d_den * (b * countInBox (fun p => g p = true) N) + b * d_num * M := by
    rw [Nat.mul_add]
    have hl1 : b * (10 * d_den * countInBox (fun p => g p = true) N) =
        10 * d_den * (b * countInBox (fun p => g p = true) N) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b (10 * d_den), Nat.mul_assoc]
    have hl2 : b * (d_num * M) = b * d_num * M := by rw [← Nat.mul_assoc]
    rw [hl1, hl2]
  have hR2 : b * (5 * d_den * M + 10 * d_den * (2 * N + 1)) =
      5 * bd * M + 10 * bd * (2 * N + 1) := by
    rw [Nat.mul_add]
    have hr1 : b * (5 * d_den * M) = 5 * bd * M := by
      dsimp only [bd]
      rw [← Nat.mul_assoc b (5 * d_den) M, ← Nat.mul_assoc b 5 d_den, Nat.mul_comm b 5, Nat.mul_assoc 5 b d_den]
    have hr2 : b * (10 * d_den * (2 * N + 1)) = 10 * bd * (2 * N + 1) := by
      dsimp only [bd]
      rw [← Nat.mul_assoc b (10 * d_den) (2 * N + 1), ← Nat.mul_assoc b 10 d_den, Nat.mul_comm b 10, Nat.mul_assoc 10 b d_den]
    rw [hr1, hr2]
  rw [hL2, hR2] at h2
  have hstrict : 10 * d_den * (b * countInBox (fun p => g p = true) N) + b * d_num * M <
      (5 * bd + 1) * M := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h5bd : 5 * b * d_den = 5 * bd := by dsimp only [bd]; rw [Nat.mul_assoc]
  have hgap : (5 * bd + 1) * M ≤ (10 * a * d_den + b * d_num) * M :=
    Nat.mul_le_mul_right M (by omega)
  rw [Nat.add_mul (10 * a * d_den) (b * d_num) M] at hgap
  have hfin : 10 * d_den * (b * countInBox (fun p => g p = true) N) <
      10 * d_den * (a * M) := by
    have hcomm : 10 * a * d_den * M = 10 * d_den * (a * M) := by
      rw [Nat.mul_assoc 10 a d_den, Nat.mul_comm a d_den, ← Nat.mul_assoc 10 d_den a, Nat.mul_assoc (10 * d_den) a M]
    rw [hcomm] at hgap
    omega
  exact Nat.lt_of_mul_lt_mul_left hfin

/-- 锐性取等见证：Pitch-3 方块晶格 `g(x, y) := (x % 3 ≠ 2) ∧ (y % 3 ≠ 2)`（密度 `4/9`, 缺陷密度 `5/9`）。 -/
def pitch3BlocksGrid : Grid := fun p => decide (p.1 % 3 ≠ 2 ∧ p.2 % 3 ≠ 2)

theorem pitch3BlocksGrid_stillLife : step pitch3BlocksGrid = pitch3BlocksGrid := by
  funext ⟨x, y⟩
  unfold step liveNeighbors pitch3BlocksGrid coordAdd; dsimp only
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
  · have hx0 : (x + -1) % 3 = (x % 3 + 2) % 3 := by omega
    have hx2 : (x + 1) % 3 = (x % 3 + 1) % 3 := by omega
    have hy0 : (y + -1) % 3 = (y % 3 + 2) % 3 := by omega
    have hy2 : (y + 1) % 3 = (y % 3 + 1) % 3 := by omega
    simp [hx0, hx2, hy0, hy2, hx, hy, boolToNat, lifeRule]

/-- **主定理 1C（常数 `1/10` 的精确锐性见证）**：
    在 Pitch-3 方块晶格中，每个活格均属于紧致集 `E_SL^(3×3)`，每个死格均属于缺陷集 `D_GB^(3×3)`；
    因此每个 `3×3` 晶胞恰有 `4` 活格与 `5` 缺陷格，精确取等 `10 * 4 + 5 = 45 = 5 * 9`
    （即 `4/9 = 1/2 - (1/10) * (5/9)`），证明 `1/10` 绝对不可再增大！ -/
theorem pitch3BlocksGrid_sharp_defect_energy (p : Coord) :
    isElkiesGBDefect3x3 pitch3BlocksGrid p = !pitch3BlocksGrid p := by
  rcases p with ⟨x, y⟩
  unfold isElkiesGBDefect3x3 mask3x3 pitch3BlocksGrid coordAdd; dsimp only
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
  · have hx0 : (x + -1) % 3 = (x % 3 + 2) % 3 := by omega
    have hx1 : (x + 0) % 3 = x % 3 := by omega
    have hx2 : (x + 1) % 3 = (x % 3 + 1) % 3 := by omega
    have hy0 : (y + -1) % 3 = (y % 3 + 2) % 3 := by omega
    have hy1 : (y + 0) % 3 = y % 3 := by omega
    have hy2 : (y + 1) % 3 = (y % 3 + 1) % 3 := by omega
    simp only [hx0, hx1, hx2, hy0, hy1, hy2, hx, hy]
    decide

/-! ### 第三部分：里程碑 4-权分母-2 普遍静物 2 步脆弱度锐下界 `φ₂(S) ≥ 1 · ρ(S)` -/

/-- 静物 2 步脆弱格点：翻转单格 `p` 后，演化 2 步仍未恢复原静物 `g`。 -/
def IsFragile2 (g : Grid) (p : Coord) : Prop :=
  evolve (flipCell g p) 2 ≠ g

/-- 仅 3 个非零反对称 `2×3` 条带边流权（全等于 `+1`，对应分母 `2` 下的 `+1/2`）！ -/
private def phi2StripWeight (k : Nat) : Int :=
  match k with
  | 25 | 27 | 29 => 1
  | _ => 0

private def phi2StripVal (s : Nat) : Int :=
  let (k, sg) := stripCanonKey s
  sg * phi2StripWeight k

private theorem phi2StripVal_bound (s : Nat) :
    -1 ≤ phi2StripVal s ∧ phi2StripVal s ≤ 1 := by
  unfold phi2StripVal stripCanonKey phi2StripWeight
  dsimp only
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega

private theorem phi2StripVal_zero : phi2StripVal 0 = 0 := rfl

private def phi2EdgeFlowMask (m : Nat) : Int :=
  phi2StripVal (stripR m) - phi2StripVal (stripL m) +
  phi2StripVal (stripB m) - phi2StripVal (stripT m)

/-- 死中心（`bit 4 = 0`）纯 `3×3` 逐点核验：无论中心是否 `F₂`（取最坏情形 `min(ef, 2 - ortho_live + ef)`），
    均满足 `≥ 0`！ -/
private theorem checkPhi2Dead_all :
    pdeAllPow2 9 0 (fun m =>
      let c := pdeBit m 4
      let ol : Int := (pdeBit m 1 + pdeBit m 3 + pdeBit m 5 + pdeBit m 7 : Nat)
      let ef := phi2EdgeFlowMask m
      !valid3x3 m || (c == 1) || (decide (0 ≤ ef) && decide (0 ≤ 2 - ol + ef))) = true := rfl

private theorem phi2_dead_local_mask (m : Nat) (hlt : m < 512) (hv : valid3x3 m = true)
    (hc0 : pdeBit m 4 = 0) :
    0 ≤ phi2EdgeFlowMask m ∧
    0 ≤ 2 - ((pdeBit m 1 + pdeBit m 3 + pdeBit m 5 + pdeBit m 7 : Nat) : Int) + phi2EdgeFlowMask m := by
  have hall := pdeAllPow2_true 9 0 _ checkPhi2Dead_all m (Nat.zero_le _) hlt
  have h01 : (0 == 1) = false := rfl
  simp only [hv, hc0, h01, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall

/-- `5×5` 静物邻域的 25-比特纯 `Nat` 编码及 512-位查找表精确语义核验（纯内核 `rfl`，512 项 < 0.05s）。 -/
private def p5Life (c n : Nat) : Nat :=
  if n == 3 || (c == 1 && n == 2) then 1 else 0

private def p5Nbrs3 (m : Nat) : Nat :=
  pdeBit m 0 + pdeBit m 1 + pdeBit m 2 + pdeBit m 3 +
  pdeBit m 5 + pdeBit m 6 + pdeBit m 7 + pdeBit m 8

private theorem pdeSlTbl9_of_valid3x3 :
    pdeAllPow2 9 0 (fun m =>
      !valid3x3 m || Nat.beq (Nat.land (Nat.shiftRight pdeSlTbl9 m) 1) 1) = true := rfl

private theorem pdeLifeTbl9_spec_all :
    pdeAllPow2 9 0 (fun m =>
      decide (Nat.land (Nat.shiftRight pdeLifeTbl9 m) 1 = p5Life (pdeBit m 4) (p5Nbrs3 m))) = true := rfl

private def liveCanons16 : List Nat :=
  [19, 21, 23, 26, 27, 28, 29, 30, 56, 57, 58, 84, 85, 86, 113, 114]

/-- 统一整合四个并行分片 `CheckA..D`：对全部 16 个 `D₄`-规范活中心掩码 `m`，
    其所需脆弱度 `need = Int.toNat (2 - phi2EdgeFlowMask m)`
    与 `∀ a < 8, pdePhA need (pdeEmbed3in5 m) a = true` 全部在纯内核证毕！ -/
private theorem checkLive_of_mem {m : Nat} (hm : liveCanons16.contains m = true) :
    ∃ need : Nat, (need : Int) = 2 - phi2EdgeFlowMask m ∧
      ∀ a < 8, pdePhA need (pdeEmbed3in5 m) a = true := by
  unfold liveCanons16 at hm
  simp only [List.contains, List.elem_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_19; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨3, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_21; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨3, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_23; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_26; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_27; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_28; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨3, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_29; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_30; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    by_cases h4 : a < 4
    · have h := pdeCheck_56_lo; unfold pdeCheckMaskRange at h; rw [pdeLetS_eq] at h
      exact pdeAllRange_true 0 4 _ h a (by omega) (by omega)
    · have h := pdeCheck_56_hi; unfold pdeCheckMaskRange at h; rw [pdeLetS_eq] at h
      exact pdeAllRange_true 4 4 _ h a (by omega) (by omega)
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_57; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨1, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_58; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_84; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨4, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_85; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_86; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨3, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_113; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha
  · refine ⟨2, by rfl, fun a ha => ?_⟩
    have h := pdeCheck_114; unfold pdeCheckMask at h; rw [pdeLetS_eq] at h; exact pdeAllNat_true 8 _ h a ha

/-- 将 `D4` 对称作用直接以纯 `Nat` 位置置换映到 `3×3` 9-比特掩码上（零 `Int` 运算，纯内核毫秒级验证！）。 -/
private def d4Perm9 (m i0 i1 i2 i3 i4 i5 i6 i7 i8 : Nat) : Nat :=
  pdeBit m i0 ||| (pdeBit m i1 <<< 1) ||| (pdeBit m i2 <<< 2) |||
  (pdeBit m i3 <<< 3) ||| (pdeBit m i4 <<< 4) ||| (pdeBit m i5 <<< 5) |||
  (pdeBit m i6 <<< 6) ||| (pdeBit m i7 <<< 7) ||| (pdeBit m i8 <<< 8)

private def d4Mask3 (s : D4) (m : Nat) : Nat :=
  match s with
  | .id           => d4Perm9 m 0 1 2 3 4 5 6 7 8
  | .rot90        => d4Perm9 m 2 5 8 1 4 7 0 3 6
  | .rot180       => d4Perm9 m 8 7 6 5 4 3 2 1 0
  | .rot270       => d4Perm9 m 6 3 0 7 4 1 8 5 2
  | .flipX        => d4Perm9 m 2 1 0 5 4 3 8 7 6
  | .flipY        => d4Perm9 m 6 7 8 3 4 5 0 1 2
  | .flipDiag     => d4Perm9 m 0 3 6 1 4 7 2 5 8
  | .flipAntiDiag => d4Perm9 m 8 5 2 7 4 1 6 3 0

private def allD4List : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipDiag, .flipAntiDiag]

/-- 纯内核穷举验证：全部 84 个活中心合法 `3×3` 静物掩码均在 `D₄` 下等价于 `liveCanons16` 之一，
    且 `phi2EdgeFlowMask` 在 `D₄` 下严格不变！ -/
private theorem all_live_valid3x3_d4_covered :
    pdeAllPow2 9 0 (fun m =>
      !valid3x3 m || (pdeBit m 4 == 0) ||
      allD4List.any (fun s => liveCanons16.contains (d4Mask3 s m))) = true := rfl

private theorem phi2EdgeFlowMask_rot90_all :
    pdeAllPow2 9 0 (fun m => decide (phi2EdgeFlowMask (d4Mask3 .rot90 m) = phi2EdgeFlowMask m)) = true := rfl

private theorem phi2EdgeFlowMask_flipX_all :
    pdeAllPow2 9 0 (fun m => decide (phi2EdgeFlowMask (d4Mask3 .flipX m) = phi2EdgeFlowMask m)) = true := rfl

private theorem d4Mask3_lt_512 (s : D4) (m : Nat) : d4Mask3 s m < 512 := by
  have hb : ∀ i, pdeBit m i < 2 := fun i => by
    unfold pdeBit; have := Nat.and_le_right (n := m >>> i) (m := 1); omega
  have hp : ∀ i0 i1 i2 i3 i4 i5 i6 i7 i8, d4Perm9 m i0 i1 i2 i3 i4 i5 i6 i7 i8 < 2 ^ 9 := by
    intro i0 i1 i2 i3 i4 i5 i6 i7 i8
    unfold d4Perm9
    have hs : ∀ i p, p < 9 → pdeBit m i <<< p < 2 ^ 9 := fun i p hp' => by
      rw [Nat.shiftLeft_eq]
      have hbi := hb i
      have hpow : 2 ^ p < 2 ^ 9 := Nat.pow_lt_pow_right (by omega : 1 < 2) hp'
      have : pdeBit m i = 0 ∨ pdeBit m i = 1 := by omega
      rcases this with h0 | h0 <;> simp [h0, hpow]
    have o : ∀ {a b : Nat}, a < 2 ^ 9 → b < 2 ^ 9 → a ||| b < 2 ^ 9 := fun ha hb' => Nat.or_lt_two_pow ha hb'
    exact o (o (o (o (o (o (o (o (by have := hb i0; omega) (hs i1 1 (by omega))) (hs i2 2 (by omega)))
      (hs i3 3 (by omega))) (hs i4 4 (by omega))) (hs i5 5 (by omega))) (hs i6 6 (by omega)))
      (hs i7 7 (by omega))) (hs i8 8 (by omega))
  cases s <;> exact hp _ _ _ _ _ _ _ _ _

private theorem d4Mask3_comp_rot90 (m : Nat) (hm : m < 512) :
    d4Mask3 .rot180 m = d4Mask3 .rot90 (d4Mask3 .rot90 m) ∧
    d4Mask3 .rot270 m = d4Mask3 .rot90 (d4Mask3 .rot180 m) ∧
    d4Mask3 .flipY m = d4Mask3 .rot180 (d4Mask3 .flipX m) ∧
    d4Mask3 .flipDiag m = d4Mask3 .rot90 (d4Mask3 .flipX m) ∧
    d4Mask3 .flipAntiDiag m = d4Mask3 .rot270 (d4Mask3 .flipX m) := by
  have hall : pdeAllPow2 9 0 (fun n =>
      decide (d4Mask3 .rot180 n = d4Mask3 .rot90 (d4Mask3 .rot90 n)) &&
      decide (d4Mask3 .rot270 n = d4Mask3 .rot90 (d4Mask3 .rot180 n)) &&
      decide (d4Mask3 .flipY n = d4Mask3 .rot180 (d4Mask3 .flipX n)) &&
      decide (d4Mask3 .flipDiag n = d4Mask3 .rot90 (d4Mask3 .flipX n)) &&
      decide (d4Mask3 .flipAntiDiag n = d4Mask3 .rot270 (d4Mask3 .flipX n))) = true := rfl
  have h := pdeAllPow2_true 9 0 _ hall m (Nat.zero_le _) hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem phi2EdgeFlowMask_d4_inv (s : D4) (m : Nat) (hm : m < 512) :
    phi2EdgeFlowMask (d4Mask3 s m) = phi2EdgeFlowMask m := by
  have hrot : ∀ n, n < 512 → phi2EdgeFlowMask (d4Mask3 .rot90 n) = phi2EdgeFlowMask n := fun n hn =>
    of_decide_eq_true (pdeAllPow2_true 9 0 _ phi2EdgeFlowMask_rot90_all n (Nat.zero_le _) hn)
  have hfx : ∀ n, n < 512 → phi2EdgeFlowMask (d4Mask3 .flipX n) = phi2EdgeFlowMask n := fun n hn =>
    of_decide_eq_true (pdeAllPow2_true 9 0 _ phi2EdgeFlowMask_flipX_all n (Nat.zero_le _) hn)
  have hcomp := d4Mask3_comp_rot90 m hm
  have h180 : ∀ n, n < 512 → phi2EdgeFlowMask (d4Mask3 .rot180 n) = phi2EdgeFlowMask n := fun n hn => by
    rw [(d4Mask3_comp_rot90 n hn).1, hrot _ (d4Mask3_lt_512 .rot90 n), hrot n hn]
  have h270 : ∀ n, n < 512 → phi2EdgeFlowMask (d4Mask3 .rot270 n) = phi2EdgeFlowMask n := fun n hn => by
    rw [(d4Mask3_comp_rot90 n hn).2.1, hrot _ (d4Mask3_lt_512 .rot180 n), h180 n hn]
  cases s with
  | id =>
    have hid : pdeAllPow2 9 0 (fun n => decide (d4Mask3 .id n = n)) = true := rfl
    rw [of_decide_eq_true (pdeAllPow2_true 9 0 _ hid m (Nat.zero_le _) hm)]
  | rot90 => exact hrot m hm
  | rot180 => exact h180 m hm
  | rot270 => exact h270 m hm
  | flipX => exact hfx m hm
  | flipY => rw [hcomp.2.2.1, h180 _ (d4Mask3_lt_512 .flipX m), hfx m hm]
  | flipDiag => rw [hcomp.2.2.2.1, hrot _ (d4Mask3_lt_512 .flipX m), hfx m hm]
  | flipAntiDiag => rw [hcomp.2.2.2.2, h270 _ (d4Mask3_lt_512 .flipX m), hfx m hm]

private theorem pack9_add_eq_or (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) =
    boolToNat b0 ||| (boolToNat b1 <<< 1) ||| (boolToNat b2 <<< 2) |||
    (boolToNat b3 <<< 3) ||| (boolToNat b4 <<< 4) ||| (boolToNat b5 <<< 5) |||
    (boolToNat b6 <<< 6) ||| (boolToNat b7 <<< 7) ||| (boolToNat b8 <<< 8) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> rfl

private theorem mask3x3_d4_translate (g : Grid) (p : Coord) (s : D4) :
    mask3x3 (fun q => g (coordAdd p (s.apply q))) (0, 0) = d4Mask3 s (mask3x3 g p) := by
  have hb := pdeBit_mask3x3 g p
  have hcoord : ∀ dx dy : Int, coordAdd (0, 0) (dx, dy) = (dx, dy) := fun dx dy => by
    unfold coordAdd; apply Prod.ext <;> omega
  conv => lhs; unfold mask3x3
  simp only [hcoord]
  cases s <;>
    dsimp only [d4Mask3, d4Perm9, D4.apply] <;>
    simp only [Int.reduceNeg, coordAdd_zero] <;>
    rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2] <;>
    exact pack9_add_eq_or _ _ _ _ _ _ _ _ _

/-! ### `5×5` 纯 `Nat` 掩码与真实 `B3/S23` 2 步演化的桥接引理 -/

private def mask5x5 (g : Grid) : Nat :=
  let b (x y : Nat) : Nat := boolToNat (g ((x : Int) - 2, (y : Int) - 2)) <<< (5 * y + x)
  b 0 0 ||| b 1 0 ||| b 2 0 ||| b 3 0 ||| b 4 0 |||
  b 0 1 ||| b 1 1 ||| b 2 1 ||| b 3 1 ||| b 4 1 |||
  b 0 2 ||| b 1 2 ||| b 2 2 ||| b 3 2 ||| b 4 2 |||
  b 0 3 ||| b 1 3 ||| b 2 3 ||| b 3 3 ||| b 4 3 |||
  b 0 4 ||| b 1 4 ||| b 2 4 ||| b 3 4 ||| b 4 4

private theorem pdeBit_testBit_iff (n i : Nat) :
    pdeBit n i = if n.testBit i then 1 else 0 := by
  unfold pdeBit
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hm : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

private theorem testBit_one_eq (j : Nat) : Nat.testBit 1 j = decide (j = 0) := by
  cases j with
  | zero => rfl
  | succ j' =>
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j' + 1)))
    simp [hdiv]

private theorem testBit_boolShift (b : Bool) (pos k : Nat) :
    (boolToNat b <<< pos).testBit k = (decide (pos = k) && b) := by
  rw [Nat.testBit_shiftLeft]
  cases b
  · simp [boolToNat]
  · simp only [boolToNat, ↓reduceIte, Bool.and_true]
    rw [testBit_one_eq]
    by_cases h : pos = k
    · subst h; simp
    · by_cases hle : pos ≤ k
      · have hne : k - pos ≠ 0 := by omega
        simp [hle, h, hne]
      · simp [hle, h]

private theorem pdeBit_mask5x5 (g : Grid) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    pdeBit (mask5x5 g) (5 * y + x) = boolToNat (g ((x : Int) - 2, (y : Int) - 2)) := by
  rw [pdeBit_testBit_iff]
  unfold mask5x5; dsimp only
  have htb : ∀ k < 25,
      ((boolToNat (g (-2, -2)) <<< 0)  ||| (boolToNat (g (-1, -2)) <<< 1)  ||| (boolToNat (g (0, -2)) <<< 2)  |||
       (boolToNat (g ( 1, -2)) <<< 3)  ||| (boolToNat (g ( 2, -2)) <<< 4)  ||| (boolToNat (g (-2, -1)) <<< 5) |||
       (boolToNat (g (-1, -1)) <<< 6)  ||| (boolToNat (g ( 0, -1)) <<< 7)  ||| (boolToNat (g (1, -1)) <<< 8)  |||
       (boolToNat (g ( 2, -1)) <<< 9)  ||| (boolToNat (g (-2,  0)) <<< 10) ||| (boolToNat (g (-1, 0)) <<< 11) |||
       (boolToNat (g ( 0,  0)) <<< 12) ||| (boolToNat (g ( 1,  0)) <<< 13) ||| (boolToNat (g ( 2, 0)) <<< 14) |||
       (boolToNat (g (-2,  1)) <<< 15) ||| (boolToNat (g (-1,  1)) <<< 16) ||| (boolToNat (g ( 0, 1)) <<< 17) |||
       (boolToNat (g ( 1,  1)) <<< 18) ||| (boolToNat (g ( 2,  1)) <<< 19) ||| (boolToNat (g (-2, 2)) <<< 20) |||
       (boolToNat (g (-1,  2)) <<< 21) ||| (boolToNat (g ( 0,  2)) <<< 22) ||| (boolToNat (g ( 1, 2)) <<< 23) |||
       (boolToNat (g ( 2,  2)) <<< 24)).testBit k =
      g (((k % 5 : Nat) : Int) - 2, ((k / 5 : Nat) : Int) - 2) := by
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
        k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.testBit_or, testBit_boolShift] <;> simp
  have hk := htb (5 * y + x) (by omega)
  have hmod : (5 * y + x) % 5 = x := by omega
  have hdiv : (5 * y + x) / 5 = y := by omega
  rw [hmod, hdiv] at hk
  have htb_eq :
      ((boolToNat (g (((0 : Nat) : Int) - 2, ((0 : Nat) : Int) - 2)) <<< (5 * 0 + 0)) |||
       (boolToNat (g (((1 : Nat) : Int) - 2, ((0 : Nat) : Int) - 2)) <<< (5 * 0 + 1)) |||
       (boolToNat (g (((2 : Nat) : Int) - 2, ((0 : Nat) : Int) - 2)) <<< (5 * 0 + 2)) |||
       (boolToNat (g (((3 : Nat) : Int) - 2, ((0 : Nat) : Int) - 2)) <<< (5 * 0 + 3)) |||
       (boolToNat (g (((4 : Nat) : Int) - 2, ((0 : Nat) : Int) - 2)) <<< (5 * 0 + 4)) |||
       (boolToNat (g (((0 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2)) <<< (5 * 1 + 0)) |||
       (boolToNat (g (((1 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2)) <<< (5 * 1 + 1)) |||
       (boolToNat (g (((2 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2)) <<< (5 * 1 + 2)) |||
       (boolToNat (g (((3 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2)) <<< (5 * 1 + 3)) |||
       (boolToNat (g (((4 : Nat) : Int) - 2, ((1 : Nat) : Int) - 2)) <<< (5 * 1 + 4)) |||
       (boolToNat (g (((0 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2)) <<< (5 * 2 + 0)) |||
       (boolToNat (g (((1 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2)) <<< (5 * 2 + 1)) |||
       (boolToNat (g (((2 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2)) <<< (5 * 2 + 2)) |||
       (boolToNat (g (((3 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2)) <<< (5 * 2 + 3)) |||
       (boolToNat (g (((4 : Nat) : Int) - 2, ((2 : Nat) : Int) - 2)) <<< (5 * 2 + 4)) |||
       (boolToNat (g (((0 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2)) <<< (5 * 3 + 0)) |||
       (boolToNat (g (((1 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2)) <<< (5 * 3 + 1)) |||
       (boolToNat (g (((2 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2)) <<< (5 * 3 + 2)) |||
       (boolToNat (g (((3 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2)) <<< (5 * 3 + 3)) |||
       (boolToNat (g (((4 : Nat) : Int) - 2, ((3 : Nat) : Int) - 2)) <<< (5 * 3 + 4)) |||
       (boolToNat (g (((0 : Nat) : Int) - 2, ((4 : Nat) : Int) - 2)) <<< (5 * 4 + 0)) |||
       (boolToNat (g (((1 : Nat) : Int) - 2, ((4 : Nat) : Int) - 2)) <<< (5 * 4 + 1)) |||
       (boolToNat (g (((2 : Nat) : Int) - 2, ((4 : Nat) : Int) - 2)) <<< (5 * 4 + 2)) |||
       (boolToNat (g (((3 : Nat) : Int) - 2, ((4 : Nat) : Int) - 2)) <<< (5 * 4 + 3)) |||
       (boolToNat (g (((4 : Nat) : Int) - 2, ((4 : Nat) : Int) - 2)) <<< (5 * 4 + 4))).testBit (5 * y + x) =
      g ((x : Int) - 2, (y : Int) - 2) := hk
  rw [htb_eq]
  cases g ((x : Int) - 2, (y : Int) - 2) <;> rfl

private theorem pdeBit_xor_single (w pos k : Nat) :
    pdeBit (w ^^^ (1 <<< pos)) k = if k = pos then (if pdeBit w k == 1 then 0 else 1) else pdeBit w k := by
  rw [pdeBit_testBit_iff, pdeBit_testBit_iff, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : k = pos
  · subst h
    simp only [Nat.le_refl, decide_true, Nat.sub_self, testBit_one_eq, Bool.true_and, ↓reduceIte]
    cases w.testBit k <;> rfl
  · have hfalse : (decide (pos ≤ k) && Nat.testBit 1 (k - pos)) = false := by
      rw [testBit_one_eq]
      by_cases hle : pos ≤ k
      · have hne : k - pos ≠ 0 := by omega
        simp [hle, hne]
      · simp [hle]
    simp [h, hfalse]

private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = (a ||| b) := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = (a &&& b) := rfl
private theorem nat_xor_eq (a b : Nat) : Nat.xor a b = (a ^^^ b) := rfl
private theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = (a <<< b) := rfl
private theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = (a >>> b) := rfl
private theorem pdeBitU_eq (n i : Nat) : pdeBitU n i = pdeBit n i := rfl

private theorem p5Life_eq_lifeRule (c : Bool) (n : Nat) :
    p5Life (boolToNat c) n = boolToNat (lifeRule c n) := by
  cases c <;> unfold p5Life lifeRule boolToNat
  · by_cases h3 : n = 3 <;> simp [h3]
  · by_cases h3 : n = 3 <;> by_cases h2 : n = 2 <;> simp [h3, h2]

private theorem pdeSlice3_lt_512 (w sh0 sh1 sh2 : Nat) : pdeSlice3 w sh0 sh1 sh2 < 512 := by
  unfold pdeSlice3
  simp only [nat_lor_eq, nat_land_eq, nat_shl_eq, nat_shr_eq]
  have hlt8 : ∀ u : Nat, (u &&& 7) < 8 := fun u => by
    have h := Nat.and_le_right (n := u) (m := 7); omega
  have h0 : (w >>> sh0) &&& 7 < 2 ^ 9 := by have := hlt8 (w >>> sh0); omega
  have h1 : (((w >>> sh1) &&& 7) <<< 3) < 2 ^ 9 := by
    rw [Nat.shiftLeft_eq]; have := hlt8 (w >>> sh1); omega
  have h2 : (((w >>> sh2) &&& 7) <<< 6) < 2 ^ 9 := by
    rw [Nat.shiftLeft_eq]; have := hlt8 (w >>> sh2); omega
  exact Nat.or_lt_two_pow h0 (Nat.or_lt_two_pow h1 h2)

private theorem pdeSlice3_testBit (w sh0 sh1 sh2 : Nat) :
    (pdeSlice3 w sh0 sh1 sh2).testBit 0 = w.testBit sh0 ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 1 = w.testBit (sh0 + 1) ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 2 = w.testBit (sh0 + 2) ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 3 = w.testBit sh1 ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 4 = w.testBit (sh1 + 1) ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 5 = w.testBit (sh1 + 2) ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 6 = w.testBit sh2 ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 7 = w.testBit (sh2 + 1) ∧
    (pdeSlice3 w sh0 sh1 sh2).testBit 8 = w.testBit (sh2 + 2) := by
  have t0 : (7 : Nat).testBit 0 = true := rfl
  have t1 : (7 : Nat).testBit 1 = true := rfl
  have t2 : (7 : Nat).testBit 2 = true := rfl
  have t3 : (7 : Nat).testBit 3 = false := rfl
  have t4 : (7 : Nat).testBit 4 = false := rfl
  have t5 : (7 : Nat).testBit 5 = false := rfl
  have t6 : (7 : Nat).testBit 6 = false := rfl
  have t7 : (7 : Nat).testBit 7 = false := rfl
  have t8 : (7 : Nat).testBit 8 = false := rfl
  unfold pdeSlice3
  simp only [nat_lor_eq, nat_land_eq, nat_shl_eq, nat_shr_eq,
             Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t0, t1, t2, t3, t4, t5, t6, t7, t8]

private theorem pdeSlice3_eq_of_bits (w₁ w₂ sh0 sh1 sh2 : Nat)
    (h0 : w₁.testBit sh0 = w₂.testBit sh0) (h1 : w₁.testBit (sh0 + 1) = w₂.testBit (sh0 + 1))
    (h2 : w₁.testBit (sh0 + 2) = w₂.testBit (sh0 + 2))
    (h3 : w₁.testBit sh1 = w₂.testBit sh1) (h4 : w₁.testBit (sh1 + 1) = w₂.testBit (sh1 + 1))
    (h5 : w₁.testBit (sh1 + 2) = w₂.testBit (sh1 + 2))
    (h6 : w₁.testBit sh2 = w₂.testBit sh2) (h7 : w₁.testBit (sh2 + 1) = w₂.testBit (sh2 + 1))
    (h8 : w₁.testBit (sh2 + 2) = w₂.testBit (sh2 + 2)) :
    pdeSlice3 w₁ sh0 sh1 sh2 = pdeSlice3 w₂ sh0 sh1 sh2 := by
  have b1 := pdeSlice3_testBit w₁ sh0 sh1 sh2
  have b2 := pdeSlice3_testBit w₂ sh0 sh1 sh2
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b1.1, b2.1, h0]
    · rw [b1.2.1, b2.2.1, h1]
    · rw [b1.2.2.1, b2.2.2.1, h2]
    · rw [b1.2.2.2.1, b2.2.2.2.1, h3]
    · rw [b1.2.2.2.2.1, b2.2.2.2.2.1, h4]
    · rw [b1.2.2.2.2.2.1, b2.2.2.2.2.2.1, h5]
    · rw [b1.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, h6]
    · rw [b1.2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2.1, h7]
    · rw [b1.2.2.2.2.2.2.2.2, b2.2.2.2.2.2.2.2.2, h8]
  · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pdeSlice3_lt_512 w₁ sh0 sh1 sh2) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pdeSlice3_lt_512 w₂ sh0 sh1 sh2) hpow)]

private theorem mask5x5_lt (h : Grid) : mask5x5 h < 2 ^ 25 := by
  have hb : ∀ x y : Nat, x < 5 → y < 5 → boolToNat (h ((x : Int) - 2, (y : Int) - 2)) <<< (5 * y + x) < 2 ^ 25 := by
    intro x y hx hy
    cases h ((x : Int) - 2, (y : Int) - 2)
    · simp [boolToNat]
    · simp only [boolToNat, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 5 * y + x < 25)
  have o : ∀ {a b : Nat}, a < 2 ^ 25 → b < 2 ^ 25 → a ||| b < 2 ^ 25 := fun ha hb => Nat.or_lt_two_pow ha hb
  unfold mask5x5
  refine o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o (o
    (hb 0 0 (by omega) (by omega)) (hb 1 0 (by omega) (by omega))) (hb 2 0 (by omega) (by omega)))
    (hb 3 0 (by omega) (by omega))) (hb 4 0 (by omega) (by omega))) (hb 0 1 (by omega) (by omega)))
    (hb 1 1 (by omega) (by omega))) (hb 2 1 (by omega) (by omega))) (hb 3 1 (by omega) (by omega)))
    (hb 4 1 (by omega) (by omega))) (hb 0 2 (by omega) (by omega))) (hb 1 2 (by omega) (by omega)))
    (hb 2 2 (by omega) (by omega))) (hb 3 2 (by omega) (by omega))) (hb 4 2 (by omega) (by omega)))
    (hb 0 3 (by omega) (by omega))) (hb 1 3 (by omega) (by omega))) (hb 2 3 (by omega) (by omega)))
    (hb 3 3 (by omega) (by omega))) (hb 4 3 (by omega) (by omega))) (hb 0 4 (by omega) (by omega)))
    (hb 1 4 (by omega) (by omega))) (hb 2 4 (by omega) (by omega))) (hb 3 4 (by omega) (by omega)))
    (hb 4 4 (by omega) (by omega))

private theorem mask5x5_flipCell (g : Grid) (fx fy : Nat) (hfx : fx < 5) (hfy : fy < 5) :
    mask5x5 (flipCell g ((fx : Int) - 2, (fy : Int) - 2)) = mask5x5 g ^^^ (1 <<< (5 * fy + fx)) := by
  have hbit_eq : ∀ (h : Grid) (x y : Nat), x < 5 → y < 5 →
      (mask5x5 h).testBit (5 * y + x) = h ((x : Int) - 2, (y : Int) - 2) := by
    intro h x y hx hy
    have hb := pdeBit_mask5x5 h x y hx hy
    rw [pdeBit_testBit_iff] at hb
    cases hv : h ((x : Int) - 2, (y : Int) - 2) <;> cases ht : (mask5x5 h).testBit (5 * y + x) <;>
      simp [hv, ht, boolToNat] at hb ⊢
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · have hx : k % 5 < 5 := Nat.mod_lt _ (by omega)
    have hy : k / 5 < 5 := by omega
    have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
    have h1 := hbit_eq (flipCell g ((fx : Int) - 2, (fy : Int) - 2)) (k % 5) (k / 5) hx hy
    have h2 := hbit_eq g (k % 5) (k / 5) hx hy
    rw [hk_eq] at h1 h2
    rw [h1, Nat.testBit_xor, h2, Nat.testBit_shiftLeft, testBit_one_eq]
    by_cases heq : k = 5 * fy + fx
    · have hxy : (((k % 5 : Nat) : Int) - 2, ((k / 5 : Nat) : Int) - 2) = ((fx : Int) - 2, (fy : Int) - 2) := by
        apply Prod.ext <;> omega
      rw [hxy, heq]
      unfold flipCell
      simp only [↓reduceIte, Nat.le_refl, Nat.sub_self, decide_true, Bool.and_true, Bool.xor_true]
    · unfold flipCell
      by_cases hle : 5 * fy + fx ≤ k
      · have hsub : k - (5 * fy + fx) ≠ 0 := by omega
        simp [hle, hsub]; omega
      · simp [hle]; omega
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 25 ≤ k)
    have hL : (mask5x5 (flipCell g ((fx : Int) - 2, (fy : Int) - 2))).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask5x5_lt _) hpow)
    have hR1 : (mask5x5 g).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask5x5_lt _) hpow)
    have hR2 : (1 <<< (5 * fy + fx)).testBit k = false := by
      rw [Nat.testBit_shiftLeft, testBit_one_eq]
      have hne : k - (5 * fy + fx) ≠ 0 := by omega
      simp [hne]
    rw [hL, Nat.testBit_xor, hR1, hR2]; rfl

private theorem testBit_mask5x5_eq (g : Grid) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (mask5x5 g).testBit (5 * y + x) = g ((x : Int) - 2, (y : Int) - 2) := by
  have h := pdeBit_mask5x5 g x y hx hy
  rw [pdeBit_testBit_iff] at h
  cases hv : g ((x : Int) - 2, (y : Int) - 2) <;> cases ht : (mask5x5 g).testBit (5 * y + x) <;>
    simp [hv, ht, boolToNat] at h ⊢

private theorem pdeSlice3_mask5x5_eq_mask3x3 (g : Grid) (x y : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3) (hy1 : 1 ≤ y) (hy2 : y ≤ 3) :
    pdeSlice3 (mask5x5 g) (5 * (y - 1) + (x - 1)) (5 * y + (x - 1)) (5 * (y + 1) + (x - 1)) =
      mask3x3 g ((x : Int) - 2, (y : Int) - 2) := by
  have bs := pdeSlice3_testBit (mask5x5 g) (5 * (y - 1) + (x - 1)) (5 * y + (x - 1)) (5 * (y + 1) + (x - 1))
  have bm := pdeBit_mask3x3 g ((x : Int) - 2, (y : Int) - 2)
  have htb_m3 : ∀ k < 9, (mask3x3 g ((x : Int) - 2, (y : Int) - 2)).testBit k =
      decide (pdeBit (mask3x3 g ((x : Int) - 2, (y : Int) - 2)) k = 1) := by
    intro k _; rw [pdeBit_testBit_iff]; cases (mask3x3 g ((x : Int) - 2, (y : Int) - 2)).testBit k <;> rfl
  have hbool : ∀ b : Bool, decide (boolToNat b = 1) = b := fun b => by cases b <;> rfl
  have hm5 : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      (mask5x5 g).testBit (5 * (y + dy - 1) + (x - 1) + dx) =
        g (coordAdd ((x : Int) - 2, (y : Int) - 2) ((dx : Int) - 1, (dy : Int) - 1)) := by
    intro dx dy hdx hdy
    have heq : 5 * (y + dy - 1) + (x - 1) + dx = 5 * (y + dy - 1) + (x + dx - 1) := by omega
    rw [heq, testBit_mask5x5_eq g (x + dx - 1) (y + dy - 1) (by omega) (by omega)]
    unfold coordAdd; dsimp only; congr 1; apply Prod.ext <;> omega
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · rw [htb_m3 k hk]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [bs.1, bm.2.1, hbool]; simpa [Nat.add_zero] using hm5 0 0 (by omega) (by omega)
    · rw [bs.2.1, bm.2.2.1, hbool]; simpa using hm5 1 0 (by omega) (by omega)
    · rw [bs.2.2.1, bm.2.2.2.1, hbool]; simpa using hm5 2 0 (by omega) (by omega)
    · rw [bs.2.2.2.1, bm.2.2.2.2.1, hbool]
      have hy' : y + 1 - 1 = y := by omega
      simpa [hy', Nat.add_zero] using hm5 0 1 (by omega) (by omega)
    · rw [bs.2.2.2.2.1, bm.2.2.2.2.2.1, hbool]
      have hy' : y + 1 - 1 = y := by omega
      have h10 : ((1 : Nat) : Int) - 1 = 0 := rfl
      have h00 := hm5 1 1 (by omega) (by omega)
      rw [hy', h10, coordAdd_zero] at h00
      exact h00
    · rw [bs.2.2.2.2.2.1, bm.2.2.2.2.2.2.1, hbool]
      have hy' : y + 1 - 1 = y := by omega
      simpa [hy'] using hm5 2 1 (by omega) (by omega)
    · rw [bs.2.2.2.2.2.2.1, bm.2.2.2.2.2.2.2.1, hbool]
      have hy' : y + 2 - 1 = y + 1 := by omega
      simpa [hy', Nat.add_zero] using hm5 0 2 (by omega) (by omega)
    · rw [bs.2.2.2.2.2.2.2.1, bm.2.2.2.2.2.2.2.2.1, hbool]
      have hy' : y + 2 - 1 = y + 1 := by omega
      simpa [hy'] using hm5 1 2 (by omega) (by omega)
    · rw [bs.2.2.2.2.2.2.2.2, bm.2.2.2.2.2.2.2.2.2, hbool]
      have hy' : y + 2 - 1 = y + 1 := by omega
      simpa [hy'] using hm5 2 2 (by omega) (by omega)
  · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pdeSlice3_lt_512 _ _ _ _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bm.1 hpow)]

private theorem pdeIsSL_mask5x5_of_stillLife {g : Grid} (hstill : step g = g)
    (x y : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 3) (hy1 : 1 ≤ y) (hy2 : y ≤ 3) :
    pdeIsSL (mask5x5 g) (5 * (y - 1) + (x - 1)) (5 * y + (x - 1)) (5 * (y + 1) + (x - 1)) = true := by
  unfold pdeIsSL
  rw [pdeSlice3_mask5x5_eq_mask3x3 g x y hx1 hx2 hy1 hy2]
  have hspec := pdeAllPow2_true 9 0 _ pdeSlTbl9_of_valid3x3
    (mask3x3 g ((x : Int) - 2, (y : Int) - 2)) (Nat.zero_le _) (pdeBit_mask3x3 g _).1
  have hv := stillLife_valid3x3 hstill ((x : Int) - 2, (y : Int) - 2)
  simp only [hv, Bool.not_true, Bool.false_or] at hspec
  exact hspec

private theorem pdeStepCell_spec (w sh0 sh1 sh2 : Nat) :
    pdeStepCell w sh0 sh1 sh2 =
      boolToNat (lifeRule (w.testBit (sh1 + 1))
        (boolToNat (w.testBit sh0) + boolToNat (w.testBit (sh0 + 1)) + boolToNat (w.testBit (sh0 + 2)) +
         boolToNat (w.testBit sh1) +                                    boolToNat (w.testBit (sh1 + 2)) +
         boolToNat (w.testBit sh2) + boolToNat (w.testBit (sh2 + 1)) + boolToNat (w.testBit (sh2 + 2)))) := by
  unfold pdeStepCell
  have hlt := pdeSlice3_lt_512 w sh0 sh1 sh2
  have hspec := of_decide_eq_true (pdeAllPow2_true 9 0 _ pdeLifeTbl9_spec_all _ (Nat.zero_le _) hlt)
  rw [hspec]
  have bs := pdeSlice3_testBit w sh0 sh1 sh2
  have hbit : ∀ k, pdeBit (pdeSlice3 w sh0 sh1 sh2) k = boolToNat ((pdeSlice3 w sh0 sh1 sh2).testBit k) := by
    intro k; rw [pdeBit_testBit_iff]; cases (pdeSlice3 w sh0 sh1 sh2).testBit k <;> rfl
  unfold p5Nbrs3
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7, hbit 8,
      bs.1, bs.2.1, bs.2.2.1, bs.2.2.2.1, bs.2.2.2.2.1, bs.2.2.2.2.2.1,
      bs.2.2.2.2.2.2.1, bs.2.2.2.2.2.2.2.1, bs.2.2.2.2.2.2.2.2, p5Life_eq_lifeRule]

private theorem pdeStepInner_testBit (w x y : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 3) (hy1 : 1 ≤ y) (hy2 : y ≤ 3) :
    (pdeStepInner w).testBit (5 * y + x) =
      lifeRule (w.testBit (5 * y + x))
        (boolToNat (w.testBit (5 * (y - 1) + (x - 1))) + boolToNat (w.testBit (5 * (y - 1) + x)) +
         boolToNat (w.testBit (5 * (y - 1) + (x + 1))) + boolToNat (w.testBit (5 * y + (x - 1))) +
         boolToNat (w.testBit (5 * y + (x + 1)))       + boolToNat (w.testBit (5 * (y + 1) + (x - 1))) +
         boolToNat (w.testBit (5 * (y + 1) + x))       + boolToNat (w.testBit (5 * (y + 1) + (x + 1)))) := by
  have htb_step : ∀ sh0 sh1 sh2 pos k,
      ((pdeStepCell w sh0 sh1 sh2) <<< pos).testBit k =
        (decide (pos = k) &&
         lifeRule (w.testBit (sh1 + 1))
          (boolToNat (w.testBit sh0) + boolToNat (w.testBit (sh0 + 1)) + boolToNat (w.testBit (sh0 + 2)) +
           boolToNat (w.testBit sh1) +                                    boolToNat (w.testBit (sh1 + 2)) +
           boolToNat (w.testBit sh2) + boolToNat (w.testBit (sh2 + 1)) + boolToNat (w.testBit (sh2 + 2)))) := by
    intro sh0 sh1 sh2 pos k
    rw [pdeStepCell_spec, testBit_boolShift]
  have hcx : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hcy : y = 1 ∨ y = 2 ∨ y = 3 := by omega
  unfold pdeStepInner
  simp only [nat_lor_eq, nat_shl_eq, Nat.testBit_or, htb_step]
  rcases hcx with rfl | rfl | rfl <;> rcases hcy with rfl | rfl | rfl <;>
    simp

private theorem pdeStepInner_mask5x5_eq_step (g : Grid) (x y : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3) (hy1 : 1 ≤ y) (hy2 : y ≤ 3) :
    (pdeStepInner (mask5x5 g)).testBit (5 * y + x) = step g ((x : Int) - 2, (y : Int) - 2) := by
  rw [pdeStepInner_testBit (mask5x5 g) x y hx1 hx2 hy1 hy2,
      testBit_mask5x5_eq g x y (by omega) (by omega),
      testBit_mask5x5_eq g (x - 1) (y - 1) (by omega) (by omega),
      testBit_mask5x5_eq g x (y - 1) (by omega) (by omega),
      testBit_mask5x5_eq g (x + 1) (y - 1) (by omega) (by omega),
      testBit_mask5x5_eq g (x - 1) y (by omega) (by omega),
      testBit_mask5x5_eq g (x + 1) y (by omega) (by omega),
      testBit_mask5x5_eq g (x - 1) (y + 1) (by omega) (by omega),
      testBit_mask5x5_eq g x (y + 1) (by omega) (by omega),
      testBit_mask5x5_eq g (x + 1) (y + 1) (by omega) (by omega)]
  unfold step liveNeighbors coordAdd; dsimp only
  congr 1
  have hx_m : ((x - 1 : Nat) : Int) - 2 = (x : Int) - 2 + -1 := by omega
  have hx_p : ((x + 1 : Nat) : Int) - 2 = (x : Int) - 2 + 1  := by omega
  have hy_m : ((y - 1 : Nat) : Int) - 2 = (y : Int) - 2 + -1 := by omega
  have hy_p : ((y + 1 : Nat) : Int) - 2 = (y : Int) - 2 + 1  := by omega
  have ha0 : (x : Int) - 2 + 0 = (x : Int) - 2 := by omega
  have hb0 : (y : Int) - 2 + 0 = (y : Int) - 2 := by omega
  rw [hx_m, hx_p, hy_m, hy_p, ha0, hb0]; omega

private theorem pdeStepInner_testBit_outside (w k : Nat) (hout : pdeInnerMask5.testBit k = false) :
    (pdeStepInner w).testBit k = false := by
  have hne : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 18 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; cases hout)
  have hsh : ∀ sh0 sh1 sh2 pos, pos ≠ k → ((pdeStepCell w sh0 sh1 sh2) <<< pos).testBit k = false := by
    intro sh0 sh1 sh2 pos hne'; rw [pdeStepCell_spec, testBit_boolShift]; simp [hne']
  unfold pdeStepInner
  simp only [nat_lor_eq, nat_shl_eq, Nat.testBit_or,
             hsh _ _ _ 6 (Ne.symm hne.1), hsh _ _ _ 7 (Ne.symm hne.2.1),
             hsh _ _ _ 8 (Ne.symm hne.2.2.1), hsh _ _ _ 11 (Ne.symm hne.2.2.2.1),
             hsh _ _ _ 12 (Ne.symm hne.2.2.2.2.1), hsh _ _ _ 13 (Ne.symm hne.2.2.2.2.2.1),
             hsh _ _ _ 16 (Ne.symm hne.2.2.2.2.2.2.1), hsh _ _ _ 17 (Ne.symm hne.2.2.2.2.2.2.2.1),
             hsh _ _ _ 18 (Ne.symm hne.2.2.2.2.2.2.2.2), Bool.or_false]

private theorem pdeCheckF2Mask_sound {g : Grid} (hstill : step g = g)
    (fx fy checkMask : Nat) (hfx : fx < 5) (hfy : fy < 5)
    (hcm_lt : checkMask < 2 ^ 25)
    (hcm_safe : ∀ k < 25, checkMask.testBit k = true →
      let x := k % 5; let y := k / 5
      1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3 ∧
      ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
        let nx := x + dx - 1; let ny := y + dy - 1
        (nx ≥ fx + 2 ∨ fx ≥ nx + 2 ∨ ny ≥ fy + 2 ∨ fy ≥ ny + 2) ∨ (1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3))
    (hchk : pdeCheckF2Mask (mask5x5 g) (5 * fy + fx) checkMask = true) :
    IsFragile2 g ((fx : Int) - 2, (fy : Int) - 2) := by
  let f : Coord := ((fx : Int) - 2, (fy : Int) - 2)
  let g1 : Grid := step (flipCell g f)
  let q1 : Nat := (mask5x5 g &&& pdeOuterMask5) ||| pdeStepInner (mask5x5 g ^^^ (1 <<< (5 * fy + fx)))
  have hne : (pdeStepInner q1 &&& checkMask) ≠ (mask5x5 g &&& checkMask) := by
    unfold pdeCheckF2Mask at hchk
    rw [pdeLetS_eq, pdeLetS_eq] at hchk
    simp only [nat_lor_eq, nat_land_eq, nat_xor_eq, nat_shl_eq] at hchk
    intro heq
    change (!Nat.beq (pdeStepInner q1 &&& checkMask) (mask5x5 g &&& checkMask)) = true at hchk
    rw [heq, Nat.beq_refl] at hchk
    cases hchk
  have hex : ∃ k < 25, checkMask.testBit k = true ∧ (pdeStepInner q1).testBit k ≠ (mask5x5 g).testBit k := by
    by_cases h : ∃ k < 25, checkMask.testBit k = true ∧ (pdeStepInner q1).testBit k ≠ (mask5x5 g).testBit k
    · exact h
    · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hk : k < 25
      · cases hcmk : checkMask.testBit k
        · simp
        · simp only [Bool.and_true]
          by_cases he : (pdeStepInner q1).testBit k = (mask5x5 g).testBit k
          · exact he
          · exfalso; exact h ⟨k, hk, hcmk, he⟩
      · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 25 ≤ k)
        have h0 : checkMask.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcm_lt hpow)
        simp [h0]
  rcases hex with ⟨k, hk25, hcmk, hdiff_k⟩
  have hsafe := hcm_safe k hk25 hcmk
  let x := k % 5; let y := k / 5
  have hx1 : 1 ≤ x := hsafe.1; have hx2 : x ≤ 3 := hsafe.2.1
  have hy1 : 1 ≤ y := hsafe.2.2.1; have hy2 : y ≤ 3 := hsafe.2.2.2.1
  have hk_eq : 5 * y + x = k := by omega
  have hq1_at : ∀ nx ny : Nat, nx < 5 → ny < 5 →
      ((nx ≥ fx + 2 ∨ fx ≥ nx + 2 ∨ ny ≥ fy + 2 ∨ fy ≥ ny + 2) ∨ (1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3)) →
      q1.testBit (5 * ny + nx) = g1 ((nx : Int) - 2, (ny : Int) - 2) := by
    intro nx ny hnx hny hok
    have hinner_iff : pdeInnerMask5.testBit (5 * ny + nx) = decide (1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3) := by
      have hcases_x : nx = 0 ∨ nx = 1 ∨ nx = 2 ∨ nx = 3 ∨ nx = 4 := by omega
      have hcases_y : ny = 0 ∨ ny = 1 ∨ ny = 2 ∨ ny = 3 ∨ ny = 4 := by omega
      rcases hcases_x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hcases_y with rfl | rfl | rfl | rfl | rfl <;> rfl
    have houter_iff : pdeOuterMask5.testBit (5 * ny + nx) = !pdeInnerMask5.testBit (5 * ny + nx) := by
      have hcases_x : nx = 0 ∨ nx = 1 ∨ nx = 2 ∨ nx = 3 ∨ nx = 4 := by omega
      have hcases_y : ny = 0 ∨ ny = 1 ∨ ny = 2 ∨ ny = 3 ∨ ny = 4 := by omega
      rcases hcases_x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hcases_y with rfl | rfl | rfl | rfl | rfl <;> rfl
    dsimp only [q1]
    rw [Nat.testBit_or, Nat.testBit_and, houter_iff, hinner_iff]
    by_cases hmid : 1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3
    · have hdt : decide (1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3) = true := decide_eq_true hmid
      rw [hdt]
      simp only [Bool.not_true, Bool.and_false, Bool.false_or]
      rw [← mask5x5_flipCell g fx fy hfx hfy,
          pdeStepInner_mask5x5_eq_step _ nx ny hmid.1 hmid.2.1 hmid.2.2.1 hmid.2.2.2]
    · have hfar : nx ≥ fx + 2 ∨ fx ≥ nx + 2 ∨ ny ≥ fy + 2 ∨ fy ≥ ny + 2 := by
        rcases hok with h | h; exact h; exact absurd h hmid
      have hdf : decide (1 ≤ nx ∧ nx ≤ 3 ∧ 1 ≤ ny ∧ ny ≤ 3) = false := decide_eq_false hmid
      have hout_in : pdeInnerMask5.testBit (5 * ny + nx) = false := by rw [hinner_iff, hdf]
      rw [pdeStepInner_testBit_outside _ _ hout_in, hdf]
      simp only [Bool.not_false, Bool.and_true, Bool.or_false]
      rw [testBit_mask5x5_eq g nx ny hnx hny]
      have hstep_eq : g1 ((nx : Int) - 2, (ny : Int) - 2) = step g ((nx : Int) - 2, (ny : Int) - 2) := by
        unfold g1 step liveNeighbors coordAdd flipCell f; dsimp only
        have hne_c : ∀ a b : Int, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
            ((nx : Int) - 2 + a, (ny : Int) - 2 + b) ≠ ((fx : Int) - 2, (fy : Int) - 2) := by
          intro a b _ _ _ _ h
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega
        have hc0 : ((nx : Int) - 2, (ny : Int) - 2) ≠ ((fx : Int) - 2, (fy : Int) - 2) := by
          intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; omega
        simp only [hc0,
          hne_c (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hne_c (-1) 0    (by omega) (by omega) (by omega) (by omega),
          hne_c (-1) 1    (by omega) (by omega) (by omega) (by omega),
          hne_c 0    (-1) (by omega) (by omega) (by omega) (by omega),
          hne_c 0    1    (by omega) (by omega) (by omega) (by omega),
          hne_c 1    (-1) (by omega) (by omega) (by omega) (by omega),
          hne_c 1    0    (by omega) (by omega) (by omega) (by omega),
          hne_c 1    1    (by omega) (by omega) (by omega) (by omega), ↓reduceIte]
      rw [hstep_eq, hstill]
  rw [← hk_eq, pdeStepInner_testBit q1 x y hx1 hx2 hy1 hy2, testBit_mask5x5_eq g x y (by omega) (by omega)] at hdiff_k
  have hnb := fun dx dy hdx hdy => hq1_at (x + dx - 1) (y + dy - 1) (by omega) (by omega) (hsafe.2.2.2.2 dx dy hdx hdy)
  have h00 := hnb 0 0 (by omega) (by omega)
  have h10 := hnb 1 0 (by omega) (by omega)
  have h20 := hnb 2 0 (by omega) (by omega)
  have h01 := hnb 0 1 (by omega) (by omega)
  have h11 := hnb 1 1 (by omega) (by omega)
  have h21 := hnb 2 1 (by omega) (by omega)
  have h02 := hnb 0 2 (by omega) (by omega)
  have h12 := hnb 1 2 (by omega) (by omega)
  have h22 := hnb 2 2 (by omega) (by omega)
  have sx0 : x + 0 - 1 = x - 1 := by omega
  have sx1 : x + 1 - 1 = x := by omega
  have sx2 : x + 2 - 1 = x + 1 := by omega
  have sy0 : y + 0 - 1 = y - 1 := by omega
  have sy1 : y + 1 - 1 = y := by omega
  have sy2 : y + 2 - 1 = y + 1 := by omega
  rw [sx0, sy0] at h00; rw [sx1, sy0] at h10; rw [sx2, sy0] at h20
  rw [sx0, sy1] at h01; rw [sx1, sy1] at h11; rw [sx2, sy1] at h21
  rw [sx0, sy2] at h02; rw [sx1, sy2] at h12; rw [sx2, sy2] at h22
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22] at hdiff_k
  have hstep2_eq :
      lifeRule (g1 ((x : Int) - 2, (y : Int) - 2))
        (boolToNat (g1 (((x - 1 : Nat) : Int) - 2, ((y - 1 : Nat) : Int) - 2)) +
         boolToNat (g1 ((x : Int) - 2, ((y - 1 : Nat) : Int) - 2)) +
         boolToNat (g1 (((x + 1 : Nat) : Int) - 2, ((y - 1 : Nat) : Int) - 2)) +
         boolToNat (g1 (((x - 1 : Nat) : Int) - 2, (y : Int) - 2)) +
         boolToNat (g1 (((x + 1 : Nat) : Int) - 2, (y : Int) - 2)) +
         boolToNat (g1 (((x - 1 : Nat) : Int) - 2, ((y + 1 : Nat) : Int) - 2)) +
         boolToNat (g1 ((x : Int) - 2, ((y + 1 : Nat) : Int) - 2)) +
         boolToNat (g1 (((x + 1 : Nat) : Int) - 2, ((y + 1 : Nat) : Int) - 2))) =
      step g1 ((x : Int) - 2, (y : Int) - 2) := by
    unfold step liveNeighbors coordAdd; dsimp only; congr 1
    have hx_m : ((x - 1 : Nat) : Int) - 2 = (x : Int) - 2 + -1 := by omega
    have hx_p : ((x + 1 : Nat) : Int) - 2 = (x : Int) - 2 + 1  := by omega
    have hy_m : ((y - 1 : Nat) : Int) - 2 = (y : Int) - 2 + -1 := by omega
    have hy_p : ((y + 1 : Nat) : Int) - 2 = (y : Int) - 2 + 1  := by omega
    have ha0 : (x : Int) - 2 + 0 = (x : Int) - 2 := by omega
    have hb0 : (y : Int) - 2 + 0 = (y : Int) - 2 := by omega
    rw [hx_m, hx_p, hy_m, hy_p, ha0, hb0]; omega
  rw [hstep2_eq] at hdiff_k
  intro heq; apply hdiff_k
  have := congrFun heq ((x : Int) - 2, (y : Int) - 2)
  simpa [evolve, g1, f] using this

private theorem pdeCheckF2Center_imp_mask (w : Nat) (h : pdeCheckF2Center w = true) :
    pdeCheckF2Mask w 12 473536 = true := by
  unfold pdeCheckF2Center at h
  unfold pdeCheckF2Mask
  rw [pdeLetS_eq, pdeLetS_eq] at h ⊢
  have h12 : Nat.shiftLeft 1 12 = 4096 := rfl
  rw [h12]
  generalize hq : Nat.lor (Nat.land w pdeOuterMask5) (pdeStepInner (Nat.xor w 4096)) = q1 at h ⊢
  cases hc : Nat.beq (pdeStepCell q1 6 11 16) (pdeBitU w 12)
  · cases hq2 : Nat.beq (Nat.land (pdeStepInner q1) 473536) (Nat.land w 473536)
    · rfl
    · exfalso
      rw [Nat.beq_eq] at hq2
      have htb := congrArg (fun n => n.testBit 12) hq2
      simp only [nat_land_eq, Nat.testBit_and] at htb
      have h473 : (473536 : Nat).testBit 12 = true := rfl
      rw [h473, Bool.and_true, Bool.and_true] at htb
      have h12_eq := pdeStepInner_testBit q1 2 2 (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at h12_eq
      have hsc := pdeStepCell_spec q1 6 11 16
      simp only [Nat.reduceAdd] at hsc
      rw [pdeBitU_eq, pdeBit_testBit_iff] at hc
      rw [hsc, ← h12_eq, htb] at hc
      cases w.testBit 12 <;> simp [boolToNat] at hc
  · rw [hc] at h; exact h

private theorem pdeCheckF2Center_sound {g : Grid} (hstill : step g = g)
    (h : pdeCheckF2Center (mask5x5 g) = true) : IsFragile2 g (0, 0) :=
  pdeCheckF2Mask_sound hstill 2 2 473536 (by omega) (by omega) (by omega)
    (fun k hk htb => by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd htb (by decide) | (dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun dx dy hdx hdy => by omega⟩))
    (pdeCheckF2Center_imp_mask _ h)

private theorem pdeCheckF2North_sound {g : Grid} (hstill : step g = g)
    (h : pdeCheckF2North (mask5x5 g) = true) : IsFragile2 g (0, -1) :=
  pdeCheckF2Mask_sound hstill 2 1 473088 (by omega) (by omega) (by omega)
    (fun k hk htb => by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd htb (by decide) | (dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun dx dy hdx hdy => by omega⟩)) h

private theorem pdeCheckF2South_sound {g : Grid} (hstill : step g = g)
    (h : pdeCheckF2South (mask5x5 g) = true) : IsFragile2 g (0, 1) :=
  pdeCheckF2Mask_sound hstill 2 3 14784 (by omega) (by omega) (by omega)
    (fun k hk htb => by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd htb (by decide) | (dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun dx dy hdx hdy => by omega⟩)) h

private theorem pdeCheckF2West_sound {g : Grid} (hstill : step g = g)
    (h : pdeCheckF2West (mask5x5 g) = true) : IsFragile2 g (-1, 0) :=
  pdeCheckF2Mask_sound hstill 1 2 405888 (by omega) (by omega) (by omega)
    (fun k hk htb => by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd htb (by decide) | (dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun dx dy hdx hdy => by omega⟩)) h

private theorem pdeCheckF2East_sound {g : Grid} (hstill : step g = g)
    (h : pdeCheckF2East (mask5x5 g) = true) : IsFragile2 g (1, 0) :=
  pdeCheckF2Mask_sound hstill 3 2 202944 (by omega) (by omega) (by omega)
    (fun k hk htb => by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd htb (by decide) | (dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun dx dy hdx hdy => by omega⟩)) h

private theorem pdeCheckLeafShort_le (need w : Nat) (h : pdeCheckLeafShort need w = true) :
    need ≤ (if pdeCheckF2Center w then 2 else 0) +
           (if pdeBit w 7 == 0 && pdeCheckF2North w then 1 else 0) +
           (if pdeBit w 17 == 0 && pdeCheckF2South w then 1 else 0) +
           (if pdeBit w 11 == 0 && pdeCheckF2West w then 1 else 0) +
           (if pdeBit w 13 == 0 && pdeCheckF2East w then 1 else 0) := by
  unfold pdeCheckLeafShort at h
  simp only [pdeLetS_eq, pdeBitU_eq] at h
  split at h
  · rename_i h0; rw [Nat.ble_eq] at h0
    refine Nat.le_trans h0 (Nat.le_trans (show _ ≤ if pdeCheckF2Center w then 2 else 0 by
      cases pdeCheckF2Center w <;> simp) (by omega))
  · split at h
    · rename_i _ h1; rw [Nat.ble_eq] at h1
      refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add
        (show _ ≤ if pdeCheckF2Center w then 2 else 0 by cases pdeCheckF2Center w <;> simp)
        (show _ ≤ if pdeBit w 7 == 0 && pdeCheckF2North w then 1 else 0 by
          cases hb7 : Nat.beq (pdeBit w 7) 0 with
          | false => simp
          | true => cases pdeCheckF2North w with | false => simp | true => simp [Nat.beq_eq.mp hb7])) (by omega))
    · split at h
      · rename_i _ _ h2; rw [Nat.ble_eq] at h2
        refine Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
          (show _ ≤ if pdeCheckF2Center w then 2 else 0 by cases pdeCheckF2Center w <;> simp)
          (show _ ≤ if pdeBit w 7 == 0 && pdeCheckF2North w then 1 else 0 by
            cases hb7 : Nat.beq (pdeBit w 7) 0 with
            | false => simp
            | true => cases pdeCheckF2North w with | false => simp | true => simp [Nat.beq_eq.mp hb7]))
          (show _ ≤ if pdeBit w 17 == 0 && pdeCheckF2South w then 1 else 0 by
            cases hb17 : Nat.beq (pdeBit w 17) 0 with
            | false => simp
            | true => cases pdeCheckF2South w with | false => simp | true => simp [Nat.beq_eq.mp hb17])) (by omega))
      · split at h
        · rename_i _ _ _ h3; rw [Nat.ble_eq] at h3
          refine Nat.le_trans h3 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (show _ ≤ if pdeCheckF2Center w then 2 else 0 by cases pdeCheckF2Center w <;> simp)
            (show _ ≤ if pdeBit w 7 == 0 && pdeCheckF2North w then 1 else 0 by
              cases hb7 : Nat.beq (pdeBit w 7) 0 with
              | false => simp
              | true => cases pdeCheckF2North w with | false => simp | true => simp [Nat.beq_eq.mp hb7]))
            (show _ ≤ if pdeBit w 17 == 0 && pdeCheckF2South w then 1 else 0 by
              cases hb17 : Nat.beq (pdeBit w 17) 0 with
              | false => simp
              | true => cases pdeCheckF2South w with | false => simp | true => simp [Nat.beq_eq.mp hb17]))
            (show _ ≤ if pdeBit w 11 == 0 && pdeCheckF2West w then 1 else 0 by
              cases hb11 : Nat.beq (pdeBit w 11) 0 with
              | false => simp
              | true => cases pdeCheckF2West w with | false => simp | true => simp [Nat.beq_eq.mp hb11])) (by omega))
        · rw [Nat.ble_eq] at h
          refine Nat.le_trans h (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (show _ ≤ if pdeCheckF2Center w then 2 else 0 by cases pdeCheckF2Center w <;> simp)
            (show _ ≤ if pdeBit w 7 == 0 && pdeCheckF2North w then 1 else 0 by
              cases hb7 : Nat.beq (pdeBit w 7) 0 with
              | false => simp
              | true => cases pdeCheckF2North w with | false => simp | true => simp [Nat.beq_eq.mp hb7]))
            (show _ ≤ if pdeBit w 17 == 0 && pdeCheckF2South w then 1 else 0 by
              cases hb17 : Nat.beq (pdeBit w 17) 0 with
              | false => simp
              | true => cases pdeCheckF2South w with | false => simp | true => simp [Nat.beq_eq.mp hb17]))
            (show _ ≤ if pdeBit w 11 == 0 && pdeCheckF2West w then 1 else 0 by
              cases hb11 : Nat.beq (pdeBit w 11) 0 with
              | false => simp
              | true => cases pdeCheckF2West w with | false => simp | true => simp [Nat.beq_eq.mp hb11]))
            (show _ ≤ if pdeBit w 13 == 0 && pdeCheckF2East w then 1 else 0 by
              cases hb13 : Nat.beq (pdeBit w 13) 0 with
              | false => simp
              | true => cases pdeCheckF2East w with | false => simp | true => simp [Nat.beq_eq.mp hb13]))

/-- 将 `mask5x5 g` 按扁平 8 阶段边界参数 `(a, b, c, d, e, f, g_bit, h_bit)` 与 `pdeEmbed3in5 (mask3x3 g (0,0))` 精确分解！ -/
private theorem mask5x5_decomp (g : Grid) :
    let a := boolToNat (g (-1, -2)) ||| (boolToNat (g (0, -2)) <<< 1) ||| (boolToNat (g (1, -2)) <<< 2)
    let b := boolToNat (g (-2, -2)) ||| (boolToNat (g (-2, -1)) <<< 1) ||| (boolToNat (g (-2, 0)) <<< 2)
    let c := boolToNat (g (2, -2))  ||| (boolToNat (g (2, -1)) <<< 1)  ||| (boolToNat (g (2, 0)) <<< 2)
    let d := boolToNat (g (-2, 1))
    let e := boolToNat (g (2, 1))
    let f := boolToNat (g (-1, 2))  ||| (boolToNat (g (0, 2)) <<< 1) ||| (boolToNat (g (1, 2)) <<< 2)
    let gb := boolToNat (g (-2, 2))
    let hb := boolToNat (g (2, 2))
    let w0 := pdeEmbed3in5 (mask3x3 g (0, 0))
    let wA := Nat.lor w0 (Nat.lor (Nat.shiftLeft (Nat.land a 1) 1)
                (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight a 1) 1) 2)
                         (Nat.shiftLeft (Nat.land (Nat.shiftRight a 2) 1) 3)))
    let wB := Nat.lor wA (Nat.lor (Nat.land b 1)
                (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight b 1) 1) 5)
                         (Nat.shiftLeft (Nat.land (Nat.shiftRight b 2) 1) 10)))
    let wC := Nat.lor wB (Nat.lor (Nat.shiftLeft (Nat.land c 1) 4)
                (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight c 1) 1) 9)
                         (Nat.shiftLeft (Nat.land (Nat.shiftRight c 2) 1) 14)))
    let wD := Nat.lor wC (Nat.shiftLeft d 15)
    let wE := Nat.lor wD (Nat.shiftLeft e 19)
    let wF := Nat.lor wE (Nat.lor (Nat.shiftLeft (Nat.land f 1) 21)
                (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight f 1) 1) 22)
                         (Nat.shiftLeft (Nat.land (Nat.shiftRight f 2) 1) 23)))
    let wG := Nat.lor wF (Nat.shiftLeft gb 20)
    let wH := Nat.lor wG (Nat.shiftLeft hb 24)
    a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 2 ∧ e < 2 ∧ f < 8 ∧ gb < 2 ∧ hb < 2 ∧
    wH = mask5x5 g ∧
    pdeIsSL wA 1 6 11  = pdeIsSL (mask5x5 g) 1 6 11 ∧
    pdeIsSL wB 0 5 10  = pdeIsSL (mask5x5 g) 0 5 10 ∧
    pdeIsSL wC 2 7 12  = pdeIsSL (mask5x5 g) 2 7 12 ∧
    pdeIsSL wD 5 10 15 = pdeIsSL (mask5x5 g) 5 10 15 ∧
    pdeIsSL wE 7 12 17 = pdeIsSL (mask5x5 g) 7 12 17 ∧
    pdeIsSL wF 11 16 21 = pdeIsSL (mask5x5 g) 11 16 21 ∧
    pdeIsSL wG 10 15 20 = pdeIsSL (mask5x5 g) 10 15 20 ∧
    pdeIsSL wH 12 17 22 = pdeIsSL (mask5x5 g) 12 17 22 := by
  have hb3 := pdeBit_mask3x3 g (0, 0)
  have hc : ∀ dx dy : Int, coordAdd (0, 0) (dx, dy) = (dx, dy) := fun dx dy => by
    unfold coordAdd; apply Prod.ext <;> omega
  simp only [hc] at hb3
  have h1 : ∀ u v w : Bool,
      let x := boolToNat u ||| (boolToNat v <<< 1) ||| (boolToNat w <<< 2)
      x < 8 ∧ (x &&& 1) = boolToNat u ∧ ((x >>> 1) &&& 1) = boolToNat v ∧ ((x >>> 2) &&& 1) = boolToNat w := by
    intro u v w; cases u <;> cases v <;> cases w <;> decide
  have ha := h1 (g (-1, -2)) (g (0, -2)) (g (1, -2))
  have hb := h1 (g (-2, -2)) (g (-2, -1)) (g (-2, 0))
  have hc' := h1 (g (2, -2)) (g (2, -1)) (g (2, 0))
  have hd : boolToNat (g (-2, 1)) < 2 := by cases g (-2, 1) <;> decide
  have he : boolToNat (g (2, 1)) < 2 := by cases g (2, 1) <;> decide
  have hf := h1 (g (-1, 2)) (g (0, 2)) (g (1, 2))
  have hgb : boolToNat (g (-2, 2)) < 2 := by cases g (-2, 2) <;> decide
  have hhb : boolToNat (g (2, 2)) < 2 := by cases g (2, 2) <;> decide
  dsimp only
  simp only [nat_lor_eq, nat_land_eq, nat_shl_eq, nat_shr_eq]
  rw [ha.2.1, ha.2.2.1, ha.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2, hc'.2.1, hc'.2.2.1, hc'.2.2.2,
      hf.2.1, hf.2.2.1, hf.2.2.2]
  have hw0 : pdeEmbed3in5 (mask3x3 g (0, 0)) =
      (boolToNat (g (-1, -1)) <<< 6)  ||| ((boolToNat (g (0, -1)) <<< 7)  ||| ((boolToNat (g (1, -1)) <<< 8)  |||
      ((boolToNat (g (-1,  0)) <<< 11) ||| ((boolToNat (g (0,  0)) <<< 12) ||| ((boolToNat (g (1,  0)) <<< 13) |||
      ((boolToNat (g (-1,  1)) <<< 16) ||| ((boolToNat (g (0,  1)) <<< 17) ||| (boolToNat (g (1,  1)) <<< 18)))))))) := by
    unfold pdeEmbed3in5
    simp only [nat_lor_eq, nat_shl_eq, pdeBitU_eq]
    rw [hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2.1,
        hb3.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2.2.2]
  rw [hw0]
  have h0tb : ∀ (b : Bool) (idx : Nat), (boolToNat b).testBit idx = (decide (0 = idx) && b) :=
    fun b idx => by simpa [Nat.shiftLeft_zero] using testBit_boolShift b 0 idx
  have hwH :
      ((((((((((boolToNat (g (-1, -1)) <<< 6 ||| (boolToNat (g (0, -1)) <<< 7 ||| (boolToNat (g (1, -1)) <<< 8 |||
        (boolToNat (g (-1, 0)) <<< 11 ||| (boolToNat (g (0, 0)) <<< 12 ||| (boolToNat (g (1, 0)) <<< 13 |||
        (boolToNat (g (-1, 1)) <<< 16 ||| (boolToNat (g (0, 1)) <<< 17 ||| boolToNat (g (1, 1)) <<< 18)))))))) |||
        (boolToNat (g (-1, -2)) <<< 1 ||| (boolToNat (g (0, -2)) <<< 2 ||| boolToNat (g (1, -2)) <<< 3))) |||
        (boolToNat (g (-2, -2)) ||| (boolToNat (g (-2, -1)) <<< 5 ||| boolToNat (g (-2, 0)) <<< 10))) |||
        (boolToNat (g (2, -2)) <<< 4 ||| (boolToNat (g (2, -1)) <<< 9 ||| boolToNat (g (2, 0)) <<< 14))) |||
        boolToNat (g (-2, 1)) <<< 15) |||
        boolToNat (g (2, 1)) <<< 19) |||
        (boolToNat (g (-1, 2)) <<< 21 ||| (boolToNat (g (0, 2)) <<< 22 ||| boolToNat (g (1, 2)) <<< 23))) |||
        boolToNat (g (-2, 2)) <<< 20) |||
        boolToNat (g (2, 2)) <<< 24)) = mask5x5 g := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 25
    · have hm := testBit_mask5x5_eq g (k % 5) (k / 5) (Nat.mod_lt _ (by omega)) (by omega)
      have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
      rw [hk_eq] at hm; rw [hm]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
          k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.testBit_or, testBit_boolShift, h0tb] <;> simp
    · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 25 ≤ k)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask5x5_lt g) hpow)]
      have hne_lt : ∀ p : Nat, p < 25 → decide (p = k) = false := fun p hp => decide_eq_false (by omega)
      simp only [Nat.testBit_or, testBit_boolShift, h0tb]
      simp [hne_lt]
  have hsl_eq : ∀ (w' : Nat) (sh0 sh1 sh2 : Nat),
      (∀ i ∈ [sh0, sh0 + 1, sh0 + 2, sh1, sh1 + 1, sh1 + 2, sh2, sh2 + 1, sh2 + 2],
        w'.testBit i = (mask5x5 g).testBit i) →
      pdeIsSL w' sh0 sh1 sh2 = pdeIsSL (mask5x5 g) sh0 sh1 sh2 := by
    intro w' sh0 sh1 sh2 hall
    unfold pdeIsSL
    rw [pdeSlice3_eq_of_bits w' (mask5x5 g) sh0 sh1 sh2
      (hall _ (by simp)) (hall _ (by simp)) (hall _ (by simp))
      (hall _ (by simp)) (hall _ (by simp)) (hall _ (by simp))
      (hall _ (by simp)) (hall _ (by simp)) (hall _ (by simp))]
  refine ⟨ha.1, hb.1, hc'.1, hd, he, hf.1, hgb, hhb, hwH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [hwH]
    | (apply hsl_eq; intro i hi
       rw [← hwH]
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp only [Nat.testBit_or, testBit_boolShift, h0tb] <;> simp)

section Phi2Classical
open Classical

/-- 规范活中心情形（`mask3x3 g (0, 0) ∈ liveCanons16`）：直接由扁平 8 阶段并行证书导出逐点不等式！ -/
private theorem phi2_live_origin_canon {g : Grid} (hstill : step g = g)
    (hmem : liveCanons16.contains (mask3x3 g (0, 0)) = true) :
    2 ≤ 2 * (if IsFragile2 g (0, 0) then (1 : Int) else 0) +
        (if g (0, -1) = false ∧ IsFragile2 g (0, -1) then (1 : Int) else 0) +
        (if g (0,  1) = false ∧ IsFragile2 g (0,  1) then (1 : Int) else 0) +
        (if g (-1, 0) = false ∧ IsFragile2 g (-1, 0) then (1 : Int) else 0) +
        (if g ( 1, 0) = false ∧ IsFragile2 g ( 1, 0) then (1 : Int) else 0) +
        phi2EdgeFlowMask (mask3x3 g (0, 0)) := by
  rcases checkLive_of_mem hmem with ⟨need, hneed_eq, hchk⟩
  rcases mask5x5_decomp g with
    ⟨ha, hb, hc, hd, he, hf, hgb, hhb, hwH, hslA, hslB, hslC, hslD, hslE, hslF, hslG, hslH⟩
  have sA := hchk _ ha
  unfold pdePhA at sA; rw [pdeLetS_eq, hslA, pdeIsSL_mask5x5_of_stillLife hstill 2 1 (by omega) (by omega) (by omega) (by omega)] at sA
  dsimp only at sA
  have sB := pdeAllNat_true _ _ sA _ hb
  unfold pdePhB at sB; rw [pdeLetS_eq, hslB, pdeIsSL_mask5x5_of_stillLife hstill 1 1 (by omega) (by omega) (by omega) (by omega)] at sB
  dsimp only at sB
  have sC := pdeAllNat_true _ _ sB _ hc
  unfold pdePhC at sC; rw [pdeLetS_eq, hslC, pdeIsSL_mask5x5_of_stillLife hstill 3 1 (by omega) (by omega) (by omega) (by omega)] at sC
  dsimp only at sC
  have sD := pdeAllNat_true _ _ sC _ hd
  unfold pdePhD at sD; rw [pdeLetS_eq, hslD, pdeIsSL_mask5x5_of_stillLife hstill 1 2 (by omega) (by omega) (by omega) (by omega)] at sD
  dsimp only at sD
  have sE := pdeAllNat_true _ _ sD _ he
  unfold pdePhE at sE; rw [pdeLetS_eq, hslE, pdeIsSL_mask5x5_of_stillLife hstill 3 2 (by omega) (by omega) (by omega) (by omega)] at sE
  dsimp only at sE
  have sF := pdeAllNat_true _ _ sE _ hf
  unfold pdePhF at sF; rw [pdeLetS_eq, hslF, pdeIsSL_mask5x5_of_stillLife hstill 2 3 (by omega) (by omega) (by omega) (by omega)] at sF
  dsimp only at sF
  have sG := pdeAllNat_true _ _ sF _ hgb
  unfold pdePhG at sG; rw [pdeLetS_eq, hslG, pdeIsSL_mask5x5_of_stillLife hstill 1 3 (by omega) (by omega) (by omega) (by omega)] at sG
  dsimp only at sG
  have sH := pdeAllNat_true _ _ sG _ hhb
  unfold pdePhH at sH; rw [pdeLetS_eq, hslH, pdeIsSL_mask5x5_of_stillLife hstill 3 3 (by omega) (by omega) (by omega) (by omega)] at sH
  dsimp only at sH
  rw [hwH] at sH
  have sH' := pdeCheckLeafShort_le need (mask5x5 g) sH
  have sH_int := Int.ofNat_le.mpr sH'
  simp only [Int.natCast_add] at sH_int
  have hb4 : ((if pdeCheckF2Center (mask5x5 g) then 2 else 0 : Nat) : Int) ≤
      2 * (if IsFragile2 g (0, 0) then (1 : Int) else 0) := by
    cases h : pdeCheckF2Center (mask5x5 g)
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [pdeCheckF2Center_sound hstill h]
  have hN : ((if pdeBit (mask5x5 g) 7 == 0 && pdeCheckF2North (mask5x5 g) then 1 else 0 : Nat) : Int) ≤
      (if g (0, -1) = false ∧ IsFragile2 g (0, -1) then (1 : Int) else 0) := by
    have hbit : pdeBit (mask5x5 g) 7 = boolToNat (g (0, -1)) := pdeBit_mask5x5 g 2 1 (by omega) (by omega)
    rw [hbit]
    cases hg : g (0, -1) <;> cases hf2 : pdeCheckF2North (mask5x5 g) <;> simp [boolToNat]
    · split <;> omega
    · simp [pdeCheckF2North_sound hstill hf2]
  have hS : ((if pdeBit (mask5x5 g) 17 == 0 && pdeCheckF2South (mask5x5 g) then 1 else 0 : Nat) : Int) ≤
      (if g (0, 1) = false ∧ IsFragile2 g (0, 1) then (1 : Int) else 0) := by
    have hbit : pdeBit (mask5x5 g) 17 = boolToNat (g (0, 1)) := pdeBit_mask5x5 g 2 3 (by omega) (by omega)
    rw [hbit]
    cases hg : g (0, 1) <;> cases hf2 : pdeCheckF2South (mask5x5 g) <;> simp [boolToNat]
    · split <;> omega
    · simp [pdeCheckF2South_sound hstill hf2]
  have hW : ((if pdeBit (mask5x5 g) 11 == 0 && pdeCheckF2West (mask5x5 g) then 1 else 0 : Nat) : Int) ≤
      (if g (-1, 0) = false ∧ IsFragile2 g (-1, 0) then (1 : Int) else 0) := by
    have hbit : pdeBit (mask5x5 g) 11 = boolToNat (g (-1, 0)) := pdeBit_mask5x5 g 1 2 (by omega) (by omega)
    rw [hbit]
    cases hg : g (-1, 0) <;> cases hf2 : pdeCheckF2West (mask5x5 g) <;> simp [boolToNat]
    · split <;> omega
    · simp [pdeCheckF2West_sound hstill hf2]
  have hE : ((if pdeBit (mask5x5 g) 13 == 0 && pdeCheckF2East (mask5x5 g) then 1 else 0 : Nat) : Int) ≤
      (if g (1, 0) = false ∧ IsFragile2 g (1, 0) then (1 : Int) else 0) := by
    have hbit : pdeBit (mask5x5 g) 13 = boolToNat (g (1, 0)) := pdeBit_mask5x5 g 3 2 (by omega) (by omega)
    rw [hbit]
    cases hg : g (1, 0) <;> cases hf2 : pdeCheckF2East (mask5x5 g) <;> simp [boolToNat]
    · split <;> omega
    · simp [pdeCheckF2East_sound hstill hf2]
  have hsum_le : (need : Int) ≤
      2 * (if IsFragile2 g (0, 0) then (1 : Int) else 0) +
      (if g (0, -1) = false ∧ IsFragile2 g (0, -1) then (1 : Int) else 0) +
      (if g (0,  1) = false ∧ IsFragile2 g (0,  1) then (1 : Int) else 0) +
      (if g (-1, 0) = false ∧ IsFragile2 g (-1, 0) then (1 : Int) else 0) +
      (if g ( 1, 0) = false ∧ IsFragile2 g ( 1, 0) then (1 : Int) else 0) :=
    Int.le_trans sH_int (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add hb4 hN) hS) hW) hE)
  omega

private theorem step_shift_left (h : Grid) (p r : Coord) :
    step (fun u => h (coordAdd p u)) r = step h (coordAdd p r) := by
  have htr : (fun u => h (coordAdd p u)) = translate p h := by
    funext u; unfold translate coordAdd; congr 1; apply Prod.ext <;> omega
  rw [htr]
  have hev := evolve_translate p h 1 r
  simp only [evolve] at hev
  rw [hev]
  congr 1; unfold coordAdd; apply Prod.ext <;> omega

/-- `IsFragile2` 在平移与 `D₄` 对称下的严格等变性。 -/
private theorem isFragile2_d4_translate (g : Grid) (p q : Coord) (s : D4) :
    IsFragile2 (fun r => g (coordAdd p (s.apply r))) q ↔ IsFragile2 g (coordAdd p (s.apply q)) := by
  let g' : Grid := fun r => g (coordAdd p (s.apply r))
  have hstep_tr : ∀ (h : Grid) (r : Coord),
      step (fun u => h (coordAdd p (s.apply u))) r = step h (coordAdd p (s.apply r)) := by
    intro h r
    have h1 := D4.step_d4_equivariant s (fun u => h (coordAdd p u)) r
    exact h1.trans (step_shift_left h p (s.apply r))
  have hflip : flipCell g' q = fun r => flipCell g (coordAdd p (s.apply q)) (coordAdd p (s.apply r)) := by
    funext r; unfold flipCell g'
    by_cases h : r = q
    · subst h; simp
    · have hne : coordAdd p (s.apply r) ≠ coordAdd p (s.apply q) := by
        intro heq; apply h
        have hs : s.apply r = s.apply q := by
          rcases p with ⟨px, py⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          simp only [coordAdd] at h1 h2
          exact Prod.ext (by omega) (by omega)
        have := congrArg s.inv.apply hs
        rwa [D4.apply_inv_left, D4.apply_inv_left] at this
      simp [h, hne]
  have hev2 : ∀ r, evolve (flipCell g' q) 2 r =
      evolve (flipCell g (coordAdd p (s.apply q))) 2 (coordAdd p (s.apply r)) := by
    intro r
    simp only [evolve]
    rw [hflip]
    have hs1 : step (fun u => flipCell g (coordAdd p (s.apply q)) (coordAdd p (s.apply u))) =
        fun u => step (flipCell g (coordAdd p (s.apply q))) (coordAdd p (s.apply u)) := by
      funext u; exact hstep_tr _ u
    rw [hs1, hstep_tr]
  constructor
  · intro hne heq; apply hne; funext r
    rw [hev2 r, heq]
  · intro hne heq; apply hne; funext u
    let r := s.inv.apply (coordSub u p)
    have hru : coordAdd p (s.apply r) = u := by
      dsimp only [r]; rw [D4.apply_inv_right]
      rcases u with ⟨ux, uy⟩; rcases p with ⟨px, py⟩
      unfold coordAdd coordSub; apply Prod.ext <;> omega
    have h1 := congrFun heq r
    rw [hev2 r, hru] at h1
    simpa [g', hru] using h1

/-- 正交 `Dead_F2 → Live` 定向脆弱度流（分母 `2`，流值属于 `{-1, 0, +1}`）：
    若 `p` 是 `Dead_F2` 且邻格 `q` 是 `Live`，则 `p` 向 `q` 输送 `+1`（即 `+1/2`）。 -/
private noncomputable def phi2DirE (g : Grid) (p : Coord) : Int :=
  (if g p = false ∧ IsFragile2 g p ∧ g (p.1 + 1, p.2) = true then 1 else 0) -
  (if g (p.1 + 1, p.2) = false ∧ IsFragile2 g (p.1 + 1, p.2) ∧ g p = true then 1 else 0)

private noncomputable def phi2DirN (g : Grid) (p : Coord) : Int :=
  (if g p = false ∧ IsFragile2 g p ∧ g (p.1, p.2 + 1) = true then 1 else 0) -
  (if g (p.1, p.2 + 1) = false ∧ IsFragile2 g (p.1, p.2 + 1) ∧ g p = true then 1 else 0)

private theorem phi2Dir_bounds (g : Grid) (p : Coord) :
    (-1 ≤ phi2DirE g p ∧ phi2DirE g p ≤ 1) ∧
    (-1 ≤ phi2DirN g p ∧ phi2DirN g p ≤ 1) := by
  unfold phi2DirE phi2DirN
  constructor <;> (split <;> split <;> omega)

private theorem pde_ite_int_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Int) else 0) = (if Q then (1 : Int) else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private theorem phi2_pointwise_le (g : Grid) (hstill : step g = g) (p : Coord) :
    2 * (if g p = true then (1 : Int) else 0) - 2 * (if IsFragile2 g p then (1 : Int) else 0) ≤
      (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
      (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
      (phi2DirE g (p.1 - 1, p.2) - phi2DirE g p) +
      (phi2DirN g (p.1, p.2 - 1) - phi2DirN g p) := by
  have hef_diff :
      phi2EdgeFlowMask (mask3x3 g p) =
      (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
      (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) := by
    unfold phi2EdgeFlowMask
    rw [stripL_eq_stripR_left g p, stripT_eq_stripB_down g p]; omega
  rw [← hef_diff]
  rcases p with ⟨px, py⟩
  have hdir_id :
      (phi2DirE g (px - 1, py) - phi2DirE g (px, py)) +
      (phi2DirN g (px, py - 1) - phi2DirN g (px, py)) =
      (if g (px, py) = true then
        (if g (px - 1, py) = false ∧ IsFragile2 g (px - 1, py) then (1 : Int) else 0) +
        (if g (px + 1, py) = false ∧ IsFragile2 g (px + 1, py) then (1 : Int) else 0) +
        (if g (px, py - 1) = false ∧ IsFragile2 g (px, py - 1) then (1 : Int) else 0) +
        (if g (px, py + 1) = false ∧ IsFragile2 g (px, py + 1) then (1 : Int) else 0)
       else 0) -
      (if g (px, py) = false ∧ IsFragile2 g (px, py) then
        (if g (px - 1, py) = true then (1 : Int) else 0) +
        (if g (px + 1, py) = true then (1 : Int) else 0) +
        (if g (px, py - 1) = true then (1 : Int) else 0) +
        (if g (px, py + 1) = true then (1 : Int) else 0)
       else 0) := by
    unfold phi2DirE phi2DirN
    have hx1 : px - 1 + 1 = px := by omega
    have hy1 : py - 1 + 1 = py := by omega
    rw [hx1, hy1]
    cases g (px, py) <;> by_cases hfp : IsFragile2 g (px, py) <;>
      simp [hfp] <;> omega
  have hadd : phi2EdgeFlowMask (mask3x3 g (px, py)) + (phi2DirE g (px - 1, py) - phi2DirE g (px, py)) +
      (phi2DirN g (px, py - 1) - phi2DirN g (px, py)) =
      phi2EdgeFlowMask (mask3x3 g (px, py)) +
      ((phi2DirE g (px - 1, py) - phi2DirE g (px, py)) +
       (phi2DirN g (px, py - 1) - phi2DirN g (px, py))) := by omega
  rw [hadd, hdir_id]
  have hbm := pdeBit_mask3x3 g (px, py)
  have hv := stillLife_valid3x3 hstill (px, py)
  cases hgp : g (px, py) with
  | false =>
    have hc0 : pdeBit (mask3x3 g (px, py)) 4 = 0 := by rw [hbm.2.2.2.2.2.1, hgp]; rfl
    have hd := phi2_dead_local_mask (mask3x3 g (px, py)) hbm.1 hv hc0
    have h1 := hbm.2.2.1; have h3 := hbm.2.2.2.2.1; have h5 := hbm.2.2.2.2.2.2.1; have h7 := hbm.2.2.2.2.2.2.2.2.1
    have c1 : coordAdd (px, py) (0, -1) = (px, py - 1) := by unfold coordAdd; apply Prod.ext <;> omega
    have c3 : coordAdd (px, py) (-1, 0) = (px - 1, py) := by unfold coordAdd; apply Prod.ext <;> omega
    have c5 : coordAdd (px, py) (1, 0)  = (px + 1, py) := by unfold coordAdd; apply Prod.ext <;> omega
    have c7 : coordAdd (px, py) (0, 1)  = (px, py + 1) := by unfold coordAdd; apply Prod.ext <;> omega
    rw [c1] at h1; rw [c3] at h3; rw [c5] at h5; rw [c7] at h7
    rw [h1, h3, h5, h7] at hd
    have hbn_int : ∀ b : Bool, (boolToNat b : Int) = if b = true then (1 : Int) else 0 := fun b => by
      cases b <;> rfl
    have hd1 := hd.1
    have hd2 := hd.2
    simp only [Int.natCast_add, hbn_int] at hd2
    by_cases hfp : IsFragile2 g (px, py)
    · simp only [hfp, and_self, ↓reduceIte, Bool.false_eq_true]
      omega
    · simp only [hfp, and_false, ↓reduceIte, Bool.false_eq_true]
      omega
  | true =>
    have hc1 : pdeBit (mask3x3 g (px, py)) 4 = 1 := by rw [hbm.2.2.2.2.2.1, hgp]; rfl
    have hcov := pdeAllPow2_true 9 0 _ all_live_valid3x3_d4_covered (mask3x3 g (px, py)) (Nat.zero_le _) hbm.1
    simp only [hv, hc1, Bool.not_true, Bool.false_or] at hcov
    rcases List.any_eq_true.mp hcov with ⟨s, _, hcanon⟩
    let g' : Grid := fun q => g (coordAdd (px, py) (s.apply q))
    have hstill' : step g' = g' := by
      funext r
      have h1 := D4.step_d4_equivariant s (fun u => g (coordAdd (px, py) u)) r
      have h2 := step_shift_left g (px, py) (s.apply r)
      calc step g' r = step g (coordAdd (px, py) (s.apply r)) := h1.trans h2
        _ = g (coordAdd (px, py) (s.apply r)) := congrFun hstill _
    have hm' : mask3x3 g' (0, 0) = d4Mask3 s (mask3x3 g (px, py)) := mask3x3_d4_translate g (px, py) s
    have hmem' : liveCanons16.contains (mask3x3 g' (0, 0)) = true := by rw [hm']; exact hcanon
    have hbase := phi2_live_origin_canon hstill' hmem'
    have hef_eq : phi2EdgeFlowMask (mask3x3 g' (0, 0)) = phi2EdgeFlowMask (mask3x3 g (px, py)) := by
      rw [hm']; exact phi2EdgeFlowMask_d4_inv s (mask3x3 g (px, py)) hbm.1
    rw [hef_eq] at hbase
    have hf0 : IsFragile2 g' (0, 0) ↔ IsFragile2 g (px, py) := by
      have h := isFragile2_d4_translate g (px, py) (0, 0) s
      have hs0 : s.apply (0, 0) = (0, 0) := by cases s <;> rfl
      simpa [g', hs0, coordAdd_zero] using h
    have hfnbr : ∀ q : Coord,
        (g' q = false ∧ IsFragile2 g' q) ↔
        (g (coordAdd (px, py) (s.apply q)) = false ∧ IsFragile2 g (coordAdd (px, py) (s.apply q))) :=
      fun q => and_congr Iff.rfl (isFragile2_d4_translate g (px, py) q s)
    have hortho_sum :
        (if g' (0, -1) = false ∧ IsFragile2 g' (0, -1) then (1 : Int) else 0) +
        (if g' (0,  1) = false ∧ IsFragile2 g' (0,  1) then (1 : Int) else 0) +
        (if g' (-1, 0) = false ∧ IsFragile2 g' (-1, 0) then (1 : Int) else 0) +
        (if g' ( 1, 0) = false ∧ IsFragile2 g' ( 1, 0) then (1 : Int) else 0) =
        (if g (px - 1, py) = false ∧ IsFragile2 g (px - 1, py) then (1 : Int) else 0) +
        (if g (px + 1, py) = false ∧ IsFragile2 g (px + 1, py) then (1 : Int) else 0) +
        (if g (px, py - 1) = false ∧ IsFragile2 g (px, py - 1) then (1 : Int) else 0) +
        (if g (px, py + 1) = false ∧ IsFragile2 g (px, py + 1) then (1 : Int) else 0) := by
      rw [pde_ite_int_congr (hfnbr (0, -1)), pde_ite_int_congr (hfnbr (0, 1)),
          pde_ite_int_congr (hfnbr (-1, 0)), pde_ite_int_congr (hfnbr (1, 0))]
      have hm1 : px + -1 = px - 1 := by omega
      have hm2 : py + -1 = py - 1 := by omega
      cases s <;>
        simp only [D4.apply, coordAdd, Int.add_zero, Int.neg_neg, Int.reduceNeg, hm1, hm2] <;>
        omega
    rw [pde_ite_int_congr hf0] at hbase
    simp only [↓reduceIte, Bool.true_eq_false, false_and, Int.sub_zero]
    omega

/-- **主定理 2A（里程碑 4-权分母-2 普遍静物 2 步脆弱度锐下界 `φ₂(S) ≥ 1 · ρ(S)` — 零周期性！）**：
    对 `ℤ²` 上**任意**静物 `g`（`step g = g`，无论有限、周期、准晶体或多晶泡沫）与任意盒 `[-N, N]²`：
    `|S ∩ B_N| ≤ |F₂(S) ∩ B_N| + 4 * (2*N + 1)`！ -/
theorem stillLife_fragile2_ge_live_box (g : Grid) (hstill : step g = g) (N : Nat) :
    countInBox (fun p => g p = true) N ≤
      countInBox (IsFragile2 g) N + 4 * (2 * N + 1) := by
  have hsum := pde_sumBox2D_le _ _ N (fun p _ => phi2_pointwise_le g hstill p)
  rw [pde_sumBox2D_sub, pde_sumBox2D_mul_const, pde_sumBox2D_mul_const,
      pde_sumBox2D_ind_eq_countInBox, pde_sumBox2D_ind_eq_countInBox_cl] at hsum
  have hrhs_split :
      sumBox2D (fun p =>
        (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
        (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
        (phi2DirE g (p.1 - 1, p.2) - phi2DirE g p) +
        (phi2DirN g (p.1, p.2 - 1) - phi2DirN g p)) N =
      sumBox2D (fun p => phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) N +
      sumBox2D (fun p => phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) N +
      sumBox2D (fun p => (-(phi2DirE g p)) - (-(phi2DirE g (p.1 - 1, p.2)))) N +
      sumBox2D (fun p => (-(phi2DirN g p)) - (-(phi2DirN g (p.1, p.2 - 1)))) N := by
    have heq :
        (fun p : Coord =>
          (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
          (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
          (phi2DirE g (p.1 - 1, p.2) - phi2DirE g p) +
          (phi2DirN g (p.1, p.2 - 1) - phi2DirN g p)) =
        (fun p : Coord =>
          (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
          (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
          ((-(phi2DirE g p)) - (-(phi2DirE g (p.1 - 1, p.2)))) +
          ((-(phi2DirN g p)) - (-(phi2DirN g (p.1, p.2 - 1))))) := by funext p; omega
    rw [heq, pde_sumBox2D_add, pde_sumBox2D_add, pde_sumBox2D_add]
  rw [hrhs_split] at hsum
  have h1 := (pde_sumBox2D_diff_x_bounds (fun q => phi2StripVal (stripR (mask3x3 g q))) 1 N
    (fun q => phi2StripVal_bound _)).2
  have h2 := (pde_sumBox2D_diff_y_bounds (fun q => phi2StripVal (stripB (mask3x3 g q))) 1 N
    (fun q => phi2StripVal_bound _)).2
  have h3 := (pde_sumBox2D_diff_x_bounds (fun q => -(phi2DirE g q)) 1 N
    (fun q => by have := (phi2Dir_bounds g q).1; omega)).2
  have h4 := (pde_sumBox2D_diff_y_bounds (fun q => -(phi2DirN g q)) 1 N
    (fun q => by have := (phi2Dir_bounds g q).2; omega)).2
  omega

/-- **主定理 2B（任意有限静物零边界误差精确 2 步脆弱度定理 `|F₂(S)| ≥ |S|`）**：
    对任意支撑于 `[-R, R]²` 内的有限静物 `g` 与任意 `N ≥ R + 3`，
    全部边流与定向流在 `[-N, N]²` 边界处严格为零，从而有**零边界误差**精确不等式：
    `|F₂(S) ∩ B_N| ≥ |S ∩ B_N|`！ -/
theorem stillLife_finite_fragile2_ge_live (g : Grid) (hstill : step g = g)
    (R N : Nat) (hsupp : ∀ p : Coord, ¬ InBox R p → g p = false) (hN : N ≥ R + 3) :
    countInBox (fun p => g p = true) N ≤ countInBox (IsFragile2 g) N := by
  have hdead : ∀ x y : Int, (x > (R : Int) ∨ x < -(R : Int) ∨ y > (R : Int) ∨ y < -(R : Int)) →
      g (x, y) = false := fun x y h => hsupp (x, y) (by simp only [InBox]; omega)
  have hmask0 : ∀ x y : Int, (x ≥ (R : Int) + 2 ∨ x ≤ -((R : Int) + 2) ∨ y ≥ (R : Int) + 2 ∨ y ≤ -((R : Int) + 2)) →
      mask3x3 g (x, y) = 0 := by
    intro x y hout
    have hnb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → g (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy _ _ _ _; apply hdead; dsimp only; omega
    unfold mask3x3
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
  have hsum := pde_sumBox2D_le _ _ N (fun p _ => phi2_pointwise_le g hstill p)
  rw [pde_sumBox2D_sub, pde_sumBox2D_mul_const, pde_sumBox2D_mul_const,
      pde_sumBox2D_ind_eq_countInBox, pde_sumBox2D_ind_eq_countInBox_cl] at hsum
  have hrhs_zero :
      sumBox2D (fun p =>
        (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
        (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
        (phi2DirE g (p.1 - 1, p.2) - phi2DirE g p) +
        (phi2DirN g (p.1, p.2 - 1) - phi2DirN g p)) N = 0 := by
    have heq :
        (fun p : Coord =>
          (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
          (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
          (phi2DirE g (p.1 - 1, p.2) - phi2DirE g p) +
          (phi2DirN g (p.1, p.2 - 1) - phi2DirN g p)) =
        (fun p : Coord =>
          (phi2StripVal (stripR (mask3x3 g p)) - phi2StripVal (stripR (mask3x3 g (p.1 - 1, p.2)))) +
          (phi2StripVal (stripB (mask3x3 g p)) - phi2StripVal (stripB (mask3x3 g (p.1, p.2 - 1)))) +
          ((-(phi2DirE g p)) - (-(phi2DirE g (p.1 - 1, p.2)))) +
          ((-(phi2DirN g p)) - (-(phi2DirN g (p.1, p.2 - 1))))) := by funext p; omega
    rw [heq, pde_sumBox2D_add, pde_sumBox2D_add, pde_sumBox2D_add,
        pde_sumBox2D_diff_x, pde_sumBox2D_diff_y, pde_sumBox2D_diff_x, pde_sumBox2D_diff_y]
    have hE0 : ∀ x y : Int, (x ≥ (N : Int) ∨ x ≤ -(N : Int) - 1) → phi2DirE g (x, y) = 0 := by
      intro x y hx; unfold phi2DirE
      rw [hdead x y (by omega), hdead (x + 1) y (by omega)]; simp
    have hN0 : ∀ x y : Int, (y ≥ (N : Int) ∨ y ≤ -(N : Int) - 1) → phi2DirN g (x, y) = 0 := by
      intro x y hy; unfold phi2DirN
      rw [hdead x y (by omega), hdead x (y + 1) (by omega)]; simp
    rw [pde_sumRange_zero _ _ _ (fun y _ _ => by rw [hmask0 (N : Int) y (by omega), hmask0 (-(N : Int) - 1) y (by omega)]; rfl),
        pde_sumRange_zero _ _ _ (fun x _ _ => by rw [hmask0 x (N : Int) (by omega), hmask0 x (-(N : Int) - 1) (by omega)]; rfl),
        pde_sumRange_zero _ _ _ (fun y _ _ => by rw [hE0 (N : Int) y (by omega), hE0 (-(N : Int) - 1) y (by omega)]; rfl),
        pde_sumRange_zero _ _ _ (fun x _ _ => by rw [hN0 x (N : Int) (by omega), hN0 x (-(N : Int) - 1) (by omega)]; rfl)]
    omega
  rw [hrhs_zero] at hsum; omega

end Phi2Classical

/-! ### 第四部分：`φ₂(S) ≥ 1 · ρ(S)` 的两个极端锐性见证（`HZ` 与 `HBrick` 均精确取等 `φ₂ = ρ = 1/2`） -/

private theorem stillLife_not_fragile2_of_not_fragile1 {g : Grid} (hstill : step g = g) {p : Coord}
    (h1 : ¬ IsFragile1 g p) : ¬ IsFragile2 g p := by
  intro h2; apply h2
  have hs1 : step (flipCell g p) = g := by
    by_cases h : step (flipCell g p) = g
    · exact h
    · exfalso; apply h1; unfold IsFragile1; rw [hstill]; exact h
  simp only [evolve, hs1, hstill]

/-- **锐性见证 2A**：在水平斑马纹 `HZ` 中，**恰有全部活格是 2 步脆弱格点，全部死格皆非 2 步脆弱格点**（`φ₂ = ρ = 1/2`）！ -/
theorem hzGrid_sharp_fragile2 (p : Coord) :
    IsFragile2 hzGrid p ↔ hzGrid p = true := by
  rcases p with ⟨px, py⟩
  have hy : py % 2 = 0 ∨ py % 2 = 1 := by omega
  rcases hy with h0 | h1
  · constructor
    · intro _; simp [hzGrid, h0]
    · intro _
      let g' : Grid := fun r => hzGrid (coordAdd (px, py) r)
      have hstill' : step g' = g' := by
        funext r
        rw [step_shift_left hzGrid (px, py) r, hzGrid_stillLife]
      have hchk : pdeCheckF2Center (mask5x5 g') = true := by
        have hrow : ∀ x y : Int, g' (x, y) = decide (y % 2 = 0) := by
          intro x y; unfold g' hzGrid coordAdd; dsimp only
          have : (py + y) % 2 = y % 2 := by omega
          simp [this]
        have hm : mask5x5 g' = mask5x5 (fun q => decide (q.2 % 2 = 0)) := by
          unfold mask5x5; dsimp only; simp only [hrow]
        rw [hm]; decide
      have hf' := pdeCheckF2Center_sound hstill' hchk
      have htr := (isFragile2_d4_translate hzGrid (px, py) (0, 0) .id).mp hf'
      simpa [D4.apply, coordAdd_zero] using htr
  · constructor
    · intro hf2
      exfalso
      have hf1 : ¬ IsFragile1 hzGrid (px, py) := by
        rw [hzGrid_sharp_fragile1]; simp [hzGrid, h1]
      exact stillLife_not_fragile2_of_not_fragile1 hzGrid_stillLife hf1 hf2
    · intro hl; simp [hzGrid, h1] at hl

/-- **锐性见证 2B**：在水平砖墙 `HBrick` 中，**恰有全部死格是 2 步脆弱格点，全部活格皆非 2 步脆弱格点**（`φ₂ = 1 - ρ = ρ = 1/2`）！ -/
theorem hbrickGrid_sharp_fragile2 (p : Coord) :
    IsFragile2 hbrickGrid p ↔ hbrickGrid p = false := by
  rcases p with ⟨px, py⟩
  have hm : (px + 2 * py) % 4 = 0 ∨ (px + 2 * py) % 4 = 1 ∨
            (px + 2 * py) % 4 = 2 ∨ (px + 2 * py) % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · constructor
    · intro hf2; exfalso
      have hf1 : ¬ IsFragile1 hbrickGrid (px, py) := by
        rw [hbrickGrid_sharp_fragile1]; simp [hbrickGrid, h0]
      exact stillLife_not_fragile2_of_not_fragile1 hbrickGrid_stillLife hf1 hf2
    · intro hf; simp [hbrickGrid, h0] at hf
  · constructor
    · intro hf2; exfalso
      have hf1 : ¬ IsFragile1 hbrickGrid (px, py) := by
        rw [hbrickGrid_sharp_fragile1]; simp [hbrickGrid, h1]
      exact stillLife_not_fragile2_of_not_fragile1 hbrickGrid_stillLife hf1 hf2
    · intro hf; simp [hbrickGrid, h1] at hf
  · constructor
    · intro _; simp [hbrickGrid, h2]
    · intro _
      let g' : Grid := fun r => hbrickGrid (coordAdd (px, py) r)
      have hstill' : step g' = g' := by
        funext r
        rw [step_shift_left hbrickGrid (px, py) r, hbrickGrid_stillLife]
      have hchk : pdeCheckF2Center (mask5x5 g') = true := by
        have hpat : ∀ x y : Int, g' (x, y) = decide ((x + 2 * y + 2) % 4 = 0 ∨ (x + 2 * y + 2) % 4 = 1) := by
          intro x y; unfold g' hbrickGrid coordAdd; dsimp only
          have : (px + x + 2 * (py + y)) % 4 = (x + 2 * y + 2) % 4 := by omega
          simp [this]
        have hm5 : mask5x5 g' = mask5x5 (fun q => decide ((q.1 + 2 * q.2 + 2) % 4 = 0 ∨ (q.1 + 2 * q.2 + 2) % 4 = 1)) := by
          unfold mask5x5; dsimp only; simp only [hpat]
        rw [hm5]; decide
      have hf' := pdeCheckF2Center_sound hstill' hchk
      have htr := (isFragile2_d4_translate hbrickGrid (px, py) (0, 0) .id).mp hf'
      simpa [D4.apply, coordAdd_zero] using htr
  · constructor
    · intro _; simp [hbrickGrid, h3]
    · intro _
      let g' : Grid := fun r => hbrickGrid (coordAdd (px, py) r)
      have hstill' : step g' = g' := by
        funext r
        rw [step_shift_left hbrickGrid (px, py) r, hbrickGrid_stillLife]
      have hchk : pdeCheckF2Center (mask5x5 g') = true := by
        have hpat : ∀ x y : Int, g' (x, y) = decide ((x + 2 * y + 3) % 4 = 0 ∨ (x + 2 * y + 3) % 4 = 1) := by
          intro x y; unfold g' hbrickGrid coordAdd; dsimp only
          have : (px + x + 2 * (py + y)) % 4 = (x + 2 * y + 3) % 4 := by omega
          simp [this]
        have hm5 : mask5x5 g' = mask5x5 (fun q => decide ((q.1 + 2 * q.2 + 3) % 4 = 0 ∨ (q.1 + 2 * q.2 + 3) % 4 = 1)) := by
          unfold mask5x5; dsimp only; simp only [hpat]
        rw [hm5]; decide
      have hf' := pdeCheckF2Center_sound hstill' hchk
      have htr := (isFragile2_d4_translate hbrickGrid (px, py) (0, 0) .id).mp hf'
      simpa [D4.apply, coordAdd_zero] using htr

end IceNineLife
