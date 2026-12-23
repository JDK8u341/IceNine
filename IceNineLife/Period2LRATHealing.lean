/-
  IceNineLife/Period2LRATHealing.lean

  基于纯内核零-Tseitin LRAT16 引擎（`PureKernelLRAT16` + `PureKernelLRAT16Bounded`）的
  非周期与周期-2 自愈不可能性定理群及 `T = 3` 锐度见证（100% 纯 Lean 4 内核 `rfl` 验真，零外部信任）：

  1. **零对称、零空间周期、零时间周期的非周期 `(1, 0, 1)` 2 步重燃自愈不可能性**
     （`no_2step_aperiodic_101_origin` / `no_2step_aperiodic_101_cell`）：
     对 `ℤ²` 上**完全任意**格局 `g`（无对称性、无空间周期性、**无时间周期性！**）及任意格点 `p`，
     若 `g p = true`、`step g p = false` 且 `evolve g 2 p = true`（即 1 步死亡后第 2 步重燃），
     则不可能在 `p` 处对 `p + [-2, 2]²` 内全部 25 个单格翻转实现 2 步自愈！
  2. **零对称、零空间周期的严格周期-2 单格与全局 2 步自愈不可能性（直接推论）**
     （`no_2step_strict_p2_live_origin` / `no_2step_strict_p2_live_cell` /
      `no_2step_strict_p2_bothPhase_cell` / `no_2step_strict_p2_bothPhase_global`）：
     对 `ℤ²` 上任意严格周期-2 格局 `g`（`evolve g 2 = g ∧ step g ≠ g`），
     `g` 与 `step g` 不可能同时在任意振荡格点 `p` 处实现 2 步单格自愈。
  3. **`T = 2 → T = 3` 绝对锐度见证**（`aperiodic_T3_1011_global_sharp`）：
     显式给出仅含 23 个活细胞的有限格局 `witnessT3_1011`，在原点呈现 `(1, 0, 1, 1)` 重燃轨迹，
     且对全平面 `ℤ²` 上**全部无穷多个**单格翻转 `e : Coord` 均满足
     `evolve (flipCell witnessT3_1011 e) 3 (0, 0) = true`！
  4. **偶中心 `D₄` 对称周期-2 构型的 5 步 `R = 2` 自愈不可能性**
     （`no_5step_evenD4_p2_R2_selfHealing`）。
  5. **奇中心 `D₄` 对称周期-2 构型的 6 步 `R = 1`（仅 6 个翻转！）自愈不可能性**
     （`no_6step_oddD4_p2_R1_selfHealing` / `no_6step_oddD4_p2_R1_ball_selfHealing`）。

  同时为全部定理类别提供显式非空见证（`blinkerEndpointGrid`、`evenD4BlockGrid`、`oddD4TubGrid`）。
-/

import IceNineLife.PureKernelLRAT16Bounded
import IceNineLife.SelfHealingObstructions
import IceNineLife.AperiodicT2NoBirth
import IceNineLife.Period2EvenD4T5Cert
import IceNineLife.Period2OddD4T6Cert
import IceNineLife.SwarBitboard

namespace IceNineLife

/-! ## 一、基础通用引理：周期-2 演化、`flipCell` 平移与 `D₄` 对称保持 -/

theorem nat_land_one_eq_mod (t : Nat) : Nat.land t 1 = t % 2 := by
  change (t &&& 1) = t % 2
  exact Nat.and_one_is_mod t

theorem evolve_period2_mod (g : Grid) (hp2 : evolve g 2 = g) :
    ∀ (t : Nat), evolve g t = evolve g (t % 2) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hadd : evolve g (2 + k) = evolve (evolve g 2) k := (evolve_add_eq g 2 k).symm
      have hcomm : k + 2 = 2 + k := by omega
      rw [hcomm, hadd, hp2]
      have hlt : k < k + 2 := by omega
      have hmod : (2 + k) % 2 = k % 2 := by omega
      rw [hmod]
      exact ih k hlt

theorem evolve_period2_land1 (g : Grid) (hp2 : evolve g 2 = g) (t : Nat) (p : Coord) :
    evolve g t p = evolve g (Nat.land t 1) p := by
  rw [nat_land_one_eq_mod, evolve_period2_mod g hp2 t]

private theorem flipCell_translate_eq (v : Coord) (g : Grid) (e : Coord) :
    flipCell (translate v g) e = translate v (flipCell g (coordAdd e v)) := by
  funext p
  simp only [flipCell, translate]
  by_cases h : p = e
  · subst h; simp
  · have h2 : coordAdd p v ≠ coordAdd e v := by
      intro heq
      apply h
      cases p; cases e; cases v
      simp only [coordAdd, Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    simp [h, h2]

/-! ### 偶中心与奇中心 `D₄` 对称性及演化不变性 -/

/-- 关于半整数中心 `(1/2, 1/2)` 的偶中心 `D₄` 对称性。 -/
def IsEvenD4 (g : Grid) : Prop :=
  (∀ x y : Int, g (1 - x, y) = g (x, y)) ∧
  (∀ x y : Int, g (x, 1 - y) = g (x, y)) ∧
  (∀ x y : Int, g (y, x) = g (x, y))

/-- 关于原点 `(0, 0)` 的奇中心 `D₄` 对称性。 -/
def IsOddD4 (g : Grid) : Prop :=
  (∀ x y : Int, g (-x, y) = g (x, y)) ∧
  (∀ x y : Int, g (x, -y) = g (x, y)) ∧
  (∀ x y : Int, g (y, x) = g (x, y))

private theorem step_reflectX_sym (c : Int) (g : Grid) (h : ∀ x y : Int, g (c - x, y) = g (x, y)) :
    ∀ x y : Int, step g (c - x, y) = step g (x, y) := by
  intro x y
  unfold step liveNeighbors coordAdd
  dsimp only
  have r : ∀ dx dy : Int, g (c - x + dx, y + dy) = g (x + (-dx), y + dy) := by
    intro dx dy
    have heq : (c - x + dx, y + dy) = (c - (x + (-dx)), y + dy) := Prod.ext (by omega) rfl
    rw [heq, h]
  rw [h x y,
      r (-1) (-1), r 0 (-1), r 1 (-1),
      r (-1) 0, r 1 0,
      r (-1) 1, r 0 1, r 1 1]
  have h1 : x + -(-1) = x + 1 := by omega
  have h0 : x + -0 = x + 0 := by omega
  rw [h1, h0]
  congr 1; omega

private theorem step_reflectY_sym (c : Int) (g : Grid) (h : ∀ x y : Int, g (x, c - y) = g (x, y)) :
    ∀ x y : Int, step g (x, c - y) = step g (x, y) := by
  intro x y
  unfold step liveNeighbors coordAdd
  dsimp only
  have r : ∀ dx dy : Int, g (x + dx, c - y + dy) = g (x + dx, y + (-dy)) := by
    intro dx dy
    have heq : (x + dx, c - y + dy) = (x + dx, c - (y + (-dy))) := Prod.ext rfl (by omega)
    rw [heq, h]
  rw [h x y,
      r (-1) (-1), r 0 (-1), r 1 (-1),
      r (-1) 0, r 1 0,
      r (-1) 1, r 0 1, r 1 1]
  have h1 : y + -(-1) = y + 1 := by omega
  have h0 : y + -0 = y + 0 := by omega
  rw [h1, h0]
  congr 1; omega

private theorem step_swapXY_sym (g : Grid) (h : ∀ x y : Int, g (y, x) = g (x, y)) :
    ∀ x y : Int, step g (y, x) = step g (x, y) := by
  intro x y
  unfold step liveNeighbors coordAdd
  dsimp only
  have r : ∀ dx dy : Int, g (y + dx, x + dy) = g (x + dy, y + dx) := by
    intro dx dy; exact h (x + dy) (y + dx)
  rw [h x y,
      r (-1) (-1), r 0 (-1), r 1 (-1),
      r (-1) 0, r 1 0,
      r (-1) 1, r 0 1, r 1 1]
  congr 1; omega

theorem step_preserves_evenD4 {g : Grid} (h : IsEvenD4 g) : IsEvenD4 (step g) :=
  ⟨step_reflectX_sym 1 g h.1, step_reflectY_sym 1 g h.2.1, step_swapXY_sym g h.2.2⟩

theorem evolve_preserves_evenD4 {g : Grid} (h : IsEvenD4 g) : ∀ t : Nat, IsEvenD4 (evolve g t)
  | 0 => h
  | t + 1 => step_preserves_evenD4 (evolve_preserves_evenD4 h t)

theorem step_preserves_oddD4 {g : Grid} (h : IsOddD4 g) : IsOddD4 (step g) := by
  refine ⟨?_, ?_, step_swapXY_sym g h.2.2⟩
  · have hx := step_reflectX_sym 0 g (fun x y => by simpa using h.1 x y)
    intro x y; simpa using hx x y
  · have hy := step_reflectY_sym 0 g (fun x y => by simpa using h.2.1 x y)
    intro x y; simpa using hy x y

theorem evolve_preserves_oddD4 {g : Grid} (h : IsOddD4 g) : ∀ t : Nat, IsOddD4 (evolve g t)
  | 0 => h
  | t + 1 => step_preserves_oddD4 (evolve_preserves_oddD4 h t)

private theorem nat_land1_lt16 (t : Nat) : Nat.land t 1 < 16 := by
  rw [nat_land_one_eq_mod]; omega

/-- **偶中心 `D₄` 零中心出生定理（纯解析、零计算、全周期通用）**：
    若格局 `g` 具有关于 `(1/2, 1/2)` 的偶中心 `D₄` 对称且 `g (0, 0) = false`，
    则 `(0, 0)` 的 8 个邻居按轨道分为 3 个同 `(0,0)`（皆为 0）、4 个同 `(-1, 0)`、1 个 `(-1, -1)`，
    故活邻居数必为 `4·a + b ∈ {0, 1, 4, 5} ≠ 3`，因此 `step g (0, 0) = false` 恒成立！ -/
theorem no_evenD4_center_birth (g : Grid) (hsym : IsEvenD4 g) (h0 : g (0, 0) = false) :
    step g (0, 0) = false := by
  unfold step liveNeighbors coordAdd
  dsimp only
  have h10 : g (1, 0) = false := by
    have := hsym.1 0 0; simpa using this.trans h0
  have h01 : g (0, 1) = false := by
    have := hsym.2.1 0 0; simpa using this.trans h0
  have h11 : g (1, 1) = false := by
    have := hsym.1 0 1; simpa using this.trans h01
  have hm0 : g (0, -1) = g (-1, 0) := by
    have := hsym.2.2 (-1) 0; exact this
  have hp1 : g (1, -1) = g (-1, 0) := by
    have h1 := hsym.1 0 (-1)
    have h2 : (1 : Int) - 0 = 1 := rfl
    rw [h2] at h1; exact h1.trans hm0
  have hm1 : g (-1, 1) = g (-1, 0) := by
    have h1 := hsym.2.1 (-1) 0
    have h2 : (1 : Int) - 0 = 1 := rfl
    rw [h2] at h1; exact h1
  simp only [Int.zero_add, h0, h10, h01, h11, hm0, hp1, hm1, boolToNat]
  cases g (-1, -1) <;> cases g (-1, 0) <;> rfl

/-- **偶中心 `D₄` 周期-2 中心 `2×2` 块绝不振荡定理**：
    任何偶中心 `D₄` 对称的周期-2 格局 `g`（`evolve g 2 = g`）必满足 `step g (0, 0) = g (0, 0)`。 -/
theorem no_evenD4_p2_center_oscillation (g : Grid) (hsym : IsEvenD4 g) (hp2 : evolve g 2 = g) :
    step g (0, 0) = g (0, 0) := by
  cases h0 : g (0, 0)
  · exact no_evenD4_center_birth g hsym h0
  · cases h1 : step g (0, 0)
    · have hs1 : IsEvenD4 (step g) := evolve_preserves_evenD4 hsym 1
      have h2 := no_evenD4_center_birth (step g) hs1 h1
      have hev : step (step g) (0, 0) = g (0, 0) := congrFun hp2 (0, 0)
      rw [h2, h0] at hev; cases hev
    · rfl

/-! ## 二、定理 1：零对称、零空间周期、零时间周期的非周期 `(1, 0, 1)` 2 步重燃自愈不可能性及严格周期-2 推论 -/

/-- **主定理 1A（零对称、零空间周期、零时间周期！）**：
    对 `ℤ²` 上完全任意格局 `g`，若原点呈现 `(1, 0, 1)` 轨迹（`g (0,0) = true`、`step g (0,0) = false`、
    `evolve g 2 (0,0) = true`），则不可能在原点对 `[-2, 2]²` 内全部 25 个单格翻转实现 2 步自愈！
    （作为 `AperiodicT2NoBirth.no_2step_aperiodic_birth_origin` 的 1 行直接特例。） -/
theorem no_2step_aperiodic_101_origin (g : Grid)
    (_h0 : g (0, 0) = true) (h1 : step g (0, 0) = false) (h2 : evolve g 2 (0, 0) = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 2 (0, 0) = evolve g 2 (0, 0)) : False :=
  no_2step_aperiodic_birth_origin g h1 h2 hheal

/-- **主定理 1B（非周期 `(1, 0, 1)` 任意格点平移不变版）**：
    对 `ℤ²` 上任意格局 `g`（零周期性假设）与任意格点 `p`，若 `(g p, step g p, evolve g 2 p) = (true, false, true)`，
    则 `p` 处不可能对 `p + [-2, 2]²` 内单格翻转实现 2 步自愈。 -/
theorem no_2step_aperiodic_101_cell (g : Grid) (p : Coord)
    (h0 : g p = true) (h1 : step g p = false) (h2 : evolve g 2 p = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (coordAdd (ex, ey) p)) 2 p = evolve g 2 p) : False := by
  let gp : Grid := translate p g
  have h0' : gp (0, 0) = true := by simpa [gp, translate, coordAdd] using h0
  have h1' : step gp (0, 0) = false := by
    rw [step_translate p g (0, 0)]; simpa [coordAdd] using h1
  have h2' : evolve gp 2 (0, 0) = true := by
    rw [evolve_translate p g 2 (0, 0)]; simpa [coordAdd] using h2
  have hheal' : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell gp (ex, ey)) 2 (0, 0) = evolve gp 2 (0, 0) := by
    intro ex ey hx1 hx2 hy1 hy2
    rw [flipCell_translate_eq p g (ex, ey), evolve_translate p _ 2 (0, 0), evolve_translate p g 2 (0, 0)]
    simpa [coordAdd] using hheal ex ey hx1 hx2 hy1 hy2
  exact no_2step_aperiodic_101_origin gp h0' h1' h2' hheal'

/-- **推论 1C（严格周期-2 任意活→死振荡格点 2 步自愈不可能性，零对称性、零空间周期性）**。 -/
theorem no_2step_strict_p2_live_cell (g : Grid) (hp2 : evolve g 2 = g) (p : Coord)
    (h0 : g p = true) (h1 : step g p = false)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (coordAdd (ex, ey) p)) 2 p = g p) : False := by
  have h2 : evolve g 2 p = true := by rw [hp2]; exact h0
  exact no_2step_aperiodic_101_cell g p h0 h1 h2 (fun ex ey a b c d => by rw [hp2]; exact hheal ex ey a b c d)

/-- **推论 1D（严格周期-2 双相振荡格点 2 步自愈不可能性）**：对任意周期-2 构型 `g` 及任意振荡格点 `p`
    （`step g p ≠ g p`），`g` 与 `step g` 不可能同时在 `p` 处对 `p + [-2, 2]²` 内单格翻转实现 2 步自愈。 -/
theorem no_2step_strict_p2_bothPhase_cell (g : Grid) (hp2 : evolve g 2 = g) (p : Coord)
    (hosc : step g p ≠ g p)
    (hheal0 : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (coordAdd (ex, ey) p)) 2 p = g p)
    (hheal1 : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell (step g) (coordAdd (ex, ey) p)) 2 p = step g p) : False := by
  cases hgp : g p with
  | true =>
    have hsp : step g p = false := by
      cases hs : step g p
      · rfl
      · exfalso; exact hosc (by rw [hs, hgp])
    exact no_2step_strict_p2_live_cell g hp2 p hgp hsp hheal0
  | false =>
    have hsp : step g p = true := by
      cases hs : step g p
      · exfalso; exact hosc (by rw [hs, hgp])
      · rfl
    have hp2_s : evolve (step g) 2 = step g := by
      change step (evolve g 2) = step g
      rw [hp2]
    have hss : step (step g) p = false := by
      have : evolve g 2 p = g p := congrFun hp2 p
      simpa [evolve] using this.trans hgp
    exact no_2step_strict_p2_live_cell (step g) hp2_s p hsp hss hheal1

/-- **推论 1E（全局双相严格周期-2 不可能性）**：`ℤ²` 上不存在任何严格周期-2 构型（`evolve g 2 = g`
    且 `step g ≠ g`，无任何对称性或空间周期假设）能使两个相位均满足全局单格 2 步自愈。 -/
theorem no_2step_strict_p2_bothPhase_global (g : Grid) (hp2 : evolve g 2 = g)
    (hstrict : step g ≠ g)
    (hheal0 : ∀ e : Coord, evolve (flipCell g e) 2 = g)
    (hheal1 : ∀ e : Coord, evolve (flipCell (step g) e) 2 = step g) : False := by
  have hex : ∃ p : Coord, step g p ≠ g p := by
    by_cases hall : ∀ p : Coord, step g p = g p
    · exact absurd (funext hall) hstrict
    · exact Classical.byContradiction (fun hno => hall (fun p =>
        Classical.byContradiction (fun hne => hno ⟨p, hne⟩)))
  rcases hex with ⟨p, hosc⟩
  exact no_2step_strict_p2_bothPhase_cell g hp2 p hosc
    (fun ex ey _ _ _ _ => congrFun (hheal0 (coordAdd (ex, ey) p)) p)
    (fun ex ey _ _ _ _ => congrFun (hheal1 (coordAdd (ex, ey) p)) p)

/-- 非空见证 1（闪光灯端格 Blinker）：显式满足 `evolve g 2 = g ∧ g (0,0) = true ∧ step g (0,0) = false`。 -/
def blinkerEndpointGrid : Grid :=
  fun p => decide (p = (0, 0) ∨ p = (0, 1) ∨ p = (0, 2))

theorem blinkerEndpointGrid_strict_p2_origin :
    evolve blinkerEndpointGrid 2 = blinkerEndpointGrid ∧
    blinkerEndpointGrid (0, 0) = true ∧
    step blinkerEndpointGrid (0, 0) = false := by
  have hstep1 : step blinkerEndpointGrid = fun p => decide (p = (-1, 1) ∨ p = (0, 1) ∨ p = (1, 1)) := by
    funext ⟨x, y⟩
    by_cases hx : -2 ≤ x ∧ x ≤ 2
    · by_cases hy : -1 ≤ y ∧ y ≤ 3
      · rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
        have hy' : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
        rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
        decide
      · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            blinkerEndpointGrid (x + dx, y + dy) = false := by
          intro dx dy _ _ _ _; simp only [blinkerEndpointGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
        have h00 : blinkerEndpointGrid (x, y) = false := by
          simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
        have hlhs : step blinkerEndpointGrid (x, y) = false := by
          unfold step liveNeighbors coordAdd; dsimp only
          rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
              hzero 1 0 (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
              hzero 0 1 (by omega) (by omega) (by omega) (by omega),
              hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
          rfl
        have hrhs : decide ((x, y) = (-1, 1) ∨ (x, y) = (0, 1) ∨ (x, y) = (1, 1)) = false := by
          simp only [decide_eq_false_iff_not, Prod.mk.injEq]; omega
        rw [hlhs, hrhs]
    · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          blinkerEndpointGrid (x + dx, y + dy) = false := by
        intro dx dy _ _ _ _; simp only [blinkerEndpointGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
      have h00 : blinkerEndpointGrid (x, y) = false := by
        simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
      have hlhs : step blinkerEndpointGrid (x, y) = false := by
        unfold step liveNeighbors coordAdd; dsimp only
        rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
            hzero 1 0 (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hzero 0 1 (by omega) (by omega) (by omega) (by omega),
            hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
        rfl
      have hrhs : decide ((x, y) = (-1, 1) ∨ (x, y) = (0, 1) ∨ (x, y) = (1, 1)) = false := by
        simp only [decide_eq_false_iff_not, Prod.mk.injEq]; omega
      rw [hlhs, hrhs]
  have hstep2 : step (fun p => decide (p = (-1, 1) ∨ p = (0, 1) ∨ p = (1, 1))) = blinkerEndpointGrid := by
    funext ⟨x, y⟩
    by_cases hx : -2 ≤ x ∧ x ≤ 2
    · by_cases hy : -1 ≤ y ∧ y ≤ 3
      · rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
        have hy' : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
        rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
        decide
      · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            decide ((x + dx, y + dy) = (-1, 1) ∨ (x + dx, y + dy) = (0, 1) ∨ (x + dx, y + dy) = (1, 1)) = false := by
          intro dx dy _ _ _ _; simp only [decide_eq_false_iff_not, Prod.mk.injEq]; omega
        have h00 : decide ((x, y) = (-1, 1) ∨ (x, y) = (0, 1) ∨ (x, y) = (1, 1)) = false := by
          simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
        have hlhs : step (fun p => decide (p = (-1, 1) ∨ p = (0, 1) ∨ p = (1, 1))) (x, y) = false := by
          unfold step liveNeighbors coordAdd; dsimp only
          rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
              hzero 1 0 (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
              hzero 0 1 (by omega) (by omega) (by omega) (by omega),
              hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
          rfl
        have hrhs : blinkerEndpointGrid (x, y) = false := by
          simp only [blinkerEndpointGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
        rw [hlhs, hrhs]
    · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          decide ((x + dx, y + dy) = (-1, 1) ∨ (x + dx, y + dy) = (0, 1) ∨ (x + dx, y + dy) = (1, 1)) = false := by
        intro dx dy _ _ _ _; simp only [decide_eq_false_iff_not, Prod.mk.injEq]; omega
      have h00 : decide ((x, y) = (-1, 1) ∨ (x, y) = (0, 1) ∨ (x, y) = (1, 1)) = false := by
        simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
      have hlhs : step (fun p => decide (p = (-1, 1) ∨ p = (0, 1) ∨ p = (1, 1))) (x, y) = false := by
        unfold step liveNeighbors coordAdd; dsimp only
        rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
            hzero 1 0 (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hzero 0 1 (by omega) (by omega) (by omega) (by omega),
            hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
        rfl
      have hrhs : blinkerEndpointGrid (x, y) = false := by
        simp only [blinkerEndpointGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
      rw [hlhs, hrhs]
  refine ⟨?_, by decide, ?_⟩
  · change step (step blinkerEndpointGrid) = blinkerEndpointGrid
    rw [hstep1, hstep2]
  · rw [hstep1]; decide

/-! ## 三、非周期 `T = 2 → T = 3` 绝对锐度见证（23 细胞全局 `∀ e ∈ ℤ²` 3 步自愈重燃 `(1, 0, 1, 1)`） -/

/-- 显式 23-细胞有限构型：在原点呈 `(1, 0, 1, 1)` 重燃轨迹，且对全平面 `ℤ²` 任意单格翻转均 3 步自愈！ -/
def witnessT3_1011_coords : List Coord :=
  [(-3, -1), (-3, 0), (-3, 3), (-2, -3), (-1, -3), (-1, -1), (-1, 1), (-1, 3),
   (0, -3), (0, -1), (0, 0), (0, 2), (1, -3), (1, 1), (1, 3),
   (2, -3), (2, -2), (2, -1), (2, 0), (2, 1), (3, -3), (3, -1), (3, 1)]

def witnessT3_1011_grid : Grid := fun p => decide (p ∈ witnessT3_1011_coords)

-- 使用 `9×9` 局部 SWAR 位板（`stride = 9, x0 = -4, y0 = -4`，原点位于 `(4, 4)` 即 bit 40！）
-- 只需 `activeMask` 覆盖 `[1..7]²`：3 步后 `(4, 4)` 严格处于安全内锥 `[3..5]²` 内，零边界外泄！
private def w9Active : Nat := 0x7F3F9FCFE7F3F9FC00

private def w9Bit (x y : Int) : Nat :=
  1 <<< (Int.toNat (y + 4) * 9 + Int.toNat (x + 4))

private def w9Init : Nat :=
  witnessT3_1011_coords.foldl (fun acc p => acc ||| w9Bit p.1 p.2) 0

private def w9Step (b : Nat) : Nat := swarStepRaw 9 w9Active b

private def w9AllX (f : Nat → Nat → Bool) (y : Nat) : Nat → Bool
  | 0 => true
  | x + 1 => f x y && w9AllX f y x

private def w9AllY (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | y + 1 => w9AllX f y 7 && w9AllY f y

private def w9All7 (f : Nat → Nat → Bool) : Bool := w9AllY f 7

private theorem w9_sig1011_ok :
    (w9Init.testBit 40 == true) &&
    ((w9Step w9Init).testBit 40 == false) &&
    ((w9Step (w9Step w9Init)).testBit 40 == true) &&
    ((w9Step (w9Step (w9Step w9Init))).testBit 40 == true) = true := rfl

private theorem w9_all49_flips_ok :
    w9All7 (fun ix iy =>
      let bf := w9Init ^^^ (1 <<< ((iy + 1) * 9 + (ix + 1)))
      (w9Step (w9Step (w9Step bf))).testBit 40) = true := rfl

private theorem w9All7_true (f : Nat → Nat → Bool) (h : w9All7 f = true) :
    ∀ ix iy, ix < 7 → iy < 7 → f ix iy = true := by
  have hX : ∀ y nx, w9AllX f y nx = true → ∀ j, j < nx → f j y = true := by
    intro y nx
    induction nx with
    | zero => intro _ _ hlt; omega
    | succ nx' ihx =>
      intro hgx j hj
      simp only [w9AllX, Bool.and_eq_true] at hgx
      by_cases hj' : j = nx'
      · subst hj'; exact hgx.1
      · exact ihx hgx.2 j (by omega)
  have hY : ∀ ny, w9AllY f ny = true → ∀ ix iy, ix < 7 → iy < ny → f ix iy = true := by
    intro ny
    induction ny with
    | zero => intro _ _ _ _ hlt; omega
    | succ ny' ih =>
      intro hg ix iy hx hy
      simp only [w9AllY, Bool.and_eq_true] at hg
      by_cases heq : iy = ny'
      · subst heq; exact hX _ 7 hg.1 ix hx
      · exact ih hg.2 ix iy hx (by omega)
  exact hY 7 h

private theorem w9Active_bit_true (x y : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 7) (hy1 : 1 ≤ y) (hy2 : y ≤ 7) :
    w9Active.testBit (y * 9 + x) = true := by
  have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  have hy' : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem w9_agree_init (x y : Nat) (hx : x < 9) (hy : y < 9) :
    witnessT3_1011_grid ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = w9Init.testBit (y * 9 + x) := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem w9_evolve3_origin {G : Grid} {b : Nat}
    (hag : ∀ x y : Nat, x < 9 → y < 9 → G ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = b.testBit (y * 9 + x)) :
    G (0, 0) = b.testBit 40 ∧
    step G (0, 0) = (w9Step b).testBit 40 ∧
    evolve G 2 (0, 0) = (w9Step (w9Step b)).testBit 40 ∧
    evolve G 3 (0, 0) = (w9Step (w9Step (w9Step b))).testBit 40 := by
  have h1 : ∀ x y : Nat, 1 ≤ x → x ≤ 7 → 1 ≤ y → y ≤ 7 →
      step G ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = (w9Step b).testBit (y * 9 + x) := by
    intro x y hx1 hx2 hy1 hy2
    exact (swarStepRaw_testBit_local (H := 9) (by omega) hag x y hx1 (by omega) hy1 (by omega)
      (w9Active_bit_true x y hx1 hx2 hy1 hy2)).symm
  -- 步 2 在 `[2..6]²` 上与 `w9Step (w9Step b)` 精确一致（在 `[1..7]²` 内部运用 `swarStepRaw_testBit_local` 对平移盒或直接展开）
  -- 注意 `swarStepRaw_testBit_local` 需要全 `[0..8]²` 一致，而我们只需修改 `G₁'` 在外圈 `[0,8]` 上匹配 `w9Step b`（不改变 `[2..6]²` 的步 2！）
  let G1 : Grid := fun p =>
    if -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 then step G p
    else (w9Step b).testBit (Int.toNat (p.2 + 4) * 9 + Int.toNat (p.1 + 4))
  have hag1 : ∀ x y : Nat, x < 9 → y < 9 → G1 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = (w9Step b).testBit (y * 9 + x) := by
    intro x y hx hy
    dsimp only [G1]
    by_cases hin : 1 ≤ x ∧ x ≤ 7 ∧ 1 ≤ y ∧ y ≤ 7
    · have hc : -3 ≤ (-4 : Int) + (x : Int) ∧ (-4 : Int) + (x : Int) ≤ 3 ∧
                -3 ≤ (-4 : Int) + (y : Int) ∧ (-4 : Int) + (y : Int) ≤ 3 := by omega
      simp only [hc, and_self, ↓reduceIte]; exact h1 x y hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    · have hc : ¬(-3 ≤ (-4 : Int) + (x : Int) ∧ (-4 : Int) + (x : Int) ≤ 3 ∧
                  -3 ≤ (-4 : Int) + (y : Int) ∧ (-4 : Int) + (y : Int) ≤ 3) := by omega
      simp only [hc, ↓reduceIte]
      congr 1; omega
  have h2 : ∀ x y : Nat, 2 ≤ x → x ≤ 6 → 2 ≤ y → y ≤ 6 →
      evolve G 2 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = (w9Step (w9Step b)).testBit (y * 9 + x) := by
    intro x y hx1 hx2 hy1 hy2
    have hstepG1 : step G1 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) =
        step (step G) ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) := by
      have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          G1 ((-4 : Int) + (x : Int) + dx, (-4 : Int) + (y : Int) + dy) =
          step G ((-4 : Int) + (x : Int) + dx, (-4 : Int) + (y : Int) + dy) := by
        intro dx dy _ _ _ _
        dsimp only [G1]
        have hc : -3 ≤ (-4 : Int) + (x : Int) + dx ∧ (-4 : Int) + (x : Int) + dx ≤ 3 ∧
                  -3 ≤ (-4 : Int) + (y : Int) + dy ∧ (-4 : Int) + (y : Int) + dy ≤ 3 := by omega
        simp only [hc, and_self, ↓reduceIte]
      have hc0 : G1 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = step G ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) := by
        dsimp only [G1]
        have hc : -3 ≤ (-4 : Int) + (x : Int) ∧ (-4 : Int) + (x : Int) ≤ 3 ∧
                  -3 ≤ (-4 : Int) + (y : Int) ∧ (-4 : Int) + (y : Int) ≤ 3 := by omega
        simp only [hc, and_self, ↓reduceIte]
      change lifeRule (G1 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)))
          (liveNeighbors G1 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int))) =
        lifeRule (step G ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)))
          (liveNeighbors (step G) ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)))
      unfold liveNeighbors coordAdd; dsimp only
      rw [hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hloc 1 0 (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hloc 0 1 (by omega) (by omega) (by omega) (by omega),
          hloc 1 1 (by omega) (by omega) (by omega) (by omega), hc0]
    change step (step G) _ = _
    rw [← hstepG1]
    exact (swarStepRaw_testBit_local (H := 9) (by omega) hag1 x y (by omega) (by omega) (by omega) (by omega)
      (w9Active_bit_true x y (by omega) (by omega) (by omega) (by omega))).symm
  let G2 : Grid := fun p =>
    if -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then evolve G 2 p
    else (w9Step (w9Step b)).testBit (Int.toNat (p.2 + 4) * 9 + Int.toNat (p.1 + 4))
  have hag2 : ∀ x y : Nat, x < 9 → y < 9 → G2 ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = (w9Step (w9Step b)).testBit (y * 9 + x) := by
    intro x y hx hy
    dsimp only [G2]
    by_cases hin : 2 ≤ x ∧ x ≤ 6 ∧ 2 ≤ y ∧ y ≤ 6
    · have hc : -2 ≤ (-4 : Int) + (x : Int) ∧ (-4 : Int) + (x : Int) ≤ 2 ∧
                -2 ≤ (-4 : Int) + (y : Int) ∧ (-4 : Int) + (y : Int) ≤ 2 := by omega
      simp only [hc, and_self, ↓reduceIte]; exact h2 x y hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    · have hc : ¬(-2 ≤ (-4 : Int) + (x : Int) ∧ (-4 : Int) + (x : Int) ≤ 2 ∧
                  -2 ≤ (-4 : Int) + (y : Int) ∧ (-4 : Int) + (y : Int) ≤ 2) := by omega
      simp only [hc, ↓reduceIte]
      congr 1; omega
  have h3 : evolve G 3 (0, 0) = (w9Step (w9Step (w9Step b))).testBit 40 := by
    have hstepG2 : step G2 (0, 0) = step (evolve G 2) (0, 0) := by
      have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          G2 (0 + dx, 0 + dy) = evolve G 2 (0 + dx, 0 + dy) := by
        intro dx dy _ _ _ _
        dsimp only [G2]
        have hc : -2 ≤ (0 : Int) + dx ∧ (0 : Int) + dx ≤ 2 ∧
                  -2 ≤ (0 : Int) + dy ∧ (0 : Int) + dy ≤ 2 := by omega
        simp only [hc, and_self, ↓reduceIte]
      have hc0 : G2 (0, 0) = evolve G 2 (0, 0) := by
        dsimp only [G2]
        have hc : (-2 : Int) ≤ 0 ∧ (0 : Int) ≤ 2 ∧ (-2 : Int) ≤ 0 ∧ (0 : Int) ≤ 2 := by omega
        simp only [hc, and_self, ↓reduceIte]
      change lifeRule (G2 (0, 0)) (liveNeighbors G2 (0, 0)) =
        lifeRule (evolve G 2 (0, 0)) (liveNeighbors (evolve G 2) (0, 0))
      unfold liveNeighbors coordAdd; dsimp only
      rw [hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hloc 1 0 (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hloc 0 1 (by omega) (by omega) (by omega) (by omega),
          hloc 1 1 (by omega) (by omega) (by omega) (by omega), hc0]
    change step (evolve G 2) (0, 0) = _
    rw [← hstepG2]
    exact (swarStepRaw_testBit_local (H := 9) (by omega) hag2 4 4 (by omega) (by omega) (by omega) (by omega)
      (w9Active_bit_true 4 4 (by omega) (by omega) (by omega) (by omega))).symm
  exact ⟨hag 4 4 (by omega) (by omega),
         h1 4 4 (by omega) (by omega) (by omega) (by omega),
         h2 4 4 (by omega) (by omega) (by omega) (by omega),
         h3⟩

/-- **主定理 2（`T = 2 → T = 3` 非周期单格重燃绝对锐度定理）**：
    23-细胞有限构型 `witnessT3_1011_grid` 在原点呈 `(1, 0, 1, 1)` 重燃轨迹，
    且对全平面 `ℤ²` 上**全部无穷多个单格翻转 `e : Coord`** 均满足
    `evolve (flipCell witnessT3_1011_grid e) 3 (0, 0) = true`（严格锐利分离 `T = 2` 与 `T = 3`！）。 -/
theorem aperiodic_T3_1011_global_sharp :
    witnessT3_1011_coords.length = 23 ∧
    witnessT3_1011_grid (0, 0) = true ∧
    step witnessT3_1011_grid (0, 0) = false ∧
    evolve witnessT3_1011_grid 2 (0, 0) = true ∧
    evolve witnessT3_1011_grid 3 (0, 0) = true ∧
    (∀ e : Coord, evolve (flipCell witnessT3_1011_grid e) 3 (0, 0) = true) := by
  have hbase := w9_evolve3_origin w9_agree_init
  have hsig := w9_sig1011_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hsig
  refine ⟨rfl, hbase.1.trans hsig.1.1.1, hbase.2.1.trans hsig.1.1.2,
          hbase.2.2.1.trans hsig.1.2, hbase.2.2.2.trans hsig.2, ?_⟩
  intro ⟨ex, ey⟩
  by_cases hin : -3 ≤ ex ∧ ex ≤ 3 ∧ -3 ≤ ey ∧ ey ≤ 3
  · let ix := Int.toNat (ex + 3)
    let iy := Int.toNat (ey + 3)
    have hix : ix < 7 := by omega
    have hiy : iy < 7 := by omega
    have hok := w9All7_true _ w9_all49_flips_ok ix iy hix hiy
    have hagf : ∀ x y : Nat, x < 9 → y < 9 →
        flipCell witnessT3_1011_grid (ex, ey) ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) =
        (w9Init ^^^ (1 <<< ((iy + 1) * 9 + (ix + 1)))).testBit (y * 9 + x) := by
      intro x y hx hy
      rw [Nat.testBit_xor, ← w9_agree_init x y hx hy]
      unfold flipCell
      by_cases heq : ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) = (ex, ey)
      · simp only [heq, ↓reduceIte]
        have hk : y * 9 + x = (iy + 1) * 9 + (ix + 1) := by
          simp only [Prod.mk.injEq] at heq; omega
        rw [hk, Nat.testBit_shiftLeft, decide_eq_true (Nat.le_refl _), Bool.true_and, Nat.sub_self,
            show (1 : Nat).testBit 0 = true from rfl]
        cases witnessT3_1011_grid ((-4 : Int) + (x : Int), (-4 : Int) + (y : Int)) <;> rfl
      · simp only [heq, ↓reduceIte]
        have hne : y * 9 + x ≠ (iy + 1) * 9 + (ix + 1) := by
          intro hk; apply heq; apply Prod.ext <;> omega
        have hbit0 : (1 <<< ((iy + 1) * 9 + (ix + 1))).testBit (y * 9 + x) = false := by
          rw [Nat.testBit_shiftLeft]
          by_cases hge : y * 9 + x ≥ (iy + 1) * 9 + (ix + 1)
          · have hpos : y * 9 + x - ((iy + 1) * 9 + (ix + 1)) ≥ 1 := by omega
            have hlt : 1 < 2 ^ (y * 9 + x - ((iy + 1) * 9 + (ix + 1))) :=
              Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) hpos)
            have ht0 : (1 : Nat).testBit (y * 9 + x - ((iy + 1) * 9 + (ix + 1))) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
            simp [ht0]
          · simp [hge]
        rw [hbit0, Bool.xor_false]
    exact (w9_evolve3_origin hagf).2.2.2.trans hok
  · rw [evolve_flipCell_outside witnessT3_1011_grid (ex, ey) 3 (0, 0) (by omega)]
    exact hbase.2.2.2.trans hsig.2

/-! ## 四、定理 3：偶中心 `D₄` 对称周期-2 的 5 步 `R = 2` 自愈不可能性 -/

private theorem p2EvenD4T5_coreBox_ok :
    allCoreCoordsIn 3 30 9 479 p2EvenD4T5CoreBlocks = true := rfl

private def p2EvenD4TrueGrid (g : Grid) (fid t : Nat) (p : Coord) : Bool :=
  match fid with
  | 0 => evolve g t p
  | k + 1 =>
    let (fx, fy) := p2EvenD4T5FlipCoordU (k + 1)
    evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) t p

private theorem p2EvenD4T5FlipCoordU_in_box (k : Nat) :
    let (fx, fy) := p2EvenD4T5FlipCoordU (k + 1)
    (-2 : Int) ≤ (fx : Int) - 16 ∧ (fx : Int) - 16 ≤ 2 ∧
    (-2 : Int) ≤ (fy : Int) - 16 ∧ (fy : Int) - 16 ≤ 2 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | n + 15 =>
    have hdef : p2EvenD4T5FlipCoordU (n + 15 + 1) = (16, 16) := rfl
    rw [hdef]; decide

private theorem evenD4_orb_eq {h : Grid} (hsym : IsEvenD4 h) (ux uy : Nat)
    (hux1 : 2 ≤ ux) (hux2 : ux ≤ 31) (huy1 : 2 ≤ uy) (huy2 : uy ≤ 31) :
    let rx := match Nat.ble 17 ux with | true => ux | false => 33 - ux
    let ry := match Nat.ble 17 uy with | true => uy | false => 33 - uy
    (rx < 32 ∧ ry < 32) ∧
    (h ((ux : Int) - 16, (uy : Int) - 16) =
      match Nat.ble ry rx with
      | true  => h ((rx : Int) - 16, (ry : Int) - 16)
      | false => h ((ry : Int) - 16, (rx : Int) - 16)) := by
  dsimp only
  have hrx_lt : (match Nat.ble 17 ux with | true => ux | false => 33 - ux) < 32 := by
    cases hb : Nat.ble 17 ux
    · have : ¬(17 ≤ ux) := by intro hle; rw [Nat.ble_eq.mpr hle] at hb; cases hb
      change 33 - ux < 32; omega
    · change ux < 32; omega
  have hry_lt : (match Nat.ble 17 uy with | true => uy | false => 33 - uy) < 32 := by
    cases hb : Nat.ble 17 uy
    · have : ¬(17 ≤ uy) := by intro hle; rw [Nat.ble_eq.mpr hle] at hb; cases hb
      change 33 - uy < 32; omega
    · change uy < 32; omega
  have hrx_eq : ∀ y : Int,
      h (((match Nat.ble 17 ux with | true => ux | false => 33 - ux : Nat) : Int) - 16, y) =
      h ((ux : Int) - 16, y) := by
    intro y
    cases hb : Nat.ble 17 ux
    · have hlt : ux < 17 := by
        by_cases hge : 17 ≤ ux
        · rw [Nat.ble_eq.mpr hge] at hb; cases hb
        · omega
      have h1 : (((33 - ux : Nat) : Int) - 16) = 1 - ((ux : Int) - 16) := by omega
      change h ((((33 - ux : Nat) : Int) - 16), y) = _; rw [h1, hsym.1]
    · rfl
  have hry_eq : ∀ x : Int,
      h (x, ((match Nat.ble 17 uy with | true => uy | false => 33 - uy : Nat) : Int) - 16) =
      h (x, (uy : Int) - 16) := by
    intro x
    cases hb : Nat.ble 17 uy
    · have hlt : uy < 17 := by
        by_cases hge : 17 ≤ uy
        · rw [Nat.ble_eq.mpr hge] at hb; cases hb
        · omega
      have h1 : (((33 - uy : Nat) : Int) - 16) = 1 - ((uy : Int) - 16) := by omega
      change h (x, (((33 - uy : Nat) : Int) - 16)) = _; rw [h1, hsym.2.1]
    · rfl
  refine ⟨⟨hrx_lt, hry_lt⟩, ?_⟩
  let rx := match Nat.ble 17 ux with | true => ux | false => 33 - ux
  let ry := match Nat.ble 17 uy with | true => uy | false => 33 - uy
  have hxy : h ((rx : Int) - 16, (ry : Int) - 16) = h ((ux : Int) - 16, (uy : Int) - 16) := by
    rw [hrx_eq, hry_eq]
  cases Nat.ble ry rx
  · change h ((ux : Int) - 16, (uy : Int) - 16) = h ((ry : Int) - 16, (rx : Int) - 16)
    rw [← hxy, hsym.2.2]
  · exact hxy.symm

private theorem p2EvenD4T5NormU_sound (g : Grid) (hsym : IsEvenD4 g) (hp2 : evolve g 2 = g)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 5 (0, 0) = evolve g 5 (0, 0)) :
    ∀ fid t ux uy, fid < 32 → t < 16 → 2 ≤ ux → ux ≤ 31 → 2 ≤ uy → uy ≤ 31 →
      let (keyE, negB) := p2EvenD4T5NormU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      p2EvenD4TrueGrid g fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(p2EvenD4TrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else p2EvenD4TrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16) := by
  intro fid t ux uy hfid ht hux1 hux2 huy1 huy2
  have horb := fun t0 => evenD4_orb_eq (evolve_preserves_evenD4 hsym t0) ux uy hux1 hux2 huy1 huy2
  cases fid with
  | zero =>
    dsimp only [p2EvenD4T5NormU, p2EvenD4TrueGrid]
    rcases horb (Nat.land t 1) with ⟨⟨hrx, hry⟩, heq⟩
    let rx := match Nat.ble 17 ux with | true => ux | false => 33 - ux
    let ry := match Nat.ble 17 uy with | true => uy | false => 33 - uy
    rw [evolve_period2_land1 g hp2 t]
    change evolve g (Nat.land t 1) ((ux : Int) - 16, (uy : Int) - 16) =
      let p :=
        match Nat.ble ry rx with
        | true  => (packKeyU 0 (Nat.land t 1) rx ry, false)
        | false => (packKeyU 0 (Nat.land t 1) ry rx, false)
      if p.2 then !(p2EvenD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
        (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
         ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16))
      else p2EvenD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
        (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
         ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16)
    change evolve g (Nat.land t 1) ((ux : Int) - 16, (uy : Int) - 16) =
      match Nat.ble ry rx with
      | true  => evolve g (Nat.land t 1) ((rx : Int) - 16, (ry : Int) - 16)
      | false => evolve g (Nat.land t 1) ((ry : Int) - 16, (rx : Int) - 16) at heq
    cases hle : Nat.ble ry rx <;> simp only [hle] at heq ⊢
    · rcases unpack_packKeyU 0 (Nat.land t 1) ry rx (by omega) (nat_land1_lt16 t) hry hrx with ⟨hf, ht', hx, hy⟩
      rw [hf, ht', hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid]; exact heq
    · rcases unpack_packKeyU 0 (Nat.land t 1) rx ry (by omega) (nat_land1_lt16 t) hrx hry with ⟨hf, ht', hx, hy⟩
      rw [hf, ht', hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid]; exact heq
  | succ k =>
    dsimp only [p2EvenD4T5NormU, p2EvenD4TrueGrid]
    generalize hfc : p2EvenD4T5FlipCoordU (k + 1) = fc
    rcases fc with ⟨fx, fy⟩
    dsimp only
    cases t with
    | zero =>
      rcases horb 0 with ⟨⟨hrx, hry⟩, heq⟩
      let rx := match Nat.ble 17 ux with | true => ux | false => 33 - ux
      let ry := match Nat.ble 17 uy with | true => uy | false => 33 - uy
      change (if ((ux : Int) - 16, (uy : Int) - 16) = ((fx : Int) - 16, (fy : Int) - 16)
              then !g ((ux : Int) - 16, (uy : Int) - 16) else g ((ux : Int) - 16, (uy : Int) - 16)) =
        let p :=
          match Nat.ble ry rx with
          | true  => (packKeyU 0 0 rx ry, Nat.beq ux fx && Nat.beq uy fy)
          | false => (packKeyU 0 0 ry rx, Nat.beq ux fx && Nat.beq uy fy)
        if p.2 then !(p2EvenD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16))
        else p2EvenD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16)
      change g ((ux : Int) - 16, (uy : Int) - 16) =
        match Nat.ble ry rx with
        | true  => g ((rx : Int) - 16, (ry : Int) - 16)
        | false => g ((ry : Int) - 16, (rx : Int) - 16) at heq
      cases hle : Nat.ble ry rx <;> simp only [hle] at heq ⊢
      · rcases unpack_packKeyU 0 0 ry rx (by omega) (by omega) hry hrx with ⟨hf, ht', hx, hy⟩
        rw [hf, ht', hx, hy]; dsimp only [p2EvenD4TrueGrid, evolve]
        cases hxy : (Nat.beq ux fx && Nat.beq uy fy) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          simp [heq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : ((ux : Int) - 16, (uy : Int) - 16) ≠ ((fx : Int) - 16, (fy : Int) - 16) := by
            intro h1; simp only [Prod.mk.injEq] at h1
            have : ux = fx := by omega
            have : uy = fy := by omega
            subst_vars; simp at hxy
          simp [hne, heq]
      · rcases unpack_packKeyU 0 0 rx ry (by omega) (by omega) hrx hry with ⟨hf, ht', hx, hy⟩
        rw [hf, ht', hx, hy]; dsimp only [p2EvenD4TrueGrid, evolve]
        cases hxy : (Nat.beq ux fx && Nat.beq uy fy) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          simp [heq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : ((ux : Int) - 16, (uy : Int) - 16) ≠ ((fx : Int) - 16, (fy : Int) - 16) := by
            intro h1; simp only [Prod.mk.injEq] at h1
            have : ux = fx := by omega
            have : uy = fy := by omega
            subst_vars; simp at hxy
          simp [hne, heq]
    | succ t' =>
      change evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) (t' + 1) ((ux : Int) - 16, (uy : Int) - 16) =
        let p :=
          match Nat.beq (t' + 1) 5 && Nat.beq ux 16 && Nat.beq uy 16 with
          | true => (packKeyU 0 1 17 17, false)
          | false =>
            match Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                  Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1)) with
            | true => (packKeyU (k + 1) (t' + 1) ux uy, false)
            | false =>
              let rx := match Nat.ble 17 ux with | true => ux | false => 33 - ux
              let ry := match Nat.ble 17 uy with | true => uy | false => 33 - uy
              match Nat.ble ry rx with
              | true  => (packKeyU 0 (Nat.land (t' + 1) 1) rx ry, false)
              | false => (packKeyU 0 (Nat.land (t' + 1) 1) ry rx, false)
        let f' := Nat.land p.1 31
        let t'' := Nat.land (Nat.shiftRight p.1 5) 15
        let x' := Nat.land (Nat.shiftRight p.1 9) 31
        let y' := Nat.land (Nat.shiftRight p.1 14) 31
        if p.2 then !(p2EvenD4TrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16))
        else p2EvenD4TrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16)
      dsimp only
      cases h50 : (Nat.beq (t' + 1) 5 && Nat.beq ux 16 && Nat.beq uy 16) with
      | true =>
        dsimp only
        rcases unpack_packKeyU 0 1 17 17 (by omega) (by omega) (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
        rw [hf, ht2, hx, hy]
        simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid]
        simp only [Bool.and_eq_true, Nat.beq_eq] at h50
        rcases h50 with ⟨⟨ht5eq, hux16⟩, huy16⟩
        rw [ht5eq, hux16, huy16]
        have hbox := p2EvenD4T5FlipCoordU_in_box k
        rw [hfc] at hbox
        have hh := hheal ((fx : Int) - 16) ((fy : Int) - 16) hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
        have hp5 : evolve g 5 (0, 0) = evolve g 1 (0, 0) := by
          simpa using evolve_period2_land1 g hp2 5 (0, 0)
        have hsym1 := evolve_preserves_evenD4 hsym 1
        have h11 : evolve g 1 (1, 1) = evolve g 1 (0, 0) := by
          have h1 := hsym1.1 0 1
          have h2 := hsym1.2.1 0 0
          simpa using h1.trans (by simpa using h2)
        simpa [h11, hp5] using hh
      | false =>
        dsimp only
        cases hlc : (Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                     Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1))) with
        | true =>
          dsimp only
          rcases unpack_packKeyU (k + 1) (t' + 1) ux uy hfid ht (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
          rw [hf, ht2, hx, hy]
          simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid, hfc]
        | false =>
          dsimp only
          rcases horb (Nat.land (t' + 1) 1) with ⟨⟨hrx, hry⟩, heq⟩
          generalize hrxv : (match Nat.ble 17 ux with | true => ux | false => 33 - ux) = rx at hrx heq ⊢
          generalize hryv : (match Nat.ble 17 uy with | true => uy | false => 33 - uy) = ry at hry heq ⊢
          have hout :
              ((ux : Int) - 16 > ((fx : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((fx : Int) - 16) > ((ux : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((uy : Int) - 16) > ((fy : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((fy : Int) - 16) > ((uy : Int) - 16) + ((t' + 1 : Nat) : Int)) := by
            by_cases h1 : ux ≤ fx + (t' + 1) ∧ fx ≤ ux + (t' + 1) ∧ uy ≤ fy + (t' + 1) ∧ fy ≤ uy + (t' + 1)
            · have htr : (Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                          Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1))) = true := by
                simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2.1⟩, h1.2.2.2⟩
              rw [htr] at hlc; cases hlc
            · omega
          rw [evolve_flipCell_outside g ((fx : Int) - 16, (fy : Int) - 16) (t' + 1)
                ((ux : Int) - 16, (uy : Int) - 16) hout,
              evolve_period2_land1 g hp2 (t' + 1)]
          cases hle : Nat.ble ry rx <;> rw [hle] at heq <;> dsimp only at heq ⊢
          · rcases unpack_packKeyU 0 (Nat.land (t' + 1) 1) ry rx (by omega) (nat_land1_lt16 (t' + 1)) hry hrx with ⟨hf, ht2, hx, hy⟩
            rw [hf, ht2, hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid]; exact heq
          · rcases unpack_packKeyU 0 (Nat.land (t' + 1) 1) rx ry (by omega) (nat_land1_lt16 (t' + 1)) hrx hry with ⟨hf, ht2, hx, hy⟩
            rw [hf, ht2, hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2EvenD4TrueGrid]; exact heq

/-- **主定理 3（偶中心 `D₄` 对称周期-2 的 5 步 `R = 2` 自愈不可能性）**：
    对任意关于 `(1/2, 1/2)` 具有 `D₄` 对称性的周期-2 构型 `g`，若 `step g (0, 0) = true`，
    则不可能在 `(0, 0)` 处对 `[-2, 2]²` 内单格翻转实现 5 步自愈。 -/
theorem no_5step_evenD4_p2_R2_selfHealing (g : Grid) (hsym : IsEvenD4 g) (hp2 : evolve g 2 = g)
    (h1 : step g (0, 0) = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 5 (0, 0) = evolve g 5 (0, 0)) : False := by
  apply verifyZeroTseitinLRAT16_sound_box (p2EvenD4TrueGrid g)
    (fun fid t p => by
      cases fid with
      | zero => rfl
      | succ k =>
        change step (evolve (flipCell g _) t) p = step (p2EvenD4TrueGrid g (k + 1) t) p
        congr 1)
    p2EvenD4T5NormU
    3 30 (by omega) (by omega)
    (p2EvenD4T5NormU_sound g hsym hp2 hheal)
    10 955 9 479 11 1050
    p2EvenD4T5Goals
    (by
      intro fid t ux uy targ v hm
      simp only [p2EvenD4T5Goals, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by simpa [p2EvenD4TrueGrid, evolve] using h1⟩)
    p2EvenD4T5VarBlocks p2EvenD4T5CoreBlocks p2EvenD4T5LratBlocks
    p2EvenD4T5_coreBox_ok
    p2EvenD4T5_lrat16_ok

/-- 非空见证 2（关于 `(1/2, 1/2)` 对称的 `2×2` 方块）：满足 `IsEvenD4 ∧ evolve g 2 = g ∧ step g (0,0) = true`。 -/
def evenD4BlockGrid : Grid :=
  fun p => decide ((p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))

theorem evenD4BlockGrid_witness :
    IsEvenD4 evenD4BlockGrid ∧
    evolve evenD4BlockGrid 2 = evenD4BlockGrid ∧
    step evenD4BlockGrid (0, 0) = true := by
  have hsym : IsEvenD4 evenD4BlockGrid := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y; simp only [evenD4BlockGrid]; apply decide_eq_decide.mpr; omega
    · intro x y; simp only [evenD4BlockGrid]; apply decide_eq_decide.mpr; omega
    · intro x y; simp only [evenD4BlockGrid]; apply decide_eq_decide.mpr; omega
  have hstill : step evenD4BlockGrid = evenD4BlockGrid := by
    funext ⟨x, y⟩
    by_cases hx : -1 ≤ x ∧ x ≤ 2
    · by_cases hy : -1 ≤ y ∧ y ≤ 2
      · rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        have hx' : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
        have hy' : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
        rcases hx' with rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl <;>
        decide
      · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            evenD4BlockGrid (x + dx, y + dy) = false := by
          intro dx dy _ _ _ _; simp only [evenD4BlockGrid, decide_eq_false_iff_not]; omega
        have h00 : evenD4BlockGrid (x, y) = false := by
          simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
        have hlhs : step evenD4BlockGrid (x, y) = false := by
          unfold step liveNeighbors coordAdd; dsimp only
          rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
              hzero 1 0 (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
              hzero 0 1 (by omega) (by omega) (by omega) (by omega),
              hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
          rfl
        have hrhs : evenD4BlockGrid (x, y) = false := by
          simp only [evenD4BlockGrid, decide_eq_false_iff_not]; omega
        rw [hlhs, hrhs]
    · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          evenD4BlockGrid (x + dx, y + dy) = false := by
        intro dx dy _ _ _ _; simp only [evenD4BlockGrid, decide_eq_false_iff_not]; omega
      have h00 : evenD4BlockGrid (x, y) = false := by
        simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
      have hlhs : step evenD4BlockGrid (x, y) = false := by
        unfold step liveNeighbors coordAdd; dsimp only
        rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
            hzero 1 0 (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hzero 0 1 (by omega) (by omega) (by omega) (by omega),
            hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
        rfl
      have hrhs : evenD4BlockGrid (x, y) = false := by
        simp only [evenD4BlockGrid, decide_eq_false_iff_not]; omega
      rw [hlhs, hrhs]
  refine ⟨hsym, ?_, ?_⟩
  · change step (step evenD4BlockGrid) = evenD4BlockGrid
    rw [hstill, hstill]
  · rw [hstill]; decide

/-! ## 五、定理 4：奇中心 `D₄` 对称周期-2 的 6 步 `R = 1`（仅 6 翻转！）自愈不可能性 -/

private theorem p2OddD4T6_coreBox_ok :
    allCoreCoordsIn 3 30 12 2163 p2OddD4T6CoreBlocks = true := rfl

private def p2OddD4TrueGrid (g : Grid) (fid t : Nat) (p : Coord) : Bool :=
  match fid with
  | 0 => evolve g t p
  | k + 1 =>
    let (fx, fy) := p2OddD4T6FlipCoordU (k + 1)
    evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) t p

private theorem p2OddD4T6FlipCoordU_in_box (k : Nat) :
    let (fx, fy) := p2OddD4T6FlipCoordU (k + 1)
    0 ≤ (fx : Int) - 16 ∧ (fx : Int) - 16 ≤ 2 ∧
    0 ≤ (fy : Int) - 16 ∧ (fy : Int) - 16 ≤ 1 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 =>
    have hdef : p2OddD4T6FlipCoordU (n + 6 + 1) = (16, 16) := rfl
    rw [hdef]; decide

private theorem oddD4_orb_eq {h : Grid} (hsym : IsOddD4 h) (ux uy : Nat)
    (hux1 : 2 ≤ ux) (hux2 : ux ≤ 31) (huy1 : 2 ≤ uy) (huy2 : uy ≤ 31) :
    let rx := match Nat.ble 16 ux with | true => ux | false => 32 - ux
    let ry := match Nat.ble 16 uy with | true => uy | false => 32 - uy
    (rx < 32 ∧ ry < 32) ∧
    (h ((ux : Int) - 16, (uy : Int) - 16) =
      match Nat.ble ry rx with
      | true  => h ((rx : Int) - 16, (ry : Int) - 16)
      | false => h ((ry : Int) - 16, (rx : Int) - 16)) := by
  dsimp only
  have hrx_lt : (match Nat.ble 16 ux with | true => ux | false => 32 - ux) < 32 := by
    cases hb : Nat.ble 16 ux
    · have : ¬(16 ≤ ux) := by intro hle; rw [Nat.ble_eq.mpr hle] at hb; cases hb
      change 32 - ux < 32; omega
    · change ux < 32; omega
  have hry_lt : (match Nat.ble 16 uy with | true => uy | false => 32 - uy) < 32 := by
    cases hb : Nat.ble 16 uy
    · have : ¬(16 ≤ uy) := by intro hle; rw [Nat.ble_eq.mpr hle] at hb; cases hb
      change 32 - uy < 32; omega
    · change uy < 32; omega
  have hrx_eq : ∀ y : Int,
      h (((match Nat.ble 16 ux with | true => ux | false => 32 - ux : Nat) : Int) - 16, y) =
      h ((ux : Int) - 16, y) := by
    intro y
    cases hb : Nat.ble 16 ux
    · have hlt : ux < 16 := by
        by_cases hge : 16 ≤ ux
        · rw [Nat.ble_eq.mpr hge] at hb; cases hb
        · omega
      have h1 : (((32 - ux : Nat) : Int) - 16) = -((ux : Int) - 16) := by omega
      change h ((((32 - ux : Nat) : Int) - 16), y) = _; rw [h1, hsym.1]
    · rfl
  have hry_eq : ∀ x : Int,
      h (x, ((match Nat.ble 16 uy with | true => uy | false => 32 - uy : Nat) : Int) - 16) =
      h (x, (uy : Int) - 16) := by
    intro x
    cases hb : Nat.ble 16 uy
    · have hlt : uy < 16 := by
        by_cases hge : 16 ≤ uy
        · rw [Nat.ble_eq.mpr hge] at hb; cases hb
        · omega
      have h1 : (((32 - uy : Nat) : Int) - 16) = -((uy : Int) - 16) := by omega
      change h (x, (((32 - uy : Nat) : Int) - 16)) = _; rw [h1, hsym.2.1]
    · rfl
  refine ⟨⟨hrx_lt, hry_lt⟩, ?_⟩
  let rx := match Nat.ble 16 ux with | true => ux | false => 32 - ux
  let ry := match Nat.ble 16 uy with | true => uy | false => 32 - uy
  have hxy : h ((rx : Int) - 16, (ry : Int) - 16) = h ((ux : Int) - 16, (uy : Int) - 16) := by
    rw [hrx_eq, hry_eq]
  cases Nat.ble ry rx
  · change h ((ux : Int) - 16, (uy : Int) - 16) = h ((ry : Int) - 16, (rx : Int) - 16)
    rw [← hxy, hsym.2.2]
  · exact hxy.symm

private theorem p2OddD4T6NormU_sound (g : Grid) (hsym : IsOddD4 g) (hp2 : evolve g 2 = g)
    (hheal : ∀ ex ey : Int, 0 ≤ ex → ex ≤ 2 → 0 ≤ ey → ey ≤ 1 →
      evolve (flipCell g (ex, ey)) 6 (1, 0) = g (1, 0)) :
    ∀ fid t ux uy, fid < 32 → t < 16 → 2 ≤ ux → ux ≤ 31 → 2 ≤ uy → uy ≤ 31 →
      let (keyE, negB) := p2OddD4T6NormU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      p2OddD4TrueGrid g fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(p2OddD4TrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else p2OddD4TrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16) := by
  intro fid t ux uy hfid ht hux1 hux2 huy1 huy2
  have horb := fun t0 => oddD4_orb_eq (evolve_preserves_oddD4 hsym t0) ux uy hux1 hux2 huy1 huy2
  cases fid with
  | zero =>
    dsimp only [p2OddD4T6NormU, p2OddD4TrueGrid]
    rcases horb (Nat.land t 1) with ⟨⟨hrx, hry⟩, heq⟩
    let rx := match Nat.ble 16 ux with | true => ux | false => 32 - ux
    let ry := match Nat.ble 16 uy with | true => uy | false => 32 - uy
    rw [evolve_period2_land1 g hp2 t]
    change evolve g (Nat.land t 1) ((ux : Int) - 16, (uy : Int) - 16) =
      let p :=
        match Nat.ble ry rx with
        | true  => (packKeyU 0 (Nat.land t 1) rx ry, false)
        | false => (packKeyU 0 (Nat.land t 1) ry rx, false)
      if p.2 then !(p2OddD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
        (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
         ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16))
      else p2OddD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
        (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
         ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16)
    change evolve g (Nat.land t 1) ((ux : Int) - 16, (uy : Int) - 16) =
      match Nat.ble ry rx with
      | true  => evolve g (Nat.land t 1) ((rx : Int) - 16, (ry : Int) - 16)
      | false => evolve g (Nat.land t 1) ((ry : Int) - 16, (rx : Int) - 16) at heq
    cases hle : Nat.ble ry rx <;> simp only [hle] at heq ⊢
    · rcases unpack_packKeyU 0 (Nat.land t 1) ry rx (by omega) (nat_land1_lt16 t) hry hrx with ⟨hf, ht', hx, hy⟩
      rw [hf, ht', hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid]; exact heq
    · rcases unpack_packKeyU 0 (Nat.land t 1) rx ry (by omega) (nat_land1_lt16 t) hrx hry with ⟨hf, ht', hx, hy⟩
      rw [hf, ht', hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid]; exact heq
  | succ k =>
    dsimp only [p2OddD4T6NormU, p2OddD4TrueGrid]
    generalize hfc : p2OddD4T6FlipCoordU (k + 1) = fc
    rcases fc with ⟨fx, fy⟩
    dsimp only
    cases t with
    | zero =>
      rcases horb 0 with ⟨⟨hrx, hry⟩, heq⟩
      let rx := match Nat.ble 16 ux with | true => ux | false => 32 - ux
      let ry := match Nat.ble 16 uy with | true => uy | false => 32 - uy
      change (if ((ux : Int) - 16, (uy : Int) - 16) = ((fx : Int) - 16, (fy : Int) - 16)
              then !g ((ux : Int) - 16, (uy : Int) - 16) else g ((ux : Int) - 16, (uy : Int) - 16)) =
        let p :=
          match Nat.ble ry rx with
          | true  => (packKeyU 0 0 rx ry, Nat.beq ux fx && Nat.beq uy fy)
          | false => (packKeyU 0 0 ry rx, Nat.beq ux fx && Nat.beq uy fy)
        if p.2 then !(p2OddD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16))
        else p2OddD4TrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16)
      change g ((ux : Int) - 16, (uy : Int) - 16) =
        match Nat.ble ry rx with
        | true  => g ((rx : Int) - 16, (ry : Int) - 16)
        | false => g ((ry : Int) - 16, (rx : Int) - 16) at heq
      cases hle : Nat.ble ry rx <;> simp only [hle] at heq ⊢
      · rcases unpack_packKeyU 0 0 ry rx (by omega) (by omega) hry hrx with ⟨hf, ht', hx, hy⟩
        rw [hf, ht', hx, hy]; dsimp only [p2OddD4TrueGrid, evolve]
        cases hxy : (Nat.beq ux fx && Nat.beq uy fy) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          simp [heq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : ((ux : Int) - 16, (uy : Int) - 16) ≠ ((fx : Int) - 16, (fy : Int) - 16) := by
            intro h1; simp only [Prod.mk.injEq] at h1
            have : ux = fx := by omega
            have : uy = fy := by omega
            subst_vars; simp at hxy
          simp [hne, heq]
      · rcases unpack_packKeyU 0 0 rx ry (by omega) (by omega) hrx hry with ⟨hf, ht', hx, hy⟩
        rw [hf, ht', hx, hy]; dsimp only [p2OddD4TrueGrid, evolve]
        cases hxy : (Nat.beq ux fx && Nat.beq uy fy) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          simp [heq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : ((ux : Int) - 16, (uy : Int) - 16) ≠ ((fx : Int) - 16, (fy : Int) - 16) := by
            intro h1; simp only [Prod.mk.injEq] at h1
            have : ux = fx := by omega
            have : uy = fy := by omega
            subst_vars; simp at hxy
          simp [hne, heq]
    | succ t' =>
      change evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) (t' + 1) ((ux : Int) - 16, (uy : Int) - 16) =
        let p :=
          match Nat.beq (t' + 1) 6 && Nat.beq ux 17 && Nat.beq uy 16 with
          | true => (packKeyU 0 0 17 16, false)
          | false =>
            match Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                  Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1)) with
            | true => (packKeyU (k + 1) (t' + 1) ux uy, false)
            | false =>
              let rx := match Nat.ble 16 ux with | true => ux | false => 32 - ux
              let ry := match Nat.ble 16 uy with | true => uy | false => 32 - uy
              match Nat.ble ry rx with
              | true  => (packKeyU 0 (Nat.land (t' + 1) 1) rx ry, false)
              | false => (packKeyU 0 (Nat.land (t' + 1) 1) ry rx, false)
        let f' := Nat.land p.1 31
        let t'' := Nat.land (Nat.shiftRight p.1 5) 15
        let x' := Nat.land (Nat.shiftRight p.1 9) 31
        let y' := Nat.land (Nat.shiftRight p.1 14) 31
        if p.2 then !(p2OddD4TrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16))
        else p2OddD4TrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16)
      dsimp only
      cases h60 : (Nat.beq (t' + 1) 6 && Nat.beq ux 17 && Nat.beq uy 16) with
      | true =>
        dsimp only
        rcases unpack_packKeyU 0 0 17 16 (by omega) (by omega) (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
        rw [hf, ht2, hx, hy]
        simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid]
        simp only [Bool.and_eq_true, Nat.beq_eq] at h60
        rcases h60 with ⟨⟨ht6eq, hux17⟩, huy16⟩
        rw [ht6eq, hux17, huy16]
        have hbox := p2OddD4T6FlipCoordU_in_box k
        rw [hfc] at hbox
        simpa [evolve] using hheal ((fx : Int) - 16) ((fy : Int) - 16) hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      | false =>
        dsimp only
        cases hlc : (Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                     Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1))) with
        | true =>
          dsimp only
          rcases unpack_packKeyU (k + 1) (t' + 1) ux uy hfid ht (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
          rw [hf, ht2, hx, hy]
          simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid, hfc]
        | false =>
          dsimp only
          rcases horb (Nat.land (t' + 1) 1) with ⟨⟨hrx, hry⟩, heq⟩
          generalize hrxv : (match Nat.ble 16 ux with | true => ux | false => 32 - ux) = rx at hrx heq ⊢
          generalize hryv : (match Nat.ble 16 uy with | true => uy | false => 32 - uy) = ry at hry heq ⊢
          have hout :
              ((ux : Int) - 16 > ((fx : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((fx : Int) - 16) > ((ux : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((uy : Int) - 16) > ((fy : Int) - 16) + ((t' + 1 : Nat) : Int) ∨
               ((fy : Int) - 16) > ((uy : Int) - 16) + ((t' + 1 : Nat) : Int)) := by
            by_cases h1 : ux ≤ fx + (t' + 1) ∧ fx ≤ ux + (t' + 1) ∧ uy ≤ fy + (t' + 1) ∧ fy ≤ uy + (t' + 1)
            · have htr : (Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                          Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1))) = true := by
                simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2.1⟩, h1.2.2.2⟩
              rw [htr] at hlc; cases hlc
            · omega
          rw [evolve_flipCell_outside g ((fx : Int) - 16, (fy : Int) - 16) (t' + 1)
                ((ux : Int) - 16, (uy : Int) - 16) hout,
              evolve_period2_land1 g hp2 (t' + 1)]
          cases hle : Nat.ble ry rx <;> rw [hle] at heq <;> dsimp only at heq ⊢
          · rcases unpack_packKeyU 0 (Nat.land (t' + 1) 1) ry rx (by omega) (nat_land1_lt16 (t' + 1)) hry hrx with ⟨hf, ht2, hx, hy⟩
            rw [hf, ht2, hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid]; exact heq
          · rcases unpack_packKeyU 0 (Nat.land (t' + 1) 1) rx ry (by omega) (nat_land1_lt16 (t' + 1)) hrx hry with ⟨hf, ht2, hx, hy⟩
            rw [hf, ht2, hx, hy]; simp only [Bool.false_eq_true, ↓reduceIte, p2OddD4TrueGrid]; exact heq

/-- **主定理 4A（奇中心 `D₄` 对称周期-2 的 6 步仅 6 翻转 `R = 1` 自愈不可能性）**：
    对任意关于原点具有 `D₄` 对称性的周期-2 构型 `g`，若 `g (1, 0) = true`，则不可能在 `(1, 0)`
    处对 1-邻域上半部仅 6 个翻转 `{0,1,2} × {0,1}` 实现 6 步自愈。 -/
theorem no_6step_oddD4_p2_R1_selfHealing (g : Grid) (hsym : IsOddD4 g) (hp2 : evolve g 2 = g)
    (h10 : g (1, 0) = true)
    (hheal : ∀ ex ey : Int, 0 ≤ ex → ex ≤ 2 → 0 ≤ ey → ey ≤ 1 →
      evolve (flipCell g (ex, ey)) 6 (1, 0) = evolve g 6 (1, 0)) : False := by
  have hp6 : evolve g 6 (1, 0) = g (1, 0) := by
    simpa [evolve] using evolve_period2_land1 g hp2 6 (1, 0)
  have hheal' : ∀ ex ey : Int, 0 ≤ ex → ex ≤ 2 → 0 ≤ ey → ey ≤ 1 →
      evolve (flipCell g (ex, ey)) 6 (1, 0) = g (1, 0) := fun ex ey h1 h2 h3 h4 =>
    (hheal ex ey h1 h2 h3 h4).trans hp6
  apply verifyZeroTseitinLRAT16_sound_box (p2OddD4TrueGrid g)
    (fun fid t p => by
      cases fid with
      | zero => rfl
      | succ k =>
        change step (evolve (flipCell g _) t) p = step (p2OddD4TrueGrid g (k + 1) t) p
        congr 1)
    p2OddD4T6NormU
    3 30 (by omega) (by omega)
    (p2OddD4T6NormU_sound g hsym hp2 hheal')
    10 734 12 2163 10 741
    p2OddD4T6Goals
    (by
      intro fid t ux uy targ v hm
      simp only [p2OddD4T6Goals, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by simpa [p2OddD4TrueGrid, evolve] using h10⟩)
    p2OddD4T6VarBlocks p2OddD4T6CoreBlocks p2OddD4T6LratBlocks
    p2OddD4T6_coreBox_ok
    p2OddD4T6_lrat16_ok

/-- **推论 4B（奇中心 `D₄` 对称周期-2 的完整 `R = 1` 球面 6 步自愈不可能性）**。 -/
theorem no_6step_oddD4_p2_R1_ball_selfHealing (g : Grid) (hsym : IsOddD4 g) (hp2 : evolve g 2 = g)
    (h10 : g (1, 0) = true)
    (hheal : ∀ ex ey : Int, 0 ≤ ex → ex ≤ 2 → -1 ≤ ey → ey ≤ 1 →
      evolve (flipCell g (ex, ey)) 6 (1, 0) = evolve g 6 (1, 0)) : False :=
  no_6step_oddD4_p2_R1_selfHealing g hsym hp2 h10
    (fun ex ey h1 h2 h3 h4 => hheal ex ey h1 h2 (by omega) h4)

/-- 非空见证 3（关于原点对称的浴盆 Tub）：满足 `IsOddD4 ∧ evolve g 2 = g ∧ g (1,0) = true`。 -/
def oddD4TubGrid : Grid :=
  fun p => decide (p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1))

theorem oddD4TubGrid_witness :
    IsOddD4 oddD4TubGrid ∧
    evolve oddD4TubGrid 2 = oddD4TubGrid ∧
    oddD4TubGrid (1, 0) = true := by
  have hsym : IsOddD4 oddD4TubGrid := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y; simp only [oddD4TubGrid]; apply decide_eq_decide.mpr; simp only [Prod.mk.injEq]; omega
    · intro x y; simp only [oddD4TubGrid]; apply decide_eq_decide.mpr; simp only [Prod.mk.injEq]; omega
    · intro x y; simp only [oddD4TubGrid]; apply decide_eq_decide.mpr; simp only [Prod.mk.injEq]; omega
  have hstill : step oddD4TubGrid = oddD4TubGrid := by
    funext ⟨x, y⟩
    by_cases hx : -2 ≤ x ∧ x ≤ 2
    · by_cases hy : -2 ≤ y ∧ y ≤ 2
      · rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
        have hy' : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
        rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
        decide
      · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            oddD4TubGrid (x + dx, y + dy) = false := by
          intro dx dy _ _ _ _; simp only [oddD4TubGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
        have h00 : oddD4TubGrid (x, y) = false := by
          simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
        have hlhs : step oddD4TubGrid (x, y) = false := by
          unfold step liveNeighbors coordAdd; dsimp only
          rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
              hzero 1 0 (by omega) (by omega) (by omega) (by omega),
              hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
              hzero 0 1 (by omega) (by omega) (by omega) (by omega),
              hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
          rfl
        have hrhs : oddD4TubGrid (x, y) = false := by
          simp only [oddD4TubGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
        rw [hlhs, hrhs]
    · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          oddD4TubGrid (x + dx, y + dy) = false := by
        intro dx dy _ _ _ _; simp only [oddD4TubGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
      have h00 : oddD4TubGrid (x, y) = false := by
        simpa using hzero 0 0 (by omega) (by omega) (by omega) (by omega)
      have hlhs : step oddD4TubGrid (x, y) = false := by
        unfold step liveNeighbors coordAdd; dsimp only
        rw [hzero (-1) (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 0 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero 1 (-1) (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 0 (by omega) (by omega) (by omega) (by omega),
            hzero 1 0 (by omega) (by omega) (by omega) (by omega),
            hzero (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hzero 0 1 (by omega) (by omega) (by omega) (by omega),
            hzero 1 1 (by omega) (by omega) (by omega) (by omega), h00]
        rfl
      have hrhs : oddD4TubGrid (x, y) = false := by
        simp only [oddD4TubGrid, decide_eq_false_iff_not, Prod.mk.injEq]; omega
      rw [hlhs, hrhs]
  refine ⟨hsym, ?_, by decide⟩
  change step (step oddD4TubGrid) = oddD4TubGrid
  rw [hstill, hstill]

end IceNineLife
