/-
  SharpObstructions.lean

  标准康威生命游戏（B3/S23）中的五项锐利边界、不可改进性与普适重燃定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  1. **周期-7 半平面 `c/2` 行波定理（`waveP7_concrete_halfplane_barrier` 与 `waveP7_kleene3_half_c_sharp`）**：
     构造周期 7 的纯垂直条纹格局 `##...#.`（`x % 7 ∈ {0, 1, 5}`），严格证明无论左侧半平面
     `x < 0` 放置何种对抗性初始状态，在精确 B3/S23 演化下 `x ≥ k` 区域在 `t = 2k` 与 `t = 2k + 1`
     始终完全确定且精确平移 `1` 列；同时证明 `BlackHoleObstructions.lean` 中的 `kleene3_erosion_half_c`
     （`v ≥ c/2`）**100% 锐利不可改进**——不仅是 Kleene 三值逻辑的紧界，更是**任何可靠抽象解释域**
     乃至精确 B3/S23 半平面侵蚀速度的绝对上限！

  2. **任意尺寸全活方盒 1 拍超光锥死核地平线定理（`solidBox_dead_horizon_R_plus_1`）**：
     对任意 `R ≥ 2`，全活 `(2R+1)×(2R+1)` 方盒 `InBox R` 在任意外部背景下强制原点 `(0, 0)`
     于全部 `1 ≤ t ≤ R + 1`（超出首达光锥 `R` 恰好 1 拍！）保持死亡。

  3. **`3×3` 核心在 `T = 2` 的精确完全可控性定理（`solidRing5x5_kills_every_3x3_at_T2` 与 `every_3x3_reignited_at_T2`）**：
     - 单个全 1 外环（16 格 `[-2, 2]² \ [-1, 1]²`）在 `T = 2` 强制全部 512 种 `3×3` 核心的原点归零；
     - 显式 10 个 `5×5` 外部见证集合在 `T = 2` 强制全部 512 种 `3×3` 核心的原点重燃为活。

  4. **`P = 3` 柱面无右镜像人字形半平面防火墙（`wallP3_chevron_emptyRight_inv`）**：
     在 `y`-周期 `P = 3` 柱面上，两列静态人字形（`x=2: 1,1,0`, `x=3: 0,1,1`）搭配 `x = 1` 全死与
     `x = 0` 活细胞数 ≠ 1，无需任何右镜像边界即可抵御任意 `x < 0` 周期对抗，同时维持 `x ∈ {2, 3}`
     永久存活（¬B）与整个右侧半平面 `x ≥ 4` 永久全死（D），给出无镜像半平面 `D ∧ ¬B` 显式见证。

  5. **有限支撑湮灭 ⇒ 全平面任意格点任意晚可重燃原理（`finiteSupport_annihilation_reignitable_at`）**：
     若任意有限种子 `seed` 存在有限支撑背景使其在某有限步 `T₀` 全平面归零，则对平面上**任意**目标格点 `q`
     与任意时刻 `T`，均存在匹配 `seed` 的格局在某 `t ≥ T` 点亮 `q`（从而严格否定永久死核 `D` 与超稳定 `S`）。
-/

import IceNineLife.BlackHoleObstructions
import IceNineLife.DeadCoreAndObliteration

namespace IceNineLife

/-! ### 第一部分：周期-7 `c/2` 行波与 `kleene3_erosion_half_c` 的 100% 锐利性 -/

/-- 周期-7 行波的第 0 相位：`##...#.`（`x % 7 ∈ {0, 1, 5}`）。 -/
def waveP7Phase0 (x : Int) : Bool :=
  decide (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 5)

/-- 周期-7 行波的第 1 相位：`..#.##.`（`x % 7 ∈ {2, 4, 5}`）。 -/
def waveP7Phase1 (x : Int) : Bool :=
  decide (x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5)

/-- 将布尔值嵌入三值 Kleene 逻辑 `TriVal`。 -/
def triOfBool : Bool → TriVal
  | true  => .alive
  | false => .dead

private theorem step_vertical_stripe (g : Grid) (x y : Int) (bL bC bR : Bool)
    (hL : ∀ dy : Int, -1 ≤ dy → dy ≤ 1 → g (x + -1, y + dy) = bL)
    (hC : ∀ dy : Int, -1 ≤ dy → dy ≤ 1 → g (x + 0, y + dy) = bC)
    (hR : ∀ dy : Int, -1 ≤ dy → dy ≤ 1 → g (x + 1, y + dy) = bR) :
    step g (x, y) = lifeRule bC (3 * boolToNat bL + 2 * boolToNat bC + 3 * boolToNat bR) := by
  have hself : g (x, y) = bC := by
    have h := hC 0 (by omega) (by omega)
    simpa only [Int.add_zero] using h
  simp only [step, liveNeighbors, coordAdd, hself,
    hL (-1) (by omega) (by omega), hL 0 (by omega) (by omega), hL 1 (by omega) (by omega),
    hC (-1) (by omega) (by omega), hC 1 (by omega) (by omega),
    hR (-1) (by omega) (by omega), hR 0 (by omega) (by omega), hR 1 (by omega) (by omega)]
  congr 1; omega

/-- 周期-7 行波偶数步单步不变性：只要 `g` 在 `x ≥ k` 上匹配 `waveP7Phase0 (x - k)`
    （对 `x < k` 完全任意！），则演化 1 步后在全部 `x ≥ k` 上精确等于 `waveP7Phase1 (x - k)`！ -/
theorem waveP7_step_even (g : Grid) (k : Int)
    (hg : ∀ x y : Int, x ≥ k → g (x, y) = waveP7Phase0 (x - k)) :
    ∀ x y : Int, x ≥ k → step g (x, y) = waveP7Phase1 (x - k) := by
  intro x y hx
  by_cases h0 : x = k
  · -- 边界列 x = k：自身列 = 1，右侧列 x = k + 1 也是 1 => 已有 5 个活邻，完全免疫左侧 x < k 的任意对抗！
    rw [h0]
    have hC : ∀ dy : Int, g (k + 0, y + dy) = true := fun dy => by
      have := hg (k + 0) (y + dy) (by omega)
      rw [this]; simp [waveP7Phase0]
    have hR : ∀ dy : Int, g (k + 1, y + dy) = true := fun dy => by
      have := hg (k + 1) (y + dy) (by omega)
      rw [this, show k + 1 - k = 1 by omega]; decide
    have hge4 : liveNeighbors g (k, y) ≥ 4 := by
      simp only [liveNeighbors, coordAdd, hC (-1), hC 1, hR (-1), hR 0, hR 1]
      have hbt : boolToNat true = 1 := rfl
      rw [hbt]; omega
    have hdead : step g (k, y) = false := by
      unfold step
      cases g (k, y) <;> cases hln : liveNeighbors g (k, y) with
      | zero => omega
      | succ n1 => cases n1 with
        | zero => omega
        | succ n2 => cases n2 with
          | zero => omega
          | succ n3 => cases n3 with
            | zero => omega
            | succ _ => rfl
    rw [hdead]; simp [waveP7Phase1]
  · -- 内部列 x ≥ k + 1：左右三列均落在 x ≥ k 内，按 `(x - k) % 7` 逐一验证 7 种余数！
    have hge : x ≥ k + 1 := by omega
    rw [step_vertical_stripe g x y
      (waveP7Phase0 (x - k - 1)) (waveP7Phase0 (x - k)) (waveP7Phase0 (x - k + 1))
      (fun dy _ _ => by rw [hg (x + -1) (y + dy) (by omega)]; congr 1; omega)
      (fun dy _ _ => by rw [hg (x + 0) (y + dy) (by omega)]; congr 1; omega)
      (fun dy _ _ => by rw [hg (x + 1) (y + dy) (by omega)]; congr 1; omega)]
    have hr0 : 0 ≤ (x - k) % 7 := Int.emod_nonneg (x - k) (by omega)
    have hr7 : (x - k) % 7 < 7 := Int.emod_lt_of_pos (x - k) (by omega)
    have hcs : (x - k) % 7 = 0 ∨ (x - k) % 7 = 1 ∨ (x - k) % 7 = 2 ∨ (x - k) % 7 = 3 ∨
               (x - k) % 7 = 4 ∨ (x - k) % 7 = 5 ∨ (x - k) % 7 = 6 := by omega
    rcases hcs with h | h | h | h | h | h | h
    · have hm : (x - k - 1) % 7 = 6 := by omega
      have hp : (x - k + 1) % 7 = 1 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 0 := by omega
      have hp : (x - k + 1) % 7 = 2 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 1 := by omega
      have hp : (x - k + 1) % 7 = 3 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 2 := by omega
      have hp : (x - k + 1) % 7 = 4 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 3 := by omega
      have hp : (x - k + 1) % 7 = 5 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 4 := by omega
      have hp : (x - k + 1) % 7 = 6 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]
    · have hm : (x - k - 1) % 7 = 5 := by omega
      have hp : (x - k + 1) % 7 = 0 := by omega
      simp [waveP7Phase0, waveP7Phase1, h, hm, hp, boolToNat, lifeRule]

/-- 周期-7 行波奇数步单步不变性：只要 `g` 在 `x ≥ k` 上匹配 `waveP7Phase1 (x - k)`，
    则再演化 1 步后在全部 `x ≥ k + 1` 上精确回到右移 1 列的 `waveP7Phase0 (x - (k + 1))`！ -/
theorem waveP7_step_odd (g : Grid) (k : Int)
    (hg : ∀ x y : Int, x ≥ k → g (x, y) = waveP7Phase1 (x - k)) :
    ∀ x y : Int, x ≥ k + 1 → step g (x, y) = waveP7Phase0 (x - (k + 1)) := by
  intro x y hx
  rw [step_vertical_stripe g x y
    (waveP7Phase1 (x - k - 1)) (waveP7Phase1 (x - k)) (waveP7Phase1 (x - k + 1))
    (fun dy _ _ => by rw [hg (x + -1) (y + dy) (by omega)]; congr 1; omega)
    (fun dy _ _ => by rw [hg (x + 0) (y + dy) (by omega)]; congr 1; omega)
    (fun dy _ _ => by rw [hg (x + 1) (y + dy) (by omega)]; congr 1; omega)]
  have hr0 : 0 ≤ (x - k) % 7 := Int.emod_nonneg (x - k) (by omega)
  have hr7 : (x - k) % 7 < 7 := Int.emod_lt_of_pos (x - k) (by omega)
  have hcs : (x - k) % 7 = 0 ∨ (x - k) % 7 = 1 ∨ (x - k) % 7 = 2 ∨ (x - k) % 7 = 3 ∨
             (x - k) % 7 = 4 ∨ (x - k) % 7 = 5 ∨ (x - k) % 7 = 6 := by omega
  rcases hcs with h | h | h | h | h | h | h
  · have hm : (x - k - 1) % 7 = 6 := by omega
    have hp : (x - k + 1) % 7 = 1 := by omega
    have hs : (x - (k + 1)) % 7 = 6 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 0 := by omega
    have hp : (x - k + 1) % 7 = 2 := by omega
    have hs : (x - (k + 1)) % 7 = 0 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 1 := by omega
    have hp : (x - k + 1) % 7 = 3 := by omega
    have hs : (x - (k + 1)) % 7 = 1 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 2 := by omega
    have hp : (x - k + 1) % 7 = 4 := by omega
    have hs : (x - (k + 1)) % 7 = 2 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 3 := by omega
    have hp : (x - k + 1) % 7 = 5 := by omega
    have hs : (x - (k + 1)) % 7 = 3 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 4 := by omega
    have hp : (x - k + 1) % 7 = 6 := by omega
    have hs : (x - (k + 1)) % 7 = 4 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]
  · have hm : (x - k - 1) % 7 = 5 := by omega
    have hp : (x - k + 1) % 7 = 0 := by omega
    have hs : (x - (k + 1)) % 7 = 5 := by omega
    simp [waveP7Phase0, waveP7Phase1, h, hm, hp, hs, boolToNat, lifeRule]

/-- **主定理（精确 B3/S23 半平面 `c/2` 因果屏障定理）**：
    只要初始格局 `g` 在右半平面 `x ≥ 0` 上等于周期-7 行波 `##...#.`（左半平面 `x < 0` 完全任意！），
    则对一切 `k : Nat` 与一切 `x ≥ k`，第 `2k` 步与第 `2k+1` 步的状态完全不受左半平面影响：
    `evolve g (2 * k) (x, y) = waveP7Phase0 (x - k)` 且
    `evolve g (2 * k + 1) (x, y) = waveP7Phase1 (x - k)`！ -/
theorem waveP7_concrete_halfplane_barrier (g : Grid)
    (hg : ∀ x y : Int, x ≥ 0 → g (x, y) = waveP7Phase0 x) :
    ∀ k : Nat,
      (∀ x y : Int, x ≥ (k : Int) → evolve g (2 * k) (x, y) = waveP7Phase0 (x - (k : Int))) ∧
      (∀ x y : Int, x ≥ (k : Int) → evolve g (2 * k + 1) (x, y) = waveP7Phase1 (x - (k : Int))) := by
  intro k
  induction k with
  | zero =>
    have h0 : ∀ x y : Int, x ≥ 0 → evolve g 0 (x, y) = waveP7Phase0 (x - 0) := fun x y hx => by
      simp [evolve, hg x y hx]
    exact ⟨h0, fun x y hx => waveP7_step_even g 0 h0 x y hx⟩
  | succ m ih =>
    have h2m1 : ∀ x y : Int, x ≥ (m : Int) → evolve g (2 * m + 1) (x, y) = waveP7Phase1 (x - (m : Int)) := ih.2
    have heven : ∀ x y : Int, x ≥ ((m + 1 : Nat) : Int) →
        evolve g (2 * (m + 1)) (x, y) = waveP7Phase0 (x - ((m + 1 : Nat) : Int)) := by
      intro x y hx
      have hsplit : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsplit]
      change step (evolve g (2 * m + 1)) (x, y) = waveP7Phase0 (x - ((m + 1 : Nat) : Int))
      have hres := waveP7_step_odd (evolve g (2 * m + 1)) (m : Int) h2m1 x y (by omega)
      simpa only [Int.natCast_succ] using hres
    have hodd : ∀ x y : Int, x ≥ ((m + 1 : Nat) : Int) →
        evolve g (2 * (m + 1) + 1) (x, y) = waveP7Phase1 (x - ((m + 1 : Nat) : Int)) := by
      intro x y hx
      change step (evolve g (2 * (m + 1))) (x, y) = waveP7Phase1 (x - ((m + 1 : Nat) : Int))
      exact waveP7_step_even (evolve g (2 * (m + 1))) ((m + 1 : Nat) : Int) heven x y hx
    exact ⟨heven, hodd⟩

/-- **推论（`kleene3_erosion_half_c` 100% 锐利性定理）**：
    存在显式右半平面初值 `waveP7Phase0`，使得无论左侧 `x < 0` 取何种对抗值（甚至在 Kleene 三值逻辑与
    一切可靠关系抽象域中），不确定性前沿以**恰好** `c/2` 的速度推进——对所有 `k` 与所有 `x ≥ k`，
    `triEvolve` 在第 `2k` 步与第 `2k + 1` 步上仍然精确确定（绝不为 `.unknown`）！ -/
theorem waveP7_kleene3_half_c_sharp :
    let g0 : TriGrid := fun p => if p.1 < 0 then TriVal.unknown else triOfBool (waveP7Phase0 p.1)
    ∀ k : Nat, ∀ x y : Int, x ≥ (k : Int) →
      triEvolve g0 (2 * k) (x, y) = triOfBool (waveP7Phase0 (x - (k : Int))) ∧
      triEvolve g0 (2 * k + 1) (x, y) = triOfBool (waveP7Phase1 (x - (k : Int))) := by
  intro g0
  have hmin_eq : ∀ b : Bool, triMin (triOfBool b) = boolToNat b := fun b => by cases b <;> rfl
  have hmax_eq : ∀ b : Bool, triMax (triOfBool b) = boolToNat b := fun b => by cases b <;> rfl
  have htri_det : ∀ (b : Bool) (n : Nat), triLifeRule (triOfBool b) n n = triOfBool (lifeRule b n) := by
    intro b n
    cases b <;> cases n with
    | zero => rfl
    | succ n1 => cases n1 with
      | zero => rfl
      | succ n2 => cases n2 with
        | zero => rfl
        | succ n3 => cases n3 with
          | zero => rfl
          | succ _ => simp [triOfBool, triLifeRule, lifeRule]
  have hcompat_even : ∀ (kg : TriGrid) (k : Int),
      (∀ x y : Int, x ≥ k → kg (x, y) = triOfBool (waveP7Phase0 (x - k))) →
      ∀ x y : Int, x ≥ k → triStep kg (x, y) = triOfBool (waveP7Phase1 (x - k)) := by
    intro kg k hkg x y hx
    by_cases h0 : x = k
    · rw [h0]
      have hC : ∀ dy : Int, kg (k + 0, y + dy) = TriVal.alive := fun dy => by
        have := hkg (k + 0) (y + dy) (by omega)
        rw [this]; simp [waveP7Phase0, triOfBool]
      have hR : ∀ dy : Int, kg (k + 1, y + dy) = TriVal.alive := fun dy => by
        have := hkg (k + 1) (y + dy) (by omega)
        rw [this, show k + 1 - k = 1 by omega]; decide
      have hmin : triMinNeighbors kg (k, y) ≥ 4 := by
        simp only [triMinNeighbors, coordAdd, hC (-1), hC 1, hR (-1), hR 0, hR 1, triMin]
        omega
      have hmax : triMaxNeighbors kg (k, y) ≥ 4 := by
        have hself_le : ∀ v : TriVal, triMin v ≤ triMax v := fun v => by cases v <;> decide
        have hle : triMinNeighbors kg (k, y) ≤ triMaxNeighbors kg (k, y) := by
          unfold triMinNeighbors triMaxNeighbors
          have a1 := hself_le (kg (coordAdd (k, y) (-1, -1)))
          have a2 := hself_le (kg (coordAdd (k, y) (-1, 0)))
          have a3 := hself_le (kg (coordAdd (k, y) (-1, 1)))
          have a4 := hself_le (kg (coordAdd (k, y) (0, -1)))
          have a5 := hself_le (kg (coordAdd (k, y) (0, 1)))
          have a6 := hself_le (kg (coordAdd (k, y) (1, -1)))
          have a7 := hself_le (kg (coordAdd (k, y) (1, 0)))
          have a8 := hself_le (kg (coordAdd (k, y) (1, 1)))
          omega
        omega
      have hself : kg (k, y) = TriVal.alive := by
        have := hC 0; simpa only [Int.add_zero] using this
      have hval : triStep kg (k, y) = TriVal.dead := by
        unfold triStep; rw [hself]
        unfold triLifeRule
        have h1 : (2 ≤ triMinNeighbors kg (k, y) && triMaxNeighbors kg (k, y) ≤ 3) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have h2 : (triMaxNeighbors kg (k, y) < 2 || triMinNeighbors kg (k, y) > 3) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        simp [h1, h2]
      rw [hval]; simp [waveP7Phase1, triOfBool]
    · have hge : x ≥ k + 1 := by omega
      have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          kg (x + dx, y + dy) = triOfBool (waveP7Phase0 (x + dx - k)) := fun dx dy h1 _ _ _ =>
        hkg (x + dx) (y + dy) (by omega)
      have hself : kg (x, y) = triOfBool (waveP7Phase0 (x - k)) := by
        have := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
        simpa only [Int.add_zero] using this
      have hm_eq : triMinNeighbors kg (x, y) =
          3 * boolToNat (waveP7Phase0 (x - k - 1)) + 2 * boolToNat (waveP7Phase0 (x - k)) +
          3 * boolToNat (waveP7Phase0 (x - k + 1)) := by
        simp only [triMinNeighbors, coordAdd,
          hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 0 1 (by omega) (by omega) (by omega) (by omega),
          hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 1 0 (by omega) (by omega) (by omega) (by omega),
          hloc 1 1 (by omega) (by omega) (by omega) (by omega), hmin_eq]
        have e1 : x + -1 - k = x - k - 1 := by omega
        have e2 : x + 0 - k = x - k := by omega
        have e3 : x + 1 - k = x - k + 1 := by omega
        rw [e1, e2, e3]; omega
      have hM_eq : triMaxNeighbors kg (x, y) = triMinNeighbors kg (x, y) := by
        rw [hm_eq]
        simp only [triMaxNeighbors, coordAdd,
          hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 0 1 (by omega) (by omega) (by omega) (by omega),
          hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 1 0 (by omega) (by omega) (by omega) (by omega),
          hloc 1 1 (by omega) (by omega) (by omega) (by omega), hmax_eq]
        have e1 : x + -1 - k = x - k - 1 := by omega
        have e2 : x + 0 - k = x - k := by omega
        have e3 : x + 1 - k = x - k + 1 := by omega
        rw [e1, e2, e3]; omega
      unfold triStep
      rw [hself, hM_eq, htri_det, hm_eq]
      congr 1
      have hcon := waveP7_step_even (fun p => waveP7Phase0 (p.1 - k)) k (fun _ _ _ => rfl) x y (by omega)
      rw [step_vertical_stripe (fun p => waveP7Phase0 (p.1 - k)) x y
        (waveP7Phase0 (x - k - 1)) (waveP7Phase0 (x - k)) (waveP7Phase0 (x - k + 1))
        (fun _ _ _ => by congr 1; omega) (fun _ _ _ => by congr 1; omega) (fun _ _ _ => by congr 1; omega)] at hcon
      exact hcon
  have hcompat_odd : ∀ (kg : TriGrid) (k : Int),
      (∀ x y : Int, x ≥ k → kg (x, y) = triOfBool (waveP7Phase1 (x - k))) →
      ∀ x y : Int, x ≥ k + 1 → triStep kg (x, y) = triOfBool (waveP7Phase0 (x - (k + 1))) := by
    intro kg k hkg x y hx
    have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        kg (x + dx, y + dy) = triOfBool (waveP7Phase1 (x + dx - k)) := fun dx dy h1 _ _ _ =>
      hkg (x + dx) (y + dy) (by omega)
    have hself : kg (x, y) = triOfBool (waveP7Phase1 (x - k)) := by
      have := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
      simpa only [Int.add_zero] using this
    have hm_eq : triMinNeighbors kg (x, y) =
        3 * boolToNat (waveP7Phase1 (x - k - 1)) + 2 * boolToNat (waveP7Phase1 (x - k)) +
        3 * boolToNat (waveP7Phase1 (x - k + 1)) := by
      simp only [triMinNeighbors, coordAdd,
        hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
        hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 0 1 (by omega) (by omega) (by omega) (by omega),
        hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 1 0 (by omega) (by omega) (by omega) (by omega),
        hloc 1 1 (by omega) (by omega) (by omega) (by omega), hmin_eq]
      have e1 : x + -1 - k = x - k - 1 := by omega
      have e2 : x + 0 - k = x - k := by omega
      have e3 : x + 1 - k = x - k + 1 := by omega
      rw [e1, e2, e3]; omega
    have hM_eq : triMaxNeighbors kg (x, y) = triMinNeighbors kg (x, y) := by
      rw [hm_eq]
      simp only [triMaxNeighbors, coordAdd,
        hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
        hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 0 1 (by omega) (by omega) (by omega) (by omega),
        hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 1 0 (by omega) (by omega) (by omega) (by omega),
        hloc 1 1 (by omega) (by omega) (by omega) (by omega), hmax_eq]
      have e1 : x + -1 - k = x - k - 1 := by omega
      have e2 : x + 0 - k = x - k := by omega
      have e3 : x + 1 - k = x - k + 1 := by omega
      rw [e1, e2, e3]; omega
    unfold triStep
    rw [hself, hM_eq, htri_det, hm_eq]
    congr 1
    have hcon := waveP7_step_odd (fun p => waveP7Phase1 (p.1 - k)) k (fun _ _ _ => rfl) x y hx
    rw [step_vertical_stripe (fun p => waveP7Phase1 (p.1 - k)) x y
      (waveP7Phase1 (x - k - 1)) (waveP7Phase1 (x - k)) (waveP7Phase1 (x - k + 1))
      (fun _ _ _ => by congr 1; omega) (fun _ _ _ => by congr 1; omega) (fun _ _ _ => by congr 1; omega)] at hcon
    exact hcon
  have hind : ∀ k : Nat,
      (∀ x y : Int, x ≥ (k : Int) → triEvolve g0 (2 * k) (x, y) = triOfBool (waveP7Phase0 (x - (k : Int)))) ∧
      (∀ x y : Int, x ≥ (k : Int) → triEvolve g0 (2 * k + 1) (x, y) = triOfBool (waveP7Phase1 (x - (k : Int)))) := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ x y : Int, x ≥ 0 → triEvolve g0 0 (x, y) = triOfBool (waveP7Phase0 (x - 0)) := by
        intro x y hx
        have hnl : ¬ (x < 0) := by omega
        simp [triEvolve, g0, hnl]
      exact ⟨h0, fun x y hx => hcompat_even g0 0 h0 x y hx⟩
    | succ m ih =>
      have heven : ∀ x y : Int, x ≥ ((m + 1 : Nat) : Int) →
          triEvolve g0 (2 * (m + 1)) (x, y) = triOfBool (waveP7Phase0 (x - ((m + 1 : Nat) : Int))) := by
        intro x y hx
        have hsplit : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hsplit]
        change triStep (triEvolve g0 (2 * m + 1)) (x, y) = triOfBool (waveP7Phase0 (x - ((m + 1 : Nat) : Int)))
        have hres := hcompat_odd (triEvolve g0 (2 * m + 1)) (m : Int) ih.2 x y (by omega)
        simpa only [Int.natCast_succ] using hres
      have hodd : ∀ x y : Int, x ≥ ((m + 1 : Nat) : Int) →
          triEvolve g0 (2 * (m + 1) + 1) (x, y) = triOfBool (waveP7Phase1 (x - ((m + 1 : Nat) : Int))) := by
        intro x y hx
        change triStep (triEvolve g0 (2 * (m + 1))) (x, y) = triOfBool (waveP7Phase1 (x - ((m + 1 : Nat) : Int)))
        exact hcompat_even (triEvolve g0 (2 * (m + 1))) ((m + 1 : Nat) : Int) heven x y hx
      exact ⟨heven, hodd⟩
  intro k x y hx
  exact ⟨(hind k).1 x y hx, (hind k).2 x y hx⟩

/-! ### 第二部分：任意尺寸全活方盒 `(2R+1)×(2R+1)` (`R ≥ 2`) 的 1 拍超光锥死核地平线定理 -/

private theorem lifeRule_ge4_s (b : Bool) (n : Nat) (hn : n ≥ 4) : lifeRule b n = false := by
  cases b <;> cases n with
  | zero => omega
  | succ n1 => cases n1 with
    | zero => omega
    | succ n2 => cases n2 with
      | zero => omega
      | succ n3 => cases n3 with
        | zero => omega
        | succ _ => rfl

private theorem lifeRule_le1_s (b : Bool) (n : Nat) (hn : n ≤ 1) : lifeRule b n = false := by
  cases b <;> cases n with
  | zero => rfl
  | succ n1 => cases n1 with
    | zero => rfl
    | succ _ => omega

/-- **主定理（任意全活方盒 1 拍超光锥死核地平线定理）**：
    对任意 `R ≥ 2` 与任意在 `InBox R`（即 `(2R+1)×(2R+1)`）上全为 `true` 的格局 `c`，
    无论方盒外放置何种对抗性背景，原点 `(0, 0)` 在全部时刻 `1 ≤ t ≤ R + 1`（超出首达光锥 `R` 恰好 1 拍）
    均强制为 `false`！ -/
theorem solidBox_dead_horizon_R_plus_1 (R : Nat) (hR : R ≥ 2) (c : Grid)
    (hsolid : ∀ p : Coord, InBox R p → c p = true) :
    ∀ t : Nat, 1 ≤ t → t ≤ R + 1 → evolve c t (0, 0) = false := by
  have hbt : boolToNat true = 1 := rfl
  have hbf : boolToNat false = 0 := rfl
  have hstep1 : ∀ p : Coord, InBox R p →
      ¬ ((p.1 = -(R : Int) ∨ p.1 = (R : Int)) ∧ (p.2 = -(R : Int) ∨ p.2 = (R : Int))) →
      step c p = false := by
    intro ⟨x, y⟩ hbox hnc
    rcases hbox with ⟨hx1, hx2, hy1, hy2⟩
    apply lifeRule_ge4_s
    by_cases hx_in : -(R : Int) < x ∧ x < (R : Int)
    · by_cases hy_gt : -(R : Int) < y
      · simp only [liveNeighbors, coordAdd,
          hsolid (x + -1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + -1, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 0, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + -1) ⟨by omega, by omega, by omega, by omega⟩, hbt]
        omega
      · simp only [liveNeighbors, coordAdd,
          hsolid (x + -1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + -1, y + 1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 0, y + 1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + 1) ⟨by omega, by omega, by omega, by omega⟩, hbt]
        omega
    · have hy_in : -(R : Int) < y ∧ y < (R : Int) := by omega
      by_cases hx_gt : -(R : Int) < x
      · simp only [liveNeighbors, coordAdd,
          hsolid (x + 0, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 0, y + 1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + -1, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + -1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + -1, y + 1) ⟨by omega, by omega, by omega, by omega⟩, hbt]
        omega
      · simp only [liveNeighbors, coordAdd,
          hsolid (x + 0, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 0, y + 1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + -1) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + 0) ⟨by omega, by omega, by omega, by omega⟩,
          hsolid (x + 1, y + 1) ⟨by omega, by omega, by omega, by omega⟩, hbt]
        omega
  have hstep2 : ∀ p : Coord, InBox (R - 1) p → evolve c 2 p = false := by
    intro ⟨x, y⟩ hbox
    rcases hbox with ⟨hx1, hx2, hy1, hy2⟩
    change step (step c) (x, y) = false
    apply lifeRule_le1_s
    have hle1 : ∀ b : Bool, boolToNat b ≤ 1 := fun b => by cases b <;> decide
    have hnbr_zero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        ¬ (((x + dx = -(R : Int) ∨ x + dx = (R : Int)) ∧ (y + dy = -(R : Int) ∨ y + dy = (R : Int)))) →
        step c (x + dx, y + dy) = false := fun dx dy h1 h2 h3 h4 hnc =>
      hstep1 (x + dx, y + dy) ⟨by omega, by omega, by omega, by omega⟩ hnc
    by_cases htl : x = -(R : Int) + 1 ∧ y = -(R : Int) + 1
    · simp only [liveNeighbors, coordAdd,
        hnbr_zero (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hnbr_zero 1 1 (by omega) (by omega) (by omega) (by omega) (by omega), hbf]
      have := hle1 (step c (x + -1, y + -1)); omega
    · by_cases htr : x = (R : Int) - 1 ∧ y = -(R : Int) + 1
      · simp only [liveNeighbors, coordAdd,
          hnbr_zero (-1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
          hnbr_zero 1 1 (by omega) (by omega) (by omega) (by omega) (by omega), hbf]
        have := hle1 (step c (x + 1, y + -1)); omega
      · by_cases hbl : x = -(R : Int) + 1 ∧ y = (R : Int) - 1
        · simp only [liveNeighbors, coordAdd,
            hnbr_zero (-1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
            hnbr_zero 1 1 (by omega) (by omega) (by omega) (by omega) (by omega), hbf]
          have := hle1 (step c (x + -1, y + 1)); omega
        · by_cases hbr : x = (R : Int) - 1 ∧ y = (R : Int) - 1
          · simp only [liveNeighbors, coordAdd,
              hnbr_zero (-1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 1 0 (by omega) (by omega) (by omega) (by omega) (by omega), hbf]
            have := hle1 (step c (x + 1, y + 1)); omega
          · simp only [liveNeighbors, coordAdd,
              hnbr_zero (-1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
              hnbr_zero 1 1 (by omega) (by omega) (by omega) (by omega) (by omega), hbf]
            omega
  have hcone : ∀ k : Nat, k ≤ R - 1 → ∀ p : Coord, InBox (R - 1 - k) p → evolve c (k + 2) p = false := by
    intro k
    induction k with
    | zero => intro _ p hp; exact hstep2 p hp
    | succ m ih =>
      intro hm p hp
      change step (evolve c (m + 2)) p = false
      exact step_uniform_neighborhood (evolve c (m + 2)) p false (fun dx dy hx1 hx2 hy1 hy2 =>
        ih (by omega) (coordAdd p (dx, dy)) (by
          rcases hp with ⟨a, b, c1, d⟩
          dsimp only [InBox, coordAdd]
          omega))
  intro t ht1 ht2
  by_cases h1 : t = 1
  · subst h1
    exact hstep1 (0, 0) ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  · have hge2 : t ≥ 2 := by omega
    have hk : t - 2 ≤ R - 1 := by omega
    have heq : t = (t - 2) + 2 := by omega
    rw [heq]
    exact hcone (t - 2) hk (0, 0) ⟨by omega, by omega, by omega, by omega⟩

/-! ### 第三部分：`3×3` 核心在 `T = 2` 的精确完全可控性（1 个外环全杀 / 10 个外部见证全重燃） -/

private def extIdx (x y : Int) : Option Nat :=
  if x = -2 ∧ y = -2 then some 0
  else if x = -1 ∧ y = -2 then some 1
  else if x = 0 ∧ y = -2 then some 2
  else if x = 1 ∧ y = -2 then some 3
  else if x = 2 ∧ y = -2 then some 4
  else if x = -2 ∧ y = -1 then some 5
  else if x = 2 ∧ y = -1 then some 6
  else if x = -2 ∧ y = 0 then some 7
  else if x = 2 ∧ y = 0 then some 8
  else if x = -2 ∧ y = 1 then some 9
  else if x = 2 ∧ y = 1 then some 10
  else if x = -2 ∧ y = 2 then some 11
  else if x = -1 ∧ y = 2 then some 12
  else if x = 0 ∧ y = 2 then some 13
  else if x = 1 ∧ y = 2 then some 14
  else if x = 2 ∧ y = 2 then some 15
  else none

private def coreIdx (x y : Int) : Option Nat :=
  if -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 then
    some ((x + 1).toNat * 3 + (y + 1).toNat)
  else none

private def bitAt (m k : Nat) : Bool := (m >>> k) &&& 1 == 1

private def box5Grid (core ext : Nat) : Grid :=
  fun p =>
    match coreIdx p.1 p.2 with
    | some k => bitAt core k
    | none =>
      match extIdx p.1 p.2 with
      | some k => bitAt ext k
      | none => false

private def box5Cell0 (core ext : Nat) (x y : Int) : Bool :=
  match coreIdx x y with
  | some k => bitAt core k
  | none =>
    match extIdx x y with
    | some k => bitAt ext k
    | none => false

private def box5Cell1 (core ext : Nat) (x y : Int) : Bool :=
  let c := box5Cell0 core ext x y
  let n :=
    boolToNat (box5Cell0 core ext (x - 1) (y - 1)) +
    boolToNat (box5Cell0 core ext (x - 1) y) +
    boolToNat (box5Cell0 core ext (x - 1) (y + 1)) +
    boolToNat (box5Cell0 core ext x (y - 1)) +
    boolToNat (box5Cell0 core ext x (y + 1)) +
    boolToNat (box5Cell0 core ext (x + 1) (y - 1)) +
    boolToNat (box5Cell0 core ext (x + 1) y) +
    boolToNat (box5Cell0 core ext (x + 1) (y + 1))
  lifeRule c n

private def box5OriginT2 (core ext : Nat) : Bool :=
  let c := box5Cell1 core ext 0 0
  let n :=
    boolToNat (box5Cell1 core ext (-1) (-1)) +
    boolToNat (box5Cell1 core ext (-1) 0) +
    boolToNat (box5Cell1 core ext (-1) 1) +
    boolToNat (box5Cell1 core ext 0 (-1)) +
    boolToNat (box5Cell1 core ext 0 1) +
    boolToNat (box5Cell1 core ext 1 (-1)) +
    boolToNat (box5Cell1 core ext 1 0) +
    boolToNat (box5Cell1 core ext 1 1)
  lifeRule c n

private theorem box5Cell1_eq_step (core ext : Nat) (x y : Int) :
    box5Cell1 core ext x y = step (box5Grid core ext) (x, y) := by
  simp only [box5Cell1, step, liveNeighbors, coordAdd, box5Cell0, box5Grid]
  have e1 : x + -1 = x - 1 := by omega
  have e2 : x + 0 = x := by omega
  have e3 : y + -1 = y - 1 := by omega
  have e4 : y + 0 = y := by omega
  rw [e1, e2, e3, e4]

private theorem box5OriginT2_eq_evolve2 (core ext : Nat) :
    box5OriginT2 core ext = evolve (box5Grid core ext) 2 (0, 0) := by
  change box5OriginT2 core ext = step (step (box5Grid core ext)) (0, 0)
  simp only [box5OriginT2, step, liveNeighbors, coordAdd, box5Cell1_eq_step]
  rfl

/-- 10 个显式 `5×5` 外部见证（由 `minimal_witness_covers.log` 精确编码，覆盖全部 512 种 `3×3` 核心！）。 -/
private def reignite3x3Exts : List Nat :=
  [ 0b0000001010000110,
    0b0001001000000000,
    0b0011100001011010,
    0b1010001000000000,
    0b0110110000000001,
    0b1000001110011010,
    0b0000000000000100,
    0b0010010100100001,
    0b1000000000000000,
    0b1010000111101010 ]

/-- 将 `0..511` 拆为 `16 × 32` 两层循环，确保纯内核 `decide` 递归深度 ≤ 32、毫秒级通过！ -/
private theorem all512_solidRing_kills :
    (List.range 16).all (fun hi =>
      (List.range 32).all (fun lo => box5OriginT2 (hi * 32 + lo) 0xFFFF == false)) = true := by
  decide

private theorem all512_tenExts_reignite :
    (List.range 16).all (fun hi =>
      (List.range 32).all (fun lo =>
        reignite3x3Exts.any (fun ext => box5OriginT2 (hi * 32 + lo) ext == true))) = true := by
  decide

private def encodeBox3 (f : Grid) : Nat :=
  (if f (-1, -1) then 1 else 0) +
  (if f (-1,  0) then 2 else 0) +
  (if f (-1,  1) then 4 else 0) +
  (if f ( 0, -1) then 8 else 0) +
  (if f ( 0,  0) then 16 else 0) +
  (if f ( 0,  1) then 32 else 0) +
  (if f ( 1, -1) then 64 else 0) +
  (if f ( 1,  0) then 128 else 0) +
  (if f ( 1,  1) then 256 else 0)

private theorem encodeBox3_lt (f : Grid) : encodeBox3 f < 512 := by
  unfold encodeBox3
  cases f (-1, -1) <;> cases f (-1, 0) <;> cases f (-1, 1) <;>
  cases f (0, -1) <;> cases f (0, 0) <;> cases f (0, 1) <;>
  cases f (1, -1) <;> cases f (1, 0) <;> cases f (1, 1) <;> decide

private theorem box5Grid_matches_box3 (f : Grid) (ext : Nat) (p : Coord) (hp : InBox 1 p) :
    box5Grid (encodeBox3 f) ext p = f p := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  have hcx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hcy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hcx with rfl | rfl | rfl <;> rcases hcy with rfl | rfl | rfl <;>
    (simp only [box5Grid, coreIdx, encodeBox3, bitAt];
     cases f (-1, -1) <;> cases f (-1, 0) <;> cases f (-1, 1) <;>
     cases f (0, -1) <;> cases f (0, 0) <;> cases f (0, 1) <;>
     cases f (1, -1) <;> cases f (1, 0) <;> cases f (1, 1) <;> rfl)

/-- **定理（单个全 1 外环在 `T = 2` 强制杀死全部 512 种 `3×3` 核心的原点）**：
    对任何支撑落在 `[-1, 1]²` 内的有限种子 `seed`，只需在外环 `[-2, 2]² \ [-1, 1]²` 填满 16 个活细胞，
    第 2 步原点 `(0, 0)` 必然为 `false`！ -/
theorem solidRing5x5_kills_every_3x3_at_T2 (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 1 p) :
    ∃ c : Grid, MatchesSeed seed c ∧ evolve c 2 (0, 0) = false := by
  let core := encodeBox3 seed.state
  have hlt : core < 512 := encodeBox3_lt seed.state
  refine ⟨box5Grid core 0xFFFF, fun p hp => box5Grid_matches_box3 seed.state 0xFFFF p (hdom p hp), ?_⟩
  rw [← box5OriginT2_eq_evolve2]
  have hhi : core / 32 < 16 := by omega
  have hlo : core % 32 < 32 := by omega
  have hdiv : (core / 32) * 32 + core % 32 = core := by omega
  have h1 := List.all_eq_true.mp all512_solidRing_kills (core / 32) (List.mem_range.mpr hhi)
  have h2 := List.all_eq_true.mp h1 (core % 32) (List.mem_range.mpr hlo)
  rw [hdiv] at h2
  exact eq_of_beq h2

/-- **定理（10 个显式外部见证在 `T = 2` 强制重燃全部 512 种 `3×3` 核心的原点）**：
    对任何支撑落在 `[-1, 1]²` 内的有限种子 `seed`，存在 `reignite3x3Exts` 中 10 个外部背景之一，
    使得第 2 步原点 `(0, 0)` 必然为 `true`！从而 `3×3` 核心的最大连续死窗口严格只有 `{1}`！ -/
theorem every_3x3_reignited_at_T2 (seed : FiniteSeed)
    (hdom : ∀ p ∈ seed.domain, InBox 1 p) :
    ∃ c : Grid, MatchesSeed seed c ∧ evolve c 2 (0, 0) = true := by
  let core := encodeBox3 seed.state
  have hlt : core < 512 := encodeBox3_lt seed.state
  have hhi : core / 32 < 16 := by omega
  have hlo : core % 32 < 32 := by omega
  have hdiv : (core / 32) * 32 + core % 32 = core := by omega
  have h1 := List.all_eq_true.mp all512_tenExts_reignite (core / 32) (List.mem_range.mpr hhi)
  have h2 := List.all_eq_true.mp h1 (core % 32) (List.mem_range.mpr hlo)
  rw [hdiv] at h2
  rcases List.any_eq_true.mp h2 with ⟨ext, _, hext⟩
  refine ⟨box5Grid core ext, fun p hp => box5Grid_matches_box3 seed.state ext p (hdom p hp), ?_⟩
  rw [← box5OriginT2_eq_evolve2]
  exact eq_of_beq hext

/-! ### 第四部分：`P = 3` 柱面无右镜像人字形半平面防火墙（`D ∧ ¬B` 的半平面显式见证） -/

/-- `P = 3` 垂直周期柱面上的无右镜像人字形防火墙不变式（`x ≥ 0` 侧）：
    - `g` 满足垂直周期 3：`g (x, y + 3) = g (x, y)`；
    - `x = 0` 列在 3 行内的活细胞数 ≠ 1（0, 2, 或 3）；
    - `x = 1` 列全死（`0, 0, 0`）；
    - `x = 2` 列为人字形左翼：`y % 3 ≠ 2`（`1, 1, 0`）；
    - `x = 3` 列为人字形右翼：`y % 3 ≠ 0`（`0, 1, 1`）；
    - 整个右侧半平面 `x ≥ 4` **全部恒死**（无需任何右镜像墙！）。 -/
def ChevronP3Inv (g : Grid) : Prop :=
  (∀ x y : Int, g (x, y + 3) = g (x, y)) ∧
  (boolToNat (g (0, 0)) + boolToNat (g (0, 1)) + boolToNat (g (0, 2)) ≠ 1) ∧
  (∀ y : Int, g (1, y) = false) ∧
  (∀ y : Int, g (2, y) = decide (y % 3 ≠ 2)) ∧
  (∀ y : Int, g (3, y) = decide (y % 3 ≠ 0)) ∧
  (∀ x y : Int, x ≥ 4 → g (x, y) = false)

private theorem per3_shift_nat (g : Grid) (hper : ∀ x y : Int, g (x, y + 3) = g (x, y))
    (x a : Int) (n : Nat) : g (x, a + 3 * (n : Int)) = g (x, a) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have : a + 3 * ((m + 1 : Nat) : Int) = (a + 3 * (m : Int)) + 3 := by omega
    rw [this, hper, ih]

private theorem per3_shift_neg (g : Grid) (hper : ∀ x y : Int, g (x, y + 3) = g (x, y))
    (x a : Int) (n : Nat) : g (x, a - 3 * (n : Int)) = g (x, a) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have : (a - 3 * ((m + 1 : Nat) : Int)) + 3 = a - 3 * (m : Int) := by omega
    rw [← hper, this, ih]

private theorem chevron_col0_sum3 (g : Grid) (hper : ∀ x y : Int, g (x, y + 3) = g (x, y)) (y : Int) :
    boolToNat (g (0, y + -1)) + boolToNat (g (0, y + 0)) + boolToNat (g (0, y + 1)) =
    boolToNat (g (0, 0)) + boolToNat (g (0, 1)) + boolToNat (g (0, 2)) := by
  have hmod : ∀ z : Int, g (0, z) = g (0, z % 3) := by
    intro z
    have hdiv : z = (z % 3) + 3 * (z / 3) := by omega
    have hz : g (0, z) = g (0, (z % 3) + 3 * (z / 3)) := congrArg (fun u => g (0, u)) hdiv
    rw [hz]
    cases hq : z / 3 with
    | ofNat n => exact per3_shift_nat g hper 0 (z % 3) n
    | negSucc n =>
      have : (z % 3) + 3 * Int.negSucc n = (z % 3) - 3 * ((n + 1 : Nat) : Int) := by omega
      rw [this]; exact per3_shift_neg g hper 0 (z % 3) (n + 1)
  rw [hmod (y + -1), hmod (y + 0), hmod (y + 1)]
  have hr0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
  have hr3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
  have hc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hc with h | h | h
  · have hm : (y + -1) % 3 = 2 := by omega
    have h0 : (y + 0) % 3 = 0 := by omega
    have hp : (y + 1) % 3 = 1 := by omega
    rw [hm, h0, hp]; omega
  · have hm : (y + -1) % 3 = 0 := by omega
    have h0 : (y + 0) % 3 = 1 := by omega
    have hp : (y + 1) % 3 = 2 := by omega
    rw [hm, h0, hp]
  · have hm : (y + -1) % 3 = 1 := by omega
    have h0 : (y + 0) % 3 = 2 := by omega
    have hp : (y + 1) % 3 = 0 := by omega
    rw [hm, h0, hp]; omega

private theorem mod3_sum_ne2 (y : Int) :
    boolToNat (decide ((y + -1) % 3 ≠ 2)) +
    boolToNat (decide ((y + 0) % 3 ≠ 2)) +
    boolToNat (decide ((y + 1) % 3 ≠ 2)) = 2 := by
  have hr0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
  have hr3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
  have hc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hc with h | h | h
  · have hm : (y + -1) % 3 = 2 := by omega
    have h0 : (y + 0) % 3 = 0 := by omega
    have hp : (y + 1) % 3 = 1 := by omega
    rw [hm, h0, hp]; decide
  · have hm : (y + -1) % 3 = 0 := by omega
    have h0 : (y + 0) % 3 = 1 := by omega
    have hp : (y + 1) % 3 = 2 := by omega
    rw [hm, h0, hp]; decide
  · have hm : (y + -1) % 3 = 1 := by omega
    have h0 : (y + 0) % 3 = 2 := by omega
    have hp : (y + 1) % 3 = 0 := by omega
    rw [hm, h0, hp]; decide

private theorem mod3_sum_ne0 (y : Int) :
    boolToNat (decide ((y + -1) % 3 ≠ 0)) +
    boolToNat (decide ((y + 0) % 3 ≠ 0)) +
    boolToNat (decide ((y + 1) % 3 ≠ 0)) = 2 := by
  have hr0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
  have hr3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
  have hc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hc with h | h | h
  · have hm : (y + -1) % 3 = 2 := by omega
    have h0 : (y + 0) % 3 = 0 := by omega
    have hp : (y + 1) % 3 = 1 := by omega
    rw [hm, h0, hp]; decide
  · have hm : (y + -1) % 3 = 0 := by omega
    have h0 : (y + 0) % 3 = 1 := by omega
    have hp : (y + 1) % 3 = 2 := by omega
    rw [hm, h0, hp]; decide
  · have hm : (y + -1) % 3 = 1 := by omega
    have h0 : (y + 0) % 3 = 2 := by omega
    have hp : (y + 1) % 3 = 0 := by omega
    rw [hm, h0, hp]; decide

/-- **定理（无右镜像 `P = 3` 人字形防火墙单步不变性）**：
    无论左半平面 `x < 0` 如何周期演化，`ChevronP3Inv` 在 `B3/S23` 演化下永久保持！ -/
theorem chevronP3Inv_step {g : Grid} (h : ChevronP3Inv g) : ChevronP3Inv (step g) := by
  rcases h with ⟨hper, hcol0, hcol1, hcol2, hcol3, hright⟩
  have hbf : boolToNat false = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 垂直周期 3 保持
    intro x y
    have htr : translate (0, 3) g = g := funext fun ⟨ax, ay⟩ => by
      simp only [translate, coordAdd, Int.add_zero]; exact hper ax ay
    have hev := evolve_translate (0, 3) g 1 (x, y)
    rw [htr] at hev
    simpa only [evolve, coordAdd, Int.add_zero] using hev.symm
  · -- 2. x = 0 列活细胞数 ≠ 1（直接对 col -1 与 col 0 的 6 个布尔值 64 案展开验证！）
    have hper_m1 : g (-1, -1) = g (-1, 2) := by
      have := hper (-1) (-1); simpa only [show (-1 : Int) + 3 = 2 by omega] using this.symm
    have hper_3L : g (-1, 3) = g (-1, 0) := by
      have := hper (-1) 0; simpa only [show (0 : Int) + 3 = 3 by omega] using this
    have hper_m1C : g (0, -1) = g (0, 2) := by
      have := hper 0 (-1); simpa only [show (-1 : Int) + 3 = 2 by omega] using this.symm
    have hper_3C : g (0, 3) = g (0, 0) := by
      have := hper 0 0; simpa only [show (0 : Int) + 3 = 3 by omega] using this
    have hc0 : ∀ x y : Int, x = 1 → g (x, y) = false := fun x y hx => by subst hx; exact hcol1 y
    simp only [step, liveNeighbors, coordAdd]
    simp only [show (0 : Int) + -1 = -1 from rfl, show (0 : Int) + 0 = 0 from rfl,
      show (0 : Int) + 1 = 1 from rfl, show (1 : Int) + -1 = 0 from rfl,
      show (1 : Int) + 0 = 1 from rfl, show (1 : Int) + 1 = 2 from rfl,
      show (2 : Int) + -1 = 1 from rfl, show (2 : Int) + 0 = 2 from rfl,
      show (2 : Int) + 1 = 3 from rfl,
      hcol1, hper_m1, hper_3L, hper_m1C, hper_3C, hbf]
    cases hL0 : g (-1, 0) <;> cases hL1 : g (-1, 1) <;> cases hL2 : g (-1, 2) <;>
    cases hC0 : g (0, 0) <;> cases hC1 : g (0, 1) <;> cases hC2 : g (0, 2) <;>
    simp_all [boolToNat, lifeRule]
  · -- 3. x = 1 列保持全死：x=0 活邻 ≠ 1，x=2 恰 2 活邻 => 总活邻 ≠ 3，且自身死！
    intro y
    have hs0 := chevron_col0_sum3 g hper y
    have hs2 := mod3_sum_ne2 y
    simp only [step, liveNeighbors, coordAdd,
      show (1 : Int) + -1 = 0 from rfl, show (1 : Int) + 0 = 1 from rfl,
      show (1 : Int) + 1 = 2 from rfl, hcol1, hcol2, hbf]
    have hneq3 : boolToNat (g (0, y + -1)) + boolToNat (g (0, y + 0)) + boolToNat (g (0, y + 1)) +
        0 + 0 +
        boolToNat (decide ((y + -1) % 3 ≠ 2)) + boolToNat (decide ((y + 0) % 3 ≠ 2)) +
        boolToNat (decide ((y + 1) % 3 ≠ 2)) ≠ 3 := by omega
    generalize hln : (boolToNat (g (0, y + -1)) + boolToNat (g (0, y + 0)) + boolToNat (g (0, y + 1)) +
        0 + 0 +
        boolToNat (decide ((y + -1) % 3 ≠ 2)) + boolToNat (decide ((y + 0) % 3 ≠ 2)) +
        boolToNat (decide ((y + 1) % 3 ≠ 2))) = n at hneq3 ⊢
    cases n with
    | zero => rfl
    | succ n1 => cases n1 with
      | zero => rfl
      | succ n2 => cases n2 with
        | zero => rfl
        | succ n3 => cases n3 with
          | zero => omega
          | succ _ => rfl
  · -- 4. x = 2 列保持 `y % 3 ≠ 2`（静态人字形左翼）
    intro y
    simp only [step, liveNeighbors, coordAdd,
      show (2 : Int) + -1 = 1 from rfl, show (2 : Int) + 0 = 2 from rfl,
      show (2 : Int) + 1 = 3 from rfl, hcol1, hcol2, hcol3, hbf]
    have hr0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
    have hr3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
    have hc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hc with h | h | h
    · have hm : (y + -1) % 3 = 2 := by omega
      have h0 : (y + 0) % 3 = 0 := by omega
      have hp : (y + 1) % 3 = 1 := by omega
      rw [h, hm, h0, hp]; decide
    · have hm : (y + -1) % 3 = 0 := by omega
      have h0 : (y + 0) % 3 = 1 := by omega
      have hp : (y + 1) % 3 = 2 := by omega
      rw [h, hm, h0, hp]; decide
    · have hm : (y + -1) % 3 = 1 := by omega
      have h0 : (y + 0) % 3 = 2 := by omega
      have hp : (y + 1) % 3 = 0 := by omega
      rw [h, hm, h0, hp]; decide
  · -- 5. x = 3 列保持 `y % 3 ≠ 0`（静态人字形右翼）
    intro y
    simp only [step, liveNeighbors, coordAdd,
      show (3 : Int) + -1 = 2 from rfl, show (3 : Int) + 0 = 3 from rfl,
      show (3 : Int) + 1 = 4 from rfl, hcol2, hcol3,
      hright 4 (y + -1) (by omega), hright 4 (y + 0) (by omega), hright 4 (y + 1) (by omega), hbf]
    have hr0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
    have hr3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
    have hc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hc with h | h | h
    · have hm : (y + -1) % 3 = 2 := by omega
      have h0 : (y + 0) % 3 = 0 := by omega
      have hp : (y + 1) % 3 = 1 := by omega
      rw [h, hm, h0, hp]; decide
    · have hm : (y + -1) % 3 = 0 := by omega
      have h0 : (y + 0) % 3 = 1 := by omega
      have hp : (y + 1) % 3 = 2 := by omega
      rw [h, hm, h0, hp]; decide
    · have hm : (y + -1) % 3 = 1 := by omega
      have h0 : (y + 0) % 3 = 2 := by omega
      have hp : (y + 1) % 3 = 0 := by omega
      rw [h, hm, h0, hp]; decide
  · -- 6. 整个右侧半平面 x ≥ 4 永久全死（x = 4 仅见 x = 3 的 2 活邻；x ≥ 5 见 0 活邻）
    intro x y hx
    by_cases h4 : x = 4
    · subst h4
      have hs3 := mod3_sum_ne0 y
      simp only [step, liveNeighbors, coordAdd,
        show (4 : Int) + -1 = 3 from rfl, show (4 : Int) + 0 = 4 from rfl,
        show (4 : Int) + 1 = 5 from rfl,
        hright 4 y (by omega), hright 4 (y + -1) (by omega), hright 4 (y + 1) (by omega),
        hright 5 (y + -1) (by omega), hright 5 (y + 0) (by omega), hright 5 (y + 1) (by omega),
        hcol3, hbf]
      have hsum : boolToNat (decide ((y + -1) % 3 ≠ 0)) + boolToNat (decide ((y + 0) % 3 ≠ 0)) +
          boolToNat (decide ((y + 1) % 3 ≠ 0)) + 0 + 0 + 0 + 0 + 0 = 2 := by omega
      rw [hsum]; rfl
    · exact step_uniform_neighborhood g (x, y) false (fun dx dy hx1 _ _ _ =>
        hright (x + dx) (y + dy) (by omega))

/-- **主定理（`P = 3` 无右镜像人字形半平面防火墙持久化定理）**：
    对一切时刻 `t`，人字形两列 `x = 2, 3` 永久存活（`¬B`），而整个右半平面 `x ≥ 4` 与 `x = 1`、`(3, 0)` 永久全死（`D`）！ -/
theorem wallP3_chevron_emptyRight_inv {g : Grid} (h : ChevronP3Inv g) (t : Nat) :
    ChevronP3Inv (evolve g t) := by
  induction t with
  | zero => exact h
  | succ k ih => exact chevronP3Inv_step ih

/-! ### 第五部分：有限支撑湮灭 ⇒ 全平面任意格点任意晚可重燃原理 -/

/-- **主定理（有限支撑湮灭 ⇒ 任意格点任意晚可重燃原理）**：
    若有限种子 `seed` 存在有限支撑格局 `c₀`（支撑落在 `InBox R` 内）使其在 `T₀` 步后全平面归零，
    则对平面上**任意**目标格点 `q : Coord` 与**任意**时刻 `T : Nat`，均存在匹配 `seed` 的格局 `c`
    与时刻 `t ≥ T` 使 `evolve c t q = true`！
    推论：`seed` 既不可能是任何超稳定构型（`¬S`），也不可能是原点永久死核（`¬D`），更不可能是黑洞模式（`¬B`）！ -/
theorem finiteSupport_annihilation_reignitable_at (seed : FiniteSeed)
    (hkill : ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false)) :
    ∀ (q : Coord) (T : Nat), ∃ (c : Grid), MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t q = true := by
  rcases hkill with ⟨c₀, R, T₀, hmatch, hsupp, hdead⟩
  rcases exists_box_bound seed.domain with ⟨Rs, hRs⟩
  intro ⟨qx, qy⟩ T
  let K : Nat := R + Rs + 2 * T₀ + T + qx.natAbs + qy.natAbs + 25
  let gl : Grid := gliderGrid (qx - (K : Int), qy + (K : Int))
  let c : Grid := overlayGrid c₀ gl
  let A : Int := -((R : Int) + (T₀ : Int) + 5)
  have hqx_le : qx ≤ (qx.natAbs : Int) := by omega
  have hK_ge : (K : Int) ≥ (R : Int) + (Rs : Int) + 2 * (T₀ : Int) + (T : Int) + (qx.natAbs : Int) + 25 := by
    dsimp only [K]; omega
  have hc0_right : ∀ t : Nat, t < T₀ → ∀ p : Coord, p.1 < A → evolve c₀ t p = false := by
    intro t ht p hp
    have hloc : ∀ δ : Coord, InBox t δ → c₀ (coordAdd p δ) = (fun _ => false) (coordAdd p δ) := by
      intro δ hδ
      apply hsupp
      rcases hδ with ⟨_, hx2, _, _⟩
      intro hin; rcases hin with ⟨hx1, _, _, _⟩
      dsimp only [coordAdd] at hx1; dsimp only [A] at hp; omega
    rw [evolve_local_agree (g₂ := fun _ => false) t p hloc, evolve_empty]
  have hgl_left : ∀ t : Nat, t < T₀ → ∀ p : Coord, p.1 > A - 3 → evolve gl t p = false := by
    intro t ht p hp
    cases hv : evolve gl t p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (qx - (K : Int), qy + (K : Int)) t p hv
      dsimp only [A] at hp; omega
  have hgl_dom : ∀ p : Coord, p ∈ seed.domain → gl p = false := by
    intro p hp
    cases hv : gl p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (qx - (K : Int), qy + (K : Int)) 0 p hv
      have hbox := hRs p hp
      rcases hbox with ⟨hx1, _, _, _⟩
      omega
  have hc_match : MatchesSeed seed c := by
    intro p hp
    simp only [c, overlayGrid, hgl_dom p hp, Bool.or_false]
    exact hmatch p hp
  have heT0 : evolve c T₀ = evolve gl T₀ := by
    funext p
    rw [evolve_overlay_disjoint_x hc0_right hgl_left T₀ (Nat.le_refl T₀) p]
    simp only [overlayGrid, hdead p, Bool.false_or]
  have hgl_hits : evolve gl (4 * K) (qx, qy) = true := by
    unfold gl gliderGrid
    rw [evolve_translate, evolve_glider0_mul4]
    simp only [coordAdd, coordNeg]
    have h0 : (qx + -(qx - (K : Int)) - (K : Int), qy + -(qy + (K : Int)) + (K : Int)) = (0, 0) := by
      apply Prod.ext <;> omega
    rw [h0]
    rfl
  refine ⟨c, hc_match, 4 * K, by dsimp only [K]; omega, ?_⟩
  have hsplit : 4 * K = T₀ + (4 * K - T₀) := by dsimp only [K]; omega
  rw [hsplit, evolve_add, heT0, ← evolve_add, ← hsplit]
  exact hgl_hits

/-- 推论：凡存在有限支撑湮灭器的有限种子，必然满足原点可重燃性 `IsReignitable`、无原点永久死核（`¬D`）且非超稳定（`¬S`）。 -/
theorem finiteSupport_annihilation_reignitable (seed : FiniteSeed)
    (hkill : ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false)) :
    IsReignitable seed :=
  finiteSupport_annihilation_reignitable_at seed hkill (0, 0)

theorem finiteSupport_annihilation_not_deadCore (seed : FiniteSeed)
    (hkill : ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false)) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (finiteSupport_annihilation_reignitable seed hkill)

theorem finiteSupport_annihilation_not_superstable (seed : FiniteSeed)
    (hkill : ∃ (c₀ : Grid) (R T₀ : Nat),
      MatchesSeed seed c₀ ∧
      (∀ p : Coord, ¬ InBox R p → c₀ p = false) ∧
      (∀ p : Coord, evolve c₀ T₀ p = false)) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hkill with ⟨c₀, _, T₀, hmatch, _, hdead⟩
  rcases hss c₀ hmatch with ⟨p, hp⟩
  rcases hp T₀ with ⟨t, ht, hlive⟩
  have hsplit : t = T₀ + (t - T₀) := by omega
  rw [hsplit, evolve_add] at hlive
  have he : evolve c₀ T₀ = fun _ => false := funext hdead
  rw [he, evolve_empty] at hlive
  cases hlive

end IceNineLife
