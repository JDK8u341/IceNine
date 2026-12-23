/-
  IceNineLife/AperiodicT2NoBirth.lean

  **非周期 `T = 2` 零出生逐点自愈不可能性定理（全 10 轨道 `D₄` 纯内核 LRAT16 证明）**
  （纯 Lean 4 核心库、零占位、零自定义公理、零外部信任）：

  本模块通过将原点 8-Moore 邻域中所有 `C(8, 3) = 56` 种 3-活邻域构型归约为精确 10 个 `D₄` 轨道，
  并逐一调用 5 个并行纯内核零-Tseitin LRAT16 证书分片（`AperiodicT2NoBirthCertA..E`），
  在**完全不作任何空间对称性、空间周期性、时间周期性或 `g p` 初态假设**的前提下，
  严格证明标准康威生命游戏 B3/S23 中**单点逐格 2 步自愈与细胞出生（`0 → 1` 跃迁）根本互斥**：

  1. **`no_2step_aperiodic_birth_origin` / `no_2step_aperiodic_birth_cell`**：
     对 `ℤ²` 上**完全任意**格局 `g : Grid` 与任意格点 `p : Coord`，
     若 `step g p = false` 且 `evolve g 2 p = true`（即第 1 步死亡、第 2 步出生），
     则不可能在 `p` 处对 `p + [-2, 2]²` 内全部 25 个单格翻转实现 2 步自愈！
     （同时统一蕴含 `(0, 0, 1)` 纯出生与 `(1, 0, 1)` 死而复燃两类非周期轨道的不可能性。）
  2. **`pointwise_2step_selfHealing_dead_stays_dead`（单格永久熄灭单调性）**：
     对任意格局 `g` 与**单个格点 `p`**（无需任何其他格点 `q ≠ p` 具备自愈性！），
     若 `p` 在时刻 `t₀ ≥ 1` 死亡且在之后每个相位都满足逐点 2 步自愈，
     则 `p` 将在一切未来时刻 `t ≥ t₀` 永久死亡，永不重燃或被外部波前攻占！
  3. **`allPhase_pointwise_2step_selfHealing_periodic_cell_constant`（全周期 `P ≥ 1` 逐点无振荡定理）**：
     对任意周期 `P ≥ 1`、任意格局 `g` 与任意单个格点 `p`，
     若 `p` 的时间轨迹以 `P` 为周期且在每个相位逐点 2 步自愈，则 `p` 必恒定不变（零振荡）。
  4. **`allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife`（全周期 `P ≥ 1` 坍缩为静物定理）**：
     若 `evolve g P = g`（`P ≥ 1`）且每一格点在每一相位逐点 2 步自愈，则 `step g = g`（必为静物）。
  5. **`no_2step_pointwise_expanding_front`（2 步逐点自愈扩张前沿不可能性定理）**：
     任何有限种子外围距离 `≥ 2` 的任意死细胞 `p`，都不可能在维持逐点 2 步 1-比特自愈的同时被扩张前沿攻占！
-/

import IceNineLife.Symmetry
import IceNineLife.SelfHealingObstructions
import IceNineLife.PureKernelLRAT16Bounded
import IceNineLife.AperiodicT2NoBirthBase
import IceNineLife.AperiodicT2NoBirthCertA
import IceNineLife.AperiodicT2NoBirthCertB
import IceNineLife.AperiodicT2NoBirthCertC
import IceNineLife.AperiodicT2NoBirthCertD
import IceNineLife.AperiodicT2NoBirthCertE

namespace IceNineLife

/-! ## 一、基础演化与 `D₄` / 平移等变性引理 -/

theorem evolve_add_eq (g : Grid) (a : Nat) : ∀ b : Nat, evolve (evolve g a) b = evolve g (a + b)
  | 0 => rfl
  | b + 1 => by
    change step (evolve (evolve g a) b) = step (evolve g (a + b))
    rw [evolve_add_eq g a b]

theorem evolve_flipCell_outside (g : Grid) (e : Coord) :
    ∀ (t : Nat) (p : Coord),
      (p.1 > e.1 + (t : Int) ∨ e.1 > p.1 + (t : Int) ∨
       p.2 > e.2 + (t : Int) ∨ e.2 > p.2 + (t : Int)) →
      evolve (flipCell g e) t p = evolve g t p
  | 0, p, hout => by
    simp only [evolve, flipCell]
    have hne : p ≠ e := by
      intro h; subst h; omega
    simp [hne]
  | t + 1, p, hout => by
    change step (evolve (flipCell g e) t) p = step (evolve g t) p
    have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        evolve (flipCell g e) t (p.1 + dx, p.2 + dy) = evolve g t (p.1 + dx, p.2 + dy) := by
      intro dx dy hx1 hx2 hy1 hy2
      apply evolve_flipCell_outside g e t (p.1 + dx, p.2 + dy)
      omega
    have hc0 : evolve (flipCell g e) t p = evolve g t p := by
      have h0 := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
      rcases p with ⟨px, py⟩; simpa using h0
    unfold step liveNeighbors coordAdd
    dsimp only
    rw [hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hloc 1 0 (by omega) (by omega) (by omega) (by omega),
        hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
        hloc 0 1 (by omega) (by omega) (by omega) (by omega),
        hloc 1 1 (by omega) (by omega) (by omega) (by omega),
        hc0]

private theorem flipCell_translate_eq' (v : Coord) (g : Grid) (e : Coord) :
    flipCell (translate v g) e = translate v (flipCell g (coordAdd e v)) := by
  funext p
  simp only [flipCell, translate, coordAdd]
  by_cases h : p = e
  · subst h; simp
  · have h2 : (p.1 + v.1, p.2 + v.2) ≠ (e.1 + v.1, e.2 + v.2) := by
      intro heq
      apply h
      rcases p with ⟨px, py⟩; rcases e with ⟨ex, ey⟩
      simp only [Prod.mk.injEq] at heq
      apply Prod.ext <;> omega
    simp [h, h2]

private theorem evolve_d4_equivariant (s : D4) (g : Grid) :
    ∀ (t : Nat) (p : Coord), evolve (fun q => g (s.apply q)) t p = evolve g t (s.apply p)
  | 0, _ => rfl
  | t + 1, p => by
    change step (evolve (fun q => g (s.apply q)) t) p = step (evolve g t) (s.apply p)
    have hfun : evolve (fun q => g (s.apply q)) t = fun q => evolve g t (s.apply q) :=
      funext (evolve_d4_equivariant s g t)
    rw [hfun]
    exact D4.step_d4_equivariant s (evolve g t) p

private theorem flipCell_d4_eq (s : D4) (g : Grid) (e : Coord) :
    flipCell (fun q => g (s.apply q)) e = fun q => flipCell g (s.apply e) (s.apply q) := by
  funext q
  simp only [flipCell]
  by_cases h : q = e
  · subst h; simp
  · have h2 : s.apply q ≠ s.apply e := by
      intro heq
      apply h
      have hinv := congrArg s.inv.apply heq
      rw [D4.apply_inv_left, D4.apply_inv_left] at hinv
      exact hinv
    simp [h, h2]

private theorem d4_apply_zero (s : D4) : s.apply (0, 0) = (0, 0) := by
  cases s <;> rfl

private theorem d4_apply_box2 (s : D4) (ex ey : Int)
    (hx1 : -2 ≤ ex) (hx2 : ex ≤ 2) (hy1 : -2 ≤ ey) (hy2 : ey ≤ 2) :
    -2 ≤ (s.apply (ex, ey)).1 ∧ (s.apply (ex, ey)).1 ≤ 2 ∧
    -2 ≤ (s.apply (ex, ey)).2 ∧ (s.apply (ex, ey)).2 ≤ 2 := by
  cases s <;> simp only [D4.apply] <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## 二、8-Moore 邻域 `C(8, 3) = 56` 到 10 个 `D₄` 轨道的纯内核精确归约 -/

private def ringCoord : Nat → Coord
  | 0 => (-1, -1)
  | 1 => (-1,  0)
  | 2 => (-1,  1)
  | 3 => ( 0, -1)
  | 4 => ( 0,  1)
  | 5 => ( 1, -1)
  | 6 => ( 1,  0)
  | _ => ( 1,  1)

private def ringCoordU : Nat → Nat × Nat
  | 0 => (15, 15)
  | 1 => (15, 16)
  | 2 => (15, 17)
  | 3 => (16, 15)
  | 4 => (16, 17)
  | 5 => (17, 15)
  | 6 => (17, 16)
  | _ => (17, 17)

private def coordToRingIdx : Coord → Nat
  | (-1, -1) => 0
  | (-1,  0) => 1
  | (-1,  1) => 2
  | ( 0, -1) => 3
  | ( 0,  1) => 4
  | ( 1, -1) => 5
  | ( 1,  0) => 6
  | _        => 7

private def orbMask : Nat → Nat
  | 0 => 7    -- {(-1,-1), (-1,0), (-1,1)}
  | 1 => 11   -- {(-1,-1), (-1,0), ( 0,-1)}
  | 2 => 19   -- {(-1,-1), (-1,0), ( 0, 1)}
  | 3 => 35   -- {(-1,-1), (-1,0), ( 1,-1)}
  | 4 => 67   -- {(-1,-1), (-1,0), ( 1, 0)}
  | 5 => 131  -- {(-1,-1), (-1,0), ( 1, 1)}
  | 6 => 37   -- {(-1,-1), (-1,1), ( 1,-1)}
  | 7 => 69   -- {(-1,-1), (-1,1), ( 1, 0)}
  | 8 => 81   -- {(-1,-1), ( 0,1), ( 1, 0)}
  | _ => 26   -- {(-1, 0), ( 0,-1), ( 0, 1)}

private def allD4List : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipDiag, .flipAntiDiag]

private def ringPop8 (m : Nat) : Nat :=
  boolToNat (m.testBit 0) + boolToNat (m.testBit 1) + boolToNat (m.testBit 2) + boolToNat (m.testBit 3) +
  boolToNat (m.testBit 4) + boolToNat (m.testBit 5) + boolToNat (m.testBit 6) + boolToNat (m.testBit 7)

private def d4ActMask (s : D4) (m : Nat) : Nat :=
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 0))) then 1 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 1))) then 2 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 2))) then 4 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 3))) then 8 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 4))) then 16 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 5))) then 32 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 6))) then 64 else 0) +
  (if m.testBit (coordToRingIdx (s.apply (ringCoord 7))) then 128 else 0)

private def findOrbAux (m : Nat) : List D4 → D4 × Nat
  | [] => (.id, 10)
  | s :: rest =>
    let dm := d4ActMask s m
    if dm == orbMask 0 then (s, 0)
    else if dm == orbMask 1 then (s, 1)
    else if dm == orbMask 2 then (s, 2)
    else if dm == orbMask 3 then (s, 3)
    else if dm == orbMask 4 then (s, 4)
    else if dm == orbMask 5 then (s, 5)
    else if dm == orbMask 6 then (s, 6)
    else if dm == orbMask 7 then (s, 7)
    else if dm == orbMask 8 then (s, 8)
    else if dm == orbMask 9 then (s, 9)
    else findOrbAux m rest

private def findOrb (m : Nat) : D4 × Nat := findOrbAux m allD4List

private def checkOnePop3 (n : Nat) : Bool :=
  if ringPop8 n == 3 then
    let p := findOrb n
    p.2 < 10 && d4ActMask p.1 n == orbMask p.2
  else true

private def checkAllPop3Tree : Nat → Nat → Bool
  | 0, base => checkOnePop3 base
  | d + 1, base => checkAllPop3Tree d base && checkAllPop3Tree d (base + 2 ^ d)

private theorem checkAllPop3Tree_ok : checkAllPop3Tree 8 0 = true := rfl

private theorem checkAllPop3Tree_sound :
    ∀ (d base m : Nat), checkAllPop3Tree d base = true → base ≤ m → m < base + 2 ^ d →
      ringPop8 m = 3 →
      (findOrb m).2 < 10 ∧ d4ActMask (findOrb m).1 m = orbMask (findOrb m).2
  | 0, base, m, hok, hle, hlt, hpop => by
    have hm : m = base := by omega
    subst hm
    unfold checkAllPop3Tree checkOnePop3 at hok
    rw [show (ringPop8 m == 3) = true from beq_iff_eq.mpr hpop] at hok
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact hok
  | d + 1, base, m, hok, hle, hlt, hpop => by
    unfold checkAllPop3Tree at hok
    simp only [Bool.and_eq_true] at hok
    by_cases hmid : m < base + 2 ^ d
    · exact checkAllPop3Tree_sound d base m hok.1 hle hmid hpop
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      exact checkAllPop3Tree_sound d (base + 2 ^ d) m hok.2 (by omega) (by omega) hpop

private theorem ringCoord_d4_idx (s : D4) (i : Nat) (hi : i < 8) :
    ringCoord (coordToRingIdx (s.apply (ringCoord i))) = s.apply (ringCoord i) := by
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;> rfl

private theorem d4ActMask_testBit (s : D4) (m i : Nat) (hi : i < 8) :
    (d4ActMask s m).testBit i = m.testBit (coordToRingIdx (s.apply (ringCoord i))) := by
  have hbit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ j : Nat, j < 8 →
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
       (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit j =
      match j with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 j hj
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl
  unfold d4ActMask
  rw [hbit _ _ _ _ _ _ _ _ i hi]
  have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem encodeRing8_props (h : Grid) :
    let m : Nat :=
      (if h (ringCoord 0) then 1 else 0) + (if h (ringCoord 1) then 2 else 0) +
      (if h (ringCoord 2) then 4 else 0) + (if h (ringCoord 3) then 8 else 0) +
      (if h (ringCoord 4) then 16 else 0) + (if h (ringCoord 5) then 32 else 0) +
      (if h (ringCoord 6) then 64 else 0) + (if h (ringCoord 7) then 128 else 0)
    m < 256 ∧
    (∀ i, i < 8 → m.testBit i = h (ringCoord i)) ∧
    ringPop8 m = liveNeighbors h (0, 0) := by
  have hall : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
               (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)
      m < 256 ∧
      (m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 ∧
       m.testBit 4 = b4 ∧ m.testBit 5 = b5 ∧ m.testBit 6 = b6 ∧ m.testBit 7 = b7) ∧
      ringPop8 m = boolToNat b0 + boolToNat b1 + boolToNat b2 + boolToNat b3 +
                   boolToNat b4 + boolToNat b5 + boolToNat b6 + boolToNat b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide
  have hs := hall (h (ringCoord 0)) (h (ringCoord 1)) (h (ringCoord 2)) (h (ringCoord 3))
                  (h (ringCoord 4)) (h (ringCoord 5)) (h (ringCoord 6)) (h (ringCoord 7))
  refine ⟨hs.1, ?_, ?_⟩
  · intro i hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs.2.1.1
    · exact hs.2.1.2.1
    · exact hs.2.1.2.2.1
    · exact hs.2.1.2.2.2.1
    · exact hs.2.1.2.2.2.2.1
    · exact hs.2.1.2.2.2.2.2.1
    · exact hs.2.1.2.2.2.2.2.2.1
    · exact hs.2.1.2.2.2.2.2.2.2
  · rw [hs.2.2]
    simp only [liveNeighbors, coordAdd, ringCoord, Int.zero_add]

/-! ## 三、LRAT16 归一化映射正确性与目标子句批量验真 -/

private def apT2NoBirthTrueGrid (g : Grid) (fid t : Nat) (p : Coord) : Bool :=
  match fid with
  | 0 => evolve g t p
  | k + 1 =>
    let (fx, fy) := apT2NoBirthFlipCoordU (k + 1)
    evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) t p

private theorem apT2NoBirthFlipCoordU_in_box (k : Nat) :
    let (fx, fy) := apT2NoBirthFlipCoordU (k + 1)
    (-2 : Int) ≤ (fx : Int) - 16 ∧ (fx : Int) - 16 ≤ 2 ∧
    (-2 : Int) ≤ (fy : Int) - 16 ∧ (fy : Int) - 16 ≤ 2 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => decide
  | n + 25 =>
    have hdef : apT2NoBirthFlipCoordU (n + 25 + 1) = (16, 16) := rfl
    rw [hdef]; decide

private theorem apT2NoBirthNormU_sound (g : Grid)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 2 (0, 0) = evolve g 2 (0, 0)) :
    ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := apT2NoBirthNormU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      apT2NoBirthTrueGrid g fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(apT2NoBirthTrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else apT2NoBirthTrueGrid g f' t' ((x' : Int) - 16, (y' : Int) - 16) := by
  intro fid t ux uy hfid ht hux huy
  cases fid with
  | zero =>
    dsimp only [apT2NoBirthNormU, apT2NoBirthTrueGrid]
    rcases unpack_packKeyU 0 t ux uy (by omega) ht (by omega) (by omega) with ⟨hf, ht', hx, hy⟩
    rw [hf, ht', hx, hy]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | succ k =>
    dsimp only [apT2NoBirthNormU, apT2NoBirthTrueGrid]
    generalize hfc : apT2NoBirthFlipCoordU (k + 1) = fc
    rcases fc with ⟨fx, fy⟩
    dsimp only
    cases t with
    | zero =>
      change (if ((ux : Int) - 16, (uy : Int) - 16) = ((fx : Int) - 16, (fy : Int) - 16)
              then !g ((ux : Int) - 16, (uy : Int) - 16) else g ((ux : Int) - 16, (uy : Int) - 16)) =
        let p := (packKeyU 0 0 ux uy, Nat.beq ux fx && Nat.beq uy fy)
        if p.2 then !(apT2NoBirthTrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16))
        else apT2NoBirthTrueGrid g (Nat.land p.1 31) (Nat.land (Nat.shiftRight p.1 5) 15)
          (((Nat.land (Nat.shiftRight p.1 9) 31 : Nat) : Int) - 16,
           ((Nat.land (Nat.shiftRight p.1 14) 31 : Nat) : Int) - 16)
      dsimp only
      rcases unpack_packKeyU 0 0 ux uy (by omega) (by omega) (by omega) (by omega) with ⟨hf, ht', hx, hy⟩
      rw [hf, ht', hx, hy]
      dsimp only [apT2NoBirthTrueGrid, evolve]
      cases hxy : (Nat.beq ux fx && Nat.beq uy fy) with
      | true =>
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : ((ux : Int) - 16, (uy : Int) - 16) ≠ ((fx : Int) - 16, (fy : Int) - 16) := by
          intro heq
          simp only [Prod.mk.injEq] at heq
          have huxfx : ux = fx := by omega
          have huyfy : uy = fy := by omega
          subst huxfx; subst huyfy
          simp at hxy
        simp [hne]
    | succ t' =>
      change evolve (flipCell g ((fx : Int) - 16, (fy : Int) - 16)) (t' + 1) ((ux : Int) - 16, (uy : Int) - 16) =
        let p :=
          match Nat.beq (t' + 1) 2 && Nat.beq ux 16 && Nat.beq uy 16 with
          | true => (packKeyU 0 2 16 16, false)
          | false =>
            match Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                  Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1)) with
            | true => (packKeyU (k + 1) (t' + 1) ux uy, false)
            | false => (packKeyU 0 (t' + 1) ux uy, false)
        let f' := Nat.land p.1 31
        let t'' := Nat.land (Nat.shiftRight p.1 5) 15
        let x' := Nat.land (Nat.shiftRight p.1 9) 31
        let y' := Nat.land (Nat.shiftRight p.1 14) 31
        if p.2 then !(apT2NoBirthTrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16))
        else apT2NoBirthTrueGrid g f' t'' ((x' : Int) - 16, (y' : Int) - 16)
      dsimp only
      cases h20 : (Nat.beq (t' + 1) 2 && Nat.beq ux 16 && Nat.beq uy 16) with
      | true =>
        dsimp only
        rcases unpack_packKeyU 0 2 16 16 (by omega) (by omega) (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
        rw [hf, ht2, hx, hy]
        simp only [Bool.false_eq_true, ↓reduceIte, apT2NoBirthTrueGrid]
        simp only [Bool.and_eq_true, Nat.beq_eq] at h20
        rcases h20 with ⟨⟨ht2eq, hux16⟩, huy16⟩
        rw [ht2eq, hux16, huy16]
        have hbox := apT2NoBirthFlipCoordU_in_box k
        rw [hfc] at hbox
        simpa using hheal ((fx : Int) - 16) ((fy : Int) - 16) hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      | false =>
        dsimp only
        cases hlc : (Nat.ble ux (fx + (t' + 1)) && Nat.ble fx (ux + (t' + 1)) &&
                     Nat.ble uy (fy + (t' + 1)) && Nat.ble fy (uy + (t' + 1))) with
        | true =>
          dsimp only
          rcases unpack_packKeyU (k + 1) (t' + 1) ux uy hfid ht (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
          rw [hf, ht2, hx, hy]
          simp only [Bool.false_eq_true, ↓reduceIte, apT2NoBirthTrueGrid, hfc]
        | false =>
          dsimp only
          rcases unpack_packKeyU 0 (t' + 1) ux uy (by omega) ht (by omega) (by omega) with ⟨hf, ht2, hx, hy⟩
          rw [hf, ht2, hx, hy]
          simp only [Bool.false_eq_true, ↓reduceIte, apT2NoBirthTrueGrid]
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
          exact evolve_flipCell_outside g ((fx : Int) - 16, (fy : Int) - 16) (t' + 1)
                ((ux : Int) - 16, (uy : Int) - 16) hout

private def goalEntryMatchesMask (m : Nat) (entry : Nat × Nat × Nat × Nat × Bool × Nat) : Bool :=
  let (fid, t, ux, uy, targ, _) := entry
  if fid == 0 && t == 1 && ux == 16 && uy == 16 then targ == false
  else if fid == 0 && t == 2 && ux == 16 && uy == 16 then targ == true
  else if fid == 0 && t == 1 && ux == 15 && uy == 15 then targ == m.testBit 0
  else if fid == 0 && t == 1 && ux == 15 && uy == 16 then targ == m.testBit 1
  else if fid == 0 && t == 1 && ux == 15 && uy == 17 then targ == m.testBit 2
  else if fid == 0 && t == 1 && ux == 16 && uy == 15 then targ == m.testBit 3
  else if fid == 0 && t == 1 && ux == 16 && uy == 17 then targ == m.testBit 4
  else if fid == 0 && t == 1 && ux == 17 && uy == 15 then targ == m.testBit 5
  else if fid == 0 && t == 1 && ux == 17 && uy == 16 then targ == m.testBit 6
  else if fid == 0 && t == 1 && ux == 17 && uy == 17 then targ == m.testBit 7
  else false

private def goalsMatchMask (m : Nat) (goals : List (Nat × Nat × Nat × Nat × Bool × Nat)) : Bool :=
  goals.all (goalEntryMatchesMask m)

private theorem all10_goalsMatch_ok :
    goalsMatchMask (orbMask 0) apT2NBGoals_0 &&
    goalsMatchMask (orbMask 1) apT2NBGoals_1 &&
    goalsMatchMask (orbMask 2) apT2NBGoals_2 &&
    goalsMatchMask (orbMask 3) apT2NBGoals_3 &&
    goalsMatchMask (orbMask 4) apT2NBGoals_4 &&
    goalsMatchMask (orbMask 5) apT2NBGoals_5 &&
    goalsMatchMask (orbMask 6) apT2NBGoals_6 &&
    goalsMatchMask (orbMask 7) apT2NBGoals_7 &&
    goalsMatchMask (orbMask 8) apT2NBGoals_8 &&
    goalsMatchMask (orbMask 9) apT2NBGoals_9 = true := rfl

private theorem goalsMatchMask_sound (g : Grid) (m : Nat)
    (h1 : step g (0, 0) = false) (h2 : evolve g 2 (0, 0) = true)
    (hring : ∀ i, i < 8 → step g (ringCoord i) = m.testBit i)
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hok : goalsMatchMask m goals = true) :
    ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      fid < 32 ∧ t < 16 ∧ apT2NoBirthTrueGrid g fid t ((ux : Int) - 16, (uy : Int) - 16) = targ := by
  intro fid t ux uy targ v hmem
  have he := List.all_eq_true.mp hok (fid, t, ux, uy, targ, v) hmem
  unfold goalEntryMatchesMask at he
  dsimp only at he
  by_cases c0 : (fid == 0 && t == 1 && ux == 16 && uy == 16) = true
  · rw [c0] at he; simp only [↓reduceIte, beq_iff_eq] at he
    simp only [Bool.and_eq_true, beq_iff_eq] at c0
    rcases c0 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, he] using h1⟩
  · rw [Bool.eq_false_iff.mpr c0] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
    by_cases c1 : (fid == 0 && t == 2 && ux == 16 && uy == 16) = true
    · rw [c1] at he; simp only [↓reduceIte, beq_iff_eq] at he
      simp only [Bool.and_eq_true, beq_iff_eq] at c1
      rcases c1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, he] using h2⟩
    · rw [Bool.eq_false_iff.mpr c1] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
      by_cases c2 : (fid == 0 && t == 1 && ux == 15 && uy == 15) = true
      · rw [c2] at he; simp only [↓reduceIte, beq_iff_eq] at he
        simp only [Bool.and_eq_true, beq_iff_eq] at c2
        rcases c2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 0 (by omega)⟩
      · rw [Bool.eq_false_iff.mpr c2] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
        by_cases c3 : (fid == 0 && t == 1 && ux == 15 && uy == 16) = true
        · rw [c3] at he; simp only [↓reduceIte, beq_iff_eq] at he
          simp only [Bool.and_eq_true, beq_iff_eq] at c3
          rcases c3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 1 (by omega)⟩
        · rw [Bool.eq_false_iff.mpr c3] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
          by_cases c4 : (fid == 0 && t == 1 && ux == 15 && uy == 17) = true
          · rw [c4] at he; simp only [↓reduceIte, beq_iff_eq] at he
            simp only [Bool.and_eq_true, beq_iff_eq] at c4
            rcases c4 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 2 (by omega)⟩
          · rw [Bool.eq_false_iff.mpr c4] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
            by_cases c5 : (fid == 0 && t == 1 && ux == 16 && uy == 15) = true
            · rw [c5] at he; simp only [↓reduceIte, beq_iff_eq] at he
              simp only [Bool.and_eq_true, beq_iff_eq] at c5
              rcases c5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
              exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 3 (by omega)⟩
            · rw [Bool.eq_false_iff.mpr c5] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
              by_cases c6 : (fid == 0 && t == 1 && ux == 16 && uy == 17) = true
              · rw [c6] at he; simp only [↓reduceIte, beq_iff_eq] at he
                simp only [Bool.and_eq_true, beq_iff_eq] at c6
                rcases c6 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 4 (by omega)⟩
              · rw [Bool.eq_false_iff.mpr c6] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
                by_cases c7 : (fid == 0 && t == 1 && ux == 17 && uy == 15) = true
                · rw [c7] at he; simp only [↓reduceIte, beq_iff_eq] at he
                  simp only [Bool.and_eq_true, beq_iff_eq] at c7
                  rcases c7 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                  exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 5 (by omega)⟩
                · rw [Bool.eq_false_iff.mpr c7] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
                  by_cases c8 : (fid == 0 && t == 1 && ux == 17 && uy == 16) = true
                  · rw [c8] at he; simp only [↓reduceIte, beq_iff_eq] at he
                    simp only [Bool.and_eq_true, beq_iff_eq] at c8
                    rcases c8 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                    exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 6 (by omega)⟩
                  · rw [Bool.eq_false_iff.mpr c8] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
                    by_cases c9 : (fid == 0 && t == 1 && ux == 17 && uy == 17) = true
                    · rw [c9] at he; simp only [↓reduceIte, beq_iff_eq] at he
                      simp only [Bool.and_eq_true, beq_iff_eq] at c9
                      rcases c9 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                      exact ⟨by omega, by omega, by simpa [apT2NoBirthTrueGrid, evolve, ringCoord, he] using hring 7 (by omega)⟩
                    · rw [Bool.eq_false_iff.mpr c9] at he; simp at he

private theorem apT2NoBirthTrueGrid_step (g : Grid) :
    ∀ fid t p, apT2NoBirthTrueGrid g fid (t + 1) p = step (apT2NoBirthTrueGrid g fid t) p := by
  intro fid t p
  cases fid with
  | zero => rfl
  | succ k =>
    change step (evolve (flipCell g _) t) p = step (apT2NoBirthTrueGrid g (k + 1) t) p
    congr 1

/-! ## 四、主定理群：非周期 `T = 2` 零出生、单调熄灭、全周期静态坍缩与扩张前沿障碍 -/

/-- **主定理 1（非周期 `T = 2` 零出生原点逐点自愈不可能性）**：
    对 `ℤ²` 上**完全任意**格局 `g : Grid`（零对称性、零空间周期性、零时间周期性、零 `g (0,0)` 初态假设！），
    若 `step g (0, 0) = false` 且 `evolve g 2 (0, 0) = true`（即原点在 `t = 1 → t = 2` 发生出生跃迁），
    则不可能在原点对 `[-2, 2]²` 内全部 25 个单格翻转实现 2 步自愈！ -/
theorem no_2step_aperiodic_birth_origin (g : Grid)
    (h1 : step g (0, 0) = false) (h2 : evolve g 2 (0, 0) = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 2 (0, 0) = evolve g 2 (0, 0)) : False := by
  -- 1. 由 `step g (0,0) = false` 与 `step (step g) (0,0) = true` 推出 8-邻域恰好 3 个活细胞
  have hnbr3 : liveNeighbors (step g) (0, 0) = 3 := by
    have hs2 : lifeRule (step g (0, 0)) (liveNeighbors (step g) (0, 0)) = true := h2
    rw [h1] at hs2
    unfold lifeRule at hs2
    simpa using hs2
  -- 2. 将 `step g` 的 8-邻域编码为 8-bit 掩码 `m < 256` 并经 `D₄` 归约为 10 个轨道之一
  rcases encodeRing8_props (step g) with ⟨hm_lt, hm_bit, hm_pop⟩
  let m : Nat :=
    (if step g (ringCoord 0) then 1 else 0) + (if step g (ringCoord 1) then 2 else 0) +
    (if step g (ringCoord 2) then 4 else 0) + (if step g (ringCoord 3) then 8 else 0) +
    (if step g (ringCoord 4) then 16 else 0) + (if step g (ringCoord 5) then 32 else 0) +
    (if step g (ringCoord 6) then 64 else 0) + (if step g (ringCoord 7) then 128 else 0)
  have hpop3 : ringPop8 m = 3 := hm_pop.trans hnbr3
  rcases checkAllPop3Tree_sound 8 0 m checkAllPop3Tree_ok (Nat.zero_le m) (by simpa using hm_lt) hpop3 with ⟨hk_lt, hd4m⟩
  let s : D4 := (findOrb m).1
  let k : Nat := (findOrb m).2
  -- 3. 构造 `D₄` 旋转/反射后的格局 `G(p) = g(s(p))`，保持 `(h1, h2, hheal)` 且 8-邻域恰等于 `orbMask k`
  let G : Grid := fun p => g (s.apply p)
  have hG1 : step G (0, 0) = false := by
    rw [D4.step_d4_equivariant s g (0, 0), d4_apply_zero]; exact h1
  have hG2 : evolve G 2 (0, 0) = true := by
    rw [evolve_d4_equivariant s g 2 (0, 0), d4_apply_zero]; exact h2
  have hGheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell G (ex, ey)) 2 (0, 0) = evolve G 2 (0, 0) := by
    intro ex ey hx1 hx2 hy1 hy2
    rw [flipCell_d4_eq s g (ex, ey), evolve_d4_equivariant s _ 2 (0, 0),
        evolve_d4_equivariant s g 2 (0, 0), d4_apply_zero]
    have hbox := d4_apply_box2 s ex ey hx1 hx2 hy1 hy2
    exact hheal (s.apply (ex, ey)).1 (s.apply (ex, ey)).2 hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  have hGring : ∀ i, i < 8 → step G (ringCoord i) = (orbMask k).testBit i := by
    intro i hi
    rw [D4.step_d4_equivariant s g (ringCoord i), ← ringCoord_d4_idx s i hi,
        ← hm_bit _ (by
          have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;> decide),
        ← d4ActMask_testBit s m i hi, hd4m]
  -- 4. 对 10 个轨道逐一应用纯内核 LRAT16 证书导出矛盾
  have hall := all10_goalsMatch_ok
  simp only [Bool.and_eq_true] at hall
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hk_cases with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 331 8 232 apT2NBGoals_0
      (goalsMatchMask_sound G (orbMask 0) hG1 hG2 hGring apT2NBGoals_0 hall.1.1.1.1.1.1.1.1.1)
      apT2NBVarBlocks_0 apT2NBCoreBlocks_0 apT2NBLratBlocks_0 apT2NB_orb0_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 8 139 8 198 apT2NBGoals_1
      (goalsMatchMask_sound G (orbMask 1) hG1 hG2 hGring apT2NBGoals_1 hall.1.1.1.1.1.1.1.1.2)
      apT2NBVarBlocks_1 apT2NBCoreBlocks_1 apT2NBLratBlocks_1 apT2NB_orb1_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 310 8 213 apT2NBGoals_2
      (goalsMatchMask_sound G (orbMask 2) hG1 hG2 hGring apT2NBGoals_2 hall.1.1.1.1.1.1.1.2)
      apT2NBVarBlocks_2 apT2NBCoreBlocks_2 apT2NBLratBlocks_2 apT2NB_orb2_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 303 9 328 apT2NBGoals_3
      (goalsMatchMask_sound G (orbMask 3) hG1 hG2 hGring apT2NBGoals_3 hall.1.1.1.1.1.1.2)
      apT2NBVarBlocks_3 apT2NBCoreBlocks_3 apT2NBLratBlocks_3 apT2NB_orb3_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 293 8 250 apT2NBGoals_4
      (goalsMatchMask_sound G (orbMask 4) hG1 hG2 hGring apT2NBGoals_4 hall.1.1.1.1.1.2)
      apT2NBVarBlocks_4 apT2NBCoreBlocks_4 apT2NBLratBlocks_4 apT2NB_orb4_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 376 9 376 apT2NBGoals_5
      (goalsMatchMask_sound G (orbMask 5) hG1 hG2 hGring apT2NBGoals_5 hall.1.1.1.1.2)
      apT2NBVarBlocks_5 apT2NBCoreBlocks_5 apT2NBLratBlocks_5 apT2NB_orb5_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 10 581 10 891 apT2NBGoals_6
      (goalsMatchMask_sound G (orbMask 6) hG1 hG2 hGring apT2NBGoals_6 hall.1.1.1.2)
      apT2NBVarBlocks_6 apT2NBCoreBlocks_6 apT2NBLratBlocks_6 apT2NB_orb6_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 10 535 10 541 apT2NBGoals_7
      (goalsMatchMask_sound G (orbMask 7) hG1 hG2 hGring apT2NBGoals_7 hall.1.1.2)
      apT2NBVarBlocks_7 apT2NBCoreBlocks_7 apT2NBLratBlocks_7 apT2NB_orb7_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 10 615 10 851 apT2NBGoals_8
      (goalsMatchMask_sound G (orbMask 8) hG1 hG2 hGring apT2NBGoals_8 hall.1.2)
      apT2NBVarBlocks_8 apT2NBCoreBlocks_8 apT2NBLratBlocks_8 apT2NB_orb8_ok
  · rw [hk] at hGring
    exact verifyZeroTseitinLRAT16_sound_bounded (apT2NoBirthTrueGrid G) (apT2NoBirthTrueGrid_step G)
      apT2NoBirthNormU (apT2NoBirthNormU_sound G hGheal)
      7 116 9 498 9 325 apT2NBGoals_9
      (goalsMatchMask_sound G (orbMask 9) hG1 hG2 hGring apT2NBGoals_9 hall.2)
      apT2NBVarBlocks_9 apT2NBCoreBlocks_9 apT2NBLratBlocks_9 apT2NB_orb9_ok

/-- **主定理 2（任意格点平移不变版：非周期 `T = 2` 零出生逐点自愈不可能性）**：
    对 `ℤ²` 上任意格局 `g` 与任意格点 `p`，若 `step g p = false` 且 `evolve g 2 p = true`，
    则不可能在 `p` 处对 `p + [-2, 2]²` 内全部 25 个单格翻转实现 2 步自愈。 -/
theorem no_2step_aperiodic_birth_cell (g : Grid) (p : Coord)
    (h1 : step g p = false) (h2 : evolve g 2 p = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (coordAdd (ex, ey) p)) 2 p = evolve g 2 p) : False := by
  let gp : Grid := translate p g
  have h1' : step gp (0, 0) = false := by
    rw [step_translate p g (0, 0)]; simpa [coordAdd] using h1
  have h2' : evolve gp 2 (0, 0) = true := by
    rw [evolve_translate p g 2 (0, 0)]; simpa [coordAdd] using h2
  have hheal' : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell gp (ex, ey)) 2 (0, 0) = evolve gp 2 (0, 0) := by
    intro ex ey hx1 hx2 hy1 hy2
    rw [flipCell_translate_eq' p g (ex, ey), evolve_translate p _ 2 (0, 0), evolve_translate p g 2 (0, 0)]
    simpa [coordAdd] using hheal ex ey hx1 hx2 hy1 hy2
  exact no_2step_aperiodic_birth_origin gp h1' h2' hheal'

/-- **推论 2A（非周期 `(0, 0, 1)` 纯出生 2 步自愈不可能性）**。 -/
theorem no_2step_aperiodic_001_origin (g : Grid)
    (_h0 : g (0, 0) = false) (h1 : step g (0, 0) = false) (h2 : evolve g 2 (0, 0) = true)
    (hheal : ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell g (ex, ey)) 2 (0, 0) = evolve g 2 (0, 0)) : False :=
  no_2step_aperiodic_birth_origin g h1 h2 hheal

/-- **主定理 3（单格永久熄灭单调性，完全逐点局部、无需其他格点自愈！）**：
    对 `ℤ²` 上任意格局 `g` 与任意单个格点 `p`，若在时刻 `t₀ ≥ 1` 有 `evolve g t₀ p = false`，
    且从 `t₀ - 1` 起的每一相位 `t` 格点 `p` 自身均满足逐点 2 步 1-比特自愈，
    则对一切 `k : Nat` 恒有 `evolve g (t₀ + k) p = false`（永不重燃，永不被攻占！）。 -/
theorem pointwise_2step_selfHealing_dead_stays_dead (g : Grid) (p : Coord) (t0 : Nat)
    (ht0 : 1 ≤ t0) (hdead : evolve g t0 p = false)
    (hheal : ∀ t : Nat, t0 - 1 ≤ t →
      ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
        evolve (flipCell (evolve g t) (coordAdd (ex, ey) p)) 2 p = evolve g (t + 2) p) :
    ∀ k : Nat, evolve g (t0 + k) p = false := by
  intro k
  induction k with
  | zero => simpa using hdead
  | succ m ih =>
    cases hnext : evolve g (t0 + (m + 1)) p with
    | false => rfl
    | true =>
      exfalso
      let tbase := t0 - 1 + m
      have h1_idx : tbase + 1 = t0 + m := by omega
      have h2_idx : tbase + 2 = t0 + (m + 1) := by omega
      have h1 : step (evolve g tbase) p = false := by
        have hs : step (evolve g tbase) p = evolve g (tbase + 1) p := rfl
        rw [hs, h1_idx]; exact ih
      have h2 : evolve (evolve g tbase) 2 p = true := by
        rw [evolve_add_eq g tbase 2, h2_idx]; exact hnext
      apply no_2step_aperiodic_birth_cell (evolve g tbase) p h1 h2
      intro ex ey hx1 hx2 hy1 hy2
      rw [evolve_add_eq g tbase 2]
      exact hheal tbase (by omega) ex ey hx1 hx2 hy1 hy2

/-- **主定理 4（全周期 `P ≥ 1` 逐点无振荡定理）**：
    对任意周期 `P ≥ 1`、任意格局 `g` 与任意单个格点 `p`（无需任何其他格点自愈！），
    若 `p` 的轨迹以 `P` 为周期且每一相位均满足逐点 2 步 1-比特自愈，
    则 `p` 的状态对所有时刻 `t : Nat` 恒定不变：`evolve g t p = g p`！ -/
theorem allPhase_pointwise_2step_selfHealing_periodic_cell_constant (g : Grid) (p : Coord) (P : Nat)
    (hP : 1 ≤ P) (hper : ∀ t : Nat, evolve g (t + P) p = evolve g t p)
    (hheal : ∀ t : Nat, ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell (evolve g t) (coordAdd (ex, ey) p)) 2 p = evolve g (t + 2) p) :
    ∀ t : Nat, evolve g t p = g p := by
  -- 任何时刻 `t` 均有 `evolve g (t + k * P) p = evolve g t p`
  have hmul : ∀ (t k : Nat), evolve g (t + k * P) p = evolve g t p := by
    intro t k
    induction k with
    | zero => simp
    | succ m ih =>
      have hidx : t + (m + 1) * P = (t + m * P) + P := by
        rw [Nat.succ_mul]; omega
      rw [hidx, hper, ih]
  -- 证明不存在任何时刻 `t₀` 满足 `evolve g t₀ p = false` 且 `evolve g t₁ p = true`
  have hno_diff : ∀ t1 t2 : Nat, evolve g t1 p = false → evolve g t2 p = true → False := by
    intro t1 t2 hf ht
    have hf' : evolve g (t1 + P) p = false := by
      have := hper t1; rw [this]; exact hf
    have hge1 : 1 ≤ t1 + P := by omega
    -- 选取足够大的周期倍数 `k` 使 `t2 + k * P ≥ t1 + P`
    let k : Nat := t1 + 1
    have hle : t1 + P ≤ t2 + k * P := by
      have h1 : 1 * P ≤ k * P := Nat.mul_le_mul_right P (by omega)
      have h2 : t1 ≤ k * P := by
        have hkP : k ≤ k * P := Nat.le_mul_of_pos_right k (by omega)
        omega
      have hk1 : k * P = t1 * P + P := by
        change (t1 + 1) * P = t1 * P + P
        rw [Nat.succ_mul]
      have ht1P : t1 ≤ t1 * P := Nat.le_mul_of_pos_right t1 (by omega)
      omega
    have hdead_all := pointwise_2step_selfHealing_dead_stays_dead g p (t1 + P) hge1 hf'
      (fun t _ ex ey hx1 hx2 hy1 hy2 => hheal t ex ey hx1 hx2 hy1 hy2)
      ((t2 + k * P) - (t1 + P))
    have hidx : (t1 + P) + ((t2 + k * P) - (t1 + P)) = t2 + k * P := by omega
    rw [hidx, hmul t2 k, ht] at hdead_all
    cases hdead_all
  intro t
  cases hgt : evolve g t p <;> cases hg0 : g p
  · rfl
  · exfalso; exact hno_diff t 0 hgt (by simpa [evolve] using hg0)
  · exfalso; exact hno_diff 0 t (by simpa [evolve] using hg0) hgt
  · rfl

/-- **主定理 5（全周期 `P ≥ 1` 逐点 2 步自愈必坍缩为静物）**：
    对任意周期 `P ≥ 1` 与任意格局 `g : Grid`（零空间对称性、零空间周期性），
    若 `evolve g P = g` 且每一格点在每一相位均满足逐点 2 步 1-比特自愈，
    则 `g` 必为静物（`step g = g`）！ -/
theorem allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife (g : Grid) (P : Nat)
    (hP : 1 ≤ P) (hper : evolve g P = g)
    (hheal : ∀ (p : Coord) (t : Nat), ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell (evolve g t) (coordAdd (ex, ey) p)) 2 p = evolve g (t + 2) p) :
    step g = g := by
  funext p
  have hper_p : ∀ t : Nat, evolve g (t + P) p = evolve g t p := by
    intro t
    have hcomm : t + P = P + t := by omega
    rw [hcomm, ← evolve_add_eq g P t, hper]
  exact allPhase_pointwise_2step_selfHealing_periodic_cell_constant g p P hP hper_p (hheal p) 1

/-- **主定理 6（2 步逐点自愈扩张前沿不可能性定理）**：
    若格点 `p` 在 `t = 1` 仍处于死态（例如位于有限种子 1-邻域之外的任意背景细胞），
    且在后续每一相位 `t` 格点 `p` 均保持逐点 2 步 1-比特自愈，
    则对一切时刻 `T ≥ 1` 恒有 `evolve g T p = false`——扩张前沿永远无法在维持 2 步自愈的前提下攻占 `p`！ -/
theorem no_2step_pointwise_expanding_front (g : Grid) (p : Coord)
    (hdead1 : step g p = false)
    (hheal : ∀ t : Nat, ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell (evolve g t) (coordAdd (ex, ey) p)) 2 p = evolve g (t + 2) p) :
    ∀ T : Nat, 1 ≤ T → evolve g T p = false := by
  intro T hT
  have h := pointwise_2step_selfHealing_dead_stays_dead g p 1 (by omega) hdead1
    (fun t _ ex ey hx1 hx2 hy1 hy2 => hheal t ex ey hx1 hx2 hy1 hy2) (T - 1)
  have hidx : 1 + (T - 1) = T := by omega
  rw [hidx] at h
  exact h

/-- **非空性见证**：全死真空 `fun _ => false` 严格满足全相位逐点 2 步自愈前提（上述全周期与前沿定理均非真空成立）。 -/
theorem vacuum_satisfies_allPhase_pointwise_2step_selfHealing :
    ∀ (p : Coord) (t : Nat), ∀ ex ey : Int, -2 ≤ ex → ex ≤ 2 → -2 ≤ ey → ey ≤ 2 →
      evolve (flipCell (evolve (fun _ => false) t) (coordAdd (ex, ey) p)) 2 p =
        evolve (fun _ => false) (t + 2) p := by
  have hev_vac : ∀ (n : Nat) (q : Coord), evolve (fun _ => false) n q = false := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro q
      change step (evolve (fun _ => false) m) q = false
      have heq : evolve (fun _ => false) m = fun _ => false := funext ih
      rw [heq]; rfl
  have hflip1 : ∀ (e q : Coord), step (flipCell (fun _ => false) e) q = false := by
    intro ⟨ex, ey⟩ ⟨qx, qy⟩
    have hle : ∀ (a b c d f h i j : Bool),
        (boolToNat a + boolToNat b + boolToNat c + boolToNat d +
         boolToNat f + boolToNat h + boolToNat i + boolToNat j ≤ 1) →
        ∀ cur : Bool, lifeRule cur (boolToNat a + boolToNat b + boolToNat c + boolToNat d +
          boolToNat f + boolToNat h + boolToNat i + boolToNat j) = false := by
      intro a b c d f h i j hsum cur
      cases cur <;> unfold lifeRule <;> simp <;> omega
    unfold step liveNeighbors flipCell coordAdd
    apply hle
    have hpair : ∀ (x y : Int),
        boolToNat (if (x, y) = (ex, ey) then !false else false) =
        if x = ex ∧ y = ey then 1 else 0 := by
      intro x y
      by_cases h : x = ex ∧ y = ey
      · rcases h with ⟨rfl, rfl⟩; simp [boolToNat]
      · have hne : (x, y) ≠ (ex, ey) := by intro heq; apply h; exact Prod.mk.inj heq
        simp [hne, h, boolToNat]
    simp only [hpair]
    split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega
  intro p t ex ey _ _ _ _
  have hv : evolve (fun _ => false) t = fun _ => false := funext (hev_vac t)
  rw [hv, hev_vac (t + 2) p]
  change step (step (flipCell (fun _ => false) (coordAdd (ex, ey) p))) p = false
  have hs1 : step (flipCell (fun _ => false) (coordAdd (ex, ey) p)) = fun _ => false :=
    funext (hflip1 (coordAdd (ex, ey) p))
  rw [hs1]; rfl

end IceNineLife
