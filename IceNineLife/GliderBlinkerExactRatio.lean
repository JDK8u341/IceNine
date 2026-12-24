/-
  IceNineLife/GliderBlinkerExactRatio.lean

  **全平面 `ℤ²` 滑翔机-闪烁器（`Glider + Blinker`）碰撞精确分支比定理（`μ_Blinker(G) = 7 / 12 < 1`）**
  （100% 纯核心 Lean 4 内核 `rfl` + 通用二进制燃料 SWAR 位板剥离验证，零外部信任、零自定义公理）：

  继模块 37（`GliderBlockZeroOutput.lean`, `μ_Block(G) = 0`）与模块 38（`LwssBlockZeroOutput.lean`, `μ_Block(LWSS) = 0`）之后，
  本模块对标准康威生命游戏 B3/S23 稀薄随机汤中第二大原初灰烬——周期-2 闪烁器（`Blinker`，`O(p³)` 阶权重 `2p³`）——
  与任意入站滑翔机的碰撞建立全平面 `ℤ²` 精确分类与亚临界 Galton-Watson 分支比定理：

  1. **闪烁器精确周期-2 演化与滑翔机对角滑移反射对偶（`glider5_flipDiag_eq_evolve2`, `gliderBlinker_flipDiag_duality`）**：
     - 纯内核 SWAR 验真水平/垂直闪烁器 `blinkerHGrid ↔ blinkerVGrid` 精确互换；
     - 证明标准滑翔机满足精确对角滑移反射恒等式：`evolve glider5Grid 2 (x, y) = glider5Grid (y - 1, x)`，
       从而把全部 `96 = 4 × 2 × 12` 种撞击几何（`4` 相位 × `2` 闪烁器朝向 × `12` 轨道）与 `2` 条擦边轨道
       无损解析归约至仅 `12 + 2` 条标准 `(ph = 0, ori = H)` 轨道！
  2. **无限错失与擦边轨道定理（`gliderBlinker_far_miss_all_time`, `gliderBlinker_grazing_miss_all_time`）**：
     - 全部远区轨道（`d ≤ -7 ∨ d ≥ 8 ∨ x₀ ≥ 4 ∨ y₀ ≥ 4`）对一切时刻 `t : ℕ` 满足 `L_∞ ≥ 3` 严格无相互作用；
     - 两条擦边轨道 `d = -6`（13 步）与 `d = 7`（11 步）在 `24×24` SWAR 下逐拍验真永不发生任何相互作用。
  3. **二进制燃料分箱 SWAR 位板剥离引擎（`swarIterSafeMaskBin`, `encodesBox_peel`）**：
     - 采用 `O(log T)` 递归深度的二进制燃料步进器（避开线性 `maxRecDepth`）与解析半平面禁止掩码
       （`mkLtXMask`, `mkGtXMask`, `mkLtYMask`），在每段演化中同步验真剩余核心严格留驻指定半平面内，
       并通过 `evolve_union_of_Linf3` 逐段剥离所有逃逸滑翔机。
  4. **全部 12 条标准撞击轨道的精确完备分类（`canonical_hit_classified`）**：
     - **`10 / 12` 条轨道**（`d ∈ {-5,-4,-3,-2,-1,0,2,4,5,6}`）：永久定型为有界周期-2 灰烬，**严格输出 `0` 只逃逸滑翔机**
       （其中 `d ∈ {-2,-1,0}` 共 `3 / 12 = 25%` 彻底湮灭为空格局 `∅`，`d = 5` 于 `T = 182` 定型为 55 活细胞灰烬）；
     - **轨道 `d = 3`**：于 `62×76` SWAR 中 `T = 559` 步永久定型为 `[-8, 30] × [-15, 48]` 内的周期-2 有界核心，
       并在 `t = 232, 312` 精确剥离 **恰 `2` 只** 彼此及与核心永久 `L_∞ ≥ 3` 分离的逃逸滑翔机（方向 `(-1, 1)` 与 `(-1, -1)`）；
     - **轨道 `d = 1`**：于 `158×140` SWAR 中 `T = 2608` 步永久定型为 `[-50, 79] × [-43, 52]` 内的周期-2 有界核心，
       并在 `t = 356, 656, 744, 2124, 2492` 精确剥离 **恰 `5` 只** 彼此及与核心永久 `L_∞ ≥ 3` 分离的逃逸滑翔机！
  5. **精确亚临界分支比主定理（`gliderBlinker_exact_ratio_7_12`, `gliderBlinker_universal_dichotomy`）**：
     - 对全部 `96` 种撞击几何（`4` 相位 × `2` 朝向 × `12` 轨道），总逃逸滑翔机数严格等于 **`56`**，
       精确平均分支比 **`μ_Blinker(G) = 56 / 96 = 7 / 12 < 1`**，
       进而结合 `μ_Block(G) = 0`（模块 37）与 `O(p³)` 阶权重 `4 : 2` 立即给出小密度随机汤精确首阶亚临界分支比 `7 / 36 < 1`！
-/

import IceNineLife.GliderBlockZeroOutput

set_option maxRecDepth 2000

namespace IceNineLife

/-! ## 〇、对数深度 `2^n` 与快速位板打包（零 `maxRecDepth`） -/

/-- `O(log n)` 重复平方 `2^n`（`fuel = 16` 支持全部 `n < 65536` 且无线性递归深度问题）。 -/
def pow2Fuel : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n =>
    if n == 0 then 1
    else
      let h := pow2Fuel fuel (n / 2)
      if n % 2 == 0 then h * h else 2 * (h * h)

theorem pow2Fuel_eq : ∀ (fuel n : Nat), n < 2 ^ fuel → pow2Fuel fuel n = 2 ^ n
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0; rfl
  | fuel + 1, n, hn => by
    unfold pow2Fuel
    by_cases h0 : n = 0
    · subst h0; simp
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      have ih := pow2Fuel_eq fuel (n / 2) hhalf_lt
      rw [ih]
      by_cases hev : n % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        rw [← Nat.pow_add]
        congr 1; omega
      · have hevb : (n % 2 == 0) = false := beq_false_of_ne hev
        simp only [hevb, Bool.false_eq_true, ↓reduceIte]
        rw [← Nat.pow_add, ← Nat.pow_succ']
        congr 1; omega

def packBoxCoordsFast (stride : Nat) (x0 y0 : Int) (coords : List Coord) : Nat :=
  coords.foldl (fun acc p =>
    acc ||| pow2Fuel 16 ((p.2 - y0).toNat * stride + (p.1 - x0).toNat)) 0

private theorem foldl_packFast_eq (stride : Nat) (x0 y0 : Int) :
    ∀ (coords : List Coord) (acc : Nat),
      (∀ p ∈ coords, (p.2 - y0).toNat * stride + (p.1 - x0).toNat < 2 ^ 16) →
      coords.foldl (fun a p => a ||| pow2Fuel 16 ((p.2 - y0).toNat * stride + (p.1 - x0).toNat)) acc =
      coords.foldl (fun a p => a ||| (1 <<< ((p.2 - y0).toNat * stride + (p.1 - x0).toNat))) acc
  | [], _, _ => rfl
  | p :: ps, acc, hall => by
    simp only [List.foldl_cons]
    have hp := hall p (by simp)
    have heq : pow2Fuel 16 ((p.2 - y0).toNat * stride + (p.1 - x0).toNat) =
        1 <<< ((p.2 - y0).toNat * stride + (p.1 - x0).toNat) := by
      rw [pow2Fuel_eq 16 _ hp, Nat.shiftLeft_eq, Nat.one_mul]
    rw [heq]
    exact foldl_packFast_eq stride x0 y0 ps _ (fun q hq => hall q (by simp [hq]))

theorem encodesBox_packBoxCoordsFast (stride H : Nat) (x0 y0 : Int)
    (hstr : stride ≥ 5) (hsize : stride * H ≤ 2 ^ 16)
    (coords : List Coord)
    (hin : ∀ p ∈ coords, x0 + 2 ≤ p.1 ∧ p.1 < x0 + (stride : Int) - 2 ∧
                         y0 + 2 ≤ p.2 ∧ p.2 < y0 + (H : Int) - 2) :
    EncodesBox stride H x0 y0 (gridOfCoords coords) (packBoxCoordsFast stride x0 y0 coords) := by
  have heq : packBoxCoordsFast stride x0 y0 coords = packBoxCoords stride x0 y0 coords := by
    unfold packBoxCoordsFast packBoxCoords
    exact foldl_packFast_eq stride x0 y0 coords 0 (fun p hp => by
      have hb := hin p hp
      have hdx : (p.1 - x0).toNat < stride := by omega
      have hdy : (p.2 - y0).toNat < H := by omega
      have h1 : ((p.2 - y0).toNat + 1) * stride ≤ H * stride := Nat.mul_le_mul_right stride (by omega)
      rw [Nat.succ_mul, Nat.mul_comm H stride] at h1
      omega)
  rw [heq]
  exact encodesBox_packBoxCoords stride H x0 y0 hstr coords hin

/-! ## 一、闪烁器 `Blinker` 定义、周期-2 精确演化与 `flipDiag` 滑移反射对偶 -/

def blinkerHCoords : List Coord := [(-1, 0), (0, 0), (1, 0)]
def blinkerVCoords : List Coord := [(0, -1), (0, 0), (0, 1)]

def blinkerHGrid : Grid := gridOfCoords blinkerHCoords
def blinkerVGrid : Grid := gridOfCoords blinkerVCoords

/-- `ori = false` 表示水平闪烁器 `H`，`ori = true` 表示垂直闪烁器 `V`。 -/
def blinkerOri (ori : Bool) : Grid :=
  if ori then blinkerVGrid else blinkerHGrid

/-- `Glider + Blinker` 合成初始格局（闪烁器中心位于 `(0, 0)`）。 -/
def gliderBlinkerGrid (x0 y0 : Int) (ph : Nat) (ori : Bool) : Grid :=
  fun p => gliderAt x0 y0 ph p || blinkerOri ori p

/-- 经 `D₄` 对称 `s` 变换后的自由滑翔机（4 拍位移方向为 `sym8Apply s (1, 1)`）。 -/
def gliderSym (s : Sym8) (x0 y0 : Int) (ph : Nat) : Grid :=
  fun p => gliderAt x0 y0 ph (sym8Apply (sym8Inv s) p)

/-- 4 相位标准滑翔机坐标表与经 `D₄` 变换的显式坐标表。 -/
def gliderPhaseCoords (ph : Nat) : List Coord :=
  match ph % 4 with
  | 0 => [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
  | 1 => [(0, 1), (1, 2), (1, 3), (2, 1), (2, 2)]
  | 2 => [(0, 2), (1, 3), (2, 1), (2, 2), (2, 3)]
  | _ => [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)]

def gliderSymCoords (s : Sym8) (x0 y0 : Int) (ph : Nat) : List Coord :=
  (gliderPhaseCoords ph).map (fun p => sym8Apply s (p.1 + x0, p.2 + y0))

private theorem evolve_add_gb2 (g : Grid) (a b : Nat) :
    evolve g (a + b) = evolve (evolve g a) b := by
  induction b with
  | zero => rfl
  | succ k ih => change step (evolve g (a + k)) = step (evolve (evolve g a) k); rw [ih]

private def blinkAct12 : Nat := mkActiveMask 12 12
private def blinkBrd12 : Nat := mkInnerBorderMask 12 12

private theorem blinkerH_swar1_ok :
    swarIterSafe 12 blinkAct12 blinkBrd12 1 (packBoxCoords 12 (-6) (-6) blinkerHCoords) =
      some (packBoxCoords 12 (-6) (-6) blinkerVCoords) := rfl

private theorem blinkerV_swar1_ok :
    swarIterSafe 12 blinkAct12 blinkBrd12 1 (packBoxCoords 12 (-6) (-6) blinkerVCoords) =
      some (packBoxCoords 12 (-6) (-6) blinkerHCoords) := rfl

theorem blinkerH_step : step blinkerHGrid = blinkerVGrid := by
  have hvm := validSwarMasks_mk 12 12 (by omega) (by omega)
  have hencH := encodesBox_packBoxCoords 12 12 (-6) (-6) (by omega) blinkerHCoords (by decide)
  have hencV := encodesBox_packBoxCoords 12 12 (-6) (-6) (by omega) blinkerVCoords (by decide)
  have h1 := swarIterSafe_sound (by omega) (by omega) hvm 1 _ _ blinkerHGrid hencH blinkerH_swar1_ok
  exact encodesBox_eq_grid_any h1 hencV

theorem blinkerV_step : step blinkerVGrid = blinkerHGrid := by
  have hvm := validSwarMasks_mk 12 12 (by omega) (by omega)
  have hencH := encodesBox_packBoxCoords 12 12 (-6) (-6) (by omega) blinkerHCoords (by decide)
  have hencV := encodesBox_packBoxCoords 12 12 (-6) (-6) (by omega) blinkerVCoords (by decide)
  have h1 := swarIterSafe_sound (by omega) (by omega) hvm 1 _ _ blinkerVGrid hencV blinkerV_swar1_ok
  exact encodesBox_eq_grid_any h1 hencH

theorem blinkerOri_step (ori : Bool) : step (blinkerOri ori) = blinkerOri (!ori) := by
  cases ori
  · exact blinkerH_step
  · exact blinkerV_step

theorem blinkerOri_evolve (ori : Bool) (t : Nat) :
    evolve (blinkerOri ori) t = blinkerOri (if t % 2 == 0 then ori else !ori) := by
  induction t with
  | zero => simp [evolve]
  | succ k ih =>
    change step (evolve (blinkerOri ori) k) = _
    rw [ih, blinkerOri_step]
    by_cases h : k % 2 = 0
    · have h2 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h2]
    · have h2 : (k + 1) % 2 = 0 := by omega
      simp [h, h2]

theorem blinkerOri_support (ori : Bool) (p : Coord) (hp : blinkerOri ori p = true) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 := by
  rcases p with ⟨x, y⟩
  cases ori
  · have hm : (x, y) ∈ blinkerHCoords := of_decide_eq_true hp
    simp only [blinkerHCoords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hm : (x, y) ∈ blinkerVCoords := of_decide_eq_true hp
    simp only [blinkerVCoords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem blinkerOri_evolve_support (ori : Bool) (t : Nat) (p : Coord)
    (hp : evolve (blinkerOri ori) t p = true) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 := by
  rw [blinkerOri_evolve] at hp
  exact blinkerOri_support _ p hp

/-- 对角反射精确互换水平与垂直闪烁器。 -/
theorem blinkerOri_flipDiag (ori : Bool) (p : Coord) :
    blinkerOri ori (sym8Apply .flipDiag p) = blinkerOri (!ori) p := by
  rcases p with ⟨x, y⟩
  cases ori <;>
  · unfold blinkerOri blinkerHGrid blinkerVGrid gridOfCoords blinkerHCoords blinkerVCoords sym8Apply
    dsimp only
    apply decide_eq_decide.mpr
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor <;> (rintro (h | h | h) <;>
      first | (left; omega) | (right; left; omega) | (right; right; omega))

private theorem gliderPhase_eq_gridOfCoords (ph : Nat) :
    gliderPhase ph = gridOfCoords (gliderPhaseCoords ph) := by
  have hvm := validSwarMasks_mk 16 16 (by omega) (by omega)
  have henc0 := encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) glider5Coords (by decide)
  have hok1 : swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 1
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
      some (packBoxCoords 16 (-6) (-6) (gliderPhaseCoords 1)) := rfl
  have hok2 : swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 2
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
      some (packBoxCoords 16 (-6) (-6) (gliderPhaseCoords 2)) := rfl
  have hok3 : swarIterSafe 16 (mkActiveMask 16 16) (mkInnerBorderMask 16 16) 3
      (packBoxCoords 16 (-6) (-6) glider5Coords) =
      some (packBoxCoords 16 (-6) (-6) (gliderPhaseCoords 3)) := rfl
  unfold gliderPhase gliderPhaseCoords
  have hm : ph % 4 = 0 ∨ ph % 4 = 1 ∨ ph % 4 = 2 ∨ ph % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> rw [h]
  · rfl
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 1 _ _ glider5Grid henc0 hok1)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) _ (by decide))
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 2 _ _ glider5Grid henc0 hok2)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) _ (by decide))
  · exact encodesBox_eq_grid_any
      (swarIterSafe_sound (by omega) (by omega) hvm 3 _ _ glider5Grid henc0 hok3)
      (encodesBox_packBoxCoords 16 16 (-6) (-6) (by omega) _ (by decide))

theorem gliderSym_eq_gridOfCoords (s : Sym8) (x0 y0 : Int) (ph : Nat) :
    gliderSym s x0 y0 ph = gridOfCoords (gliderSymCoords s x0 y0 ph) := by
  funext p
  unfold gliderSym gliderAt gridOfCoords gliderSymCoords translate coordAdd
  rw [gliderPhase_eq_gridOfCoords ph]
  unfold gridOfCoords
  dsimp only
  simp only [List.mem_map]
  apply decide_eq_decide.mpr
  constructor
  · intro hmem
    refine ⟨((sym8Apply (sym8Inv s) p).1 + -x0, (sym8Apply (sym8Inv s) p).2 + -y0), hmem, ?_⟩
    have h1 : ((sym8Apply (sym8Inv s) p).1 + -x0 + x0, (sym8Apply (sym8Inv s) p).2 + -y0 + y0) =
        sym8Apply (sym8Inv s) p := by apply Prod.ext <;> omega
    rw [h1, sym8Apply_inv_right]
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    have hinv := congrArg (sym8Apply (sym8Inv s)) heq
    rw [sym8Apply_inv_left] at hinv
    have hx : (sym8Apply (sym8Inv s) p).1 + -x0 = a := by
      have := congrArg Prod.fst hinv; dsimp only at this; omega
    have hy : (sym8Apply (sym8Inv s) p).2 + -y0 = b := by
      have := congrArg Prod.snd hinv; dsimp only at this; omega
    rw [hx, hy]; exact hmem

theorem gliderSym_evolve (s : Sym8) (x0 y0 : Int) (ph t : Nat) :
    evolve (gliderSym s x0 y0 ph) t =
      fun p => evolve (gliderAt x0 y0 ph) t (sym8Apply (sym8Inv s) p) := by
  funext p
  exact evolve_sym8 (sym8Inv s) (gliderAt x0 y0 ph) t p

theorem gliderSym_evolve_support (s : Sym8) (x0 y0 : Int) (ph t : Nat) (p : Coord)
    (hp : evolve (gliderSym s x0 y0 ph) t p = true) :
    let q : Int := (((ph % 4 + t) / 4 : Nat) : Int)
    let r : Coord := sym8Apply (sym8Inv s) p
    x0 + q ≤ r.1 ∧ r.1 ≤ x0 + q + 3 ∧ y0 + q ≤ r.2 ∧ r.2 ≤ y0 + q + 3 := by
  rw [gliderSym_evolve] at hp
  have hs := gliderAt_evolve_support x0 y0 ph t (sym8Apply (sym8Inv s) p) hp
  dsimp only at hs ⊢
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- **滑翔机精确对角滑移反射恒等式**：
    对角反射 `flipDiag` 精确等价于将标准滑翔机前进 2 拍并沿 `y` 轴上移 1 格！ -/
theorem glider5_flipDiag_eq_evolve2 :
    (fun p => glider5Grid (sym8Apply .flipDiag p)) =
      translate (0, 1) (evolve glider5Grid 2) := by
  have he2 : evolve glider5Grid 2 = gridOfCoords (gliderPhaseCoords 2) :=
    gliderPhase_eq_gridOfCoords 2
  rw [he2]
  funext ⟨x, y⟩
  unfold glider5Grid gridOfCoords translate coordAdd sym8Apply glider5Coords gliderPhaseCoords
  dsimp only
  apply decide_eq_decide.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor <;> (rintro (h | h | h | h | h) <;>
    first | (left; omega) | (right; left; omega) | (right; right; left; omega)
          | (right; right; right; left; omega) | (right; right; right; right; omega))

/-- 对角反射下的 `gliderAt` 精确坐标与相位变换公式（将轨道 `d = x₀ - y₀` 映为 `1 - d` 且保持相位奇偶性！）。 -/
theorem gliderAt_flipDiag (x0 y0 : Int) (ph : Nat) :
    (fun p => gliderAt x0 y0 ph (sym8Apply .flipDiag p)) =
      gliderAt (y0 + (((ph % 4 + 2) / 4 : Nat) : Int))
               (x0 - 1 + (((ph % 4 + 2) / 4 : Nat) : Int)) (ph % 4 + 2) := by
  funext ⟨x, y⟩
  have h1 : gliderAt x0 y0 ph (sym8Apply .flipDiag (x, y)) =
      evolve (fun q => glider5Grid (sym8Apply .flipDiag q)) (ph % 4) (x - y0, y - x0) := by
    rw [evolve_sym8]
    unfold gliderAt gliderPhase translate coordAdd sym8Apply
    dsimp only
    congr 1
  rw [h1, glider5_flipDiag_eq_evolve2, evolve_translate]
  have hadd : evolve (evolve glider5Grid 2) (ph % 4) = evolve glider5Grid (ph % 4 + 2) := by
    rw [← evolve_add_gb2]; congr 1; omega
  rw [hadd, glider5_evolve_decomp (ph % 4 + 2)]
  unfold gliderAt gliderPhase translate coordAdd
  dsimp only
  congr 1; apply Prod.ext <;> omega

/-- **`Glider + Blinker` 对角反射对偶主引理**：
    对任意 `(x₀, y₀, ph, ori)`，对角反射精确地把 `(ori, d)` 变为 `(!ori, 1 - d)` 并保持 `ph % 2` 不变！ -/
theorem gliderBlinker_flipDiag_duality (x0 y0 : Int) (ph : Nat) (ori : Bool) :
    (fun p => gliderBlinkerGrid x0 y0 ph ori (sym8Apply .flipDiag p)) =
      gliderBlinkerGrid (y0 + (((ph % 4 + 2) / 4 : Nat) : Int))
                        (x0 - 1 + (((ph % 4 + 2) / 4 : Nat) : Int)) (ph % 4 + 2) (!ori) := by
  funext p
  unfold gliderBlinkerGrid
  have hg := congrFun (gliderAt_flipDiag x0 y0 ph) p
  rw [hg, blinkerOri_flipDiag]

/-! ## 二、二进制燃料分箱 SWAR 位板引擎与位板剥离引理 -/

/-- 带附加禁止掩码 `forbidMask` 的安全单步 SWAR：要求每一步之前 `b` 在 `forbidMask` 上全 0。 -/
def swarStepSafeMask (stride activeMask innerBorderMask forbidMask b : Nat) : Option Nat :=
  if (b &&& forbidMask) != 0 then none
  else swarStepSafe stride activeMask innerBorderMask b

/-- `2^k` 步二进制幂递归 SWAR（最大递归深度仅 `k ≤ 12`，彻底避开线性 `maxRecDepth`）。 -/
def swarIterSafeMaskPow (stride activeMask innerBorderMask forbidMask : Nat) :
    Nat → Nat → Option Nat
  | 0, b => swarStepSafeMask stride activeMask innerBorderMask forbidMask b
  | k + 1, b =>
    match swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b with
    | none => none
    | some b1 => swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b1

private def swarIterSafeMaskBinGo (stride activeMask innerBorderMask forbidMask : Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, _, rem, cur => if rem == 0 then some cur else none
  | fuel + 1, k, rem, cur =>
    if rem == 0 then some cur
    else if rem % 2 == 1 then
      match swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k cur with
      | none => none
      | some cur1 =>
        swarIterSafeMaskBinGo stride activeMask innerBorderMask forbidMask fuel (k + 1) (rem / 2) cur1
    else
      swarIterSafeMaskBinGo stride activeMask innerBorderMask forbidMask fuel (k + 1) (rem / 2) cur

/-- `T` 步二进制燃料 SWAR（支持任意 `T < 16384`，仅需 `≤ 14` 层递归）。 -/
def swarIterSafeMaskBin (stride activeMask innerBorderMask forbidMask T b : Nat) : Option Nat :=
  swarIterSafeMaskBinGo stride activeMask innerBorderMask forbidMask 14 0 T b

private theorem swarStepSafeMask_sound {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int} {G : Grid} {b b' : Nat}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask)
    (henc : EncodesBox stride H x0 y0 G b)
    (h : swarStepSafeMask stride activeMask innerBorderMask forbidMask b = some b') :
    EncodesBox stride H x0 y0 (step G) b' ∧
    (∀ dx dy : Nat, dx < stride → dy < H →
      forbidMask.testBit (dy * stride + dx) = true → G (x0 + (dx : Int), y0 + (dy : Int)) = false) := by
  unfold swarStepSafeMask at h
  split at h
  · cases h
  · rename_i hne
    have hzero : (b &&& forbidMask) = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      exact hne
    refine ⟨swarStepSafe_sound hs hH hvm henc h, ?_⟩
    intro dx dy hdx hdy hf
    have hbit := congrArg (fun n => n.testBit (dy * stride + dx)) hzero
    rw [Nat.testBit_and, Nat.zero_testBit, hf, Bool.and_true] at hbit
    have he := henc.1 dx dy hdx hdy
    rw [hbit] at he
    exact he

private theorem swarIterSafeMaskPow_sound {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask) :
    ∀ (k : Nat) (b b' : Nat) (G : Grid),
      EncodesBox stride H x0 y0 G b →
      swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b = some b' →
      EncodesBox stride H x0 y0 (evolve G (2 ^ k)) b' ∧
      (∀ t < 2 ^ k, ∀ dx dy : Nat, dx < stride → dy < H →
        forbidMask.testBit (dy * stride + dx) = true →
        evolve G t (x0 + (dx : Int), y0 + (dy : Int)) = false)
  | 0, b, b', G, henc, h => by
    unfold swarIterSafeMaskPow at h
    have hs1 := swarStepSafeMask_sound hs hH hvm henc h
    refine ⟨hs1.1, ?_⟩
    intro t ht dx dy hdx hdy hf
    have ht0 : t = 0 := by omega
    subst ht0
    exact hs1.2 dx dy hdx hdy hf
  | k + 1, b, b', G, henc, h => by
    unfold swarIterSafeMaskPow at h
    cases h1 : swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b with
    | none => rw [h1] at h; cases h
    | some b1 =>
      rw [h1] at h
      have ih1 := swarIterSafeMaskPow_sound hs hH hvm k b b1 G henc h1
      have ih2 := swarIterSafeMaskPow_sound hs hH hvm k b1 b' (evolve G (2 ^ k)) ih1.1 h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      refine ⟨?_, ?_⟩
      · rw [hpow, evolve_add_gb2]; exact ih2.1
      · intro t ht dx dy hdx hdy hf
        by_cases hlt : t < 2 ^ k
        · exact ih1.2 t hlt dx dy hdx hdy hf
        · have ht_eq : t = 2 ^ k + (t - 2 ^ k) := by omega
          rw [ht_eq, evolve_add_gb2]
          exact ih2.2 (t - 2 ^ k) (by omega) dx dy hdx hdy hf

private theorem swarIterSafeMaskBinGo_sound {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask) :
    ∀ (fuel k rem cur b' : Nat) (G : Grid),
      EncodesBox stride H x0 y0 G cur →
      swarIterSafeMaskBinGo stride activeMask innerBorderMask forbidMask fuel k rem cur = some b' →
      EncodesBox stride H x0 y0 (evolve G (rem * 2 ^ k)) b' ∧
      (∀ t < rem * 2 ^ k, ∀ dx dy : Nat, dx < stride → dy < H →
        forbidMask.testBit (dy * stride + dx) = true →
        evolve G t (x0 + (dx : Int), y0 + (dy : Int)) = false)
  | 0, k, rem, cur, b', G, henc, h => by
    unfold swarIterSafeMaskBinGo at h
    split at h
    · rename_i hrem
      have hr0 : rem = 0 := by simpa using hrem
      subst hr0
      injection h with h'; subst h'
      exact ⟨by simpa [evolve] using henc, fun t ht => by omega⟩
    · cases h
  | fuel + 1, k, rem, cur, b', G, henc, h => by
    unfold swarIterSafeMaskBinGo at h
    split at h
    · rename_i hrem
      have hr0 : rem = 0 := by simpa using hrem
      subst hr0
      injection h with h'; subst h'
      exact ⟨by simpa [evolve] using henc, fun t ht => by omega⟩
    · split at h
      · rename_i _ hodd
        have hmod : rem % 2 = 1 := by simpa using hodd
        cases h1 : swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k cur with
        | none => rw [h1] at h; cases h
        | some cur1 =>
          rw [h1] at h
          have ih1 := swarIterSafeMaskPow_sound hs hH hvm k cur cur1 G henc h1
          have ih2 := swarIterSafeMaskBinGo_sound hs hH hvm fuel (k + 1) (rem / 2) cur1 b'
            (evolve G (2 ^ k)) ih1.1 h
          have hrem_eq : rem * 2 ^ k = 2 ^ k + (rem / 2) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]
            have : rem = 1 + 2 * (rem / 2) := by omega
            calc rem * 2 ^ k = (1 + 2 * (rem / 2)) * 2 ^ k := by rw [← this]
              _ = 2 ^ k + (rem / 2) * (2 ^ k * 2) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 ((rem / 2) * 2 ^ k), Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
          refine ⟨?_, ?_⟩
          · rw [hrem_eq, evolve_add_gb2]; exact ih2.1
          · intro t ht dx dy hdx hdy hf
            by_cases hlt : t < 2 ^ k
            · exact ih1.2 t hlt dx dy hdx hdy hf
            · have ht_eq : t = 2 ^ k + (t - 2 ^ k) := by omega
              rw [ht_eq, evolve_add_gb2]
              exact ih2.2 (t - 2 ^ k) (by omega) dx dy hdx hdy hf
      · rename_i _ heven
        have hmod : rem % 2 = 0 := by
          have : ¬ (rem % 2 = 1) := by simpa using heven
          omega
        have ih2 := swarIterSafeMaskBinGo_sound hs hH hvm fuel (k + 1) (rem / 2) cur b' G henc h
        have hrem_eq : rem * 2 ^ k = (rem / 2) * 2 ^ (k + 1) := by
          rw [Nat.pow_succ]
          have : rem = 2 * (rem / 2) := by omega
          calc rem * 2 ^ k = (2 * (rem / 2)) * 2 ^ k := by rw [← this]
            _ = (rem / 2) * (2 ^ k * 2) := by
              rw [Nat.mul_comm 2 (rem / 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
        rw [hrem_eq]
        exact ih2

/-- **二进制燃料分箱 SWAR 可靠性主定理**（同时返回每一步的 `EncodesBox` 保证）。 -/
theorem swarIterSafeMaskBin_sound {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int} {T b b' : Nat} {G : Grid}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask)
    (henc : EncodesBox stride H x0 y0 G b)
    (h : swarIterSafeMaskBin stride activeMask innerBorderMask forbidMask T b = some b') :
    EncodesBox stride H x0 y0 (evolve G T) b' ∧
    (∀ t < T, ∀ dx dy : Nat, dx < stride → dy < H →
      forbidMask.testBit (dy * stride + dx) = true →
      evolve G t (x0 + (dx : Int), y0 + (dy : Int)) = false) := by
  have hgo := swarIterSafeMaskBinGo_sound hs hH hvm 14 0 T b b' G henc h
  simpa using hgo

/-- 从单步禁止掩码推得每一步均留驻在盒内且避开 `forbidMask`（用于分箱支承界）。 -/
private theorem swarIterSafeMaskPow_enc_all {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask) :
    ∀ (k : Nat) (b b' : Nat) (G : Grid),
      EncodesBox stride H x0 y0 G b →
      swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b = some b' →
      ∀ t < 2 ^ k, ∃ bt : Nat, EncodesBox stride H x0 y0 (evolve G t) bt
  | 0, b, _, G, henc, _, t, ht => by
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨b, henc⟩
  | k + 1, b, b', G, henc, h, t, ht => by
    unfold swarIterSafeMaskPow at h
    cases h1 : swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k b with
    | none => rw [h1] at h; cases h
    | some b1 =>
      rw [h1] at h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hlt : t < 2 ^ k
      · exact swarIterSafeMaskPow_enc_all hs hH hvm k b b1 G henc h1 t hlt
      · have ih1 := swarIterSafeMaskPow_sound hs hH hvm k b b1 G henc h1
        have ht_eq : t = 2 ^ k + (t - 2 ^ k) := by omega
        rw [ht_eq, evolve_add_gb2]
        exact swarIterSafeMaskPow_enc_all hs hH hvm k b1 b' (evolve G (2 ^ k)) ih1.1 h (t - 2 ^ k) (by omega)

private theorem swarIterSafeMaskBinGo_enc_all {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask) :
    ∀ (fuel k rem cur b' : Nat) (G : Grid),
      EncodesBox stride H x0 y0 G cur →
      swarIterSafeMaskBinGo stride activeMask innerBorderMask forbidMask fuel k rem cur = some b' →
      ∀ t < rem * 2 ^ k, ∃ bt : Nat, EncodesBox stride H x0 y0 (evolve G t) bt
  | 0, k, rem, cur, b', G, _, h, t, ht => by
    unfold swarIterSafeMaskBinGo at h
    split at h
    · rename_i hrem; have hr0 : rem = 0 := by simpa using hrem
      subst hr0; omega
    · cases h
  | fuel + 1, k, rem, cur, b', G, henc, h, t, ht => by
    unfold swarIterSafeMaskBinGo at h
    split at h
    · rename_i hrem; have hr0 : rem = 0 := by simpa using hrem
      subst hr0; omega
    · split at h
      · rename_i _ hodd
        have hmod : rem % 2 = 1 := by simpa using hodd
        cases h1 : swarIterSafeMaskPow stride activeMask innerBorderMask forbidMask k cur with
        | none => rw [h1] at h; cases h
        | some cur1 =>
          rw [h1] at h
          have hrem_eq : rem * 2 ^ k = 2 ^ k + (rem / 2) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; have : rem = 1 + 2 * (rem / 2) := by omega
            calc rem * 2 ^ k = (1 + 2 * (rem / 2)) * 2 ^ k := by rw [← this]
              _ = 2 ^ k + (rem / 2) * (2 ^ k * 2) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 ((rem / 2) * 2 ^ k), Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
          by_cases hlt : t < 2 ^ k
          · exact swarIterSafeMaskPow_enc_all hs hH hvm k cur cur1 G henc h1 t hlt
          · have ih1 := swarIterSafeMaskPow_sound hs hH hvm k cur cur1 G henc h1
            have ht_eq : t = 2 ^ k + (t - 2 ^ k) := by omega
            rw [ht_eq, evolve_add_gb2]
            exact swarIterSafeMaskBinGo_enc_all hs hH hvm fuel (k + 1) (rem / 2) cur1 b'
              (evolve G (2 ^ k)) ih1.1 h (t - 2 ^ k) (by omega)
      · rename_i _ heven
        have hmod : rem % 2 = 0 := by
          have : ¬ (rem % 2 = 1) := by simpa using heven
          omega
        have hrem_eq : rem * 2 ^ k = (rem / 2) * 2 ^ (k + 1) := by
          rw [Nat.pow_succ]; have : rem = 2 * (rem / 2) := by omega
          calc rem * 2 ^ k = (2 * (rem / 2)) * 2 ^ k := by rw [← this]
            _ = (rem / 2) * (2 ^ k * 2) := by
              rw [Nat.mul_comm 2 (rem / 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
        rw [hrem_eq] at ht
        exact swarIterSafeMaskBinGo_enc_all hs hH hvm fuel (k + 1) (rem / 2) cur b' G henc h t ht

theorem swarIterSafeMaskBin_no_forbid {stride H activeMask innerBorderMask forbidMask : Nat}
    {x0 y0 : Int} {T b b' : Nat} {G : Grid}
    (hs : stride ≥ 5) (hH : H ≥ 5)
    (hvm : ValidSwarMasks stride H activeMask innerBorderMask)
    (henc : EncodesBox stride H x0 y0 G b)
    (h : swarIterSafeMaskBin stride activeMask innerBorderMask forbidMask T b = some b') :
    ∀ t < T, ∀ p : Coord, evolve G t p = true →
      x0 ≤ p.1 ∧ p.1 < x0 + (stride : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (H : Int) ∧
      forbidMask.testBit ((p.2 - y0).toNat * stride + (p.1 - x0).toNat) = false := by
  have hsnd := swarIterSafeMaskBin_sound hs hH hvm henc h
  have hall := swarIterSafeMaskBinGo_enc_all hs hH hvm 14 0 T b b' G henc h
  intro t ht p hp
  rcases hall t (by simpa using ht) with ⟨bt, hbt⟩
  have hin : x0 ≤ p.1 ∧ p.1 < x0 + (stride : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (H : Int) := by
    by_cases h : x0 ≤ p.1 ∧ p.1 < x0 + (stride : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (H : Int)
    · exact h
    · have := hbt.2 p (by omega); rw [this] at hp; cases hp
  refine ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2, ?_⟩
  cases hf : forbidMask.testBit ((p.2 - y0).toNat * stride + (p.1 - x0).toNat) with
  | false => rfl
  | true =>
    have h0 := hsnd.2 t ht (p.1 - x0).toNat (p.2 - y0).toNat (by omega) (by omega) hf
    have hpeq : (x0 + ((p.1 - x0).toNat : Int), y0 + ((p.2 - y0).toNat : Int)) = p := by
      rcases p with ⟨px, py⟩; apply Prod.ext <;> omega
    rw [hpeq] at h0; rw [h0] at hp; cases hp

/-- **位板精确剥离引理**：若 `bSub ⊆ b`（即 `b &&& bSub = bSub`），
    则 `b ^^^ bSub` 精确编码 `rem := fun p => G p && !(sub p)` 且 `G = rem || sub`！ -/
theorem encodesBox_peel {stride H : Nat} {x0 y0 : Int} {G sub : Grid} {b bSub : Nat}
    (hG : EncodesBox stride H x0 y0 G b)
    (hSub : EncodesBox stride H x0 y0 sub bSub)
    (hInc : (b &&& bSub) = bSub) :
    let rem : Grid := fun p => G p && !(sub p)
    EncodesBox stride H x0 y0 rem (b ^^^ bSub) ∧
    (G = fun p => rem p || sub p) := by
  dsimp only
  have hSubImpG : ∀ p : Coord, sub p = true → G p = true := by
    intro ⟨x, y⟩ hs
    by_cases hin : x0 ≤ x ∧ x < x0 + (stride : Int) ∧ y0 ≤ y ∧ y < y0 + (H : Int)
    · let dx : Nat := (x - x0).toNat
      let dy : Nat := (y - y0).toNat
      have hdx : dx < stride := by omega
      have hdy : dy < H := by omega
      have hx : x0 + (dx : Int) = x := by omega
      have hy : y0 + (dy : Int) = y := by omega
      have hbsub : bSub.testBit (dy * stride + dx) = true := by
        rw [← hSub.1 dx dy hdx hdy, hx, hy]; exact hs
      have hband := congrArg (fun n => n.testBit (dy * stride + dx)) hInc
      rw [Nat.testBit_and, hbsub, Bool.and_true] at hband
      rw [← hx, ← hy, hG.1 dx dy hdx hdy, hband]
    · have := hSub.2 (x, y) (by omega)
      rw [this] at hs; cases hs
  constructor
  · constructor
    · intro dx dy hdx hdy
      dsimp only
      rw [hG.1 dx dy hdx hdy, hSub.1 dx dy hdx hdy, Nat.testBit_xor]
      have hband := congrArg (fun n => n.testBit (dy * stride + dx)) hInc
      rw [Nat.testBit_and] at hband
      cases hb : b.testBit (dy * stride + dx) <;> cases hs : bSub.testBit (dy * stride + dx) <;>
        simp_all
    · intro p hout
      dsimp only
      rw [hG.2 p hout, Bool.false_and]
  · funext p
    cases hs : sub p with
    | false => simp
    | true => simp [hSubImpG p hs]

/-! ## 三、通用解析半平面禁止掩码（`mkLtXMask`, `mkGtXMask`, `mkLtYMask`） -/

private def mkRowsMaskGB (stride : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, rowMask => rowMask ||| (mkRowsMaskGB stride h rowMask <<< stride)

private theorem testBit_mkRowsMaskGB (stride H rowMask : Nat) (hstr : stride ≥ 1)
    (hrow : ∀ k, k ≥ stride → rowMask.testBit k = false) (k : Nat) :
    (mkRowsMaskGB stride H rowMask).testBit k =
      (decide (k / stride < H) && rowMask.testBit (k % stride)) := by
  induction H generalizing k with
  | zero => simp [mkRowsMaskGB]
  | succ h ih =>
    unfold mkRowsMaskGB
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt : k < stride
    · have hdiv : k / stride = 0 := Nat.div_eq_of_lt hlt
      have hmod : k % stride = k := Nat.mod_eq_of_lt hlt
      have hnge : ¬ (stride ≤ k) := by omega
      simp [hdiv, hmod, hnge]
    · have hge : stride ≤ k := by omega
      have hrm : rowMask.testBit k = false := hrow k hge
      rw [hrm, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (k - stride)]
      have hpos : 0 < stride := by omega
      have hdiv : (k - stride) / stride = k / stride - 1 := by
        have h1 : k = (k - stride) + stride := by omega
        conv => rhs; rw [h1]
        rw [Nat.add_div_right _ hpos]; exact (Nat.add_sub_cancel ((k - stride) / stride) 1).symm
      have hmod : (k - stride) % stride = k % stride := by
        have h1 : k = (k - stride) + stride := by omega
        conv => rhs; rw [h1]
        rw [Nat.add_mod_right]
      have hlt_iff : decide (k / stride - 1 < h) = decide (k / stride < h + 1) := by
        have hge1 : 1 ≤ k / stride := by
          have := Nat.div_le_div_right (c := stride) hge
          rw [Nat.div_self hpos] at this; exact this
        apply decide_eq_decide.mpr; omega
      rw [hdiv, hmod, hlt_iff]

def mkLtXMask (stride H xCut : Nat) : Nat :=
  mkRowsMaskGB stride H ((1 <<< xCut) - 1)

def mkGtXMask (stride H xCut : Nat) : Nat :=
  mkRowsMaskGB stride H (((1 <<< (stride - (xCut + 1))) - 1) <<< (xCut + 1))

def mkLtYMask (stride yCut : Nat) : Nat :=
  mkRowsMaskGB stride yCut ((1 <<< stride) - 1)

private theorem testBit_two_pow_sub_one_gb (N k : Nat) :
    ((1 <<< N) - 1).testBit k = decide (k < N) := by
  have : 1 <<< N = 2 ^ N := by simp [Nat.shiftLeft_eq]
  rw [this, Nat.testBit_two_pow_sub_one]

private theorem testBit_mkLtXMask {stride H xCut dx dy : Nat}
    (hxCut : xCut ≤ stride) (hdx : dx < stride) (hdy : dy < H) :
    (mkLtXMask stride H xCut).testBit (dy * stride + dx) = decide (dx < xCut) := by
  unfold mkLtXMask
  rw [testBit_mkRowsMaskGB stride H _ (by omega) (fun k hk => by rw [testBit_two_pow_sub_one_gb]; simp; omega)]
  have hmod : (dy * stride + dx) % stride = dx := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
  have hdiv : (dy * stride + dx) / stride = dy := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdx, Nat.add_zero]
  rw [hdiv, hmod, decide_eq_true hdy, Bool.true_and, testBit_two_pow_sub_one_gb]

private theorem testBit_mkGtXMask {stride H xCut dx dy : Nat}
    (hxCut : xCut + 1 ≤ stride) (hdx : dx < stride) (hdy : dy < H) :
    (mkGtXMask stride H xCut).testBit (dy * stride + dx) = decide (xCut < dx) := by
  unfold mkGtXMask
  rw [testBit_mkRowsMaskGB stride H _ (by omega) (fun k hk => by
    rw [Nat.testBit_shiftLeft, testBit_two_pow_sub_one_gb]
    by_cases h1 : xCut + 1 ≤ k <;> simp [h1]; omega)]
  have hmod : (dy * stride + dx) % stride = dx := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
  have hdiv : (dy * stride + dx) / stride = dy := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdx, Nat.add_zero]
  rw [hdiv, hmod, decide_eq_true hdy, Bool.true_and, Nat.testBit_shiftLeft, testBit_two_pow_sub_one_gb]
  by_cases hgt : xCut < dx
  · have h1 : xCut + 1 ≤ dx := by omega
    have h2 : dx - (xCut + 1) < stride - (xCut + 1) := by omega
    simp [hgt, h1, h2]
  · have h1 : ¬ (xCut + 1 ≤ dx) := by omega
    simp [hgt, h1]

private theorem testBit_mkLtYMask {stride yCut dx dy : Nat}
    (hdx : dx < stride) :
    (mkLtYMask stride yCut).testBit (dy * stride + dx) = decide (dy < yCut) := by
  unfold mkLtYMask
  rw [testBit_mkRowsMaskGB stride yCut _ (by omega) (fun k hk => by rw [testBit_two_pow_sub_one_gb]; simp; omega)]
  have hmod : (dy * stride + dx) % stride = dx := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
  have hdiv : (dy * stride + dx) / stride = dy := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdx, Nat.add_zero]
  rw [hdiv, hmod, testBit_two_pow_sub_one_gb, decide_eq_true hdx, Bool.and_true]

/-! ## 四、无限远区错失定理与标准接触逼近归约 -/

/-- **定理 1（无限远区轨道永久无相互作用定理）**。 -/
theorem gliderBlinker_far_miss_all_time (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hmiss : x0 - y0 ≤ -7 ∨ x0 - y0 ≥ 8 ∨ x0 ≥ 4 ∨ y0 ≥ 4) :
    ∀ t : Nat, evolve (gliderBlinkerGrid x0 y0 ph ori) t =
      fun p => evolve (gliderAt x0 y0 ph) t p || evolve (blinkerOri ori) t p := by
  intro T
  exact evolve_union_of_Linf3 (gliderAt x0 y0 ph) (blinkerOri ori) T (by
    intro t _ p q hp hq
    have hg := gliderAt_evolve_support x0 y0 ph t p hp
    have hb := blinkerOri_evolve_support ori t q hq
    dsimp only at hg
    rcases hmiss with h1 | h2 | h3 | h4 <;> omega)

/-- 近区入站逼近至 `(canonSx d, canonSy d, ph = 0, ori')` 的通用归约定理。 -/
theorem gliderBlinker_approach_to_canonical (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hd1 : -6 ≤ x0 - y0) (hd2 : x0 - y0 ≤ 7)
    (hin : x0 ≤ -7 ∨ y0 ≤ -7) :
    ∃ t_pre : Nat,
      (∀ t ≤ t_pre, evolve (gliderBlinkerGrid x0 y0 ph ori) t =
        fun p => evolve (gliderAt x0 y0 ph) t p || evolve (blinkerOri ori) t p) ∧
      evolve (gliderAt x0 y0 ph) t_pre = gliderAt (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0 ∧
      evolve (blinkerOri ori) t_pre = blinkerOri (if ph % 2 == 0 then ori else !ori) ∧
      evolve (gliderBlinkerGrid x0 y0 ph ori) t_pre =
        gliderBlinkerGrid (canonSx (x0 - y0)) (canonSy (x0 - y0)) 0
          (if ph % 2 == 0 then ori else !ori) := by
  let r : Nat := (4 - ph % 4) % 4
  let dq : Int := (((ph % 4 + r) / 4 : Nat) : Int)
  have hdq_bd : dq = 0 ∨ dq = 1 := by dsimp [dq, r]; omega
  let sx := canonSx (x0 - y0)
  let sy := canonSy (x0 - y0)
  have hxy_le : x0 + dq ≤ sx ∧ y0 + dq ≤ sy ∧ sx - (x0 + dq) = sy - (y0 + dq) := by
    dsimp [sx, sy, canonSx, canonSy]
    by_cases hle : x0 - y0 ≤ 0
    · simp only [hle, ↓reduceIte]
      rcases hin with hx | hy <;> rcases hdq_bd with hdq | hdq <;> omega
    · simp only [hle, ↓reduceIte]
      rcases hin with hx | hy <;> rcases hdq_bd with hdq | hdq <;> omega
  let m : Nat := (sx - (x0 + dq)).toNat
  let t_pre : Nat := r + 4 * m
  have ht_par : t_pre % 2 = ph % 2 := by dsimp [t_pre, r]; omega
  have hm_eq : (m : Int) = sx - (x0 + dq) := by dsimp [m]; omega
  have hsep : ∀ t < t_pre, ∀ p q : Coord,
      evolve (gliderAt x0 y0 ph) t p = true → evolve (blinkerOri ori) t q = true →
      p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3 := by
    intro t ht p q hp hq
    have hg := gliderAt_evolve_support x0 y0 ph t p hp
    have hb := blinkerOri_evolve_support ori t q hq
    dsimp only at hg
    have hq_lt : (((ph % 4 + t) / 4 : Nat) : Int) < dq + (m : Int) := by
      have h1 : ph % 4 + t < ph % 4 + r + 4 * m := by dsimp [t_pre] at ht; omega
      have hmod0 : (ph % 4 + r + 4 * m) % 4 = 0 := by dsimp [r]; omega
      have hlt_div : (ph % 4 + t) / 4 < (ph % 4 + r + 4 * m) / 4 := by omega
      have h2 : (ph % 4 + r + 4 * m) / 4 = (ph % 4 + r) / 4 + m := by omega
      dsimp [dq]; omega
    dsimp [sx, sy, canonSx, canonSy] at hm_eq
    by_cases hle : x0 - y0 ≤ 0
    · simp only [hle, ↓reduceIte] at hm_eq; omega
    · simp only [hle, ↓reduceIte] at hm_eq; omega
  have hg_end : evolve (gliderAt x0 y0 ph) t_pre = gliderAt sx sy 0 := by
    rw [gliderAt_evolve]
    have hdiv_end : (((ph % 4 + t_pre) / 4 : Nat) : Int) = dq + (m : Int) := by
      have h2 : (ph % 4 + (r + 4 * m)) / 4 = (ph % 4 + r) / 4 + m := by omega
      dsimp [t_pre, dq]; omega
    have hmod_end : (ph % 4 + t_pre) % 4 = 0 := by dsimp [t_pre, r]; omega
    unfold gliderAt gliderPhase
    rw [hdiv_end, hmod_end]
    have hx_eq : x0 + (dq + (m : Int)) = sx := by omega
    have hy_eq : y0 + (dq + (m : Int)) = sy := by omega
    rw [hx_eq, hy_eq]
  have hb_end : evolve (blinkerOri ori) t_pre = blinkerOri (if ph % 2 == 0 then ori else !ori) := by
    rw [blinkerOri_evolve, ht_par]
  refine ⟨t_pre, ?_, hg_end, hb_end, ?_⟩
  · intro t ht
    exact evolve_union_of_Linf3 (gliderAt x0 y0 ph) (blinkerOri ori) t
      (fun t' ht' => hsep t' (by omega))
  · have hev := evolve_union_of_Linf3 (gliderAt x0 y0 ph) (blinkerOri ori) t_pre hsep
    unfold gliderBlinkerGrid; rw [hev, hg_end, hb_end]

/-! ## 五、两条擦边轨道 `d = -6, 7` 的全时间无相互作用定理（`24×24` SWAR） -/

private def gblAct24 : Nat := mkActiveMask 24 24
private def gblBrd24 : Nat := mkInnerBorderMask 24 24

private def gblInitCoords (sx sy : Int) : List Coord :=
  glider5Coords.map (fun p => (p.1 + sx, p.2 + sy)) ++ blinkerHCoords

private theorem gridOfCoords_gblInit (sx sy : Int) :
    gridOfCoords (gblInitCoords sx sy) = gliderBlinkerGrid sx sy 0 false := by
  funext ⟨x, y⟩
  unfold gridOfCoords gblInitCoords gliderBlinkerGrid gliderAt gliderPhase translate coordAdd
    blinkerOri blinkerHGrid evolve glider5Grid
  simp only [List.mem_append, List.mem_map, Bool.decide_or]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    have h1 : x + -sx = a := by have := congrArg Prod.fst heq; dsimp only at this; omega
    have h2 : y + -sy = b := by have := congrArg Prod.snd heq; dsimp only at this; omega
    rw [h1, h2]; exact hmem
  · intro hmem
    refine ⟨(x + -sx, y + -sy), hmem, Prod.ext (by omega) (by omega)⟩

private def checkGrazingLoopGB (bBH bBV : Nat) : Bool → Nat → Nat → Nat → Option Nat
  | ori, 0, bComb, bGlid =>
    let bB := if ori then bBV else bBH
    if bComb == (bGlid ||| bB) then some bComb else none
  | ori, n + 1, bComb, bGlid =>
    let bB := if ori then bBV else bBH
    if bComb == (bGlid ||| bB) then
      match swarStepSafe 24 gblAct24 gblBrd24 bComb,
            swarStepSafe 24 gblAct24 gblBrd24 bGlid with
      | some bComb', some bGlid' => checkGrazingLoopGB bBH bBV (!ori) n bComb' bGlid'
      | _, _ => none
    else none

private theorem checkGrazingLoopGB_sound (x0 y0 : Int) (bBH bBV : Nat)
    (hBH : EncodesBox 24 24 x0 y0 blinkerHGrid bBH)
    (hBV : EncodesBox 24 24 x0 y0 blinkerVGrid bBV) :
    ∀ (ori : Bool) (n : Nat) (bComb bGlid bEnd : Nat) (GComb GGlid : Grid),
      EncodesBox 24 24 x0 y0 GComb bComb →
      EncodesBox 24 24 x0 y0 GGlid bGlid →
      checkGrazingLoopGB bBH bBV ori n bComb bGlid = some bEnd →
      ∀ t ≤ n, evolve GComb t = fun p => evolve GGlid t p || evolve (blinkerOri ori) t p
  | ori, 0, bComb, bGlid, bEnd, GComb, GGlid, hC, hG, h, t, ht => by
    have ht0 : t = 0 := by omega
    subst ht0
    unfold checkGrazingLoopGB at h
    dsimp only at h
    by_cases heq : bComb = (bGlid ||| (if ori then bBV else bBH))
    · have hB : EncodesBox 24 24 x0 y0 (blinkerOri ori) (if ori then bBV else bBH) := by
        cases ori <;> assumption
      have hU : EncodesBox 24 24 x0 y0 (fun p => GGlid p || blinkerOri ori p)
          (bGlid ||| (if ori then bBV else bBH)) := by
        constructor
        · intro dx dy hdx hdy; dsimp only
          rw [hG.1 dx dy hdx hdy, hB.1 dx dy hdx hdy, Nat.testBit_or]
        · intro p hout; dsimp only
          rw [hG.2 p hout, hB.2 p hout]; rfl
      rw [heq] at hC
      exact encodesBox_eq_grid_any hC hU
    · have hbf : (bComb == (bGlid ||| (if ori then bBV else bBH))) = false := beq_false_of_ne heq
      rw [hbf] at h; cases h
  | ori, n + 1, bComb, bGlid, bEnd, GComb, GGlid, hC, hG, h, t, ht => by
    unfold checkGrazingLoopGB at h
    dsimp only at h
    by_cases heq : bComb = (bGlid ||| (if ori then bBV else bBH))
    · have hbt : (bComb == (bGlid ||| (if ori then bBV else bBH))) = true := beq_iff_eq.mpr heq
      simp only [hbt, ↓reduceIte] at h
      cases hstC : swarStepSafe 24 gblAct24 gblBrd24 bComb with
      | none => rw [hstC] at h; cases h
      | some bC' =>
        cases hstG : swarStepSafe 24 gblAct24 gblBrd24 bGlid with
        | none => rw [hstC, hstG] at h; cases h
        | some bG' =>
          rw [hstC, hstG] at h
          cases t with
          | zero =>
            have hB : EncodesBox 24 24 x0 y0 (blinkerOri ori) (if ori then bBV else bBH) := by
              cases ori <;> assumption
            have hU : EncodesBox 24 24 x0 y0 (fun p => GGlid p || blinkerOri ori p)
                (bGlid ||| (if ori then bBV else bBH)) := by
              constructor
              · intro dx dy hdx hdy; dsimp only
                rw [hG.1 dx dy hdx hdy, hB.1 dx dy hdx hdy, Nat.testBit_or]
              · intro p hout; dsimp only
                rw [hG.2 p hout, hB.2 p hout]; rfl
            rw [heq] at hC
            exact encodesBox_eq_grid_any hC hU
          | succ t' =>
            have hvm := validSwarMasks_mk 24 24 (by omega) (by omega)
            have hC' := swarStepSafe_sound (by omega) (by omega) hvm hC hstC
            have hG' := swarStepSafe_sound (by omega) (by omega) hvm hG hstG
            have ih := checkGrazingLoopGB_sound x0 y0 bBH bBV hBH hBV (!ori) n bC' bG' bEnd
              (step GComb) (step GGlid) hC' hG' h t' (by omega)
            have h1 : evolve GComb (t' + 1) = evolve (step GComb) t' := by
              rw [show t' + 1 = 1 + t' by omega, evolve_add_gb2]; rfl
            have h2 : evolve GGlid (t' + 1) = evolve (step GGlid) t' := by
              rw [show t' + 1 = 1 + t' by omega, evolve_add_gb2]; rfl
            have h3 : evolve (blinkerOri ori) (t' + 1) = evolve (blinkerOri (!ori)) t' := by
              rw [show t' + 1 = 1 + t' by omega, evolve_add_gb2]
              change evolve (step (blinkerOri ori)) t' = _
              rw [blinkerOri_step]
            rw [h1, h2, h3]; exact ih
    · have hbf : (bComb == (bGlid ||| (if ori then bBV else bBH))) = false := beq_false_of_ne heq
      rw [hbf] at h; cases h

private def bBH24 : Nat := packBoxCoords 24 (-10) (-10) blinkerHCoords
private def bBV24 : Nat := packBoxCoords 24 (-10) (-10) blinkerVCoords

private theorem grazing_dm6_H_ok :
    (checkGrazingLoopGB bBH24 bBV24 false 16
      (packBoxCoords 24 (-10) (-10) (gblInitCoords (-6) 0))
      (packBoxCoords 24 (-10) (-10) (glider5Coords.map (fun p => (p.1 + (-6), p.2 + 0))))).isSome = true := rfl

private theorem grazing_dp7_H_ok :
    (checkGrazingLoopGB bBH24 bBV24 false 16
      (packBoxCoords 24 (-10) (-10) (gblInitCoords 1 (-6)))
      (packBoxCoords 24 (-10) (-10) (glider5Coords.map (fun p => (p.1 + 1, p.2 + (-6)))))).isSome = true := rfl

private theorem canonical_grazing_H_miss (d : Int) (hd : d = -6 ∨ d = 7) :
    ∀ t : Nat, evolve (gliderBlinkerGrid (canonSx d) (canonSy d) 0 false) t =
      fun p => evolve (gliderAt (canonSx d) (canonSy d) 0) t p || evolve blinkerHGrid t p := by
  have hBH := encodesBox_packBoxCoords 24 24 (-10) (-10) (by omega) blinkerHCoords (by decide)
  have hBV := encodesBox_packBoxCoords 24 24 (-10) (-10) (by omega) blinkerVCoords (by decide)
  have hencG : ∀ sx sy : Int,
      (∀ p ∈ glider5Coords.map (fun p => (p.1 + sx, p.2 + sy)),
        (-10 : Int) + 2 ≤ p.1 ∧ p.1 < (-10 : Int) + 24 - 2 ∧
        (-10 : Int) + 2 ≤ p.2 ∧ p.2 < (-10 : Int) + 24 - 2) →
      EncodesBox 24 24 (-10) (-10) (gliderAt sx sy 0)
        (packBoxCoords 24 (-10) (-10) (glider5Coords.map (fun p => (p.1 + sx, p.2 + sy)))) := by
    intro sx sy hin
    have hge : gridOfCoords (glider5Coords.map (fun p => (p.1 + sx, p.2 + sy))) = gliderAt sx sy 0 := by
      funext ⟨x, y⟩
      unfold gridOfCoords gliderAt gliderPhase translate coordAdd evolve glider5Grid
      simp only [List.mem_map]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨⟨a, b⟩, hmem, heq⟩
        have h1 : x + -sx = a := by have := congrArg Prod.fst heq; dsimp only at this; omega
        have h2 : y + -sy = b := by have := congrArg Prod.snd heq; dsimp only at this; omega
        rw [h1, h2]; exact hmem
      · intro hmem; refine ⟨(x + -sx, y + -sy), hmem, Prod.ext (by omega) (by omega)⟩
    rw [← hge]
    exact encodesBox_packBoxCoords 24 24 (-10) (-10) (by omega) _ hin
  have hencC : ∀ sx sy : Int,
      (∀ p ∈ gblInitCoords sx sy,
        (-10 : Int) + 2 ≤ p.1 ∧ p.1 < (-10 : Int) + 24 - 2 ∧
        (-10 : Int) + 2 ≤ p.2 ∧ p.2 < (-10 : Int) + 24 - 2) →
      EncodesBox 24 24 (-10) (-10) (gliderBlinkerGrid sx sy 0 false)
        (packBoxCoords 24 (-10) (-10) (gblInitCoords sx sy)) := by
    intro sx sy hin
    rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoords 24 24 (-10) (-10) (by omega) _ hin
  have hfinish : ∀ sx sy : Int, (sx + 4 ≥ 4 ∨ sy + 4 ≥ 4) →
      (∀ t ≤ 16, evolve (gliderBlinkerGrid sx sy 0 false) t =
        fun p => evolve (gliderAt sx sy 0) t p || evolve blinkerHGrid t p) →
      ∀ t : Nat, evolve (gliderBlinkerGrid sx sy 0 false) t =
        fun p => evolve (gliderAt sx sy 0) t p || evolve blinkerHGrid t p := by
    intro sx sy hclear h16 t
    by_cases hle : t ≤ 16
    · exact h16 t hle
    · have ht_eq : t = 16 + (t - 16) := by omega
      rw [ht_eq, evolve_add_gb2, h16 16 (by omega)]
      have hg16 : evolve (gliderAt sx sy 0) 16 = gliderAt (sx + 4) (sy + 4) 0 := by
        rw [gliderAt_evolve]; rfl
      have hb16 : evolve blinkerHGrid 16 = blinkerHGrid := by
        simpa [blinkerOri] using blinkerOri_evolve false 16
      have hcomb : (fun p => evolve (gliderAt sx sy 0) 16 p || evolve blinkerHGrid 16 p) =
          gliderBlinkerGrid (sx + 4) (sy + 4) 0 false := by
        funext p; rw [hg16, hb16]; rfl
      rw [hcomb, gliderBlinker_far_miss_all_time (sx + 4) (sy + 4) 0 false (by omega) (t - 16)]
      funext p
      have h1 : evolve (gliderAt (sx + 4) (sy + 4) 0) (t - 16) = evolve (gliderAt sx sy 0) (16 + (t - 16)) := by
        rw [← hg16, ← evolve_add_gb2]
      have h2 : evolve (blinkerOri false) (t - 16) = evolve blinkerHGrid (16 + (t - 16)) := by
        change evolve blinkerHGrid (t - 16) = evolve blinkerHGrid (16 + (t - 16))
        rw [evolve_add_gb2, hb16]
      rw [h1, h2]
  rcases hd with rfl | rfl
  · rcases Option.isSome_iff_exists.mp grazing_dm6_H_ok with ⟨bEnd, hbEnd⟩
    exact hfinish (-6) 0 (by omega)
      (checkGrazingLoopGB_sound (-10) (-10) bBH24 bBV24 hBH hBV false 16 _ _ bEnd _ _
        (hencC (-6) 0 (by decide)) (hencG (-6) 0 (by decide)) hbEnd)
  · rcases Option.isSome_iff_exists.mp grazing_dp7_H_ok with ⟨bEnd, hbEnd⟩
    exact hfinish 1 (-6) (by omega)
      (checkGrazingLoopGB_sound (-10) (-10) bBH24 bBV24 hBH hBV false 16 _ _ bEnd _ _
        (hencC 1 (-6) (by decide)) (hencG 1 (-6) (by decide)) hbEnd)

private theorem grazing_miss_H_parity (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hd : x0 - y0 = -6 ∨ x0 - y0 = 7) (hin : x0 ≤ -7 ∨ y0 ≤ -7)
    (hH : (if ph % 2 == 0 then ori else !ori) = false) :
    ∀ t : Nat, evolve (gliderBlinkerGrid x0 y0 ph ori) t =
      fun p => evolve (gliderAt x0 y0 ph) t p || evolve (blinkerOri ori) t p := by
  rcases gliderBlinker_approach_to_canonical x0 y0 ph ori (by omega) (by omega) (by omega) with
    ⟨t_pre, hpre, hg_end, hb_end, hend⟩
  rw [hH] at hb_end hend
  have hpost := canonical_grazing_H_miss (x0 - y0) hd
  intro t
  by_cases hle : t ≤ t_pre
  · exact hpre t hle
  · have ht_eq : t = t_pre + (t - t_pre) := by omega
    rw [ht_eq, evolve_add_gb2, hend, hpost (t - t_pre)]
    funext p
    rw [← hg_end, ← show evolve (blinkerOri ori) t_pre = blinkerHGrid from hb_end,
        ← evolve_add_gb2, ← evolve_add_gb2]

/-- **定理 2（擦边轨道 `d = -6, 7` 对任意相位与任意闪烁器朝向的全时间无相互作用定理）**。 -/
theorem gliderBlinker_grazing_miss_all_time (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hd : x0 - y0 = -6 ∨ x0 - y0 = 7) (hin : x0 ≤ -8 ∨ y0 ≤ -8) :
    ∀ t : Nat, evolve (gliderBlinkerGrid x0 y0 ph ori) t =
      fun p => evolve (gliderAt x0 y0 ph) t p || evolve (blinkerOri ori) t p := by
  by_cases hH : (if ph % 2 == 0 then ori else !ori) = false
  · exact grazing_miss_H_parity x0 y0 ph ori hd (by omega) hH
  · let dq : Int := (((ph % 4 + 2) / 4 : Nat) : Int)
    have hdq : dq = 0 ∨ dq = 1 := by dsimp [dq]; omega
    let x0' : Int := y0 + dq
    let y0' : Int := x0 - 1 + dq
    let ph' : Nat := ph % 4 + 2
    let ori' : Bool := !ori
    have hd' : x0' - y0' = -6 ∨ x0' - y0' = 7 := by dsimp [x0', y0']; omega
    have hin' : x0' ≤ -7 ∨ y0' ≤ -7 := by
      dsimp [x0', y0']; rcases hin with hx | hy <;> rcases hdq with h | h <;> omega
    have hH' : (if ph' % 2 == 0 then ori' else !ori') = false := by
      have hpar : ph' % 2 = ph % 2 := by dsimp [ph']; omega
      dsimp [ori']; rw [hpar]
      cases ori <;> (by_cases hp : ph % 2 = 0 <;> simp_all)
    have hdual := grazing_miss_H_parity x0' y0' ph' ori' hd' hin' hH'
    intro t; funext p
    have hp_inv : sym8Apply .flipDiag (sym8Apply .flipDiag p) = p :=
      sym8Apply_inv_left .flipDiag p
    have h1 := congrFun (hdual t) (sym8Apply .flipDiag p)
    have hG_eq : gliderBlinkerGrid x0' y0' ph' ori' =
        fun q => gliderBlinkerGrid x0 y0 ph ori (sym8Apply .flipDiag q) :=
      (gliderBlinker_flipDiag_duality x0 y0 ph ori).symm
    have hA_eq : gliderAt x0' y0' ph' =
        fun q => gliderAt x0 y0 ph (sym8Apply .flipDiag q) :=
      (gliderAt_flipDiag x0 y0 ph).symm
    have hB_eq : blinkerOri ori' =
        fun q => blinkerOri ori (sym8Apply .flipDiag q) := by
      funext q; exact (blinkerOri_flipDiag ori q).symm
    rw [hG_eq, hA_eq, hB_eq, evolve_sym8, evolve_sym8, evolve_sym8, hp_inv] at h1
    exact h1

/-! ## 六、10 条零滑翔机撞击轨道（含 3 条彻底湮灭轨道 `d ∈ {-2,-1,0}`） -/

private def gblAct54 : Nat := mkActiveMask 54 54
private def gblBrd54 : Nat := mkInnerBorderMask 54 54

private theorem gbl_hit_dm5_ok : checkSettleP2 24 gblAct24 gblBrd24 18 (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-1))) false = true := rfl
private theorem gbl_hit_dm4_ok : checkSettleP2 24 gblAct24 gblBrd24 8  (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-2))) false = true := rfl
private theorem gbl_hit_dm3_ok : checkSettleP2 24 gblAct24 gblBrd24 9  (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-3))) false = true := rfl
private theorem gbl_hit_dm2_ok : checkSettleP2 24 gblAct24 gblBrd24 10 (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-4))) true  = true := rfl
private theorem gbl_hit_dm1_ok : checkSettleP2 24 gblAct24 gblBrd24 14 (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-5))) true  = true := rfl
private theorem gbl_hit_d0_ok  : checkSettleP2 24 gblAct24 gblBrd24 26 (packBoxCoords 24 (-12) (-12) (gblInitCoords (-6) (-6))) true  = true := rfl
private theorem gbl_hit_dp2_ok : checkSettleP2 24 gblAct24 gblBrd24 11 (packBoxCoords 24 (-12) (-12) (gblInitCoords (-4) (-6))) false = true := rfl
private theorem gbl_hit_dp4_ok : checkSettleP2 24 gblAct24 gblBrd24 8  (packBoxCoords 24 (-12) (-12) (gblInitCoords (-2) (-6))) false = true := rfl
private theorem gbl_hit_dp5_ok : checkSettleP2 54 gblAct54 gblBrd54 182 (packBoxCoords 54 (-27) (-27) (gblInitCoords (-1) (-6))) false = true := rfl
private theorem gbl_hit_dp6_ok : checkSettleP2 24 gblAct24 gblBrd24 7  (packBoxCoords 24 (-12) (-12) (gblInitCoords 0 (-6))) false = true := rfl

/-! ## 七、轨道 `d = 3`（精确 2 只逃逸滑翔机）与轨道 `d = 1`（精确 5 只逃逸滑翔机）的逐段剥离证明 -/

/-- `L_∞ ≥ 3` 隔离辅助谓词。 -/
def LinfSep3 (A B : Grid) : Prop :=
  ∀ p q : Coord, A p = true → B q = true →
    p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3

/-- 有限只逃逸滑翔机的并集格局。 -/
def unionGrids : List Grid → Grid
  | [] => fun _ => false
  | g :: gs => fun p => g p || unionGrids gs p

/-- 最终态精确分解结构：一个周期-2 有界核心 `rem` 加上 `k` 只（`gliders.length = k`）
    彼此及与核心在一切未来时刻 `s : ℕ` 均严格满足 `L_∞ ≥ 3` 的独立 `D₄`-对称逃逸滑翔机！ -/
structure ExactGliderOutcome (G : Grid) (k : Nat) where
  T : Nat
  R : Int
  rem : Grid
  rem_p2 : evolve rem 2 = rem
  rem_bounded : ∀ t : Nat, ∀ p : Coord, evolve rem t p = true →
    -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R
  gliderSpecs : List (Sym8 × Int × Int × Nat)
  gliders_len : gliderSpecs.length = k
  decomp : ∀ s : Nat,
    evolve G (T + s) =
      fun p => evolve rem s p ||
        unionGrids (gliderSpecs.map (fun sp => evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s)) p
  sep_core : ∀ s : Nat, ∀ sp ∈ gliderSpecs,
    LinfSep3 (evolve rem s) (evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s)
  sep_pair : ∀ s : Nat, ∀ i j : Nat, (hi : i < gliderSpecs.length) → (hj : j < gliderSpecs.length) →
    i ≠ j →
    let spi := gliderSpecs[i]
    let spj := gliderSpecs[j]
    LinfSep3 (evolve (gliderSym spi.1 spi.2.1 spi.2.2.1 spi.2.2.2) s)
             (evolve (gliderSym spj.1 spj.2.1 spj.2.2.1 spj.2.2.2) s)

/-- 将 `ExactGliderOutcome G k` 沿时间平移 `+dt`（即在前方加 `dt` 步入站演化）。 -/
private def outcome_prepend_time {G G' : Grid} {k : Nat} (dt : Nat)
    (heq : evolve G dt = G') (out : ExactGliderOutcome G' k) :
    ExactGliderOutcome G k where
  T := dt + out.T
  R := out.R
  rem := out.rem
  rem_p2 := out.rem_p2
  rem_bounded := out.rem_bounded
  gliderSpecs := out.gliderSpecs
  gliders_len := out.gliders_len
  decomp := fun s => by
    have h1 : dt + out.T + s = dt + (out.T + s) := by omega
    rw [h1, evolve_add_gb2, heq]
    exact out.decomp s
  sep_core := out.sep_core
  sep_pair := out.sep_pair

/-- `sym8Apply` 群乘法：将 `gliderSym s0 x0 y0 ph` 再经 `sym8Apply s` 逆拉回仍为 `gliderSym (sym8Mul ...) x0 y0 ph`！ -/
private def sym8Mul (s1 s2 : Sym8) : Sym8 :=
  match s1, s2 with
  | .id, s => s
  | s, .id => s
  | .rot90, .rot90 => .rot180
  | .rot90, .rot180 => .rot270
  | .rot90, .rot270 => .id
  | .rot90, .flipX => .flipAntiDiag
  | .rot90, .flipY => .flipDiag
  | .rot90, .flipDiag => .flipX
  | .rot90, .flipAntiDiag => .flipY
  | .rot180, .rot90 => .rot270
  | .rot180, .rot180 => .id
  | .rot180, .rot270 => .rot90
  | .rot180, .flipX => .flipY
  | .rot180, .flipY => .flipX
  | .rot180, .flipDiag => .flipAntiDiag
  | .rot180, .flipAntiDiag => .flipDiag
  | .rot270, .rot90 => .id
  | .rot270, .rot180 => .rot90
  | .rot270, .rot270 => .rot180
  | .rot270, .flipX => .flipDiag
  | .rot270, .flipY => .flipAntiDiag
  | .rot270, .flipDiag => .flipY
  | .rot270, .flipAntiDiag => .flipX
  | .flipX, .rot90 => .flipDiag
  | .flipX, .rot180 => .flipY
  | .flipX, .rot270 => .flipAntiDiag
  | .flipX, .flipX => .id
  | .flipX, .flipY => .rot180
  | .flipX, .flipDiag => .rot90
  | .flipX, .flipAntiDiag => .rot270
  | .flipY, .rot90 => .flipAntiDiag
  | .flipY, .rot180 => .flipX
  | .flipY, .rot270 => .flipDiag
  | .flipY, .flipX => .rot180
  | .flipY, .flipY => .id
  | .flipY, .flipDiag => .rot270
  | .flipY, .flipAntiDiag => .rot90
  | .flipDiag, .rot90 => .flipY
  | .flipDiag, .rot180 => .flipAntiDiag
  | .flipDiag, .rot270 => .flipX
  | .flipDiag, .flipX => .rot270
  | .flipDiag, .flipY => .rot90
  | .flipDiag, .flipDiag => .id
  | .flipDiag, .flipAntiDiag => .rot180
  | .flipAntiDiag, .rot90 => .flipX
  | .flipAntiDiag, .rot180 => .flipDiag
  | .flipAntiDiag, .rot270 => .flipY
  | .flipAntiDiag, .flipX => .rot90
  | .flipAntiDiag, .flipY => .rot270
  | .flipAntiDiag, .flipDiag => .rot180
  | .flipAntiDiag, .flipAntiDiag => .id

private theorem sym8Apply_mul (s1 s2 : Sym8) (p : Coord) :
    sym8Apply s1 (sym8Apply s2 p) = sym8Apply (sym8Mul s1 s2) p := by
  cases s1 <;> cases s2 <;> rcases p with ⟨x, y⟩ <;>
    simp [sym8Apply, sym8Mul] <;> apply Prod.ext <;> omega

private theorem sym8Inv_mul (s1 s2 : Sym8) :
    sym8Inv (sym8Mul s1 s2) = sym8Mul (sym8Inv s2) (sym8Inv s1) := by
  cases s1 <;> cases s2 <;> rfl

private theorem sym8Apply_Linf_preserve (s : Sym8) (p q : Coord)
    (h : (sym8Apply s p).1 - (sym8Apply s q).1 ≥ 3 ∨ (sym8Apply s q).1 - (sym8Apply s p).1 ≥ 3 ∨
         (sym8Apply s p).2 - (sym8Apply s q).2 ≥ 3 ∨ (sym8Apply s q).2 - (sym8Apply s p).2 ≥ 3) :
    p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3 := by
  cases s <;> rcases p with ⟨px, py⟩ <;> rcases q with ⟨qx, qy⟩ <;>
    unfold sym8Apply at h <;> dsimp only at h ⊢ <;> omega

/-- 将 `ExactGliderOutcome G k` 经任意 `D₄` 对称 `s` 变换！ -/
private def outcome_sym8 {G : Grid} {k : Nat} (s : Sym8)
    (out : ExactGliderOutcome G k) :
    ExactGliderOutcome (fun p => G (sym8Apply s p)) k where
  T := out.T
  R := out.R
  rem := fun p => out.rem (sym8Apply s p)
  rem_p2 := by
    funext p; rw [evolve_sym8, out.rem_p2]
  rem_bounded := fun t p hp => by
    rw [evolve_sym8] at hp
    have hb := out.rem_bounded t (sym8Apply s p) hp
    cases s <;> rcases p with ⟨px, py⟩ <;> unfold sym8Apply at hb <;> dsimp only at hb ⊢ <;> omega
  gliderSpecs := out.gliderSpecs.map (fun sp => (sym8Mul (sym8Inv s) sp.1, sp.2.1, sp.2.2.1, sp.2.2.2))
  gliders_len := by simp [out.gliders_len]
  decomp := fun s0 => by
    funext p
    rw [evolve_sym8, out.decomp s0, evolve_sym8]
    dsimp only
    congr 1
    have hmap : ∀ L : List (Sym8 × Int × Int × Nat),
        unionGrids (L.map (fun sp => evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s0)) (sym8Apply s p) =
        unionGrids ((L.map (fun sp => (sym8Mul (sym8Inv s) sp.1, sp.2.1, sp.2.2.1, sp.2.2.2))).map
          (fun sp => evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s0)) p := by
      intro L
      induction L with
      | nil => rfl
      | cons sp rest ih =>
        change (evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s0 (sym8Apply s p) ||
            unionGrids (rest.map (fun sp => evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s0)) (sym8Apply s p)) =
          (evolve (gliderSym (sym8Mul (sym8Inv s) sp.1) sp.2.1 sp.2.2.1 sp.2.2.2) s0 p ||
            unionGrids ((rest.map (fun sp => (sym8Mul (sym8Inv s) sp.1, sp.2.1, sp.2.2.1, sp.2.2.2))).map
              (fun sp => evolve (gliderSym sp.1 sp.2.1 sp.2.2.1 sp.2.2.2) s0)) p)
        rw [ih]
        congr 1
        rw [gliderSym_evolve, gliderSym_evolve]; dsimp only
        have hinv : sym8Inv (sym8Inv s) = s := by cases s <;> rfl
        rw [sym8Inv_mul, hinv, ← sym8Apply_mul]
    exact hmap out.gliderSpecs
  sep_core := fun s0 sp hmem p q hp hq => by
    rcases List.mem_map.mp hmem with ⟨sp0, hsp0, rfl⟩
    rw [evolve_sym8] at hp
    rw [gliderSym_evolve] at hq; dsimp only at hq
    have hinv : sym8Inv (sym8Inv s) = s := by cases s <;> rfl
    rw [sym8Inv_mul, hinv, ← sym8Apply_mul] at hq
    have hq' : evolve (gliderSym sp0.1 sp0.2.1 sp0.2.2.1 sp0.2.2.2) s0 (sym8Apply s q) = true := by
      rw [gliderSym_evolve]; exact hq
    exact sym8Apply_Linf_preserve s p q (out.sep_core s0 sp0 hsp0 _ _ hp hq')
  sep_pair := fun s0 i j hi hj hne p q hp hq => by
    have hi' : i < out.gliderSpecs.length := by simpa using hi
    have hj' : j < out.gliderSpecs.length := by simpa using hj
    simp only [List.getElem_map] at hp hq
    rw [gliderSym_evolve] at hp hq; dsimp only at hp hq
    have hinv : sym8Inv (sym8Inv s) = s := by cases s <;> rfl
    rw [sym8Inv_mul, hinv, ← sym8Apply_mul] at hp hq
    have hp' : evolve (gliderSym out.gliderSpecs[i].1 out.gliderSpecs[i].2.1 out.gliderSpecs[i].2.2.1 out.gliderSpecs[i].2.2.2) s0 (sym8Apply s p) = true := by
      rw [gliderSym_evolve]; exact hp
    have hq' : evolve (gliderSym out.gliderSpecs[j].1 out.gliderSpecs[j].2.1 out.gliderSpecs[j].2.2.1 out.gliderSpecs[j].2.2.2) s0 (sym8Apply s q) = true := by
      rw [gliderSym_evolve]; exact hq
    exact sym8Apply_Linf_preserve s p q (out.sep_pair s0 i j hi' hj' hne _ _ hp' hq')

private theorem evolve_union_list_Linf3 (A : Grid) (Gs : List Grid) (T : Nat)
    (hAG : ∀ g ∈ Gs, ∀ t < T, LinfSep3 (evolve A t) (evolve g t))
    (hGG : ∀ i j : Nat, (hi : i < Gs.length) → (hj : j < Gs.length) → i ≠ j →
      ∀ t < T, LinfSep3 (evolve Gs[i] t) (evolve Gs[j] t)) :
    evolve (fun p => A p || unionGrids Gs p) T =
      fun p => evolve A T p || unionGrids (Gs.map (fun g => evolve g T)) p := by
  induction Gs generalizing A with
  | nil =>
    have hA : (fun p => A p || false) = A := by funext p; simp
    change evolve (fun p => A p || false) T = fun p => evolve A T p || false
    rw [hA]; funext p; simp
  | cons g rest ih =>
    have h_eq : (fun p => A p || unionGrids (g :: rest) p) =
        (fun p => (fun q => A q || g q) p || unionGrids rest p) := by
      funext p; change (A p || (g p || unionGrids rest p)) = ((A p || g p) || unionGrids rest p); exact (Bool.or_assoc _ _ _).symm
    have hAg : ∀ t < T, LinfSep3 (evolve A t) (evolve g t) :=
      hAG g (by simp)
    have hev_Ag : ∀ t ≤ T, evolve (fun q => A q || g q) t = fun p => evolve A t p || evolve g t p := by
      intro t ht
      exact evolve_union_of_Linf3 A g t (fun t' ht' => hAg t' (by omega))
    rw [h_eq]
    have h1 := ih (fun q => A q || g q) (by
      intro h hmem t ht p q hp hq
      rw [hev_Ag t (by omega)] at hp
      cases Bool.or_eq_true_iff.mp hp with
      | inl hAp => exact hAG h (by simp [hmem]) t ht p q hAp hq
      | inr hgp =>
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
        exact hGG 0 (idx + 1) (by simp) (by simp; omega) (by omega) t ht p q hgp hq)
      (by
        intro i j hi hj hne t ht
        exact hGG (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) t ht)
    rw [h1, hev_Ag T (by omega)]
    funext p; change ((evolve A T p || evolve g T p) || unionGrids (rest.map (fun g => evolve g T)) p) = (evolve A T p || (evolve g T p || unionGrids (rest.map (fun g => evolve g T)) p)); exact Bool.or_assoc _ _ _

/-- 周期-2 格局对任意时刻 `t` 的有界性：只需 `t = 0` 与 `t = 1` 在盒内即可！ -/
private theorem p2_bounded_all_time {G : Grid} {R : Int}
    (hp2 : evolve G 2 = G)
    (h0 : ∀ p, G p = true → -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R)
    (h1 : ∀ p, step G p = true → -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R) :
    ∀ t : Nat, ∀ p : Coord, evolve G t p = true → -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R := by
  have hev : ∀ t : Nat, evolve G t = if t % 2 == 0 then G else step G := by
    intro t
    induction t with
    | zero => simp [evolve]
    | succ k ih =>
      change step (evolve G k) = _
      rw [ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, beq_iff_eq, ↓reduceIte]
        exact hp2
  intro t p hp
  rw [hev t] at hp
  by_cases ht : t % 2 = 0
  · simp only [ht, beq_self_eq_true, ↓reduceIte] at hp; exact h0 p hp
  · simp only [ht, beq_iff_eq, ↓reduceIte] at hp; exact h1 p hp

private theorem p2_box_all_time {G : Grid} {xMin xMax yMin yMax : Int}
    (hp2 : evolve G 2 = G)
    (h0 : ∀ p, G p = true → xMin ≤ p.1 ∧ p.1 ≤ xMax ∧ yMin ≤ p.2 ∧ p.2 ≤ yMax)
    (h1 : ∀ p, step G p = true → xMin ≤ p.1 ∧ p.1 ≤ xMax ∧ yMin ≤ p.2 ∧ p.2 ≤ yMax) :
    ∀ t : Nat, ∀ p : Coord, evolve G t p = true → xMin ≤ p.1 ∧ p.1 ≤ xMax ∧ yMin ≤ p.2 ∧ p.2 ≤ yMax := by
  have hev : ∀ t : Nat, evolve G t = if t % 2 == 0 then G else step G := by
    intro t
    induction t with
    | zero => simp [evolve]
    | succ k ih =>
      change step (evolve G k) = _
      rw [ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, beq_iff_eq, ↓reduceIte]
        exact hp2
  intro t p hp
  rw [hev t] at hp
  by_cases ht : t % 2 = 0
  · simp only [ht, beq_self_eq_true, ↓reduceIte] at hp; exact h0 p hp
  · simp only [ht, beq_iff_eq, ↓reduceIte] at hp; exact h1 p hp

/-! ### 7.1 轨道 `d = 3`（`62×76` SWAR，origin `(-26, -22)`，精确剥离 `2` 只逃逸滑翔机！） -/

private def d3Act : Nat := mkActiveMask 62 76
private def d3Brd : Nat := mkInnerBorderMask 62 76
private def d3B0  : Nat := packBoxCoordsFast 62 (-26) (-22) (gblInitCoords (-3) (-6))
private def d3G0B : Nat := packBoxCoordsFast 62 (-26) (-22) (gliderSymCoords .rot90 13 19 1)
private def d3G1B : Nat := packBoxCoordsFast 62 (-26) (-22) (gliderSymCoords .rot180 13 (-30) 1)
-- Seg 1: x ≥ -15 <=> dx ≥ 11 => forbid dx < 11
private def d3Forb1 : Nat := mkLtXMask 62 76 11
-- Final Seg: x ≥ -8 <=> dx ≥ 18 => forbid dx < 18
private def d3Forb2 : Nat := mkLtXMask 62 76 18

private def checkD3Cert : Bool :=
  match swarIterSafeMaskBin 62 d3Act d3Brd 0 232 d3B0 with
  | none => false
  | some b232 =>
    if (b232 &&& d3G0B) != d3G0B then false
    else
      let rem0 := b232 ^^^ d3G0B
      match swarIterSafeMaskBin 62 d3Act d3Brd d3Forb1 80 rem0 with
      | none => false
      | some b312 =>
        if (b312 &&& d3G1B) != d3G1B then false
        else
          let rem1 := b312 ^^^ d3G1B
          match swarIterSafeMaskBin 62 d3Act d3Brd d3Forb2 247 rem1 with
          | none => false
          | some b559 =>
            match swarIterSafeMaskBin 62 d3Act d3Brd d3Forb2 2 b559 with
            | none => false
            | some b561 => b561 == b559

private theorem d3_cert_ok : checkD3Cert = true := rfl

private def d3_outcome : ExactGliderOutcome (gliderBlinkerGrid (-3) (-6) 0 false) 2 := by
  have hvm := validSwarMasks_mk 62 76 (by omega) (by omega)
  have henc0 : EncodesBox 62 76 (-26) (-22) (gliderBlinkerGrid (-3) (-6) 0 false) d3B0 := by
    rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoordsFast 62 76 (-26) (-22) (by omega) (by omega) _ (by decide)
  have hencG0 : EncodesBox 62 76 (-26) (-22) (gliderSym .rot90 13 19 1) d3G0B := by
    rw [gliderSym_eq_gridOfCoords]
    exact encodesBox_packBoxCoordsFast 62 76 (-26) (-22) (by omega) (by omega) _ (by decide)
  have hencG1 : EncodesBox 62 76 (-26) (-22) (gliderSym .rot180 13 (-30) 1) d3G1B := by
    rw [gliderSym_eq_gridOfCoords]
    exact encodesBox_packBoxCoordsFast 62 76 (-26) (-22) (by omega) (by omega) _ (by decide)
  have hcert := d3_cert_ok
  unfold checkD3Cert at hcert
  cases h0 : swarIterSafeMaskBin 62 d3Act d3Brd 0 232 d3B0 with
  | none => rw [h0] at hcert; cases hcert
  | some b232 =>
    rw [h0] at hcert; dsimp only at hcert
    have hinc0 : (b232 &&& d3G0B) = d3G0B := by
      by_cases h : (b232 &&& d3G0B) = d3G0B
      · exact h
      · rw [bne_iff_ne.mpr h] at hcert; cases hcert
    have hinc0_f : ((b232 &&& d3G0B) != d3G0B) = false := by simp [hinc0]
    simp only [hinc0_f, Bool.false_eq_true, ↓reduceIte] at hcert
    cases h1 : swarIterSafeMaskBin 62 d3Act d3Brd d3Forb1 80 (b232 ^^^ d3G0B) with
    | none => rw [h1] at hcert; cases hcert
    | some b312 =>
      rw [h1] at hcert; dsimp only at hcert
      have hinc1 : (b312 &&& d3G1B) = d3G1B := by
        by_cases h : (b312 &&& d3G1B) = d3G1B
        · exact h
        · rw [bne_iff_ne.mpr h] at hcert; cases hcert
      have hinc1_f : ((b312 &&& d3G1B) != d3G1B) = false := by simp [hinc1]
      simp only [hinc1_f, Bool.false_eq_true, ↓reduceIte] at hcert
      cases h2 : swarIterSafeMaskBin 62 d3Act d3Brd d3Forb2 247 (b312 ^^^ d3G1B) with
      | none => rw [h2] at hcert; cases hcert
      | some b559 =>
        rw [h2] at hcert; dsimp only at hcert
        cases h3 : swarIterSafeMaskBin 62 d3Act d3Brd d3Forb2 2 b559 with
        | none => rw [h3] at hcert; cases hcert
        | some b561 =>
          rw [h3] at hcert
          have hp2_eq : b561 = b559 := by simpa using hcert
          -- 逐段语义可靠性
          have he232 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm henc0 h0).1
          have hpeel0 := encodesBox_peel he232 hencG0 hinc0
          let rem0 : Grid := fun p => evolve (gliderBlinkerGrid (-3) (-6) 0 false) 232 p && !(gliderSym .rot90 13 19 1 p)
          have he312 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hpeel0.1 h1).1
          have hforb1 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hpeel0.1 h1
          have hrem0_x : ∀ t < 80, ∀ p, evolve rem0 t p = true → -15 ≤ p.1 := by
            intro t ht p hp
            have hf := hforb1 t ht p hp
            have htb := testBit_mkLtXMask (stride := 62) (H := 76) (xCut := 11) (by omega)
              (dx := (p.1 - (-26)).toNat) (dy := (p.2 - (-22)).toNat) (by omega) (by omega)
            have hfalse : decide ((p.1 - (-26)).toNat < 11) = false := by
              rw [← htb]; exact hf.2.2.2.2
            have hge : ¬ ((p.1 - (-26)).toNat < 11) := of_decide_eq_false hfalse
            omega
          -- Seg 1: evolve G 312 = evolve rem0 80 || evolve G0 80
          have hev_312 : evolve (gliderBlinkerGrid (-3) (-6) 0 false) 312 =
              fun p => evolve rem0 80 p || evolve (gliderSym .rot90 13 19 1) 80 p := by
            rw [show (312 : Nat) = 232 + 80 by omega, evolve_add_gb2, hpeel0.2]
            exact evolve_union_of_Linf3 rem0 (gliderSym .rot90 13 19 1) 80 (by
              intro t ht p q hp hq
              have hx := hrem0_x t ht p hp
              have hg := gliderSym_evolve_support .rot90 13 19 1 t q hq
              unfold sym8Inv sym8Apply at hg; dsimp only at hg
              omega)
          -- Peel G1 at t = 312
          have hpeel1 := encodesBox_peel he312 hencG1 hinc1
          let rem1 : Grid := fun p => evolve rem0 80 p && !(gliderSym .rot180 13 (-30) 1 p)
          have he559 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hpeel1.1 h2).1
          have hforb2 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hpeel1.1 h2
          rcases (⟨evolve rem1 247, rfl⟩ : { r : Grid // evolve rem1 247 = r }) with ⟨remF, hremF_eq⟩
          rw [hremF_eq] at he559
          have he561 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm he559 h3).1
          have hforb3 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm he559 h3
          have hremF_p2 : evolve remF 2 = remF := by
            rw [hp2_eq] at he561
            exact encodesBox_eq_grid_any he561 he559
          have hremF_box : ∀ t : Nat, ∀ p : Coord, evolve remF t p = true →
              -8 ≤ p.1 ∧ p.1 ≤ 35 ∧ -22 ≤ p.2 ∧ p.2 ≤ 53 := by
            apply p2_box_all_time hremF_p2
            · intro p hp
              have hf := hforb3 0 (by omega) p hp
              have htb := testBit_mkLtXMask (stride := 62) (H := 76) (xCut := 18) (by omega)
                (dx := (p.1 - (-26)).toNat) (dy := (p.2 - (-22)).toNat) (by omega) (by omega)
              have hge : ¬ ((p.1 - (-26)).toNat < 18) := of_decide_eq_false (by rw [← htb]; exact hf.2.2.2.2)
              omega
            · intro p hp
              have hf := hforb3 1 (by omega) p hp
              have htb := testBit_mkLtXMask (stride := 62) (H := 76) (xCut := 18) (by omega)
                (dx := (p.1 - (-26)).toNat) (dy := (p.2 - (-22)).toNat) (by omega) (by omega)
              have hge : ¬ ((p.1 - (-26)).toNat < 18) := of_decide_eq_false (by rw [← htb]; exact hf.2.2.2.2)
              omega
          have hrem1_x : ∀ t : Nat, ∀ p, evolve rem1 t p = true → -8 ≤ p.1 := by
            intro t p hp
            by_cases hlt : t < 247
            · have hf := hforb2 t hlt p hp
              have htb := testBit_mkLtXMask (stride := 62) (H := 76) (xCut := 18) (by omega)
                (dx := (p.1 - (-26)).toNat) (dy := (p.2 - (-22)).toNat) (by omega) (by omega)
              have hge : ¬ ((p.1 - (-26)).toNat < 18) := of_decide_eq_false (by rw [← htb]; exact hf.2.2.2.2)
              omega
            · have ht_eq : t = 247 + (t - 247) := by omega
              rw [ht_eq, evolve_add_gb2, hremF_eq] at hp
              exact (hremF_box (t - 247) p hp).1
          -- 最终时刻 t = 559 时的两只滑翔机显式参数：
          -- G0(327) = evolve (gliderSym .rot90 13 19 1) 327 = gliderSym .rot90 (13+82) (19+82) 0 = gliderSym .rot90 95 101 0
          -- G1(247) = evolve (gliderSym .rot180 13 (-30) 1) 247 = gliderSym .rot180 (13+62) (-30+62) 0 = gliderSym .rot180 75 32 0
          have hG0_312 : evolve (gliderSym .rot90 13 19 1) 80 = gliderSym .rot90 33 39 1 := by
            funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
          have hG0_559 : evolve (gliderSym .rot90 33 39 1) 247 = gliderSym .rot90 95 101 0 := by
            funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
          have hG1_559 : evolve (gliderSym .rot180 13 (-30) 1) 247 = gliderSym .rot180 75 32 0 := by
            funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
          -- 构造最终 ExactGliderOutcome (T = 559, k = 2)
          refine {
            T := 559
            R := 60
            rem := remF
            rem_p2 := hremF_p2
            rem_bounded := fun t p hp => by have hb := hremF_box t p hp; omega
            gliderSpecs := [(.rot90, 95, 101, 0), (.rot180, 75, 32, 0)]
            gliders_len := rfl
            decomp := fun s => by
              have h559s : 559 + s = 312 + (247 + s) := by omega
              rw [h559s, evolve_add_gb2, hev_312, hG0_312, hpeel1.2]
              have hre : (fun p => (rem1 p || gliderSym .rot180 13 (-30) 1 p) || gliderSym .rot90 33 39 1 p) =
                  (fun p => rem1 p || unionGrids [gliderSym .rot90 33 39 1, gliderSym .rot180 13 (-30) 1] p) := by
                funext p; simp only [unionGrids]; cases rem1 p <;> cases gliderSym .rot180 13 (-30) 1 p <;>
                  cases gliderSym .rot90 33 39 1 p <;> rfl
              rw [hre]
              have hev_all := evolve_union_list_Linf3 rem1
                [gliderSym .rot90 33 39 1, gliderSym .rot180 13 (-30) 1] (247 + s)
                (by
                  intro g hmem t _ p q hp hq
                  have hx := hrem1_x t p hp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · have hg := gliderSym_evolve_support .rot90 33 39 1 t q hq
                    unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
                  · have hg := gliderSym_evolve_support .rot180 13 (-30) 1 t q hq
                    unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega)
                (by
                  intro i j hi hj hne t _ p q hp hq
                  have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                  have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
                  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
                  · exact False.elim (hne rfl)
                  · have h1 := gliderSym_evolve_support .rot90 33 39 1 t p hp
                    have h2 := gliderSym_evolve_support .rot180 13 (-30) 1 t q hq
                    unfold sym8Inv sym8Apply at h1 h2; dsimp only at h1 h2; omega
                  · have h1 := gliderSym_evolve_support .rot180 13 (-30) 1 t p hp
                    have h2 := gliderSym_evolve_support .rot90 33 39 1 t q hq
                    unfold sym8Inv sym8Apply at h1 h2; dsimp only at h1 h2; omega
                  · exact False.elim (hne rfl))
              rw [hev_all]
              funext p
              simp only [List.map_cons, List.map_nil, unionGrids]
              rw [evolve_add_gb2 rem1 247 s, hremF_eq, evolve_add_gb2 (gliderSym .rot90 33 39 1) 247 s,
                  evolve_add_gb2 (gliderSym .rot180 13 (-30) 1) 247 s, hG0_559, hG1_559]
            sep_core := fun s sp hmem p q hp hq => by
              have hb := hremF_box s p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · have hg := gliderSym_evolve_support .rot90 95 101 0 s q hq
                unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
              · have hg := gliderSym_evolve_support .rot180 75 32 0 s q hq
                unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
            sep_pair := fun s i j hi hj hne p q hp hq => by
              have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
              have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
              rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
              · exact False.elim (hne rfl)
              · have h1 := gliderSym_evolve_support .rot90 95 101 0 s p hp
                have h2 := gliderSym_evolve_support .rot180 75 32 0 s q hq
                unfold sym8Inv sym8Apply at h1 h2; dsimp only at h1 h2; omega
              · have h1 := gliderSym_evolve_support .rot180 75 32 0 s p hp
                have h2 := gliderSym_evolve_support .rot90 95 101 0 s q hq
                unfold sym8Inv sym8Apply at h1 h2; dsimp only at h1 h2; omega
              · exact False.elim (hne rfl)
          }

/-! ### 7.2 轨道 `d = 1`（`158×140` SWAR，origin `(-58, -81)`，精确剥离 `5` 只逃逸滑翔机！） -/

private def d1Act : Nat := mkActiveMask 158 140
private def d1Brd : Nat := mkInnerBorderMask 158 140
private def d1B0  : Nat := packBoxCoordsFast 158 (-58) (-81) (gblInitCoords (-5) (-6))
private def d1G0B : Nat := packBoxCoordsFast 158 (-58) (-81) (gliderSymCoords .rot270 74 20 0)
private def d1G1B : Nat := packBoxCoordsFast 158 (-58) (-81) (gliderSymCoords .id 91 38 2)
private def d1G2B : Nat := packBoxCoordsFast 158 (-58) (-81) (gliderSymCoords .rot270 67 66 2)
private def d1G3B : Nat := packBoxCoordsFast 158 (-58) (-81) (gliderSymCoords .rot180 (-5) 59 2)
private def d1G4B : Nat := packBoxCoordsFast 158 (-58) (-81) (gliderSymCoords .id 84 31 0)

-- 各段禁止掩码（origin = (-58, -81)）：
-- Seg 1: y ≥ -47 <=> dy ≥ 34 => forbid dy < 34
private def d1Forb1 : Nat := mkLtYMask 158 34
-- Seg 2: x ≤ 69 (dx ≤ 127) ∧ y ≥ -69 (dy ≥ 12)
private def d1Forb2 : Nat := mkGtXMask 158 140 127 ||| mkLtYMask 158 12
-- Seg 3: x ≤ 79 (dx ≤ 137) ∧ y ≥ -62 (dy ≥ 19)
private def d1Forb3 : Nat := mkGtXMask 158 140 137 ||| mkLtYMask 158 19
-- Seg 4: x ≤ 86 (dx ≤ 144) ∧ y ≥ -43 (dy ≥ 38)
private def d1Forb4 : Nat := mkGtXMask 158 140 144 ||| mkLtYMask 158 38
-- Final Seg: x ≤ 79 (dx ≤ 137) ∧ y ≥ -43 (dy ≥ 38)
private def d1Forb5 : Nat := mkGtXMask 158 140 137 ||| mkLtYMask 158 38

private def checkD1Cert : Bool :=
  match swarIterSafeMaskBin 158 d1Act d1Brd 0 356 d1B0 with
  | none => false
  | some b356 =>
    if (b356 &&& d1G0B) != d1G0B then false
    else
      match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb1 300 (b356 ^^^ d1G0B) with
      | none => false
      | some b656 =>
        if (b656 &&& d1G1B) != d1G1B then false
        else
          match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb2 88 (b656 ^^^ d1G1B) with
          | none => false
          | some b744 =>
            if (b744 &&& d1G2B) != d1G2B then false
            else
              match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb3 1380 (b744 ^^^ d1G2B) with
              | none => false
              | some b2124 =>
                if (b2124 &&& d1G3B) != d1G3B then false
                else
                  match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb4 368 (b2124 ^^^ d1G3B) with
                  | none => false
                  | some b2492 =>
                    if (b2492 &&& d1G4B) != d1G4B then false
                    else
                      match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb5 116 (b2492 ^^^ d1G4B) with
                      | none => false
                      | some b2608 =>
                        match swarIterSafeMaskBin 158 d1Act d1Brd d1Forb5 2 b2608 with
                        | none => false
                        | some b2610 => b2610 == b2608

private theorem d1_cert_ok : checkD1Cert = true := rfl

private theorem d1_forb_xy {xCut yCut : Nat} (hxCut : xCut + 1 ≤ 158) (p : Coord)
    (hin : -58 ≤ p.1 ∧ p.1 < (-58 : Int) + 158 ∧ -81 ≤ p.2 ∧ p.2 < (-81 : Int) + 140)
    (hf : (mkGtXMask 158 140 xCut ||| mkLtYMask 158 yCut).testBit
      ((p.2 - (-81)).toNat * 158 + (p.1 - (-58)).toNat) = false) :
    p.1 ≤ -58 + (xCut : Int) ∧ -81 + (yCut : Int) ≤ p.2 := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hf
  have htx := testBit_mkGtXMask (stride := 158) (H := 140) hxCut
    (dx := (p.1 - (-58)).toNat) (dy := (p.2 - (-81)).toNat) (by omega) (by omega)
  have hty := testBit_mkLtYMask (stride := 158) (yCut := yCut)
    (dx := (p.1 - (-58)).toNat) (dy := (p.2 - (-81)).toNat) (by omega)
  have hx : ¬ (xCut < (p.1 - (-58)).toNat) := of_decide_eq_false (by rw [← htx]; exact hf.1)
  have hy : ¬ ((p.2 - (-81)).toNat < yCut) := of_decide_eq_false (by rw [← hty]; exact hf.2)
  omega

private def d1_outcome : ExactGliderOutcome (gliderBlinkerGrid (-5) (-6) 0 false) 5 := by
  have hvm := validSwarMasks_mk 158 140 (by omega) (by omega)
  have henc0 : EncodesBox 158 140 (-58) (-81) (gliderBlinkerGrid (-5) (-6) 0 false) d1B0 := by
    rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hencG0 : EncodesBox 158 140 (-58) (-81) (gliderSym .rot270 74 20 0) d1G0B := by
    rw [gliderSym_eq_gridOfCoords]; exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hencG1 : EncodesBox 158 140 (-58) (-81) (gliderSym .id 91 38 2) d1G1B := by
    rw [gliderSym_eq_gridOfCoords]; exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hencG2 : EncodesBox 158 140 (-58) (-81) (gliderSym .rot270 67 66 2) d1G2B := by
    rw [gliderSym_eq_gridOfCoords]; exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hencG3 : EncodesBox 158 140 (-58) (-81) (gliderSym .rot180 (-5) 59 2) d1G3B := by
    rw [gliderSym_eq_gridOfCoords]; exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hencG4 : EncodesBox 158 140 (-58) (-81) (gliderSym .id 84 31 0) d1G4B := by
    rw [gliderSym_eq_gridOfCoords]; exact encodesBox_packBoxCoordsFast 158 140 (-58) (-81) (by omega) (by omega) _ (by decide)
  have hcert := d1_cert_ok
  unfold checkD1Cert at hcert
  cases h0 : swarIterSafeMaskBin 158 d1Act d1Brd 0 356 d1B0 with
  | none => rw [h0] at hcert; cases hcert
  | some b356 =>
    rw [h0] at hcert; dsimp only at hcert
    have hinc0 : (b356 &&& d1G0B) = d1G0B := by
      by_cases h : (b356 &&& d1G0B) = d1G0B
      · exact h
      · rw [bne_iff_ne.mpr h] at hcert; cases hcert
    simp only [show ((b356 &&& d1G0B) != d1G0B) = false by simp [hinc0], Bool.false_eq_true, ↓reduceIte] at hcert
    cases h1 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb1 300 (b356 ^^^ d1G0B) with
    | none => rw [h1] at hcert; cases hcert
    | some b656 =>
      rw [h1] at hcert; dsimp only at hcert
      have hinc1 : (b656 &&& d1G1B) = d1G1B := by
        by_cases h : (b656 &&& d1G1B) = d1G1B
        · exact h
        · rw [bne_iff_ne.mpr h] at hcert; cases hcert
      simp only [show ((b656 &&& d1G1B) != d1G1B) = false by simp [hinc1], Bool.false_eq_true, ↓reduceIte] at hcert
      cases h2 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb2 88 (b656 ^^^ d1G1B) with
      | none => rw [h2] at hcert; cases hcert
      | some b744 =>
        rw [h2] at hcert; dsimp only at hcert
        have hinc2 : (b744 &&& d1G2B) = d1G2B := by
          by_cases h : (b744 &&& d1G2B) = d1G2B
          · exact h
          · rw [bne_iff_ne.mpr h] at hcert; cases hcert
        simp only [show ((b744 &&& d1G2B) != d1G2B) = false by simp [hinc2], Bool.false_eq_true, ↓reduceIte] at hcert
        cases h3 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb3 1380 (b744 ^^^ d1G2B) with
        | none => rw [h3] at hcert; cases hcert
        | some b2124 =>
          rw [h3] at hcert; dsimp only at hcert
          have hinc3 : (b2124 &&& d1G3B) = d1G3B := by
            by_cases h : (b2124 &&& d1G3B) = d1G3B
            · exact h
            · rw [bne_iff_ne.mpr h] at hcert; cases hcert
          simp only [show ((b2124 &&& d1G3B) != d1G3B) = false by simp [hinc3], Bool.false_eq_true, ↓reduceIte] at hcert
          cases h4 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb4 368 (b2124 ^^^ d1G3B) with
          | none => rw [h4] at hcert; cases hcert
          | some b2492 =>
            rw [h4] at hcert; dsimp only at hcert
            have hinc4 : (b2492 &&& d1G4B) = d1G4B := by
              by_cases h : (b2492 &&& d1G4B) = d1G4B
              · exact h
              · rw [bne_iff_ne.mpr h] at hcert; cases hcert
            simp only [show ((b2492 &&& d1G4B) != d1G4B) = false by simp [hinc4], Bool.false_eq_true, ↓reduceIte] at hcert
            cases h5 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb5 116 (b2492 ^^^ d1G4B) with
            | none => rw [h5] at hcert; cases hcert
            | some b2608 =>
              rw [h5] at hcert; dsimp only at hcert
              cases h6 : swarIterSafeMaskBin 158 d1Act d1Brd d1Forb5 2 b2608 with
              | none => rw [h6] at hcert; cases hcert
              | some b2610 =>
                rw [h6] at hcert
                have hp2_eq : b2610 = b2608 := by simpa using hcert
                -- 逐段建立编码与半平面界
                let Ginit := gliderBlinkerGrid (-5) (-6) 0 false
                have he356 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm henc0 h0).1
                have hp0 := encodesBox_peel he356 hencG0 hinc0
                let rem0 : Grid := fun p => evolve Ginit 356 p && !(gliderSym .rot270 74 20 0 p)
                have he656 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hp0.1 h1).1
                have hf1 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hp0.1 h1
                have hrem0_y : ∀ t < 300, ∀ p, evolve rem0 t p = true → -47 ≤ p.2 := by
                  intro t ht p hp
                  have h := hf1 t ht p hp
                  have hty := testBit_mkLtYMask (stride := 158) (yCut := 34)
                    (dx := (p.1 - (-58)).toNat) (dy := (p.2 - (-81)).toNat) (by omega)
                  have hge : ¬ ((p.2 - (-81)).toNat < 34) := of_decide_eq_false (by rw [← hty]; exact h.2.2.2.2)
                  omega
                -- t = 656 分解
                have hev656 : evolve Ginit 656 =
                    fun p => evolve rem0 300 p || gliderSym .rot270 149 95 0 p := by
                  have hG0_300 : evolve (gliderSym .rot270 74 20 0) 300 = gliderSym .rot270 149 95 0 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  rw [show (656 : Nat) = 356 + 300 by omega, evolve_add_gb2, hp0.2, ← hG0_300]
                  exact evolve_union_of_Linf3 rem0 (gliderSym .rot270 74 20 0) 300 (by
                    intro t ht p q hp hq
                    have hy := hrem0_y t ht p hp
                    have hg := gliderSym_evolve_support .rot270 74 20 0 t q hq
                    unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega)
                -- Peel G1 at 656
                have hp1 := encodesBox_peel he656 hencG1 hinc1
                let rem1 : Grid := fun p => evolve rem0 300 p && !(gliderSym .id 91 38 2 p)
                have he744 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hp1.1 h2).1
                have hf2 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hp1.1 h2
                have hrem1_xy : ∀ t < 88, ∀ p, evolve rem1 t p = true → p.1 ≤ 69 ∧ -69 ≤ p.2 := by
                  intro t ht p hp
                  have h := hf2 t ht p hp
                  have hxy := d1_forb_xy (xCut := 127) (yCut := 12) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                  omega
                -- t = 744 分解
                have hev744 : evolve Ginit 744 =
                    fun p => evolve rem1 88 p || unionGrids [gliderSym .rot270 171 117 0, gliderSym .id 113 60 2] p := by
                  have hG0' : evolve (gliderSym .rot270 149 95 0) 88 = gliderSym .rot270 171 117 0 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG1' : evolve (gliderSym .id 91 38 2) 88 = gliderSym .id 113 60 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  rw [show (744 : Nat) = 656 + 88 by omega, evolve_add_gb2, hev656, hp1.2]
                  have hre : (fun p => (rem1 p || gliderSym .id 91 38 2 p) || gliderSym .rot270 149 95 0 p) =
                      (fun p => rem1 p || unionGrids [gliderSym .rot270 149 95 0, gliderSym .id 91 38 2] p) := by
                    funext p; simp only [unionGrids]; cases rem1 p <;> cases gliderSym .id 91 38 2 p <;>
                      cases gliderSym .rot270 149 95 0 p <;> rfl
                  rw [hre]
                  have hev := evolve_union_list_Linf3 rem1 [gliderSym .rot270 149 95 0, gliderSym .id 91 38 2] 88
                    (by
                      intro g hm t ht p q hp hq
                      have hxy := hrem1_xy t ht p hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl
                      · have hg := gliderSym_evolve_support .rot270 149 95 0 t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
                      · have hg := gliderSym_evolve_support .id 91 38 2 t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega)
                    (by
                      intro i j hi hj hne t _ p q hp hq
                      have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                      have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
                      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
                      · exact False.elim (hne rfl)
                      · have ha := gliderSym_evolve_support .rot270 149 95 0 t p hp
                        have hb := gliderSym_evolve_support .id 91 38 2 t q hq
                        unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega
                      · have ha := gliderSym_evolve_support .id 91 38 2 t p hp
                        have hb := gliderSym_evolve_support .rot270 149 95 0 t q hq
                        unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega
                      · exact False.elim (hne rfl))
                  rw [hev]; funext p; simp only [List.map_cons, List.map_nil, unionGrids, hG0', hG1']
                -- Peel G2 at 744
                have hp2 := encodesBox_peel he744 hencG2 hinc2
                let rem2 : Grid := fun p => evolve rem1 88 p && !(gliderSym .rot270 67 66 2 p)
                have he2124 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hp2.1 h3).1
                have hf3 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hp2.1 h3
                have hrem2_xy : ∀ t < 1380, ∀ p, evolve rem2 t p = true → p.1 ≤ 79 ∧ -62 ≤ p.2 := by
                  intro t ht p hp
                  have h := hf3 t ht p hp
                  have hxy := d1_forb_xy (xCut := 137) (yCut := 19) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                  omega
                -- t = 2124 分解
                have hev2124 : evolve Ginit 2124 =
                    fun p => evolve rem2 1380 p || unionGrids
                      [gliderSym .rot270 516 462 0, gliderSym .id 458 405 2, gliderSym .rot270 412 411 2] p := by
                  have hG0' : evolve (gliderSym .rot270 171 117 0) 1380 = gliderSym .rot270 516 462 0 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG1' : evolve (gliderSym .id 113 60 2) 1380 = gliderSym .id 458 405 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG2' : evolve (gliderSym .rot270 67 66 2) 1380 = gliderSym .rot270 412 411 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  rw [show (2124 : Nat) = 744 + 1380 by omega, evolve_add_gb2, hev744, hp2.2]
                  have hre : (fun p => (rem2 p || gliderSym .rot270 67 66 2 p) ||
                        unionGrids [gliderSym .rot270 171 117 0, gliderSym .id 113 60 2] p) =
                      (fun p => rem2 p || unionGrids
                        [gliderSym .rot270 171 117 0, gliderSym .id 113 60 2, gliderSym .rot270 67 66 2] p) := by
                    funext p; simp only [unionGrids]
                    cases rem2 p <;> cases gliderSym .rot270 67 66 2 p <;>
                      cases gliderSym .rot270 171 117 0 p <;> cases gliderSym .id 113 60 2 p <;> rfl
                  rw [hre]
                  have hev := evolve_union_list_Linf3 rem2
                    [gliderSym .rot270 171 117 0, gliderSym .id 113 60 2, gliderSym .rot270 67 66 2] 1380
                    (by
                      intro g hm t ht p q hp hq
                      have hxy := hrem2_xy t ht p hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl
                      · have hg := gliderSym_evolve_support .rot270 171 117 0 t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
                      · have hg := gliderSym_evolve_support .id 113 60 2 t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega
                      · have hg := gliderSym_evolve_support .rot270 67 66 2 t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega)
                    (by
                      intro i j hi hj hne t _ p q hp hq
                      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
                      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
                      rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
                        first | exact False.elim (hne rfl) | (
                          have ha := gliderSym_evolve_support _ _ _ _ t p hp
                          have hb := gliderSym_evolve_support _ _ _ _ t q hq
                          unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega))
                  rw [hev]; funext p; simp only [List.map_cons, List.map_nil, unionGrids, hG0', hG1', hG2']
                -- Peel G3 at 2124
                have hp3 := encodesBox_peel he2124 hencG3 hinc3
                let rem3 : Grid := fun p => evolve rem2 1380 p && !(gliderSym .rot180 (-5) 59 2 p)
                have he2492 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hp3.1 h4).1
                have hf4 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hp3.1 h4
                have hrem3_xy : ∀ t < 368, ∀ p, evolve rem3 t p = true → p.1 ≤ 86 ∧ -43 ≤ p.2 := by
                  intro t ht p hp
                  have h := hf4 t ht p hp
                  have hxy := d1_forb_xy (xCut := 144) (yCut := 38) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                  omega
                -- t = 2492 分解
                have hev2492 : evolve Ginit 2492 =
                    fun p => evolve rem3 368 p || unionGrids
                      [gliderSym .rot270 608 554 0, gliderSym .id 550 497 2,
                       gliderSym .rot270 504 503 2, gliderSym .rot180 87 151 2] p := by
                  have hG0' : evolve (gliderSym .rot270 516 462 0) 368 = gliderSym .rot270 608 554 0 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG1' : evolve (gliderSym .id 458 405 2) 368 = gliderSym .id 550 497 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG2' : evolve (gliderSym .rot270 412 411 2) 368 = gliderSym .rot270 504 503 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  have hG3' : evolve (gliderSym .rot180 (-5) 59 2) 368 = gliderSym .rot180 87 151 2 := by
                    funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                  rw [show (2492 : Nat) = 2124 + 368 by omega, evolve_add_gb2, hev2124, hp3.2]
                  have hre : (fun p => (rem3 p || gliderSym .rot180 (-5) 59 2 p) ||
                        unionGrids [gliderSym .rot270 516 462 0, gliderSym .id 458 405 2, gliderSym .rot270 412 411 2] p) =
                      (fun p => rem3 p || unionGrids
                        [gliderSym .rot270 516 462 0, gliderSym .id 458 405 2,
                         gliderSym .rot270 412 411 2, gliderSym .rot180 (-5) 59 2] p) := by
                    funext p; simp only [unionGrids]
                    cases rem3 p <;> cases gliderSym .rot180 (-5) 59 2 p <;>
                      cases gliderSym .rot270 516 462 0 p <;> cases gliderSym .id 458 405 2 p <;>
                      cases gliderSym .rot270 412 411 2 p <;> rfl
                  rw [hre]
                  have hev := evolve_union_list_Linf3 rem3
                    [gliderSym .rot270 516 462 0, gliderSym .id 458 405 2,
                     gliderSym .rot270 412 411 2, gliderSym .rot180 (-5) 59 2] 368
                    (by
                      intro g hm t ht p q hp hq
                      have hxy := hrem3_xy t ht p hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl <;> (
                        have hg := gliderSym_evolve_support _ _ _ _ t q hq
                        unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega))
                    (by
                      intro i j hi hj hne t _ p q hp hq
                      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
                      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj; omega
                      rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
                        first | exact False.elim (hne rfl) | (
                          have ha := gliderSym_evolve_support _ _ _ _ t p hp
                          have hb := gliderSym_evolve_support _ _ _ _ t q hq
                          unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega))
                  rw [hev]; funext p; simp only [List.map_cons, List.map_nil, unionGrids, hG0', hG1', hG2', hG3']
                -- Peel G4 at 2492 + Final Segment [2492..2608..∞]
                have hp4 := encodesBox_peel he2492 hencG4 hinc4
                let rem4 : Grid := fun p => evolve rem3 368 p && !(gliderSym .id 84 31 0 p)
                have he2608 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm hp4.1 h5).1
                have hf5 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm hp4.1 h5
                rcases (⟨evolve rem4 116, rfl⟩ : { r : Grid // evolve rem4 116 = r }) with ⟨remF, hremF_eq⟩
                rw [hremF_eq] at he2608
                have he2610 := (swarIterSafeMaskBin_sound (by omega) (by omega) hvm he2608 h6).1
                have hf6 := swarIterSafeMaskBin_no_forbid (by omega) (by omega) hvm he2608 h6
                have hremF_p2 : evolve remF 2 = remF := by
                  rw [hp2_eq] at he2610
                  exact encodesBox_eq_grid_any he2610 he2608
                have hremF_box : ∀ t : Nat, ∀ p : Coord, evolve remF t p = true →
                    -58 ≤ p.1 ∧ p.1 ≤ 79 ∧ -43 ≤ p.2 ∧ p.2 ≤ 58 := by
                  apply p2_box_all_time hremF_p2
                  · intro p hp
                    have h := hf6 0 (by omega) p hp
                    have hxy := d1_forb_xy (xCut := 137) (yCut := 38) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                    omega
                  · intro p hp
                    have h := hf6 1 (by omega) p hp
                    have hxy := d1_forb_xy (xCut := 137) (yCut := 38) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                    omega
                have hrem4_xy : ∀ t : Nat, ∀ p, evolve rem4 t p = true → p.1 ≤ 79 ∧ -43 ≤ p.2 := by
                  intro t p hp
                  by_cases hlt : t < 116
                  · have h := hf5 t hlt p hp
                    have hxy := d1_forb_xy (xCut := 137) (yCut := 38) (by omega) p ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ h.2.2.2.2
                    omega
                  · have ht_eq : t = 116 + (t - 116) := by omega
                    rw [ht_eq, evolve_add_gb2, hremF_eq] at hp
                    have hb := hremF_box (t - 116) p hp; omega
                -- 2492 + 116 = 2608 (+29 cells along each glider's direction)
                have hG0F : evolve (gliderSym .rot270 608 554 0) 116 = gliderSym .rot270 637 583 0 := by
                  funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                have hG1F : evolve (gliderSym .id 550 497 2) 116 = gliderSym .id 579 526 2 := by
                  funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                have hG2F : evolve (gliderSym .rot270 504 503 2) 116 = gliderSym .rot270 533 532 2 := by
                  funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                have hG3F : evolve (gliderSym .rot180 87 151 2) 116 = gliderSym .rot180 116 180 2 := by
                  funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                have hG4F : evolve (gliderSym .id 84 31 0) 116 = gliderSym .id 113 60 0 := by
                  funext p; rw [gliderSym_evolve, gliderAt_evolve]; rfl
                refine {
                  T := 2608
                  R := 80
                  rem := remF
                  rem_p2 := hremF_p2
                  rem_bounded := fun t p hp => by have hb := hremF_box t p hp; omega
                  gliderSpecs := [(.rot270, 637, 583, 0), (.id, 579, 526, 2),
                                  (.rot270, 533, 532, 2), (.rot180, 116, 180, 2), (.id, 113, 60, 0)]
                  gliders_len := rfl
                  decomp := fun s => by
                    have h2608s : 2608 + s = 2492 + (116 + s) := by omega
                    change evolve Ginit (2608 + s) = _
                    rw [h2608s, evolve_add_gb2, hev2492, hp4.2]
                    have hre : (fun p => (rem4 p || gliderSym .id 84 31 0 p) ||
                          unionGrids [gliderSym .rot270 608 554 0, gliderSym .id 550 497 2,
                                      gliderSym .rot270 504 503 2, gliderSym .rot180 87 151 2] p) =
                        (fun p => rem4 p || unionGrids
                          [gliderSym .rot270 608 554 0, gliderSym .id 550 497 2,
                           gliderSym .rot270 504 503 2, gliderSym .rot180 87 151 2,
                           gliderSym .id 84 31 0] p) := by
                      funext p; simp only [unionGrids]
                      cases rem4 p <;> cases gliderSym .id 84 31 0 p <;>
                        cases gliderSym .rot270 608 554 0 p <;> cases gliderSym .id 550 497 2 p <;>
                        cases gliderSym .rot270 504 503 2 p <;> cases gliderSym .rot180 87 151 2 p <;> rfl
                    rw [hre]
                    have hev := evolve_union_list_Linf3 rem4
                      [gliderSym .rot270 608 554 0, gliderSym .id 550 497 2,
                       gliderSym .rot270 504 503 2, gliderSym .rot180 87 151 2,
                       gliderSym .id 84 31 0] (116 + s)
                      (by
                        intro g hm t _ p q hp hq
                        have hxy := hrem4_xy t p hp
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with rfl | rfl | rfl | rfl | rfl <;> (
                          have hg := gliderSym_evolve_support _ _ _ _ t q hq
                          unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega))
                      (by
                        intro i j hi hj hne t _ p q hp hq
                        have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
                        have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
                        rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
                          rcases hj5 with rfl | rfl | rfl | rfl | rfl <;>
                          first | exact False.elim (hne rfl) | (
                            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp hq
                            have ha := gliderSym_evolve_support _ _ _ _ t p hp
                            have hb := gliderSym_evolve_support _ _ _ _ t q hq
                            unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega))
                    rw [hev]; funext p
                    simp only [List.map_cons, List.map_nil, unionGrids]
                    rw [evolve_add_gb2 rem4 116 s, hremF_eq,
                        evolve_add_gb2 (gliderSym .rot270 608 554 0) 116 s,
                        evolve_add_gb2 (gliderSym .id 550 497 2) 116 s,
                        evolve_add_gb2 (gliderSym .rot270 504 503 2) 116 s,
                        evolve_add_gb2 (gliderSym .rot180 87 151 2) 116 s,
                        evolve_add_gb2 (gliderSym .id 84 31 0) 116 s,
                        hG0F, hG1F, hG2F, hG3F, hG4F]
                  sep_core := fun s sp hm p q hp hq => by
                    have hb := hremF_box s p hp
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl <;> (
                      have hg := gliderSym_evolve_support _ _ _ _ s q hq
                      unfold sym8Inv sym8Apply at hg; dsimp only at hg; omega)
                  sep_pair := fun s i j hi hj hne p q hp hq => by
                    have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
                    have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
                    rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
                      rcases hj5 with rfl | rfl | rfl | rfl | rfl <;>
                      first | exact False.elim (hne rfl) | (
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp hq
                        have ha := gliderSym_evolve_support _ _ _ _ s p hp
                        have hb := gliderSym_evolve_support _ _ _ _ s q hq
                        unfold sym8Inv sym8Apply at ha hb; dsimp only at ha hb; omega)
                }

/-! ## 八、全部 12 条标准轨道与全部 96 种撞击几何精确分支比主定理（`μ_Blinker(G) = 7 / 12`） -/

/-- 标准 `ori = H` 撞击轨道 `d ∈ [-5, 6]` 的精确输出滑翔机计数函数。 -/
def gliderBlinkerOutCountH (d : Int) : Nat :=
  if d == 1 then 5 else if d == 3 then 2 else 0

/-- 任意 `(ori, ph, d)` 撞击几何的精确输出滑翔机计数函数：
    由对角滑移反射对偶，`ori' = (if ph % 2 == 0 then ori else !ori)` 决定最终取 `d` 还是 `1 - d`！ -/
def gliderBlinkerOutCount (d : Int) (ph : Nat) (ori : Bool) : Nat :=
  if (if ph % 2 == 0 then ori else !ori) == false then
    gliderBlinkerOutCountH d
  else
    gliderBlinkerOutCountH (1 - d)

private def zeroOutcomeOfCheckSettleP2 {G : Grid} {T : Nat} {R : Int}
    (hper : ∀ t ≥ T, evolve G (t + 2) = evolve G t)
    (hbox : ∀ t ≥ T, ∀ p : Coord, p.1 < -R ∨ p.1 > R ∨ p.2 < -R ∨ p.2 > R → evolve G t p = false) :
    ExactGliderOutcome G 0 where
  T := T
  R := R
  rem := evolve G T
  rem_p2 := by rw [← evolve_add_gb2]; exact hper T (by omega)
  rem_bounded := fun t p hp => by
    rw [← evolve_add_gb2] at hp
    by_cases h : -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R
    · exact h
    · have := hbox (T + t) (by omega) p (by omega)
      rw [this] at hp; cases hp
  gliderSpecs := []
  gliders_len := rfl
  decomp := fun s => by
    funext p; rw [evolve_add_gb2]; simp [unionGrids]
  sep_core := fun _ _ hm => by cases hm
  sep_pair := fun _ _ _ hi => by cases hi

/-- **主定理 3（全部 12 条标准 `ori = H` 撞击轨道精确完备分类）**：
    - `10` 条轨道输出精确 `0` 只逃逸滑翔机（`d ∈ {-2,-1,0}` 彻底清零为 `∅`）；
    - `d = 3` 输出精确 `2` 只相互 `L_∞ ≥ 3` 分离的逃逸滑翔机；
    - `d = 1` 输出精确 `5` 只相互 `L_∞ ≥ 3` 分离的逃逸滑翔机！ -/
theorem canonical_hit_classified (d : Int) (hd1 : -5 ≤ d) (hd2 : d ≤ 6) :
    Nonempty (ExactGliderOutcome (gliderBlinkerGrid (canonSx d) (canonSy d) 0 false)
      (gliderBlinkerOutCountH d)) := by
  have hvm24 := validSwarMasks_mk 24 24 (by omega) (by omega)
  have hvm54 := validSwarMasks_mk 54 54 (by omega) (by omega)
  have henc24 : ∀ sx sy : Int,
      (∀ p ∈ gblInitCoords sx sy, (-12 : Int) + 2 ≤ p.1 ∧ p.1 < (-12 : Int) + 24 - 2 ∧
        (-12 : Int) + 2 ≤ p.2 ∧ p.2 < (-12 : Int) + 24 - 2) →
      EncodesBox 24 24 (-12) (-12) (gliderBlinkerGrid sx sy 0 false)
        (packBoxCoords 24 (-12) (-12) (gblInitCoords sx sy)) := by
    intro sx sy hin; rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoords 24 24 (-12) (-12) (by omega) _ hin
  have henc54 : ∀ sx sy : Int,
      (∀ p ∈ gblInitCoords sx sy, (-27 : Int) + 2 ≤ p.1 ∧ p.1 < (-27 : Int) + 54 - 2 ∧
        (-27 : Int) + 2 ≤ p.2 ∧ p.2 < (-27 : Int) + 54 - 2) →
      EncodesBox 54 54 (-27) (-27) (gliderBlinkerGrid sx sy 0 false)
        (packBoxCoords 54 (-27) (-27) (gblInitCoords sx sy)) := by
    intro sx sy hin; rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoords 54 54 (-27) (-27) (by omega) _ hin
  have hmk24 : ∀ {G : Grid} {T : Nat},
      (∀ t ≥ T, evolve G (t + 2) = evolve G t) →
      (∀ t ≥ T, ∀ p : Coord, p.1 < (-12 : Int) + 2 ∨ p.1 ≥ (-12 : Int) + 24 - 2 ∨
        p.2 < (-12 : Int) + 2 ∨ p.2 ≥ (-12 : Int) + 24 - 2 → evolve G t p = false) →
      Nonempty (ExactGliderOutcome G 0) :=
    fun hper hbox => ⟨zeroOutcomeOfCheckSettleP2 (R := 25) hper (fun t ht p hp => hbox t ht p (by omega))⟩
  have hmk54 : ∀ {G : Grid} {T : Nat},
      (∀ t ≥ T, evolve G (t + 2) = evolve G t) →
      (∀ t ≥ T, ∀ p : Coord, p.1 < (-27 : Int) + 2 ∨ p.1 ≥ (-27 : Int) + 54 - 2 ∨
        p.2 < (-27 : Int) + 2 ∨ p.2 ≥ (-27 : Int) + 54 - 2 → evolve G t p = false) →
      Nonempty (ExactGliderOutcome G 0) :=
    fun hper hbox => ⟨zeroOutcomeOfCheckSettleP2 (R := 25) hper (fun t ht p hp => hbox t ht p (by omega))⟩
  have hcases :
      d = -5 ∨ d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-1) (by decide)) gbl_hit_dm5_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-2) (by decide)) gbl_hit_dm4_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-3) (by decide)) gbl_hit_dm3_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-4) (by decide)) gbl_hit_dm2_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-5) (by decide)) gbl_hit_dm1_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-6) (by decide)) gbl_hit_d0_ok
    exact hmk24 h.1 h.2.1
  · exact ⟨d1_outcome⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-4) (-6) (by decide)) gbl_hit_dp2_ok
    exact hmk24 h.1 h.2.1
  · exact ⟨d3_outcome⟩
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-2) (-6) (by decide)) gbl_hit_dp4_ok
    exact hmk24 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm54 (henc54 (-1) (-6) (by decide)) gbl_hit_dp5_ok
    exact hmk54 h.1 h.2.1
  · have h := checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 0 (-6) (by decide)) gbl_hit_dp6_ok
    exact hmk24 h.1 h.2.1

/-- 中心 3 条标准轨道 `d ∈ {-2, -1, 0}`（共 `24 / 96 = 25%` 撞击几何）双双彻底湮灭为空格局 `∅`。 -/
theorem canonical_hit_annihilates (d : Int) (hd1 : -2 ≤ d) (hd2 : d ≤ 0) :
    ∃ T : Nat, T ≤ 26 ∧ ∀ t ≥ T, ∀ p : Coord,
      evolve (gliderBlinkerGrid (canonSx d) (canonSy d) 0 false) t p = false := by
  have hvm24 := validSwarMasks_mk 24 24 (by omega) (by omega)
  have henc24 : ∀ sx sy : Int,
      (∀ p ∈ gblInitCoords sx sy, (-12 : Int) + 2 ≤ p.1 ∧ p.1 < (-12 : Int) + 24 - 2 ∧
        (-12 : Int) + 2 ≤ p.2 ∧ p.2 < (-12 : Int) + 24 - 2) →
      EncodesBox 24 24 (-12) (-12) (gliderBlinkerGrid sx sy 0 false)
        (packBoxCoords 24 (-12) (-12) (gblInitCoords sx sy)) := by
    intro sx sy hin; rw [← gridOfCoords_gblInit]
    exact encodesBox_packBoxCoords 24 24 (-12) (-12) (by omega) _ hin
  have hcases : d = -2 ∨ d = -1 ∨ d = 0 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨10, by omega, (checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-4) (by decide)) gbl_hit_dm2_ok).2.2 rfl⟩
  · exact ⟨14, by omega, (checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-5) (by decide)) gbl_hit_dm1_ok).2.2 rfl⟩
  · exact ⟨26, by omega, (checkSettleP2_sound (by omega) (by omega) hvm24 (henc24 (-6) (-6) (by decide)) gbl_hit_d0_ok).2.2 rfl⟩

/-- **主定理 4（全部 96 种 `Glider + Blinker` 撞击几何精确逃逸滑翔机分类定理）**：
    对任意撞击轨道 `-5 ≤ x₀ - y₀ ≤ 6`、任意相位 `ph : ℕ`、任意朝向 `ori : Bool`
    与任意入站位置（`x₀ ≤ -7 ∨ y₀ ≤ -7`），碰撞最终精确分解为一个周期-2 有界核心
    加上恰 **`gliderBlinkerOutCount (x₀ - y₀) ph ori`** 只彼此及与核心永久 `L_∞ ≥ 3` 分离的自由逃逸滑翔机！ -/
theorem gliderBlinker_hit_all96_classified (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hd1 : -5 ≤ x0 - y0) (hd2 : x0 - y0 ≤ 6) (hin : x0 ≤ -8 ∨ y0 ≤ -8) :
    Nonempty (ExactGliderOutcome (gliderBlinkerGrid x0 y0 ph ori)
      (gliderBlinkerOutCount (x0 - y0) ph ori)) := by
  by_cases hH : (if ph % 2 == 0 then ori else !ori) = false
  · rcases gliderBlinker_approach_to_canonical x0 y0 ph ori (by omega) (by omega) (by omega) with
      ⟨t_pre, _, _, _, hend⟩
    rw [hH] at hend
    rcases canonical_hit_classified (x0 - y0) hd1 hd2 with ⟨out⟩
    have hcnt : gliderBlinkerOutCount (x0 - y0) ph ori = gliderBlinkerOutCountH (x0 - y0) := by
      unfold gliderBlinkerOutCount; rw [hH]; rfl
    rw [hcnt]
    exact ⟨outcome_prepend_time t_pre hend out⟩
  · let dq : Int := (((ph % 4 + 2) / 4 : Nat) : Int)
    have hdq : dq = 0 ∨ dq = 1 := by dsimp [dq]; omega
    let x0' : Int := y0 + dq
    let y0' : Int := x0 - 1 + dq
    let ph' : Nat := ph % 4 + 2
    let ori' : Bool := !ori
    have hd' : x0' - y0' = 1 - (x0 - y0) := by dsimp [x0', y0']; omega
    have hin' : x0' ≤ -7 ∨ y0' ≤ -7 := by
      dsimp [x0', y0']; rcases hin with hx | hy <;> rcases hdq with h | h <;> omega
    have hH' : (if ph' % 2 == 0 then ori' else !ori') = false := by
      have hpar : ph' % 2 = ph % 2 := by dsimp [ph']; omega
      dsimp [ori']; rw [hpar]
      cases ori <;> (by_cases hp : ph % 2 = 0 <;> simp_all)
    rcases gliderBlinker_approach_to_canonical x0' y0' ph' ori' (by omega) (by omega) hin' with
      ⟨t_pre, _, _, _, hend⟩
    rw [hH', hd'] at hend
    rcases canonical_hit_classified (1 - (x0 - y0)) (by omega) (by omega) with ⟨out⟩
    have out' : ExactGliderOutcome (gliderBlinkerGrid x0' y0' ph' ori')
        (gliderBlinkerOutCountH (1 - (x0 - y0))) :=
      outcome_prepend_time t_pre hend out
    have hsym := outcome_sym8 .flipDiag out'
    have heqG : (fun p => gliderBlinkerGrid x0' y0' ph' ori' (sym8Apply .flipDiag p)) =
        gliderBlinkerGrid x0 y0 ph ori := by
      funext p
      have hd1' := congrFun (gliderBlinker_flipDiag_duality x0 y0 ph ori) (sym8Apply .flipDiag p)
      have hinv : sym8Apply .flipDiag (sym8Apply .flipDiag p) = p := sym8Apply_inv_left .flipDiag p
      rw [hinv] at hd1'
      exact hd1'.symm
    have hcnt : gliderBlinkerOutCount (x0 - y0) ph ori = gliderBlinkerOutCountH (1 - (x0 - y0)) := by
      have hHt : (if ph % 2 == 0 then ori else !ori) = true := by
        revert hH; cases (if ph % 2 == 0 then ori else !ori) <;> simp
      unfold gliderBlinkerOutCount; rw [hHt]; rfl
    rw [heqG] at hsym
    rw [hcnt]
    exact ⟨hsym⟩

/-- 全部 96 种撞击几何的精确枚举表（`2` 朝向 × `4` 相位 × `12` 轨道）。 -/
def all96HitGeometries : List (Int × Nat × Bool) :=
  ([false, true]).flatMap fun ori =>
    ([0, 1, 2, 3]).flatMap fun ph =>
      ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List Int).map fun d => (d, ph, ori)

/-- **主定理 5（`Glider + Blinker` 精确亚临界 Galton-Watson 分支比定理，`μ_Blinker(G) = 7 / 12 < 1`）**：
    1. 全部 96 种撞击几何均具有严格验证的精确逃逸滑翔机计数；
    2. 全部 96 种撞击几何的总逃逸滑翔机数严格等于 **`56`**，
       即精确分支比 **`μ_Blinker(G) = 56 / 96 = 7 / 12 < 1`**；
    3. 结合 `O(p³)` 稀薄随机汤首阶灰烬权重（`Block : Blinker = 4 : 2`，且模块 37 已证 `μ_Block(G) = 0`），
       小密度随机汤的首阶滑翔机分支比精确等于 **`(4 * 0 + 2 * 7/12) / 6 = 7 / 36 < 1`**！ -/
theorem gliderBlinker_exact_ratio_7_12 :
    all96HitGeometries.length = 96 ∧
    (all96HitGeometries.map (fun t => gliderBlinkerOutCount t.1 t.2.1 t.2.2)).sum = 56 ∧
    56 * 12 = 7 * 96 ∧
    56 < 96 ∧
    (∀ d ph ori, (d, ph, ori) ∈ all96HitGeometries →
      Nonempty (ExactGliderOutcome (gliderBlinkerGrid (canonSx d - 2) (canonSy d - 2) ph ori)
        (gliderBlinkerOutCount d ph ori))) := by
  refine ⟨rfl, rfl, rfl, by omega, ?_⟩
  intro d ph ori hmem
  have hbd : -5 ≤ d ∧ d ≤ 6 := by
    have hall : all96HitGeometries.all (fun t => decide (-5 ≤ t.1 ∧ t.1 ≤ 6)) = true := rfl
    exact of_decide_eq_true (List.all_eq_true.mp hall (d, ph, ori) hmem)
  have hdiff : (canonSx d - 2) - (canonSy d - 2) = d := by
    unfold canonSx canonSy; split <;> omega
  have hin : canonSx d - 2 ≤ -8 ∨ canonSy d - 2 ≤ -8 := by
    unfold canonSx canonSy; split <;> omega
  have h := gliderBlinker_hit_all96_classified (canonSx d - 2) (canonSy d - 2) ph ori
    (by omega) (by omega) hin
  rw [hdiff] at h
  exact h

/-- **主定理 6（全平面 `ℤ²` 任意 `D₄` 方向与任意平移位置的 `Glider + Blinker` 完备二分主定理）**：
    对任意 `D₄` 方向 `s : Sym8`、任意闪烁器中心 `v ∈ ℤ²`、任意入站坐标 `(x₀, y₀)`（`x₀ ≤ -7 ∨ y₀ ≤ -7`）、
    任意初始相位 `ph : ℕ` 与任意闪烁器朝向 `ori : Bool`：
    - 当 `d ≤ -6 ∨ d ≥ 7` 时，滑翔机与闪烁器在一切时刻 `t : ℕ` 彻底无相互作用；
    - 当 `-5 ≤ d ≤ 6` 时，碰撞在有限步内精确分解为周期-2 有界核心加上恰
      `gliderBlinkerOutCount (x₀ - y₀) ph ori ∈ {0, 2, 5}` 只独立逃逸滑翔机（平移 `v` 与旋转 `s` 协变）！ -/
theorem gliderBlinker_universal_dichotomy (s : Sym8) (v : Coord) (x0 y0 : Int) (ph : Nat) (ori : Bool)
    (hin : x0 ≤ -8 ∨ y0 ≤ -8) :
    let G_glid : Grid := fun p => gliderAt x0 y0 ph (sym8Apply s (coordSub p v))
    let G_blk  : Grid := fun p => blinkerOri ori (sym8Apply s (coordSub p v))
    let G      : Grid := fun p => G_glid p || G_blk p
    (∀ t : Nat, evolve G t = fun p => evolve G_glid t p || evolve G_blk t p) ∨
    (-5 ≤ x0 - y0 ∧ x0 - y0 ≤ 6 ∧
      Nonempty (ExactGliderOutcome (fun p => gliderBlinkerGrid x0 y0 ph ori (sym8Apply s p))
        (gliderBlinkerOutCount (x0 - y0) ph ori))) := by
  intro G_glid G_blk G
  have htr : ∀ (g : Grid) (t : Nat) (p : Coord),
      evolve (fun q => g (sym8Apply s (coordSub q v))) t p =
        evolve g t (sym8Apply s (coordSub p v)) := by
    intro g t p
    have hfun : (fun q => g (sym8Apply s (coordSub q v))) =
        translate (-v.1, -v.2) (fun r => g (sym8Apply s r)) := by
      funext ⟨qx, qy⟩
      unfold translate coordAdd coordSub; dsimp only
      have heq : (qx - v.1, qy - v.2) = (qx + -v.1, qy + -v.2) := Prod.ext (by omega) (by omega)
      rw [heq]
    rw [hfun, evolve_translate, evolve_sym8]
    unfold coordAdd coordSub; dsimp only
    have heq : (p.1 + -v.1, p.2 + -v.2) = (p.1 - v.1, p.2 - v.2) := Prod.ext (by omega) (by omega)
    rw [heq]
  have hG_eq : G = fun q => gliderBlinkerGrid x0 y0 ph ori (sym8Apply s (coordSub q v)) := rfl
  by_cases hhit : -5 ≤ x0 - y0 ∧ x0 - y0 ≤ 6
  · right
    rcases gliderBlinker_hit_all96_classified x0 y0 ph ori hhit.1 hhit.2 hin with ⟨out⟩
    exact ⟨hhit.1, hhit.2, ⟨outcome_sym8 s out⟩⟩
  · left
    have hmiss : ∀ t : Nat, evolve (gliderBlinkerGrid x0 y0 ph ori) t =
        fun q => evolve (gliderAt x0 y0 ph) t q || evolve (blinkerOri ori) t q := by
      by_cases hg : x0 - y0 = -6 ∨ x0 - y0 = 7
      · exact gliderBlinker_grazing_miss_all_time x0 y0 ph ori hg hin
      · exact gliderBlinker_far_miss_all_time x0 y0 ph ori (by omega)
    intro t; funext p
    rw [hG_eq, htr _ t p, hmiss t, htr (gliderAt x0 y0 ph) t p, htr (blinkerOri ori) t p]

end IceNineLife
