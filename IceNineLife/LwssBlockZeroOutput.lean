/-
  IceNineLife/LwssBlockZeroOutput.lean

  **全平面 `ℤ²` 轻型飞船-方块（`LWSS + Block`）碰撞零输出完备分类定理（`μ_Block(LWSS) = 0`）**
  （100% 纯核心 Lean 4 内核 `rfl` + 通用 SWAR 位板验证，零外部信任、零自定义公理）：

  继模块 38（`GliderBlockZeroOutput.lean`）证明全平面 `Glider + Block` 零逃逸飞船（`μ_Block(G) = 0`）后，
  本模块进一步对标准康威生命游戏 B3/S23 中**任意**正交方向（4 方向 / `D₄` 对称）、**任意**初始相位 `ph : ℕ`、
  **任意**轨道偏移 `y₀ ∈ ℤ`、**任意**方块位置 `v ∈ ℤ²` 的入站 `LWSS + Block` 系统建立完备分类定理：

  1. **`lwss_evolve_4` 与 `lwssAt_evolve_support`**：
     纯内核 `12×10` SWAR 验真东向轻型飞船 `LWSS` 精确满足 `evolve lwssGrid 4 = translate (-2, 0) lwssGrid`，
     并在全部 4 相位下严格支承于 `[0, 6] × [0, 4]` 内。
  2. **`lwssBlock_miss_all_time`（零擦边全轨道错失定理）**：
     与 `Glider + Block` 存在两条 `min L_∞ = 2` 擦边轨道不同，`LWSS + Block` 的全部非撞击轨道
     （`y₀ ≤ -7 ∨ y₀ ≥ 4 ∨ x₀ ≥ 4`）均对一切时刻 `t : ℕ` 满足严格 `L_∞ ≥ 3` 分离，零擦边即可解析封闭！
  3. **`lwssBlock_hit_all80_settle_zero_ships`（全部 80 种撞击几何零飞船输出主定理）**：
     覆盖全部 `4` 相位 × `2` `x`-奇偶性 × `10` 条撞击通道（`-6 ≤ y₀ ≤ 3`），经 `L_∞ ≥ 3` 逼近归约至
     20 个标准 `ph = 0` 接触初态（`cx ∈ {-8, -7}, y₀ ∈ [-6, 3]`），纯内核 `28×22` SWAR 验真全部 20 类
     均在至多 `55` 步内永久定型为 `[-10, 17] × [-10, 11]` 内的周期-2 有界灰烬，**严格输出 0 只逃逸飞船**
     （`μ_Block(LWSS) = 0`），其中 `6 / 20 = 30%`（即全部 `24 / 80` 撞击几何）双双彻底湮灭为空格局 `∅`！
  4. **`lwssBlock_universal_dichotomy`（全方向、全位置、全轨道通用二分主定理）**：
     经 `D₄` 群（`Sym8`）与平移群推广至全平面 `ℤ²` 任意方位与任意方块位置。
-/

import IceNineLife.GliderBlockZeroOutput

namespace IceNineLife

/-! ## 一、轻型飞船 `LWSS` 定义、周期-4 东移 `(+2, 0)` 与 4 相位支承界 -/

/-- 标准东向 `LWSS`（相位 0，9 活细胞，支承于 `[0, 4] × [0, 3]`）。 -/
def lwss0Coords : List Coord :=
  [(0, 0), (0, 2), (1, 3), (2, 3), (3, 0), (3, 3), (4, 1), (4, 2), (4, 3)]

def lwss1Coords : List Coord :=
  [(1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (5, 2)]

def lwss2Coords : List Coord :=
  [(1, 2), (1, 4), (2, 1), (3, 1), (4, 1), (4, 4), (5, 1), (5, 2), (5, 3)]

def lwss3Coords : List Coord :=
  [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 3), (5, 1), (5, 2), (5, 3), (6, 2)]

def lwss4Coords : List Coord :=
  [(2, 0), (2, 2), (3, 3), (4, 3), (5, 0), (5, 3), (6, 1), (6, 2), (6, 3)]

def lwssGrid : Grid := gridOfCoords lwss0Coords
def lwssPhase (ph : Nat) : Grid := evolve lwssGrid (ph % 4)
def lwssAt (x0 y0 : Int) (ph : Nat) : Grid := translate (-x0, -y0) (lwssPhase ph)

/-- `LWSS + Block` 合成初始格局（方块固定于 `{(0,0),(1,0),(0,1),(1,1)}`）。 -/
def lwssBlockGrid (x0 y0 : Int) (ph : Nat) : Grid :=
  fun p => lwssAt x0 y0 ph p || block2x2Grid p

private def lwssAct12 : Nat := mkActiveMask 12 10
private def lwssBrd12 : Nat := mkInnerBorderMask 12 10

private theorem lwss_swar_step1_ok :
    swarIterSafe 12 lwssAct12 lwssBrd12 1 (packBoxCoords 12 (-2) (-2) lwss0Coords) =
      some (packBoxCoords 12 (-2) (-2) lwss1Coords) := rfl

private theorem lwss_swar_step2_ok :
    swarIterSafe 12 lwssAct12 lwssBrd12 2 (packBoxCoords 12 (-2) (-2) lwss0Coords) =
      some (packBoxCoords 12 (-2) (-2) lwss2Coords) := rfl

private theorem lwss_swar_step3_ok :
    swarIterSafe 12 lwssAct12 lwssBrd12 3 (packBoxCoords 12 (-2) (-2) lwss0Coords) =
      some (packBoxCoords 12 (-2) (-2) lwss3Coords) := rfl

private theorem lwss_swar_step4_ok :
    swarIterSafe 12 lwssAct12 lwssBrd12 4 (packBoxCoords 12 (-2) (-2) lwss0Coords) =
      some (packBoxCoords 12 (-2) (-2) lwss4Coords) := rfl

private theorem lwss_enc0 :
    EncodesBox 12 10 (-2) (-2) lwssGrid (packBoxCoords 12 (-2) (-2) lwss0Coords) :=
  encodesBox_packBoxCoords 12 10 (-2) (-2) (by omega) lwss0Coords (fun p hp => by
    have h := List.all_eq_true.mp (by decide : lwss0Coords.all (fun q =>
      decide (-2 + 2 ≤ q.1 ∧ q.1 < -2 + (12 : Int) - 2 ∧ -2 + 2 ≤ q.2 ∧ q.2 < -2 + (10 : Int) - 2)) = true) p hp
    exact of_decide_eq_true h)

private theorem lwss_enc_of_list (L : List Coord)
    (hall : L.all (fun q => decide (-2 + 2 ≤ q.1 ∧ q.1 < -2 + (12 : Int) - 2 ∧
                                    -2 + 2 ≤ q.2 ∧ q.2 < -2 + (10 : Int) - 2)) = true) :
    EncodesBox 12 10 (-2) (-2) (gridOfCoords L) (packBoxCoords 12 (-2) (-2) L) :=
  encodesBox_packBoxCoords 12 10 (-2) (-2) (by omega) L (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hall p hp))

private theorem lwss_evolve1_eq : evolve lwssGrid 1 = gridOfCoords lwss1Coords := by
  have h1 := swarIterSafe_sound (by omega) (by omega) (validSwarMasks_mk 12 10 (by omega) (by omega))
    1 _ _ lwssGrid lwss_enc0 lwss_swar_step1_ok
  exact encodesBox_eq_grid_any h1 (lwss_enc_of_list lwss1Coords (by decide))

private theorem lwss_evolve2_eq : evolve lwssGrid 2 = gridOfCoords lwss2Coords := by
  have h1 := swarIterSafe_sound (by omega) (by omega) (validSwarMasks_mk 12 10 (by omega) (by omega))
    2 _ _ lwssGrid lwss_enc0 lwss_swar_step2_ok
  exact encodesBox_eq_grid_any h1 (lwss_enc_of_list lwss2Coords (by decide))

private theorem lwss_evolve3_eq : evolve lwssGrid 3 = gridOfCoords lwss3Coords := by
  have h1 := swarIterSafe_sound (by omega) (by omega) (validSwarMasks_mk 12 10 (by omega) (by omega))
    3 _ _ lwssGrid lwss_enc0 lwss_swar_step3_ok
  exact encodesBox_eq_grid_any h1 (lwss_enc_of_list lwss3Coords (by decide))

/-- 东向 `LWSS` 精确满足 4 步东移 2 格。 -/
theorem lwss_evolve_4 : evolve lwssGrid 4 = translate (-2, 0) lwssGrid := by
  have h1 := swarIterSafe_sound (by omega) (by omega) (validSwarMasks_mk 12 10 (by omega) (by omega))
    4 _ _ lwssGrid lwss_enc0 lwss_swar_step4_ok
  have heq : evolve lwssGrid 4 = gridOfCoords lwss4Coords :=
    encodesBox_eq_grid_any h1 (lwss_enc_of_list lwss4Coords (by decide))
  rw [heq]
  funext ⟨x, y⟩
  unfold lwssGrid translate coordAdd gridOfCoords lwss4Coords lwss0Coords
  dsimp only
  apply decide_eq_decide.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor <;> (rintro (h | h | h | h | h | h | h | h | h) <;>
    first | (left; omega) | (right; left; omega) | (right; right; left; omega)
          | (right; right; right; left; omega) | (right; right; right; right; left; omega)
          | (right; right; right; right; right; left; omega)
          | (right; right; right; right; right; right; left; omega)
          | (right; right; right; right; right; right; right; left; omega)
          | (right; right; right; right; right; right; right; right; omega))

private theorem evolve_add_lb (g : Grid) (a b : Nat) : evolve g (a + b) = evolve (evolve g a) b := by
  induction b with
  | zero => rfl
  | succ k ih => change step (evolve g (a + k)) = step (evolve (evolve g a) k); rw [ih]

private theorem evolve_translate_lb (v : Coord) (g : Grid) (t : Nat) :
    evolve (translate v g) t = translate v (evolve g t) := by
  funext p; exact evolve_translate v g t p

private theorem translate_add_lb (u v : Coord) (g : Grid) :
    translate u (translate v g) = translate (coordAdd u v) g := by
  funext ⟨x, y⟩; unfold translate coordAdd; congr 1; apply Prod.ext <;> omega

/-- 全部 4 相位 `LWSS` 的统一紧致支承界：`0 ≤ x ≤ 6 ∧ 0 ≤ y ≤ 4`。 -/
theorem lwssPhase_support (ph : Nat) (p : Coord) (hp : lwssPhase ph p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4 := by
  unfold lwssPhase at hp
  have hm : ph % 4 = 0 ∨ ph % 4 = 1 ∨ ph % 4 = 2 ∨ ph % 4 = 3 := by omega
  rcases p with ⟨x, y⟩
  rcases hm with h | h | h | h <;> rw [h] at hp
  · have hmem : (x, y) ∈ lwss0Coords := of_decide_eq_true hp
    simp only [lwss0Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [lwss_evolve1_eq] at hp
    have hmem : (x, y) ∈ lwss1Coords := of_decide_eq_true hp
    simp only [lwss1Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [lwss_evolve2_eq] at hp
    have hmem : (x, y) ∈ lwss2Coords := of_decide_eq_true hp
    simp only [lwss2Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [lwss_evolve3_eq] at hp
    have hmem : (x, y) ∈ lwss3Coords := of_decide_eq_true hp
    simp only [lwss3Coords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem lwss_evolve_4k : ∀ k : Nat,
    evolve lwssGrid (4 * k) = translate (-2 * (k : Int), 0) lwssGrid
  | 0 => by
    funext ⟨x, y⟩; simp [evolve, translate, coordAdd]
  | k + 1 => by
    have hsplit : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [hsplit, evolve_add_lb, lwss_evolve_4k k, evolve_translate_lb, lwss_evolve_4, translate_add_lb]
    congr 1; unfold coordAdd; apply Prod.ext <;> omega

theorem lwss_evolve_decomp (t : Nat) :
    evolve lwssGrid t = translate (-2 * ((t / 4 : Nat) : Int), 0) (lwssPhase t) := by
  have hsp : t = 4 * (t / 4) + t % 4 := by omega
  conv => lhs; rw [hsp]
  rw [evolve_add_lb, lwss_evolve_4k (t / 4), evolve_translate_lb]
  rfl

theorem lwssAt_evolve (x0 y0 : Int) (ph t : Nat) :
    evolve (lwssAt x0 y0 ph) t =
      lwssAt (x0 + 2 * (((ph % 4 + t) / 4 : Nat) : Int)) y0 (ph % 4 + t) := by
  unfold lwssAt lwssPhase
  rw [evolve_translate_lb, ← evolve_add_lb, lwss_evolve_decomp (ph % 4 + t), translate_add_lb]
  unfold lwssPhase
  congr 1; unfold coordAdd; apply Prod.ext <;> omega

theorem lwssAt_evolve_support (x0 y0 : Int) (ph t : Nat) (p : Coord)
    (hp : evolve (lwssAt x0 y0 ph) t p = true) :
    x0 + 2 * (((ph % 4 + t) / 4 : Nat) : Int) ≤ p.1 ∧
    p.1 ≤ x0 + 2 * (((ph % 4 + t) / 4 : Nat) : Int) + 6 ∧
    y0 ≤ p.2 ∧ p.2 ≤ y0 + 4 := by
  rw [lwssAt_evolve] at hp
  unfold lwssAt translate coordAdd at hp
  have hs := lwssPhase_support (ph % 4 + t) _ hp
  dsimp only at hs
  omega

/-! ## 二、零擦边全轨道永久错失定理（`y₀ ≤ -7 ∨ y₀ ≥ 4 ∨ x₀ ≥ 4`） -/

/-- **主定理 1（全部非撞击轨道永久错失定理 — 无擦边通道）**：
    只要 `y₀ ≤ -7`、`y₀ ≥ 4` 或 `x₀ ≥ 4`，无论初始相位 `ph : ℕ` 取何值，
    东向 `LWSS` 在一切时刻 `t : ℕ` 与方块保持 `L_∞ ≥ 3`，永不发生相互作用！ -/
theorem lwssBlock_miss_all_time (x0 y0 : Int) (ph : Nat)
    (hmiss : y0 ≤ -7 ∨ y0 ≥ 4 ∨ x0 ≥ 4) :
    ∀ t : Nat, evolve (lwssBlockGrid x0 y0 ph) t =
      fun p => evolve (lwssAt x0 y0 ph) t p || block2x2Grid p := by
  intro t
  have h := evolve_union_of_Linf3 (lwssAt x0 y0 ph) block2x2Grid t (by
    intro k _ p q hp hq
    rw [block2x2_evolve] at hq
    have hsL := lwssAt_evolve_support x0 y0 ph k p hp
    have hsB := block2x2Grid_support q hq
    rcases hmiss with hy1 | hy2 | hx
    · right; omega
    · right; omega
    · left; omega)
  rw [block2x2_evolve] at h
  exact h

/-! ## 三、全部 80 种撞击几何的 `L_∞ ≥ 3` 规范逼近归约（归约为 20 个 `ph = 0` 初态） -/

/-- 依 `x` 坐标奇偶性选定的规范 `ph = 0` 起点：`x` 为偶取 `-8`，为奇取 `-7`。 -/
def lwssCanonX (x : Int) : Int :=
  if x % 2 = 0 then -8 else -7

theorem lwssBlock_approach_to_canonical (x0 y0 : Int) (ph : Nat) (hx0 : x0 ≤ -9) :
    ∃ t_pre : Nat, ∃ cx : Int, (cx = -8 ∨ cx = -7) ∧
      evolve (lwssBlockGrid x0 y0 ph) t_pre = lwssBlockGrid cx y0 0 := by
  let r : Nat := (4 - ph % 4) % 4
  let x1 : Int := x0 + if ph % 4 = 0 then 0 else 2
  have hx1_le : x1 ≤ -7 := by
    dsimp only [x1]; split <;> omega
  let cx : Int := lwssCanonX x1
  have hcx_cases : cx = -8 ∨ cx = -7 := by
    dsimp only [cx, lwssCanonX]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcx_mod : (cx - x1) % 2 = 0 := by
    dsimp only [cx, lwssCanonX]
    split <;> rename_i hm <;> omega
  have hcx_ge : x1 ≤ cx := by
    dsimp only [cx, lwssCanonX]
    split <;> rename_i hm <;> omega
  let k : Nat := ((cx - x1) / 2).toNat
  have hk_eq : x1 + 2 * (k : Int) = cx := by
    dsimp only [k]; omega
  let t_pre : Nat := r + 4 * k
  refine ⟨t_pre, cx, hcx_cases, ?_⟩
  have hsep : ∀ s < t_pre, ∀ p q : Coord,
      evolve (lwssAt x0 y0 ph) s p = true →
      evolve block2x2Grid s q = true →
      p.1 - q.1 ≥ 3 ∨ q.1 - p.1 ≥ 3 ∨ p.2 - q.2 ≥ 3 ∨ q.2 - p.2 ≥ 3 := by
    intro s hs p q hp hq
    rw [block2x2_evolve] at hq
    have hsL := lwssAt_evolve_support x0 y0 ph s p hp
    have hsB := block2x2Grid_support q hq
    right; left
    -- 无论 s < t_pre 取何值，都有 (ph % 4 + s) / 4 足够小使得 p.1 ≤ -3，从而 q.1 - p.1 ≥ 3！
    have hdiv_le : x0 + 2 * (((ph % 4 + s) / 4 : Nat) : Int) + 6 ≤ -3 := by
      have hm : ph % 4 = 0 ∨ ph % 4 = 1 ∨ ph % 4 = 2 ∨ ph % 4 = 3 := by omega
      rcases hm with h0 | h1 | h2 | h3
      · have hr0 : r = 0 := by dsimp only [r]; omega
        have hx10 : x1 = x0 := by dsimp only [x1]; simp [h0]
        omega
      · have hr3 : r = 3 := by dsimp only [r]; omega
        have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h1]
        omega
      · have hr2 : r = 2 := by dsimp only [r]; omega
        have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h2]
        omega
      · have hr1 : r = 1 := by dsimp only [r]; omega
        have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h3]
        omega
    omega
  have hev := evolve_union_of_Linf3 (lwssAt x0 y0 ph) block2x2Grid t_pre hsep
  unfold lwssBlockGrid
  rw [hev, block2x2_evolve, lwssAt_evolve]
  have hmod0 : (ph % 4 + t_pre) % 4 = 0 := by
    dsimp only [t_pre, r]; omega
  have hpos_eq : x0 + 2 * (((ph % 4 + t_pre) / 4 : Nat) : Int) = cx := by
    have hm : ph % 4 = 0 ∨ ph % 4 = 1 ∨ ph % 4 = 2 ∨ ph % 4 = 3 := by omega
    rcases hm with h0 | h1 | h2 | h3
    · have hr0 : r = 0 := by dsimp only [r]; omega
      have hx10 : x1 = x0 := by dsimp only [x1]; simp [h0]
      dsimp only [t_pre]; omega
    · have hr3 : r = 3 := by dsimp only [r]; omega
      have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h1]
      dsimp only [t_pre]; omega
    · have hr2 : r = 2 := by dsimp only [r]; omega
      have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h2]
      dsimp only [t_pre]; omega
    · have hr1 : r = 1 := by dsimp only [r]; omega
      have hx12 : x1 = x0 + 2 := by dsimp only [x1]; simp [h3]
      dsimp only [t_pre]; omega
  have hph_eq : lwssAt cx y0 (ph % 4 + t_pre) = lwssAt cx y0 0 := by
    unfold lwssAt lwssPhase; rw [hmod0]
  rw [hpos_eq, hph_eq]

/-! ## 四、20 个标准接触初态的纯内核 `28×22` SWAR 定型验证 -/

private def lwssHitAct28 : Nat := mkActiveMask 28 22
private def lwssHitBrd28 : Nat := mkInnerBorderMask 28 22

private def lwssHitCoords (cx y0 : Int) : List Coord :=
  (lwss0Coords.map fun p => (p.1 + cx, p.2 + y0)) ++ block2x2Coords

private def packLwssHit28 (cx y0 : Int) : Nat :=
  packBoxCoords 28 (-10) (-10) (lwssHitCoords cx y0)

private theorem gridOfCoords_lwssHitCoords (cx y0 : Int) :
    gridOfCoords (lwssHitCoords cx y0) = lwssBlockGrid cx y0 0 := by
  funext ⟨x, y⟩
  unfold lwssHitCoords lwssBlockGrid lwssAt lwssPhase block2x2Grid lwssGrid
    translate coordAdd gridOfCoords evolve
  dsimp only
  rw [← Bool.decide_or]
  apply decide_eq_decide.mpr
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨⟨ax, ay⟩, hmem, heq⟩ | hb)
    · left
      simp only [Prod.mk.injEq] at heq
      have hcoord : (x + -cx, y + -y0) = (ax, ay) := Prod.ext (by omega) (by omega)
      rw [hcoord]; exact hmem
    · exact Or.inr hb
  · rintro (hl | hb)
    · left
      refine ⟨(x + -cx, y + -y0), hl, Prod.ext (by omega) (by omega)⟩
    · exact Or.inr hb

-- 全部 20 个标准接触初态（cx ∈ {-8, -7}, y0 ∈ [-6, 3]）的纯内核 `rfl` SWAR 验真！
private theorem lwssHit_e_m6_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 16 (packLwssHit28 (-8) (-6)) false = true := rfl
private theorem lwssHit_e_m5_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 10 (packLwssHit28 (-8) (-5)) true  = true := rfl
private theorem lwssHit_e_m4_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 11 (packLwssHit28 (-8) (-4)) false = true := rfl
private theorem lwssHit_e_m3_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 10 (packLwssHit28 (-8) (-3)) false = true := rfl
private theorem lwssHit_e_m2_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 15 (packLwssHit28 (-8) (-2)) false = true := rfl
private theorem lwssHit_e_m1_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 11 (packLwssHit28 (-8) (-1)) false = true := rfl
private theorem lwssHit_e_0_ok  : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 13 (packLwssHit28 (-8)   0)  true  = true := rfl
private theorem lwssHit_e_p1_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  8 (packLwssHit28 (-8)   1)  true  = true := rfl
private theorem lwssHit_e_p2_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 11 (packLwssHit28 (-8)   2)  false = true := rfl
private theorem lwssHit_e_p3_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 55 (packLwssHit28 (-8)   3)  false = true := rfl

private theorem lwssHit_o_m6_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 53 (packLwssHit28 (-7) (-6)) false = true := rfl
private theorem lwssHit_o_m5_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  9 (packLwssHit28 (-7) (-5)) false = true := rfl
private theorem lwssHit_o_m4_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  6 (packLwssHit28 (-7) (-4)) true  = true := rfl
private theorem lwssHit_o_m3_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 11 (packLwssHit28 (-7) (-3)) true  = true := rfl
private theorem lwssHit_o_m2_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  9 (packLwssHit28 (-7) (-2)) false = true := rfl
private theorem lwssHit_o_m1_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 13 (packLwssHit28 (-7) (-1)) false = true := rfl
private theorem lwssHit_o_0_ok  : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  8 (packLwssHit28 (-7)   0)  false = true := rfl
private theorem lwssHit_o_p1_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  9 (packLwssHit28 (-7)   1)  false = true := rfl
private theorem lwssHit_o_p2_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28  8 (packLwssHit28 (-7)   2)  true  = true := rfl
private theorem lwssHit_o_p3_ok : checkSettleP2 28 lwssHitAct28 lwssHitBrd28 14 (packLwssHit28 (-7)   3)  false = true := rfl

private theorem lwssHit_canonical_settles (cx y0 : Int)
    (hcx : cx = -8 ∨ cx = -7) (hy1 : -6 ≤ y0) (hy2 : y0 ≤ 3) :
    ∃ T : Nat, T ≤ 55 ∧
      (∀ t ≥ T, evolve (lwssBlockGrid cx y0 0) (t + 2) = evolve (lwssBlockGrid cx y0 0) t) ∧
      (∀ t ≥ T, ∀ p : Coord, p.1 < -10 ∨ p.1 > 17 ∨ p.2 < -10 ∨ p.2 > 11 →
        evolve (lwssBlockGrid cx y0 0) t p = false) ∧
      (((cx = -8 ∧ (y0 = -5 ∨ y0 = 0 ∨ y0 = 1)) ∨ (cx = -7 ∧ (y0 = -4 ∨ y0 = -3 ∨ y0 = 2))) →
        ∀ t ≥ T, ∀ p : Coord, evolve (lwssBlockGrid cx y0 0) t p = false) := by
  have hvm := validSwarMasks_mk 28 22 (by omega) (by omega)
  have henc : ∀ a b : Int,
      (lwssHitCoords a b).all (fun p => decide (-10 + 2 ≤ p.1 ∧ p.1 < -10 + (28 : Int) - 2 ∧
                                                -10 + 2 ≤ p.2 ∧ p.2 < -10 + (22 : Int) - 2)) = true →
      EncodesBox 28 22 (-10) (-10) (lwssBlockGrid a b 0) (packLwssHit28 a b) := by
    intro a b hall
    rw [← gridOfCoords_lwssHitCoords]
    exact encodesBox_packBoxCoords 28 22 (-10) (-10) (by omega) (lwssHitCoords a b)
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp hall p hp))
  have hbox : ∀ {G : Grid} {T : Nat},
      (∀ t ≥ T, ∀ p : Coord, (p.1 < -10 + 2 ∨ p.1 ≥ -10 + (28 : Int) - 2 ∨ p.2 < -10 + 2 ∨ p.2 ≥ -10 + (22 : Int) - 2) →
        evolve G t p = false) →
      (∀ t ≥ T, ∀ p : Coord, p.1 < -10 ∨ p.1 > 17 ∨ p.2 < -10 ∨ p.2 > 11 → evolve G t p = false) := by
    intro G T h t ht p hp; exact h t ht p (by omega)
  have hyc : y0 = -6 ∨ y0 = -5 ∨ y0 = -4 ∨ y0 = -3 ∨ y0 = -2 ∨
             y0 = -1 ∨ y0 = 0 ∨ y0 = 1 ∨ y0 = 2 ∨ y0 = 3 := by omega
  rcases hcx with rfl | rfl
  · rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-6) (by decide)) lwssHit_e_m6_ok
      exact ⟨16, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-5) (by decide)) lwssHit_e_m5_ok
      exact ⟨10, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-4) (by decide)) lwssHit_e_m4_ok
      exact ⟨11, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-3) (by decide)) lwssHit_e_m3_ok
      exact ⟨10, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-2) (by decide)) lwssHit_e_m2_ok
      exact ⟨15, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) (-1) (by decide)) lwssHit_e_m1_ok
      exact ⟨11, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) 0 (by decide)) lwssHit_e_0_ok
      exact ⟨13, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) 1 (by decide)) lwssHit_e_p1_ok
      exact ⟨8, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) 2 (by decide)) lwssHit_e_p2_ok
      exact ⟨11, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-8) 3 (by decide)) lwssHit_e_p3_ok
      exact ⟨55, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
  · rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-6) (by decide)) lwssHit_o_m6_ok
      exact ⟨53, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-5) (by decide)) lwssHit_o_m5_ok
      exact ⟨9, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-4) (by decide)) lwssHit_o_m4_ok
      exact ⟨6, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-3) (by decide)) lwssHit_o_m3_ok
      exact ⟨11, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-2) (by decide)) lwssHit_o_m2_ok
      exact ⟨9, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) (-1) (by decide)) lwssHit_o_m1_ok
      exact ⟨13, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) 0 (by decide)) lwssHit_o_0_ok
      exact ⟨8, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) 1 (by decide)) lwssHit_o_p1_ok
      exact ⟨9, by omega, h.1, hbox h.2.1, fun hc => by omega⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) 2 (by decide)) lwssHit_o_p2_ok
      exact ⟨8, by omega, h.1, hbox h.2.1, fun _ => h.2.2 rfl⟩
    · have h := checkSettleP2_sound (by omega) (by omega) hvm (henc (-7) 3 (by decide)) lwssHit_o_p3_ok
      exact ⟨14, by omega, h.1, hbox h.2.1, fun hc => by omega⟩

/-- **主定理 2（全部 80 种 `LWSS + Block` 撞击几何零逃逸飞船定理，`μ_Block(LWSS) = 0`）**：
    对任意撞击通道 `-6 ≤ y₀ ≤ 3`、任意相位 `ph : ℕ` 与任意入站起点 `x₀ ≤ -9`，
    `LWSS + Block` 必在有限步 `T` 后永久锁死于 `[-10, 17] × [-10, 11]` 内的周期-2 有界灰烬，
    **严格输出 0 只逃逸滑翔机或飞船**！ -/
theorem lwssBlock_hit_all80_settle_zero_ships (x0 y0 : Int) (ph : Nat)
    (hy1 : -6 ≤ y0) (hy2 : y0 ≤ 3) (hx0 : x0 ≤ -9) :
    ∃ T : Nat,
      (∀ t ≥ T, evolve (lwssBlockGrid x0 y0 ph) (t + 2) = evolve (lwssBlockGrid x0 y0 ph) t) ∧
      (∀ t ≥ T, ∀ p : Coord, p.1 < -10 ∨ p.1 > 17 ∨ p.2 < -10 ∨ p.2 > 11 →
        evolve (lwssBlockGrid x0 y0 ph) t p = false) := by
  rcases lwssBlock_approach_to_canonical x0 y0 ph hx0 with ⟨t_pre, cx, hcx, hend⟩
  rcases lwssHit_canonical_settles cx y0 hcx hy1 hy2 with ⟨T0, _, hper, hbox, _⟩
  refine ⟨t_pre + T0, ?_, ?_⟩
  · intro t ht
    have h1 : t = t_pre + (t - t_pre) := by omega
    have h2 : t + 2 = t_pre + ((t - t_pre) + 2) := by omega
    rw [h2, evolve_add_lb, hend, hper (t - t_pre) (by omega), ← hend, ← evolve_add_lb, ← h1]
  · intro t ht p hp
    have h1 : t = t_pre + (t - t_pre) := by omega
    rw [h1, evolve_add_lb, hend]
    exact hbox (t - t_pre) (by omega) p hp

/-! ## 五、全方向、全位置、全轨道通用二分主定理（`D₄` + 平移群） -/

/-- **主定理 3（全平面 `ℤ²` `LWSS + Block` 完整二分定理）**：
    对任意 `D₄` 刚体变换 `s : Sym8`（覆盖东/西/南/北 4 飞行方向与镜像）、任意方块平移 `v ∈ ℤ²`、
    任意入站坐标 `(x₀, y₀)`（`x₀ ≤ -9`）与任意相位 `ph : ℕ`：
    - 要么 `LWSS` 永久错失方块（`y₀ ≤ -7 ∨ y₀ ≥ 4`，一切时刻 `t : ℕ` 零相互作用）；
    - 要么碰撞在有限步内永久定型为以 `v` 为中心、半径 `≤ 17` 的周期-2 有界灰烬（零逃逸飞船，`μ_Block(LWSS) = 0`）！ -/
theorem lwssBlock_universal_dichotomy (s : Sym8) (v : Coord) (x0 y0 : Int) (ph : Nat)
    (hx0 : x0 ≤ -9) :
    let G_lwss : Grid := fun p => lwssAt x0 y0 ph (sym8Apply s (coordSub p v))
    let G_blk  : Grid := fun p => block2x2Grid (sym8Apply s (coordSub p v))
    let G      : Grid := fun p => G_lwss p || G_blk p
    (∀ t : Nat, evolve G t = fun p => evolve G_lwss t p || G_blk p) ∨
    (∃ T : Nat,
      (∀ t ≥ T, evolve G (t + 2) = evolve G t) ∧
      (∀ t ≥ T, ∀ p : Coord,
        p.1 - v.1 < -17 ∨ p.1 - v.1 > 17 ∨ p.2 - v.2 < -17 ∨ p.2 - v.2 > 17 →
        evolve G t p = false)) := by
  intro G_lwss G_blk G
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
  have hG_eq : G = fun q => lwssBlockGrid x0 y0 ph (sym8Apply s (coordSub q v)) := rfl
  by_cases hhit : -6 ≤ y0 ∧ y0 ≤ 3
  · right
    rcases lwssBlock_hit_all80_settle_zero_ships x0 y0 ph hhit.1 hhit.2 hx0 with ⟨T, hper, hbox⟩
    refine ⟨T, ?_, ?_⟩
    · intro t ht; funext p
      rw [hG_eq, htr _ (t + 2) p, htr _ t p, hper t ht]
    · intro t ht p hp
      rw [hG_eq, htr _ t p]
      apply hbox t ht
      cases s <;> unfold sym8Apply coordSub at * <;> dsimp only at * <;> omega
  · left
    have hmiss := lwssBlock_miss_all_time x0 y0 ph (by omega)
    intro t; funext p
    rw [hG_eq, htr _ t p, hmiss t, htr (lwssAt x0 y0 ph) t p]

end IceNineLife
