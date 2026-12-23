/-
  IceNineLife/DeadCoreAndObliteration.lean

  永久死核（D）、可重燃性（R）、黑洞模式（B）与超稳定构型（S）的精确逻辑关系，
  以及 5 细胞滑翔机（Glider）与 1 步高度≤1（及宽度≤1）盲湮灭三明治的 Lean 4 形式化：

  1. 严格区分单向蕴含与充要条件：
     - `blackHole_implies_dense_uniform_dead_core`（强化版 Baire 纲定理：B → 稠密永久死核 D）；
     - `reignitable_all_refutes_blackHole`（单向充分条件：R → ¬B）；
     - `hollowShield_implies_deadCore_and_no_blackHole`（若 B3/S23 存在带死核的空心超稳定盾牌，
       则同时满足 D ∧ ¬B）；
     - `isotropicCA_deadCore_not_implies_blackHole`（显式构造满足平移不变、D₄ 各向同性与
       全一致 3×3 邻域必灭的二维 Moore 邻域元胞自动机，严格证明一般理论中 D ⇏ B）；
  2. 在标准 B3/S23 中完整形式化 5 细胞滑翔机（`gliderGrid`）及其 4 代对角移位 `(1, -1)`；
  3. `deadCore_finiteSupport_never_dies`：任何能强制哪怕单格 `(0,0)` 在某时刻后永久死亡的
     有限构型（D），其任何有限支撑扩张都不可能在有限步内全灭！
  4. 1 步盲湮灭三明治定理（`step_sandwich110_all_false`）：任意无限长高度 ≤ 1（及宽度 ≤ 1）
     构型嵌入 `110110 / 111111 / 111111 / P / 111111 / 111111 / 110110` 后在 **1 步内全平面归零**！
     由此严格证出：
     - `no_height1_superstable_pattern` / `no_width1_superstable_pattern`（高度/宽度≤1 无超稳定构型）；
     - `height1_reignitable` / `width1_reignitable`（高度/宽度≤1 全部满足任意晚时刻重燃性 R）；
     - `no_height1_deadCore` / `no_width1_deadCore`（高度/宽度≤1 不存在永久死核 D）。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.Density
import IceNineLife.BlackHoleSuperstable
import IceNineLife.BlackHoleObstructions

namespace IceNineLife

/-! ### 第一部分：永久死核（D）、可重燃性（R）与黑洞模式（B）的精确逻辑分离 -/

/-- 统一永久死核（性质 D）：有限构型 `seed` 强制盒 `[-K, K]²` 在所有 `t ≥ T` 与一切外部背景下永久死亡。 -/
def IsUniformDeadCore (seed : FiniteSeed) (T K : Nat) : Prop :=
  ∀ c : Grid, MatchesSeed seed c →
    ∀ t : Nat, t ≥ T → ∀ p : Coord, InBox K p → evolve c t p = false

/-- 原点任意晚时刻可重燃性（性质 R）：对任意时刻 `T`，存在匹配 `seed` 的外部背景使 `(0, 0)` 在某 `t ≥ T` 存活。 -/
def IsReignitable (seed : FiniteSeed) : Prop :=
  ∀ T : Nat, ∃ c : Grid, MatchesSeed seed c ∧ ∃ t : Nat, t ≥ T ∧ evolve c t (0, 0) = true

/-- `IsReignitable seed` 严格等价于 `seed` 不是原点 `(0, 0)` 的永久死核（即 `R ↔ ¬D`）。 -/
theorem isReignitable_iff_not_deadCore (seed : FiniteSeed) :
    IsReignitable seed ↔ ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 := by
  constructor
  · rintro hR ⟨T, hD⟩
    rcases hR T with ⟨c, hc, t, ht, hlive⟩
    have hdead : evolve c t (0, 0) = false :=
      hD c hc t ht (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    rw [hdead] at hlive
    cases hlive
  · intro hnotD T
    exact Classical.byContradiction fun hno =>
      hnotD ⟨T, fun c hc t ht p hp => by
        have hp0 : p = (0, 0) := by
          rcases p with ⟨px, py⟩
          rcases hp with ⟨a, b, c1, d⟩
          apply Prod.ext <;> omega
        subst hp0
        cases hval : evolve c t (0, 0) with
        | false => rfl
        | true => exact False.elim (hno ⟨c, hc, t, ht, hval⟩)⟩

/-- **强化版 Baire 纲定理（稠密永久死核：B → D_dense）**：
    若 `seed` 是黑洞模式，则对 `seed` 的**任意**有限扩张 `ext` 及任意半径 `K`，
    必存在进一步有限扩张 `boxSeed R' base`（匹配 `ext`）与统一时刻 `T`，
    使得 `IsUniformDeadCore (boxSeed R' base) T K` 成立。 -/
theorem blackHole_implies_dense_uniform_dead_core {seed ext : FiniteSeed}
    (hbh : IsBlackHolePattern seed)
    (hext : ∀ c : Grid, MatchesSeed ext c → MatchesSeed seed c)
    (K : Nat) :
    ∃ (R' : Nat) (base : Grid) (T : Nat),
      MatchesSeed ext base ∧
      (∀ p ∈ ext.domain, InBox R' p) ∧
      IsUniformDeadCore (boxSeed R' base) T K := by
  have hbh_ext : IsBlackHolePattern ext := fun c hc => hbh c (hext c hc)
  exact blackHole_has_uniform_dead_core hbh_ext K

/-- **单向充分条件（R → ¬B）**：
    若一切有限构型均满足原点可重燃性 `IsReignitable`，则标准 B3/S23 中不存在任何对抗性黑洞模式。
    （注：这是严格的单向充分条件而非等价关系；反方向 `D → B` 在一般理论中不成立，见下方分离定理。） -/
theorem reignitable_all_refutes_blackHole
    (hR : ∀ seed : FiniteSeed, IsReignitable seed) :
    ¬ ∃ seed : FiniteSeed, IsBlackHolePattern seed := by
  rintro ⟨seed, hbh⟩
  rcases blackHole_has_uniform_dead_core hbh 0 with ⟨R', base, T, _, _, hD⟩
  exact (isReignitable_iff_not_deadCore (boxSeed R' base)).mp (hR (boxSeed R' base)) ⟨T, hD⟩

/-- 空心超稳定死核盾牌：既强制原点 `(0, 0)` 在 `t ≥ T` 永久死亡（满足 D），
    同时自身又是超稳定构型（每次演化均永久保留至少一个活细胞）。 -/
def IsHollowDeadCoreShield (seed : FiniteSeed) (T : Nat) : Prop :=
  IsUniformDeadCore seed T 0 ∧ IsSuperstablePattern seed

/-- **B3/S23 内的条件分离定理（空心盾牌 ⇒ D ∧ ¬B）**：
    若标准 B3/S23 中存在任意空心超稳定死核盾牌，则命题 D 成立的同时黑洞模式严格不存在（¬B），
    直接说明在 B3/S23 中也不能把 D 误当成与 B 等价！ -/
theorem hollowShield_implies_deadCore_and_no_blackHole {seed : FiniteSeed} {T : Nat}
    (hshield : IsHollowDeadCoreShield seed T) :
    (∃ s : FiniteSeed, ∃ T₀ : Nat, IsUniformDeadCore s T₀ 0) ∧
    (¬ ∃ bh : FiniteSeed, IsBlackHolePattern bh) := by
  refine ⟨⟨seed, T, hshield.1⟩, ?_⟩
  rintro ⟨bh, hbh⟩
  exact blackHole_and_superstable_mutually_exclusive ⟨⟨bh, hbh⟩, ⟨seed, hshield.2⟩⟩

/-- 构造性反例（抽象元胞自动机层面的 D ⇏ B）：
    定义与 B3/S23 共享相同二维 Moore 邻域结构、平移不变性、D₄ 各向同性及“全一致 3×3 邻域必灭”
    的规则 `B_none/S23`（活细胞 2/3 邻存活，死细胞永不诞生）。在该规则下：
    1. 存在永久死核（单死格 `(0,0) ↦ false` 满足 D）；
    2. 不存在任何黑洞模式（任意有限种子外放置 2×2 方块均永存，故 ¬B）；
    从而严格证明：任何仅依赖康托空间 Baire 纲、平移不变性、D₄ 对称与全一致邻域必灭的抽象论证，
    都**不可能**推出 `D → B`！ -/
def toyRule : Bool → Nat → Bool
  | true,  2 => true
  | true,  3 => true
  | _,     _ => false

def toyStep (g : Grid) : Grid :=
  fun p => toyRule (g p) (liveNeighbors g p)

def toyEvolve (g : Grid) : Nat → Grid
  | 0     => g
  | t + 1 => toyStep (toyEvolve g t)

private theorem toyStep_uniform_false (g : Grid) (p : Coord) (b : Bool)
    (hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      g (coordAdd p (dx, dy)) = b) :
    toyStep g p = false := by
  have hc := hunif 0 0 (by omega) (by omega) (by omega) (by omega)
  rw [coordAdd_zero] at hc
  have h1 := hunif (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have h2 := hunif (-1)   0  (by omega) (by omega) (by omega) (by omega)
  have h3 := hunif (-1)   1  (by omega) (by omega) (by omega) (by omega)
  have h4 := hunif   0  (-1) (by omega) (by omega) (by omega) (by omega)
  have h5 := hunif   0    1  (by omega) (by omega) (by omega) (by omega)
  have h6 := hunif   1  (-1) (by omega) (by omega) (by omega) (by omega)
  have h7 := hunif   1    0  (by omega) (by omega) (by omega) (by omega)
  have h8 := hunif   1    1  (by omega) (by omega) (by omega) (by omega)
  simp only [toyStep, liveNeighbors, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  cases b <;> rfl

private theorem toyStep_false_stays_false (g : Grid) (p : Coord) (h : g p = false) :
    toyStep g p = false := by
  simp only [toyStep, h, toyRule]

private theorem toyEvolve_false_stays_false (g : Grid) (p : Coord) (h : g p = false) :
    ∀ t : Nat, toyEvolve g t p = false := by
  intro t
  induction t with
  | zero => exact h
  | succ k ih => exact toyStep_false_stays_false (toyEvolve g k) p ih

private theorem toyStep_blockGrid_cell {g : Grid} {q : Coord}
    (hblock : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 2 → -1 ≤ dy → dy ≤ 2 →
      g (coordAdd q (dx, dy)) = blockGrid q (coordAdd q (dx, dy))) :
    ∀ dx dy : Int, -1 ≤ dx → dx ≤ 2 → -1 ≤ dy → dy ≤ 2 →
      toyStep g (coordAdd q (dx, dy)) = blockGrid q (coordAdd q (dx, dy)) := by
  intro dx dy hx1 hx2 hy1 hy2
  by_cases hin : (dx = 0 ∨ dx = 1) ∧ (dy = 0 ∨ dy = 1)
  · have hstep_eq : toyStep g (coordAdd q (dx, dy)) =
        toyStep (blockGrid q) (coordAdd q (dx, dy)) := by
      have hloc : ∀ a b : Int, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
          g (coordAdd (coordAdd q (dx, dy)) (a, b)) =
            blockGrid q (coordAdd (coordAdd q (dx, dy)) (a, b)) := by
        intro a b ha1 ha2 hb1 hb2
        have hsum : coordAdd (coordAdd q (dx, dy)) (a, b) = coordAdd q (dx + a, dy + b) := by
          rcases q with ⟨qx, qy⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        rw [hsum]
        exact hblock (dx + a) (dy + b) (by omega) (by omega) (by omega) (by omega)
      have hc := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [coordAdd_zero] at hc
      simp only [toyStep, liveNeighbors, hc,
        hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hloc (-1)   0  (by omega) (by omega) (by omega) (by omega),
        hloc (-1)   1  (by omega) (by omega) (by omega) (by omega),
        hloc   0  (-1) (by omega) (by omega) (by omega) (by omega),
        hloc   0    1  (by omega) (by omega) (by omega) (by omega),
        hloc   1  (-1) (by omega) (by omega) (by omega) (by omega),
        hloc   1    0  (by omega) (by omega) (by omega) (by omega),
        hloc   1    1  (by omega) (by omega) (by omega) (by omega)]
    rw [hstep_eq]
    have hrel : ∀ a b : Int,
        blockGrid q (coordAdd (coordAdd q (dx, dy)) (a, b)) =
          decide (((dx + a) == 0 || (dx + a) == 1) && ((dy + b) == 0 || (dy + b) == 1)) := by
      intro a b
      rcases q with ⟨qx, qy⟩
      simp only [blockGrid, coordAdd]
      congr 1
      have e1 : (qx + dx + a == qx) = (dx + a == 0) := by
        cases h' : (qx + dx + a == qx) <;> cases h'' : (dx + a == 0) <;>
          simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
      have e2 : (qx + dx + a == qx + 1) = (dx + a == 1) := by
        cases h' : (qx + dx + a == qx + 1) <;> cases h'' : (dx + a == 1) <;>
          simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
      have e3 : (qy + dy + b == qy) = (dy + b == 0) := by
        cases h' : (qy + dy + b == qy) <;> cases h'' : (dy + b == 0) <;>
          simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
      have e4 : (qy + dy + b == qy + 1) = (dy + b == 1) := by
        cases h' : (qy + dy + b == qy + 1) <;> cases h'' : (dy + b == 1) <;>
          simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
      simp only [e1, e2, e3, e4]
    have hcur := hrel 0 0
    rw [coordAdd_zero] at hcur
    simp only [toyStep, liveNeighbors, hrel, hcur]
    rcases hin with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl
  · have hbf : blockGrid q (coordAdd q (dx, dy)) = false := by
      rcases q with ⟨qx, qy⟩
      simp only [blockGrid, coordAdd, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq]
      omega
    rw [hbf]
    exact toyStep_false_stays_false g (coordAdd q (dx, dy)) (by rw [hblock dx dy hx1 hx2 hy1 hy2, hbf])

theorem isotropicCA_deadCore_not_implies_blackHole :
    (∀ g p b, (∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        g (coordAdd p (dx, dy)) = b) → toyStep g p = false) ∧
    (∃ seed : FiniteSeed, ∀ c : Grid, MatchesSeed seed c → ∀ t : Nat, toyEvolve c t (0, 0) = false) ∧
    (∀ seed : FiniteSeed, ¬ (∀ c : Grid, MatchesSeed seed c → EventuallyDeadEverywhere (toyEvolve c))) := by
  refine ⟨toyStep_uniform_false, ?_, ?_⟩
  · refine ⟨{ domain := [(0, 0)], state := fun _ => false }, ?_⟩
    intro c hc t
    exact toyEvolve_false_stays_false c (0, 0) (hc (0, 0) (List.mem_cons_self ..)) t
  · intro seed hbh
    rcases exists_box_bound seed.domain with ⟨R, hR⟩
    let q : Coord := ((R : Int) + 3, 0)
    let c : Grid := fun p =>
      if p.1 ≤ (R : Int) then seed.state p else blockGrid q p
    have hc : MatchesSeed seed c := by
      intro p hp
      have hpx := (hR p hp).2.1
      simp only [c, hpx, ↓reduceIte]
    have hinv : ∀ t : Nat, ∀ dx dy : Int, -1 ≤ dx → dx ≤ 2 → -1 ≤ dy → dy ≤ 2 →
        toyEvolve c t (coordAdd q (dx, dy)) = blockGrid q (coordAdd q (dx, dy)) := by
      intro t
      induction t with
      | zero =>
        intro dx dy hx1 hx2 hy1 hy2
        have hgt : ¬ ((q.1 + dx) ≤ (R : Int)) := by dsimp only [q]; omega
        simp only [toyEvolve, c, coordAdd, hgt, ↓reduceIte]
      | succ k ih =>
        exact toyStep_blockGrid_cell ih
    rcases hbh c hc q with ⟨S, hS⟩
    have hfalse : toyEvolve c S q = false := hS S (Nat.le_refl S)
    have htrue : toyEvolve c S q = true := by
      have h := hinv S 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [coordAdd_zero] at h
      rw [h]
      simp [blockGrid]
    rw [htrue] at hfalse
    cases hfalse

/-! ### 第二部分：标准 B3/S23 中 5 细胞滑翔机（Glider）的完整形式化 -/

/-- 滑翔机相位 0（包围盒 `[0, 2] × [0, 2]`）：`(1,2), (2,1), (0,0), (1,0), (2,0)`。 -/
def glider0 (p : Coord) : Bool :=
  p == (1, 2) || p == (2, 1) || p == (0, 0) || p == (1, 0) || p == (2, 0)

/-- 滑翔机相位 1（包围盒 `[0, 2] × [-1, 1]`）：`(0,1), (2,1), (1,0), (2,0), (1,-1)`。 -/
def glider1 (p : Coord) : Bool :=
  p == (0, 1) || p == (2, 1) || p == (1, 0) || p == (2, 0) || p == (1, -1)

/-- 滑翔机相位 2（包围盒 `[0, 2] × [-1, 1]`）：`(2,1), (0,0), (2,0), (1,-1), (2,-1)`。 -/
def glider2 (p : Coord) : Bool :=
  p == (2, 1) || p == (0, 0) || p == (2, 0) || p == (1, -1) || p == (2, -1)

/-- 滑翔机相位 3（包围盒 `[1, 3] × [-1, 1]`）：`(1,1), (2,0), (3,0), (1,-1), (2,-1)`。 -/
def glider3 (p : Coord) : Bool :=
  p == (1, 1) || p == (2, 0) || p == (3, 0) || p == (1, -1) || p == (2, -1)

/-- 置于基准点 `q` 处的向东南方向 `(1, -1)` 飞行的标准 5 细胞滑翔机。 -/
def gliderGrid (q : Coord) : Grid :=
  translate (coordNeg q) glider0

private theorem coord_beq_false' {a b c d : Int} (h : a ≠ c ∨ b ≠ d) :
    ((a, b) == (c, d)) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  omega

private theorem step_glider0 (p : Coord) : step glider0 p = glider1 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -1 ∨ y > 3
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        glider0 (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold glider0 coordAdd
      rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
        coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
      rfl
    rw [step_uniform_neighborhood glider0 (x, y) false hzero]
    unfold glider1
    rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
      coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
    rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem step_glider1 (p : Coord) : step glider1 p = glider2 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -2 ∨ y > 2
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        glider1 (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold glider1 coordAdd
      rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
        coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
      rfl
    rw [step_uniform_neighborhood glider1 (x, y) false hzero]
    unfold glider2
    rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
      coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
    rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem step_glider2 (p : Coord) : step glider2 p = glider3 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < -1 ∨ x > 3 ∨ y < -2 ∨ y > 2
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        glider2 (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold glider2 coordAdd
      rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
        coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
      rfl
    rw [step_uniform_neighborhood glider2 (x, y) false hzero]
    unfold glider3
    rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
      coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
    rfl
  · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem step_glider3 (p : Coord) : step glider3 p = translate (-1, 1) glider0 p := by
  rcases p with ⟨x, y⟩
  by_cases hfar : x < 0 ∨ x > 4 ∨ y < -2 ∨ y > 2
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        glider3 (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold glider3 coordAdd
      rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
        coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
      rfl
    rw [step_uniform_neighborhood glider3 (x, y) false hzero]
    unfold translate glider0 coordAdd
    rw [coord_beq_false' (by omega), coord_beq_false' (by omega),
      coord_beq_false' (by omega), coord_beq_false' (by omega), coord_beq_false' (by omega)]
    rfl
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 滑翔机经过 4 代严格向东南 `(1, -1)` 移位一格：`evolve glider0 4 = translate (-1, 1) glider0`。 -/
theorem evolve_glider0_four (p : Coord) :
    evolve glider0 4 p = translate (-1, 1) glider0 p := by
  change step (step (step (step glider0))) p = translate (-1, 1) glider0 p
  have h1 : step glider0 = glider1 := funext step_glider0
  have h2 : step glider1 = glider2 := funext step_glider1
  have h3 : step glider2 = glider3 := funext step_glider2
  rw [h1, h2, h3]
  exact step_glider3 p

/-- 滑翔机经过 `4 * k` 代严格平移 `(k, -k)`。 -/
theorem evolve_glider0_mul4 (k : Nat) :
    ∀ p : Coord, evolve glider0 (4 * k) p = glider0 (p.1 - (k : Int), p.2 + (k : Int)) := by
  induction k with
  | zero =>
    intro p; rcases p with ⟨x, y⟩; simp [evolve]
  | succ m ih =>
    intro p
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4, evolve_add]
    have heq : evolve glider0 (4 * m) = translate (-(m : Int), (m : Int)) glider0 := by
      funext q; rw [ih q]; rcases q with ⟨qx, qy⟩
      simp only [translate, coordAdd]
      exact congrArg glider0 (Prod.ext (by omega) (by omega))
    rw [heq, evolve_translate, evolve_glider0_four]
    rcases p with ⟨px, py⟩
    simp only [translate, coordAdd]
    exact congrArg glider0 (Prod.ext (by omega) (by omega))

/-- 基准点在 `(-K, K)` 的滑翔机，在第 `4 * K` 代精确击中并点亮原点 `(0, 0)`！ -/
theorem glider_hits_origin (K : Nat) :
    evolve (gliderGrid (-(K : Int), (K : Int))) (4 * K) (0, 0) = true := by
  unfold gliderGrid
  rw [evolve_translate, evolve_glider0_mul4]
  simp only [coordAdd, coordNeg]
  have h0 : (0 + - -(K : Int) - (K : Int), 0 + -(K : Int) + (K : Int)) = (0, 0) := by
    apply Prod.ext <;> omega
  rw [h0]
  rfl

/-- 滑翔机 `glider0` 在 `0` 代的支撑落在 `[0, 2] × [0, 2]` 内。 -/
theorem glider0_support (p : Coord) (h : glider0 p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 := by
  rcases p with ⟨x, y⟩
  unfold glider0 at h
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  omega

/-- 基准点在 `q` 的滑翔机经过 `t` 代演化，其支撑满足 `p.1 ≤ q.1 + 2 + t` 且 `q.2 - t ≤ p.2`。 -/
theorem gliderGrid_support_bound (q : Coord) (t : Nat) (p : Coord)
    (hlive : evolve (gliderGrid q) t p = true) :
    p.1 ≤ q.1 + 2 + (t : Int) ∧ q.2 - (t : Int) ≤ p.2 := by
  have h0 : ∀ z : Coord, ¬ (z.1 ≤ q.1 + 2 ∧ q.2 ≤ z.2) → gliderGrid q z = false := by
    intro z hnot
    cases hval : gliderGrid q z with
    | false => rfl
    | true =>
      exfalso; apply hnot
      unfold gliderGrid translate at hval
      have hs := glider0_support (coordAdd z (coordNeg q)) hval
      rcases z with ⟨zx, zy⟩; rcases q with ⟨qx, qy⟩
      simp only [coordAdd, coordNeg] at hs
      omega
  exact Classical.byContradiction fun hnot => by
    have hloc : ∀ δ : Coord, InBox t δ →
        gliderGrid q (coordAdd p δ) = (fun _ => false) (coordAdd p δ) := by
      intro δ hδ
      apply h0
      rcases hδ with ⟨a, b, c1, d⟩
      simp only [coordAdd]
      omega
    have heq := evolve_local_agree (g₂ := fun _ => false) t p hloc
    rw [evolve_empty] at heq
    rw [heq] at hlive
    cases hlive

/-- 水平分离无扰动引理：若在前 `T` 代内 `g₁` 始终在 `x ≥ A` 存活、`g₂` 始终在 `x ≤ A - 3` 存活，
    则叠加格局 `g₁ ∨ g₂` 在所有 `t ≤ T` 代精确等于 `evolve g₁ t ∨ evolve g₂ t`！ -/
theorem evolve_overlay_disjoint_x {g₁ g₂ : Grid} {A : Int} {T : Nat}
    (h1 : ∀ t : Nat, t < T → ∀ p : Coord, p.1 < A → evolve g₁ t p = false)
    (h2 : ∀ t : Nat, t < T → ∀ p : Coord, p.1 > A - 3 → evolve g₂ t p = false) :
    ∀ t : Nat, t ≤ T → ∀ p : Coord,
      evolve (overlayGrid g₁ g₂) t p = overlayGrid (evolve g₁ t) (evolve g₂ t) p := by
  intro t
  induction t with
  | zero => intro _ p; rfl
  | succ k ih =>
    intro hle p
    have hk : k < T := by omega
    change step (evolve (overlayGrid g₁ g₂) k) p =
      overlayGrid (step (evolve g₁ k)) (step (evolve g₂ k)) p
    rw [step_congr (ih (by omega)) p]
    by_cases hp : p.1 ≥ A - 1
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₁ k (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz2 : evolve g₂ k (coordAdd p δ) = false := h2 k hk (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [overlayGrid, hz2, Bool.or_false]
      rw [step_local_agree hloc]
      have hs2 : step (evolve g₂ k) p = false :=
        step_uniform_neighborhood (evolve g₂ k) p false (fun dx dy hx1 _ _ _ =>
          h2 k hk (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
      simp only [overlayGrid, hs2, Bool.or_false]
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve g₁ k) (evolve g₂ k) (coordAdd p δ) = evolve g₂ k (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz1 : evolve g₁ k (coordAdd p δ) = false := h1 k hk (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [overlayGrid, hz1, Bool.false_or]
      rw [step_local_agree hloc]
      have hs1 : step (evolve g₁ k) p = false :=
        step_uniform_neighborhood (evolve g₁ k) p false (fun dx dy _ hx2 _ _ =>
          h1 k hk (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
      simp only [overlayGrid, hs1, Bool.false_or]

/-- **定理（永久死核的有限支撑永不灭绝定理）**：
    只要有限构型 `seed` 强制哪怕单格 `(0, 0)` 在 `t ≥ T₀` 后永久死亡（`IsUniformDeadCore seed T₀ 0`），
    则**不存在任何**匹配 `seed` 的有限支撑格局 `c` 能在有限步 `T₁` 内彻底清零为全死态！
    （证明核心：若 `c` 在 `T₁` 步全灭，于远端放置一只瞄准原点的 5 细胞滑翔机，它在 `c` 全灭后无损穿过原点并点亮 `(0, 0)`！） -/
theorem deadCore_finiteSupport_never_dies {seed : FiniteSeed} {T₀ : Nat}
    (hD : IsUniformDeadCore seed T₀ 0) :
    ¬ ∃ (c : Grid), MatchesSeed seed c ∧ HasFiniteSupport c ∧
        ∃ T₁ : Nat, ∀ p : Coord, evolve c T₁ p = false := by
  rintro ⟨c, hc, ⟨M, hsupp⟩, T₁, hdead⟩
  rcases exists_box_bound seed.domain with ⟨R, hR⟩
  let B : Nat := max M R
  let K : Nat := B + 2 * T₁ + T₀ + 10
  let gl : Grid := gliderGrid (-(K : Int), (K : Int))
  let c' : Grid := overlayGrid c gl
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hbox := hR p hp
    have hgl0 : gl p = false := by
      cases hv : gl p with
      | false => rfl
      | true =>
        exfalso
        have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) 0 p hv
        rcases hbox with ⟨hx1, _, _, _⟩
        dsimp only [K, B] at hb; omega
    simp only [c', overlayGrid, hgl0, Bool.or_false]
    exact hc p hp
  have h1 : ∀ t : Nat, t < T₁ → ∀ p : Coord, p.1 < -((B + T₁ : Nat) : Int) → evolve c t p = false := by
    intro t ht p hp
    apply evolve_finiteSupport_bound hsupp t p
    intro hin
    rcases hin with ⟨hx1, _, _, _⟩
    dsimp only [B] at hp
    omega
  have h2 : ∀ t : Nat, t < T₁ → ∀ p : Coord, p.1 > -((B + T₁ : Nat) : Int) - 3 → evolve gl t p = false := by
    intro t ht p hp
    cases hv : evolve gl t p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) t p hv
      dsimp only [K, B] at hb
      omega
  have hT1_eq : evolve c' T₁ = evolve gl T₁ := by
    funext p
    rw [evolve_overlay_disjoint_x h1 h2 T₁ (Nat.le_refl T₁) p]
    simp only [overlayGrid, hdead p, Bool.false_or]
  have hhit : evolve c' (4 * K) (0, 0) = true := by
    have hge : 4 * K ≥ T₁ := by dsimp only [K]; omega
    have hsplit : 4 * K = T₁ + (4 * K - T₁) := by omega
    rw [hsplit, evolve_add, hT1_eq, ← evolve_add, ← hsplit]
    exact glider_hits_origin K
  have hmust_dead : evolve c' (4 * K) (0, 0) = false :=
    hD c' hc' (4 * K) (by dsimp only [K]; omega) (0, 0) ⟨by omega, by omega, by omega, by omega⟩
  rw [hhit] at hmust_dead
  cases hmust_dead

/-! ### 第三部分：1 步盲湮灭三明治（高度 ≤ 1 与宽度 ≤ 1 无超稳定 / 无死核 / 全可重燃） -/

/-- 关于水平线 `y = y₀` 的 7 行盲湮灭三明治格局：
    - `y = y₀`：嵌入任意格局 `f`（甚至可以是无限长任意 0/1 序列！）；
    - `y = y₀ ± 1, y₀ ± 2`：全 1 过挤带；
    - `y = y₀ ± 3`：周期 3 序列 `110110...`（`x % 3 ≠ 2`）；
    - `|y - y₀| ≥ 4`：全 0 真空。 -/
def sandwich110 (y₀ : Int) (f : Grid) : Grid :=
  fun p =>
    let dy := p.2 - y₀
    if dy = 0 then f p
    else if dy = 1 ∨ dy = -1 ∨ dy = 2 ∨ dy = -2 then true
    else if dy = 3 ∨ dy = -3 then decide (p.1 % 3 ≠ 2)
    else false

/-- 三明治格局在 `y = y₀` 处精确匹配 `f`。 -/
theorem sandwich110_on_line (y₀ : Int) (f : Grid) (x : Int) :
    sandwich110 y₀ f (x, y₀) = f (x, y₀) := by
  simp [sandwich110]

/-- 辅助算术：在周期 3 序列 `x % 3 ≠ 2` 上，任意相邻 3 格恰有 2 个为 `true`、1 个为 `false`。 -/
private theorem mod3_triple_count (x : Int) :
    boolToNat (decide ((x + -1) % 3 ≠ 2)) +
    boolToNat (decide ((x + 0) % 3 ≠ 2)) +
    boolToNat (decide ((x + 1) % 3 ≠ 2)) = 2 := by
  have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by omega)
  have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by omega)
  have hcase : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcase with h | h | h
  · have hm : (x + -1) % 3 = 2 := by omega
    have hp : (x + 1) % 3 = 1 := by omega
    simp [hm, hp, h, boolToNat]
  · have hm : (x + -1) % 3 = 0 := by omega
    have hp : (x + 1) % 3 = 2 := by omega
    simp [hm, hp, h, boolToNat]
  · have hm : (x + -1) % 3 = 1 := by omega
    have hp : (x + 1) % 3 = 0 := by omega
    simp [hm, hp, h, boolToNat]

private theorem mod3_pair_plus_self (x : Int) :
    (x % 3 ≠ 2 → boolToNat (decide ((x + -1) % 3 ≠ 2)) + boolToNat (decide ((x + 1) % 3 ≠ 2)) = 1) ∧
    (x % 3 = 2 → boolToNat (decide ((x + -1) % 3 ≠ 2)) + boolToNat (decide ((x + 1) % 3 ≠ 2)) = 2) := by
  have htot := mod3_triple_count x
  have h0 : (x + 0) % 3 = x % 3 := by omega
  rw [h0] at htot
  constructor
  · intro hne
    have : boolToNat (decide (x % 3 ≠ 2)) = 1 := by simp [hne, boolToNat]
    omega
  · intro heq
    have : boolToNat (decide (x % 3 ≠ 2)) = 0 := by simp [heq, boolToNat]
    omega

private theorem boolToNat_true : boolToNat true = 1 := rfl
private theorem boolToNat_false : boolToNat false = 0 := rfl

/-- **核心定理（1 步全平面盲湮灭定理）**：
    无论 `f` 在直线 `y = y₀` 上取任何状态，三明治格局 `sandwich110 y₀ f` 经 `B3/S23` 演化
    **仅 1 步**，整个无限平面 $\mathbb{Z}^2$ 的每个细胞便全部变为 `false`！ -/
theorem step_sandwich110_all_false (y₀ : Int) (f : Grid) (p : Coord) :
    step (sandwich110 y₀ f) p = false := by
  rcases p with ⟨x, y⟩
  let d : Int := y - y₀
  have hrow_true : ∀ (ax ay : Int), (ay - y₀ = 1 ∨ ay - y₀ = -1 ∨ ay - y₀ = 2 ∨ ay - y₀ = -2) →
      sandwich110 y₀ f (ax, ay) = true := by
    intro ax ay h
    simp only [sandwich110]
    have hne0 : ay - y₀ ≠ 0 := by omega
    simp [hne0, h]
  have hrow_mod3 : ∀ (ax ay : Int), (ay - y₀ = 3 ∨ ay - y₀ = -3) →
      sandwich110 y₀ f (ax, ay) = decide (ax % 3 ≠ 2) := by
    intro ax ay h
    simp only [sandwich110]
    have hne0 : ay - y₀ ≠ 0 := by omega
    have hne12 : ¬ (ay - y₀ = 1 ∨ ay - y₀ = -1 ∨ ay - y₀ = 2 ∨ ay - y₀ = -2) := by omega
    simp [hne0, hne12, h]
  have hrow_false : ∀ (ax ay : Int), (ay - y₀ ≥ 4 ∨ ay - y₀ ≤ -4) →
      sandwich110 y₀ f (ax, ay) = false := by
    intro ax ay h
    simp only [sandwich110]
    have hne0 : ay - y₀ ≠ 0 := by omega
    have hne12 : ¬ (ay - y₀ = 1 ∨ ay - y₀ = -1 ∨ ay - y₀ = 2 ∨ ay - y₀ = -2) := by omega
    have hne3 : ¬ (ay - y₀ = 3 ∨ ay - y₀ = -3) := by omega
    simp [hne0, hne12, hne3]
  have hkill_ge4 : ∀ (b : Bool) (n : Nat), n ≥ 4 → lifeRule b n = false := by
    intro b n hn
    cases b <;> cases n with
    | zero => omega
    | succ n1 => cases n1 with
      | zero => omega
      | succ n2 => cases n2 with
        | zero => omega
        | succ n3 => cases n3 with
          | zero => omega
          | succ _ => rfl
  by_cases hfar : d ≥ 5 ∨ d ≤ -5
  · exact step_uniform_neighborhood (sandwich110 y₀ f) (x, y) false (fun dx dy _ _ hy1 hy2 =>
      hrow_false (x + dx) (y + dy) (by dsimp only [d] at hfar; omega))
  · have hcases : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 4 ∨ d = -4 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · -- d = 0：上下两行全 1，至少 6 个活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + -1) (by omega), hrow_true (x + 0) (y + -1) (by omega),
        hrow_true (x + 1) (y + -1) (by omega), hrow_true (x + -1) (y + 1) (by omega),
        hrow_true (x + 0) (y + 1) (by omega), hrow_true (x + 1) (y + 1) (by omega), boolToNat_true]
      omega
    · -- d = 1：同行 2 个 + 上行 d=2 的 3 个 = 至少 5 个活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + 0) (by omega), hrow_true (x + 1) (y + 0) (by omega),
        hrow_true (x + -1) (y + 1) (by omega), hrow_true (x + 0) (y + 1) (by omega),
        hrow_true (x + 1) (y + 1) (by omega), boolToNat_true]
      omega
    · -- d = -1：同行 2 个 + 下行 d=-2 的 3 个 = 至少 5 个活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + 0) (by omega), hrow_true (x + 1) (y + 0) (by omega),
        hrow_true (x + -1) (y + -1) (by omega), hrow_true (x + 0) (y + -1) (by omega),
        hrow_true (x + 1) (y + -1) (by omega), boolToNat_true]
      omega
    · -- d = 2：同行 2 个 + 下行 d=1 的 3 个 = 至少 5 个活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + 0) (by omega), hrow_true (x + 1) (y + 0) (by omega),
        hrow_true (x + -1) (y + -1) (by omega), hrow_true (x + 0) (y + -1) (by omega),
        hrow_true (x + 1) (y + -1) (by omega), boolToNat_true]
      omega
    · -- d = -2：同行 2 个 + 上行 d=-1 的 3 个 = 至少 5 个活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + 0) (by omega), hrow_true (x + 1) (y + 0) (by omega),
        hrow_true (x + -1) (y + 1) (by omega), hrow_true (x + 0) (y + 1) (by omega),
        hrow_true (x + 1) (y + 1) (by omega), boolToNat_true]
      omega
    · -- d = 3：下行 d=2 全 1（3 个），同行 110110（至少 1 个），总活邻 4 或 5 ≥ 4
      apply hkill_ge4
      have hpair := mod3_pair_plus_self x
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + -1) (by omega), hrow_true (x + 0) (y + -1) (by omega),
        hrow_true (x + 1) (y + -1) (by omega),
        hrow_mod3 (x + -1) (y + 0) (by omega), hrow_mod3 (x + 1) (y + 0) (by omega),
        hrow_false (x + -1) (y + 1) (by omega), hrow_false (x + 0) (y + 1) (by omega),
        hrow_false (x + 1) (y + 1) (by omega), boolToNat_true, boolToNat_false]
      by_cases h2 : x % 3 = 2
      · have hp := hpair.2 h2; omega
      · have hp := hpair.1 h2; omega
    · -- d = -3：上行 d=-2 全 1（3 个），同行 110110（至少 1 个），总活邻 4 或 5 ≥ 4
      apply hkill_ge4
      have hpair := mod3_pair_plus_self x
      simp only [liveNeighbors, coordAdd,
        hrow_true (x + -1) (y + 1) (by omega), hrow_true (x + 0) (y + 1) (by omega),
        hrow_true (x + 1) (y + 1) (by omega),
        hrow_mod3 (x + -1) (y + 0) (by omega), hrow_mod3 (x + 1) (y + 0) (by omega),
        hrow_false (x + -1) (y + -1) (by omega), hrow_false (x + 0) (y + -1) (by omega),
        hrow_false (x + 1) (y + -1) (by omega), boolToNat_true, boolToNat_false]
      by_cases h2 : x % 3 = 2
      · have hp := hpair.2 h2; omega
      · have hp := hpair.1 h2; omega
    · -- d = 4：自身死，仅下行 d=3 恰有 2 个活邻，永不诞生！
      have hself : sandwich110 y₀ f (x, y) = false := hrow_false x y (by omega)
      have hcnt := mod3_triple_count x
      simp only [step, liveNeighbors, coordAdd, hself,
        hrow_mod3 (x + -1) (y + -1) (by omega), hrow_mod3 (x + 0) (y + -1) (by omega),
        hrow_mod3 (x + 1) (y + -1) (by omega),
        hrow_false (x + -1) (y + 0) (by omega), hrow_false (x + 1) (y + 0) (by omega),
        hrow_false (x + -1) (y + 1) (by omega), hrow_false (x + 0) (y + 1) (by omega),
        hrow_false (x + 1) (y + 1) (by omega), boolToNat_false]
      have hsum : boolToNat (decide ((x + -1) % 3 ≠ 2)) + 0 + 0 +
          boolToNat (decide ((x + 0) % 3 ≠ 2)) + 0 +
          boolToNat (decide ((x + 1) % 3 ≠ 2)) + 0 + 0 = 2 := by omega
      rw [hsum]; rfl
    · -- d = -4：自身死，仅上行 d=-3 恰有 2 个活邻，永不诞生！
      have hself : sandwich110 y₀ f (x, y) = false := hrow_false x y (by omega)
      have hcnt := mod3_triple_count x
      simp only [step, liveNeighbors, coordAdd, hself,
        hrow_mod3 (x + -1) (y + 1) (by omega), hrow_mod3 (x + 0) (y + 1) (by omega),
        hrow_mod3 (x + 1) (y + 1) (by omega),
        hrow_false (x + -1) (y + 0) (by omega), hrow_false (x + 1) (y + 0) (by omega),
        hrow_false (x + -1) (y + -1) (by omega), hrow_false (x + 0) (y + -1) (by omega),
        hrow_false (x + 1) (y + -1) (by omega), boolToNat_false]
      have hsum : 0 + 0 + boolToNat (decide ((x + -1) % 3 ≠ 2)) +
          0 + boolToNat (decide ((x + 0) % 3 ≠ 2)) +
          0 + 0 + boolToNat (decide ((x + 1) % 3 ≠ 2)) = 2 := by omega
      rw [hsum]; rfl

theorem evolve_sandwich110_all_false (y₀ : Int) (f : Grid) (t : Nat) (ht : t ≥ 1) (p : Coord) :
    evolve (sandwich110 y₀ f) t p = false := by
  have hsplit : t = 1 + (t - 1) := by omega
  rw [hsplit, evolve_add]
  have h1 : evolve (sandwich110 y₀ f) 1 = fun _ => false :=
    funext (step_sandwich110_all_false y₀ f)
  rw [h1]
  exact evolve_empty (t - 1) p

/-- **定理（高度 ≤ 1 无超稳定构型）**：
    标准 B3/S23 中不存在任何高度 ≤ 1（落在单条水平线 `y = y₀` 上、长度任意大）的广义超稳定构型！ -/
theorem no_height1_superstable_pattern (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, p.2 = y₀) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hheight with ⟨y₀, hy₀⟩
  let c : Grid := sandwich110 y₀ seed.state
  have hc : MatchesSeed seed c := by
    intro p hp
    rcases p with ⟨px, py⟩
    have hy : py = y₀ := hy₀ (px, py) hp
    subst py
    exact sandwich110_on_line y₀ seed.state px
  rcases hss c hc with ⟨p, hp⟩
  rcases hp 1 with ⟨t, ht, hlive⟩
  rw [evolve_sandwich110_all_false y₀ seed.state t ht p] at hlive
  cases hlive

/-- **定理（宽度 ≤ 1 无超稳定构型）**：
    由 D₄ 90° 旋转等变性，标准 B3/S23 中也不存在任何宽度 ≤ 1（落在单条垂直线 `x = x₀` 上）的超稳定构型！ -/
theorem no_width1_superstable_pattern (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, p.1 = x₀) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hwidth with ⟨x₀, hx₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot90.apply
      state  := fun q => seed.state (D4.rot270.apply q) }
  have hrot : ∃ y₀ : Int, ∀ q ∈ rotSeed.domain, q.2 = y₀ := by
    refine ⟨x₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    exact hx₀ (px, py) hp
  apply no_height1_superstable_pattern rotSeed hrot
  intro c hc
  let c' : Grid := fun p => c (D4.rot90.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot90.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot90.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot270.apply (D4.rot90.apply p) = p := D4.apply_inv_left D4.rot90 p
    rw [hinv] at h
    exact h
  rcases hss c' hc' with ⟨p, hp⟩
  refine ⟨D4.rot90.apply p, fun T => ?_⟩
  rcases hp T with ⟨t, ht, hlive⟩
  rw [evolve_d4_equivariant D4.rot90 c t p] at hlive
  exact ⟨t, ht, hlive⟩

/-- **定理（高度 ≤ 1 全可重燃定理：性质 R 在所有高度 ≤ 1 构型上成立）**：
    对任何高度 ≤ 1 的有限构型 `seed` 与任意时刻 `T`，均存在匹配 `seed` 的外部背景
    （1 步盲湮灭三明治 + 远端高处 5 细胞滑翔机）在 `t ≥ T` 点亮原点 `(0, 0)`！ -/
theorem height1_reignitable (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, p.2 = y₀) :
    IsReignitable seed := by
  rcases hheight with ⟨y₀, hy₀⟩
  intro T
  let K : Nat := y₀.natAbs + T + 10
  let sw : Grid := sandwich110 y₀ seed.state
  let gl : Grid := gliderGrid (-(K : Int), (K : Int))
  let c : Grid := overlayGrid sw gl
  have hsw_zero : ∀ p : Coord, p.2 > y₀ + 3 → sw p = false := by
    intro p hp
    simp only [sw, sandwich110]
    have hne0 : p.2 - y₀ ≠ 0 := by omega
    have hne12 : ¬ (p.2 - y₀ = 1 ∨ p.2 - y₀ = -1 ∨ p.2 - y₀ = 2 ∨ p.2 - y₀ = -2) := by omega
    have hne3 : ¬ (p.2 - y₀ = 3 ∨ p.2 - y₀ = -3) := by omega
    simp [hne0, hne12, hne3]
  have hgl_zero : ∀ p : Coord, p.2 < y₀ + 6 → gl p = false := by
    intro p hp
    cases hv : gl p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) 0 p hv
      dsimp only [K] at hb; omega
  have hc : MatchesSeed seed c := by
    intro p hp
    rcases p with ⟨px, py⟩
    have hy : py = y₀ := hy₀ (px, py) hp
    subst py
    have hgl0 : gl (px, y₀) = false := hgl_zero (px, y₀) (by omega)
    simp only [c, overlayGrid, hgl0, Bool.or_false]
    exact sandwich110_on_line y₀ seed.state px
  have hstep1 : step c = step gl := by
    funext p
    by_cases hp : p.2 ≤ y₀ + 4
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = sw (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨_, _, hy1, hy2⟩
        have hz := hgl_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.or_false]
      rw [step_local_agree hloc, step_sandwich110_all_false]
      symm
      exact step_uniform_neighborhood gl p false (fun dx dy _ _ hy1 hy2 =>
        hgl_zero (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = gl (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨_, _, hy1, hy2⟩
        have hz := hsw_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.false_or]
      rw [step_local_agree hloc]
  refine ⟨c, hc, 4 * K, by dsimp only [K]; omega, ?_⟩
  have hsplit : 4 * K = 1 + (4 * K - 1) := by dsimp only [K]; omega
  rw [hsplit, evolve_add]
  have he1 : evolve c 1 = evolve gl 1 := hstep1
  rw [he1, ← evolve_add, ← hsplit]
  exact glider_hits_origin K

/-- **定理（宽度 ≤ 1 全可重燃定理）**：由 D₄ 90° 旋转等变性，所有宽度 ≤ 1 构型均满足原点可重燃性 `IsReignitable`。 -/
theorem width1_reignitable (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, p.1 = x₀) :
    IsReignitable seed := by
  rcases hwidth with ⟨x₀, hx₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot90.apply
      state  := fun q => seed.state (D4.rot270.apply q) }
  have hrot : ∃ y₀ : Int, ∀ q ∈ rotSeed.domain, q.2 = y₀ := by
    refine ⟨x₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    exact hx₀ (px, py) hp
  intro T
  rcases height1_reignitable rotSeed hrot T with ⟨c, hc, t, ht, hlive⟩
  let c' : Grid := fun p => c (D4.rot90.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot90.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot90.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot270.apply (D4.rot90.apply p) = p := D4.apply_inv_left D4.rot90 p
    rw [hinv] at h
    exact h
  refine ⟨c', hc', t, ht, ?_⟩
  rw [evolve_d4_equivariant D4.rot90 c t (0, 0)]
  exact hlive

/-- 推论：高度 ≤ 1 与宽度 ≤ 1 均不存在原点永久死核（¬D）。 -/
theorem no_height1_deadCore (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, p.2 = y₀) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (height1_reignitable seed hheight)

theorem no_width1_deadCore (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, p.1 = x₀) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (width1_reignitable seed hwidth)

/-! ### 第四部分：45° 对角线宽 ≤ 1 的 1 步盲湮灭三明治（无超稳定 / 无死核 / 全可重燃） -/

/-- 关于主对角线 `x - y = d₀` 的周期 2、半宽 6 的 1 步盲湮灭三明治格局：
    - `d = 0`：嵌入任意格局 `f`（任意无限长 45° 对角序列）；
    - `d = ±1, ±3`：全 1；
    - `d = ±2, ±6`：按横坐标奇偶交替（`x % 2 = 1`）；
    - 其余全部为 `false`。 -/
def diagSandwich (d₀ : Int) (f : Grid) : Grid :=
  fun p =>
    let d := (p.1 - p.2) - d₀
    if d = 0 then f p
    else if d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3 then true
    else if d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6 then decide (p.1 % 2 = 1)
    else false

theorem diagSandwich_on_line (d₀ : Int) (f : Grid) (p : Coord) (hp : p.1 - p.2 = d₀) :
    diagSandwich d₀ f p = f p := by
  simp only [diagSandwich]
  have h0 : (p.1 - p.2) - d₀ = 0 := by omega
  simp [h0]

private theorem mod2_adj_sum (x : Int) :
    boolToNat (decide (x % 2 = 1)) + boolToNat (decide ((x + 1) % 2 = 1)) = 1 ∧
    boolToNat (decide ((x + -1) % 2 = 1)) + boolToNat (decide (x % 2 = 1)) = 1 ∧
    boolToNat (decide ((x + -1) % 2 = 1)) = boolToNat (decide ((x + 1) % 2 = 1)) := by
  have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
  have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
  have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hc with h | h
  · have hm : (x + -1) % 2 = 1 := by omega
    have hp : (x + 1) % 2 = 1 := by omega
    simp [h, hm, hp, boolToNat]
  · have hm : (x + -1) % 2 = 0 := by omega
    have hp : (x + 1) % 2 = 0 := by omega
    simp [h, hm, hp, boolToNat]

/-- **核心定理（45° 对角线 1 步全平面盲湮灭定理）**：
    无论 `f` 在直线 `x - y = d₀` 上取任何状态，`diagSandwich d₀ f` 经 `B3/S23` 演化
    **仅 1 步**，整个无限平面 $\mathbb{Z}^2$ 的每个细胞便全部变为 `false`！ -/
theorem step_diagSandwich_all_false (d₀ : Int) (f : Grid) (p : Coord) :
    step (diagSandwich d₀ f) p = false := by
  rcases p with ⟨x, y⟩
  let d : Int := (x - y) - d₀
  have h13 : ∀ (ax ay : Int),
      ((ax - ay) - d₀ = 1 ∨ (ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = -3) →
      diagSandwich d₀ f (ax, ay) = true := by
    intro ax ay h
    simp only [diagSandwich]
    have h0 : (ax - ay) - d₀ ≠ 0 := by omega
    simp [h0, h]
  have h26 : ∀ (ax ay : Int),
      ((ax - ay) - d₀ = 2 ∨ (ax - ay) - d₀ = -2 ∨ (ax - ay) - d₀ = 6 ∨ (ax - ay) - d₀ = -6) →
      diagSandwich d₀ f (ax, ay) = decide (ax % 2 = 1) := by
    intro ax ay h
    simp only [diagSandwich]
    have h0 : (ax - ay) - d₀ ≠ 0 := by omega
    have hne : ¬ ((ax - ay) - d₀ = 1 ∨ (ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = -3) := by omega
    simp [h0, hne, h]
  have hf0 : ∀ (ax ay : Int),
      ((ax - ay) - d₀ = 4 ∨ (ax - ay) - d₀ = -4 ∨ (ax - ay) - d₀ = 5 ∨ (ax - ay) - d₀ = -5 ∨
       (ax - ay) - d₀ ≥ 7 ∨ (ax - ay) - d₀ ≤ -7) →
      diagSandwich d₀ f (ax, ay) = false := by
    intro ax ay h
    simp only [diagSandwich]
    have h0 : (ax - ay) - d₀ ≠ 0 := by omega
    have hne1 : ¬ ((ax - ay) - d₀ = 1 ∨ (ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = -3) := by omega
    have hne2 : ¬ ((ax - ay) - d₀ = 2 ∨ (ax - ay) - d₀ = -2 ∨ (ax - ay) - d₀ = 6 ∨ (ax - ay) - d₀ = -6) := by omega
    simp [h0, hne1, hne2]
  have hkill_ge4 : ∀ (b : Bool) (n : Nat), n ≥ 4 → lifeRule b n = false := by
    intro b n hn
    cases b <;> cases n with
    | zero => omega
    | succ n1 => cases n1 with
      | zero => omega
      | succ n2 => cases n2 with
        | zero => omega
        | succ n3 => cases n3 with
          | zero => omega
          | succ _ => rfl
  have hkill_le1 : ∀ (b : Bool) (n : Nat), n ≤ 1 → lifeRule b n = false := by
    intro b n hn
    cases b <;> cases n with
    | zero => rfl
    | succ n1 => cases n1 with
      | zero => rfl
      | succ _ => omega
  have hkill_dead_le2 : ∀ (n : Nat), n ≤ 2 → lifeRule false n = false := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n1 => cases n1 with
      | zero => rfl
      | succ n2 => cases n2 with
        | zero => rfl
        | succ _ => omega
  have hmod := mod2_adj_sum x
  have h01 : ∀ b : Bool, boolToNat b ≤ 1 := fun b => by cases b <;> decide
  by_cases hfar : d ≥ 9 ∨ d ≤ -9
  · exact step_uniform_neighborhood (diagSandwich d₀ f) (x, y) false (fun dx dy hx1 hx2 hy1 hy2 =>
      hf0 (x + dx) (y + dy) (by dsimp only [d] at hfar; omega))
  · have hcases : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨
        d = 4 ∨ d = -4 ∨ d = 5 ∨ d = -5 ∨ d = 6 ∨ d = -6 ∨ d = 7 ∨ d = -7 ∨ d = 8 ∨ d = -8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · -- d = 0: d=±1 贡献 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + 0) (by omega), h13 (x + 0) (y + -1) (by omega),
        h13 (x + 0) (y + 1) (by omega), h13 (x + 1) (y + 0) (by omega), boolToNat_true]
      omega
    · -- d = 1: d=1 贡献 2，d=2 贡献 1（奇偶相邻），d=3 贡献 1 => 至少 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + -1) (by omega), h13 (x + 1) (y + 1) (by omega),
        h26 (x + 0) (y + -1) (by omega), h26 (x + 1) (y + 0) (by omega),
        h13 (x + 1) (y + -1) (by omega), boolToNat_true]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -1: d=-1 贡献 2，d=-2 贡献 1（奇偶相邻），d=-3 贡献 1 => 至少 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + -1) (by omega), h13 (x + 1) (y + 1) (by omega),
        h26 (x + -1) (y + 0) (by omega), h26 (x + 0) (y + 1) (by omega),
        h13 (x + -1) (y + 1) (by omega), boolToNat_true]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 2: d=1 贡献 2，d=3 贡献 2 => 至少 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + 0) (by omega), h13 (x + 0) (y + 1) (by omega),
        h13 (x + 0) (y + -1) (by omega), h13 (x + 1) (y + 0) (by omega), boolToNat_true]
      omega
    · -- d = -2: d=-1 贡献 2，d=-3 贡献 2 => 至少 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + 0) (y + -1) (by omega), h13 (x + 1) (y + 0) (by omega),
        h13 (x + -1) (y + 0) (by omega), h13 (x + 0) (y + 1) (by omega), boolToNat_true]
      omega
    · -- d = 3: d=1 贡献 1，d=2 贡献 1，d=3 贡献 2 => 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + 1) (by omega), h26 (x + -1) (y + 0) (by omega),
        h26 (x + 0) (y + 1) (by omega), h13 (x + -1) (y + -1) (by omega),
        h13 (x + 1) (y + 1) (by omega), boolToNat_true]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -3: d=-1 贡献 1，d=-2 贡献 1，d=-3 贡献 2 => 4 活邻
      apply hkill_ge4
      simp only [liveNeighbors, coordAdd,
        h13 (x + 1) (y + -1) (by omega), h26 (x + 0) (y + -1) (by omega),
        h26 (x + 1) (y + 0) (by omega), h13 (x + -1) (y + -1) (by omega),
        h13 (x + 1) (y + 1) (by omega), boolToNat_true]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 4: 自身死；d=3 贡献 2，d=2 (x-1, y+1) 与 d=6 (x+1, y-1) 奇偶相同 => 总活邻 2 或 4 (≠ 3)
      have hself : diagSandwich d₀ f (x, y) = false := hf0 x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        h26 (x + -1) (y + 1) (by omega), h13 (x + -1) (y + 0) (by omega),
        h13 (x + 0) (y + 1) (by omega), hf0 (x + -1) (y + -1) (by omega),
        hf0 (x + 1) (y + 1) (by omega), hf0 (x + 0) (y + -1) (by omega),
        hf0 (x + 1) (y + 0) (by omega), h26 (x + 1) (y + -1) (by omega),
        boolToNat_true, boolToNat_false]
      rw [hmod.2.2]
      cases decide ((x + 1) % 2 = 1) <;> rfl
    · -- d = -4: 自身死；d=-3 贡献 2，d=-2 (x+1, y-1) 与 d=-6 (x-1, y+1) 奇偶相同 => 总活邻 2 或 4 (≠ 3)
      have hself : diagSandwich d₀ f (x, y) = false := hf0 x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        h26 (x + 1) (y + -1) (by omega), h13 (x + 0) (y + -1) (by omega),
        h13 (x + 1) (y + 0) (by omega), hf0 (x + -1) (y + -1) (by omega),
        hf0 (x + 1) (y + 1) (by omega), hf0 (x + -1) (y + 0) (by omega),
        hf0 (x + 0) (y + 1) (by omega), h26 (x + -1) (y + 1) (by omega),
        boolToNat_true, boolToNat_false]
      rw [hmod.2.2]
      cases decide ((x + 1) % 2 = 1) <;> rfl
    · -- d = 5: 自身死；d=3 贡献 1，d=6 贡献 1 => 2 活邻
      have hself : diagSandwich d₀ f (x, y) = false := hf0 x y (by omega)
      rw [step, hself]; apply hkill_dead_le2
      simp only [liveNeighbors, coordAdd,
        h13 (x + -1) (y + 1) (by omega), h26 (x + 0) (y + -1) (by omega),
        h26 (x + 1) (y + 0) (by omega), hf0 (x + -1) (y + -1) (by omega),
        hf0 (x + -1) (y + 0) (by omega), hf0 (x + 0) (y + 1) (by omega),
        hf0 (x + 1) (y + -1) (by omega), hf0 (x + 1) (y + 1) (by omega),
        boolToNat_true, boolToNat_false]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -5: 自身死；d=-3 贡献 1，d=-6 贡献 1 => 2 活邻
      have hself : diagSandwich d₀ f (x, y) = false := hf0 x y (by omega)
      rw [step, hself]; apply hkill_dead_le2
      simp only [liveNeighbors, coordAdd,
        h13 (x + 1) (y + -1) (by omega), h26 (x + -1) (y + 0) (by omega),
        h26 (x + 0) (y + 1) (by omega), hf0 (x + -1) (y + -1) (by omega),
        hf0 (x + 0) (y + -1) (by omega), hf0 (x + 1) (y + 0) (by omega),
        hf0 (x + -1) (y + 1) (by omega), hf0 (x + 1) (y + 1) (by omega),
        boolToNat_true, boolToNat_false]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 6: 仅 d=6 自身方向有 2 个相邻点 (x-1, y-1) 与 (x+1, y+1)
      -- 若 x 偶则自身死、最多 2 活邻；若 x 奇则 (x±1) 偶故 0 活邻！
      have hself : diagSandwich d₀ f (x, y) = decide (x % 2 = 1) := h26 x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        h26 (x + -1) (y + -1) (by omega), h26 (x + 1) (y + 1) (by omega),
        hf0 (x + -1) (y + 0) (by omega), hf0 (x + -1) (y + 1) (by omega),
        hf0 (x + 0) (y + -1) (by omega), hf0 (x + 0) (y + 1) (by omega),
        hf0 (x + 1) (y + -1) (by omega), hf0 (x + 1) (y + 0) (by omega), boolToNat_false]
      have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
      have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
      have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc with h0 | h1
      · have hm : (x + -1) % 2 = 1 := by omega
        have hp : (x + 1) % 2 = 1 := by omega
        simp [h0, hm, hp, boolToNat, lifeRule]
      · have hm : (x + -1) % 2 = 0 := by omega
        have hp : (x + 1) % 2 = 0 := by omega
        simp [h1, hm, hp, boolToNat, lifeRule]
    · -- d = -6: 与 d = 6 完全对称
      have hself : diagSandwich d₀ f (x, y) = decide (x % 2 = 1) := h26 x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        h26 (x + -1) (y + -1) (by omega), h26 (x + 1) (y + 1) (by omega),
        hf0 (x + -1) (y + 0) (by omega), hf0 (x + -1) (y + 1) (by omega),
        hf0 (x + 0) (y + -1) (by omega), hf0 (x + 0) (y + 1) (by omega),
        hf0 (x + 1) (y + -1) (by omega), hf0 (x + 1) (y + 0) (by omega), boolToNat_false]
      have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
      have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
      have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc with h0 | h1
      · have hm : (x + -1) % 2 = 1 := by omega
        have hp : (x + 1) % 2 = 1 := by omega
        simp [h0, hm, hp, boolToNat, lifeRule]
      · have hm : (x + -1) % 2 = 0 := by omega
        have hp : (x + 1) % 2 = 0 := by omega
        simp [h1, hm, hp, boolToNat, lifeRule]
    · -- d = 7: 仅 d=6 贡献 1 活邻 => ≤ 1 活邻
      apply hkill_le1
      simp only [liveNeighbors, coordAdd,
        h26 (x + -1) (y + 0) (by omega), h26 (x + 0) (y + 1) (by omega),
        hf0 (x + -1) (y + -1) (by omega), hf0 (x + -1) (y + 1) (by omega),
        hf0 (x + 0) (y + -1) (by omega), hf0 (x + 1) (y + -1) (by omega),
        hf0 (x + 1) (y + 0) (by omega), hf0 (x + 1) (y + 1) (by omega), boolToNat_false]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -7: 仅 d=-6 贡献 1 活邻 => ≤ 1 活邻
      apply hkill_le1
      simp only [liveNeighbors, coordAdd,
        h26 (x + 0) (y + -1) (by omega), h26 (x + 1) (y + 0) (by omega),
        hf0 (x + -1) (y + -1) (by omega), hf0 (x + -1) (y + 0) (by omega),
        hf0 (x + -1) (y + 1) (by omega), hf0 (x + 0) (y + 1) (by omega),
        hf0 (x + 1) (y + -1) (by omega), hf0 (x + 1) (y + 1) (by omega), boolToNat_false]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 8: 仅 d=6 贡献至多 1 活邻 => ≤ 1 活邻
      apply hkill_le1
      simp only [liveNeighbors, coordAdd,
        h26 (x + -1) (y + 1) (by omega),
        hf0 (x + -1) (y + -1) (by omega), hf0 (x + -1) (y + 0) (by omega),
        hf0 (x + 0) (y + -1) (by omega), hf0 (x + 0) (y + 1) (by omega),
        hf0 (x + 1) (y + -1) (by omega), hf0 (x + 1) (y + 0) (by omega),
        hf0 (x + 1) (y + 1) (by omega), boolToNat_false]
      have := h01 (decide ((x + -1) % 2 = 1)); omega
    · -- d = -8: 仅 d=-6 贡献至多 1 活邻 => ≤ 1 活邻
      apply hkill_le1
      simp only [liveNeighbors, coordAdd,
        h26 (x + 1) (y + -1) (by omega),
        hf0 (x + -1) (y + -1) (by omega), hf0 (x + -1) (y + 0) (by omega),
        hf0 (x + -1) (y + 1) (by omega), hf0 (x + 0) (y + -1) (by omega),
        hf0 (x + 0) (y + 1) (by omega), hf0 (x + 1) (y + 0) (by omega),
        hf0 (x + 1) (y + 1) (by omega), boolToNat_false]
      have := h01 (decide ((x + 1) % 2 = 1)); omega

theorem evolve_diagSandwich_all_false (d₀ : Int) (f : Grid) (t : Nat) (ht : t ≥ 1) (p : Coord) :
    evolve (diagSandwich d₀ f) t p = false := by
  have hsplit : t = 1 + (t - 1) := by omega
  rw [hsplit, evolve_add]
  have h1 : evolve (diagSandwich d₀ f) 1 = fun _ => false :=
    funext (step_diagSandwich_all_false d₀ f)
  rw [h1]
  exact evolve_empty (t - 1) p

/-- **定理（45° 主对角线宽 ≤ 1 无超稳定构型）**：
    标准 B3/S23 中不存在任何落在单条 45° 对角线 `x - y = d₀` 上（长度任意大）的超稳定构型！ -/
theorem no_diagMinus1_superstable_pattern (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, p.1 - p.2 = d₀) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hdiag with ⟨d₀, hd₀⟩
  let c : Grid := diagSandwich d₀ seed.state
  have hc : MatchesSeed seed c := fun p hp => diagSandwich_on_line d₀ seed.state p (hd₀ p hp)
  rcases hss c hc with ⟨p, hp⟩
  rcases hp 1 with ⟨t, ht, hlive⟩
  rw [evolve_diagSandwich_all_false d₀ seed.state t ht p] at hlive
  cases hlive

/-- **定理（45° 反对角线宽 ≤ 1 无超稳定构型）**。 -/
theorem no_diagPlus1_superstable_pattern (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, p.1 + p.2 = u₀) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, q.1 - q.2 = d₀ := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]; omega
  apply no_diagMinus1_superstable_pattern rotSeed hrot
  intro c hc
  let c' : Grid := fun p => c (D4.rot270.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot270.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot270.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot90.apply (D4.rot270.apply p) = p := D4.apply_inv_left D4.rot270 p
    rw [hinv] at h
    exact h
  rcases hss c' hc' with ⟨p, hp⟩
  refine ⟨D4.rot270.apply p, fun T => ?_⟩
  rcases hp T with ⟨t, ht, hlive⟩
  rw [evolve_d4_equivariant D4.rot270 c t p] at hlive
  exact ⟨t, ht, hlive⟩

/-- **定理（45° 主对角线宽 ≤ 1 全可重燃定理）**：
    任何落在 `x - y = d₀` 上的有限构型（长度任意大）均满足原点任意晚时刻可重燃性 `IsReignitable`！ -/
theorem diagMinus1_reignitable (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, p.1 - p.2 = d₀) :
    IsReignitable seed := by
  rcases hdiag with ⟨d₀, hd₀⟩
  intro T
  let K : Nat := d₀.natAbs + T + 20
  let sw : Grid := diagSandwich d₀ seed.state
  let gl : Grid := gliderGrid (-(K : Int), (K : Int))
  let c : Grid := overlayGrid sw gl
  have hsw_zero : ∀ p : Coord, (p.1 - p.2) - d₀ ≤ -7 → sw p = false := by
    intro p hp
    simp only [sw, diagSandwich]
    have h0 : (p.1 - p.2) - d₀ ≠ 0 := by omega
    have h1 : ¬ ((p.1 - p.2) - d₀ = 1 ∨ (p.1 - p.2) - d₀ = -1 ∨ (p.1 - p.2) - d₀ = 3 ∨ (p.1 - p.2) - d₀ = -3) := by omega
    have h2 : ¬ ((p.1 - p.2) - d₀ = 2 ∨ (p.1 - p.2) - d₀ = -2 ∨ (p.1 - p.2) - d₀ = 6 ∨ (p.1 - p.2) - d₀ = -6) := by omega
    simp [h0, h1, h2]
  have hgl_zero : ∀ p : Coord, (p.1 - p.2) - d₀ ≥ -11 → gl p = false := by
    intro p hp
    cases hv : gl p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) 0 p hv
      dsimp only [K] at hb; omega
  have hc : MatchesSeed seed c := by
    intro p hp
    have hd : p.1 - p.2 = d₀ := hd₀ p hp
    have hgl0 : gl p = false := hgl_zero p (by omega)
    simp only [c, overlayGrid, hgl0, Bool.or_false]
    exact diagSandwich_on_line d₀ seed.state p hd
  have hstep1 : step c = step gl := by
    funext p
    by_cases hp : (p.1 - p.2) - d₀ ≥ -9
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = sw (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz := hgl_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.or_false]
      rw [step_local_agree hloc, step_diagSandwich_all_false]
      symm
      exact step_uniform_neighborhood gl p false (fun dx dy hx1 hx2 hy1 hy2 =>
        hgl_zero (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = gl (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz := hsw_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.false_or]
      rw [step_local_agree hloc]
  refine ⟨c, hc, 4 * K, by dsimp only [K]; omega, ?_⟩
  have hsplit : 4 * K = 1 + (4 * K - 1) := by dsimp only [K]; omega
  rw [hsplit, evolve_add]
  have he1 : evolve c 1 = evolve gl 1 := hstep1
  rw [he1, ← evolve_add, ← hsplit]
  exact glider_hits_origin K

/-- **定理（45° 反对角线宽 ≤ 1 全可重燃定理）**。 -/
theorem diagPlus1_reignitable (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, p.1 + p.2 = u₀) :
    IsReignitable seed := by
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, q.1 - q.2 = d₀ := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]; omega
  intro T
  rcases diagMinus1_reignitable rotSeed hrot T with ⟨c, hc, t, ht, hlive⟩
  let c' : Grid := fun p => c (D4.rot270.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot270.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot270.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot90.apply (D4.rot270.apply p) = p := D4.apply_inv_left D4.rot270 p
    rw [hinv] at h
    exact h
  refine ⟨c', hc', t, ht, ?_⟩
  rw [evolve_d4_equivariant D4.rot270 c t (0, 0)]
  exact hlive

theorem no_diagMinus1_deadCore (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, p.1 - p.2 = d₀) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (diagMinus1_reignitable seed hdiag)

theorem no_diagPlus1_deadCore (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, p.1 + p.2 = u₀) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (diagPlus1_reignitable seed hanti)

end IceNineLife

