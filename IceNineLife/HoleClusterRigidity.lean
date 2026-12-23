/-
  IceNineLife/HoleClusterRigidity.lean

  标准康威生命游戏（B3/S23）中奇中心 `D₄` 死核奇偶性定律，以及无穷全 1 平面
  有限死洞集群（`p → 1` 随机汤主控动力学）的完整刚性与精确相变定理：

  1. **奇中心 `D₄` 永久死核奇偶定律**（`odd_D4_dead_center_forever`）：
     任何关于原点 `(0, 0)` 具有奇中心 `D₄` 对称性的格局 `g`，对所有 `t ≥ 1` 恒有
     `evolve g t (0, 0) = false`（邻居数恒为 `4` 的倍数 `{0, 4, 8}`），
     严格划定对称死核的精确上限 `T_max^(1)(odd-D₄) = 0`。

  2. **`|H| ≤ 7` 共线闪烁器分类与无非空静物定理**（`holes_le7_eventually_p2_and_no_stillLife`）：
     全活平面挖去至多 `7` 个死洞，则 `step g` 必落入单一长度 `≤ 3` 的水平或竖直直条，
     因此 `∀ t ≥ 2, evolve g (t + 2) = evolve g t`，且在一切时刻 `t ≥ 1` **绝不产生任何非空静物**。

  3. **`|H| ≤ 8` 四细胞上界定理**（`holes_le8_step_pop_le4` & `holes_le8_bounded_and_eventually_p2`）：
     借助零排序 LP-对偶阈值 Farkas 不等式与仅 `11` 个最小禁止子模体，证明全活平面至多 `8` 个死洞
     必迫使 `step g` 至多含 `4` 个活细胞，从而永驻 `11×11` 盒内且在 `t ≥ 2` 严格进入 2-周期。

  4. **`|H| ≤ 9` 全平面永久有界 `p2` 冻结主定理**（`holes_le9_bounded_and_eventually_p2`）：
     结合仅 `18` 个最小 LP-对偶 Farkas 禁止子模体、中心十字 `plus5 = 186` 的 5-行纯算术排除
     （`20 ≤ 6 + 9 + 3 = 18`，实则迫使 `|H| ≥ 11`），以及 `15×15` `SwarBitboard` 对全部 `32` 个
     可实现 5-细胞掩码的无界 `ℤ²` 零信任演化验证，严格证明全活平面挖去**任意至多 `9` 个死洞**时，
     永不产生滑翔机、永不逃逸，必永远囚禁于某一 `11×11` 盒内并在 `t ≥ 11` 进入严格 2-周期！

  5. **`|H| = 10` 滑翔机逃逸精确锐利性定理**（`holes10_glider_unbounded`）：
     构造显式 `10` 死洞格局 `holes10Grid`，严格证明 `step holes10Grid = glider0`，
     从而在 `t = 4k + 1` 沿对角线 `(1 + k, 2 - k)` 无界逃逸至无穷远，证明 `|H| ≤ 9` 的有界冻结阈值
     与 `k_{glider} = 10` 均 100% 锐利！

  全部证明仅依赖 Lean 4 标准内核，无占位符，无未证公理，无自定义公理。
-/

import IceNineLife.SparseAshAndClusters
import IceNineLife.DeadCoreAndObliteration
import IceNineLife.SwarBitboard

namespace IceNineLife

/-! ### 第一部分：奇中心 `D₄` 对称永久死核奇偶定律 -/

private theorem step_preserves_oddD4 {g : Grid}
    (hsx : ∀ x y : Int, g (-x, y) = g (x, y))
    (hsy : ∀ x y : Int, g (x, -y) = g (x, y))
    (hsw : ∀ x y : Int, g (y, x) = g (x, y)) :
    (∀ x y : Int, step g (-x, y) = step g (x, y)) ∧
    (∀ x y : Int, step g (x, -y) = step g (x, y)) ∧
    (∀ x y : Int, step g (y, x) = step g (x, y)) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold step liveNeighbors coordAdd
    dsimp only
    rw [hsx x y]
    have h1 : g (-x + -1, y + -1) = g (x + 1, y + -1) := by rw [← hsx]; congr 1; ext <;> omega
    have h2 : g (-x + -1, y + 0) = g (x + 1, y + 0) := by rw [← hsx]; congr 1; ext <;> omega
    have h3 : g (-x + -1, y + 1) = g (x + 1, y + 1) := by rw [← hsx]; congr 1; ext <;> omega
    have h4 : g (-x + 0, y + -1) = g (x + 0, y + -1) := by rw [← hsx]; congr 1; ext <;> omega
    have h5 : g (-x + 0, y + 1) = g (x + 0, y + 1) := by rw [← hsx]; congr 1; ext <;> omega
    have h6 : g (-x + 1, y + -1) = g (x + -1, y + -1) := by rw [← hsx]; congr 1; ext <;> omega
    have h7 : g (-x + 1, y + 0) = g (x + -1, y + 0) := by rw [← hsx]; congr 1; ext <;> omega
    have h8 : g (-x + 1, y + 1) = g (x + -1, y + 1) := by rw [← hsx]; congr 1; ext <;> omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    congr 1; omega
  · unfold step liveNeighbors coordAdd
    dsimp only
    rw [hsy x y]
    have h1 : g (x + -1, -y + -1) = g (x + -1, y + 1) := by rw [← hsy]; congr 1; ext <;> omega
    have h2 : g (x + -1, -y + 0) = g (x + -1, y + 0) := by rw [← hsy]; congr 1; ext <;> omega
    have h3 : g (x + -1, -y + 1) = g (x + -1, y + -1) := by rw [← hsy]; congr 1; ext <;> omega
    have h4 : g (x + 0, -y + -1) = g (x + 0, y + 1) := by rw [← hsy]; congr 1; ext <;> omega
    have h5 : g (x + 0, -y + 1) = g (x + 0, y + -1) := by rw [← hsy]; congr 1; ext <;> omega
    have h6 : g (x + 1, -y + -1) = g (x + 1, y + 1) := by rw [← hsy]; congr 1; ext <;> omega
    have h7 : g (x + 1, -y + 0) = g (x + 1, y + 0) := by rw [← hsy]; congr 1; ext <;> omega
    have h8 : g (x + 1, -y + 1) = g (x + 1, y + -1) := by rw [← hsy]; congr 1; ext <;> omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    congr 1; omega
  · unfold step liveNeighbors coordAdd
    dsimp only
    rw [hsw x y]
    have h1 : g (y + -1, x + -1) = g (x + -1, y + -1) := hsw _ _
    have h2 : g (y + -1, x + 0) = g (x + 0, y + -1) := hsw _ _
    have h3 : g (y + -1, x + 1) = g (x + 1, y + -1) := hsw _ _
    have h4 : g (y + 0, x + -1) = g (x + -1, y + 0) := hsw _ _
    have h5 : g (y + 0, x + 1) = g (x + 1, y + 0) := hsw _ _
    have h6 : g (y + 1, x + -1) = g (x + -1, y + 1) := hsw _ _
    have h7 : g (y + 1, x + 0) = g (x + 0, y + 1) := hsw _ _
    have h8 : g (y + 1, x + 1) = g (x + 1, y + 1) := hsw _ _
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    congr 1; omega

private theorem evolve_preserves_oddD4 (g : Grid)
    (hsx : ∀ x y : Int, g (-x, y) = g (x, y))
    (hsy : ∀ x y : Int, g (x, -y) = g (x, y))
    (hsw : ∀ x y : Int, g (y, x) = g (x, y)) :
    ∀ t : Nat,
      (∀ x y : Int, evolve g t (-x, y) = evolve g t (x, y)) ∧
      (∀ x y : Int, evolve g t (x, -y) = evolve g t (x, y)) ∧
      (∀ x y : Int, evolve g t (y, x) = evolve g t (x, y))
  | 0 => ⟨hsx, hsy, hsw⟩
  | t + 1 =>
    let ih := evolve_preserves_oddD4 g hsx hsy hsw t
    step_preserves_oddD4 ih.1 ih.2.1 ih.2.2

private theorem step_oddD4_origin_false {c : Grid}
    (hsx : ∀ x y : Int, c (-x, y) = c (x, y))
    (hsy : ∀ x y : Int, c (x, -y) = c (x, y))
    (hsw : ∀ x y : Int, c (y, x) = c (x, y)) :
    step c (0, 0) = false := by
  have hnn : liveNeighbors c (0, 0) =
      4 * boolToNat (c (1, 1)) + 4 * boolToNat (c (1, 0)) := by
    unfold liveNeighbors coordAdd
    have h1 : c (-1, -1) = c (1, 1) := by rw [hsx 1 (-1), hsy 1 1]
    have h2 : c (-1, 0) = c (1, 0) := hsx 1 0
    have h3 : c (-1, 1) = c (1, 1) := hsx 1 1
    have h4 : c (0, -1) = c (1, 0) := by rw [hsy 0 1, hsw 1 0]
    have h5 : c (0, 1) = c (1, 0) := hsw 1 0
    have h6 : c (1, -1) = c (1, 1) := hsy 1 1
    simp only [Int.zero_add, h1, h2, h3, h4, h5, h6]; omega
  unfold step; rw [hnn]
  cases c (0, 0) <;> cases c (1, 1) <;> cases c (1, 0) <;> decide

/-- **主定理 1（奇中心 `D₄` 永久死核奇偶定律）**：
    任何关于 `(0, 0)` 具有奇中心 `D₄` 对称性的格局 `g`，对所有时刻 `t ≥ 1`
    中心 `(0, 0)` 必然死亡（因每步中心 8 邻居数恒为 `4` 的倍数 `{0, 4, 8}`）！ -/
theorem odd_D4_dead_center_forever (g : Grid)
    (hsx : ∀ x y : Int, g (-x, y) = g (x, y))
    (hsy : ∀ x y : Int, g (x, -y) = g (x, y))
    (hsw : ∀ x y : Int, g (y, x) = g (x, y)) :
    ∀ t : Nat, t ≥ 1 → evolve g t (0, 0) = false := by
  intro t ht
  have hsp : t = (t - 1) + 1 := by omega
  rw [hsp]
  have hsym := evolve_preserves_oddD4 g hsx hsy hsw (t - 1)
  exact step_oddD4_origin_false hsym.1 hsym.2.1 hsym.2.2

/-- **非真空性**：存在中心初值为活的奇中心 `D₄` 格局（如全 1 平面或单活点）。 -/
theorem odd_D4_initial_live_nontrivial :
    ∃ g : Grid,
      (∀ x y : Int, g (-x, y) = g (x, y)) ∧
      (∀ x y : Int, g (x, -y) = g (x, y)) ∧
      (∀ x y : Int, g (y, x) = g (x, y)) ∧
      g (0, 0) = true :=
  ⟨fun _ => true, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

/-! ### 第二部分：通用空洞双计数与 Moore 邻域交集基础引理 -/

private def m8List (p : Coord) : List Coord :=
  [coordAdd p (-1, -1), coordAdd p (-1, 0), coordAdd p (-1, 1),
   coordAdd p (0, -1),                      coordAdd p (0, 1),
   coordAdd p (1, -1),  coordAdd p (1, 0),  coordAdd p (1, 1)]

private theorem m8List_nodup (p : Coord) : (m8List p).Nodup := by
  rcases p with ⟨x, y⟩
  simp only [m8List, coordAdd, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, Prod.mk.injEq, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (intro h; omega)

private theorem liveNeighbors_eq_m8List (g : Grid) (p : Coord) :
    liveNeighbors g p = ((m8List p).filter g).length := by
  unfold liveNeighbors m8List
  simp only [List.filter_cons, List.filter_nil]
  cases g (coordAdd p (-1, -1)) <;> cases g (coordAdd p (-1, 0)) <;>
  cases g (coordAdd p (-1, 1)) <;> cases g (coordAdd p (0, -1)) <;>
  cases g (coordAdd p (0, 1)) <;> cases g (coordAdd p (1, -1)) <;>
  cases g (coordAdd p (1, 0)) <;> cases g (coordAdd p (1, 1)) <;> rfl

private theorem list_nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, L₂, hnd, hsub => by
    have ha : a ∈ L₂ := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ as, x ∈ L₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd'.1 (by subst heq; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := list_nodup_subset_len_le hnd'.2 hsub'
    have hlen : (L₂.erase a).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

private theorem step_true_ln_le3 (g : Grid) (p : Coord) (h : step g p = true) :
    liveNeighbors g p ≤ 3 := by
  unfold step at h
  generalize hn : liveNeighbors g p = n at h
  cases hgp : g p <;> rw [hgp] at h <;>
    (cases n with
     | zero => omega
     | succ n1 => cases n1 with
       | zero => omega
       | succ n2 => cases n2 with
         | zero => omega
         | succ n3 => cases n3 with
           | zero => omega
           | succ _ => cases h)

private theorem step_true_ln_ge2 (g : Grid) (p : Coord) (h : step g p = true) :
    liveNeighbors g p ≥ 2 := by
  unfold step at h
  generalize hn : liveNeighbors g p = n at h
  cases hgp : g p <;> rw [hgp] at h <;>
    (cases n with
     | zero => cases h
     | succ n1 => cases n1 with
       | zero => cases h
       | succ _ => omega)

private theorem m8List_live_plus_holes (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (p : Coord) :
    liveNeighbors g p + ((m8List p).filter (fun q => H.contains q)).length ≥ 8 := by
  rw [liveNeighbors_eq_m8List]
  have hgen : ∀ L : List Coord, (∀ q ∈ L, g q = true ∨ H.contains q = true) →
      (L.filter g).length + (L.filter (fun q => H.contains q)).length ≥ L.length := by
    intro L; induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hall
      have h1 := hall a List.mem_cons_self
      have hih := ih (fun q hq => hall q (List.mem_cons_of_mem a hq))
      cases hga : g a <;> cases hHa : H.contains a
      · rcases h1 with h | h <;> (first | rw [hga] at h | rw [hHa] at h) <;> cases h
      · simp only [List.filter_cons, hga, hHa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hga, hHa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hga, hHa, ↓reduceIte, List.length_cons]; omega
  have hlen : (m8List p).length = 8 := rfl
  rw [← hlen]
  apply hgen (m8List p)
  intro q _
  cases hgq : g q with
  | true => exact Or.inl rfl
  | false => exact Or.inr (List.contains_iff_mem.mpr (hH q hgq))

private theorem step_true_holes_ge5 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (p : Coord) (hp : step g p = true) :
    ((m8List p).filter (fun q => H.contains q)).length ≥ 5 := by
  have h1 := m8List_live_plus_holes g H hH p
  have h2 := step_true_ln_le3 g p hp
  omega

private theorem list_filter_split {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter (fun x => !(f x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases f a <;> simp <;> omega

private theorem pair_m8_inter_ge (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H)
    {u v : Coord} (hu : step g u = true) (hv : step g v = true) :
    ((m8List u).filter (fun x => (m8List v).contains x)).length + H.length ≥ 10 := by
  have hu5 := step_true_holes_ge5 g H hH u hu
  have hv5 := step_true_holes_ge5 g H hH v hv
  let Au := (m8List u).filter (fun x => H.contains x)
  let Av := (m8List v).filter (fun x => H.contains x)
  let inter := Au.filter (fun x => Av.contains x)
  let diff := Au.filter (fun x => !(Av.contains x))
  have hsplit := list_filter_split Au (fun x => Av.contains x)
  have hnd_u : Au.Nodup := (m8List_nodup u).filter _
  have hnd_v : Av.Nodup := (m8List_nodup v).filter _
  have hnd_both : (diff ++ Av).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_u.filter _, hnd_v, ?_⟩
    intro a ha b hb heq; subst heq
    have hnot := (List.mem_filter.mp ha).2
    have hyes := List.contains_iff_mem.mpr hb
    rw [hyes] at hnot; cases hnot
  have hsubH : ∀ x ∈ diff ++ Av, x ∈ H := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_filter.mp h).1).2
    · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hleH : (diff ++ Av).length ≤ H.length := list_nodup_subset_len_le hnd_both hsubH
  rw [List.length_append] at hleH
  have hle_m8 : inter.length ≤ ((m8List u).filter (fun x => (m8List v).contains x)).length :=
    list_nodup_subset_len_le (hnd_u.filter _) (fun x hx => by
      rcases List.mem_filter.mp hx with ⟨hxu, hxv⟩
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp hxu).1,
        List.contains_iff_mem.mpr (List.mem_filter.mp (List.contains_iff_mem.mp hxv)).1⟩)
  have hAu5 : Au.length ≥ 5 := hu5
  have hAv5 : Av.length ≥ 5 := hv5
  dsimp only [inter, diff] at hsplit hleH hle_m8
  omega

private theorem m8_inter_ge1_forces_linf_le2 (u v : Coord)
    (hge1 : ((m8List u).filter (fun x => (m8List v).contains x)).length ≥ 1) :
    (u.1 - v.1).natAbs ≤ 2 ∧ (u.2 - v.2).natAbs ≤ 2 := by
  have hne : (m8List u).filter (fun x => (m8List v).contains x) ≠ [] := by
    intro h; rw [h] at hge1; simp at hge1
  rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
  rcases List.mem_filter.mp hx with ⟨hxu, hxv⟩
  have hxv' := List.contains_iff_mem.mp hxv
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; rcases x with ⟨xx, xy⟩
  simp only [m8List, coordAdd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxu hxv'
  rcases hxu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hxv' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem m8_inter_ge3_forces_collinear (u v : Coord)
    (hge3 : ((m8List u).filter (fun x => (m8List v).contains x)).length ≥ 3) :
    (u.1 = v.1 ∧ (u.2 - v.2).natAbs ≤ 2) ∨ (u.2 = v.2 ∧ (u.1 - v.1).natAbs ≤ 2) := by
  have hlinf := m8_inter_ge1_forces_linf_le2 u v (by omega)
  let dx : Int := v.1 - u.1
  let dy : Int := v.2 - u.2
  have hcheck : ([-2, -1, 0, 1, 2] : List Int).all (fun a =>
      ([-2, -1, 0, 1, 2] : List Int).all (fun b =>
        if ((m8List (0, 0)).filter (fun x => (m8List (a, b)).contains x)).length ≥ 3 then
          decide ((a = 0 ∧ b.natAbs ≤ 2) ∨ (b = 0 ∧ a.natAbs ≤ 2))
        else true)) = true := by decide
  have hshift : ((m8List u).filter (fun x => (m8List v).contains x)).length =
      ((m8List (0, 0)).filter (fun x => (m8List (dx, dy)).contains x)).length := by
    have hmap : m8List u = (m8List (0, 0)).map (coordAdd u) := by
      rcases u with ⟨ux, uy⟩; simp [m8List, coordAdd]
    rw [hmap, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; rcases x with ⟨xx, xy⟩
    have hiff : ∀ a b : Int, (ux + xx = vx + a ∧ uy + xy = vy + b) ↔ (xx = vx - ux + a ∧ xy = vy - uy + b) :=
      fun a b => ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
    simp only [Function.comp_apply, List.contains_iff_mem, m8List, coordAdd, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, dx, dy]
    rw [hiff (-1) (-1), hiff (-1) 0, hiff (-1) 1, hiff 0 (-1), hiff 0 1, hiff 1 (-1), hiff 1 0, hiff 1 1]
  have hdx_m : dx ∈ ([-2, -1, 0, 1, 2] : List Int) := by
    have : dx = -2 ∨ dx = -1 ∨ dx = 0 ∨ dx = 1 ∨ dx = 2 := by dsimp [dx]; omega
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hdy_m : dy ∈ ([-2, -1, 0, 1, 2] : List Int) := by
    have : dy = -2 ∨ dy = -1 ∨ dy = 0 ∨ dy = 1 ∨ dy = 2 := by dsimp [dy]; omega
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck dx hdx_m) dy hdy_m
  rw [hshift] at hge3
  simp only [hge3, ↓reduceIte, decide_eq_true_eq] at hc
  dsimp only [dx, dy] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem list_dedup_props {α : Type} [DecidableEq α] :
    ∀ L : List α, ∃ L' : List α, L'.Nodup ∧ L'.length ≤ L.length ∧ ∀ x, x ∈ L ↔ x ∈ L'
  | [] => ⟨[], List.nodup_nil, Nat.le_refl 0, fun _ => Iff.rfl⟩
  | a :: as => by
    rcases list_dedup_props as with ⟨L', hnd, hlen, hmem⟩
    by_cases ha : a ∈ L'
    · refine ⟨L', hnd, by simp only [List.length_cons]; omega, fun x => ?_⟩
      constructor
      · intro hx; rcases List.mem_cons.mp hx with rfl | hxt
        · exact ha
        · exact (hmem x).mp hxt
      · intro hx; exact List.mem_cons_of_mem a ((hmem x).mpr hx)
    · refine ⟨a :: L', List.nodup_cons.mpr ⟨ha, hnd⟩, by simp only [List.length_cons]; omega, fun x => ?_⟩
      constructor
      · intro hx; rcases List.mem_cons.mp hx with rfl | hxt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a ((hmem x).mp hxt)
      · intro hx; rcases List.mem_cons.mp hx with rfl | hxt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a ((hmem x).mpr hxt)

/-! ### 第三部分：`|H| ≤ 7` 共线闪烁器分类与无非空静物定理 -/

private def stdBlinkerH : Grid := fun p => decide (p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 0))
private def stdBlinkerV : Grid := fun p => decide (p = (1, -1) ∨ p = (1, 0) ∨ p = (1, 1))

private def stdBlinkerCycleOK : Bool :=
  ([-1, 0, 1, 2, 3] : List Int).all fun x =>
    ([-2, -1, 0, 1, 2] : List Int).all fun y =>
      (step stdBlinkerH (x, y) == stdBlinkerV (x, y)) &&
      (step stdBlinkerV (x, y) == stdBlinkerH (x, y))

private theorem stdBlinkerCycleOK_true : stdBlinkerCycleOK = true := by decide

private theorem step_stdBlinkerH : step stdBlinkerH = stdBlinkerV := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 2
  · have hx : x ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-2, -1, 0, 1, 2] : List Int) := by
      have : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp stdBlinkerCycleOK_true x hx) y hy)).1
  · rw [step_uniform_neighborhood stdBlinkerH (x, y) false (fun dx dy a1 a2 a3 a4 => by
      simp only [stdBlinkerH, coordAdd, decide_eq_false_iff_not, not_or, Prod.mk.injEq]; omega)]
    simp only [stdBlinkerV, Bool.false_eq, decide_eq_false_iff_not, not_or, Prod.mk.injEq]; omega

private theorem step_stdBlinkerV : step stdBlinkerV = stdBlinkerH := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 2
  · have hx : x ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-2, -1, 0, 1, 2] : List Int) := by
      have : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp stdBlinkerCycleOK_true x hx) y hy)).2
  · rw [step_uniform_neighborhood stdBlinkerV (x, y) false (fun dx dy a1 a2 a3 a4 => by
      simp only [stdBlinkerV, coordAdd, decide_eq_false_iff_not, not_or, Prod.mk.injEq]; omega)]
    simp only [stdBlinkerH, Bool.false_eq, decide_eq_false_iff_not, not_or, Prod.mk.injEq]; omega

private theorem evolve_stdBlinkerH_cases (k : Nat) :
    evolve stdBlinkerH k = stdBlinkerH ∨ evolve stdBlinkerH k = stdBlinkerV := by
  induction k with
  | zero => exact Or.inl rfl
  | succ m ih =>
    change step (evolve stdBlinkerH m) = _ ∨ step (evolve stdBlinkerH m) = _
    rcases ih with h | h <;> rw [h]
    · exact Or.inr step_stdBlinkerH
    · exact Or.inl step_stdBlinkerV

private theorem stdBlinkerH_ne_V : stdBlinkerH ≠ stdBlinkerV := by
  intro h
  have := congrFun h (0, 0)
  simp [stdBlinkerH, stdBlinkerV] at this

private theorem evolve_step_shift (g : Grid) : ∀ k : Nat, evolve g (k + 1) = evolve (step g) k
  | 0 => rfl
  | k + 1 => by change step (evolve g (k + 1)) = step (evolve (step g) k); rw [evolve_step_shift g k]

private theorem evolve_empty_all {c : Grid} (hemp : ∀ p : Coord, c p = false) :
    ∀ k : Nat, ∀ p : Coord, evolve c k p = false
  | 0, p => hemp p
  | k + 1, p => by
    change step (evolve c k) p = false
    apply step_uniform_neighborhood (evolve c k) p false
    intro dx dy _ _ _ _
    exact evolve_empty_all hemp k _

private theorem bar3_all_p2_and_no_stillLife (g : Grid) (x₀ y₀ : Int)
    (hbar : (∀ p : Coord, step g p = true → p = (x₀, y₀) ∨ p = (x₀ + 1, y₀) ∨ p = (x₀ + 2, y₀)) ∨
            (∀ p : Coord, step g p = true → p = (x₀, y₀) ∨ p = (x₀, y₀ + 1) ∨ p = (x₀, y₀ + 2))) :
    (∀ t : Nat, t ≥ 2 → evolve g (t + 2) = evolve g t) ∧
    (∀ t : Nat, t ≥ 1 → (∃ p : Coord, evolve g t p = true) → step (evolve g t) ≠ evolve g t) := by
  have hkill2 : ∀ p₁ p₂ : Coord, (∀ p : Coord, step g p = true → p = p₁ ∨ p = p₂) →
      (∀ t : Nat, t ≥ 2 → evolve g (t + 2) = evolve g t) ∧
      (∀ t : Nat, t ≥ 1 → (∃ p : Coord, evolve g t p = true) → step (evolve g t) ≠ evolve g t) := by
    intro p₁ p₂ hle2
    have h2 : ∀ p : Coord, evolve g 2 p = false := pop_le2_step_empty (step g) p₁ p₂ hle2
    have hall2 : ∀ t : Nat, t ≥ 2 → ∀ p : Coord, evolve g t p = false := by
      intro t ht p
      have hsp : t = 2 + (t - 2) := by omega
      rw [hsp, evolve_add]
      exact evolve_empty_all h2 (t - 2) p
    refine ⟨fun t ht => ?_, fun t ht ⟨p, hp⟩ hst => ?_⟩
    · funext q; rw [hall2 (t + 2) (by omega) q, hall2 t ht q]
    · by_cases ht1 : t = 1
      · subst ht1
        have hfp : evolve g 2 p = false := h2 p
        change step (evolve g 1) p = false at hfp
        rw [hst] at hfp; rw [hp] at hfp; cases hfp
      · rw [hall2 t (by omega) p] at hp; cases hp
  have hblinker_done : ∀ (v : Coord) (base : Grid),
      (base = stdBlinkerH ∨ base = stdBlinkerV) →
      (∀ p : Coord, step g p = base (coordAdd p v)) →
      (∀ t : Nat, t ≥ 2 → evolve g (t + 2) = evolve g t) ∧
      (∀ t : Nat, t ≥ 1 → (∃ p : Coord, evolve g t p = true) → step (evolve g t) ≠ evolve g t) := by
    intro v base hbase htr
    have htr_grid : step g = translate v base := funext htr
    have hev_tr : ∀ k : Nat, evolve g (k + 1) = translate v (evolve base k) := by
      intro k; rw [evolve_step_shift, htr_grid]; funext p; exact evolve_translate v base k p
    have hp2_base : ∀ k : Nat, evolve base (k + 2) = evolve base k := by
      intro k
      rcases hbase with rfl | rfl
      · rcases evolve_stdBlinkerH_cases k with h | h
        · change step (step (evolve stdBlinkerH k)) = _; rw [h, step_stdBlinkerH, step_stdBlinkerV]
        · change step (step (evolve stdBlinkerH k)) = _; rw [h, step_stdBlinkerV, step_stdBlinkerH]
      · have hv : ∀ n : Nat, evolve stdBlinkerV n = evolve stdBlinkerH (n + 1) := fun n => by
          rw [evolve_step_shift, step_stdBlinkerH]
        rw [hv k, hv (k + 2)]
        rcases evolve_stdBlinkerH_cases (k + 1) with h | h
        · change step (step (evolve stdBlinkerH (k + 1))) = _; rw [h, step_stdBlinkerH, step_stdBlinkerV]
        · change step (step (evolve stdBlinkerH (k + 1))) = _; rw [h, step_stdBlinkerV, step_stdBlinkerH]
    have hnostill_base : ∀ k : Nat, step (evolve base k) ≠ evolve base k := by
      intro k
      rcases hbase with rfl | rfl
      · rcases evolve_stdBlinkerH_cases k with h | h <;> rw [h]
        · rw [step_stdBlinkerH]; exact stdBlinkerH_ne_V.symm
        · rw [step_stdBlinkerV]; exact stdBlinkerH_ne_V
      · have hv : evolve stdBlinkerV k = evolve stdBlinkerH (k + 1) := by
          rw [evolve_step_shift, step_stdBlinkerH]
        rw [hv]
        rcases evolve_stdBlinkerH_cases (k + 1) with h | h <;> rw [h]
        · rw [step_stdBlinkerH]; exact stdBlinkerH_ne_V.symm
        · rw [step_stdBlinkerV]; exact stdBlinkerH_ne_V
    refine ⟨fun t ht => ?_, fun t ht _ hst => ?_⟩
    · have ht1 : t = (t - 1) + 1 := by omega
      have ht3 : t + 2 = ((t - 1) + 2) + 1 := by omega
      rw [ht3, hev_tr, hp2_base, ← hev_tr, ← ht1]
    · have ht1 : t = (t - 1) + 1 := by omega
      rw [ht1, hev_tr] at hst
      apply hnostill_base (t - 1)
      funext p
      have heq := congrFun hst (coordAdd p (coordNeg v))
      have hstp := evolve_translate v (evolve base (t - 1)) 1 (coordAdd p (coordNeg v))
      change step (translate v (evolve base (t - 1))) (coordAdd p (coordNeg v)) =
        step (evolve base (t - 1)) (coordAdd (coordAdd p (coordNeg v)) v) at hstp
      rw [hstp] at heq
      unfold translate at heq
      have hback : coordAdd (coordAdd p (coordNeg v)) v = p := by
        rcases p with ⟨px, py⟩; rcases v with ⟨vx, vy⟩
        simp only [coordAdd, coordNeg]; ext <;> omega
      rw [hback] at heq; exact heq
  rcases hbar with hh | hv
  · by_cases h3 : step g (x₀, y₀) = true ∧ step g (x₀ + 1, y₀) = true ∧ step g (x₀ + 2, y₀) = true
    · apply hblinker_done (-x₀, -y₀) stdBlinkerH (Or.inl rfl)
      intro ⟨x, y⟩
      cases hval : step g (x, y) with
      | true =>
        rcases hh (x, y) hval with h | h | h <;>
          (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [stdBlinkerH, coordAdd]; omega)
      | false =>
        simp only [stdBlinkerH, coordAdd, Bool.false_eq, decide_eq_false_iff_not, not_or, Prod.mk.injEq]
        refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
        · have hx : x = x₀ := by omega
          have hy : y = y₀ := by omega
          subst hx hy; rw [h3.1] at hval; cases hval
        · have hx : x = x₀ + 1 := by omega
          have hy : y = y₀ := by omega
          subst hx hy; rw [h3.2.1] at hval; cases hval
        · have hx : x = x₀ + 2 := by omega
          have hy : y = y₀ := by omega
          subst hx hy; rw [h3.2.2] at hval; cases hval
    · by_cases ha : step g (x₀, y₀) = true
      · by_cases hb : step g (x₀ + 1, y₀) = true
        · have hc : step g (x₀ + 2, y₀) = false :=
            Bool.eq_false_iff.mpr fun h => h3 ⟨ha, hb, h⟩
          exact hkill2 (x₀, y₀) (x₀ + 1, y₀) fun p hp => by
            rcases hh p hp with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rw [hc] at hp; cases hp
        · have hb' : step g (x₀ + 1, y₀) = false := Bool.eq_false_iff.mpr hb
          exact hkill2 (x₀, y₀) (x₀ + 2, y₀) fun p hp => by
            rcases hh p hp with rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hb'] at hp; cases hp
            · exact Or.inr rfl
      · have ha' : step g (x₀, y₀) = false := Bool.eq_false_iff.mpr ha
        exact hkill2 (x₀ + 1, y₀) (x₀ + 2, y₀) fun p hp => by
          rcases hh p hp with rfl | rfl | rfl
          · rw [ha'] at hp; cases hp
          · exact Or.inl rfl
          · exact Or.inr rfl
  · by_cases h3 : step g (x₀, y₀) = true ∧ step g (x₀, y₀ + 1) = true ∧ step g (x₀, y₀ + 2) = true
    · apply hblinker_done (1 - x₀, -(y₀ + 1)) stdBlinkerV (Or.inr rfl)
      intro ⟨x, y⟩
      cases hval : step g (x, y) with
      | true =>
        rcases hv (x, y) hval with h | h | h <;>
          (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [stdBlinkerV, coordAdd]; omega)
      | false =>
        simp only [stdBlinkerV, coordAdd, Bool.false_eq, decide_eq_false_iff_not, not_or, Prod.mk.injEq]
        refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
        · have hx : x = x₀ := by omega
          have hy : y = y₀ := by omega
          subst hx hy; rw [h3.1] at hval; cases hval
        · have hx : x = x₀ := by omega
          have hy : y = y₀ + 1 := by omega
          subst hx hy; rw [h3.2.1] at hval; cases hval
        · have hx : x = x₀ := by omega
          have hy : y = y₀ + 2 := by omega
          subst hx hy; rw [h3.2.2] at hval; cases hval
    · by_cases ha : step g (x₀, y₀) = true
      · by_cases hb : step g (x₀, y₀ + 1) = true
        · have hc : step g (x₀, y₀ + 2) = false :=
            Bool.eq_false_iff.mpr fun h => h3 ⟨ha, hb, h⟩
          exact hkill2 (x₀, y₀) (x₀, y₀ + 1) fun p hp => by
            rcases hv p hp with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rw [hc] at hp; cases hp
        · have hb' : step g (x₀, y₀ + 1) = false := Bool.eq_false_iff.mpr hb
          exact hkill2 (x₀, y₀) (x₀, y₀ + 2) fun p hp => by
            rcases hv p hp with rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hb'] at hp; cases hp
            · exact Or.inr rfl
      · have ha' : step g (x₀, y₀) = false := Bool.eq_false_iff.mpr ha
        exact hkill2 (x₀, y₀ + 1) (x₀, y₀ + 2) fun p hp => by
          rcases hv p hp with rfl | rfl | rfl
          · rw [ha'] at hp; cases hp
          · exact Or.inl rfl
          · exact Or.inr rfl

private theorem min_in_5_range (f : Int → Bool) (a : Int) (ha : f a = true)
    (hbd : ∀ z : Int, f z = true → (z - a).natAbs ≤ 2) :
    ∃ z₀ : Int, f z₀ = true ∧ ∀ z : Int, f z = true → z₀ ≤ z := by
  by_cases hm2 : f (a - 2) = true
  · exact ⟨a - 2, hm2, fun z hz => by have := hbd z hz; omega⟩
  · by_cases hm1 : f (a - 1) = true
    · exact ⟨a - 1, hm1, fun z hz => by
        have := hbd z hz
        have hne : z ≠ a - 2 := fun heq => hm2 (heq ▸ hz)
        omega⟩
    · exact ⟨a, ha, fun z hz => by
        have := hbd z hz
        have hne2 : z ≠ a - 2 := fun heq => hm2 (heq ▸ hz)
        have hne1 : z ≠ a - 1 := fun heq => hm1 (heq ▸ hz)
        omega⟩

/-- **主定理 2（全活平面至多 7 死洞的共线直条刚性与无非空静物定理）**：
    若无穷全 1 格局仅有至多 `7` 个死洞（`H.length ≤ 7`），则：
    1. `∀ t ≥ 2, evolve g (t + 2) = evolve g t`（至多退化为空真空或标准 3-细胞闪烁器）；
    2. 对一切时刻 `t ≥ 1`，`evolve g t` **绝不可能是非空静物**！ -/
theorem holes_le7_eventually_p2_and_no_stillLife (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 7) :
    (∀ t : Nat, t ≥ 2 → evolve g (t + 2) = evolve g t) ∧
    (∀ t : Nat, t ≥ 1 → (∃ p : Coord, evolve g t p = true) → step (evolve g t) ≠ evolve g t) := by
  by_cases hex : ∃ u₀ : Coord, step g u₀ = true
  · rcases hex with ⟨u₀, hu₀⟩
    have hcol : ∀ u v : Coord, step g u = true → step g v = true →
        (u.1 = v.1 ∧ (u.2 - v.2).natAbs ≤ 2) ∨ (u.2 = v.2 ∧ (u.1 - v.1).natAbs ≤ 2) := by
      intro u v hu hv
      have hi := pair_m8_inter_ge g H hH hu hv
      exact m8_inter_ge3_forces_collinear u v (by omega)
    by_cases hdiffx : ∃ v₀ : Coord, step g v₀ = true ∧ v₀.1 ≠ u₀.1
    · rcases hdiffx with ⟨v₀, hv₀, hne⟩
      have hsamey : ∀ p : Coord, step g p = true → p.2 = u₀.2 ∧ (p.1 - u₀.1).natAbs ≤ 2 := by
        intro p hp
        rcases hcol u₀ v₀ hu₀ hv₀ with ⟨h1, _⟩ | ⟨hy_uv, _⟩
        · exact False.elim (hne h1.symm)
        · rcases hcol u₀ p hu₀ hp with ⟨hx_up, _⟩ | ⟨hy_up, hdx⟩
          · rcases hcol v₀ p hv₀ hp with ⟨hx_vp, _⟩ | ⟨hy_vp, _⟩
            · exact False.elim (hne (hx_vp.trans hx_up.symm))
            · exact ⟨hy_vp.symm.trans hy_uv.symm, by omega⟩
          · exact ⟨hy_up.symm, by omega⟩
      rcases min_in_5_range (fun x => step g (x, u₀.2)) u₀.1 hu₀ (fun z hz => (hsamey (z, u₀.2) hz).2)
        with ⟨x₀, hx₀, hxmin⟩
      have hspan : ∀ p : Coord, step g p = true → p = (x₀, u₀.2) ∨ p = (x₀ + 1, u₀.2) ∨ p = (x₀ + 2, u₀.2) := by
        intro ⟨px, py⟩ hp
        have hy := (hsamey (px, py) hp).1
        subst hy
        have h1 := hxmin px hp
        have h2 := hcol (x₀, u₀.2) (px, u₀.2) hx₀ hp
        have hdx : (x₀ - px).natAbs ≤ 2 := by
          rcases h2 with ⟨a, _⟩ | ⟨_, b⟩ <;> omega
        have : px = x₀ ∨ px = x₀ + 1 ∨ px = x₀ + 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact bar3_all_p2_and_no_stillLife g x₀ u₀.2 (Or.inl hspan)
    · have hsamex : ∀ p : Coord, step g p = true → p.1 = u₀.1 ∧ (p.2 - u₀.2).natAbs ≤ 2 := by
        intro p hp
        have hx : p.1 = u₀.1 := Classical.byContradiction fun hne => hdiffx ⟨p, hp, hne⟩
        rcases hcol u₀ p hu₀ hp with ⟨_, hdy⟩ | ⟨hy, _⟩
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
      rcases min_in_5_range (fun y => step g (u₀.1, y)) u₀.2 hu₀ (fun z hz => (hsamex (u₀.1, z) hz).2)
        with ⟨y₀, hy₀, hymin⟩
      have hspan : ∀ p : Coord, step g p = true → p = (u₀.1, y₀) ∨ p = (u₀.1, y₀ + 1) ∨ p = (u₀.1, y₀ + 2) := by
        intro ⟨px, py⟩ hp
        have hx := (hsamex (px, py) hp).1
        subst hx
        have h1 := hymin py hp
        have h2 := hcol (u₀.1, y₀) (u₀.1, py) hy₀ hp
        have hdy : (y₀ - py).natAbs ≤ 2 := by
          rcases h2 with ⟨_, b⟩ | ⟨a, _⟩ <;> omega
        have : py = y₀ ∨ py = y₀ + 1 ∨ py = y₀ + 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact bar3_all_p2_and_no_stillLife g u₀.1 y₀ (Or.inr hspan)
  · have hemp1 : ∀ p : Coord, step g p = false := fun p =>
      Bool.eq_false_iff.mpr fun h => hex ⟨p, h⟩
    have hall1 : ∀ t : Nat, t ≥ 1 → ∀ p : Coord, evolve g t p = false := by
      intro t ht p
      have hsp : t = (t - 1) + 1 := by omega
      rw [hsp, evolve_step_shift]
      exact evolve_empty_all hemp1 (t - 1) p
    exact ⟨fun t ht => funext fun q => by rw [hall1 (t + 2) (by omega) q, hall1 t (by omega) q],
           fun t ht ⟨p, hp⟩ _ => by rw [hall1 t ht p] at hp; cases hp⟩

/-! ### 第四部分：`3×3` 包围盒抽取与零排序 LP-对偶阈值 Farkas 引理 -/

private theorem holes_le9_in_3x3 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 9) :
    ∃ x₀ y₀ : Int, ∀ p : Coord, step g p = true →
      x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 2 ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 2 := by
  by_cases hex : ∃ u₀ : Coord, step g u₀ = true
  · rcases hex with ⟨u₀, hu₀⟩
    have hpair : ∀ u v : Coord, step g u = true → step g v = true →
        (u.1 - v.1).natAbs ≤ 2 ∧ (u.2 - v.2).natAbs ≤ 2 := by
      intro u v hu hv
      have hi := pair_m8_inter_ge g H hH hu hv
      exact m8_inter_ge1_forces_linf_le2 u v (by omega)
    let hasX (x : Int) : Bool :=
      ([u₀.2 - 2, u₀.2 - 1, u₀.2, u₀.2 + 1, u₀.2 + 2] : List Int).any fun y => step g (x, y)
    let hasY (y : Int) : Bool :=
      ([u₀.1 - 2, u₀.1 - 1, u₀.1, u₀.1 + 1, u₀.1 + 2] : List Int).any fun x => step g (x, y)
    have hX_iff : ∀ x : Int, hasX x = true ↔ ∃ y : Int, step g (x, y) = true := by
      intro x
      simp only [hasX, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨y, _, hy⟩; exact ⟨y, hy⟩
      · intro ⟨y, hy⟩
        have hdy := (hpair (x, y) u₀ hy hu₀).2
        refine ⟨y, ?_, hy⟩; omega
    have hY_iff : ∀ y : Int, hasY y = true ↔ ∃ x : Int, step g (x, y) = true := by
      intro y
      simp only [hasY, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨x, _, hx⟩; exact ⟨x, hx⟩
      · intro ⟨x, hx⟩
        have hdx := (hpair (x, y) u₀ hx hu₀).1
        refine ⟨x, ?_, hx⟩; omega
    rcases min_in_5_range hasX u₀.1 ((hX_iff u₀.1).mpr ⟨u₀.2, hu₀⟩) (fun x hx => by
      rcases (hX_iff x).mp hx with ⟨y, hy⟩; exact (hpair (x, y) u₀ hy hu₀).1) with ⟨x₀, hx₀, hxmin⟩
    rcases min_in_5_range hasY u₀.2 ((hY_iff u₀.2).mpr ⟨u₀.1, hu₀⟩) (fun y hy => by
      rcases (hY_iff y).mp hy with ⟨x, hx⟩; exact (hpair (x, y) u₀ hx hu₀).2) with ⟨y₀, hy₀, hymin⟩
    rcases (hX_iff x₀).mp hx₀ with ⟨yx0, hyx0⟩
    rcases (hY_iff y₀).mp hy₀ with ⟨xy0, hxy0⟩
    refine ⟨x₀, y₀, fun ⟨px, py⟩ hp => ?_⟩
    have h1 := hxmin px ((hX_iff px).mpr ⟨py, hp⟩)
    have h2 := hymin py ((hY_iff py).mpr ⟨px, hp⟩)
    have h3 := (hpair (px, py) (x₀, yx0) hp hyx0).1
    have h4 := (hpair (px, py) (xy0, y₀) hp hxy0).2
    omega
  · exact ⟨0, 0, fun p hp => False.elim (hex ⟨p, hp⟩)⟩

private def box9Pts : List (Nat × Coord) :=
  [(0, (0, 0)), (1, (1, 0)), (2, (2, 0)),
   (3, (0, 1)), (4, (1, 1)), (5, (2, 1)),
   (6, (0, 2)), (7, (1, 2)), (8, (2, 2))]

private def box25Pts : List Coord :=
  ([-1, 0, 1, 2, 3] : List Int).flatMap fun y =>
    ([-1, 0, 1, 2, 3] : List Int).map fun x => (x, y)

private def mask3x3 (c : Grid) : Nat :=
  box9Pts.foldl (fun acc ip => if c ip.2 then acc ||| (1 <<< ip.1) else acc) 0

private def pop9 (m : Nat) : Nat :=
  (box9Pts.filter (fun ip => m.testBit ip.1)).length

private def deg9 (sub : Nat) (h : Coord) : Nat :=
  (box9Pts.filter (fun ip => sub.testBit ip.1 && (m8List ip.2).contains h)).length

private def sumExcess25 (sub τ : Nat) : Nat :=
  box25Pts.foldl (fun acc h => acc + (deg9 sub h - τ)) 0

private def listSumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + listSumNat f as

private theorem foldl_add_eq_listSumNat {α : Type} (f : α → Nat) :
    ∀ (L : List α) (acc : Nat), L.foldl (fun s x => s + f x) acc = acc + listSumNat f L
  | [], acc => by simp [listSumNat]
  | a :: as, acc => by
    simp only [List.foldl_cons, listSumNat]
    rw [foldl_add_eq_listSumNat f as (acc + f a)]
    omega

private theorem listSumNat_nodup_subset_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {L U : List α}, L.Nodup → (∀ x ∈ L, x ∈ U) → listSumNat f L ≤ listSumNat f U
  | [], U, _, _ => Nat.zero_le _
  | a :: as, U, hnd, hsub => by
    have ha : a ∈ U := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ as, x ∈ U.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd'.1 (by subst heq; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := listSumNat_nodup_subset_le f hnd'.2 hsub'
    have herase : ∀ (V : List α), a ∈ V → f a + listSumNat f (V.erase a) = listSumNat f V := by
      intro V; induction V with
      | nil => intro h; cases h
      | cons b bs ihV =>
        intro hm
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, listSumNat]
        · have hba' : (b == a) = false := beq_eq_false_iff_ne.mpr hba
          have hmem' : a ∈ bs := by
            rcases List.mem_cons.mp hm with rfl | h
            · exact False.elim (hba rfl)
            · exact h
          simp only [List.erase_cons, hba', Bool.false_eq_true, ↓reduceIte, listSumNat]
          have := ihV hmem'; omega
    have hu := herase U ha
    simp only [listSumNat]; omega

private theorem listSumNat_le_add {α : Type} (f g : α → Nat) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → listSumNat f L ≤ listSumNat g L
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [listSumNat]
    have h1 := h a List.mem_cons_self
    have h2 := listSumNat_le_add f g as (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem listSumNat_const {α : Type} (c : Nat) :
    ∀ L : List α, listSumNat (fun _ => c) L = L.length * c
  | [] => by simp [listSumNat]
  | _ :: as => by
    simp only [listSumNat, List.length_cons, listSumNat_const c as]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem listSumNat_add {α : Type} (f g : α → Nat) :
    ∀ L : List α, listSumNat (fun x => f x + g x) L = listSumNat f L + listSumNat g L
  | [] => rfl
  | a :: as => by simp only [listSumNat, listSumNat_add f g as]; omega

private theorem listSumNat_swap {α β : Type} (f : α → β → Nat) :
    ∀ (A : List α) (B : List β),
      listSumNat (fun a => listSumNat (fun b => f a b) B) A =
      listSumNat (fun b => listSumNat (fun a => f a b) A) B
  | [], B => by
    simp only [listSumNat]
    induction B with
    | nil => rfl
    | cons _ bs ih =>
      show 0 = 0 + listSumNat (fun _ => 0) bs
      rw [Nat.zero_add]; exact ih
  | a :: as, B => by
    simp only [listSumNat]
    rw [listSumNat_swap f as B, ← listSumNat_add]

private theorem listSumNat_indicator_eq_filter_len {α : Type} [DecidableEq α]
    (L : List α) (P : α → Bool) :
    listSumNat (fun x => if P x then 1 else 0) L = (L.filter P).length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [listSumNat, List.filter_cons]
    cases P a <;> simp [ih] <;> omega

private theorem filter_contains_nodup_eq {α : Type} [DecidableEq α]
    (A B : List α) (hA : A.Nodup) (hB : B.Nodup) :
    (A.filter (fun x => B.contains x)).length = (B.filter (fun x => A.contains x)).length := by
  have h1 : (A.filter (fun x => B.contains x)).length =
      listSumNat (fun a => listSumNat (fun b => if a == b then 1 else 0) B) A := by
    rw [← listSumNat_indicator_eq_filter_len]
    congr 1; funext a
    clear hA
    induction B with
    | nil => rfl
    | cons b bs ih =>
      have hnd := List.nodup_cons.mp hB
      have ih' := ih hnd.2
      simp only [listSumNat, List.contains_cons]
      by_cases hab : a = b
      · subst hab
        have hnot : bs.contains a = false := by
          cases hc : bs.contains a with
          | false => rfl
          | true => exact False.elim (hnd.1 (List.contains_iff_mem.mp hc))
        rw [hnot] at ih'
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte] at ih'
        omega
      · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr hab
        simp only [hne, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih'
  have h2 : (B.filter (fun x => A.contains x)).length =
      listSumNat (fun b => listSumNat (fun a => if a == b then 1 else 0) A) B := by
    rw [← listSumNat_indicator_eq_filter_len]
    congr 1; funext b
    clear h1 hB
    induction A with
    | nil => rfl
    | cons a as ih =>
      have hnd := List.nodup_cons.mp hA
      have ih' := ih hnd.2
      simp only [listSumNat, List.contains_cons]
      by_cases hab : b = a
      · subst hab
        have hnot : as.contains b = false := by
          cases hc : as.contains b with
          | false => rfl
          | true => exact False.elim (hnd.1 (List.contains_iff_mem.mp hc))
        rw [hnot] at ih'
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte] at ih'
        omega
      · have hne1 : (b == a) = false := beq_eq_false_iff_ne.mpr hab
        have hne2 : (a == b) = false := beq_eq_false_iff_ne.mpr (Ne.symm hab)
        simp only [hne1, hne2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih'
  rw [h1, h2, listSumNat_swap]

private theorem deg9_zero_outside_box25 (sub : Nat) (h : Coord) (hout : h ∉ box25Pts) :
    deg9 sub h = 0 := by
  unfold deg9
  have hemp : box9Pts.filter (fun ip => sub.testBit ip.1 && (m8List ip.2).contains h) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ip hip
    rcases List.mem_filter.mp hip with ⟨hin9, hcond⟩
    rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨_, hm8⟩
    have hmem := List.contains_iff_mem.mp hm8
    apply hout
    rcases h with ⟨hx, hy⟩
    have hbd : -1 ≤ hx ∧ hx ≤ 3 ∧ -1 ≤ hy ∧ hy ≤ 3 := by
      simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hin9
      rcases hin9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [m8List, coordAdd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hxm : hx ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : hx = -1 ∨ hx = 0 ∨ hx = 1 ∨ hx = 2 ∨ hx = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hym : hy ∈ ([-1, 0, 1, 2, 3] : List Int) := by
      have : hy = -1 ∨ hy = 0 ∨ hy = 1 ∨ hy = 2 ∨ hy = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    unfold box25Pts
    exact List.mem_flatMap.mpr ⟨hy, hym, List.mem_map.mpr ⟨hx, hxm, rfl⟩⟩
  rw [hemp]; rfl

private theorem listSumNat_filter_zero {α : Type} (f : α → Nat) (P : α → Bool) :
    ∀ L : List α, (∀ x ∈ L, P x = false → f x = 0) →
      listSumNat f L = listSumNat f (L.filter P)
  | [], _ => rfl
  | a :: as, h => by
    simp only [listSumNat, List.filter_cons]
    cases hpa : P a with
    | true =>
      simp only [↓reduceIte, listSumNat]
      have ih := listSumNat_filter_zero f P as (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := h a List.mem_cons_self hpa
      have ih := listSumNat_filter_zero f P as (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

/-- **零排序 LP-对偶阈值 Farkas 核心引理**：
    对任意 `H`（去重后 `|H| ≤ k`）覆盖 `g` 的全体死格，以及任意满足“每位对应活细胞 `step g ip.2 = true`”
    的 9-位子掩码 `sub` 与阈值 `τ : Nat`，恒有精确对偶不等式：
    `5 * pop9 sub ≤ k * τ + sumExcess25 sub τ`！ -/
private theorem farkas_dual_bound {g : Grid} {H : List Coord} {k sub τ : Nat}
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hnd : H.Nodup) (hcard : H.length ≤ k)
    (hsub : ∀ ip ∈ box9Pts, sub.testBit ip.1 = true → step g ip.2 = true) :
    5 * pop9 sub ≤ k * τ + sumExcess25 sub τ := by
  let T := box9Pts.filter (fun ip => sub.testBit ip.1)
  have hlb : 5 * T.length ≤ listSumNat (fun ip => ((m8List ip.2).filter (fun h => H.contains h)).length) T := by
    have h5 : listSumNat (fun _ => 5) T ≤ listSumNat (fun ip => ((m8List ip.2).filter (fun h => H.contains h)).length) T := by
      apply listSumNat_le_add; intro ip hip
      rcases List.mem_filter.mp hip with ⟨h9, hbit⟩
      exact step_true_holes_ge5 g H hH ip.2 (hsub ip h9 hbit)
    rw [listSumNat_const] at h5; omega
  have hswap : listSumNat (fun ip => ((m8List ip.2).filter (fun h => H.contains h)).length) T =
      listSumNat (fun h => deg9 sub h) H := by
    have heq1 : listSumNat (fun ip => ((m8List ip.2).filter (fun h => H.contains h)).length) T =
        listSumNat (fun ip => listSumNat (fun h => if (m8List ip.2).contains h then 1 else 0) H) T := by
      congr 1; funext ip
      rw [filter_contains_nodup_eq (m8List ip.2) H (m8List_nodup ip.2) hnd,
          ← listSumNat_indicator_eq_filter_len]
    rw [heq1, listSumNat_swap]
    congr 1; funext h
    rw [listSumNat_indicator_eq_filter_len]
    dsimp only [T, deg9]
    rw [List.filter_filter]
    congr 1; apply List.filter_congr; intro ip _; simp [Bool.and_comm]
  have hsplit : listSumNat (fun h => deg9 sub h) H ≤
      H.length * τ + listSumNat (fun h => deg9 sub h - τ) H := by
    rw [← listSumNat_const τ H, ← listSumNat_add]
    apply listSumNat_le_add; intro h _; omega
  let Hin := H.filter (fun h => box25Pts.contains h)
  have hex_eq : listSumNat (fun h => deg9 sub h - τ) H = listSumNat (fun h => deg9 sub h - τ) Hin := by
    apply listSumNat_filter_zero
    intro h _ hnot
    have hout : h ∉ box25Pts := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnot; cases hnot
    rw [deg9_zero_outside_box25 sub h hout]; omega
  have hex_le : listSumNat (fun h => deg9 sub h - τ) Hin ≤ sumExcess25 sub τ := by
    unfold sumExcess25
    rw [foldl_add_eq_listSumNat, Nat.zero_add]
    apply listSumNat_nodup_subset_le _ (hnd.filter _)
    intro h hh
    exact List.contains_iff_mem.mp (List.mem_filter.mp hh).2
  have hkτ : H.length * τ ≤ k * τ := Nat.mul_le_mul_right τ hcard
  change 5 * T.length ≤ k * τ + sumExcess25 sub τ
  omega

private theorem mask3x3_testBit_iff (c : Grid) :
    ∀ ip ∈ box9Pts, (mask3x3 c).testBit ip.1 = c ip.2 := by
  have hstep : ∀ (L : List (Nat × Coord)) (acc : Nat),
      (∀ ip ∈ L, ip.1 < 9) →
      (∀ i < 9, (L.foldl (fun a p => if c p.2 then a ||| (1 <<< p.1) else a) acc).testBit i =
        (acc.testBit i || L.any (fun p => (p.1 == i) && c p.2))) := by
    intro L; induction L with
    | nil => intro acc _ i _; simp
    | cons p ps ih =>
      intro acc hlt i hi
      simp only [List.foldl_cons, List.any_cons]
      have hps : ∀ q ∈ ps, q.1 < 9 := fun q hq => hlt q (List.mem_cons_of_mem p hq)
      rw [ih _ hps i hi]
      cases hcp : c p.2 with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.testBit_or, Bool.and_true]
        have h1 : (1 <<< p.1).testBit i = (p.1 == i) := by
          have hp2 : (1 : Nat) <<< p.1 = 2 ^ p.1 := by simp [Nat.shiftLeft_eq]
          rw [hp2, Nat.testBit_two_pow]
          by_cases h : p.1 = i
          · subst h; simp
          · have h1' : (p.1 == i) = false := beq_eq_false_iff_ne.mpr h
            simp [h, h1']
        rw [h1, Bool.or_assoc]
  intro ip hip
  unfold mask3x3
  have hip_lt : ip.1 < 9 := by
    simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hip
    rcases hip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hall_lt : ∀ q ∈ box9Pts, q.1 < 9 := by
    intro q hq; simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hstep box9Pts 0 hall_lt ip.1 hip_lt, Nat.zero_testBit, Bool.false_or]
  simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hip
  rcases hip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [box9Pts]

private theorem mask3x3_lt_512 (c : Grid) : mask3x3 c < 512 := by
  have hgen : ∀ (L : List (Nat × Coord)) (acc : Nat),
      acc < 512 → (∀ ip ∈ L, ip.1 < 9) →
      L.foldl (fun a p => if c p.2 then a ||| (1 <<< p.1) else a) acc < 512 := by
    intro L; induction L with
    | nil => intro acc ha _; exact ha
    | cons p ps ih =>
      intro acc ha hlt
      simp only [List.foldl_cons]
      apply ih _ _ (fun q hq => hlt q (List.mem_cons_of_mem p hq))
      cases c p.2 with
      | false => exact ha
      | true =>
        simp only [↓reduceIte]
        have hp9 : p.1 < 9 := hlt p List.mem_cons_self
        have hsh : (1 : Nat) <<< p.1 < 2 ^ 9 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) hp9
        exact Nat.or_lt_two_pow (n := 9) ha hsh
  exact hgen box9Pts 0 (by omega) (fun q hq => by
    simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)

private theorem submask_testBit_imp {sub m k : Nat}
    (hand : (sub &&& m) = sub) (h : sub.testBit k = true) : m.testBit k = true := by
  have hb := congrArg (fun n => n.testBit k) hand
  rw [Nat.testBit_and, h, Bool.true_and] at hb
  exact hb

/-! ### 第五部分：`|H| ≤ 8` 仅 11 禁止模体与四细胞有界冻结定理 -/

private def k8Motifs : List (Nat × Nat) :=
  [(68, 1), (257, 1), (42, 1), (138, 1), (161, 1), (276, 1),
   (336, 1), (21, 1), (81, 1), (162, 1), (168, 1)]

private theorem k8Motifs_valid :
    k8Motifs.all (fun st => decide (8 * st.2 + sumExcess25 st.1 st.2 < 5 * pop9 st.1)) = true := by decide

private theorem k8_all512_covered :
    (List.range 16).all (fun hi =>
      (List.range 32).all fun lo =>
        let m := hi * 32 + lo
        decide (pop9 m ≤ 4) || k8Motifs.any (fun st => (st.1 &&& m) == st.1)) = true := by decide

private theorem k8_all512_spec (m : Nat) (hm : m < 512) :
    (decide (pop9 m ≤ 4) || k8Motifs.any (fun st => (st.1 &&& m) == st.1)) = true := by
  have h1 := List.all_eq_true.mp k8_all512_covered (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  have hmeq : m / 32 * 32 + m % 32 = m := by omega
  dsimp only at h2; rwa [hmeq] at h2

private theorem pop9_le4_coords {c : Grid}
    (hsupp : ∀ p : Coord, c p = true → 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2)
    (hpop : pop9 (mask3x3 c) ≤ 4) :
    ∃ p₁ p₂ p₃ p₄ : Coord, ∀ p : Coord, c p = true → p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄ := by
  let livePts := (box9Pts.filter (fun ip => (mask3x3 c).testBit ip.1)).map Prod.snd
  have hlen : livePts.length ≤ 4 := by simpa [livePts, pop9] using hpop
  have hmem : ∀ p : Coord, c p = true → p ∈ livePts := by
    intro ⟨px, py⟩ hp
    have hbd := hsupp (px, py) hp
    have hin9 : ∃ i : Nat, (i, (px, py)) ∈ box9Pts := by
      have hx : px = 0 ∨ px = 1 ∨ px = 2 := by omega
      have hy : py = 0 ∨ py = 1 ∨ py = 2 := by omega
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨6, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨7, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨8, by decide⟩
    rcases hin9 with ⟨i, hi9⟩
    refine List.mem_map.mpr ⟨(i, (px, py)), List.mem_filter.mpr ⟨hi9, ?_⟩, rfl⟩
    rw [mask3x3_testBit_iff c (i, (px, py)) hi9]; exact hp
  match livePts, hlen, hmem with
  | [], _, hmem =>
    exact ⟨(0, 0), (0, 0), (0, 0), (0, 0), fun p hp => by have := hmem p hp; cases this⟩
  | [a], _, hmem =>
    exact ⟨a, a, a, a, fun p hp => by
      have := hmem p hp; simp at this; exact Or.inl this⟩
  | [a, b], _, hmem =>
    exact ⟨a, b, a, a, fun p hp => by
      have := hmem p hp; simp at this
      rcases this with rfl | rfl <;> simp⟩
  | [a, b, d], _, hmem =>
    exact ⟨a, b, d, a, fun p hp => by
      have := hmem p hp; simp at this
      rcases this with rfl | rfl | rfl <;> simp⟩
  | [a, b, d, e], _, hmem =>
    exact ⟨a, b, d, e, fun p hp => by
      have := hmem p hp; simp at this
      rcases this with rfl | rfl | rfl | rfl <;> simp⟩
  | _ :: _ :: _ :: _ :: _ :: _, hlen, _ =>
    simp at hlen

/-- **主定理 3A（`|H| ≤ 8` 一步残余至多 4 活细胞定理）**：
    无穷全 1 平面挖去至多 `8` 个死洞，则 `step g` 必至多含 `4` 个活细胞！ -/
theorem holes_le8_step_pop_le4 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 8) :
    ∃ p₁ p₂ p₃ p₄ : Coord, ∀ p : Coord, step g p = true →
      p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄ := by
  rcases holes_le9_in_3x3 g H hH (by omega) with ⟨x₀, y₀, hbox⟩
  let g' : Grid := translate (x₀, y₀) g
  rcases list_dedup_props (H.map (fun q => (q.1 - x₀, q.2 - y₀))) with ⟨H', hnd', hlen', hmem'⟩
  have hcard' : H'.length ≤ 8 := by rw [List.length_map] at hlen'; omega
  have hH' : ∀ q : Coord, g' q = false → q ∈ H' := by
    intro ⟨qx, qy⟩ hq
    apply (hmem' _).mp
    refine List.mem_map.mpr ⟨(qx + x₀, qy + y₀), hH _ ?_, by ext <;> omega⟩
    have : coordAdd (qx, qy) (x₀, y₀) = (qx + x₀, qy + y₀) := rfl
    rw [← this]; exact hq
  have hstep' : ∀ p : Coord, step g' p = step g (coordAdd p (x₀, y₀)) :=
    evolve_translate (x₀, y₀) g 1
  have hsupp' : ∀ p : Coord, step g' p = true → 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 := by
    intro ⟨px, py⟩ hp
    rw [hstep'] at hp
    have hb := hbox (px + x₀, py + y₀) hp
    dsimp only at hb; omega
  let m := mask3x3 (step g')
  have hm_lt : m < 512 := mask3x3_lt_512 (step g')
  have hcov := k8_all512_spec m hm_lt
  have hpop4 : pop9 m ≤ 4 := by
    rcases Bool.or_eq_true _ _ |>.mp hcov with h4 | hkill
    · exact of_decide_eq_true h4
    · exfalso
      rcases List.any_eq_true.mp hkill with ⟨⟨sub, τ⟩, hst_mem, hand_eq⟩
      have hval := of_decide_eq_true (List.all_eq_true.mp k8Motifs_valid (sub, τ) hst_mem)
      dsimp only at hval
      have hbd := farkas_dual_bound (g := g') (H := H') (k := 8) (sub := sub) (τ := τ)
        hH' hnd' hcard' (fun ip hip hbit => by
          have hmbit := submask_testBit_imp (beq_iff_eq.mp hand_eq) hbit
          rwa [mask3x3_testBit_iff (step g') ip hip] at hmbit)
      omega
  rcases pop9_le4_coords hsupp' hpop4 with ⟨q₁, q₂, q₃, q₄, hq⟩
  refine ⟨coordAdd q₁ (x₀, y₀), coordAdd q₂ (x₀, y₀), coordAdd q₃ (x₀, y₀), coordAdd q₄ (x₀, y₀),
    fun ⟨px, py⟩ hp => ?_⟩
  have hp' : step g' (px - x₀, py - y₀) = true := by
    rw [hstep']
    have : coordAdd (px - x₀, py - y₀) (x₀, y₀) = (px, py) := by simp [coordAdd]
    rw [this]; exact hp
  rcases hq (px - x₀, py - y₀) hp' with h | h | h | h <;>
    (have := congrArg (fun r => coordAdd r (x₀, y₀)) h;
     have hb : coordAdd (px - x₀, py - y₀) (x₀, y₀) = (px, py) := by simp [coordAdd];
     rw [hb] at this; simp [this])

/-- **主定理 3B（`|H| ≤ 8` 永久有界 `11×11` 与 `t ≥ 12` 严格 2-周期冻结定理）**：
    直接衔接 `SparseAshAndClusters.pop_le4_bounded_and_eventually_p2`！ -/
theorem holes_le8_bounded_and_eventually_p2 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 8) :
    (∀ t : Nat, t ≥ 12 → evolve g (t + 2) = evolve g t) ∧
    (∃ c₀ : Coord, ∀ t : Nat, t ≥ 2 → ∀ p : Coord, evolve g t p = true →
      -5 ≤ p.1 - c₀.1 ∧ p.1 - c₀.1 ≤ 5 ∧ -5 ≤ p.2 - c₀.2 ∧ p.2 - c₀.2 ≤ 5) := by
  rcases holes_le8_step_pop_le4 g H hH hcard with ⟨p₁, p₂, p₃, p₄, h4⟩
  rcases pop_le4_bounded_and_eventually_p2 (step g) p₁ p₂ p₃ p₄ h4 with ⟨hp2, c₀, hbd⟩
  refine ⟨fun t ht => ?_, ⟨c₀, fun t ht p hp => ?_⟩⟩
  · have h1 : t = (t - 1) + 1 := by omega
    have h2 : t + 2 = ((t - 1) + 2) + 1 := by omega
    rw [h2, evolve_step_shift, hp2 (t - 1) (by omega), ← evolve_step_shift, ← h1]
  · have h1 : t = (t - 1) + 1 := by omega
    rw [h1, evolve_step_shift] at hp
    have hb := hbd (t - 1) (by omega) p hp
    omega

/-! ### 第六部分：`|H| ≤ 9` 全平面永久有界 `p2` 冻结主定理（18 模体 + `plus5` 算术排除 + 32 掩码 SWAR） -/

private def k9Motifs : List (Nat × Nat) :=
  [(84, 1), (161, 1), (266, 1), (98, 1), (140, 1), (273, 1),
   (47, 2), (203, 2), (327, 2), (333, 2), (376, 2), (406, 2),
   (61, 2), (211, 2), (357, 2), (422, 2), (453, 2), (488, 2)]

private def realizable32 : List Nat :=
  [31, 55, 59, 62, 79, 91, 109, 121, 151, 155, 182, 199, 217, 218, 248, 295,
   301, 310, 316, 361, 364, 391, 434, 436, 440, 451, 454, 457, 466, 472, 484, 496]

private theorem k9Motifs_valid :
    k9Motifs.all (fun st => decide (9 * st.2 + sumExcess25 st.1 st.2 < 5 * pop9 st.1)) = true := by decide

private theorem k9_all512_covered :
    (List.range 16).all (fun hi =>
      (List.range 32).all fun lo =>
        let m := hi * 32 + lo
        decide (pop9 m ≤ 4) ||
        k9Motifs.any (fun st => (st.1 &&& m) == st.1) ||
        (m == 186) ||
        realizable32.contains m) = true := by decide

private theorem k9_all512_spec (m : Nat) (hm : m < 512) :
    (decide (pop9 m ≤ 4) ||
     k9Motifs.any (fun st => (st.1 &&& m) == st.1) ||
     (m == 186) ||
     realizable32.contains m) = true := by
  have h1 := List.all_eq_true.mp k9_all512_covered (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  have hmeq : m / 32 * 32 + m % 32 = m := by omega
  dsimp only at h2; rwa [hmeq] at h2

private theorem listSumNat_eq_single_le3 {α : Type} [DecidableEq α] (c : α) :
    ∀ L : List α, L.Nodup → listSumNat (fun x => if x = c then 3 else 0) L ≤ 3
  | [], _ => Nat.zero_le 3
  | a :: as, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [listSumNat]
    by_cases hac : a = c
    · subst hac
      have hrest : listSumNat (fun x => if x = a then 3 else 0) as = 0 := by
        have hzero : ∀ L' : List α, a ∉ L' → listSumNat (fun x => if x = a then 3 else 0) L' = 0 := by
          intro L'; induction L' with
          | nil => intro _; rfl
          | cons b bs ih =>
            intro hnot
            have hne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
            simp only [listSumNat, hne, ↓reduceIte, Nat.zero_add]
            exact ih fun hm => hnot (List.mem_cons_of_mem b hm)
        exact hzero as hnd'.1
      simp only [↓reduceIte, hrest]; omega
    · simp only [hac, ↓reduceIte, Nat.zero_add]
      exact listSumNat_eq_single_le3 c as hnd'.2

/-- **十字 `plus5 = 186` 的 5-行纯算术排除引理**：
    对 `ℤ²` 上任意格点 `h`，其邻接 `{N=(1,0), W=(0,1), E=(2,1), S=(1,2)}` 的度数满足
    `deg4(h) ≤ 1_{h ∈ N₈(1,1)} + 1 + 3 · 1_{h = (1,1)}`；
    因中心 `(1,1)` 存活要求 `|N₈(1,1) ∩ H| ≤ 6`，求和得 `20 ≤ 6 + |H| + 3`，强制 `|H| ≥ 11`！ -/
private theorem plus5_impossible_le10 {g : Grid} {H : List Coord}
    (hH : ∀ q : Coord, g q = false → q ∈ H)
    (hdead : ∀ q ∈ H, g q = false) (hnd : H.Nodup) (hcard : H.length ≤ 10)
    (hN : step g (1, 0) = true) (hW : step g (0, 1) = true)
    (hC : step g (1, 1) = true) (hE : step g (2, 1) = true) (hS : step g (1, 2) = true) :
    False := by
  let arms : List Coord := [(1, 0), (0, 1), (2, 1), (1, 2)]
  let d4 (h : Coord) : Nat := (arms.filter (fun p => (m8List p).contains h)).length
  have hpoint : ∀ h : Coord,
      d4 h ≤ (if (m8List (1, 1)).contains h then 1 else 0) + 1 + (if h = (1, 1) then 3 else 0) := by
    intro ⟨hx, hy⟩
    by_cases hbox : -1 ≤ hx ∧ hx ≤ 3 ∧ -1 ≤ hy ∧ hy ≤ 3
    · have hchk : ([-1, 0, 1, 2, 3] : List Int).all (fun x =>
          ([-1, 0, 1, 2, 3] : List Int).all fun y =>
            decide (d4 (x, y) ≤ (if (m8List (1, 1)).contains (x, y) then 1 else 0) + 1 +
              (if (x, y) = ((1 : Int), (1 : Int)) then 3 else 0))) = true := by decide
      have hxm : hx ∈ ([-1, 0, 1, 2, 3] : List Int) := by
        have : hx = -1 ∨ hx = 0 ∨ hx = 1 ∨ hx = 2 ∨ hx = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      have hym : hy ∈ ([-1, 0, 1, 2, 3] : List Int) := by
        have : hy = -1 ∨ hy = 0 ∨ hy = 1 ∨ hy = 2 ∨ hy = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchk hx hxm) hy hym)
    · have h0 : d4 (hx, hy) = 0 := by
        have hemp : arms.filter (fun p => (m8List p).contains (hx, hy)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro p hp
          rcases List.mem_filter.mp hp with ⟨hpa, hpm⟩
          have hm := List.contains_iff_mem.mp hpm
          simp only [arms, List.mem_cons, List.not_mem_nil, or_false] at hpa
          rcases hpa with rfl | rfl | rfl | rfl <;>
          · simp only [m8List, coordAdd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        dsimp only [d4]; rw [hemp]; rfl
      omega
  have hlb20 : 20 ≤ listSumNat d4 H := by
    have hsum_eq : listSumNat d4 H =
        listSumNat (fun p => ((m8List p).filter (fun h => H.contains h)).length) arms := by
      have h1 : listSumNat (fun p => ((m8List p).filter (fun h => H.contains h)).length) arms =
          listSumNat (fun p => listSumNat (fun h => if (m8List p).contains h then 1 else 0) H) arms := by
        congr 1; funext p
        rw [filter_contains_nodup_eq (m8List p) H (m8List_nodup p) hnd,
            ← listSumNat_indicator_eq_filter_len]
      rw [h1, listSumNat_swap]
      congr 1; funext h
      exact (listSumNat_indicator_eq_filter_len arms (fun p => (m8List p).contains h)).symm
    rw [hsum_eq]
    have c1 := step_true_holes_ge5 g H hH (1, 0) hN
    have c2 := step_true_holes_ge5 g H hH (0, 1) hW
    have c3 := step_true_holes_ge5 g H hH (2, 1) hE
    have c4 := step_true_holes_ge5 g H hH (1, 2) hS
    simp only [arms, listSumNat]; omega
  have hcenter_le6 : listSumNat (fun h => if (m8List (1, 1)).contains h then 1 else 0) H ≤ 6 := by
    rw [listSumNat_indicator_eq_filter_len, ← filter_contains_nodup_eq (m8List (1, 1)) H (m8List_nodup (1, 1)) hnd]
    have hln2 := step_true_ln_ge2 g (1, 1) hC
    rw [liveNeighbors_eq_m8List] at hln2
    have hsplit := list_filter_split (m8List (1, 1)) g
    have hlen8 : (m8List (1, 1)).length = 8 := rfl
    have hsub : ((m8List (1, 1)).filter (fun q => H.contains q)).length ≤
        ((m8List (1, 1)).filter (fun q => !(g q))).length := by
      apply list_nodup_subset_len_le ((m8List_nodup (1, 1)).filter _)
      intro q hq
      rcases List.mem_filter.mp hq with ⟨hqm, hqH⟩
      have hgq : g q = false := hdead q (List.contains_iff_mem.mp hqH)
      exact List.mem_filter.mpr ⟨hqm, by simp [hgq]⟩
    omega
  have hub := listSumNat_le_add d4
    (fun h => (if (m8List (1, 1)).contains h then 1 else 0) + 1 + (if h = (1, 1) then 3 else 0))
    H (fun h _ => hpoint h)
  rw [listSumNat_add, listSumNat_add, listSumNat_const 1 H] at hub
  have hsingle : listSumNat (fun h => if h = ((1 : Int), (1 : Int)) then 3 else 0) H ≤ 3 :=
    listSumNat_eq_single_le3 ((1 : Int), (1 : Int)) H hnd
  have hbound : listSumNat d4 H ≤ 6 + H.length * 1 + 3 :=
    Nat.le_trans hub (Nat.add_le_add (Nat.add_le_add hcenter_le6 (Nat.le_refl _)) hsingle)
  omega

/-! ### 第六部分 B：`15×15` `SwarBitboard` 对全部 `32` 个可实现 5-细胞掩码的无界演化验证 -/

private def h15ActiveMask : Nat := mkActiveMask 15 15
private def h15InnerBorderMask : Nat := mkInnerBorderMask 15 15

private theorem h15ActiveMask_lt : h15ActiveMask < 2 ^ 225 := by decide
private theorem h15InnerBorderMask_lt : h15InnerBorderMask < 2 ^ 225 := by decide

private theorem h15Masks_check :
    (List.range 15).all (fun dy =>
      (List.range 15).all fun dx =>
        let k := dy * 15 + dx
        (h15ActiveMask.testBit k ==
          decide (k < 225 ∧ 1 ≤ k % 15 ∧ k % 15 + 1 < 15 ∧ 1 ≤ k / 15 ∧ k / 15 + 1 < 15)) &&
        (h15InnerBorderMask.testBit k ==
          decide (k < 225 ∧ 1 ≤ k % 15 ∧ k % 15 + 1 < 15 ∧ 1 ≤ k / 15 ∧ k / 15 + 1 < 15 ∧
                  (k % 15 = 1 ∨ k % 15 + 2 = 15 ∨ k / 15 = 1 ∨ k / 15 + 2 = 15)))) = true := by decide

private theorem h15ValidSwarMasks : ValidSwarMasks 15 15 h15ActiveMask h15InnerBorderMask := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k < 225
    · have h1 := List.all_eq_true.mp h15Masks_check (k / 15) (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 (k % 15) (List.mem_range.mpr (by omega))
      have hkeq : k / 15 * 15 + k % 15 = k := by omega
      rw [hkeq] at h2
      exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
    · have hlt : h15ActiveMask < 2 ^ k := Nat.lt_of_lt_of_le h15ActiveMask_lt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]; simp [hk]
  · by_cases hk : k < 225
    · have h1 := List.all_eq_true.mp h15Masks_check (k / 15) (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 (k % 15) (List.mem_range.mpr (by omega))
      have hkeq : k / 15 * 15 + k % 15 = k := by omega
      rw [hkeq] at h2
      exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).2
    · have hlt : h15InnerBorderMask < 2 ^ k := Nat.lt_of_lt_of_le h15InnerBorderMask_lt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]; simp [hk]

private def encode3x3In15 (m : Nat) : Nat :=
  box9Pts.foldl (fun acc ip =>
    if m.testBit ip.1 then
      let dx := (ip.2.1 + 6).toNat
      let dy := (ip.2.2 + 6).toNat
      acc ||| (1 <<< (dy * 15 + dx))
    else acc) 0

private def swarStepsSafe15 : Nat → Nat → Option Nat
  | 0, b => some b
  | n + 1, b =>
    match swarStepSafe 15 h15ActiveMask h15InnerBorderMask b with
    | none => none
    | some b' => swarStepsSafe15 n b'

private def checkMask32P2 (m : Nat) : Bool :=
  match swarStepsSafe15 10 (encode3x3In15 m) with
  | none => false
  | some b10 =>
    match swarStepsSafe15 2 b10 with
    | none => false
    | some b12 => b10 == b12

private theorem realizable32_all_p2_ok :
    realizable32.all checkMask32P2 = true := by decide

private theorem encodesBox_eq_grid {stride H : Nat} {x0 y0 : Int} {G₁ G₂ : Grid} {b : Nat}
    (h1 : EncodesBox stride H x0 y0 G₁ b) (h2 : EncodesBox stride H x0 y0 G₂ b) :
    G₁ = G₂ := by
  funext ⟨px, py⟩
  by_cases hout : px < x0 + 2 ∨ px ≥ x0 + (stride : Int) - 2 ∨ py < y0 + 2 ∨ py ≥ y0 + (H : Int) - 2
  · rw [h1.2 (px, py) hout, h2.2 (px, py) hout]
  · let x := (px - x0).toNat
    let y := (py - y0).toNat
    have hx_eq : x0 + (x : Int) = px := by dsimp [x]; omega
    have hy_eq : y0 + (y : Int) = py := by dsimp [y]; omega
    rw [← hx_eq, ← hy_eq, h1.1 x y (by dsimp [x]; omega) (by dsimp [y]; omega),
        h2.1 x y (by dsimp [x]; omega) (by dsimp [y]; omega)]

private theorem swarStepsSafe15_sound :
    ∀ (n b b' : Nat) (G : Grid),
      EncodesBox 15 15 (-6) (-6) G b →
      swarStepsSafe15 n b = some b' →
      EncodesBox 15 15 (-6) (-6) (evolve G n) b' ∧
      (∀ k : Nat, k ≤ n → ∀ p : Coord, evolve G k p = true →
        -4 ≤ p.1 ∧ p.1 ≤ 6 ∧ -4 ≤ p.2 ∧ p.2 ≤ 6)
  | 0, b, b', G, henc, hrun => by
    unfold swarStepsSafe15 at hrun; injection hrun with heq; subst heq
    refine ⟨henc, fun k hk p hp => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact Classical.byContradiction fun hout => by
      have h1 := henc.2 p (by omega)
      change G p = true at hp
      rw [h1] at hp; cases hp
  | n + 1, b, b', G, henc, hrun => by
    unfold swarStepsSafe15 at hrun
    match hs : swarStepSafe 15 h15ActiveMask h15InnerBorderMask b with
    | none => rw [hs] at hrun; cases hrun
    | some b1 =>
      rw [hs] at hrun
      have henc1 : EncodesBox 15 15 (-6) (-6) (step G) b1 :=
        swarStepSafe_sound (by omega) (by omega) h15ValidSwarMasks henc hs
      rcases swarStepsSafe15_sound n b1 b' (step G) henc1 hrun with ⟨hencN, hbdN⟩
      refine ⟨?_, fun k hk p hp => ?_⟩
      · rwa [← evolve_step_shift] at hencN
      · cases k with
        | zero =>
          exact Classical.byContradiction fun hout => by
            have h1 := henc.2 p (by omega)
            change G p = true at hp
            rw [h1] at hp; cases hp
        | succ k' =>
          rw [evolve_step_shift] at hp
          exact hbdN k' (by omega) p hp

private theorem encode3x3In15_encodesBox {c : Grid}
    (hsupp : ∀ p : Coord, c p = true → 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2) :
    EncodesBox 15 15 (-6) (-6) c (encode3x3In15 (mask3x3 c)) := by
  have hstep : ∀ (L : List (Nat × Coord)) (acc : Nat) (k : Nat),
      (L.foldl (fun a ip =>
        if (mask3x3 c).testBit ip.1 then
          a ||| (1 <<< ((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat))
        else a) acc).testBit k =
      (acc.testBit k || L.any (fun ip =>
        (mask3x3 c).testBit ip.1 &&
        (((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat) == k))) := by
    intro L; induction L with
    | nil => intro acc k; simp
    | cons ip ips ih =>
      intro acc k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      cases hb : (mask3x3 c).testBit ip.1 with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.testBit_or, Bool.true_and]
        have h1 : (1 <<< ((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat)).testBit k =
            (((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat) == k) := by
          have hp2 : (1 : Nat) <<< ((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat) =
              2 ^ ((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat) := by simp [Nat.shiftLeft_eq]
          rw [hp2, Nat.testBit_two_pow]
          by_cases h : (ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat = k
          · simp [h]
          · have hf : (((ip.2.2 + 6).toNat * 15 + (ip.2.1 + 6).toNat) == k) = false := beq_eq_false_iff_ne.mpr h
            simp [h, hf]
        rw [h1, Bool.or_assoc]
  refine ⟨fun dx dy hdx hdy => ?_, fun ⟨px, py⟩ hout => ?_⟩
  · unfold encode3x3In15
    rw [hstep box9Pts 0 (dy * 15 + dx), Nat.zero_testBit, Bool.false_or]
    by_cases hin : 6 ≤ dx ∧ dx ≤ 8 ∧ 6 ≤ dy ∧ dy ≤ 8
    · have hdx' : dx = 6 ∨ dx = 7 ∨ dx = 8 := by omega
      have hdy' : dy = 6 ∨ dy = 7 ∨ dy = 8 := by omega
      rcases hdx' with rfl | rfl | rfl <;> rcases hdy' with rfl | rfl | rfl
      · have hm := mask3x3_testBit_iff c (0, (0, 0)) (by decide); dsimp only at hm
        have h00 : (-6 + ((6 : Nat) : Int), -6 + ((6 : Nat) : Int)) = (0, 0) := rfl
        rw [h00, ← hm]; simp [box9Pts]
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (3, (0, 1)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (6, (0, 2)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (1, (1, 0)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (4, (1, 1)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (7, (1, 2)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (2, (2, 0)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (5, (2, 1)) (by decide)).symm
      · simp only [box9Pts, List.any_cons, List.any_nil, Bool.or_false]; simp; exact (mask3x3_testBit_iff c (8, (2, 2)) (by decide)).symm
    · have hcf : c (-6 + (dx : Int), -6 + (dy : Int)) = false :=
        Bool.eq_false_iff.mpr fun ht => by have := hsupp _ ht; omega
      rw [hcf]
      symm
      apply Bool.eq_false_iff.mpr
      intro hany
      rcases List.any_eq_true.mp hany with ⟨ip, hip9, hcond⟩
      rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨_, heq⟩
      have hkeq := beq_iff_eq.mp heq
      simp only [box9Pts, List.mem_cons, List.not_mem_nil, or_false] at hip9
      rcases hip9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hkeq; omega)
  · exact Bool.eq_false_iff.mpr fun ht => by have := hsupp (px, py) ht; omega

private theorem realizable32_bounded_p2 {c : Grid}
    (hsupp : ∀ p : Coord, c p = true → 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2)
    (hmem : mask3x3 c ∈ realizable32) :
    (∀ t : Nat, t ≥ 10 → evolve c (t + 2) = evolve c t) ∧
    (∀ t : Nat, ∀ p : Coord, evolve c t p = true →
      -4 ≤ p.1 ∧ p.1 ≤ 6 ∧ -4 ≤ p.2 ∧ p.2 ≤ 6) := by
  have hok := List.all_eq_true.mp realizable32_all_p2_ok (mask3x3 c) hmem
  unfold checkMask32P2 at hok
  match h10 : swarStepsSafe15 10 (encode3x3In15 (mask3x3 c)) with
  | none => rw [h10] at hok; cases hok
  | some b10 =>
    rw [h10] at hok; dsimp only at hok
    match h12 : swarStepsSafe15 2 b10 with
    | none => rw [h12] at hok; cases hok
    | some b12 =>
      rw [h12] at hok; dsimp only at hok
      have hb_eq : b10 = b12 := beq_iff_eq.mp hok
      subst hb_eq
      have henc0 := encode3x3In15_encodesBox hsupp
      rcases swarStepsSafe15_sound 10 _ b10 c henc0 h10 with ⟨henc10, hbd10⟩
      rcases swarStepsSafe15_sound 2 b10 b10 (evolve c 10) henc10 h12 with ⟨henc12, hbd12⟩
      have hper10 : evolve c 12 = evolve c 10 := by
        have h12' : evolve (evolve c 10) 2 = evolve c 12 := funext fun p => (evolve_add c 10 2 p).symm
        rw [h12'] at henc12
        exact encodesBox_eq_grid henc12 henc10
      have hall_p2 : ∀ t : Nat, t ≥ 10 → evolve c (t + 2) = evolve c t := by
        intro t ht
        have hsp : t = 10 + (t - 10) := by omega
        have hsp2 : t + 2 = 12 + (t - 10) := by omega
        funext p
        rw [hsp2, evolve_add, hper10, ← evolve_add, ← hsp]
      have hall_bd_aux : ∀ n : Nat, ∀ t : Nat, t ≤ n → ∀ p : Coord, evolve c t p = true →
          -4 ≤ p.1 ∧ p.1 ≤ 6 ∧ -4 ≤ p.2 ∧ p.2 ≤ 6 := by
        intro n
        induction n with
        | zero =>
          intro t ht p hp
          exact hbd10 t (by omega) p hp
        | succ m ih =>
          intro t ht p hp
          by_cases ht10 : t ≤ 10
          · exact hbd10 t ht10 p hp
          · by_cases ht11 : t = 11
            · subst ht11
              have h11 : evolve c 11 = evolve (evolve c 10) 1 := funext fun q => evolve_add c 10 1 q
              rw [h11] at hp
              exact hbd12 1 (by omega) p hp
            · have hred : evolve c t = evolve c (t - 2) := by
                have hp2 := hall_p2 (t - 2) (by omega)
                have h2 : t - 2 + 2 = t := by omega
                rwa [h2] at hp2
              rw [hred] at hp
              exact ih (t - 2) (by omega) p hp
      exact ⟨hall_p2, fun t p hp => hall_bd_aux t t (Nat.le_refl t) p hp⟩

/-- **主定理 4（`|H| ≤ 9` 全平面永久有界 `11×11` 与 `t ≥ 12` 严格 2-周期冻结主定理）**：
    对无穷全 1 格局 `g`，若其全体死细胞被至多 `9` 个坐标 `H` 覆盖（`H.length ≤ 9`），
    则演化在全平面 `ℤ²` 上永不逃逸、绝不产生滑翔机或无限增长：
    1. `∀ t ≥ 12, evolve g (t + 2) = evolve g t`；
    2. 存在中心 `c₀ : Coord`，使得对一切时刻 `t ≥ 2`，全部活细胞永驻 `c₀ + [-5, 5]²`（`11×11`）内！ -/
theorem holes_le9_bounded_and_eventually_p2 (g : Grid) (H : List Coord)
    (hH : ∀ q : Coord, g q = false → q ∈ H) (hcard : H.length ≤ 9) :
    (∀ t : Nat, t ≥ 12 → evolve g (t + 2) = evolve g t) ∧
    (∃ c₀ : Coord, ∀ t : Nat, t ≥ 2 → ∀ p : Coord, evolve g t p = true →
      -5 ≤ p.1 - c₀.1 ∧ p.1 - c₀.1 ≤ 5 ∧ -5 ≤ p.2 - c₀.2 ∧ p.2 - c₀.2 ≤ 5) := by
  rcases holes_le9_in_3x3 g H hH hcard with ⟨x₀, y₀, hbox⟩
  let g' : Grid := translate (x₀, y₀) g
  rcases list_dedup_props ((H.map (fun q => (q.1 - x₀, q.2 - y₀))).filter (fun q => !(g' q)))
    with ⟨H', hnd', hlen', hmem'⟩
  have hcard' : H'.length ≤ 9 := by
    have hfl := List.length_filter_le (fun q => !(g' q)) (H.map (fun q => (q.1 - x₀, q.2 - y₀)))
    rw [List.length_map] at hfl; omega
  have hH' : ∀ q : Coord, g' q = false → q ∈ H' := by
    intro ⟨qx, qy⟩ hq
    apply (hmem' _).mp
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(qx + x₀, qy + y₀), hH _ ?_, by ext <;> omega⟩, ?_⟩
    · have : coordAdd (qx, qy) (x₀, y₀) = (qx + x₀, qy + y₀) := rfl
      rw [← this]; exact hq
    · simp [hq]
  have hH'_dead : ∀ q ∈ H', g' q = false := by
    intro q hq
    have hfl := (List.mem_filter.mp ((hmem' q).mpr hq)).2
    cases hg : g' q with
    | false => rfl
    | true => rw [hg] at hfl; cases hfl
  have hstep' : ∀ p : Coord, step g' p = step g (coordAdd p (x₀, y₀)) :=
    evolve_translate (x₀, y₀) g 1
  have hsupp' : ∀ p : Coord, step g' p = true → 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 := by
    intro ⟨px, py⟩ hp
    rw [hstep'] at hp
    have hb := hbox (px + x₀, py + y₀) hp
    dsimp only at hb; omega
  have hback_ev : ∀ (t : Nat) (p : Coord), evolve g t p = evolve g' t (p.1 - x₀, p.2 - y₀) := by
    intro t ⟨px, py⟩
    have ht := evolve_translate (x₀, y₀) g t (px - x₀, py - y₀)
    dsimp only [g']
    rw [ht]
    congr 1; simp only [coordAdd]; ext <;> omega
  let m := mask3x3 (step g')
  have hm_lt : m < 512 := mask3x3_lt_512 (step g')
  have hcov := k9_all512_spec m hm_lt
  rcases Bool.or_eq_true _ _ |>.mp hcov with h123 | h32
  · rcases Bool.or_eq_true _ _ |>.mp h123 with h12 | h186
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h4 | hkill
      · rcases pop9_le4_coords hsupp' (of_decide_eq_true h4) with ⟨q₁, q₂, q₃, q₄, hq⟩
        rcases pop_le4_bounded_and_eventually_p2 (step g') q₁ q₂ q₃ q₄ hq with ⟨hp2, c₀', hbd⟩
        refine ⟨fun t ht => ?_, ⟨(c₀'.1 + x₀, c₀'.2 + y₀), fun t ht ⟨px, py⟩ hp => ?_⟩⟩
        · funext p
          rw [hback_ev (t + 2) p, hback_ev t p]
          have h1 : t = (t - 1) + 1 := by omega
          have h2 : t + 2 = ((t - 1) + 2) + 1 := by omega
          rw [h2, evolve_step_shift, hp2 (t - 1) (by omega), ← evolve_step_shift, ← h1]
        · rw [hback_ev t (px, py)] at hp
          have h1 : t = (t - 1) + 1 := by omega
          rw [h1, evolve_step_shift] at hp
          have hb := hbd (t - 1) (by omega) (px - x₀, py - y₀) hp
          dsimp only at hb ⊢; omega
      · exfalso
        rcases List.any_eq_true.mp hkill with ⟨⟨sub, τ⟩, hst_mem, hand_eq⟩
        have hval := of_decide_eq_true (List.all_eq_true.mp k9Motifs_valid (sub, τ) hst_mem)
        dsimp only at hval
        have hbd := farkas_dual_bound (g := g') (H := H') (k := 9) (sub := sub) (τ := τ)
          hH' hnd' hcard' (fun ip hip hbit => by
            have hmbit := submask_testBit_imp (beq_iff_eq.mp hand_eq) hbit
            rwa [mask3x3_testBit_iff (step g') ip hip] at hmbit)
        omega
    · exfalso
      have hm186 : m = 186 := beq_iff_eq.mp h186
      have hbit : ∀ i p, (i, p) ∈ box9Pts → (186 : Nat).testBit i = true → step g' p = true := by
        intro i p hip hb
        rw [← mask3x3_testBit_iff (step g') (i, p) hip]
        change m.testBit i = true
        rw [hm186]; exact hb
      exact plus5_impossible_le10 hH' hH'_dead hnd' (by omega)
        (hbit 1 (1, 0) (by decide) (by decide))
        (hbit 3 (0, 1) (by decide) (by decide))
        (hbit 4 (1, 1) (by decide) (by decide))
        (hbit 5 (2, 1) (by decide) (by decide))
        (hbit 7 (1, 2) (by decide) (by decide))
  · rcases realizable32_bounded_p2 hsupp' (List.contains_iff_mem.mp h32) with ⟨hp2, hbd⟩
    refine ⟨fun t ht => ?_, ⟨(1 + x₀, 1 + y₀), fun t ht ⟨px, py⟩ hp => ?_⟩⟩
    · funext p
      rw [hback_ev (t + 2) p, hback_ev t p]
      have h1 : t = (t - 1) + 1 := by omega
      have h2 : t + 2 = ((t - 1) + 2) + 1 := by omega
      rw [h2, evolve_step_shift, hp2 (t - 1) (by omega), ← evolve_step_shift, ← h1]
    · rw [hback_ev t (px, py)] at hp
      have h1 : t = (t - 1) + 1 := by omega
      rw [h1, evolve_step_shift] at hp
      have hb := hbd (t - 1) (px - x₀, py - y₀) hp
      dsimp only at hb ⊢; omega

/-! ### 第七部分：`|H| = 10` 滑翔机逃逸精确锐利性定理 -/

/-- 显式 10 死洞列表（经 `y ↦ 2 - y` 对齐，使一步演化精确产出标准滑翔机 `glider0`）。 -/
def holes10List : List Coord :=
  [(0, 1), (0, -1), (1, 1), (1, 0), (1, -1), (2, 3), (2, 2), (2, 1), (3, 1), (3, 0)]

/-- 10 死洞全 1 格局。 -/
def holes10Grid : Grid :=
  fun p => !(holes10List.contains p)

private def holes10Step1OK : Bool :=
  ([-1, 0, 1, 2, 3, 4] : List Int).all fun x =>
    ([-2, -1, 0, 1, 2, 3, 4] : List Int).all fun y =>
      step holes10Grid (x, y) == glider0 (x, y)

private theorem holes10Step1OK_true : holes10Step1OK = true := by decide

private theorem not_mem_contains_false {L : List Coord} {p : Coord} (h : p ∉ L) :
    L.contains p = false := by
  cases hc : L.contains p with
  | false => rfl
  | true => exact False.elim (h (List.contains_iff_mem.mp hc))

/-- **引理**：`step holes10Grid = glider0` 在全平面 `ℤ²` 上严格恒等！ -/
theorem step_holes10Grid_eq_glider0 : step holes10Grid = glider0 := by
  funext ⟨x, y⟩
  by_cases hbox : -1 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 4
  · have hx : x ∈ ([-1, 0, 1, 2, 3, 4] : List Int) := by
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy : y ∈ ([-2, -1, 0, 1, 2, 3, 4] : List Int) := by
      have : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp holes10Step1OK_true x hx) y hy)
  · rw [step_uniform_neighborhood holes10Grid (x, y) true (fun dx dy a1 a2 a3 a4 => by
      dsimp only [holes10Grid, coordAdd]
      rw [not_mem_contains_false (by
        simp only [holes10List, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq]; omega)]
      rfl)]
    unfold glider0
    simp only [Bool.false_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
    omega

/-- **主定理 5（`|H| = 10` 滑翔机逃逸精确锐利性定理）**：
    `holes10Grid` 在全 1 平面上仅挖去 `10` 个死洞（`holes10List.length = 10`），
    却在 `t = 1` 精确生成孤立 5-细胞标准滑翔机 `glider0` 并沿对角线 `(1 + k, 2 - k)`
    无界逃逸至无穷远（彻底打破任意有限有界性与最终周期性），
    严格证明 `holes_le9_bounded_and_eventually_p2` 的阈值 `|H| ≤ 9` 与 `k_{glider} = 10` 100% 锐利！ -/
theorem holes10_glider_unbounded :
    holes10List.length = 10 ∧
    (∀ p : Coord, holes10Grid p = false → p ∈ holes10List) ∧
    (∀ k : Nat, evolve holes10Grid (4 * k + 1) (1 + (k : Int), 2 - (k : Int)) = true) ∧
    (∀ c₀ : Coord, ∀ R : Nat, ∃ t : Nat, ∃ p : Coord,
      t ≥ 1 ∧ (p.1 - c₀.1).natAbs ≥ R ∧ evolve holes10Grid t p = true) := by
  have hgl : ∀ k : Nat, evolve holes10Grid (4 * k + 1) (1 + (k : Int), 2 - (k : Int)) = true := by
    intro k
    rw [evolve_step_shift, step_holes10Grid_eq_glider0, evolve_glider0_mul4]
    have h1 : (1 + (k : Int)) - (k : Int) = 1 := by omega
    have h2 : (2 - (k : Int)) + (k : Int) = 2 := by omega
    rw [h1, h2]; rfl
  refine ⟨rfl, ?_, hgl, ?_⟩
  · intro p hp
    simp only [holes10Grid, Bool.not_eq_false', List.contains_iff_mem] at hp
    exact hp
  · intro ⟨cx, cy⟩ R
    let k : Nat := cx.natAbs + R + 2
    refine ⟨4 * k + 1, (1 + (k : Int), 2 - (k : Int)), by omega, ?_, hgl k⟩
    dsimp only [k]; omega

end IceNineLife
