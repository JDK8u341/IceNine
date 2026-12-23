/-
  IceNineLife/PureKernelLRAT16Bounded.lean

  为 `PureKernelLRAT16.lean` 的高速零-Tseitin LRAT 验证器提供带自然范围前提
  （`fid < 32 ∧ t < 16 ∧ ux ≤ 31 ∧ uy ≤ 31`）的可靠性主定理 `verifyZeroTseitinLRAT16_sound_bounded`，
  使具体 `normU` 规范化映射的保真证明可直接调用 `unpack_packKeyU` 而无需处理越界 `t ≥ 16` 或 `fid ≥ 32`！
-/

import IceNineLife.PureKernelLRAT16

namespace IceNineLife

private theorem land31_lt_32 (n : Nat) : Nat.land n 31 < 32 := by
  have h : (n &&& 31) ≤ 31 := Nat.and_le_right
  change (n &&& 31) < 32; omega

private theorem land15_lt_16' (n : Nat) : Nat.land n 15 < 16 := by
  have h : (n &&& 15) ≤ 15 := Nat.and_le_right
  change (n &&& 15) < 16; omega

theorem checkCellLit16_sound_bounded (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (fid t ux uy v l : Nat) (hfid : fid < 32) (ht : t < 16) (hux : ux ≤ 31) (huy : uy ≤ 31)
    (hl : checkCellLit16 vm normU fid t ux uy v = some l) :
    evalLit (metaAssign16 vm trueGrid) l = trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) := by
  have hn := hnormU fid t ux uy hfid ht hux huy
  unfold checkCellLit16 at hl
  dsimp only at hl hn
  generalize hnu : normU fid t ux uy = nu at hl hn
  rcases nu with ⟨keyE, negB⟩
  dsimp only at hl hn
  cases hget : t16Get3 vm v with
  | none => rw [hget] at hl; cases hl
  | some key =>
    rw [hget] at hl; dsimp only at hl
    cases hbeq : Nat.beq key keyE with
    | false => rw [hbeq] at hl; cases hl
    | true =>
      rw [hbeq] at hl
      have hkk : key = keyE := Nat.beq_eq.mp hbeq
      subst hkk
      cases hl
      cases negB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
        rw [evalLit_pos, metaAssign16, hget, hn]
      · simp only [↓reduceIte] at hn ⊢
        rw [evalLit_neg, metaAssign16, hget, hn]

theorem loadGoals16_sound_bounded (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      fid < 32 ∧ t < 16 ∧ trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (cid cid' : Nat) (db db' : T16_4 (List Nat))
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hld : loadGoals16 vm normU cid db goals = some (cid', db')) :
    satDB4 (metaAssign16 vm trueGrid) db' := by
  induction goals generalizing cid db with
  | nil =>
    simp only [loadGoals16, Option.some.injEq, Prod.mk.injEq] at hld
    rw [← hld.2]; exact hdb
  | cons g rest ih =>
    rcases g with ⟨fid, t, ux, uy, targ, v⟩
    simp only [loadGoals16] at hld
    cases hbd : (Nat.ble ux 31 && Nat.ble uy 31) with
    | false => rw [hbd] at hld; cases hld
    | true =>
      rw [hbd] at hld; dsimp only at hld
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
      cases hck : checkCellLit16 vm normU fid t ux uy v with
      | none => rw [hck] at hld; cases hld
      | some l =>
        rw [hck] at hld; dsimp only at hld
        rw [forceT16_eq] at hld
        rcases hgoals fid t ux uy targ v (List.Mem.head _) with ⟨hfid, ht, htg⟩
        have hl := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t ux uy v l hfid ht hbd.1 hbd.2 hck
        cases targ
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [Nat.xor l 1] :=
            ⟨Nat.xor l 1, List.Mem.head _, by rw [evalLit_xor_one, hl, htg]; rfl⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [l] :=
            ⟨l, List.Mem.head _, by rw [hl, htg]⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold

theorem loadCoreStep16_sound_bounded (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (cid cid2 : Nat) (db db2 : T16_4 (List Nat)) (s s2 : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hstep : loadCoreStep16 vm normU cid db s = some (cid2, db2, s2)) :
    satDB4 (metaAssign16 vm trueGrid) db2 := by
  unfold loadCoreStep16 at hstep
  simp only [withU16S_eq] at hstep
  generalize hw0 : (nextU16S s).1 = w0 at hstep
  generalize hs1 : (nextU16S s).2 = s1 at hstep
  generalize hw1 : (nextU16S s1).1 = w1 at hstep
  generalize hs2 : (nextU16S s1).2 = s2' at hstep
  generalize hv0 : (nextU16S s2').1 = v0 at hstep; generalize hs3 : (nextU16S s2').2 = s3 at hstep
  generalize hv1 : (nextU16S s3).1 = v1 at hstep; generalize hs4 : (nextU16S s3).2 = s4 at hstep
  generalize hv2 : (nextU16S s4).1 = v2 at hstep; generalize hs5 : (nextU16S s4).2 = s5 at hstep
  generalize hv3 : (nextU16S s5).1 = v3 at hstep; generalize hs6 : (nextU16S s5).2 = s6 at hstep
  generalize hv4 : (nextU16S s6).1 = v4 at hstep; generalize hs7 : (nextU16S s6).2 = s7 at hstep
  generalize hv5 : (nextU16S s7).1 = v5 at hstep; generalize hs8 : (nextU16S s7).2 = s8 at hstep
  generalize hv6 : (nextU16S s8).1 = v6 at hstep; generalize hs9 : (nextU16S s8).2 = s9 at hstep
  generalize hv7 : (nextU16S s9).1 = v7 at hstep; generalize hs10 : (nextU16S s9).2 = s10 at hstep
  generalize hvc : (nextU16S s10).1 = vc at hstep; generalize hs11 : (nextU16S s10).2 = s11 at hstep
  generalize hvn : (nextU16S s11).1 = vn at hstep; generalize hs12 : (nextU16S s11).2 = s12 at hstep
  generalize hfid : Nat.land w0 31 = fid at hstep
  generalize hux : Nat.land (Nat.shiftRight w0 9) 31 = ux at hstep
  generalize huy : Nat.land w1 31 = uy at hstep
  generalize hrt : Nat.lor (Nat.land (Nat.shiftRight w0 14) 3) (Nat.shiftLeft (Nat.land (Nat.shiftRight w1 5) 1) 2) = ruleTag at hstep
  generalize hm8 : Nat.land (Nat.shiftRight w1 6) 255 = mask8 at hstep
  have hfid_lt : fid < 32 := hfid ▸ land31_lt_32 w0
  cases hbd : (Nat.ble 1 ux && Nat.ble ux 30 && Nat.ble 1 uy && Nat.ble uy 30) with
  | false => rw [hbd] at hstep; cases hstep
  | true =>
    rw [hbd] at hstep; dsimp only at hstep
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
    rcases hbd with ⟨⟨⟨hux1, hux30⟩, huy1⟩, huy30⟩
    cases ht : Nat.land (Nat.shiftRight w0 5) 15 with
    | zero => rw [ht] at hstep; cases hstep
    | succ t2 =>
      have ht_lt : t2 + 1 < 16 := ht ▸ land15_lt_16' _
      rw [ht] at hstep; dsimp only at hstep
      cases hn0 : checkCellLit16 vm normU fid t2 (ux - 1) (uy - 1) v0 with
      | none => rw [hn0] at hstep; cases hstep
      | some n0 =>
      cases hn1 : checkCellLit16 vm normU fid t2 ux (uy - 1) v1 with
      | none => rw [hn0, hn1] at hstep; cases hstep
      | some n1 =>
      cases hn2 : checkCellLit16 vm normU fid t2 (ux + 1) (uy - 1) v2 with
      | none => rw [hn0, hn1, hn2] at hstep; cases hstep
      | some n2 =>
      cases hn3 : checkCellLit16 vm normU fid t2 (ux - 1) uy v3 with
      | none => rw [hn0, hn1, hn2, hn3] at hstep; cases hstep
      | some n3 =>
      cases hn4 : checkCellLit16 vm normU fid t2 (ux + 1) uy v4 with
      | none => rw [hn0, hn1, hn2, hn3, hn4] at hstep; cases hstep
      | some n4 =>
      cases hn5 : checkCellLit16 vm normU fid t2 (ux - 1) (uy + 1) v5 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5] at hstep; cases hstep
      | some n5 =>
      cases hn6 : checkCellLit16 vm normU fid t2 ux (uy + 1) v6 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6] at hstep; cases hstep
      | some n6 =>
      cases hn7 : checkCellLit16 vm normU fid t2 (ux + 1) (uy + 1) v7 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7] at hstep; cases hstep
      | some n7 =>
      cases hctr : checkCellLit16 vm normU fid t2 ux uy vc with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr] at hstep; cases hstep
      | some ctr =>
      cases hnxt : checkCellLit16 vm normU fid (t2 + 1) ux uy vn with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; cases hstep
      | some nxt =>
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; dsimp only at hstep
      cases hcl : buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
      | none => rw [hcl] at hstep; cases hstep
      | some cl =>
        rw [hcl] at hstep; dsimp only at hstep
        rw [forceT16_eq] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        have hsat_cl : satClause (metaAssign16 vm trueGrid) cl := by
          apply buildB3S23Clause_sound _ n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 cl _ hcl
          have e0 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux - 1) (uy - 1) v0 n0 hfid_lt (by omega) (by omega) (by omega) hn0
          have e1 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 ux (uy - 1) v1 n1 hfid_lt (by omega) (by omega) (by omega) hn1
          have e2 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux + 1) (uy - 1) v2 n2 hfid_lt (by omega) (by omega) (by omega) hn2
          have e3 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux - 1) uy v3 n3 hfid_lt (by omega) (by omega) (by omega) hn3
          have e4 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux + 1) uy v4 n4 hfid_lt (by omega) (by omega) (by omega) hn4
          have e5 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux - 1) (uy + 1) v5 n5 hfid_lt (by omega) (by omega) (by omega) hn5
          have e6 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 ux (uy + 1) v6 n6 hfid_lt (by omega) (by omega) (by omega) hn6
          have e7 := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 (ux + 1) (uy + 1) v7 n7 hfid_lt (by omega) (by omega) (by omega) hn7
          have ec := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid t2 ux uy vc ctr hfid_lt (by omega) (by omega) (by omega) hctr
          have en := checkCellLit16_sound_bounded vm trueGrid normU hnormU fid (t2 + 1) ux uy vn nxt hfid_lt ht_lt (by omega) (by omega) hnxt
          rw [e0, e1, e2, e3, e4, e5, e6, e7, ec, en, hstep_true]
          unfold step liveNeighbors coordAdd; dsimp only
          have cxm : ((ux - 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + -1 := by omega
          have cx0 : ((ux : Int) - 16) + 0 = (ux : Int) - 16 := by omega
          have cxp : ((ux + 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + 1 := by omega
          have cym : ((uy - 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + -1 := by omega
          have cy0 : ((uy : Int) - 16) + 0 = (uy : Int) - 16 := by omega
          have cyp : ((uy + 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + 1 := by omega
          rw [cxm, cx0, cxp, cym, cy0, cyp]
          congr 1; omega
        rw [← hstep.2.1]
        intro j c hj
        rcases t16Get4_set4_mem db cid j cl c hj with rfl | hold
        · exact hsat_cl
        · exact hdb j c hold

theorem loadCorePow16_sound_bounded (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (k n cid rem' cid' : Nat) (db db' : T16_4 (List Nat)) (s s' : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hload : loadCorePow16 vm normU k n cid db s = some (rem', cid', db', s')) :
    satDB4 (metaAssign16 vm trueGrid) db' := by
  induction k generalizing n cid rem' cid' db db' s s' with
  | zero =>
    cases n with
    | zero =>
      simp only [loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hload
      rw [← hload.2.2.1]; exact hdb
    | succ n' =>
      simp only [loadCorePow16] at hload
      cases hst : loadCoreStep16 vm normU cid db s with
      | none => rw [hst] at hload; cases hload
      | some res =>
        rw [hst] at hload; rcases res with ⟨cid2, db2, s2⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hload
        rw [← hload.2.2.1]
        exact loadCoreStep16_sound_bounded vm trueGrid hstep_true normU hnormU cid cid2 db db2 s s2 hdb hst
  | succ k ih =>
    cases n with
    | zero =>
      simp only [loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hload
      rw [← hload.2.2.1]; exact hdb
    | succ n' =>
      simp only [loadCorePow16] at hload
      cases hr1 : loadCorePow16 vm normU k (n' + 1) cid db s with
      | none => rw [hr1] at hload; cases hload
      | some res1 =>
        rw [hr1] at hload; rcases res1 with ⟨rem1, cid1, db1, s1⟩
        have hsat1 := ih (n' + 1) cid rem1 cid1 db db1 s s1 hdb hr1
        cases rem1 with
        | zero =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hload
          rw [← hload.2.2.1]; exact hsat1
        | succ m =>
          exact ih (m + 1) cid1 rem' cid' db1 db' s1 s' hsat1 hload

/-- 带自然位宽前提（`fid < 32 ∧ t < 16 ∧ ux ≤ 31 ∧ uy ≤ 31`）的零-Tseitin 纯内核 LRAT16 主定理。 -/
theorem verifyZeroTseitinLRAT16_sound_bounded
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → ux ≤ 31 → uy ≤ 31 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (kVars nVars kCore nCore kSteps nSteps : Nat)
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      fid < 32 ∧ t < 16 ∧ trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (varBlocks coreBlocks lratBlocks : List (List Nat))
    (hver : verifyZeroTseitinLRAT16 normU kVars nVars kCore nCore kSteps nSteps goals varBlocks coreBlocks lratBlocks = true) :
    False := by
  unfold verifyZeroTseitinLRAT16 at hver
  generalize hvm : loadVarPow16 kVars nVars .empty ⟨0, 0, [], varBlocks⟩ = loaded at hver
  rcases loaded with ⟨remV, vm, sV⟩
  cases remV with
  | succ _ => simp only at hver; cases hver
  | zero =>
    simp only at hver
    cases hlg : loadGoals16 vm normU 1 .empty goals with
    | none => rw [hlg] at hver; cases hver
    | some pG =>
      rw [hlg] at hver; rcases pG with ⟨nextCid, dbG⟩
      simp only at hver
      have hsat0 : satDB4 (metaAssign16 vm trueGrid) .empty := fun j c hj => by
        rw [t16Get4_empty] at hj; cases hj
      have hsatG := loadGoals16_sound_bounded vm trueGrid normU hnormU goals hgoals 1 nextCid .empty dbG hsat0 hlg
      cases hlc : loadCorePow16 vm normU kCore nCore nextCid dbG ⟨0, 0, [], coreBlocks⟩ with
      | none => rw [hlc] at hver; cases hver
      | some pC =>
        rw [hlc] at hver; rcases pC with ⟨remC, cidC, dbInit, sC⟩
        cases remC with
        | succ _ => simp only at hver; cases hver
        | zero =>
          simp only at hver
          have hsatInit := loadCorePow16_sound_bounded vm trueGrid hstep_true normU hnormU
            kCore nCore nextCid 0 cidC dbG dbInit _ sC hsatG hlc
          have hrun := runLratPow16_sound (metaAssign16 vm trueGrid) kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ hsatInit
          cases hr : runLratPow16 kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ with
          | fail => rw [hr] at hver; cases hver
          | cont _ _ _ => rw [hr] at hver; cases hver
          | done => rw [hr] at hrun; exact hrun

/-- 跳过流中 10 个变量字（供核心子句坐标盒边界检查 `allCoreCoordsIn` 使用）。 -/
def skip10U16S (s : U16S2) : U16S2 :=
  (nextU16S (nextU16S (nextU16S (nextU16S (nextU16S
    (nextU16S (nextU16S (nextU16S (nextU16S (nextU16S s).2).2).2).2).2).2).2).2).2).2

/-- 检验单条核心子句的中心坐标 `(ux, uy)` 均落在 `[lo, hi]` 内，并推进 12 字流位置。 -/
def checkCoreCoordStep (lo hi : Nat) (s : U16S2) : Option U16S2 :=
  let w0 := (nextU16S s).1
  let s1 := (nextU16S s).2
  let w1 := (nextU16S s1).1
  let s2 := (nextU16S s1).2
  let ux := Nat.land (Nat.shiftRight w0 9) 31
  let uy := Nat.land w1 31
  if Nat.ble lo ux && Nat.ble ux hi && Nat.ble lo uy && Nat.ble uy hi then
    some (skip10U16S s2)
  else
    none

/-- 用二叉树燃料检验全部 `n` 条核心子句的中心坐标 `(ux, uy)` 均落在 `[lo, hi]` 内。 -/
def allCoreCoordsPow (lo hi : Nat) : Nat → Nat → U16S2 → Option (Nat × U16S2)
  | _, 0, s => some (0, s)
  | 0, n + 1, s =>
    match checkCoreCoordStep lo hi s with
    | none => none
    | some s' => some (n, s')
  | k + 1, n + 1, s =>
    match allCoreCoordsPow lo hi k (n + 1) s with
    | none => none
    | some (0, s1) => some (0, s1)
    | some (m + 1, s1) => allCoreCoordsPow lo hi k (m + 1) s1

/-- 检验 `coreBlocks` 的全部 `nCore` 条核心子句中心坐标均在 `[lo, hi]` 内。 -/
def allCoreCoordsIn (lo hi kCore nCore : Nat) (coreBlocks : List (List Nat)) : Bool :=
  match allCoreCoordsPow lo hi kCore nCore ⟨0, 0, [], coreBlocks⟩ with
  | some (0, _) => true
  | _ => false

theorem loadCoreStep16_sound_box (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (lo hi : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ 30)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → lo - 1 ≤ ux → ux ≤ hi + 1 → lo - 1 ≤ uy → uy ≤ hi + 1 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (cid cid2 : Nat) (db db2 : T16_4 (List Nat)) (s s2 sChk : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hchk : checkCoreCoordStep lo hi s = some sChk)
    (hstep : loadCoreStep16 vm normU cid db s = some (cid2, db2, s2)) :
    satDB4 (metaAssign16 vm trueGrid) db2 ∧ s2 = sChk := by
  unfold checkCoreCoordStep at hchk
  dsimp only at hchk
  unfold loadCoreStep16 at hstep
  simp only [withU16S_eq] at hstep
  generalize hw0 : (nextU16S s).1 = w0 at hchk hstep
  generalize hs1 : (nextU16S s).2 = s1 at hchk hstep
  generalize hw1 : (nextU16S s1).1 = w1 at hchk hstep
  generalize hs2 : (nextU16S s1).2 = s2' at hchk hstep
  generalize hv0 : (nextU16S s2').1 = v0 at hstep; generalize hs3 : (nextU16S s2').2 = s3 at hstep
  generalize hv1 : (nextU16S s3).1 = v1 at hstep; generalize hs4 : (nextU16S s3).2 = s4 at hstep
  generalize hv2 : (nextU16S s4).1 = v2 at hstep; generalize hs5 : (nextU16S s4).2 = s5 at hstep
  generalize hv3 : (nextU16S s5).1 = v3 at hstep; generalize hs6 : (nextU16S s5).2 = s6 at hstep
  generalize hv4 : (nextU16S s6).1 = v4 at hstep; generalize hs7 : (nextU16S s6).2 = s7 at hstep
  generalize hv5 : (nextU16S s7).1 = v5 at hstep; generalize hs8 : (nextU16S s7).2 = s8 at hstep
  generalize hv6 : (nextU16S s8).1 = v6 at hstep; generalize hs9 : (nextU16S s8).2 = s9 at hstep
  generalize hv7 : (nextU16S s9).1 = v7 at hstep; generalize hs10 : (nextU16S s9).2 = s10 at hstep
  generalize hvc : (nextU16S s10).1 = vc at hstep; generalize hs11 : (nextU16S s10).2 = s11 at hstep
  generalize hvn : (nextU16S s11).1 = vn at hstep; generalize hs12 : (nextU16S s11).2 = s12 at hstep
  have hskip : skip10U16S s2' = s12 := by
    unfold skip10U16S
    rw [hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  generalize hfid : Nat.land w0 31 = fid at hstep
  generalize hux : Nat.land (Nat.shiftRight w0 9) 31 = ux at hchk hstep
  generalize huy : Nat.land w1 31 = uy at hchk hstep
  generalize hrt : Nat.lor (Nat.land (Nat.shiftRight w0 14) 3) (Nat.shiftLeft (Nat.land (Nat.shiftRight w1 5) 1) 2) = ruleTag at hstep
  generalize hm8 : Nat.land (Nat.shiftRight w1 6) 255 = mask8 at hstep
  have hfid_lt : fid < 32 := hfid ▸ land31_lt_32 w0
  cases hcb : (Nat.ble lo ux && Nat.ble ux hi && Nat.ble lo uy && Nat.ble uy hi) with
  | false => rw [hcb] at hchk; simp at hchk
  | true =>
    rw [hcb] at hchk; simp only [↓reduceIte, Option.some.injEq] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcb
    rcases hcb with ⟨⟨⟨huxLo, huxHi⟩, huyLo⟩, huyHi⟩
    have hbd1 : (Nat.ble 1 ux && Nat.ble ux 30 && Nat.ble 1 uy && Nat.ble uy 30) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [hbd1] at hstep; dsimp only at hstep
    cases ht : Nat.land (Nat.shiftRight w0 5) 15 with
    | zero => rw [ht] at hstep; cases hstep
    | succ t2 =>
      have ht_lt : t2 + 1 < 16 := ht ▸ land15_lt_16' _
      rw [ht] at hstep; dsimp only at hstep
      have hchkCell : ∀ f t' x' y' v l, f < 32 → t' < 16 → lo - 1 ≤ x' → x' ≤ hi + 1 → lo - 1 ≤ y' → y' ≤ hi + 1 →
          checkCellLit16 vm normU f t' x' y' v = some l →
          evalLit (metaAssign16 vm trueGrid) l = trueGrid f t' ((x' : Int) - 16, (y' : Int) - 16) := by
        intro f t' x' y' v l hf ht' hx1 hx2 hy1 hy2 hl
        have hn := hnormU f t' x' y' hf ht' hx1 hx2 hy1 hy2
        unfold checkCellLit16 at hl; dsimp only at hl hn
        generalize hnu : normU f t' x' y' = nu at hl hn
        rcases nu with ⟨keyE, negB⟩; dsimp only at hl hn
        cases hget : t16Get3 vm v with
        | none => rw [hget] at hl; cases hl
        | some key =>
          rw [hget] at hl; dsimp only at hl
          cases hbeq : Nat.beq key keyE with
          | false => rw [hbeq] at hl; cases hl
          | true =>
            rw [hbeq] at hl
            have hkk : key = keyE := Nat.beq_eq.mp hbeq
            subst hkk; cases hl; cases negB
            · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
              rw [evalLit_pos, metaAssign16, hget, hn]
            · simp only [↓reduceIte] at hn ⊢
              rw [evalLit_neg, metaAssign16, hget, hn]
      cases hn0 : checkCellLit16 vm normU fid t2 (ux - 1) (uy - 1) v0 with
      | none => rw [hn0] at hstep; cases hstep
      | some n0 =>
      cases hn1 : checkCellLit16 vm normU fid t2 ux (uy - 1) v1 with
      | none => rw [hn0, hn1] at hstep; cases hstep
      | some n1 =>
      cases hn2 : checkCellLit16 vm normU fid t2 (ux + 1) (uy - 1) v2 with
      | none => rw [hn0, hn1, hn2] at hstep; cases hstep
      | some n2 =>
      cases hn3 : checkCellLit16 vm normU fid t2 (ux - 1) uy v3 with
      | none => rw [hn0, hn1, hn2, hn3] at hstep; cases hstep
      | some n3 =>
      cases hn4 : checkCellLit16 vm normU fid t2 (ux + 1) uy v4 with
      | none => rw [hn0, hn1, hn2, hn3, hn4] at hstep; cases hstep
      | some n4 =>
      cases hn5 : checkCellLit16 vm normU fid t2 (ux - 1) (uy + 1) v5 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5] at hstep; cases hstep
      | some n5 =>
      cases hn6 : checkCellLit16 vm normU fid t2 ux (uy + 1) v6 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6] at hstep; cases hstep
      | some n6 =>
      cases hn7 : checkCellLit16 vm normU fid t2 (ux + 1) (uy + 1) v7 with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7] at hstep; cases hstep
      | some n7 =>
      cases hctr : checkCellLit16 vm normU fid t2 ux uy vc with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr] at hstep; cases hstep
      | some ctr =>
      cases hnxt : checkCellLit16 vm normU fid (t2 + 1) ux uy vn with
      | none => rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; cases hstep
      | some nxt =>
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hctr, hnxt] at hstep; dsimp only at hstep
      cases hcl : buildB3S23Clause n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 with
      | none => rw [hcl] at hstep; cases hstep
      | some cl =>
        rw [hcl] at hstep; dsimp only at hstep
        rw [forceT16_eq] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        have hsat_cl : satClause (metaAssign16 vm trueGrid) cl := by
          apply buildB3S23Clause_sound _ n0 n1 n2 n3 n4 n5 n6 n7 ctr nxt ruleTag mask8 cl _ hcl
          have e0 := hchkCell fid t2 (ux - 1) (uy - 1) v0 n0 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn0
          have e1 := hchkCell fid t2 ux (uy - 1) v1 n1 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn1
          have e2 := hchkCell fid t2 (ux + 1) (uy - 1) v2 n2 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn2
          have e3 := hchkCell fid t2 (ux - 1) uy v3 n3 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn3
          have e4 := hchkCell fid t2 (ux + 1) uy v4 n4 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn4
          have e5 := hchkCell fid t2 (ux - 1) (uy + 1) v5 n5 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn5
          have e6 := hchkCell fid t2 ux (uy + 1) v6 n6 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn6
          have e7 := hchkCell fid t2 (ux + 1) (uy + 1) v7 n7 hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hn7
          have ec := hchkCell fid t2 ux uy vc ctr hfid_lt (by omega) (by omega) (by omega) (by omega) (by omega) hctr
          have en := hchkCell fid (t2 + 1) ux uy vn nxt hfid_lt ht_lt (by omega) (by omega) (by omega) (by omega) hnxt
          rw [e0, e1, e2, e3, e4, e5, e6, e7, ec, en, hstep_true]
          unfold step liveNeighbors coordAdd; dsimp only
          have cxm : ((ux - 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + -1 := by omega
          have cx0 : ((ux : Int) - 16) + 0 = (ux : Int) - 16 := by omega
          have cxp : ((ux + 1 : Nat) : Int) - 16 = ((ux : Int) - 16) + 1 := by omega
          have cym : ((uy - 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + -1 := by omega
          have cy0 : ((uy : Int) - 16) + 0 = (uy : Int) - 16 := by omega
          have cyp : ((uy + 1 : Nat) : Int) - 16 = ((uy : Int) - 16) + 1 := by omega
          rw [cxm, cx0, cxp, cym, cy0, cyp]
          congr 1; omega
        refine ⟨?_, ?_⟩
        · rw [← hstep.2.1]
          intro j c hj
          rcases t16Get4_set4_mem db cid j cl c hj with rfl | hold
          · exact hsat_cl
          · exact hdb j c hold
        · rw [← hstep.2.2, ← hskip, hchk]

theorem loadCorePow16_sound_box (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (lo hi : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ 30)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → lo - 1 ≤ ux → ux ≤ hi + 1 → lo - 1 ≤ uy → uy ≤ hi + 1 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (k n cid rem' cid' remC : Nat) (db db' : T16_4 (List Nat)) (s s' sC : U16S2)
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hchk : allCoreCoordsPow lo hi k n s = some (remC, sC))
    (hload : loadCorePow16 vm normU k n cid db s = some (rem', cid', db', s')) :
    satDB4 (metaAssign16 vm trueGrid) db' ∧ rem' = remC ∧ s' = sC := by
  induction k generalizing n cid rem' cid' remC db db' s s' sC with
  | zero =>
    cases n with
    | zero =>
      simp only [allCoreCoordsPow, loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hchk hload
      refine ⟨hload.2.2.1 ▸ hdb, by omega, ?_⟩
      rw [← hload.2.2.2, hchk.2]
    | succ n' =>
      simp only [allCoreCoordsPow, loadCorePow16] at hchk hload
      cases hcs : checkCoreCoordStep lo hi s with
      | none => rw [hcs] at hchk; cases hchk
      | some sChk =>
        rw [hcs] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        cases hst : loadCoreStep16 vm normU cid db s with
        | none => rw [hst] at hload; cases hload
        | some res =>
          rw [hst] at hload; rcases res with ⟨cid2, db2, s2⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hload
          have ⟨hsat, hsEq⟩ := loadCoreStep16_sound_box vm trueGrid hstep_true normU lo hi hlo hhi hnormU
            cid cid2 db db2 s s2 sChk hdb hcs hst
          refine ⟨hload.2.2.1 ▸ hsat, by omega, ?_⟩
          rw [← hload.2.2.2, hsEq, hchk.2]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [allCoreCoordsPow, loadCorePow16, Option.some.injEq, Prod.mk.injEq] at hchk hload
      refine ⟨hload.2.2.1 ▸ hdb, by omega, ?_⟩
      rw [← hload.2.2.2, hchk.2]
    | succ n' =>
      simp only [allCoreCoordsPow, loadCorePow16] at hchk hload
      cases hc1 : allCoreCoordsPow lo hi k (n' + 1) s with
      | none => rw [hc1] at hchk; cases hchk
      | some rc1 =>
        rw [hc1] at hchk; rcases rc1 with ⟨remC1, sC1⟩
        cases hr1 : loadCorePow16 vm normU k (n' + 1) cid db s with
        | none => rw [hr1] at hload; cases hload
        | some res1 =>
          rw [hr1] at hload; rcases res1 with ⟨rem1, cid1, db1, s1⟩
          have ⟨hsat1, hrem1, hs1Eq⟩ := ih (n' + 1) cid rem1 cid1 remC1 db db1 s s1 sC1 hdb hc1 hr1
          subst hrem1; subst hs1Eq
          cases rem1 with
          | zero =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hchk hload
            refine ⟨hload.2.2.1 ▸ hsat1, by omega, ?_⟩
            rw [← hload.2.2.2, hchk.2]
          | succ m =>
            exact ih (m + 1) cid1 rem' cid' remC db1 db' s1 s' sC hsat1 hchk hload

theorem loadGoals16_sound_box (vm : T16_3 Nat)
    (trueGrid : Nat → Nat → Coord → Bool)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (lo hi : Nat)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → lo - 1 ≤ ux → ux ≤ hi + 1 → lo - 1 ≤ uy → uy ≤ hi + 1 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      fid < 32 ∧ t < 16 ∧ lo - 1 ≤ ux ∧ ux ≤ hi + 1 ∧ lo - 1 ≤ uy ∧ uy ≤ hi + 1 ∧
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (cid cid' : Nat) (db db' : T16_4 (List Nat))
    (hdb : satDB4 (metaAssign16 vm trueGrid) db)
    (hld : loadGoals16 vm normU cid db goals = some (cid', db')) :
    satDB4 (metaAssign16 vm trueGrid) db' := by
  induction goals generalizing cid db with
  | nil =>
    simp only [loadGoals16, Option.some.injEq, Prod.mk.injEq] at hld
    rw [← hld.2]; exact hdb
  | cons g rest ih =>
    rcases g with ⟨fid, t, ux, uy, targ, v⟩
    simp only [loadGoals16] at hld
    cases hbd : (Nat.ble ux 31 && Nat.ble uy 31) with
    | false => rw [hbd] at hld; cases hld
    | true =>
      rw [hbd] at hld; dsimp only at hld
      cases hck : checkCellLit16 vm normU fid t ux uy v with
      | none => rw [hck] at hld; cases hld
      | some l =>
        rw [hck] at hld; dsimp only at hld
        rw [forceT16_eq] at hld
        rcases hgoals fid t ux uy targ v (List.Mem.head _) with ⟨hfid, ht, hx1, hx2, hy1, hy2, htg⟩
        have hl : evalLit (metaAssign16 vm trueGrid) l = trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) := by
          have hn := hnormU fid t ux uy hfid ht hx1 hx2 hy1 hy2
          unfold checkCellLit16 at hck; dsimp only at hck hn
          generalize hnu : normU fid t ux uy = nu at hck hn
          rcases nu with ⟨keyE, negB⟩; dsimp only at hck hn
          cases hget : t16Get3 vm v with
          | none => rw [hget] at hck; cases hck
          | some key =>
            rw [hget] at hck; dsimp only at hck
            cases hbeq : Nat.beq key keyE with
            | false => rw [hbeq] at hck; cases hck
            | true =>
              rw [hbeq] at hck
              have hkk : key = keyE := Nat.beq_eq.mp hbeq
              subst hkk; cases hck; cases negB
              · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
                rw [evalLit_pos, metaAssign16, hget, hn]
              · simp only [↓reduceIte] at hn ⊢
                rw [evalLit_neg, metaAssign16, hget, hn]
        cases targ
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [Nat.xor l 1] :=
            ⟨Nat.xor l 1, List.Mem.head _, by rw [evalLit_xor_one, hl, htg]; rfl⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold
        · dsimp only at hld
          have hsat_g : satClause (metaAssign16 vm trueGrid) [l] :=
            ⟨l, List.Mem.head _, by rw [hl, htg]⟩
          apply ih (fun f' t' x' y' tg' v' hm => hgoals f' t' x' y' tg' v' (List.Mem.tail _ hm)) (cid + 1) _ _ hld
          intro j c hj
          rcases t16Get4_set4_mem db cid j _ c hj with rfl | hold
          · exact hsat_g
          · exact hdb j c hold

/-- 带坐标安全盒 `[lo-1, hi+1]`（避免 `33 - ux` / `32 - ux` 在 `ux ∈ {0, 1}` 处 5-bit 回绕）的零-Tseitin 纯内核 LRAT16 主定理。 -/
theorem verifyZeroTseitinLRAT16_sound_box
    (trueGrid : Nat → Nat → Coord → Bool)
    (hstep_true : ∀ fid t p, trueGrid fid (t + 1) p = step (trueGrid fid t) p)
    (normU : Nat → Nat → Nat → Nat → Nat × Bool)
    (lo hi : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ 30)
    (hnormU : ∀ fid t ux uy, fid < 32 → t < 16 → lo - 1 ≤ ux → ux ≤ hi + 1 → lo - 1 ≤ uy → uy ≤ hi + 1 →
      let (keyE, negB) := normU fid t ux uy
      let f' := Nat.land keyE 31
      let t' := Nat.land (Nat.shiftRight keyE 5) 15
      let x' := Nat.land (Nat.shiftRight keyE 9) 31
      let y' := Nat.land (Nat.shiftRight keyE 14) 31
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) =
        if negB then !(trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
        else trueGrid f' t' ((x' : Int) - 16, (y' : Int) - 16))
    (kVars nVars kCore nCore kSteps nSteps : Nat)
    (goals : List (Nat × Nat × Nat × Nat × Bool × Nat))
    (hgoals : ∀ fid t ux uy targ v, (fid, t, ux, uy, targ, v) ∈ goals →
      fid < 32 ∧ t < 16 ∧ lo - 1 ≤ ux ∧ ux ≤ hi + 1 ∧ lo - 1 ≤ uy ∧ uy ≤ hi + 1 ∧
      trueGrid fid t ((ux : Int) - 16, (uy : Int) - 16) = targ)
    (varBlocks coreBlocks lratBlocks : List (List Nat))
    (hbox : allCoreCoordsIn lo hi kCore nCore coreBlocks = true)
    (hver : verifyZeroTseitinLRAT16 normU kVars nVars kCore nCore kSteps nSteps goals varBlocks coreBlocks lratBlocks = true) :
    False := by
  unfold allCoreCoordsIn at hbox
  cases hcp : allCoreCoordsPow lo hi kCore nCore ⟨0, 0, [], coreBlocks⟩ with
  | none => rw [hcp] at hbox; cases hbox
  | some rc =>
    rcases rc with ⟨remC, sCchk⟩
    cases remC with
    | succ _ => rw [hcp] at hbox; cases hbox
    | zero =>
      unfold verifyZeroTseitinLRAT16 at hver
      generalize hvm : loadVarPow16 kVars nVars .empty ⟨0, 0, [], varBlocks⟩ = loaded at hver
      rcases loaded with ⟨remV, vm, sV⟩
      cases remV with
      | succ _ => simp only at hver; cases hver
      | zero =>
        simp only at hver
        cases hlg : loadGoals16 vm normU 1 .empty goals with
        | none => rw [hlg] at hver; cases hver
        | some pG =>
          rw [hlg] at hver; rcases pG with ⟨nextCid, dbG⟩
          simp only at hver
          have hsat0 : satDB4 (metaAssign16 vm trueGrid) .empty := fun j c hj => by
            rw [t16Get4_empty] at hj; cases hj
          have hsatG := loadGoals16_sound_box vm trueGrid normU lo hi hnormU goals hgoals 1 nextCid .empty dbG hsat0 hlg
          cases hlc : loadCorePow16 vm normU kCore nCore nextCid dbG ⟨0, 0, [], coreBlocks⟩ with
          | none => rw [hlc] at hver; cases hver
          | some pC =>
            rw [hlc] at hver; rcases pC with ⟨remC', cidC, dbInit, sC⟩
            cases remC' with
            | succ _ => simp only at hver; cases hver
            | zero =>
              simp only at hver
              have ⟨hsatInit, _, _⟩ := loadCorePow16_sound_box vm trueGrid hstep_true normU lo hi hlo hhi hnormU
                kCore nCore nextCid 0 cidC 0 dbG dbInit _ sC sCchk hsatG hcp hlc
              have hrun := runLratPow16_sound (metaAssign16 vm trueGrid) kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ hsatInit
              cases hr : runLratPow16 kSteps nSteps dbInit ⟨0, 0, [], lratBlocks⟩ with
              | fail => rw [hr] at hver; cases hver
              | cont _ _ _ => rw [hr] at hver; cases hver
              | done => rw [hr] at hrun; exact hrun

end IceNineLife
