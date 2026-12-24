/-
  VerifyAxioms.lean

  内核公理审计脚本：逐一打印 IceNineLife 库中全部 30 个主模块、240 条核心定理所依赖的底层公理。
  运行方式：`lake env lean VerifyAxioms.lean`
-/

import IceNineLife

open IceNineLife

-- 基础规则与对称性
#print axioms step_uniform_neighborhood
#print axioms evolve_translate
#print axioms D4.step_d4_equivariant

-- 1. 严格 / 对抗性单晶 IceNine 不存在性
#print axioms adversarial_iceNine_eventually_dead
#print axioms no_nonvanishing_adversarial_iceNine
#print axioms no_nonempty_constant_iceNine
#print axioms no_nonempty_stillLife_iceNine
#print axioms no_nonempty_periodic_agar_iceNine
#print axioms no_nonvanishing_strict_iceNine

-- 2. 黑洞模式与超稳定构型严格互斥性
#print axioms isBlackHolePattern_iff_vacuum_iceNine
#print axioms adversarial_iceNine_is_blackHole
#print axioms blackHole_and_superstable_mutually_exclusive
#print axioms blackHole_and_protectedCellSuperstable_mutually_exclusive
#print axioms blackHole_and_windowSuperstable_mutually_exclusive
#print axioms adversarial_iceNine_and_superstable_mutually_exclusive

-- 3. 有限缺陷与零密度稀疏缺陷单晶 IceNine 不存在性
#print axioms zeroDensity_has_clean_box
#print axioms finiteDefect_iceNine_eventually_dead_outside_box
#print axioms no_infinitelyNonVanishing_finiteDefect_iceNine
#print axioms zeroDensityDefect_iceNine_forces_zeroDensity_target
#print axioms no_positiveDensity_zeroDensityDefect_iceNine

-- 4. 多晶晶界、准晶体晶粒半径上界、紧致 Ω(1/(M·L)) 密度下界与正密度泡沫互斥性
#print axioms clean_box_single_grain
#print axioms quasicrystal_tiling_grain_radius_bound_x
#print axioms quasicrystal_tiling_grain_radius_bound_y
#print axioms quasicrystal_tiling_rect_hits_bad
#print axioms quasicrystal_tiling_linear_defect_density_lower_bound
#print axioms no_quasicrystal_polycrystalline_iceNine
#print axioms no_nonempty_spatialPeriodic_polycrystalline_iceNine
#print axioms blackHole_and_positiveDensityCrystal_mutually_exclusive

-- 5. 对抗性黑洞模式结构性阻碍定理（有限支撑/环面/四族宽≤3 防火墙/Baire 纲/Kleene 侵蚀）
#print axioms blackHole_finiteSupport_never_dies
#print axioms blackHole_visits_every_6x6
#print axioms mirrorGutter_forever_dead
#print axioms blackHole_torus_dies_in_finite_time
#print axioms no_height3_blackHole_pattern
#print axioms no_width3_blackHole_pattern
#print axioms no_diagMinus3_blackHole_pattern
#print axioms no_diagPlus3_blackHole_pattern
#print axioms blackHole_has_uniform_dead_core
#print axioms kleene3_erosion_half_c

-- 6. 永久死核(D)/可重燃(R)/黑洞(B)逻辑分离、5 细胞滑翔机与四族宽≤1 的 1 步盲湮灭
#print axioms isReignitable_iff_not_deadCore
#print axioms blackHole_implies_dense_uniform_dead_core
#print axioms reignitable_all_refutes_blackHole
#print axioms hollowShield_implies_deadCore_and_no_blackHole
#print axioms isotropicCA_deadCore_not_implies_blackHole
#print axioms evolve_glider0_mul4
#print axioms glider_hits_origin
#print axioms deadCore_finiteSupport_never_dies
#print axioms step_sandwich110_all_false
#print axioms no_height1_superstable_pattern
#print axioms no_width1_superstable_pattern
#print axioms height1_reignitable
#print axioms width1_reignitable
#print axioms no_height1_deadCore
#print axioms no_width1_deadCore
#print axioms step_diagSandwich_all_false
#print axioms no_diagMinus1_superstable_pattern
#print axioms no_diagPlus1_superstable_pattern
#print axioms diagMinus1_reignitable
#print axioms diagPlus1_reignitable
#print axioms no_diagMinus1_deadCore
#print axioms no_diagPlus1_deadCore

-- 7. 高度/宽度 ≤ 2 的 2 步 NFA 全平面湮灭与 45° 宽 ≤ 2 的 1 步盲湮灭（四族宽 ≤ 2 全排除）
#print axioms exists_height2_twoStep_annihilator
#print axioms no_height2_superstable_pattern
#print axioms no_width2_superstable_pattern
#print axioms height2_reignitable
#print axioms width2_reignitable
#print axioms no_height2_deadCore
#print axioms no_width2_deadCore
#print axioms step_diag2Sandwich_all_false
#print axioms no_diagMinus2_superstable_pattern
#print axioms no_diagPlus2_superstable_pattern
#print axioms diagMinus2_reignitable
#print axioms diagPlus2_reignitable
#print axioms no_diagMinus2_deadCore
#print axioms no_diagPlus2_deadCore

-- 8. 锐利边界与有限支撑构造（P=7 c/2 锐利行波、全活方盒超光锥地平线、3×3 完全可控、P=3 无镜像人字墙、有限支撑重燃原理、H=2 单步下界、Pitch-3 失稳与 H=1 真有限支撑端帽）
#print axioms waveP7_concrete_halfplane_barrier
#print axioms waveP7_kleene3_half_c_sharp
#print axioms solidBox_dead_horizon_R_plus_1
#print axioms solidRing5x5_kills_every_3x3_at_T2
#print axioms every_3x3_reignited_at_T2
#print axioms wallP3_chevron_emptyRight_inv
#print axioms finiteSupport_annihilation_reignitable_at
#print axioms finiteSupport_annihilation_reignitable
#print axioms finiteSupport_annihilation_not_deadCore
#print axioms finiteSupport_annihilation_not_superstable
#print axioms height2_T1_impossible
#print axioms pitch3_corner_deletion_instability
#print axioms step_finiteSandwich110_all_false
#print axioms exists_height1_finiteSupport_oneStep_annihilator

-- 9. 自修复晶体 1 步 1-比特精确二分分类与任意 n×m Pitch-4 方块阵列有限支撑滑翔机湮灭
#print axioms no_1step_1bit_selfHealing_any_grid
#print axioms no_nonempty_1step_1bit_selfHealing_stillLife
#print axioms no_nonempty_1step_1bit_selfHealing_periodic
#print axioms addOnly_1step_selfHealing_stillLife_live_eq2
#print axioms deleteOnly_1step_selfHealing_stillLife_live_eq3
#print axioms zebraGrid_stillLife
#print axioms zebraGrid_1step_addOnly_selfHealing
#print axioms unitBlockGrid_1step_deleteOnly_selfHealing
#print axioms evolve_overlay_disjoint_sep
#print axioms glidersGrid_evolve_mul4
#print axioms glider_block_hit8
#print axioms pitch4Sorted_glider_annihilation
#print axioms pitch4_rect_array_finiteSupport_annihilable
#print axioms finiteSupport_annihilation_not_blackHole
#print axioms pitch4_rect_array_reignitable_at
#print axioms no_pitch4_rect_array_superstable
#print axioms no_pitch4_rect_array_deadCore
#print axioms no_pitch4_rect_array_blackHole

-- 10. 随机汤遍历理论（真空 0-1 律、多晶零概率、遍历对偶三角与环20/光环12去相关反黑洞判据）
#print axioms randomSoup_vacuum_zero_one_law
#print axioms no_randomSoup_periodic_iceNine
#print axioms no_randomSoup_periodic_stillLife_iceNine
#print axioms polycrystalline_implies_hull
#print axioms no_randomSoup_polycrystalline_periodic_iceNine
#print axioms blackHole_implies_randomSoup_full_extinction
#print axioms superstable_implies_randomSoup_zero_extinction
#print axioms randomSoup_survival_refutes_blackHole
#print axioms randomSoup_extinction_refutes_superstable
#print axioms ring20_length
#print axioms block_disturbance_forces_outer_activity
#print axioms block_persists_if_outer_ring_p2
#print axioms summable_activity_refutes_blackHole
#print axioms limsup_density_pos_refutes_blackHole
#print axioms block_persists_if_halo12_never_born
#print axioms dead2_laterBorn_refutes_blackHole
#print axioms joint_halo12_hit_lt_block_refutes_blackHole
#print axioms decorrelated_halo12_refutes_blackHole

-- 11. 15×15 Pitch-3 双滑翔机 88 步全灭、稀疏灰烬云全灭、小聚类/空洞刚性与任意 n×m Pitch-3 通用有限支撑全灭
#print axioms pitch3_15x15_finiteSupport_annihilable
#print axioms pitch3_15x15_reignitable_at
#print axioms no_pitch3_15x15_superstable
#print axioms no_pitch3_15x15_deadCore
#print axioms no_pitch3_15x15_blackHole
#print axioms sparseDiagSorted_glider_annihilation
#print axioms any_sparse_block_cloud_finiteSupport_annihilable
#print axioms any_sparse_block_cloud_reignitable_at
#print axioms no_sparse_block_cloud_superstable
#print axioms no_sparse_block_cloud_deadCore
#print axioms no_sparse_block_cloud_blackHole
#print axioms pop_le2_step_empty
#print axioms pop_le4_bounded_and_eventually_p2
#print axioms min_holes_in_all_ones_step1
#print axioms min_holes_in_all_ones_step2
#print axioms holes7_blinker_forever
#print axioms pitch3RectGrid_stillLife
#print axioms pitch3RectGrid_evolve
#print axioms pitch3_even_rect_finiteSupport_annihilable
#print axioms pitch3_rect_array_finiteSupport_annihilable
#print axioms pitch3_even_rect_reignitable_at
#print axioms no_pitch3_even_rect_superstable
#print axioms no_pitch3_even_rect_deadCore
#print axioms no_pitch3_even_rect_blackHole
#print axioms pitch3_rect_array_reignitable_at
#print axioms no_pitch3_rect_array_superstable
#print axioms no_pitch3_rect_array_deadCore
#print axioms no_pitch3_rect_array_blackHole

-- 12. 无周期假设全局 2 步 1-比特自修复普遍不可能定理（纯内核决策树）与 T=3 锐利见证
#print axioms no_2step_1bit_selfHealing_any_grid
#print axioms no_nonempty_2step_1bit_selfHealing_stillLife
#print axioms no_nonempty_2step_1bit_selfHealing_periodic
#print axioms t3_49flip_origin_witness_exists

-- 13. Elkies 静物最大密度 1/2、锐利 1 步脆弱度 φ₁(S) ≥ ρ(S)、Fubini 灵敏度恒等式与 VVB 半平面唯一延拓刚性
#print axioms stillLife_valid3x3
#print axioms stillLife_density_le_half_box
#print axioms stillLife_no_density_gt_half
#print axioms stillLife_fragile1_ge_live_box
#print axioms stillLife_finite_fragile1_ge_live
#print axioms hzGrid_stillLife
#print axioms hzGrid_sharp_fragile1
#print axioms hbrickGrid_stillLife
#print axioms hbrickGrid_sharp_fragile1
#print axioms stillLife_sens1_exact
#print axioms stillLife_fubini_sensitivity_box
#print axioms stillLife_finite_fubini_sensitivity
#print axioms vvb_two_columns_force_plane
#print axioms vvb_halfplane_unique_continuation

-- 14. 纯内核 SWAR 2D 二值/三值位板演化引擎
#print axioms swarStepRaw_testBit_local
#print axioms swarStepSafe_sound
#print axioms swarRunSafe_zero_sound
#print axioms mkFullMask_testBit
#print axioms swarTriStep_sound
#print axioms swarTriStepPacked_sound

-- 15. 有限构型角点自修复（静物 T≤5、周期2 T≤4）、一维条带 T=3、7×7 1步屏蔽不可能、偶对称 D₄ T=3 及双格 T=3 见证
#print axioms halfplane_1step_immune_Tstep_live_stripe
#print axioms no_7x7_to_5x5_T1_any_exterior
#print axioms no_corner_1step_heal_if_survives
#print axioms no_3step_1bit_selfHealing_1D_stripe
#print axioms no_corner_stillLife_heal_le5
#print axioms no_nonempty_finite_stillLife_heal_le5
#print axioms no_corner_p2_heal_le4
#print axioms no_nonempty_finite_p2_bothPhase_heal_le4
#print axioms no_persistent_corner_pair_heal_2
#print axioms no_3step_evenD4_R2_selfHealing
#print axioms evenD4_live_g3_nontrivial
#print axioms t3_2cell_global_witness_exists

-- 16. 奇对称 D₄ 中心永死、p→1 全活背景空洞聚类刚性（|H| ≤ 9 全分类与 |H| = 10 逃逸滑翔机锐利阈值）
#print axioms odd_D4_dead_center_forever
#print axioms odd_D4_initial_live_nontrivial
#print axioms holes_le7_eventually_p2_and_no_stillLife
#print axioms holes_le8_step_pop_le4
#print axioms holes_le8_bounded_and_eventually_p2
#print axioms holes_le9_bounded_and_eventually_p2
#print axioms step_holes10Grid_eq_glider0
#print axioms holes10_glider_unbounded

-- 17. 45° 对角半平面 T=1 无条件剥离、全族对角宽≤3 真有限支撑通用湮灭与正交半平面 T=1 不可能分离
#print axioms universal_diagHalfPlane_T1_peel_shifted
#print axioms universal_diagHalfPlane_T1_peel
#print axioms diag1_finite_evaporates
#print axioms universal_diagMinus3_finiteSupport_annihilable
#print axioms universal_diagPlus3_finiteSupport_annihilable
#print axioms diagMinus3_reignitable
#print axioms diagPlus3_reignitable
#print axioms no_diagMinus3_superstable_pattern
#print axioms no_diagPlus3_superstable_pattern
#print axioms no_diagMinus3_deadCore
#print axioms no_diagPlus3_deadCore
#print axioms no_diagMinus3_blackHole_via_annihilation
#print axioms no_diagPlus3_blackHole_via_annihilation
#print axioms no_orth_halfplane_T1_peeler

-- 18. 无周期假设全局周期 2 振荡器密度上界 ρ_avg ≤ 16/31 与锐利 1 步脆弱度下界 φ₁^(p2) ≥ ρ_avg
#print axioms p2_density_le_16_31_box
#print axioms p2_no_avg_density_gt_16_31
#print axioms p2_fragile1_ge_avg_live_box
#print axioms p2_finite_fragile1_ge_avg_live

-- 19. 多晶晶界缺陷能量 10·ρ + ρ_GB ≤ 5（Pitch-3 锐利取等）与无周期假设静物锐利 2 步脆弱度 φ₂(S) ≥ ρ(S)
#print axioms stillLife_defect_energy_3x3_box
#print axioms stillLife_defect_energy_no_density_gt
#print axioms pitch3BlocksGrid_stillLife
#print axioms pitch3BlocksGrid_sharp_defect_energy
#print axioms stillLife_fragile2_ge_live_box
#print axioms stillLife_finite_fragile2_ge_live
#print axioms hzGrid_sharp_fragile2
#print axioms hbrickGrid_sharp_fragile2

-- 20. 通用纯内核零-Tseitin LRAT（纯 RUP）形式化验证引擎
#print axioms lratLetS_eq
#print axioms trieGet_leaf
#print axioms trieGet_set_mem
#print axioms trieGet_erase_some
#print axioms evalLit_pos
#print axioms evalLit_neg
#print axioms evalLit_xor_one
#print axioms maskSound_zero
#print axioms maskSound_set
#print axioms addFalses_sound
#print axioms unitScan_sound
#print axioms rupHints_sound
#print axioms eraseListU16_satDB
#print axioms runPackedLRAT_sound
#print axioms buildB3S23Clause_sound
#print axioms lookupCellLit_sound
#print axioms loadCoreClauses_sound
#print axioms verifyZeroTseitinLRAT_sound

-- 21. 严格 16 叉树纯内核 LRAT16 引擎与界盒接口
#print axioms forceT16_eq
#print axioms rupHints4_sound
#print axioms runLratPow16_sound
#print axioms unpack_packKeyU
#print axioms verifyZeroTseitinLRAT16_sound
#print axioms verifyZeroTseitinLRAT16_sound_bounded
#print axioms verifyZeroTseitinLRAT16_sound_box

-- 22. 非周期 T = 2 零出生逐点自愈不可能性、单调熄灭、全周期 P ≥ 1 静态坍缩与扩张前沿障碍
#print axioms no_2step_aperiodic_birth_origin
#print axioms no_2step_aperiodic_birth_cell
#print axioms no_2step_aperiodic_001_origin
#print axioms pointwise_2step_selfHealing_dead_stays_dead
#print axioms allPhase_pointwise_2step_selfHealing_periodic_cell_constant
#print axioms allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife
#print axioms no_2step_pointwise_expanding_front
#print axioms vacuum_satisfies_allPhase_pointwise_2step_selfHealing

-- 23. 非周期 (1, 0, 1) 与严格周期-2 双相自愈、T = 3 全平面锐度、even-D₄ 中心零出生与高 T 对称周期-2 自愈证伪
#print axioms no_evenD4_center_birth
#print axioms no_evenD4_p2_center_oscillation
#print axioms no_2step_aperiodic_101_origin
#print axioms no_2step_aperiodic_101_cell
#print axioms no_2step_strict_p2_live_cell
#print axioms no_2step_strict_p2_bothPhase_cell
#print axioms no_2step_strict_p2_bothPhase_global
#print axioms blinkerEndpointGrid_strict_p2_origin
#print axioms aperiodic_T3_1011_global_sharp
#print axioms no_5step_evenD4_p2_R2_selfHealing
#print axioms evenD4BlockGrid_witness
#print axioms no_6step_oddD4_p2_R1_selfHealing
#print axioms no_6step_oddD4_p2_R1_ball_selfHealing
#print axioms oddD4TubGrid_witness

-- 24. 低密度 p → 0 全平面 |L| ≤ 4 集群精确灰烬分类、统一 T = 11 锁相与 |L| = 5 滑翔机锐利阈值
#print axioms atMost2_dies_step1
#print axioms atMost3_eventually_period2
#print axioms every_atMost4_settle_and_ash
#print axioms every_atMost4_eventually_period2
#print axioms every_atMost4_period2_ge11
#print axioms every_atMost4_exact_ash_classification
#print axioms glider5_step4_translate
#print axioms glider5_evolve_4k
#print axioms glider5_escapes_sharp

-- 25. 任意半平面 2 步普遍可控性、任意可靠抽象域 v ≥ c/2 边际侵蚀与四分之一平面 M_{2×2} 关联域 v = c 角点侵蚀障碍
#print axioms halfPlane_2step_universal_kill
#print axioms halfPlane_2step_universal_reignite
#print axioms halfPlane_2step_full_control_any_boundary
#print axioms halfPlane_1step_cannot_reignite_sharp
#print axioms any_sound_abstract_domain_halfPlane_c2_erosion
#print axioms quarterPlane_1step_full2x2_realizable
#print axioms quarterPlane_1step_vertEdge_realizable
#print axioms quarterPlane_1step_horizEdge_realizable
#print axioms any_sound_m2x2_quarterPlane_corner_speed_c_erosion

-- 26. 全平面 Glider + Block 零逃逸滑翔机完备分类定理（μ_Block(G) = 0，全 D₄ 与平移）
#print axioms validSwarMasks_mk
#print axioms swarIterSafe_sound
#print axioms step_union_of_Linf3
#print axioms evolve_union_of_Linf3
#print axioms gliderBlock_far_miss_all_time
#print axioms gliderBlock_grazing_miss_all_time
#print axioms gliderBlock_hit_all12_settle_zero_gliders
#print axioms gliderBlock_universal_dichotomy

-- 27. 全平面 LWSS + Block 零逃逸飞船完备分类定理（μ_Block(LWSS) = 0，全 D₄ 与平移）
#print axioms lwss_evolve_4
#print axioms lwssPhase_support
#print axioms lwssBlock_miss_all_time
#print axioms lwssBlock_hit_all80_settle_zero_ships
#print axioms lwssBlock_universal_dichotomy

-- 28. 全平面 Glider + Blinker 精确亚临界分支比完备分类定理（μ_Blinker(G) = 7 / 12 < 1，全 96 几何与 D₄）
#print axioms blinkerH_step
#print axioms blinkerV_step
#print axioms blinkerOri_evolve
#print axioms glider5_flipDiag_eq_evolve2
#print axioms gliderBlinker_flipDiag_duality
#print axioms swarIterSafeMaskBin_sound
#print axioms swarIterSafeMaskBin_no_forbid
#print axioms encodesBox_peel
#print axioms gliderBlinker_far_miss_all_time
#print axioms gliderBlinker_grazing_miss_all_time
#print axioms canonical_hit_classified
#print axioms canonical_hit_annihilates
#print axioms gliderBlinker_hit_all96_classified
#print axioms gliderBlinker_exact_ratio_7_12
#print axioms gliderBlinker_universal_dichotomy
