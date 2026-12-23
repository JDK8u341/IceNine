/-
  VerifyAxioms.lean

  内核公理审计脚本：逐一打印 IceNineLife 库中全部 115 个核心定理所依赖的底层公理。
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

-- 9. 自修复晶体 1 步 1-比特精确二分分类与任意 n×m Pitch-4 方块阵列有限支撑滑翔机湮灭（首个任意大二维族）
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

-- 10. 随机汤遍历理论（真空 0-1 律、单晶/多晶周期晶体零概率与遍历对偶三角）
#print axioms randomSoup_vacuum_zero_one_law
#print axioms no_randomSoup_periodic_iceNine
#print axioms no_randomSoup_periodic_stillLife_iceNine
#print axioms polycrystalline_implies_hull
#print axioms no_randomSoup_polycrystalline_periodic_iceNine
#print axioms blackHole_implies_randomSoup_full_extinction
#print axioms superstable_implies_randomSoup_zero_extinction
#print axioms randomSoup_survival_refutes_blackHole
#print axioms randomSoup_extinction_refutes_superstable
