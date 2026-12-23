/-
  VerifyAxioms.lean

  内核公理审计脚本：逐一打印 IceNineLife 库中全部 41 个核心定理所依赖的底层公理。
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

-- 4. 多晶晶界、错位、准晶体晶粒半径上界与正密度泡沫互斥性
#print axioms clean_box_single_grain
#print axioms quasicrystal_tiling_grain_radius_bound_x
#print axioms quasicrystal_tiling_grain_radius_bound_y
#print axioms no_quasicrystal_polycrystalline_iceNine
#print axioms no_nonempty_spatialPeriodic_polycrystalline_iceNine
#print axioms blackHole_and_positiveDensityCrystal_mutually_exclusive

-- 5. 对抗性黑洞模式结构性阻碍定理（有限支撑/环面/宽度3防火墙/对角大坝/Baire 纲/Kleene 侵蚀）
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

-- 6. 随机汤遍历理论（真空 0-1 律与单晶/多晶零密度周期晶体零概率定理）
#print axioms randomSoup_vacuum_zero_one_law
#print axioms no_randomSoup_periodic_iceNine
#print axioms no_randomSoup_periodic_stillLife_iceNine
#print axioms polycrystalline_implies_hull
#print axioms no_randomSoup_polycrystalline_periodic_iceNine
