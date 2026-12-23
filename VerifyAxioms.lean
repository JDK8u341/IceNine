/-
  VerifyAxioms.lean

  内核公理审计脚本：逐一打印 IceNineLife 库中全部 15 个核心定理所依赖的底层公理。
  运行方式：`lake env lean VerifyAxioms.lean`
-/

import IceNineLife

open IceNineLife

#print axioms step_uniform_neighborhood
#print axioms evolve_translate
#print axioms D4.step_d4_equivariant
#print axioms adversarial_iceNine_eventually_dead
#print axioms no_nonvanishing_adversarial_iceNine
#print axioms no_nonempty_constant_iceNine
#print axioms no_nonempty_stillLife_iceNine
#print axioms no_nonempty_periodic_agar_iceNine
#print axioms no_nonvanishing_strict_iceNine
#print axioms isBlackHolePattern_iff_vacuum_iceNine
#print axioms adversarial_iceNine_is_blackHole
#print axioms blackHole_and_superstable_mutually_exclusive
#print axioms blackHole_and_protectedCellSuperstable_mutually_exclusive
#print axioms blackHole_and_windowSuperstable_mutually_exclusive
#print axioms adversarial_iceNine_and_superstable_mutually_exclusive
