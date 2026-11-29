import GRHCompact
import TernaryGoldbach.MainTheorems

namespace TernaryGoldbach

/-- Restrict the GRHCompact zero-on-line theorem to the ranges in PlattGRH. -/
theorem plattGRH_of_grhCompact : PlattGRH := by
  intro q inst χ hPrimitive
  have onLine := @_root_.LFunction_eq_zero_re_of_isPrimitive q inst χ hPrimitive
  constructor
  · intro _ _ ρ hZero hPositive hBelowOne _
    exact onLine ρ hPositive hBelowOne hZero
  · intro _ _ ρ hZero hPositive hBelowOne _
    exact onLine ρ hPositive hBelowOne hZero

theorem ternary_goldbach_large_of_grhCompact : TernaryGoldbachFrom (10 ^ 27) :=
  ternary_goldbach_large_of_hypotheses plattGRH_of_grhCompact

theorem ternary_goldbach_of_grhCompact (hBG : BinaryGoldbachInput) : Statement :=
  ternary_goldbach_of_hypotheses plattGRH_of_grhCompact hBG

end TernaryGoldbach

#print axioms TernaryGoldbach.plattGRH_of_grhCompact
#print axioms TernaryGoldbach.ternary_goldbach_large_of_grhCompact
#print axioms TernaryGoldbach.ternary_goldbach_of_grhCompact
