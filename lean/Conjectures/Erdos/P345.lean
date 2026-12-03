import Conjectures.Goldbach.RoughFifthMass
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable def theta (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

theorem theta_le_vonMangoldt (n : ℕ) : theta n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : Nat.Prime n
  · simp [theta, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [theta, hn]

theorem residueSlice_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (L U q c : ℕ) :
    0 ≤ residueSlice f L U q c := Finset.sum_nonneg fun n _ => hf n

theorem residueSlice_primepower_error {U : ℕ} (hU : 1 ≤ U) (L q c : ℕ) :
    |residueSlice ArithmeticFunction.vonMangoldt L U q c - residueSlice theta L U q c| ≤
      2 * Real.sqrt U * Real.log U := by
  have hdiff : 0 ≤ residueSlice ArithmeticFunction.vonMangoldt L U q c -
      residueSlice theta L U q c := by
    rw [residueSlice, residueSlice, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun n _ => sub_nonneg.mpr (theta_le_vonMangoldt n)
  rw [abs_of_nonneg hdiff, residueSlice, residueSlice, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 U, (ArithmeticFunction.vonMangoldt n - theta n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn,_⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnL,hnU⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_Ioc.mpr ⟨by omega, hnU⟩
      · intro n _ _
        exact sub_nonneg.mpr (theta_le_vonMangoldt n)
    _ = Chebyshev.psi U - Chebyshev.theta U := by
      simp only [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast,
        theta, Finset.sum_filter]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hU)

end LargePrimeGaps
end OAI


namespace E
noncomputable def oddSineSum (M : ℕ) (x : ℝ) : ℝ :=
 ∑ i ∈ Finset.range M, Real.sin ((2 * (i : ℝ) + 1) * x)
theorem oddSineSum_identity (M : ℕ) (x : ℝ) :
   Real.sin x * oddSineSum M x = Real.sin ((M : ℝ) * x) ^ 2 := by
 have h := Real.sin_mul_sum_sin M (2 * x) x
 have hsum : (∑ i ∈ Finset.range M, Real.sin (2 * x * (i : ℝ) + x)) = oddSineSum M x := by
   apply Finset.sum_congr rfl
   intro i _
   congr 1
   ring
 rw [hsum] at h
 have h1 : 2 * x / 2 = x := by ring
 have h2 : (M : ℝ) * (2 * x) / 2 = (M : ℝ) * x := by ring
 have h3 : ((M : ℝ) - 1) * (2 * x) / 2 + x = (M : ℝ) * x := by ring
 rw [h1, h2, h3] at h
 nlinarith only [h]
theorem oddSineSum_abs_le (M : ℕ) (x : ℝ) : |oddSineSum M x| ≤ M := by
 calc
   _ ≤ ∑ i ∈ Finset.range M, |Real.sin ((2 * (i : ℝ) + 1) * x)| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ _i ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum (fun i _ => Real.abs_sin_le_one _)
   _ = _ := by simp
theorem oddSineSum_zero (M : ℕ) : oddSineSum M 0 = 0 := by simp [oddSineSum]
theorem oddSineSum_pi (M : ℕ) : oddSineSum M Real.pi = 0 := by
 apply Finset.sum_eq_zero
 intro i _
 have heq : (2 * (i : ℝ) + 1) * Real.pi = ((2 * i + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
 rw [heq, Real.sin_nat_mul_pi]
theorem oddSineSum_abs_le_inv_sin (M : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
   |oddSineSum M x| ≤ 1 / |Real.sin x| := by
 have hid := congrArg abs (oddSineSum_identity M x)
 simp only [abs_mul, abs_pow] at hid
 have hnum := Real.abs_sin_le_one ((M : ℝ) * x)
 have hnum0 := abs_nonneg (Real.sin ((M : ℝ) * x))
 apply (le_div_iff₀ (abs_pos.mpr hx)).mpr
 nlinarith
theorem oddSineSum_nonneg (M : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ Real.pi) :
   0 ≤ oddSineSum M x := by
 by_cases h0 : x = 0
 · rw [h0, oddSineSum_zero]
 by_cases hπ : x = Real.pi
 · rw [hπ, oddSineSum_pi]
 have hs := Real.sin_pos_of_pos_of_lt_pi
   (lt_of_le_of_ne hx (Ne.symm h0)) (lt_of_le_of_ne hxπ hπ)
 have hid := oddSineSum_identity M x
 nlinarith [sq_nonneg (Real.sin ((M : ℝ) * x))]
theorem oddSineSum_small_angle_lower (M : ℕ) (hM : 1 ≤ M) {x : ℝ}
   (hx : 0 < x) (hsmall : (M : ℝ) * x ≤ Real.pi / 2) :
   4 / Real.pi ^ 2 * (M : ℝ) ^ 2 * x ≤ oddSineSum M x := by
 have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
 have hMx : 0 ≤ (M : ℝ) * x := mul_nonneg (by positivity) hx.le
 have hxπ : x ≤ Real.pi := by nlinarith [Real.pi_pos]
 have hsum := oddSineSum_nonneg M hx.le hxπ
 have hsx := Real.sin_le hx.le
 have hnum := Real.mul_le_sin hMx hsmall
 have hnum0 : 0 ≤ 2 / Real.pi * ((M : ℝ) * x) := by positivity
 have hsquare : (2 / Real.pi * ((M : ℝ) * x)) ^ 2 ≤ Real.sin ((M : ℝ) * x) ^ 2 := by
   nlinarith
 have hmult := mul_le_mul_of_nonneg_right hsx hsum
 have hid := oddSineSum_identity M x
 have halg : (2 / Real.pi * ((M : ℝ) * x)) ^ 2 =
     (4 / Real.pi ^ 2 * (M : ℝ) ^ 2 * x) * x := by
   field_simp
   ring
 rw [halg] at hsquare
 apply (mul_le_mul_iff_left₀ hx).mp
 nlinarith only [hsquare, hmult, hid]
end E

namespace E
noncomputable def scaledSineBlock (p v : ℕ) (t : ℝ) : ℝ :=
 oddSineSum (p * v) (Real.pi * t / (2 * (p : ℝ)))
theorem scaledSineBlock_abs_le (p v : ℕ) (t : ℝ) :
   |scaledSineBlock p v t| ≤ (p * v : ℕ) := oddSineSum_abs_le _ _
theorem scaledSineBlock_nonneg (p v : ℕ) (hp : 0 < p) {t : ℝ}
   (ht : 0 ≤ t) (htp : t ≤ 2 * (p : ℝ)) : 0 ≤ scaledSineBlock p v t := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 apply oddSineSum_nonneg
 · positivity
 · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mpr
   nlinarith [Real.pi_pos]
theorem scaledSineBlock_small_lower (p v : ℕ) (hp : 0 < p) (hv : 0 < v) {t : ℝ}
   (ht : 0 < t) (hvt : (v : ℝ) * t ≤ 1) :
   2 / Real.pi * (v : ℝ) ^ 2 * p * t ≤ scaledSineBlock p v t := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hx : 0 < Real.pi * t / (2 * (p : ℝ)) := by positivity
 have hangle : ((p * v : ℕ) : ℝ) * (Real.pi * t / (2 * (p : ℝ))) =
     Real.pi / 2 * ((v : ℝ) * t) := by
   push_cast
   field_simp
 have hsmall : ((p * v : ℕ) : ℝ) * (Real.pi * t / (2 * (p : ℝ))) ≤ Real.pi / 2 := by
   rw [hangle]
   nlinarith [Real.pi_pos]
 have hM : 1 ≤ p * v := Nat.succ_le_of_lt (Nat.mul_pos hp hv)
 have hb := oddSineSum_small_angle_lower (p * v) hM hx hsmall
 have heq : 4 / Real.pi ^ 2 * ((p * v : ℕ) : ℝ) ^ 2 *
     (Real.pi * t / (2 * (p : ℝ))) = 2 / Real.pi * (v : ℝ) ^ 2 * p * t := by
   push_cast
   field_simp
   ring
 rw [heq] at hb
 exact hb
end E

namespace E
theorem sum_odd_reals (M : ℕ) :
   (∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1)) = (M : ℝ) ^ 2 := by
 induction M with
 | zero => simp
 | succ M ih =>
   rw [Finset.sum_range_succ, ih]
   push_cast
   ring
theorem oddSineSum_abs_le_square_mul (M : ℕ) (x : ℝ) :
   |oddSineSum M x| ≤ (M : ℝ) ^ 2 * |x| := by
 calc
   _ ≤ ∑ i ∈ Finset.range M, |Real.sin ((2 * (i : ℝ) + 1) * x)| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1) * |x| := by
     apply Finset.sum_le_sum
     intro i _
     have h := Real.abs_sin_le_abs (x := (2 * (i : ℝ) + 1) * x)
     simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (i : ℝ) + 1)] using h
   _ = _ := by rw [← Finset.sum_mul, sum_odd_reals]
theorem scaledSineBlock_abs_linear (p v : ℕ) (hp : 0 < p) (t : ℝ) :
   |scaledSineBlock p v t| ≤ Real.pi / 2 * (p : ℝ) * (v : ℝ) ^ 2 * |t| := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hb := oddSineSum_abs_le_square_mul (p * v) (Real.pi * t / (2 * (p : ℝ)))
 change |scaledSineBlock p v t| ≤ _ at hb
 have heq : ((p * v : ℕ) : ℝ) ^ 2 * |Real.pi * t / (2 * (p : ℝ))| =
     Real.pi / 2 * (p : ℝ) * (v : ℝ) ^ 2 * |t| := by
   rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * p by positivity)]
   push_cast
   field_simp
 rw [heq] at hb
 exact hb
end E

namespace E
theorem summable_nat_pow_div_two (d : ℕ) :
   Summable (fun j : ℕ => (j : ℝ) ^ d / 2 ^ j) := by
 have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
   (r := (1 / 2 : ℝ)) (by norm_num)
 simpa only [one_div, inv_pow, div_eq_mul_inv, one_mul] using h
theorem summable_succ_pow_div_two (d : ℕ) :
   Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ d / 2 ^ j) := by
 have hinj : Function.Injective (fun j : ℕ => j + 1) := by
   intro i j hij
   dsimp only at hij
   omega
 have h := (summable_nat_pow_div_two d).comp_injective hinj
 have hm := h.mul_left 2
 apply hm.congr
 intro j
 dsimp only [Function.comp_apply]
 rw [pow_succ]
 field_simp
end E

namespace E
noncomputable def dyadicSineLevel (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (j : ℕ) (x : ℝ) : ℝ :=
 ∑ p ∈ P j, scaledSineBlock p (v j) (x / 2 ^ j)
theorem sum_nat_le_square_of_interval (P : Finset ℕ) (X : ℕ)
   (hP : P ⊆ Finset.Icc 1 X) : (∑ p ∈ P, (p : ℝ)) ≤ (X : ℝ) ^ 2 := by
 have hc : P.card ≤ X := by simpa using Finset.card_le_card hP
 have hs : (∑ p ∈ P, (p : ℝ)) ≤ (P.card : ℝ) * X := by
   calc
     _ ≤ ∑ _p ∈ P, (X : ℝ) := Finset.sum_le_sum (fun p hp => by
       exact_mod_cast (Finset.mem_Icc.mp (hP hp)).2)
     _ = _ := by simp
 have hcR : (P.card : ℝ) ≤ X := by exact_mod_cast hc
 nlinarith [Nat.cast_nonneg (α := ℝ) X]
theorem dyadicSineLevel_abs_bound (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q j : ℕ) (x : ℝ)
   (hP : P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2)) (hv : v j ≤ j + 1) :
   |dyadicSineLevel P v j x| ≤
     (Real.pi / 2 * (q : ℝ) ^ 2 * |x|) * ((j + 1 : ℕ) : ℝ) ^ 6 / 2 ^ j := by
 let C := Real.pi / 2 * |x| / 2 ^ j
 have hC : 0 ≤ C := by dsimp only [C]; positivity
 have heach : ∀ p ∈ P j, |scaledSineBlock p (v j) (x / 2 ^ j)| ≤ C * (v j : ℝ) ^ 2 * p := by
   intro p hp
   have hp0 : 0 < p := by have hh := (Finset.mem_Icc.mp (hP hp)).1; omega
   have hb := scaledSineBlock_abs_linear p (v j) hp0 (x / 2 ^ j)
   rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at hb
   calc
     _ ≤ Real.pi / 2 * (p : ℝ) * (v j : ℝ) ^ 2 * (|x| / 2 ^ j) := hb
     _ = _ := by dsimp only [C]; ring
 have hs := sum_nat_le_square_of_interval (P j) (q * (j + 1) ^ 2) hP
 have hvR : (v j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hv
 have hv2 := pow_le_pow_left₀ (Nat.cast_nonneg (v j)) hvR 2
 calc
   |dyadicSineLevel P v j x| ≤ ∑ p ∈ P j, |scaledSineBlock p (v j) (x / 2 ^ j)| :=
     Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ p ∈ P j, C * (v j : ℝ) ^ 2 * p := Finset.sum_le_sum heach
   _ = C * (v j : ℝ) ^ 2 * (∑ p ∈ P j, (p : ℝ)) := by rw [Finset.mul_sum]
   _ ≤ C * (v j : ℝ) ^ 2 * ((q * (j + 1) ^ 2 : ℕ) : ℝ) ^ 2 :=
     mul_le_mul_of_nonneg_left hs (by positivity)
   _ ≤ C * ((j + 1 : ℕ) : ℝ) ^ 2 * ((q * (j + 1) ^ 2 : ℕ) : ℝ) ^ 2 :=
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv2 hC) (by positivity)
   _ = _ := by dsimp only [C]; push_cast; ring
theorem summable_dyadicSineLevels (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q : ℕ) (x : ℝ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) : Summable (fun j => dyadicSineLevel P v j x) := by
 have h := (summable_succ_pow_div_two 6).mul_left (Real.pi / 2 * (q : ℝ) ^ 2 * |x|)
 apply h.of_norm_bounded
 intro j
 rw [Real.norm_eq_abs]
 calc
   _ ≤ (Real.pi / 2 * (q : ℝ) ^ 2 * |x|) * ((j + 1 : ℕ) : ℝ) ^ 6 / 2 ^ j :=
     dyadicSineLevel_abs_bound P v q j x (hP j) (hv j)
   _ = _ := by ring
theorem dyadicSineLevel_nonneg_tail (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (r j : ℕ) (x : ℝ)
   (hx : 0 ≤ x) (hrj : r ≤ j) (hxr : x ≤ 2 ^ (r + 1))
   (hP : ∀ p ∈ P j, 0 < p) : 0 ≤ dyadicSineLevel P v j x := by
 have hpowers : (2 : ℝ) ^ r ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hrj
 have ht : x / 2 ^ j ≤ 2 := by
   apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
   rw [pow_succ] at hxr
   nlinarith
 apply Finset.sum_nonneg
 intro p hp
 apply scaledSineBlock_nonneg p (v j) (hP p hp) (by positivity)
 have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
 linarith
end E

namespace E
theorem tsum_ge_initial_sum_of_nonnegative_tail (f : ℕ → ℝ) (hf : Summable f)
   (r : ℕ) (htail : ∀ j, r ≤ j → 0 ≤ f j) :
   (∑ j ∈ Finset.range r, f j) ≤ ∑' j, f j := by
 have heq := hf.sum_add_tsum_nat_add r
 have hpos : 0 ≤ ∑' j, f (j + r) := tsum_nonneg (fun j => htail _ (by omega))
 linarith
theorem dyadicSineTotal_pos_small (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q : ℕ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) (hP0 : (P 0).Nonempty) (hv0 : v 0 = 1)
   {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
   0 < Real.sin (Real.pi * x) + ∑' j, dyadicSineLevel P v j x := by
 have hpos : ∀ j, 0 ≤ dyadicSineLevel P v j x := by
   intro j
   apply dyadicSineLevel_nonneg_tail P v 0 j x hx.le (by omega) (by norm_num; linarith)
   intro p hp
   exact (Finset.mem_Icc.mp (hP j hp)).1
 obtain ⟨p, hp⟩ := hP0
 have hp0 : 0 < p := (Finset.mem_Icc.mp (hP 0 hp)).1
 have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp0
 have hblock := scaledSineBlock_small_lower p 1 hp0 (by omega) hx (by simpa using hx1)
 have hblockpos : 0 < scaledSineBlock p 1 x := by
   have hc : 0 < 2 / Real.pi * (1 : ℝ) ^ 2 * p * x := by positivity
   exact hc.trans_le (by simpa only [Nat.cast_one] using hblock)
 have hfirst : 0 < dyadicSineLevel P v 0 x := by
   have hs : scaledSineBlock p 1 x ≤ dyadicSineLevel P v 0 x := by
     change scaledSineBlock p 1 x ≤ ∑ a ∈ P 0, scaledSineBlock a (v 0) (x / 2 ^ 0)
     simp only [pow_zero, div_one, hv0]
     apply Finset.single_le_sum _ hp
     intro a ha
     apply scaledSineBlock_nonneg a 1 ((Finset.mem_Icc.mp (hP 0 ha)).1) hx.le
     have haR : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp (hP 0 ha)).1
     linarith
   exact hblockpos.trans_le hs
 have hsum : dyadicSineLevel P v 0 x ≤ ∑' j, dyadicSineLevel P v j x := by
   have hs := (summable_dyadicSineLevels P v q x hP hv).sum_le_tsum
     ({0} : Finset ℕ) (fun j _ => hpos j)
   simpa using hs
 have hsin : 0 ≤ Real.sin (Real.pi * x) :=
   Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
 linarith
end E

namespace E
def belovLevelPrimes (q j : ℕ) : Finset ℕ := (Nat.primesLE (q * (j + 1) ^ 2)).erase 2
noncomputable def belovMultiplicity (j : ℕ) : ℕ := 1 + ⌊Real.log ((j + 1 : ℕ) : ℝ)⌋₊
noncomputable def belovSineLevel (q j : ℕ) (x : ℝ) : ℝ :=
 dyadicSineLevel (belovLevelPrimes q) belovMultiplicity j x
noncomputable def belovSineTotal (q : ℕ) (x : ℝ) : ℝ :=
 Real.sin (Real.pi * x) + ∑' j, belovSineLevel q j x
theorem belovLevelPrimes_subset (q j : ℕ) : belovLevelPrimes q j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2) := by
 intro p hp
 have hmem := Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)
 exact Finset.mem_Icc.mpr ⟨hmem.2.one_le, hmem.1⟩
theorem belovLevelPrimes_zero_nonempty (q : ℕ) (hq : 3 ≤ q) : (belovLevelPrimes q 0).Nonempty := by
 refine ⟨3, Finset.mem_erase.mpr ⟨by decide, ?_⟩⟩
 apply Nat.mem_primesLE.mpr
 exact ⟨by simpa using hq, Nat.prime_three⟩
theorem belovMultiplicity_zero : belovMultiplicity 0 = 1 := by simp [belovMultiplicity]
theorem belovMultiplicity_le (j : ℕ) : belovMultiplicity j ≤ j + 1 := by
 have hnon : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))
 have hfloor := Nat.floor_le hnon
 have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
 have hh : (⌊Real.log ((j + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ j := by
   push_cast at hlog hfloor ⊢
   linarith
 have hn : ⌊Real.log ((j + 1 : ℕ) : ℝ)⌋₊ ≤ j := by exact_mod_cast hh
 unfold belovMultiplicity
 omega
theorem summable_belovSineLevels (q : ℕ) (x : ℝ) : Summable (fun j => belovSineLevel q j x) :=
 summable_dyadicSineLevels (belovLevelPrimes q) belovMultiplicity q x
   (belovLevelPrimes_subset q) belovMultiplicity_le
theorem belovSineTotal_pos_small (q : ℕ) (hq : 3 ≤ q) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
   0 < belovSineTotal q x :=
 dyadicSineTotal_pos_small (belovLevelPrimes q) belovMultiplicity q
   (belovLevelPrimes_subset q) belovMultiplicity_le
   (belovLevelPrimes_zero_nonempty q hq) belovMultiplicity_zero hx hx1
theorem belovSineLevels_nonnegative_tail (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
   ∃ r : ℕ, ∀ j, r ≤ j → 0 ≤ belovSineLevel q j x := by
 have ht : Filter.Tendsto (fun r : ℕ => (2 : ℝ) ^ r) Filter.atTop Filter.atTop :=
   tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop x)
 have hpow : (2 : ℝ) ^ r ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
 refine ⟨r, ?_⟩
 intro j hj
 apply dyadicSineLevel_nonneg_tail (belovLevelPrimes q) belovMultiplicity r j x hx hj ((hr r le_rfl).trans hpow)
 intro p hp
 exact (Finset.mem_Icc.mp (belovLevelPrimes_subset q j hp)).1
theorem belovSineTotal_ge_prefix (q r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ 2 ^ (r + 1)) :
   Real.sin (Real.pi * x) + (∑ j ∈ Finset.range r, belovSineLevel q j x) ≤ belovSineTotal q x := by
 apply add_le_add_right
 apply tsum_ge_initial_sum_of_nonnegative_tail _ (summable_belovSineLevels q x) r
 intro j hj
 apply dyadicSineLevel_nonneg_tail (belovLevelPrimes q) belovMultiplicity r j x hx hj hxr
 intro p hp
 exact (Finset.mem_Icc.mp (belovLevelPrimes_subset q j hp)).1
end E

namespace E
theorem belovLevelPrimes_prime {q j p : ℕ} (hp : p ∈ belovLevelPrimes q j) : p.Prime :=
 (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
theorem belovLevelPrimes_three_le {q j p : ℕ} (hp : p ∈ belovLevelPrimes q j) : 3 ≤ p := by
 have htwo := (belovLevelPrimes_prime hp).two_le
 have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
 omega
theorem belovSineLevel_nonneg_of_phase_le_six (q j : ℕ) {x : ℝ}
   (hx : 0 ≤ x) (hphase : x / 2 ^ j ≤ 6) : 0 ≤ belovSineLevel q j x := by
 change 0 ≤ ∑ p ∈ belovLevelPrimes q j, scaledSineBlock p (belovMultiplicity j) (x / 2 ^ j)
 apply Finset.sum_nonneg
 intro p hp
 have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast belovLevelPrimes_three_le hp
 exact scaledSineBlock_nonneg p _ (by have := belovLevelPrimes_three_le hp; omega)
   (by positivity) (by linarith)
theorem belovSineLevel_zero_ge_neg_three (q : ℕ) {x : ℝ}
   (hx : 0 ≤ x) (hx8 : x ≤ 8) : -3 ≤ belovSineLevel q 0 x := by
 classical
 change -3 ≤ ∑ p ∈ belovLevelPrimes q 0, scaledSineBlock p (belovMultiplicity 0) (x / 2 ^ 0)
 simp only [belovMultiplicity_zero, pow_zero, div_one]
 have hrest : 0 ≤ ∑ p ∈ (belovLevelPrimes q 0).erase 3, scaledSineBlock p 1 x := by
   apply Finset.sum_nonneg
   intro p hp
   obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
   have hp4 : 4 ≤ p := by have := belovLevelPrimes_three_le hmem; omega
   have hp4R : (4 : ℝ) ≤ p := by exact_mod_cast hp4
   exact scaledSineBlock_nonneg p 1 (by omega) hx (by linarith)
 by_cases hthree : 3 ∈ belovLevelPrimes q 0
 · have heq := Finset.sum_erase_add (belovLevelPrimes q 0) (fun p => scaledSineBlock p 1 x) hthree
   have hb := neg_abs_le (scaledSineBlock 3 1 x)
   have hab := scaledSineBlock_abs_le 3 1 x
   norm_num at hab
   linarith
 · rw [Finset.erase_eq_of_notMem hthree] at hrest
   linarith
theorem belovSineLevel_six_gt_argument (q : ℕ) (hq : 3 ≤ q) {x : ℝ}
   (hx : 0 < x) (hx8 : x ≤ 8) : x < belovSineLevel q 6 x := by
 have h131 : 131 ∈ belovLevelPrimes q 6 := by
   apply Finset.mem_erase.mpr
   refine ⟨by decide, Nat.mem_primesLE.mpr ⟨?_, by norm_num⟩⟩
   nlinarith
 have hvpos : 0 < belovMultiplicity 6 := by unfold belovMultiplicity; omega
 have hvle : (belovMultiplicity 6 : ℝ) ≤ 7 := by exact_mod_cast belovMultiplicity_le 6
 have hphase : (belovMultiplicity 6 : ℝ) * (x / 2 ^ 6) ≤ 1 := by
   norm_num
   nlinarith
 have hb := scaledSineBlock_small_lower 131 (belovMultiplicity 6) (by norm_num) hvpos
   (show 0 < x / 2 ^ 6 by positivity) hphase
 have hs : scaledSineBlock 131 (belovMultiplicity 6) (x / 2 ^ 6) ≤ belovSineLevel q 6 x := by
   change scaledSineBlock 131 (belovMultiplicity 6) (x / 2 ^ 6) ≤
     ∑ p ∈ belovLevelPrimes q 6, scaledSineBlock p (belovMultiplicity 6) (x / 2 ^ 6)
   refine Finset.single_le_sum (f := fun p : ℕ => scaledSineBlock p (belovMultiplicity 6) (x / 2 ^ 6)) ?_ h131
   intro p hp
   have hpR : (3 : ℝ) ≤ p := by exact_mod_cast belovLevelPrimes_three_le hp
   exact scaledSineBlock_nonneg p _ (by have := belovLevelPrimes_three_le hp; omega)
     (by positivity) (by norm_num; linarith)
 have hv1 : (1 : ℝ) ≤ belovMultiplicity 6 := by exact_mod_cast hvpos
 have hpi := Real.pi_lt_four
 have hpipos := Real.pi_pos
 have hconst : 1 < 2 / Real.pi * (belovMultiplicity 6 : ℝ) ^ 2 * 131 / 64 := by
   apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
   simp only [one_mul]
   calc
     64 < 2 * (belovMultiplicity 6 : ℝ) ^ 2 * 131 / Real.pi := by
       apply (lt_div_iff₀ hpipos).mpr
       nlinarith [sq_nonneg ((belovMultiplicity 6 : ℝ) - 1)]
     _ = _ := by ring
 have hmul := mul_lt_mul_of_pos_right hconst hx
 norm_num at hb
 nlinarith
theorem belovSineTotal_pos_upto_eight (q : ℕ) (hq : 3 ≤ q) {x : ℝ}
   (hx : 0 < x) (hx8 : x ≤ 8) : 0 < belovSineTotal q x := by
 by_cases hx1 : x ≤ 1
 · exact belovSineTotal_pos_small q hq hx hx1
 have hlevel := belovSineLevel_six_gt_argument q hq hx hx8
 have hsin : -1 ≤ Real.sin (Real.pi * x) := Real.neg_one_le_sin _
 by_cases hx6 : x ≤ 6
 · have hn : ∀ j, 0 ≤ belovSineLevel q j x := by
     intro j
     apply belovSineLevel_nonneg_of_phase_le_six q j hx.le
     have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
     exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
   have hsum := (summable_belovSineLevels q x).sum_le_tsum ({6} : Finset ℕ) (fun j _ => hn j)
   simp only [Finset.sum_singleton] at hsum
   unfold belovSineTotal
   linarith
 · have hn : ∀ j, j ≠ 0 → 0 ≤ belovSineLevel q j x := by
     intro j hj
     apply belovSineLevel_nonneg_of_phase_le_six q j hx.le
     have hp : (2 : ℝ) ≤ 2 ^ j := by
       simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ j by omega)
     exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
   have houtside : ∀ j, j ∉ ({0, 6} : Finset ℕ) → 0 ≤ belovSineLevel q j x := by
     intro j hj
     apply hn j
     intro heq
     subst j
     exact hj (by simp)
   have hsum := (summable_belovSineLevels q x).sum_le_tsum ({0, 6} : Finset ℕ) houtside
   simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ {6}), Finset.sum_singleton] at hsum
   have hzero := belovSineLevel_zero_ge_neg_three q hx.le hx8
   unfold belovSineTotal
   linarith
end E

namespace E
theorem log_two_profile_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 3 / 4 := by
 constructor
 · linarith [Real.log_two_gt_d9]
 · linarith [Real.log_two_lt_d9]
theorem primeCounting_le_five_mul_div_log (n : ℕ) (hn : 2 ≤ n) :
   (Nat.primeCounting n : ℝ) ≤ 5 * (n : ℝ) / Real.log (n : ℝ) := by
 have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
 have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
 have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
 have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
 have hlogroot := Real.log_sqrt hn0
 have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
   have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
     rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
     norm_num
   rw [heq]
   linarith [log_two_profile_bounds.2]
 have hsqrtlog : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
   have h := Real.log_le_sub_one_of_pos hsqpos
   have hsquare := Real.sq_sqrt hn0
   nlinarith [mul_le_mul_of_nonneg_right h hsqpos.le]
 have hp := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) hnR
 simp only [Nat.floor_natCast] at hp
 have heq : Real.log 4 * (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) =
     (2 * Real.log 4 * (n : ℝ)) / Real.log (n : ℝ) := by
   rw [hlogroot]
   ring
 rw [heq] at hp
 have hsub : (Nat.primeCounting n : ℝ) - Real.sqrt (n : ℝ) ≤
     (2 * Real.log 4 * (n : ℝ)) / Real.log (n : ℝ) := by linarith
 have hscaled := (le_div_iff₀ hlog).mp hsub
 apply (le_div_iff₀ hlog).mpr
 nlinarith [mul_le_mul_of_nonneg_right hlog4 hn0]
end E

namespace E
abbrev DyadicLevelIndex (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (j : ℕ) :=
 Σ p : P j, Fin ((p : ℕ) * v j)
abbrev DyadicSineIndex (P : ℕ → Finset ℕ) (v : ℕ → ℕ) :=
 Σ j : ℕ, DyadicLevelIndex P v j
noncomputable def dyadicAtomFrequency (j p i : ℕ) : ℝ :=
 (2 * (i : ℝ) + 1) / (2 ^ (j + 1) * (p : ℝ))
noncomputable def dyadicFrequency (P : ℕ → Finset ℕ) (v : ℕ → ℕ)
   (a : DyadicSineIndex P v) : ℝ :=
 dyadicAtomFrequency a.1 a.2.1 a.2.2
theorem dyadicAtomFrequency_nonneg (j p i : ℕ) : 0 ≤ dyadicAtomFrequency j p i := by
 unfold dyadicAtomFrequency
 positivity
theorem dyadicAtomFrequency_pos (j p i : ℕ) (hp : 0 < p) :
   0 < dyadicAtomFrequency j p i := by
 unfold dyadicAtomFrequency
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 positivity
theorem sum_dyadicAtomFrequency (j p v : ℕ) (hp : 0 < p) :
   (∑ i : Fin (p * v), dyadicAtomFrequency j p i) =
     (p : ℝ) * (v : ℝ) ^ 2 / 2 ^ (j + 1) := by
 rw [Fin.sum_univ_eq_sum_range]
 unfold dyadicAtomFrequency
 rw [← Finset.sum_div, sum_odd_reals]
 have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
 push_cast
 field_simp
theorem sum_dyadicFrequency_level (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (j : ℕ)
   (hP : ∀ p ∈ P j, 0 < p) :
   (∑ a : DyadicLevelIndex P v j, dyadicFrequency P v ⟨j, a⟩) =
     ∑ p ∈ P j, (p : ℝ) * (v j : ℝ) ^ 2 / 2 ^ (j + 1) := by
 rw [Fintype.sum_sigma]
 have heach : ∀ p : P j,
     (∑ i : Fin ((p : ℕ) * v j), dyadicFrequency P v ⟨j, ⟨p, i⟩⟩) =
       (p : ℝ) * (v j : ℝ) ^ 2 / 2 ^ (j + 1) := by
   intro p
   exact sum_dyadicAtomFrequency j p (v j) (hP p p.property)
 simp_rw [heach]
 exact Finset.sum_finset_coe (fun p : ℕ => (p : ℝ) * (v j : ℝ) ^ 2 / 2 ^ (j + 1)) (P j)
theorem dyadicFrequency_level_bound (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q j : ℕ)
   (hP : P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2)) (hv : v j ≤ j + 1) :
   (∑ a : DyadicLevelIndex P v j, dyadicFrequency P v ⟨j, a⟩) ≤
     ((q : ℝ) ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 6 / 2 ^ j := by
 rw [sum_dyadicFrequency_level P v j (fun p hp => (Finset.mem_Icc.mp (hP hp)).1)]
 have hs := sum_nat_le_square_of_interval (P j) (q * (j + 1) ^ 2) hP
 have hvR : (v j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hv
 have hv2 := pow_le_pow_left₀ (Nat.cast_nonneg (v j)) hvR 2
 calc
   _ = (∑ p ∈ P j, (p : ℝ)) * (v j : ℝ) ^ 2 / 2 ^ (j + 1) := by
     rw [← Finset.sum_div, ← Finset.sum_mul]
   _ ≤ ((q * (j + 1) ^ 2 : ℕ) : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) := by
     apply div_le_div_of_nonneg_right _ (by positivity)
     exact mul_le_mul hs hv2 (by positivity) (by positivity)
   _ = _ := by rw [pow_succ]; push_cast; ring
theorem summable_dyadicFrequency (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q : ℕ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) : Summable (dyadicFrequency P v) := by
 apply (summable_sigma_of_nonneg (f := dyadicFrequency P v)
   (fun a => dyadicAtomFrequency_nonneg a.1 a.2.1 a.2.2)).2
 refine ⟨fun _ => Summable.of_finite, ?_⟩
 have hb := (summable_succ_pow_div_two 6).mul_left ((q : ℝ) ^ 2 / 2)
 apply hb.of_norm_bounded
 intro j
 have hnon : 0 ≤ ∑ a : DyadicLevelIndex P v j, dyadicFrequency P v ⟨j, a⟩ :=
   Finset.sum_nonneg (fun a _ => dyadicAtomFrequency_nonneg j a.1 a.2)
 rw [tsum_fintype, Real.norm_eq_abs, abs_of_nonneg hnon]
 calc
   _ ≤ ((q : ℝ) ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 6 / 2 ^ j :=
     dyadicFrequency_level_bound P v q j (hP j) (hv j)
   _ = _ := by ring
end E

namespace E
theorem sum_sine_dyadicFrequency_level (P : ℕ → Finset ℕ) (v : ℕ → ℕ)
   (j : ℕ) (x : ℝ) :
   (∑ a : DyadicLevelIndex P v j,
     Real.sin (Real.pi * x * dyadicFrequency P v ⟨j, a⟩)) =
     dyadicSineLevel P v j x := by
 rw [Fintype.sum_sigma]
 calc
   _ = ∑ p : P j, scaledSineBlock p (v j) (x / 2 ^ j) := by
     apply Finset.sum_congr rfl
     intro p _
     change (∑ i : Fin ((p : ℕ) * v j),
       Real.sin (Real.pi * x * dyadicAtomFrequency j p i)) = _
     rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
       Real.sin (Real.pi * x * dyadicAtomFrequency j p i))]
     unfold scaledSineBlock oddSineSum
     apply Finset.sum_congr rfl
     intro i _
     congr 1
     unfold dyadicAtomFrequency
     rw [pow_succ]
     simp only [div_eq_mul_inv, mul_inv_rev]
     ring
   _ = dyadicSineLevel P v j x := by
     unfold dyadicSineLevel
     exact Finset.sum_finset_coe (fun p : ℕ => scaledSineBlock p (v j) (x / 2 ^ j)) (P j)
theorem summable_sine_dyadicFrequency (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q : ℕ) (x : ℝ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) :
   Summable (fun a => Real.sin (Real.pi * x * dyadicFrequency P v a)) := by
 have hs := (summable_dyadicFrequency P v q hP hv).mul_left (Real.pi * |x|)
 apply hs.of_norm_bounded
 intro a
 rw [Real.norm_eq_abs]
 calc
   _ ≤ |Real.pi * x * dyadicFrequency P v a| := Real.abs_sin_le_abs
   _ = Real.pi * |x| * dyadicFrequency P v a := by
     have hn : 0 ≤ dyadicFrequency P v a :=
       dyadicAtomFrequency_nonneg a.1 a.2.1 a.2.2
     rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos,
       abs_of_nonneg hn]
theorem summable_abs_sine_dyadicFrequency (P : ℕ → Finset ℕ) (v : ℕ → ℕ)
   (q : ℕ) (x : ℝ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) :
   Summable (fun a => |Real.sin (Real.pi * x * dyadicFrequency P v a)|) :=
 (summable_sine_dyadicFrequency P v q x hP hv).abs
theorem tsum_sine_dyadicFrequency (P : ℕ → Finset ℕ) (v : ℕ → ℕ) (q : ℕ) (x : ℝ)
   (hP : ∀ j, P j ⊆ Finset.Icc 1 (q * (j + 1) ^ 2))
   (hv : ∀ j, v j ≤ j + 1) :
   (∑' a, Real.sin (Real.pi * x * dyadicFrequency P v a)) =
     ∑' j, dyadicSineLevel P v j x := by
 rw [(summable_sine_dyadicFrequency P v q x hP hv).tsum_sigma]
 apply tsum_congr
 intro j
 rw [tsum_fintype]
 exact sum_sine_dyadicFrequency_level P v j x
end E

namespace E
abbrev BelovFamilyIndex (q : ℕ) :=
 Unit ⊕ DyadicSineIndex (belovLevelPrimes q) belovMultiplicity
noncomputable def belovFrequency (q : ℕ) : BelovFamilyIndex q → ℝ
 | .inl _ => 1
 | .inr a => dyadicFrequency (belovLevelPrimes q) belovMultiplicity a
noncomputable def belovDenominator (q : ℕ) (a : BelovFamilyIndex q) : ℝ :=
 (belovFrequency q a)⁻¹
theorem dyadicAtomFrequency_lt_multiplicity (j p v i : ℕ) (hp : 0 < p) (hi : i < p * v) :
   dyadicAtomFrequency j p i < (v : ℝ) / 2 ^ j := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hnum : 2 * (i : ℝ) + 1 < 2 * ((p : ℝ) * v) := by
   exact_mod_cast (show 2 * i + 1 < 2 * (p * v) by omega)
 have hh := mul_lt_mul_of_pos_right hnum (show (0 : ℝ) < 2 ^ j by positivity)
 unfold dyadicAtomFrequency
 apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
 rw [pow_succ]
 nlinarith only [hh]
theorem belovMultiplicity_le_two_pow (j : ℕ) : belovMultiplicity j ≤ 2 ^ j := by
 apply (belovMultiplicity_le j).trans
 have h : j < 2 ^ j := Nat.lt_two_pow_self
 omega
theorem belovFrequency_pos (q : ℕ) (a : BelovFamilyIndex q) : 0 < belovFrequency q a := by
 cases a with
 | inl _ => norm_num [belovFrequency]
 | inr a =>
   exact dyadicAtomFrequency_pos a.1 a.2.1 a.2.2
     ((Finset.mem_Icc.mp (belovLevelPrimes_subset q a.1 a.2.1.property)).1)
theorem belovFrequency_le_one (q : ℕ) (a : BelovFamilyIndex q) : belovFrequency q a ≤ 1 := by
 cases a with
 | inl _ => norm_num [belovFrequency]
 | inr a =>
   have hp := (Finset.mem_Icc.mp (belovLevelPrimes_subset q a.1 a.2.1.property)).1
   have h := dyadicAtomFrequency_lt_multiplicity a.1 a.2.1 (belovMultiplicity a.1)
     a.2.2 hp a.2.2.isLt
   have hm : (belovMultiplicity a.1 : ℝ) ≤ 2 ^ a.1 := by
     exact_mod_cast belovMultiplicity_le_two_pow a.1
   exact h.le.trans ((div_le_one (by positivity : (0 : ℝ) < 2 ^ a.1)).mpr hm)
theorem belovDenominator_pos (q : ℕ) (a : BelovFamilyIndex q) : 0 < belovDenominator q a :=
 inv_pos.mpr (belovFrequency_pos q a)
theorem one_le_belovDenominator (q : ℕ) (a : BelovFamilyIndex q) : 1 ≤ belovDenominator q a :=
 (one_le_inv₀ (belovFrequency_pos q a)).mpr (belovFrequency_le_one q a)
theorem belovDenominator_base (q : ℕ) : belovDenominator q (.inl ()) = 1 := by
 simp [belovDenominator, belovFrequency]
theorem inv_belovDenominator (q : ℕ) (a : BelovFamilyIndex q) :
   (belovDenominator q a)⁻¹ = belovFrequency q a := by
 simp [belovDenominator]
theorem summable_belovFrequency (q : ℕ) : Summable (belovFrequency q) := by
 apply Summable.sum
 · exact Summable.of_finite
 · exact summable_dyadicFrequency (belovLevelPrimes q) belovMultiplicity q
     (belovLevelPrimes_subset q) belovMultiplicity_le
theorem summable_inv_belovDenominator (q : ℕ) :
   Summable (fun a => (belovDenominator q a)⁻¹) := by
 simpa only [inv_belovDenominator] using summable_belovFrequency q
theorem summable_belovSineFamily (q : ℕ) (x : ℝ) :
   Summable (fun a => Real.sin (Real.pi * x / belovDenominator q a)) := by
 have h := (summable_belovFrequency q).mul_left (Real.pi * |x|)
 apply h.of_norm_bounded
 intro a
 rw [Real.norm_eq_abs]
 calc
   _ ≤ |Real.pi * x / belovDenominator q a| := Real.abs_sin_le_abs
   _ = Real.pi * |x| * belovFrequency q a := by
     rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (belovDenominator_pos q a),
       div_eq_mul_inv, inv_belovDenominator]
theorem tsum_belovSineFamily (q : ℕ) (x : ℝ) :
   (∑' a, Real.sin (Real.pi * x / belovDenominator q a)) = belovSineTotal q x := by
 have hl : Summable ((fun a => Real.sin (Real.pi * x / belovDenominator q a)) ∘ Sum.inl) :=
   Summable.of_finite
 have hr : Summable ((fun a => Real.sin (Real.pi * x / belovDenominator q a)) ∘ Sum.inr) := by
   change Summable (fun a => Real.sin (Real.pi * x /
     (dyadicFrequency (belovLevelPrimes q) belovMultiplicity a)⁻¹))
   simpa only [div_eq_mul_inv, inv_inv]
     using summable_sine_dyadicFrequency (belovLevelPrimes q) belovMultiplicity q x
       (belovLevelPrimes_subset q) belovMultiplicity_le
 rw [Summable.tsum_sum hl hr]
 have heq := tsum_sine_dyadicFrequency (belovLevelPrimes q) belovMultiplicity q x
   (belovLevelPrimes_subset q) belovMultiplicity_le
 simpa only [belovDenominator, belovFrequency, div_eq_mul_inv, inv_inv, mul_one,
   tsum_fintype, Fintype.sum_unique, belovSineTotal, belovSineLevel] using
   congrArg (fun y => Real.sin (Real.pi * x) + y) heq
theorem belovSineFamily_pos_small (q : ℕ) (hq : 3 ≤ q) {x : ℝ}
   (hx : 0 < x) (hx1 : x ≤ 1) :
   0 < ∑' a, Real.sin (Real.pi * x / belovDenominator q a) := by
 rw [tsum_belovSineFamily]
 exact belovSineTotal_pos_small q hq hx hx1
end E

namespace E
theorem finite_reciprocal_sublevel {ι : Type*} (Λ : ι → ℝ)
   (hΛ : ∀ a, 0 < Λ a) (hs : Summable (fun a => (Λ a)⁻¹)) (x : ℝ) :
   {a | Λ a ≤ x}.Finite := by
 classical
 by_cases hx : 0 < x
 · let s : Set ι := {a | Λ a ≤ x}
   have hc : Summable (fun _ : s => x⁻¹) := by
     apply (hs.subtype (fun a => a ∈ s)).of_norm_bounded
     intro a
     rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
     exact (inv_le_inv₀ hx (hΛ a.val)).mpr a.property
   exact Set.finite_coe_iff.mp (Finite.of_summable_const (inv_pos.mpr hx) hc)
 · apply Set.finite_empty.subset
   intro a ha
   have hp := hΛ a
   have hn : x ≤ 0 := le_of_not_gt hx
   exact False.elim (by change Λ a ≤ x at ha; linarith)
noncomputable def belovCutoff (q : ℕ) (x : ℝ) : Finset (BelovFamilyIndex q) :=
 (finite_reciprocal_sublevel (belovDenominator q) (belovDenominator_pos q)
   (summable_inv_belovDenominator q) x).toFinset
theorem mem_belovCutoff (q : ℕ) (x : ℝ) (a : BelovFamilyIndex q) :
   a ∈ belovCutoff q x ↔ belovDenominator q a ≤ x := by
 simp [belovCutoff]
noncomputable def belovCountingProfile (q : ℕ) (x : ℝ) : ℕ := (belovCutoff q x).card
theorem belovCountingProfile_monotone (q : ℕ) : Monotone (belovCountingProfile q) := by
 intro x y hxy
 apply Finset.card_le_card
 intro a ha
 exact (mem_belovCutoff q y a).mpr (((mem_belovCutoff q x a).mp ha).trans hxy)
theorem belovCountingProfile_zero_below_one (q : ℕ) {x : ℝ} (hx : x < 1) :
   belovCountingProfile q x = 0 := by
 apply Finset.card_eq_zero.mpr
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro a ha
 have h := (mem_belovCutoff q x a).mp ha
 have hl := one_le_belovDenominator q a
 linarith
theorem belovCountingProfile_one_pos (q : ℕ) : 1 ≤ belovCountingProfile q 1 := by
 apply Finset.card_pos.mpr
 exact ⟨.inl (), (mem_belovCutoff q 1 (.inl ())).mpr (by rw [belovDenominator_base])⟩
noncomputable def belovProfileMajorant (q N : ℕ) : ℝ :=
 ∑' a : BelovFamilyIndex q, min 1 ((N : ℝ) / belovDenominator q a)
theorem belovProfileTerm_nonneg (q N : ℕ) (a : BelovFamilyIndex q) :
   0 ≤ min 1 ((N : ℝ) / belovDenominator q a) :=
 le_min (by norm_num) (div_nonneg (Nat.cast_nonneg N) (belovDenominator_pos q a).le)
theorem belovProfileMajorant_summable (q N : ℕ) :
   Summable (fun a => min 1 ((N : ℝ) / belovDenominator q a)) := by
 apply ((summable_belovFrequency q).mul_left (N : ℝ)).of_norm_bounded
 intro a
 have hn := belovProfileTerm_nonneg q N a
 rw [Real.norm_eq_abs, abs_of_nonneg hn]
 calc
   _ ≤ (N : ℝ) / belovDenominator q a := min_le_right _ _
   _ = (N : ℝ) * belovFrequency q a := by rw [div_eq_mul_inv, inv_belovDenominator]
theorem belovProfileMajorant_nonneg (q N : ℕ) : 0 ≤ belovProfileMajorant q N := by
 apply tsum_nonneg
 exact belovProfileTerm_nonneg q N
theorem belovProfileMajorant_monotone (q : ℕ) : Monotone (belovProfileMajorant q) := by
 intro N M hNM
 apply (belovProfileMajorant_summable q N).tsum_le_tsum _ (belovProfileMajorant_summable q M)
 intro a
 apply min_le_min_left
 apply div_le_div_of_nonneg_right _ (belovDenominator_pos q a).le
 exact_mod_cast hNM
theorem belovCountingProfile_le_majorant (q N : ℕ) :
   (belovCountingProfile q (N : ℝ) : ℝ) ≤ belovProfileMajorant q N := by
 have hsum := (belovProfileMajorant_summable q N).sum_le_tsum (belovCutoff q N)
   (fun a _ => belovProfileTerm_nonneg q N a)
 have heq : (∑ a ∈ belovCutoff q (N : ℝ), min 1 ((N : ℝ) / belovDenominator q a)) =
     (belovCountingProfile q (N : ℝ) : ℝ) := by
   calc
     _ = ∑ _a ∈ belovCutoff q (N : ℝ), (1 : ℝ) := by
       apply Finset.sum_congr rfl
       intro a ha
       apply min_eq_left
       apply (le_div_iff₀ (belovDenominator_pos q a)).mpr
       simpa using (mem_belovCutoff q (N : ℝ) a).mp ha
     _ = _ := by simp [belovCountingProfile]
 rwa [heq] at hsum
theorem belovProfileMajorant_double (q N : ℕ) :
   belovProfileMajorant q (2 * N) ≤ 2 * belovProfileMajorant q N := by
 have htwice := (belovProfileMajorant_summable q N).mul_left 2
 have hsum : belovProfileMajorant q (2 * N) ≤
     ∑' a, 2 * min 1 ((N : ℝ) / belovDenominator q a) := by
   apply (belovProfileMajorant_summable q (2 * N)).tsum_le_tsum _ htwice
   intro a
   push_cast
   have hm := min_le_min_right (2 * ((N : ℝ) / belovDenominator q a))
     (show (1 : ℝ) ≤ 2 by norm_num)
   have hmin : min (2 : ℝ) (2 * ((N : ℝ) / belovDenominator q a)) =
       2 * min 1 ((N : ℝ) / belovDenominator q a) := by
     symm
     simpa only [mul_one] using mul_min_of_nonneg (1 : ℝ)
       ((N : ℝ) / belovDenominator q a) (by norm_num : (0 : ℝ) ≤ 2)
   rw [hmin] at hm
   simpa only [mul_div_assoc] using hm
 simpa only [tsum_mul_left, belovProfileMajorant] using hsum
end E

namespace E
theorem belovMultiplicity_real_le (j : ℕ) :
   (belovMultiplicity j : ℝ) ≤ 1 + Real.log ((j + 1 : ℕ) : ℝ) := by
 have hn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))
 have h := Nat.floor_le hn
 unfold belovMultiplicity
 push_cast at h ⊢
 linarith
theorem belov_scale_log_lower (q j : ℕ) (hq : 256 ≤ q) :
   4 + 2 * Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log ((q * (j + 1) ^ 2 : ℕ) : ℝ) := by
 have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
 have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
 have hlq := Real.log_le_log (by norm_num : (0 : ℝ) < 256) (show (256 : ℝ) ≤ q by exact_mod_cast hq)
 have heq : Real.log (256 : ℝ) = 8 * Real.log 2 := by
   rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
   norm_num
 rw [heq] at hlq
 push_cast at hj0 ⊢
 rw [Real.log_mul hq0.ne' (pow_pos hj0 2).ne', Real.log_pow]
 norm_num only [Nat.cast_ofNat]
 nlinarith [log_two_profile_bounds.1]
theorem belovMultiplicity_twice_le_log_scale (q j : ℕ) (hq : 256 ≤ q) :
   2 * (belovMultiplicity j : ℝ) ≤ Real.log ((q * (j + 1) ^ 2 : ℕ) : ℝ) := by
 have hv := belovMultiplicity_real_le j
 have hl := belov_scale_log_lower q j hq
 linarith
theorem belovMultiplicity_square_le_log_scale (q j : ℕ) (hq : 256 ≤ q) :
   3 * (belovMultiplicity j : ℝ) ^ 2 ≤
     ((j + 1 : ℕ) : ℝ) * Real.log ((q * (j + 1) ^ 2 : ℕ) : ℝ) := by
 let l := Real.log ((j + 1 : ℕ) : ℝ)
 have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))
 have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
 have ht := Real.quadratic_le_exp_of_nonneg hl
 rw [Real.exp_log hj] at ht
 have hm := mul_le_mul_of_nonneg_right ht (show 0 ≤ 4 + 2 * l by linarith)
 have hcube : 0 ≤ l ^ 3 := pow_nonneg hl _
 have hsquare : 3 * (1 + l) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) * (4 + 2 * l) := by
   nlinarith
 have hv := pow_le_pow_left₀ (Nat.cast_nonneg (belovMultiplicity j)) (belovMultiplicity_real_le j) 2
 have hlog := mul_le_mul_of_nonneg_left (belov_scale_log_lower q j hq) hj.le
 dsimp only [l] at hsquare
 nlinarith
theorem sum_belov_primes_mul_log (q j : ℕ) (hq : 256 ≤ q) :
   (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) * Real.log ((q * (j + 1) ^ 2 : ℕ) : ℝ) ≤
     5 * ((q * (j + 1) ^ 2 : ℕ) : ℝ) ^ 2 := by
 let X := q * (j + 1) ^ 2
 have hX : 2 ≤ X := by dsimp only [X]; nlinarith [Nat.one_le_pow 2 (j + 1) (by omega : 1 ≤ j + 1)]
 have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
 have hcard : (belovLevelPrimes q j).card ≤ Nat.primeCounting X := by
   calc
     _ ≤ (Nat.primesLE X).card := Finset.card_le_card (Finset.erase_subset 2 (Nat.primesLE X))
     _ = _ := Nat.primesLE_card_eq_primeCounting X
 have hs : (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) ≤ (X : ℝ) * Nat.primeCounting X := by
   calc
     _ ≤ ∑ _p ∈ belovLevelPrimes q j, (X : ℝ) := by
       apply Finset.sum_le_sum
       intro p hp
       exact_mod_cast (Finset.mem_Icc.mp (belovLevelPrimes_subset q j hp)).2
     _ = (belovLevelPrimes q j).card * (X : ℝ) := by simp
     _ ≤ (Nat.primeCounting X : ℝ) * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hX0
     _ = _ := by ring
 have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
 have hp := (le_div_iff₀ hlog).mp (primeCounting_le_five_mul_div_log X hX)
 have hmul := mul_le_mul_of_nonneg_left hp hX0
 exact (mul_le_mul_of_nonneg_right hs hlog.le).trans (by nlinarith)
theorem belov_level_count_bound (q j : ℕ) (hq : 256 ≤ q) :
   (belovMultiplicity j : ℝ) * (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) ≤
     (5 / 2 : ℝ) * (q : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 4 := by
 have hs0 : 0 ≤ ∑ p ∈ belovLevelPrimes q j, (p : ℝ) := Finset.sum_nonneg (fun p _ => Nat.cast_nonneg p)
 have hv := mul_le_mul_of_nonneg_right (belovMultiplicity_twice_le_log_scale q j hq) hs0
 have hs := sum_belov_primes_mul_log q j hq
 push_cast at hs hv ⊢
 nlinarith
theorem belov_level_reciprocal_numerator_bound (q j : ℕ) (hq : 256 ≤ q) :
   (belovMultiplicity j : ℝ) ^ 2 * (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) ≤
     (5 / 3 : ℝ) * (q : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 5 := by
 have hs0 : 0 ≤ ∑ p ∈ belovLevelPrimes q j, (p : ℝ) := Finset.sum_nonneg (fun p _ => Nat.cast_nonneg p)
 have hv := mul_le_mul_of_nonneg_right (belovMultiplicity_square_le_log_scale q j hq) hs0
 have hs := mul_le_mul_of_nonneg_left (sum_belov_primes_mul_log q j hq)
   (Nat.cast_nonneg (j + 1) : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
 push_cast at hs hv ⊢
 nlinarith
end E

namespace E
noncomputable def belovProfileLevel (q N j : ℕ) : ℝ :=
 ∑ a : DyadicLevelIndex (belovLevelPrimes q) belovMultiplicity j,
   min 1 ((N : ℝ) * dyadicFrequency (belovLevelPrimes q) belovMultiplicity ⟨j, a⟩)
theorem summable_belovProfileAtoms (q N : ℕ) :
   Summable (fun a : DyadicSineIndex (belovLevelPrimes q) belovMultiplicity =>
     min 1 ((N : ℝ) * dyadicFrequency (belovLevelPrimes q) belovMultiplicity a)) := by
 have h := (belovProfileMajorant_summable q N).comp_injective
   (Sum.inr_injective (α := Unit) (β := DyadicSineIndex (belovLevelPrimes q) belovMultiplicity))
 change Summable (fun a : DyadicSineIndex (belovLevelPrimes q) belovMultiplicity =>
   min 1 ((N : ℝ) / (dyadicFrequency (belovLevelPrimes q) belovMultiplicity a)⁻¹)) at h
 simpa only [div_eq_mul_inv, inv_inv] using h
theorem belovProfileLevel_nonneg (q N j : ℕ) : 0 ≤ belovProfileLevel q N j := by
 apply Finset.sum_nonneg
 intro a _
 exact le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg N)
   (dyadicAtomFrequency_nonneg j a.1 a.2))
theorem summable_belovProfileLevels (q N : ℕ) : Summable (belovProfileLevel q N) := by
 have h := (summable_sigma_of_nonneg
   (f := fun a : DyadicSineIndex (belovLevelPrimes q) belovMultiplicity =>
     min 1 ((N : ℝ) * dyadicFrequency (belovLevelPrimes q) belovMultiplicity a))
   (fun a => le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg N)
     (dyadicAtomFrequency_nonneg a.1 a.2.1 a.2.2)))).mp (summable_belovProfileAtoms q N)
 change Summable (fun j => ∑ a : DyadicLevelIndex (belovLevelPrimes q) belovMultiplicity j,
   min 1 ((N : ℝ) * dyadicFrequency (belovLevelPrimes q) belovMultiplicity ⟨j, a⟩))
 simpa only [tsum_fintype] using h.2
theorem belovProfileMajorant_eq_levels (q N : ℕ) :
   belovProfileMajorant q N = min 1 (N : ℝ) + ∑' j, belovProfileLevel q N j := by
 have hl : Summable ((fun a : BelovFamilyIndex q =>
     min 1 ((N : ℝ) / belovDenominator q a)) ∘ Sum.inl) := Summable.of_finite
 have hr : Summable ((fun a : BelovFamilyIndex q =>
     min 1 ((N : ℝ) / belovDenominator q a)) ∘ Sum.inr) :=
   (belovProfileMajorant_summable q N).comp_injective Sum.inr_injective
 unfold belovProfileMajorant
 rw [Summable.tsum_sum hl hr]
 simp only [belovDenominator, belovFrequency, inv_one, div_one, tsum_fintype, Fintype.sum_unique]
 simp_rw [div_eq_mul_inv, inv_inv]
 rw [(summable_belovProfileAtoms q N).tsum_sigma]
 simp only [tsum_fintype, belovProfileLevel]
theorem belovProfileLevel_le_count (q N j : ℕ) (hq : 256 ≤ q) :
   belovProfileLevel q N j ≤ (5 / 2 : ℝ) * (q : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 4 := by
 have hb : belovProfileLevel q N j ≤
     ∑ a : DyadicLevelIndex (belovLevelPrimes q) belovMultiplicity j, (1 : ℝ) := by
   apply Finset.sum_le_sum
   intro a _
   exact min_le_left _ _
 have heq : (∑ a : DyadicLevelIndex (belovLevelPrimes q) belovMultiplicity j, (1 : ℝ)) =
     (belovMultiplicity j : ℝ) * (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) := by
   rw [Fintype.sum_sigma]
   simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
   rw [← Finset.sum_mul]
   rw [mul_comm]
   congr 1
   exact Finset.sum_finset_coe (fun p : ℕ => (p : ℝ)) (belovLevelPrimes q j)
 exact (hb.trans_eq heq).trans (belov_level_count_bound q j hq)
theorem belovProfileLevel_le_reciprocal (q N j : ℕ) (hq : 256 ≤ q) :
   belovProfileLevel q N j ≤
     (5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 5 / 2 ^ (j + 1) := by
 have hb : belovProfileLevel q N j ≤ (N : ℝ) *
     (∑ a : DyadicLevelIndex (belovLevelPrimes q) belovMultiplicity j,
       dyadicFrequency (belovLevelPrimes q) belovMultiplicity ⟨j, a⟩) := by
   rw [Finset.mul_sum]
   apply Finset.sum_le_sum
   intro a _
   exact min_le_right _ _
 rw [sum_dyadicFrequency_level (belovLevelPrimes q) belovMultiplicity j
   (fun p hp => (Finset.mem_Icc.mp (belovLevelPrimes_subset q j hp)).1)] at hb
 have heq : (∑ p ∈ belovLevelPrimes q j, (p : ℝ) * (belovMultiplicity j : ℝ) ^ 2 / 2 ^ (j + 1)) =
     (belovMultiplicity j : ℝ) ^ 2 * (∑ p ∈ belovLevelPrimes q j, (p : ℝ)) / 2 ^ (j + 1) := by
   rw [← Finset.sum_div, ← Finset.sum_mul]
   ring
 rw [heq] at hb
 have ht := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (belov_level_reciprocal_numerator_bound q j hq) (show (0 : ℝ) ≤ 2 ^ (j + 1) by positivity))
   (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
 exact hb.trans (by convert ht using 1; ring)
end E

namespace E
theorem hasSum_nat_pow_div_two (d : ℕ) :
   HasSum (fun n : ℕ => (n : ℝ) ^ d / 2 ^ n)
     (∑ j ∈ Finset.range (d + 1),
       (Nat.stirlingSecond d j : ℝ) * (j.factorial : ℝ) * (1 / 2 : ℝ) ^ j /
         (1 - (1 / 2 : ℝ)) ^ (j + 1)) := by
 have h := hasSum_pow_mul_geometric_of_norm_lt_one (𝕜 := ℝ) d (r := (1 / 2 : ℝ)) (by norm_num)
 convert h using 1
 funext n
 simp only [div_eq_mul_inv, one_mul, inv_pow]
theorem hasSum_shift_three_fifth_div_two :
   HasSum (fun n : ℕ => ((n : ℝ) + 3) ^ 5 / 2 ^ n) 8588 := by
 have h0 := hasSum_nat_pow_div_two 0
 have h1 := hasSum_nat_pow_div_two 1
 have h2 := hasSum_nat_pow_div_two 2
 have h3 := hasSum_nat_pow_div_two 3
 have h4 := hasSum_nat_pow_div_two 4
 have h5 := hasSum_nat_pow_div_two 5
 norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial] at h0 h1 h2 h3 h4 h5
 have h := ((((h5.add (h4.mul_left 15)).add (h3.mul_left 90)).add
   (h2.mul_left 270)).add (h1.mul_left 405)).add (h0.mul_left 243)
 convert h using 1
 · funext n
   ring
 · norm_num
theorem hasSum_nat_fifth_div_two :
   HasSum (fun n : ℕ => (n : ℝ) ^ 5 / 2 ^ n) 1082 := by
 have h := hasSum_nat_pow_div_two 5
 norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial] at h
 exact h
theorem tsum_succ_fifth_div_two :
   (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 5 / 2 ^ (n + 1)) = 1082 := by
 have h := hasSum_nat_fifth_div_two.summable.sum_add_tsum_nat_add 1
 rw [hasSum_nat_fifth_div_two.tsum_eq] at h
 simpa using h
theorem summable_shift_fifth_div_two (r : ℕ) :
   Summable (fun n : ℕ => ((r : ℝ) + n) ^ 5 / 2 ^ n) := by
 have hinj : Function.Injective (fun n : ℕ => r + n) := fun _ _ h => Nat.add_left_cancel h
 have h := (summable_nat_pow_div_two 5).comp_injective hinj
 have hm := h.mul_left ((2 : ℝ) ^ r)
 apply hm.congr
 intro n
 dsimp only [Function.comp_apply]
 rw [pow_add, Nat.cast_add]
 field_simp
theorem dyadic_fifth_shift_bound (r : ℕ) (hr : 3 ≤ r) :
   (∑' n : ℕ, (((r : ℝ) + n) ^ 5 / 2 ^ n)) ≤ 36 * (r : ℝ) ^ 5 := by
 have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
 let C : ℝ := (r : ℝ) ^ 5 / 3 ^ 5
 have hC : 0 ≤ C := by dsimp only [C]; positivity
 have hpoint : ∀ n : ℕ, ((r : ℝ) + n) ^ 5 / 2 ^ n ≤
     C * (((n : ℝ) + 3) ^ 5 / 2 ^ n) := by
   intro n
   have hbase : (r : ℝ) + n ≤ (r : ℝ) / 3 * ((n : ℝ) + 3) := by
     nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
   have hp := pow_le_pow_left₀ (show 0 ≤ (r : ℝ) + n by positivity) hbase 5
   have hd := div_le_div_of_nonneg_right hp (show 0 ≤ (2 : ℝ) ^ n by positivity)
   convert hd using 1
   dsimp only [C]
   ring
 have hs := hasSum_shift_three_fifth_div_two.summable.mul_left C
 have hrSum : Summable (fun n : ℕ => ((r : ℝ) + n) ^ 5 / 2 ^ n) := by
   apply hs.of_norm_bounded
   intro n
   rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
   exact hpoint n
 have hb := hrSum.tsum_le_tsum hpoint hs
 rw [tsum_mul_left, hasSum_shift_three_fifth_div_two.tsum_eq] at hb
 dsimp only [C] at hb
 nlinarith [pow_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) 5]
end E

namespace E
theorem belovProfileHead_bound (q N r : ℕ) (hq : 256 ≤ q) :
   (∑ j ∈ Finset.range (r - 1), belovProfileLevel q N j) ≤
     (5 / 2 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 := by
 have hpoint : ∀ j ∈ Finset.range (r - 1), belovProfileLevel q N j ≤
     (5 / 2 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 4 := by
   intro j hj
   have hjr : ((j + 1 : ℕ) : ℝ) ≤ r := by
     exact_mod_cast (show j + 1 ≤ r by have := Finset.mem_range.mp hj; omega)
   exact (belovProfileLevel_le_count q N j hq).trans
     (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjr 4) (by positivity))
 have hs := Finset.sum_le_sum hpoint
 simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
 have hrr : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
 have hm := mul_le_mul_of_nonneg_right hrr
   (show 0 ≤ (5 / 2 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 4 by positivity)
 nlinarith
theorem belovProfileTail_bound (q N r : ℕ) (hq : 256 ≤ q) (hr : 3 ≤ r) :
   (∑' n : ℕ, belovProfileLevel q N (n + (r - 1))) ≤
     ((5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) / 2 ^ r) * (36 * (r : ℝ) ^ 5) := by
 let A : ℝ := (5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) / 2 ^ r
 have hA : 0 ≤ A := by dsimp only [A]; positivity
 have hpoint : ∀ n : ℕ, belovProfileLevel q N (n + (r - 1)) ≤
     A * (((r : ℝ) + n) ^ 5 / 2 ^ n) := by
   intro n
   have hb := belovProfileLevel_le_reciprocal q N (n + (r - 1)) hq
   have heq : n + (r - 1) + 1 = n + r := by omega
   rw [heq] at hb
   convert hb using 1
   dsimp only [A]
   rw [pow_add]
   push_cast
   ring
 have hinj : Function.Injective (fun n : ℕ => n + (r - 1)) := by
   intro a b hab
   change a + (r - 1) = b + (r - 1) at hab
   omega
 have hs := (summable_belovProfileLevels q N).comp_injective hinj
 have hb := hs.tsum_le_tsum hpoint ((summable_shift_fifth_div_two r).mul_left A)
 rw [tsum_mul_left] at hb
 exact hb.trans (mul_le_mul_of_nonneg_left (dyadic_fifth_shift_bound r hr) hA)
theorem belovProfile_split_bound (q N r : ℕ) (hq : 256 ≤ q) (hr : 3 ≤ r) :
   belovProfileMajorant q N ≤ 1 + (5 / 2 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 +
     ((5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) / 2 ^ r) * (36 * (r : ℝ) ^ 5) := by
 rw [belovProfileMajorant_eq_levels,
   ← (summable_belovProfileLevels q N).sum_add_tsum_nat_add (r - 1)]
 have hhead := belovProfileHead_bound q N r hq
 have htail := belovProfileTail_bound q N r hq hr
 have hbase : min (1 : ℝ) (N : ℝ) ≤ 1 := min_le_left _ _
 linarith
theorem belovProfile_linear_bound (q N : ℕ) (hq : 256 ≤ q) :
   belovProfileMajorant q N ≤ 1 + (5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) * 1082 := by
 let A : ℝ := (5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ)
 have hpoint : ∀ j : ℕ, belovProfileLevel q N j ≤
     A * (((j + 1 : ℕ) : ℝ) ^ 5 / 2 ^ (j + 1)) := by
   intro j
   convert belovProfileLevel_le_reciprocal q N j hq using 1
   dsimp only [A]
   ring
 have hinj : Function.Injective (fun j : ℕ => j + 1) := by
   intro a b hab
   change a + 1 = b + 1 at hab
   omega
 have hs := ((summable_nat_pow_div_two 5).comp_injective hinj).mul_left A
 have hb := (summable_belovProfileLevels q N).tsum_le_tsum hpoint hs
 rw [tsum_mul_left, tsum_succ_fifth_div_two] at hb
 rw [belovProfileMajorant_eq_levels]
 have hbase : min (1 : ℝ) (N : ℝ) ≤ 1 := min_le_left _ _
 dsimp only [A] at hb
 linarith
end E

namespace E
noncomputable def initialCosineSum (n : ℕ) (θ : ℝ) : ℝ :=
 ∑ i ∈ Finset.range n, Real.cos (θ * (i : ℝ) + θ)
theorem initialCosineSum_identity (n : ℕ) (θ : ℝ) :
   2 * Real.sin (θ / 2) * initialCosineSum n θ =
     Real.sin (((n : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
 have h := Real.sin_mul_sum_cos n θ θ
 change Real.sin (θ / 2) * initialCosineSum n θ = _ at h
 rw [Real.sin_sub_sin]
 have h₁ : (((n : ℝ) + 1 / 2) * θ - θ / 2) / 2 = (n : ℝ) * θ / 2 := by ring
 have h₂ : (((n : ℝ) + 1 / 2) * θ + θ / 2) / 2 = ((n : ℝ) - 1) * θ / 2 + θ := by ring
 rw [h₁, h₂]
 nlinarith [h]
theorem sine_le_truncatedCosine (t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
   Real.sin (t * θ) ≤
     2 * Real.sin (θ / 2) * initialCosineSum ⌊t⌋₊ θ + θ * min 1 t := by
 by_cases ht1 : t < 1
 · rw [Nat.floor_eq_zero.mpr ht1, initialCosineSum]
   simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, min_eq_right ht1.le]
   simpa only [mul_comm] using Real.sin_le (mul_nonneg ht hθ)
 · have hfloor := Nat.floor_le ht
   have hnext := Nat.lt_floor_add_one t
   have hround : |t * θ - ((⌊t⌋₊ : ℝ) + 1 / 2) * θ| ≤ θ / 2 := by
     apply abs_le.mpr
     constructor
     · nlinarith [mul_nonneg (sub_nonneg.mpr hfloor) hθ]
     · nlinarith [mul_nonneg (show 0 ≤ (⌊t⌋₊ : ℝ) + 1 - t by linarith) hθ]
   have hlip := (Real.abs_sin_sub_sin_le (t * θ) (((⌊t⌋₊ : ℝ) + 1 / 2) * θ)).trans hround
   have hone := (le_abs_self (Real.sin (t * θ) -
     Real.sin (((⌊t⌋₊ : ℝ) + 1 / 2) * θ))).trans hlip
   have hsmall := Real.sin_le (show 0 ≤ θ / 2 by linarith)
   have hid := initialCosineSum_identity ⌊t⌋₊ θ
   rw [min_eq_left (le_of_not_gt ht1)]
   nlinarith
theorem theta_le_four_sin_half {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
   θ ≤ 4 * Real.sin (θ / 2) := by
 have hj := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
 have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
 rw [heq] at hj
 have ht : θ ≤ Real.pi * Real.sin (θ / 2) := by
   have hh := (div_le_iff₀ Real.pi_pos).mp hj
   nlinarith
 have hs : 0 ≤ Real.sin (θ / 2) :=
   Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
 nlinarith [Real.pi_lt_four, mul_nonneg (show 0 ≤ 4 - Real.pi by linarith [Real.pi_lt_four]) hs]
end E

namespace E
theorem initialCosineSum_floor_eq (m : ℕ) (t θ : ℝ) (ht : 0 ≤ t) (htm : t ≤ m) :
   initialCosineSum ⌊t⌋₊ θ = ∑ i ∈ Finset.range m,
     if ((i + 1 : ℕ) : ℝ) ≤ t then Real.cos (θ * (i : ℝ) + θ) else 0 := by
 classical
 have hm := Nat.floor_le_of_le htm
 have heq : (Finset.range m).filter (fun i => ((i + 1 : ℕ) : ℝ) ≤ t) =
     Finset.range ⌊t⌋₊ := by
   ext i
   simp only [Finset.mem_filter, Finset.mem_range]
   constructor
   · intro hi
     have h := (Nat.le_floor_iff ht).mpr hi.2
     omega
   · intro hi
     exact ⟨lt_of_lt_of_le hi hm, (Nat.le_floor_iff ht).mp (by omega)⟩
 rw [initialCosineSum, ← heq, Finset.sum_filter]
noncomputable def belovFloorCosine (q m : ℕ) (θ : ℝ) (a : BelovFamilyIndex q) : ℝ :=
 initialCosineSum ⌊(m : ℝ) / belovDenominator q a⌋₊ θ
theorem belovFloorCosine_zero_outside (q m : ℕ) (θ : ℝ) (a : BelovFamilyIndex q)
   (ha : a ∉ belovCutoff q m) : belovFloorCosine q m θ a = 0 := by
 have hlt : (m : ℝ) < belovDenominator q a := by
   exact lt_of_not_ge (fun h => ha ((mem_belovCutoff q m a).mpr h))
 have ht : (m : ℝ) / belovDenominator q a < 1 :=
   (div_lt_one (belovDenominator_pos q a)).mpr hlt
 simp [belovFloorCosine, Nat.floor_eq_zero.mpr ht, initialCosineSum]
theorem summable_belovFloorCosine (q m : ℕ) (θ : ℝ) : Summable (belovFloorCosine q m θ) := by
 apply summable_of_ne_finset_zero (s := belovCutoff q m)
 exact belovFloorCosine_zero_outside q m θ
theorem belovFloorCosine_eq_sum (q m : ℕ) (θ : ℝ) (a : BelovFamilyIndex q) :
   belovFloorCosine q m θ a = ∑ i ∈ Finset.range m,
     if a ∈ belovCutoff q ((m : ℝ) / ((i + 1 : ℕ) : ℝ))
       then Real.cos (θ * (i : ℝ) + θ) else 0 := by
 classical
 unfold belovFloorCosine
 rw [initialCosineSum_floor_eq m _ θ
   (div_nonneg (Nat.cast_nonneg m) (belovDenominator_pos q a).le)
   (div_le_self (Nat.cast_nonneg m) (one_le_belovDenominator q a))]
 apply Finset.sum_congr rfl
 intro i _
 have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
 have hcond : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) / belovDenominator q a ↔
     a ∈ belovCutoff q ((m : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
   rw [mem_belovCutoff, le_div_iff₀ (belovDenominator_pos q a), le_div_iff₀ hi]
   rw [mul_comm]
 simp only [hcond]
theorem tsum_belovFloorCosine (q m : ℕ) (θ : ℝ) :
   (∑' a, belovFloorCosine q m θ a) = ∑ i ∈ Finset.range m,
     (belovCountingProfile q ((m : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) *
       Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
 classical
 rw [tsum_eq_sum (s := belovCutoff q m) (belovFloorCosine_zero_outside q m θ)]
 simp_rw [belovFloorCosine_eq_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 let s := belovCutoff q ((m : ℝ) / ((i + 1 : ℕ) : ℝ))
 have hsub : s ⊆ belovCutoff q m := by
   intro a ha
   apply (mem_belovCutoff q m a).mpr
   have hm : (m : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ m :=
     div_le_self (Nat.cast_nonneg m) (by exact_mod_cast (show 1 ≤ i + 1 by omega))
   exact ((mem_belovCutoff q _ a).mp ha).trans hm
 calc
   _ = ∑ a ∈ s, if a ∈ s then Real.cos (θ * (i : ℝ) + θ) else 0 := by
     symm
     apply Finset.sum_subset hsub
     intro a _ ha
     exact ite_eq_right ha
   _ = (s.card : ℝ) * Real.cos (θ * (i : ℝ) + θ) := by simp
   _ = _ := by
     change _ = (s.card : ℝ) * _
     congr 2
     push_cast
     ring
end E

namespace E
theorem belov_scaled_sine_identity (q m : ℕ) (θ : ℝ) (a : BelovFamilyIndex q) :
   Real.sin (((m : ℝ) / belovDenominator q a) * θ) =
     Real.sin (Real.pi * ((m : ℝ) * θ / Real.pi) / belovDenominator q a) := by
 congr 1
 field_simp [Real.pi_ne_zero]
theorem profile_cosine_nonneg_of_sine_nonneg (q m : ℕ) (θ : ℝ)
   (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi)
   (hsine : 0 ≤ ∑' a : BelovFamilyIndex q,
     Real.sin (((m : ℝ) / belovDenominator q a) * θ)) :
   0 ≤ 2 * belovProfileMajorant q m + ∑ i ∈ Finset.range m,
     (belovCountingProfile q ((m : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) *
       Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
 by_cases hθpos : 0 < θ
 · have hsin : Summable (fun a : BelovFamilyIndex q =>
       Real.sin (((m : ℝ) / belovDenominator q a) * θ)) := by
     simpa only [belov_scaled_sine_identity] using
       summable_belovSineFamily q ((m : ℝ) * θ / Real.pi)
   have hcos := (summable_belovFloorCosine q m θ).mul_left (2 * Real.sin (θ / 2))
   have hmaj := (belovProfileMajorant_summable q m).mul_left θ
   have hbound := hsin.tsum_le_tsum (fun a =>
     sine_le_truncatedCosine ((m : ℝ) / belovDenominator q a) θ
       (div_nonneg (Nat.cast_nonneg m) (belovDenominator_pos q a).le) hθ) (hcos.add hmaj)
   have heq : (∑' a, (2 * Real.sin (θ / 2) * belovFloorCosine q m θ a +
       θ * min 1 ((m : ℝ) / belovDenominator q a))) =
       2 * Real.sin (θ / 2) * (∑' a, belovFloorCosine q m θ a) +
         θ * belovProfileMajorant q m := by
     rw [hcos.tsum_add hmaj, tsum_mul_left, tsum_mul_left]
     rfl
   change _ ≤ ∑' a, (2 * Real.sin (θ / 2) * belovFloorCosine q m θ a +
     θ * min 1 ((m : ℝ) / belovDenominator q a)) at hbound
   rw [heq, tsum_belovFloorCosine] at hbound
   have hscale := mul_le_mul_of_nonneg_right (theta_le_four_sin_half hθ hπ)
     (belovProfileMajorant_nonneg q m)
   have hspos : 0 < Real.sin (θ / 2) :=
     Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
   nlinarith
 · have hz : θ = 0 := by linarith
   subst θ
   simp only [mul_zero, Real.cos_zero, mul_one]
   exact add_nonneg (mul_nonneg (by norm_num) (belovProfileMajorant_nonneg q m))
     (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cosine_nonneg_of_half_period (n : ℕ) (w : ℕ → ℝ) (a : ℝ)
   (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
     0 ≤ a + ∑ i ∈ Finset.range n, w i * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) :
   ∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range n, w i * Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
 let f : ℝ → ℝ := fun θ => a + ∑ i ∈ Finset.range n, w i * Real.cos (((i + 1 : ℕ) : ℝ) * θ)
 have hp : Function.Periodic f (2 * Real.pi) := by
   intro θ
   dsimp only [f]
   congr 1
   apply Finset.sum_congr rfl
   intro i _
   congr 1
   rw [mul_add, Real.cos_add_nat_mul_two_pi]
 have he : ∀ θ, f (-θ) = f θ := by
   intro θ
   dsimp only [f]
   simp only [mul_neg, Real.cos_neg]
 intro θ
 obtain ⟨y, hy, hf⟩ := hp.exists_mem_Ico (by positivity : (0 : ℝ) < 2 * Real.pi) θ (-Real.pi)
 have habs : |y| ≤ Real.pi := by
   apply abs_le.mpr
   constructor
   · exact hy.1
   · linarith [hy.2]
 have hval := h |y| (abs_nonneg y) habs
 have heq : f |y| = f y := by
   rcases le_total 0 y with hy0 | hy0
   · rw [abs_of_nonneg hy0]
   · rw [abs_of_nonpos hy0, he]
 change 0 ≤ f θ
 rw [hf, ← heq]
 exact hval
end E

namespace E
open Finset
def weightMass (N : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range N, a i
def weightLayer (N : ℕ) (a : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
 (range N).filter fun i => r < a i
def layerHeight (N : ℕ) (a : ℕ → ℕ) (r : ℕ) : ℕ := (weightLayer N a r).card
theorem weight_le_mass {N : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i < N) :
   a i ≤ weightMass N a :=
 single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
theorem initial_finset_eq_range_card (S : Finset ℕ)
   (hS : ∀ i ∈ S, ∀ j ≤ i, j ∈ S) : S = range S.card := by
 apply eq_of_subset_of_card_le
 · intro i hi
   apply mem_range.mpr
   have hsub : range (i + 1) ⊆ S := by
     intro j hj
     exact hS i hi j (by have := mem_range.mp hj; omega)
   have hcard := card_le_card hsub
   rw [card_range] at hcard
   omega
 · simp
theorem weightLayer_eq_range {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) (r : ℕ) :
   weightLayer N a r = range (layerHeight N a r) := by
 apply initial_finset_eq_range_card
 intro i hi j hji
 obtain ⟨hiN, hra⟩ := mem_filter.mp hi
 have hiN' := mem_range.mp hiN
 have hjN : j < N := hji.trans_lt hiN'
 exact mem_filter.mpr ⟨mem_range.mpr hjN, hra.trans_le (ha hjN hiN' hji)⟩
theorem layerHeight_le {N : ℕ} {a : ℕ → ℕ} (r : ℕ) : layerHeight N a r ≤ N := by
 exact (card_filter_le _ _).trans (by simp)
theorem layer_index_count {N : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i < N) :
   ((range (weightMass N a)).filter fun r => r < a i).card = a i := by
 have heq : (range (weightMass N a)).filter (fun r => r < a i) = range (a i) := by
   ext r
   simp only [mem_filter, mem_range]
   constructor
   · exact And.right
   · intro hr
     exact ⟨hr.trans_le (weight_le_mass a hi), hr⟩
 rw [heq, card_range]
theorem layer_weighted_sum (N : ℕ) (a f : ℕ → ℕ) :
   (∑ r ∈ range (weightMass N a), ∑ i ∈ weightLayer N a r, f i) =
     ∑ i ∈ range N, a i * f i := by
 simp only [weightLayer, sum_filter]
 rw [sum_comm]
 apply sum_congr rfl
 intro i hi
 rw [← sum_filter, sum_const, layer_index_count a (mem_range.mp hi), nsmul_eq_mul]
 simp only [Nat.cast_id]
theorem sum_layerHeight (N : ℕ) (a : ℕ → ℕ) :
   (∑ r ∈ range (weightMass N a), layerHeight N a r) = weightMass N a := by
 have h := layer_weighted_sum N a (fun _ => 1)
 simpa only [sum_const, one_mul, mul_one, nsmul_eq_mul, Nat.cast_id,
   layerHeight, weightMass] using h
theorem layer_weighted_product {R : Type*} [CommMonoid R]
   (N : ℕ) (a : ℕ → ℕ) (f : ℕ → R) :
   (∏ r ∈ range (weightMass N a), ∏ i ∈ weightLayer N a r, f i) =
     ∏ i ∈ range N, f i ^ a i := by
 simp only [weightLayer, prod_filter]
 rw [prod_comm]
 apply prod_congr rfl
 intro i hi
 rw [← prod_filter, prod_const, layer_index_count a (mem_range.mp hi)]
def normalizedMoment (N : ℕ) (a : ℕ → ℕ) : ℕ :=
 ∏ i ∈ range N, (i + 1) ^ a i
theorem normalizedMoment_eq_layer_factorials {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) :
   normalizedMoment N a = ∏ r ∈ range (weightMass N a), (layerHeight N a r).factorial := by
 rw [normalizedMoment, ← layer_weighted_product N a (fun i : ℕ => i + 1)]
 apply prod_congr rfl
 intro r _
 rw [weightLayer_eq_range ha, prod_range_add_one_eq_factorial]
theorem normalizedMoment_dvd_factorial {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) :
   normalizedMoment N a ∣ (weightMass N a).factorial := by
 rw [normalizedMoment_eq_layer_factorials ha]
 have h := Nat.prod_factorial_dvd_factorial_sum (range (weightMass N a)) (layerHeight N a)
 simpa only [sum_layerHeight] using h
theorem normalizedMoment_pos (N : ℕ) (a : ℕ → ℕ) : 0 < normalizedMoment N a := by
 apply prod_pos
 intro i _
 exact pow_pos (Nat.succ_pos i) _
def rootSlots (N : ℕ) (a : ℕ → ℕ) (v : ℕ) : ℕ :=
 ∑ i ∈ range N, if v ∣ i + 1 then a i else 0
theorem rootSlots_eq_layer_quotients {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) (v : ℕ) :
   rootSlots N a v = ∑ r ∈ range (weightMass N a), layerHeight N a r / v := by
 have h := layer_weighted_sum N a (fun i => if v ∣ i + 1 then 1 else 0)
 have hright : (∑ i ∈ range N, a i * if v ∣ i + 1 then 1 else 0) = rootSlots N a v := by
   apply sum_congr rfl
   intro i _
   split_ifs <;> simp
 rw [hright] at h
 rw [← h]
 apply sum_congr rfl
 intro r _
 rw [weightLayer_eq_range ha, ← card_filter, Nat.card_multiples]
theorem rootSlots_mul_le_mass {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) (v : ℕ) :
   v * rootSlots N a v ≤ weightMass N a := by
 calc
   v * rootSlots N a v =
       ∑ r ∈ range (weightMass N a), v * (layerHeight N a r / v) := by
     rw [rootSlots_eq_layer_quotients ha, mul_sum]
   _ ≤ ∑ r ∈ range (weightMass N a), layerHeight N a r := by
     apply sum_le_sum
     intro r _
     simpa only [Nat.mul_comm] using Nat.div_mul_le_self (layerHeight N a r) v
   _ = weightMass N a := sum_layerHeight N a
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def augmentFirstWeight (w : ℕ → ℕ) (r i : ℕ) : ℕ := w i + if i = 0 then r else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem augmentFirstWeight_antitone {N : ℕ} {w : ℕ → ℕ}
   (hw : AntitoneOn w (Set.Iio N)) (r : ℕ) :
   AntitoneOn (augmentFirstWeight w r) (Set.Iio N) := by
 intro i hi j hj hij
 have h := hw hi hj hij
 dsimp only [augmentFirstWeight]
 split_ifs <;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem augmentFirstWeight_mass (N : ℕ) (hN : 0 < N) (w : ℕ → ℕ) (r : ℕ) :
   weightMass N (augmentFirstWeight w r) = weightMass N w + r := by
 classical
 simp [weightMass, augmentFirstWeight, Finset.sum_add_distrib, hN]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem augmentFirstWeight_evaluation (N : ℕ) (hN : 0 < N) (w : ℕ → ℕ) (r : ℕ) (g : ℕ → ℝ) :
   (∑ i ∈ Finset.range N, (augmentFirstWeight w r i : ℝ) * g i) =
     (∑ i ∈ Finset.range N, (w i : ℝ) * g i) + (r : ℝ) * g 0 := by
 classical
 simp [augmentFirstWeight, Nat.cast_add, add_mul, Finset.sum_add_distrib, hN]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem augmentFirstWeight_cosine_nonneg (N : ℕ) (hN : 0 < N) (w : ℕ → ℕ) (a : ℝ)
   (hw : ∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range N,
     (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) (r : ℕ) :
   ∀ θ : ℝ, 0 ≤ (a + r) + ∑ i ∈ Finset.range N,
     (augmentFirstWeight w r i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
 intro θ
 rw [augmentFirstWeight_evaluation N hN w r]
 simp only [Nat.zero_add, Nat.cast_one, one_mul]
 have hb := hw θ
 have hc := Real.neg_one_le_cos θ
 have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
 nlinarith
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem interpolate_cosine_mass (N : ℕ) (hN : 0 < N) (w : ℕ → ℕ → ℕ) (a : ℕ → ℝ)
   (C : ℕ) (A : ℝ)
   (hzero : weightMass N (w 0) = 0)
   (hgrowth : ∀ m ≤ N, m ≤ weightMass N (w m))
   (hstep : ∀ m < N, weightMass N (w (m + 1)) ≤ weightMass N (w m) + C)
   (hmono : ∀ m ≤ N, AntitoneOn (w m) (Set.Iio N))
   (hpositive : ∀ m ≤ N, ∀ θ : ℝ, 0 ≤ a m + ∑ i ∈ Finset.range N,
     (w m i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ))
   (hcost : ∀ m ≤ N, a m ≤ A) :
   ∃ v : ℕ → ℕ, ∃ b : ℝ,
     AntitoneOn v (Set.Iio N) ∧ weightMass N v = N ∧
     (∀ θ : ℝ, 0 ≤ b + ∑ i ∈ Finset.range N,
       (v i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧ b ≤ A + C := by
 classical
 let S := (Finset.range (N + 1)).filter (fun m => weightMass N (w m) ≤ N)
 have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by rw [hzero]; omega⟩⟩
 let m := S.max' hS
 have hmS : m ∈ S := Finset.max'_mem S hS
 have hmN : m ≤ N := by
   have hm := (Finset.mem_filter.mp hmS).1
   have hh := Finset.mem_range.mp hm
   omega
 have hmass : weightMass N (w m) ≤ N := (Finset.mem_filter.mp hmS).2
 let r := N - weightMass N (w m)
 have hr : r ≤ C := by
   by_cases heq : m = N
   · have hg := hgrowth m hmN
     dsimp only [r]
     omega
   · have hm : m < N := by omega
     have hnext : N < weightMass N (w (m + 1)) := by
       by_contra hh
       have hmem : m + 1 ∈ S := Finset.mem_filter.mpr
         ⟨Finset.mem_range.mpr (by omega), by omega⟩
       have hle := Finset.le_max' S (m + 1) hmem
       change m + 1 ≤ m at hle
       omega
     have hs := hstep m hm
     dsimp only [r]
     omega
 refine ⟨augmentFirstWeight (w m) r, a m + r,
   augmentFirstWeight_antitone (hmono m hmN) r, ?_,
   augmentFirstWeight_cosine_nonneg N hN (w m) (a m) (hpositive m hmN) r, ?_⟩
 · rw [augmentFirstWeight_mass N hN]
   exact Nat.add_sub_of_le hmass
 · have ha := hcost m hmN
   have hrR : (r : ℝ) ≤ C := by exact_mod_cast hr
   linarith
end E

namespace E
theorem weightMass_extend_of_support (w : ℕ → ℕ) (m N : ℕ) (hmN : m ≤ N)
   (hsupport : ∀ i, m ≤ i → w i = 0) : weightMass N w = weightMass m w := by
 unfold weightMass
 apply Eq.symm
 apply Finset.sum_subset (Finset.range_mono hmN)
 intro i _hi hnot
 have him : m ≤ i := by
   have hh : ¬ i < m := by simpa using hnot
   omega
 exact hsupport i him
theorem weightedSum_extend_of_support (w : ℕ → ℕ) (m N : ℕ) (hmN : m ≤ N)
   (hsupport : ∀ i, m ≤ i → w i = 0) (g : ℕ → ℝ) :
   (∑ i ∈ Finset.range N, (w i : ℝ) * g i) = ∑ i ∈ Finset.range m, (w i : ℝ) * g i := by
 apply Eq.symm
 apply Finset.sum_subset (Finset.range_mono hmN)
 intro i _hi hnot
 have him : m ≤ i := by
   have hh : ¬ i < m := by simpa using hnot
   omega
 have hz := hsupport i him
 simp only [hz, Nat.cast_zero, zero_mul]
theorem interlaced_weightMass_step (w : ℕ → ℕ → ℕ) (m : ℕ)
   (hinterlace : ∀ i < m, w (m + 1) (i + 1) ≤ w m i) :
   weightMass (m + 1) (w (m + 1)) ≤ w (m + 1) 0 + weightMass m (w m) := by
 unfold weightMass
 rw [Finset.sum_range_succ']
 have hs := Finset.sum_le_sum (fun i hi => hinterlace i (Finset.mem_range.mp hi))
 omega
theorem weightMass_ge_length (w : ℕ → ℕ) (m : ℕ) (hpos : ∀ i < m, 1 ≤ w i) :
   m ≤ weightMass m w := by
 calc
   m = ∑ _i ∈ Finset.range m, (1 : ℕ) := by simp
   _ ≤ _ := Finset.sum_le_sum (fun i hi => hpos i (Finset.mem_range.mp hi))
theorem exact_cosine_mass_of_interlacing (N : ℕ) (hN : 0 < N)
   (w : ℕ → ℕ → ℕ) (a : ℕ → ℝ) (C : ℕ) (A : ℝ)
   (hsupport : ∀ m ≤ N, ∀ i, m ≤ i → w m i = 0)
   (hpos : ∀ m ≤ N, ∀ i < m, 1 ≤ w m i)
   (hmono : ∀ m ≤ N, Antitone (w m))
   (hinterlace : ∀ m < N, ∀ i < m, w (m + 1) (i + 1) ≤ w m i)
   (hhead : ∀ m ≤ N, w m 0 ≤ C)
   (hpositive : ∀ m ≤ N, ∀ θ : ℝ, 0 ≤ a m + ∑ i ∈ Finset.range m,
     (w m i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ))
   (hcost : ∀ m ≤ N, a m ≤ A) :
   ∃ v : ℕ → ℕ, ∃ b : ℝ,
     AntitoneOn v (Set.Iio N) ∧ weightMass N v = N ∧
     (∀ θ : ℝ, 0 ≤ b + ∑ i ∈ Finset.range N,
       (v i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧ b ≤ A + C := by
 apply interpolate_cosine_mass N hN w a C A
 · rw [weightMass_extend_of_support (w 0) 0 N (by omega) (hsupport 0 (by omega))]
   simp [weightMass]
 · intro m hmN
   rw [weightMass_extend_of_support (w m) m N hmN (hsupport m hmN)]
   exact weightMass_ge_length (w m) m (hpos m hmN)
 · intro m hmN
   rw [weightMass_extend_of_support (w (m + 1)) (m + 1) N (by omega)
     (hsupport (m + 1) (by omega)),
     weightMass_extend_of_support (w m) m N (by omega) (hsupport m (by omega))]
   have hs := interlaced_weightMass_step w m (hinterlace m hmN)
   have hc := hhead (m + 1) (by omega)
   omega
 · intro m hmN
   exact (hmono m hmN).antitoneOn (Set.Iio N)
 · intro m hmN θ
   rw [weightedSum_extend_of_support (w m) m N hmN (hsupport m hmN)]
   exact hpositive m hmN θ
 · exact hcost
end E

namespace E
noncomputable def countingProfileWeight (φ : ℝ → ℕ) (m i : ℕ) : ℕ := φ ((m : ℝ) / (i + 1 : ℕ))
theorem countingProfileWeight_antitone (φ : ℝ → ℕ) (hφ : Monotone φ) (m : ℕ) :
   Antitone (countingProfileWeight φ m) := by
 intro i j hij
 apply hφ
 apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
 have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
 have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
 push_cast
 nlinarith
theorem countingProfileWeight_support (φ : ℝ → ℕ)
   (hzero : ∀ x : ℝ, x < 1 → φ x = 0) (m i : ℕ) (hmi : m ≤ i) :
   countingProfileWeight φ m i = 0 := by
 apply hzero
 apply (div_lt_one (by positivity : (0 : ℝ) < (i + 1 : ℕ))).mpr
 exact_mod_cast (show m < i + 1 by omega)
theorem countingProfileWeight_pos (φ : ℝ → ℕ) (hφ : Monotone φ)
   (hone : 1 ≤ φ 1) (m i : ℕ) (him : i < m) : 1 ≤ countingProfileWeight φ m i := by
 apply hone.trans
 apply hφ
 apply (one_le_div (by positivity : (0 : ℝ) < (i + 1 : ℕ))).mpr
 exact_mod_cast (show i + 1 ≤ m by omega)
theorem countingProfileWeight_interlace (φ : ℝ → ℕ) (hφ : Monotone φ)
   (m i : ℕ) (him : i < m) :
   countingProfileWeight φ (m + 1) (i + 1) ≤ countingProfileWeight φ m i := by
 apply hφ
 apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
 have himR : (i : ℝ) + 1 ≤ m := by exact_mod_cast (show i + 1 ≤ m by omega)
 push_cast
 nlinarith
theorem exact_mass_from_counting_profile (N : ℕ) (hN : 0 < N)
   (φ : ℝ → ℕ) (hφ : Monotone φ)
   (hzero : ∀ x : ℝ, x < 1 → φ x = 0) (hone : 1 ≤ φ 1)
   (a : ℕ → ℝ) (A : ℝ)
   (hpositive : ∀ m ≤ N, ∀ θ : ℝ, 0 ≤ a m + ∑ i ∈ Finset.range m,
     (countingProfileWeight φ m i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ))
   (hcost : ∀ m ≤ N, a m ≤ A) :
   ∃ v : ℕ → ℕ, ∃ b : ℝ,
     AntitoneOn v (Set.Iio N) ∧ weightMass N v = N ∧
     (∀ θ : ℝ, 0 ≤ b + ∑ i ∈ Finset.range N,
       (v i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧ b ≤ A + φ (N : ℝ) := by
 apply exact_cosine_mass_of_interlacing N hN (countingProfileWeight φ) a (φ (N : ℝ)) A
 · intro m _ i him
   exact countingProfileWeight_support φ hzero m i him
 · intro m _ i him
   exact countingProfileWeight_pos φ hφ hone m i him
 · intro m _
   exact countingProfileWeight_antitone φ hφ m
 · intro m _ i him
   exact countingProfileWeight_interlace φ hφ m i him
 · intro m hmN
   simp only [countingProfileWeight, Nat.zero_add, Nat.cast_one, div_one]
   exact hφ (by exact_mod_cast hmN)
 · exact hpositive
 · exact hcost
end E

namespace E
def subsetSums (A : Set ℕ) : Set ℕ :=
 {n | ∃ B : Finset ℕ, (↑B : Set ℕ) ⊆ A ∧ n = ∑ b ∈ B, b}
def kthPowers (k : ℕ) : Set ℕ :=
 {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}
def thresholds (A : Set ℕ) : Set ℕ :=
 {m | ∀ n : ℕ, m ≤ n → n ∈ subsetSums A}
def IntendedStatement : Prop :=
 {k : ℕ | 0 < k ∧ ∃ a b : ℕ,
   IsLeast (thresholds (kthPowers k)) a ∧
   IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Infinite
theorem thresholds_upward {A : Set ℕ} {a b : ℕ}
   (ha : a ∈ thresholds A) (hab : a ≤ b) : b ∈ thresholds A := by
 intro n hn
 exact ha n (hab.trans hn)
theorem threshold_le_of_isLeast {A : Set ℕ} {a b : ℕ}
   (ha : IsLeast (thresholds A) a) (hb : b ∈ thresholds A) : a ≤ b :=
 ha.2 hb
theorem least_threshold_unique {A : Set ℕ} {a b : ℕ}
   (ha : IsLeast (thresholds A) a) (hb : IsLeast (thresholds A) b) : a = b :=
 le_antisymm (ha.2 hb.1) (hb.2 ha.1)
theorem isLeast_thresholds_one : IsLeast (thresholds (kthPowers 1)) 0 := by
 refine ⟨?_, fun m _ => Nat.zero_le m⟩
 intro n _
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · exact ⟨∅, by simp, by simp⟩
 · refine ⟨{n}, ?_, by simp⟩
   intro x hx
   have hxn : x = n := by simpa using hx
   exact ⟨n, hn, by simp [hxn]⟩
theorem eventually_monotone_of_finite_drops (T : ℕ → ℕ)
   (hfin : {k : ℕ | T (k + 1) < T k}.Finite) :
   ∃ B : ℕ, MonotoneOn T (Set.Ici B) := by
 classical
 obtain ⟨B, hB⟩ := hfin.bddAbove
 refine ⟨B + 1, monotoneOn_nat_Ici_of_le_succ ?_⟩
 intro n hn
 by_contra h
 have hd : n ∈ {k : ℕ | T (k + 1) < T k} := Nat.lt_of_not_ge h
 have : n ≤ B := hB hd
 omega
theorem infinite_drops_of_late_inversions (T : ℕ → ℕ)
   (hinv : ∀ B : ℕ, ∃ j k : ℕ, B ≤ j ∧ j ≤ k ∧ T k < T j) :
   {k : ℕ | T (k + 1) < T k}.Infinite := by
 intro hfin
 obtain ⟨B, hB⟩ := eventually_monotone_of_finite_drops T hfin
 obtain ⟨j, k, hBj, hjk, hlt⟩ := hinv B
 have hle : T j ≤ T k := hB hBj (hBj.trans hjk) hjk
 omega
theorem infinite_positive_drops_of_late_inversions (T : ℕ → ℕ)
   (hinv : ∀ B : ℕ, ∃ j k : ℕ, B ≤ j ∧ j ≤ k ∧ T k < T j) :
   {k : ℕ | 0 < k ∧ T (k + 1) < T k}.Infinite := by
 have h := infinite_drops_of_late_inversions T hinv
 have hdiff := h.sdiff (Set.finite_singleton 0)
 apply hdiff.mono
 intro k hk
 exact ⟨Nat.pos_of_ne_zero (by simpa using hk.2), hk.1⟩
theorem intended_of_thresholds_and_late_inversions (T : ℕ → ℕ)
   (hthreshold : ∀ k : ℕ, 0 < k → IsLeast (thresholds (kthPowers k)) (T k))
   (hinv : ∀ B : ℕ, ∃ j k : ℕ, B ≤ j ∧ j ≤ k ∧ T k < T j) :
   IntendedStatement := by
 apply (infinite_positive_drops_of_late_inversions T hinv).mono
 intro k hk
 exact ⟨hk.1, T k, T (k + 1), hthreshold k hk.1,
   hthreshold (k + 1) (Nat.succ_pos k), hk.2⟩
end E

namespace E
def represented (k m : ℕ) : Prop :=
 ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ ∑ b ∈ B, b ^ k = m
theorem represented_iff_mem_subsetSums {k m : ℕ} (hk : 0 < k) :
   represented k m ↔ m ∈ subsetSums (kthPowers k) := by
 classical
 constructor
 · rintro ⟨B, hpos, hsum⟩
   refine ⟨B.image (fun b => b ^ k), ?_, ?_⟩
   · intro x hx
     obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
     exact ⟨b, hpos b hb, rfl⟩
   · rw [Finset.sum_image]
     · exact hsum.symm
     · intro a _ b _ hab
       exact Nat.pow_left_injective (Nat.ne_of_gt hk) hab
 · rintro ⟨B, hB, hsum⟩
   let root : ℕ → ℕ := fun x =>
     if hx : x ∈ B then Classical.choose (hB hx) else 0
   have hroot : ∀ x (hx : x ∈ B), 0 < root x ∧ (root x) ^ k = x := by
     intro x hx
     dsimp [root]
     rw [dite_eq_left hx]
     exact Classical.choose_spec (hB hx)
   have hinj : ∀ x ∈ B, ∀ y ∈ B, root x = root y → x = y := by
     intro x hx y hy hxy
     calc
       x = (root x) ^ k := (hroot x hx).2.symm
       _ = (root y) ^ k := congrArg (fun a => a ^ k) hxy
       _ = y := (hroot y hy).2
   refine ⟨B.image root, ?_, ?_⟩
   · intro b hb
     obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
     exact (hroot x hx).1
   · rw [Finset.sum_image hinj]
     calc
       ∑ x ∈ B, (root x) ^ k = ∑ x ∈ B, x :=
         Finset.sum_congr rfl (fun x hx => (hroot x hx).2)
       _ = m := hsum.symm
theorem represented_zero (k : ℕ) : represented k 0 := by
 exact ⟨∅, by simp, by simp⟩
theorem representation_bases_le {k H m : ℕ}
   (hm : m < (H + 1) ^ k) {B : Finset ℕ}
   (hsum : ∑ b ∈ B, b ^ k = m) :
   ∀ b ∈ B, b ≤ H := by
 intro b hb
 have hle : b ^ k ≤ m := by
   rw [← hsum]
   exact Finset.single_le_sum (fun i _ => Nat.zero_le (i ^ k)) hb
 by_contra h
 have hHb : H + 1 ≤ b := by omega
 have hp : (H + 1) ^ k ≤ b ^ k := Nat.pow_le_pow_left hHb k
 omega
theorem exception_lt_threshold {k m t : ℕ} (hk : 0 < k)
   (hm : ¬ represented k m) (ht : t ∈ thresholds (kthPowers k)) : m < t := by
 by_contra h
 have htm : t ≤ m := Nat.le_of_not_gt h
 exact hm ((represented_iff_mem_subsetSums hk).mpr (ht m htm))
end E

namespace E
def baseSum (H : ℕ) : ℕ := ∑ n ∈ Finset.range (H + 1), n
theorem not_represented_of_residue {k H Q m : ℕ}
   (hbelow : m < (H + 1) ^ k)
   (hphase : ∀ n : ℕ, n ≤ H → n ^ k % Q = n % Q)
   (hresidue : baseSum H < m % Q) : ¬ represented k m := by
 rintro ⟨B, _, hsum⟩
 have hB : ∀ b ∈ B, b ≤ H := representation_bases_le hbelow hsum
 have hsubset : B ⊆ Finset.range (H + 1) := by
   intro b hb
   exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB b hb))
 have hmod : m % Q = (∑ b ∈ B, b) % Q := by
   calc
     m % Q = (∑ b ∈ B, b ^ k) % Q := congrArg (fun a => a % Q) hsum.symm
     _ = (∑ b ∈ B, b ^ k % Q) % Q := Finset.sum_nat_mod B Q (fun b => b ^ k)
     _ = (∑ b ∈ B, b % Q) % Q := by
       congr 1
       exact Finset.sum_congr rfl (fun b hb => hphase b (hB b hb))
     _ = (∑ b ∈ B, b) % Q := (Finset.sum_nat_mod B Q id).symm
 have hle : m % Q ≤ baseSum H := by
   rw [hmod]
   exact (Nat.mod_le _ _).trans (Finset.sum_le_sum_of_subset hsubset)
 exact (Nat.not_lt_of_ge hle) hresidue
theorem shifted_power_mod_prime {p t : ℕ} (hp : p.Prime) (hd : p - 1 ∣ t)
   (n : ℕ) : n ^ (t + 1) % p = n % p := by
 let : Fact p.Prime := ⟨hp⟩
 apply (ZMod.natCast_eq_natCast_iff' (n ^ (t + 1)) n p).mp
 simp only [Nat.cast_pow]
 by_cases hn : (n : ZMod p) = 0
 · simp [hn]
 · obtain ⟨d, rfl⟩ := hd
   have hunit : (n : ZMod p) ^ (p - 1) = 1 := by
     have hu := pow_card_eq_one (x := Units.mk0 (n : ZMod p) hn)
     have hval := congrArg Units.val hu
     simpa [Fintype.card_units] using hval
   rw [pow_succ, pow_mul, hunit, one_pow, one_mul]
theorem shifted_power_mod_prime_product (P : Finset ℕ) (t n : ℕ)
   (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p - 1 ∣ t) :
   n ^ (t + 1) % (∏ p ∈ P, p) = n % (∏ p ∈ P, p) := by
 classical
 revert hP hdiv
 induction P using Finset.induction_on with
 | empty => intro _ _; simp only [Finset.prod_empty, Nat.mod_one]
 | @insert p P hp ih =>
   intro hP hdiv
   have hprime : p.Prime := hP p (Finset.mem_insert_self p P)
   have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
   have hdiv' : ∀ q ∈ P, q - 1 ∣ t := fun q hq => hdiv q (Finset.mem_insert_of_mem hq)
   have hcop : p.Coprime (∏ q ∈ P, q) := by
     apply Nat.coprime_prod_right_iff.mpr
     intro q hq
     apply (Nat.coprime_primes hprime (hP' q hq)).mpr
     intro heq
     exact hp (heq ▸ hq)
   rw [Finset.prod_insert hp]
   apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
   exact ⟨shifted_power_mod_prime hprime (hdiv p (Finset.mem_insert_self p P)) n,
     ih hP' hdiv'⟩
theorem residue_in_top_interval {A Q r : ℕ}
   (hQ : 0 < Q) (hQA : Q ≤ A) (hr : r < Q) :
   ∃ m : ℕ, A - Q ≤ m ∧ m < A ∧ m % Q = r := by
 let d := (A - 1 - r) / Q
 let m := Q * d + r
 have hdecomp := Nat.mod_add_div (A - 1 - r) Q
 have hrem := Nat.mod_lt (A - 1 - r) hQ
 have hrA : r ≤ A - 1 := by omega
 have hm : m + (A - 1 - r) % Q = A - 1 := by
   dsimp [m, d]
   omega
 refine ⟨m, ?_, ?_, ?_⟩
 · omega
 · omega
 · dsimp [m]
   simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
theorem exists_exception_from_residue {k H Q : ℕ}
   (hQ : 0 < Q) (hQA : Q ≤ (H + 1) ^ k)
   (hgap : baseSum H + 1 < Q)
   (hphase : ∀ n : ℕ, n ^ k % Q = n % Q) :
   ∃ m : ℕ, (H + 1) ^ k - Q ≤ m ∧ m < (H + 1) ^ k ∧
     ¬ represented k m := by
 obtain ⟨m, hlo, hhi, hmod⟩ :=
   residue_in_top_interval hQ hQA hgap
 refine ⟨m, hlo, hhi, not_represented_of_residue hhi (fun n _ => hphase n) ?_⟩
 rw [hmod]
 exact Nat.lt_succ_self (baseSum H)
end E

namespace E
theorem baseSum_twice (H : ℕ) : baseSum H * 2 = (H + 1) * H := by
 simpa [baseSum] using Finset.sum_range_id_mul_two (H + 1)
theorem baseSum_sqrt_gap {Q : ℕ} (hQ : 9 ≤ Q) :
   baseSum (Nat.sqrt Q) + 1 < Q := by
 have hH : 3 ≤ Nat.sqrt Q := Nat.le_sqrt.mpr (by simpa using hQ)
 have hsq := Nat.sqrt_le Q
 have hsum := baseSum_twice (Nat.sqrt Q)
 have hmul := Nat.mul_le_mul_left (Nat.sqrt Q) hH
 nlinarith
theorem sqrt_succ_pow_ge {Q k : ℕ} (hk : 2 ≤ k) :
   Q ≤ (Nat.sqrt Q + 1) ^ k := by
 have hroot : Q < (Nat.sqrt Q + 1) ^ 2 := Nat.lt_succ_sqrt' Q
 have hpow : (Nat.sqrt Q + 1) ^ 2 ≤ (Nat.sqrt Q + 1) ^ k :=
   Nat.pow_le_pow_right (by omega) hk
 exact (Nat.le_of_lt hroot).trans hpow
theorem exists_exception_from_shifted_primes (P : Finset ℕ) (t : ℕ)
   (ht : 1 ≤ t) (hP : ∀ p ∈ P, p.Prime)
   (hdiv : ∀ p ∈ P, p - 1 ∣ t) (hsize : 9 ≤ ∏ p ∈ P, p) :
   ∃ m : ℕ,
     (Nat.sqrt (∏ p ∈ P, p) + 1) ^ (t + 1) - (∏ p ∈ P, p) ≤ m ∧
     m < (Nat.sqrt (∏ p ∈ P, p) + 1) ^ (t + 1) ∧
     ¬ represented (t + 1) m := by
 apply exists_exception_from_residue
 · omega
 · exact sqrt_succ_pow_ge (by omega)
 · exact baseSum_sqrt_gap hsize
 · intro n
   exact shifted_power_mod_prime_product P t n hP hdiv
theorem threshold_lower_bound_from_shifted_primes
   (P : Finset ℕ) (t a : ℕ) (ht : 1 ≤ t)
   (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p - 1 ∣ t)
   (hsize : 9 ≤ ∏ p ∈ P, p)
   (ha : a ∈ thresholds (kthPowers (t + 1))) :
   (Nat.sqrt (∏ p ∈ P, p) + 1) ^ (t + 1) - (∏ p ∈ P, p) < a := by
 obtain ⟨m, hlo, _, hnot⟩ :=
   exists_exception_from_shifted_primes P t ht hP hdiv hsize
 exact hlo.trans_lt (exception_lt_threshold (by omega) hnot ha)
end E

namespace E
def powerCoefficient (k j : ℕ) : ℕ :=
 j.factorial * Nat.stirlingSecond k j
theorem powerCoefficient_eq_zero {k j : ℕ} (h : k < j) :
   powerCoefficient k j = 0 := by
 simp [powerCoefficient, Nat.stirlingSecond_eq_zero_of_lt h]
theorem pow_newton_expansion (n k : ℕ) :
   n ^ k = ∑ j ∈ Finset.range (k + 1), powerCoefficient k j * n.choose j := by
 rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
 apply Finset.sum_congr rfl
 intro j _
 simp only [powerCoefficient, Nat.descFactorial_eq_factorial_mul_choose]
 ac_rfl
def newtonEval {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : R :=
 ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R)
theorem newtonEval_injective {R : Type*} [Ring R] :
   Function.Injective (newtonEval (R := R)) := by
 intro a b hab
 funext n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
   have he := congrFun hab n
   simp only [newtonEval, Finset.sum_range_succ, Nat.choose_self,
     Nat.cast_one, mul_one] at he
   have hs : (∑ j ∈ Finset.range n, a j * (n.choose j : R)) =
       ∑ j ∈ Finset.range n, b j * (n.choose j : R) := by
     apply Finset.sum_congr rfl
     intro j hj
     rw [ih j (Finset.mem_range.mp hj)]
   rw [hs] at he
   exact add_left_cancel he
theorem newtonEval_powerCoefficient {R : Type*} [Semiring R] (k n : ℕ) :
   newtonEval (fun j => (powerCoefficient k j : R)) n = (n : R) ^ k := by
 have hexpand : (n : R) ^ k =
     ∑ j ∈ Finset.range (k + 1), (powerCoefficient k j : R) * (n.choose j : R) := by
   have hc := congrArg (fun a : ℕ => (a : R)) (pow_newton_expansion n k)
   simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] using hc
 rw [newtonEval, hexpand]
 by_cases hnk : n ≤ k
 · apply Finset.sum_subset
   · exact Finset.range_mono (Nat.succ_le_succ hnk)
   · intro j _ hj
     have hnj : n < j := by
       have : ¬ j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
       omega
     simp [Nat.choose_eq_zero_of_lt hnj]
 · symm
   apply Finset.sum_subset
   · exact Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_ge hnk))
   · intro j _ hj
     have hkj : k < j := by
       have : ¬ j < k + 1 := fun h => hj (Finset.mem_range.mpr h)
       omega
     simp [powerCoefficient_eq_zero hkj]
def hasNewtonReduction (q k d : ℕ) : Prop :=
 ∃ a : ℕ → ZMod q,
   (∀ j : ℕ, d < j → a j = 0) ∧
   ∀ n : ℕ, newtonEval a n = (n : ZMod q) ^ k
theorem hasNewtonReduction_iff (q k d : ℕ) :
   hasNewtonReduction q k d ↔
     ∀ j : ℕ, d < j → q ∣ powerCoefficient k j := by
 constructor
 · rintro ⟨a, ha, heval⟩
   have heq : a = fun j => (powerCoefficient k j : ZMod q) := by
     apply newtonEval_injective
     funext n
     exact (heval n).trans (newtonEval_powerCoefficient k n).symm
   intro j hj
   apply (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mp
   rw [← congrFun heq j]
   exact ha j hj
 · intro htail
   refine ⟨fun j => (powerCoefficient k j : ZMod q), ?_, ?_⟩
   · intro j hj
     exact (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mpr (htail j hj)
   · exact newtonEval_powerCoefficient k
end E

namespace E
def difference {R : Type*} [Sub R] (f : ℕ → R) (n : ℕ) : R :=
 f (n + 1) - f n
def iteratedDifference {R : Type*} [Sub R] : ℕ → (ℕ → R) → (ℕ → R)
 | 0, f => f
 | s + 1, f => difference (iteratedDifference s f)
theorem map_iteratedDifference {R S : Type*} [Ring R] [Ring S]
   (φ : R →+* S) (f : ℕ → R) (s n : ℕ) :
   φ (iteratedDifference s f n) =
     iteratedDifference s (fun j => φ (f j)) n := by
 induction s generalizing n with
 | zero => rfl
 | succ s ih =>
   simp only [iteratedDifference, difference, map_sub, ih]
theorem dvd_iteratedDifference (q : ℤ) (f : ℕ → ℤ)
   (h : ∀ n : ℕ, q ∣ f n) (s n : ℕ) :
   q ∣ iteratedDifference s f n := by
 induction s generalizing n with
 | zero => exact h n
 | succ s ih => exact dvd_sub (ih (n + 1)) (ih n)
theorem iteratedDifference_sub {R : Type*} [Ring R]
   (f g : ℕ → R) (s n : ℕ) :
   iteratedDifference s (fun j => f j - g j) n =
     iteratedDifference s f n - iteratedDifference s g n := by
 induction s generalizing n with
 | zero => rfl
 | succ s ih =>
   simp only [iteratedDifference, difference, ih]
   exact sub_sub_sub_comm _ _ _ _
theorem iteratedDifference_zero_of_prefix {R : Type*} [Ring R]
   (f : ℕ → R) (s n : ℕ) (h : ∀ i : ℕ, i ≤ s → f (n + i) = 0) :
   iteratedDifference s f n = 0 := by
 induction s generalizing n with
 | zero => simpa only [iteratedDifference, Nat.add_zero] using h 0 le_rfl
 | succ s ih =>
   have h0 : iteratedDifference s f n = 0 :=
     ih n (fun i hi => h i (by omega))
   have h1 : iteratedDifference s f (n + 1) = 0 := by
     apply ih (n + 1)
     intro i hi
     have he : n + 1 + i = n + (i + 1) := by omega
     rw [he]
     exact h (i + 1) (by omega)
   simp only [iteratedDifference, difference, h0, h1, sub_self]
theorem newtonEval_zero {R : Type*} [Semiring R] (a : ℕ → R) :
   newtonEval a 0 = a 0 := by
 simp [newtonEval]
theorem newtonEval_succ {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
   newtonEval a (n + 1) = newtonEval a n + newtonEval (fun j => a (j + 1)) n := by
 have hext :
     (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) =
     ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R) := by
   rw [Finset.sum_range_succ]
   simp
 have hsplit :
     (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) =
     a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose (j + 1) : R) := by
   rw [Finset.sum_range_succ']
   simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
   ac_rfl
 calc
   newtonEval a (n + 1) =
       a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * ((n + 1).choose (j + 1) : R) := by
     rw [newtonEval, Finset.sum_range_succ']
     simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
     ac_rfl
   _ = a 0 + ∑ j ∈ Finset.range (n + 1),
       (a (j + 1) * (n.choose j : R) + a (j + 1) * (n.choose (j + 1) : R)) := by
     simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add]
   _ = (a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose (j + 1) : R)) +
       ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose j : R) := by
     rw [Finset.sum_add_distrib]
     ac_rfl
   _ = (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) +
       ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose j : R) := by
     rw [hsplit]
   _ = newtonEval a n + newtonEval (fun j => a (j + 1)) n := by
     rw [hext]
     rfl
theorem difference_newtonEval {R : Type*} [Ring R] (a : ℕ → R) :
   difference (newtonEval a) = newtonEval (fun j => a (j + 1)) := by
 funext n
 simp only [difference, newtonEval_succ, add_sub_cancel_left]
theorem iteratedDifference_newtonEval {R : Type*} [Ring R] (a : ℕ → R) (s : ℕ) :
   iteratedDifference s (newtonEval a) = newtonEval (fun j => a (j + s)) := by
 induction s with
 | zero => simp [iteratedDifference]
 | succ s ih =>
   rw [iteratedDifference, ih, difference_newtonEval]
   congr 1
   funext j
   congr 1
   omega
theorem iteratedDifference_newtonEval_zero {R : Type*} [Ring R] (a : ℕ → R) (s : ℕ) :
   iteratedDifference s (newtonEval a) 0 = a s := by
 rw [iteratedDifference_newtonEval, newtonEval_zero, Nat.zero_add]
theorem iteratedDifference_power_zero {R : Type*} [Ring R] (k s : ℕ) :
   iteratedDifference s (fun n : ℕ => (n : R) ^ k) 0 = (powerCoefficient k s : R) := by
 have heq : (fun n : ℕ => (n : R) ^ k) =
     newtonEval (fun j => (powerCoefficient k j : R)) := by
   funext n
   exact (newtonEval_powerCoefficient k n).symm
 rw [heq, iteratedDifference_newtonEval_zero]
theorem iteratedDifference_difference {R : Type*} [Sub R]
   (f : ℕ → R) (s : ℕ) :
   iteratedDifference s (difference f) = iteratedDifference (s + 1) f := by
 induction s with
 | zero => rfl
 | succ s ih =>
   simp only [iteratedDifference, ih]
theorem newton_forward_formula {R : Type*} [Ring R] (f : ℕ → R) (n : ℕ) :
   newtonEval (fun j => iteratedDifference j f 0) n = f n := by
 induction n generalizing f with
 | zero => simp [newtonEval_zero, iteratedDifference]
 | succ n ih =>
   rw [newtonEval_succ, ih f]
   have hshift :
       (fun j => iteratedDifference (j + 1) f 0) =
       (fun j => iteratedDifference j (difference f) 0) := by
     funext j
     rw [iteratedDifference_difference]
   rw [hshift, ih (difference f)]
   simp only [difference, add_sub_cancel]
end E

namespace E
open Polynomial
noncomputable def binomialPolynomial (j : ℕ) : ℚ[X] :=
 C ((j.factorial : ℚ)⁻¹) * descPochhammer ℚ j
theorem binomialPolynomial_eval_nat (j n : ℕ) :
   (binomialPolynomial j).eval (n : ℚ) = (n.choose j : ℚ) := by
 have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
 simp only [binomialPolynomial, eval_mul, eval_C,
   descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
   Nat.cast_mul]
 exact inv_mul_cancel_left₀ hj _
theorem binomialPolynomial_eval_int (j : ℕ) (z : ℤ) :
   (binomialPolynomial j).eval (z : ℚ) = ((Ring.choose z j : ℤ) : ℚ) := by
 have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
 have hi : (descPochhammer ℤ j).eval z = (j.factorial : ℤ) * Ring.choose z j := by
   simpa only [Polynomial.eval_eq_smeval, nsmul_eq_mul] using
     (Ring.descPochhammer_eq_factorial_smul_choose z j)
 have hq : (descPochhammer ℚ j).eval (z : ℚ) =
     (j.factorial : ℚ) * ((Ring.choose z j : ℤ) : ℚ) := by
   have hc := congrArg (fun m : ℤ => (m : ℚ)) hi
   simpa only [descPochhammer_eval_cast, Int.cast_mul, Int.cast_natCast] using hc
 simp only [binomialPolynomial, eval_mul, eval_C, hq]
 exact inv_mul_cancel_left₀ hfac _
theorem binomialPolynomial_natDegree_le (j : ℕ) :
   (binomialPolynomial j).natDegree ≤ j := by
 exact (natDegree_C_mul_le _ _).trans (by simp)
theorem binomialPolynomial_coeff_self (j : ℕ) :
   (binomialPolynomial j).coeff j = (j.factorial : ℚ)⁻¹ := by
 have hc : (descPochhammer ℚ j).coeff j = 1 := by
   simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ j).coeff_natDegree
 simp only [binomialPolynomial, coeff_C_mul, hc, mul_one]
noncomputable def newtonPolynomial (a : ℕ → ℚ) (d : ℕ) : ℚ[X] :=
 ∑ j ∈ Finset.range (d + 1), C (a j) * binomialPolynomial j
def integerValuedPolynomial (p : ℚ[X]) : Prop :=
 ∀ z : ℤ, ∃ m : ℤ, p.eval (z : ℚ) = (m : ℚ)
theorem newtonPolynomial_integerValued (a : ℕ → ℤ) (d : ℕ) :
   integerValuedPolynomial (newtonPolynomial (fun j => (a j : ℚ)) d) := by
 intro z
 refine ⟨∑ j ∈ Finset.range (d + 1), a j * Ring.choose z j, ?_⟩
 simp only [newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
   binomialPolynomial_eval_int, Int.cast_sum, Int.cast_mul]
theorem newtonPolynomial_eval_nat (a : ℕ → ℚ) (d n : ℕ) :
   (newtonPolynomial a d).eval (n : ℚ) =
     ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : ℚ) := by
 simp only [newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
   binomialPolynomial_eval_nat]
theorem newtonPolynomial_natDegree_le (a : ℕ → ℚ) (d : ℕ) :
   (newtonPolynomial a d).natDegree ≤ d := by
 apply natDegree_sum_le_of_forall_le
 intro j hj
 exact (natDegree_C_mul_le _ _).trans
   ((binomialPolynomial_natDegree_le j).trans (by
     have := Finset.mem_range.mp hj
     omega))
theorem newtonPolynomial_coeff_top (a : ℕ → ℚ) (d : ℕ) :
   (newtonPolynomial a d).coeff d = a d * (d.factorial : ℚ)⁻¹ := by
 rw [newtonPolynomial, finsetSum_coeff, Finset.sum_range_succ]
 simp only [coeff_C_mul]
 have hzero : (∑ j ∈ Finset.range d, a j * (binomialPolynomial j).coeff d) = 0 := by
   apply Finset.sum_eq_zero
   intro j hj
   have hdj : (binomialPolynomial j).natDegree < d :=
     (binomialPolynomial_natDegree_le j).trans_lt (Finset.mem_range.mp hj)
   rw [coeff_eq_zero_of_natDegree_lt hdj, mul_zero]
 rw [hzero, zero_add, binomialPolynomial_coeff_self]
theorem newtonPolynomial_eval_initial (a : ℕ → ℚ) {d n : ℕ} (hn : n ≤ d) :
   (newtonPolynomial a d).eval (n : ℚ) = newtonEval a n := by
 rw [newtonPolynomial_eval_nat, newtonEval]
 symm
 apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
 intro j _ hj
 have hnj : n < j := by
   have : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
   omega
 simp [Nat.choose_eq_zero_of_lt hnj]
theorem polynomial_eq_of_eval_range {p q : ℚ[X]} {d : ℕ}
   (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
   (he : ∀ n : ℕ, n ≤ d → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
 classical
 by_contra hne
 have hr : p - q ≠ 0 := sub_ne_zero.mpr hne
 let S : Finset ℚ := (Finset.range (d + 1)).image (fun n : ℕ => (n : ℚ))
 have hcard : S.card = d + 1 := by
   dsimp only [S]
   rw [Finset.card_image_of_injective, Finset.card_range]
   exact Nat.cast_injective
 have hroots : S.val ⊆ (p - q).roots := by
   intro x hx
   change x ∈ (Finset.range (d + 1)).image (fun n : ℕ => (n : ℚ)) at hx
   obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
   apply (Polynomial.mem_roots hr).mpr
   rw [Polynomial.IsRoot, eval_sub, he n (by
     have := Finset.mem_range.mp hn
     omega), sub_self]
 have hsize := Polynomial.card_le_degree_of_subset_roots hroots
 have hdegree : (p - q).natDegree ≤ d :=
   (natDegree_sub_le p q).trans (max_le hp hq)
 rw [hcard] at hsize
 omega
theorem polynomial_eq_newtonPolynomial (p : ℚ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
   p = newtonPolynomial
     (fun j => iteratedDifference j (fun n : ℕ => p.eval (n : ℚ)) 0) d := by
 apply polynomial_eq_of_eval_range hp (newtonPolynomial_natDegree_le _ _)
 intro n hn
 rw [newtonPolynomial_eval_initial _ hn, newton_forward_formula]
theorem polynomial_top_difference (p : ℚ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
   iteratedDifference d (fun n : ℕ => p.eval (n : ℚ)) 0 =
     (d.factorial : ℚ) * p.coeff d := by
 have hc := congrArg (fun r : ℚ[X] => r.coeff d) (polynomial_eq_newtonPolynomial p hp)
 rw [newtonPolynomial_coeff_top] at hc
 have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
 rw [hc]
 field_simp
def truncateCoefficients {R : Type*} [Zero R] (a : ℕ → R) (d j : ℕ) : R :=
 if j ≤ d then a j else 0
theorem newtonEval_truncate_eq_sum {R : Type*} [Semiring R]
   (a : ℕ → R) (d n : ℕ) :
   newtonEval (truncateCoefficients a d) n =
     ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : R) := by
 unfold newtonEval
 by_cases hn : n ≤ d
 · trans ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R)
   · apply Finset.sum_congr rfl
     intro j hj
     have hjd : j ≤ d := by
       have := Finset.mem_range.mp hj
       omega
     simp [truncateCoefficients, hjd]
   · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
     intro j _ hj
     have hnj : n < j := by
       have : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
       omega
     simp [Nat.choose_eq_zero_of_lt hnj]
 · symm
   trans ∑ j ∈ Finset.range (d + 1), truncateCoefficients a d j * (n.choose j : R)
   · apply Finset.sum_congr rfl
     intro j hj
     simp [truncateCoefficients, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
   · apply Finset.sum_subset (Finset.range_mono (by omega))
     intro j _ hj
     have hjd : ¬j ≤ d := by
       intro hle
       exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
     simp [truncateCoefficients, hjd]
theorem newtonPolynomial_eval_truncate (a : ℕ → ℚ) (d n : ℕ) :
   (newtonPolynomial a d).eval (n : ℚ) =
     newtonEval (truncateCoefficients a d) n := by
 by_cases hn : n ≤ d
 · rw [newtonPolynomial_eval_initial a hn]
   apply Finset.sum_congr rfl
   intro j hj
   have hjd : j ≤ d := by
     have := Finset.mem_range.mp hj
     omega
   simp [truncateCoefficients, hjd]
 · rw [newtonPolynomial_eval_nat, newtonEval]
   trans ∑ j ∈ Finset.range (d + 1), truncateCoefficients a d j * (n.choose j : ℚ)
   · apply Finset.sum_congr rfl
     intro j hj
     have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
     simp [truncateCoefficients, hjd]
   · apply Finset.sum_subset (Finset.range_mono (by omega))
     intro j _ hj
     have hjd : ¬j ≤ d := by
       intro hle
       exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
     simp [truncateCoefficients, hjd]
theorem polynomial_difference_coefficient_zero (p : ℚ[X]) {d j : ℕ}
   (hp : p.natDegree ≤ d) (hj : d < j) :
   iteratedDifference j (fun n : ℕ => p.eval (n : ℚ)) 0 = 0 := by
 let a : ℕ → ℚ := fun i => iteratedDifference i (fun n : ℕ => p.eval (n : ℚ)) 0
 have heq : newtonEval a = newtonEval (truncateCoefficients a d) := by
   funext n
   calc
     newtonEval a n = p.eval (n : ℚ) := newton_forward_formula _ _
     _ = (newtonPolynomial a d).eval (n : ℚ) :=
       congrArg (fun r : ℚ[X] => r.eval (n : ℚ)) (polynomial_eq_newtonPolynomial p hp)
     _ = newtonEval (truncateCoefficients a d) n := newtonPolynomial_eval_truncate a d n
 have hc := congrFun (newtonEval_injective heq) j
 simpa [a, truncateCoefficients, Nat.not_le_of_gt hj] using hc
theorem polynomial_iteratedDifference_zero (p : ℚ[X]) {d s : ℕ}
   (hp : p.natDegree ≤ d) (hs : d < s) (n : ℕ) :
   iteratedDifference s (fun m : ℕ => p.eval (m : ℚ)) n = 0 := by
 have hseq : (fun m : ℕ => p.eval (m : ℚ)) =
     newtonEval (fun j => iteratedDifference j (fun m : ℕ => p.eval (m : ℚ)) 0) := by
   funext m
   exact (newton_forward_formula (R := ℚ) (fun r : ℕ => p.eval (r : ℚ)) m).symm
 rw [hseq, iteratedDifference_newtonEval]
 apply Finset.sum_eq_zero
 intro j _
 dsimp only
 rw [polynomial_difference_coefficient_zero p hp (by omega), zero_mul]
end E

namespace E
def reductionIndices (k d : ℕ) : Finset ℕ :=
 (Finset.range (k + 1)).filter (fun j => d < j)
def reductionModulus (k d : ℕ) : ℕ :=
 (reductionIndices k d).gcd (powerCoefficient k)
theorem dvd_reductionModulus_iff (q k d : ℕ) :
   q ∣ reductionModulus k d ↔
     ∀ j : ℕ, d < j → q ∣ powerCoefficient k j := by
 rw [reductionModulus, Finset.dvd_gcd_iff]
 constructor
 · intro h j hj
   by_cases hjk : j ≤ k
   · exact h j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)
   · rw [powerCoefficient_eq_zero (by omega)]
     exact dvd_zero q
 · intro h j hj
   exact h j (Finset.mem_filter.mp hj).2
theorem hasNewtonReduction_iff_dvd (q k d : ℕ) :
   hasNewtonReduction q k d ↔ q ∣ reductionModulus k d :=
 (hasNewtonReduction_iff q k d).trans (dvd_reductionModulus_iff q k d).symm
theorem factorial_dvd_reductionModulus (k d : ℕ) :
   d.factorial ∣ reductionModulus k d := by
 rw [dvd_reductionModulus_iff]
 intro j hj
 exact (Nat.factorial_dvd_factorial (Nat.le_of_lt hj)).trans
   (dvd_mul_right j.factorial (Nat.stirlingSecond k j))
theorem reductionModulus_mono_dvd (k : ℕ) {d e : ℕ} (hde : d ≤ e) :
   reductionModulus k d ∣ reductionModulus k e := by
 rw [dvd_reductionModulus_iff]
 intro j hj
 exact (dvd_reductionModulus_iff _ _ _).mp dvd_rfl j (hde.trans_lt hj)
theorem powerCoefficient_one {k : ℕ} (hk : 0 < k) : powerCoefficient k 1 = 1 := by
 obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
 simp [powerCoefficient, Nat.stirlingSecond_one_right]
theorem reductionModulus_zero {k : ℕ} (hk : 0 < k) :
   reductionModulus k 0 = 1 := by
 apply Nat.dvd_one.mp
 have h : reductionModulus k 0 ∣ powerCoefficient k 1 :=
   (dvd_reductionModulus_iff _ _ _).mp dvd_rfl 1 (by omega)
 simpa [powerCoefficient_one hk] using h
theorem reductionModulus_step (k d : ℕ) :
   reductionModulus k d =
     Nat.gcd (powerCoefficient k (d + 1)) (reductionModulus k (d + 1)) := by
 apply Nat.dvd_antisymm
 · apply Nat.dvd_gcd
   · exact (dvd_reductionModulus_iff _ _ _).mp dvd_rfl (d + 1) (by omega)
   · exact reductionModulus_mono_dvd k (by omega)
 · rw [dvd_reductionModulus_iff]
   intro j hj
   by_cases he : j = d + 1
   · rw [he]
     exact Nat.gcd_dvd_left _ _
   · exact (Nat.gcd_dvd_right _ _).trans
       ((dvd_reductionModulus_iff _ _ _).mp dvd_rfl j (by omega))
end E

namespace E
open Polynomial
def hasIntegerPolynomialReduction (q k d : ℕ) : Prop :=
 ∃ p : ℚ[X], p.natDegree ≤ d ∧ integerValuedPolynomial p ∧
   ∀ n : ℕ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) ∧
     (q : ℤ) ∣ (n : ℤ) ^ k - z
theorem polynomialReduction_tail_divisibility {q k d : ℕ}
   (h : hasIntegerPolynomialReduction q k d) :
   ∀ j : ℕ, d < j → q ∣ powerCoefficient k j := by
 classical
 obtain ⟨p, hp, _hInteger, hmod⟩ := h
 let f : ℕ → ℤ := fun n => Classical.choose (hmod n)
 have hf : ∀ n : ℕ, p.eval (n : ℚ) = (f n : ℚ) ∧
     (q : ℤ) ∣ (n : ℤ) ^ k - f n := by
   intro n
   exact Classical.choose_spec (hmod n)
 have hQ : (fun n : ℕ => (f n : ℚ)) = (fun n : ℕ => p.eval (n : ℚ)) := by
   funext n
   exact (hf n).1.symm
 have hM : (fun n : ℕ => (f n : ZMod q)) = (fun n : ℕ => (n : ZMod q) ^ k) := by
   funext n
   have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ k - f n) q).mpr (hf n).2
   have hz' : (n : ZMod q) ^ k - (f n : ZMod q) = 0 := by
     simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hz
   exact (sub_eq_zero.mp hz').symm
 intro j hj
 have hmapQ := map_iteratedDifference (Int.castRingHom ℚ) f j 0
 change ((iteratedDifference j f 0 : ℤ) : ℚ) =
   iteratedDifference j (fun n : ℕ => (f n : ℚ)) 0 at hmapQ
 rw [hQ, polynomial_difference_coefficient_zero p hp hj] at hmapQ
 have hzero : iteratedDifference j f 0 = 0 := by exact_mod_cast hmapQ
 have hmapM := map_iteratedDifference (Int.castRingHom (ZMod q)) f j 0
 change ((iteratedDifference j f 0 : ℤ) : ZMod q) =
   iteratedDifference j (fun n : ℕ => (f n : ZMod q)) 0 at hmapM
 rw [hzero, Int.cast_zero, hM, iteratedDifference_power_zero] at hmapM
 exact (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mp hmapM.symm
theorem polynomialReduction_of_tail_divisibility {q k d : ℕ}
   (htail : ∀ j : ℕ, d < j → q ∣ powerCoefficient k j) :
   hasIntegerPolynomialReduction q k d := by
 let a : ℕ → ℤ := fun j => (powerCoefficient k j : ℤ)
 let p : ℚ[X] := newtonPolynomial (fun j => (a j : ℚ)) d
 refine ⟨p, newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued a d, ?_⟩
 intro n
 let z : ℤ := ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : ℤ)
 refine ⟨z, ?_, ?_⟩
 · simp only [p, z, newtonPolynomial_eval_nat, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
 · let c : ℕ → ZMod q := fun j => (powerCoefficient k j : ZMod q)
   have htrunc : truncateCoefficients c d = c := by
     funext j
     by_cases hj : j ≤ d
     · simp [truncateCoefficients, hj]
     · have hz : c j = 0 :=
         (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mpr (htail j (by omega))
       simp [truncateCoefficients, hj, hz]
   have hzmod : (z : ZMod q) = (n : ZMod q) ^ k := by
     calc
       (z : ZMod q) = ∑ j ∈ Finset.range (d + 1), c j * (n.choose j : ZMod q) := by
         simp only [z, a, c, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
       _ = newtonEval (truncateCoefficients c d) n :=
         (newtonEval_truncate_eq_sum c d n).symm
       _ = newtonEval c n := by rw [htrunc]
       _ = (n : ZMod q) ^ k := newtonEval_powerCoefficient k n
   apply (ZMod.intCast_eq_intCast_iff_dvd_sub z ((n : ℤ) ^ k) q).mp
   simpa only [Int.cast_pow, Int.cast_natCast] using hzmod
theorem hasIntegerPolynomialReduction_iff_dvd (q k d : ℕ) :
   hasIntegerPolynomialReduction q k d ↔ q ∣ reductionModulus k d :=
 ⟨fun h => (dvd_reductionModulus_iff q k d).mpr (polynomialReduction_tail_divisibility h),
   fun h => polynomialReduction_of_tail_divisibility
     ((dvd_reductionModulus_iff q k d).mp h)⟩
theorem X_pow_eq_newtonPolynomial (k : ℕ) :
   (X : ℚ[X]) ^ k = newtonPolynomial (fun j => (powerCoefficient k j : ℚ)) k := by
 apply polynomial_eq_of_eval_range (by simp) (newtonPolynomial_natDegree_le _ _)
 intro n _
 rw [eval_pow, eval_X, newtonPolynomial_eval_nat]
 have h := congrArg (fun x : ℕ => (x : ℚ)) (pow_newton_expansion n k)
 simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] using h
theorem integer_power_newton_expansion (k : ℕ) (n : ℤ) :
   n ^ k = ∑ j ∈ Finset.range (k + 1),
     (powerCoefficient k j : ℤ) * Ring.choose n j := by
 have h := congrArg (fun p : ℚ[X] => p.eval (n : ℚ)) (X_pow_eq_newtonPolynomial k)
 simp only [eval_pow, eval_X, newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
   binomialPolynomial_eval_int] at h
 exact_mod_cast h
def hasGlobalIntegerPolynomialReduction (q k d : ℕ) : Prop :=
 ∃ p : ℚ[X], p.natDegree ≤ d ∧ integerValuedPolynomial p ∧
   ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) ∧ (q : ℤ) ∣ n ^ k - z
theorem globalPolynomialReduction_to_nat {q k d : ℕ}
   (h : hasGlobalIntegerPolynomialReduction q k d) :
   hasIntegerPolynomialReduction q k d := by
 obtain ⟨p, hp, hInt, hmod⟩ := h
 refine ⟨p, hp, hInt, ?_⟩
 intro n
 simpa only [Int.cast_natCast] using hmod (n : ℤ)
theorem globalPolynomialReduction_of_tail_divisibility {q k d : ℕ}
   (htail : ∀ j : ℕ, d < j → q ∣ powerCoefficient k j) :
   hasGlobalIntegerPolynomialReduction q k d := by
 classical
 by_cases hkd : k ≤ d
 · refine ⟨(X : ℚ[X]) ^ k, by simpa using hkd, ?_, ?_⟩
   · intro n
     exact ⟨n ^ k, by simp⟩
   · intro n
     exact ⟨n ^ k, by simp, by simp⟩
 · have hdk : d ≤ k := by omega
   let a : ℕ → ℤ := fun j => (powerCoefficient k j : ℤ)
   let p : ℚ[X] := newtonPolynomial (fun j => (a j : ℚ)) d
   refine ⟨p, newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued a d, ?_⟩
   intro n
   let z : ℤ := ∑ j ∈ Finset.range (d + 1), a j * Ring.choose n j
   refine ⟨z, ?_, ?_⟩
   · simp only [p, z, newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
       binomialPolynomial_eval_int, Int.cast_sum, Int.cast_mul]
   · have hprefix :
         (∑ j ∈ Finset.range (d + 1),
           (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ)) =
         ∑ j ∈ Finset.range (k + 1),
           (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ) := by
       apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdk))
       intro j _ hj
       have hjd : d < j := by
         have : ¬j < d + 1 := fun hh => hj (Finset.mem_range.mpr hh)
         omega
       have hzj : (powerCoefficient k j : ZMod q) = 0 :=
         (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mpr (htail j hjd)
       simp [hzj]
     have hfull :
         (∑ j ∈ Finset.range (k + 1),
           (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ)) =
         (n : ZMod q) ^ k := by
       have h := congrArg (fun z : ℤ => (z : ZMod q)) (integer_power_newton_expansion k n)
       simpa only [Int.cast_pow, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h.symm
     have hzmod : (z : ZMod q) = ((n ^ k : ℤ) : ZMod q) := by
       simp only [z, a, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
       exact hprefix.trans hfull
     exact (ZMod.intCast_eq_intCast_iff_dvd_sub z (n ^ k) q).mp hzmod
theorem hasGlobalIntegerPolynomialReduction_iff_dvd (q k d : ℕ) :
   hasGlobalIntegerPolynomialReduction q k d ↔ q ∣ reductionModulus k d :=
 ⟨fun h => (hasIntegerPolynomialReduction_iff_dvd q k d).mp
     (globalPolynomialReduction_to_nat h),
   fun h => globalPolynomialReduction_of_tail_divisibility
     ((dvd_reductionModulus_iff q k d).mp h)⟩
end E

namespace E
open Polynomial
theorem reduction_scaling_difference {q k j : ℕ}
   (h : hasIntegerPolynomialReduction q k j) (a : ℕ) :
   (q : ℤ) ∣ (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by
 classical
 obtain ⟨p, hp, _hInt, hmod⟩ := h
 let f : ℕ → ℤ := fun n => Classical.choose (hmod n)
 have hf : ∀ n : ℕ, p.eval (n : ℚ) = (f n : ℚ) ∧
     (q : ℤ) ∣ (n : ℤ) ^ k - f n := by
   intro n
   exact Classical.choose_spec (hmod n)
 let r : ℕ → ℤ := fun n => f (a * n) - (a : ℤ) ^ k * f n
 let R : ℚ[X] := p.comp (C (a : ℚ) * X) - C ((a : ℚ) ^ k) * p
 have hdivr : ∀ n : ℕ, (q : ℤ) ∣ r n := by
   intro n
   have hm := dvd_mul_of_dvd_right (hf n).2 ((a : ℤ) ^ k)
   have hs := dvd_sub hm (hf (a * n)).2
   have he :
       (a : ℤ) ^ k * ((n : ℤ) ^ k - f n) -
         (((a * n : ℕ) : ℤ) ^ k - f (a * n)) = r n := by
     dsimp [r]
     ring
   rwa [he] at hs
 have hlin : (C (a : ℚ) * X).natDegree ≤ 1 := by
   simpa using natDegree_C_mul_le (a : ℚ) (X : ℚ[X])
 have hcomp : (p.comp (C (a : ℚ) * X)).natDegree ≤ j := by
   have hc := (natDegree_comp_le (p := p) (q := C (a : ℚ) * X)).trans
     (Nat.mul_le_mul hp hlin)
   simpa only [Nat.mul_one] using hc
 have hRdeg : R.natDegree ≤ j :=
   (natDegree_sub_le _ _).trans (max_le hcomp ((natDegree_C_mul_le _ p).trans hp))
 have hRval : ∀ n : ℕ, R.eval (n : ℚ) = (r n : ℚ) := by
   intro n
   calc
     R.eval (n : ℚ) =
         p.eval ((a * n : ℕ) : ℚ) - (a : ℚ) ^ k * p.eval (n : ℚ) := by
       simp only [R, eval_sub, eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul]
     _ = (f (a * n) : ℚ) - (a : ℚ) ^ k * (f n : ℚ) := by
       rw [(hf (a * n)).1, (hf n).1]
     _ = (r n : ℚ) := by simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_pow,
         Int.cast_natCast]
 have hQ : (fun n : ℕ => (f n : ℚ)) = (fun n : ℕ => p.eval (n : ℚ)) := by
   funext n
   exact (hf n).1.symm
 have hQR : (fun n : ℕ => (r n : ℚ)) = (fun n : ℕ => R.eval (n : ℚ)) := by
   funext n
   exact (hRval n).symm
 have htop :
     ((iteratedDifference j f 0 : ℤ) : ℚ) = (j.factorial : ℚ) * p.coeff j := by
   have hm := map_iteratedDifference (Int.castRingHom ℚ) f j 0
   change ((iteratedDifference j f 0 : ℤ) : ℚ) =
     iteratedDifference j (fun n : ℕ => (f n : ℚ)) 0 at hm
   rw [hQ, polynomial_top_difference p hp] at hm
   exact hm
 have htopR :
     ((iteratedDifference j r 0 : ℤ) : ℚ) =
       ((iteratedDifference j f 0 : ℤ) : ℚ) * ((a : ℚ) ^ j - (a : ℚ) ^ k) := by
   have hm := map_iteratedDifference (Int.castRingHom ℚ) r j 0
   change ((iteratedDifference j r 0 : ℤ) : ℚ) =
     iteratedDifference j (fun n : ℕ => (r n : ℚ)) 0 at hm
   rw [hQR, polynomial_top_difference R hRdeg] at hm
   rw [hm, htop]
   simp only [R, coeff_sub, comp_C_mul_X_coeff, coeff_C_mul]
   ring
 have htopRint :
     iteratedDifference j r 0 =
       iteratedDifference j f 0 * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by
   exact_mod_cast htopR
 have hr := dvd_iteratedDifference (q : ℤ) r hdivr j 0
 rw [htopRint] at hr
 have ha := dvd_iteratedDifference (q : ℤ)
   (fun n : ℕ => (n : ℤ) ^ k - f n) (fun n => (hf n).2) j 0
 rw [iteratedDifference_sub, iteratedDifference_power_zero] at ha
 have hm := dvd_mul_of_dvd_left ha ((a : ℤ) ^ j - (a : ℤ) ^ k)
 have hs := dvd_add hm hr
 have he :
     ((powerCoefficient k j : ℤ) - iteratedDifference j f 0) *
         ((a : ℤ) ^ j - (a : ℤ) ^ k) +
       iteratedDifference j f 0 * ((a : ℤ) ^ j - (a : ℤ) ^ k) =
     (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by ring
 rwa [he] at hs
theorem reductionModulus_scaling_difference {q k j : ℕ}
   (h : q ∣ reductionModulus k j) (a : ℕ) :
   (q : ℤ) ∣ (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) :=
 reduction_scaling_difference ((hasIntegerPolynomialReduction_iff_dvd q k j).mpr h) a
end E

namespace E
def fixedDifference (k j a : ℕ) : ℕ :=
 Int.natAbs ((a : ℤ) ^ k - (a : ℤ) ^ j)
def fixedDifferenceDivisor (k j : ℕ) : ℕ :=
 (Finset.range (k + 3)).gcd (fixedDifference k j)
theorem dvd_fixedDifferenceDivisor_iff (q k j : ℕ) (hjk : j ≤ k) :
   q ∣ fixedDifferenceDivisor k j ↔ ∀ a : ℕ, q ∣ fixedDifference k j a := by
 constructor
 · intro h
   have hsample : ∀ a : ℕ, a ≤ k → (a : ZMod q) ^ k - (a : ZMod q) ^ j = 0 := by
     intro a ha
     have hd : q ∣ fixedDifference k j a :=
       (Finset.dvd_gcd_iff.mp h) a (Finset.mem_range.mpr (by omega))
     have hz : (q : ℤ) ∣ (a : ℤ) ^ k - (a : ℤ) ^ j :=
       Int.natCast_dvd.mpr hd
     have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) ^ k - (a : ℤ) ^ j) q).mpr hz
     simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hc
   let f : ℕ → ZMod q := fun a => (a : ZMod q) ^ k - (a : ZMod q) ^ j
   have hcoeff : ∀ s : ℕ, iteratedDifference s f 0 = 0 := by
     intro s
     by_cases hs : s ≤ k
     · apply iteratedDifference_zero_of_prefix
       intro i hi
       simpa only [f, Nat.zero_add] using hsample i (hi.trans hs)
     · dsimp only [f]
       rw [iteratedDifference_sub, iteratedDifference_power_zero, iteratedDifference_power_zero]
       simp only [powerCoefficient_eq_zero (by omega : k < s),
         powerCoefficient_eq_zero (by omega : j < s), Nat.cast_zero, sub_self]
   have hvalue : ∀ a : ℕ, f a = 0 := by
     intro a
     rw [← newton_forward_formula f a]
     apply Finset.sum_eq_zero
     intro s _
     dsimp only
     rw [hcoeff, zero_mul]
   intro a
   apply Int.natCast_dvd.mp
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) ^ k - (a : ℤ) ^ j) q).mp
   simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hvalue a
 · intro h
   exact Finset.dvd_gcd_iff.mpr (fun a _ => h a)
theorem fixedDifferenceDivisor_pos {k j : ℕ} (hjk : j < k) :
   0 < fixedDifferenceDivisor k j := by
 apply Nat.pos_of_ne_zero
 intro hz
 have hd : fixedDifferenceDivisor k j ∣ fixedDifference k j 2 :=
   (dvd_fixedDifferenceDivisor_iff _ _ _ hjk.le).mp dvd_rfl 2
 rw [hz] at hd
 have heq : fixedDifference k j 2 = 0 := (zero_dvd_iff.mp hd)
 have hpow : (2 : ℤ) ^ j < (2 : ℤ) ^ k := pow_lt_pow_right₀ (by decide) hjk
 have hne : (2 : ℤ) ^ k - (2 : ℤ) ^ j ≠ 0 := sub_ne_zero.mpr hpow.ne'
 exact hne (Int.natAbs_eq_zero.mp heq)
theorem reduction_quotient_dvd_fixedDifference {q k j : ℕ}
   (hq : 0 < q) (h : q ∣ reductionModulus k j) (a : ℕ) :
   q / Nat.gcd q (powerCoefficient k j) ∣ fixedDifference k j a := by
 have hi := reductionModulus_scaling_difference h a
 have hn : q ∣ powerCoefficient k j * fixedDifference k j a := by
   have ha := Int.natCast_dvd.mp hi
   have he : (a : ℤ) ^ j - (a : ℤ) ^ k = -((a : ℤ) ^ k - (a : ℤ) ^ j) := by ring
   simpa only [Int.natAbs_mul, Int.natAbs_natCast, he, Int.natAbs_neg,
     fixedDifference] using ha
 apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q (powerCoefficient k j))
   (Nat.gcd_pos_of_pos_left _ hq)).mpr
 exact dvd_gcd_mul_of_dvd_mul hn
theorem reduction_quotient_dvd_fixedDivisor {q k j : ℕ}
   (hq : 0 < q) (h : q ∣ reductionModulus k j) :
   q / Nat.gcd q (powerCoefficient k j) ∣ fixedDifferenceDivisor k j := by
 apply Finset.dvd_gcd_iff.mpr
 intro a _
 exact reduction_quotient_dvd_fixedDifference hq h a
theorem reductionModulus_pos {k d : ℕ} (hd : d < k) :
   0 < reductionModulus k d := by
 apply Nat.pos_of_ne_zero
 intro hzero
 have hdiv := (dvd_reductionModulus_iff _ _ _).mp
   (dvd_rfl : reductionModulus k d ∣ reductionModulus k d) k hd
 exact Nat.factorial_ne_zero k (by
   simpa [hzero, powerCoefficient, Nat.stirlingSecond_self] using hdiv)
theorem reductionModulus_dvd_fixedProduct (k d : ℕ) (hd : d < k) :
   reductionModulus k d ∣ ∏ i ∈ Finset.range d, fixedDifferenceDivisor k (i + 1) := by
 revert hd
 induction d with
 | zero =>
   intro hk
   simp [reductionModulus_zero (by omega : 0 < k)]
 | succ d ih =>
   intro hdk
   have ihd := ih (by omega : d < k)
   let q := reductionModulus k (d + 1)
   have hq : 0 < q := reductionModulus_pos hdk
   have hquot := reduction_quotient_dvd_fixedDivisor hq
     (dvd_rfl : q ∣ reductionModulus k (d + 1))
   have hgcd : Nat.gcd q (powerCoefficient k (d + 1)) = reductionModulus k d := by
     rw [reductionModulus_step k d, Nat.gcd_comm]
   rw [hgcd] at hquot
   have hdiv : reductionModulus k d ∣ q :=
     reductionModulus_mono_dvd k (Nat.le_succ d)
   have hmul := Nat.mul_dvd_mul ihd hquot
   rw [Nat.mul_div_cancel' hdiv] at hmul
   simpa only [Finset.prod_range_succ] using hmul
end E

namespace E
theorem prime_sub_one_dvd_of_fixedDifferenceDivisor {p k j : ℕ}
   (hp : p.Prime) (hjk : j ≤ k) (h : p ∣ fixedDifferenceDivisor k j) :
   p - 1 ∣ k - j := by
 let : Fact p.Prime := ⟨hp⟩
 have hvalues : ∀ n : ℕ, (n : ZMod p) ^ k = (n : ZMod p) ^ j := by
   intro n
   have hn := (dvd_fixedDifferenceDivisor_iff p k j hjk).mp h n
   have hz : (p : ℤ) ∣ (n : ℤ) ^ k - (n : ℤ) ^ j := Int.natCast_dvd.mpr hn
   have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ k - (n : ℤ) ^ j) p).mpr hz
   apply sub_eq_zero.mp
   simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hc
 obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
 have horder : orderOf g = p - 1 := by
   have ho := orderOf_eq_card_of_forall_mem_zpowers hg
   simpa only [Nat.card_units, Nat.card_zmod] using ho
 have hkg : g ^ k = g ^ j := by
   apply Units.ext
   simpa only [Units.val_pow_eq_pow_val, ZMod.natCast_zmod_val] using
     hvalues (g : ZMod p).val
 have hpow : g ^ (k - j) = 1 := by
   apply mul_right_cancel (b := g ^ j)
   rw [← pow_add, Nat.sub_add_cancel hjk, one_mul]
   exact hkg
 rw [← horder]
 exact orderOf_dvd_iff_pow_eq_one.mpr hpow
theorem prime_dvd_fixedDifferenceDivisor_of_sub_one_dvd {p k j : ℕ}
   (hp : p.Prime) (hj : 0 < j) (hjk : j ≤ k) (h : p - 1 ∣ k - j) :
   p ∣ fixedDifferenceDivisor k j := by
 apply (dvd_fixedDifferenceDivisor_iff p k j hjk).mpr
 intro n
 have hcore : (n : ZMod p) ^ (k - j + 1) = (n : ZMod p) := by
   have hc := (ZMod.natCast_eq_natCast_iff' (n ^ (k - j + 1)) n p).mpr
     (shifted_power_mod_prime hp h n)
   simpa only [Nat.cast_pow] using hc
 have hk : k = (j - 1) + (k - j + 1) := by omega
 have hj' : j = (j - 1) + 1 := by omega
 have hkpow : (n : ZMod p) ^ k =
     (n : ZMod p) ^ (j - 1) * (n : ZMod p) ^ (k - j + 1) := by
   exact (congrArg (fun a => (n : ZMod p) ^ a) hk).trans (pow_add _ _ _)
 have hjpow : (n : ZMod p) ^ j = (n : ZMod p) ^ (j - 1) * (n : ZMod p) := by
   have hh := congrArg (fun a => (n : ZMod p) ^ a) hj'
   simpa only [pow_add, pow_one] using hh
 have hsame : (n : ZMod p) ^ k = (n : ZMod p) ^ j := by
   rw [hkpow, hcore, ← hjpow]
 apply Int.natCast_dvd.mp
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ k - (n : ℤ) ^ j) p).mp
 simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, hsame, sub_self]
theorem prime_dvd_fixedDifferenceDivisor_iff {p k j : ℕ}
   (hp : p.Prime) (hj : 0 < j) (hjk : j ≤ k) :
   p ∣ fixedDifferenceDivisor k j ↔ p - 1 ∣ k - j :=
 ⟨prime_sub_one_dvd_of_fixedDifferenceDivisor hp hjk,
   prime_dvd_fixedDifferenceDivisor_of_sub_one_dvd hp hj hjk⟩
end E

namespace E
theorem fixedDifference_eq_nat_sub {k j a : ℕ} (ha : 1 ≤ a) (hjk : j ≤ k) :
   fixedDifference k j a = a ^ k - a ^ j := by
 have hpow : a ^ j ≤ a ^ k := Nat.pow_le_pow_right ha hjk
 have he : ((a ^ k - a ^ j : ℕ) : ℤ) = (a : ℤ) ^ k - (a : ℤ) ^ j := by
   rw [Int.natCast_sub hpow]
   simp only [Int.natCast_pow]
 rw [fixedDifference, ← he]
 exact Int.natAbs_natCast _
theorem nat_power_difference_factor (a : ℕ) {k j : ℕ} (hjk : j ≤ k) :
   a ^ k - a ^ j = a ^ j * (a ^ (k - j) - 1) := by
 rw [Nat.mul_sub_left_distrib, ← pow_add, mul_one]
 have he : j + (k - j) = k := by omega
 rw [he]
theorem prime_not_dvd_self_add_one {p : ℕ} (hp : p.Prime) : ¬p ∣ p + 1 := by
 intro h
 have hm := Nat.mod_eq_zero_of_dvd h
 simp only [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hp.one_lt] at hm
 omega
theorem fixedDifferenceDivisor_dvd_factored_value (a : ℕ) {k j : ℕ}
   (ha : 1 ≤ a) (hjk : j ≤ k) :
   fixedDifferenceDivisor k j ∣ a ^ j * (a ^ (k - j) - 1) := by
 have hd := (dvd_fixedDifferenceDivisor_iff _ _ _ hjk).mp
   (dvd_rfl : fixedDifferenceDivisor k j ∣ fixedDifferenceDivisor k j) a
 rwa [fixedDifference_eq_nat_sub ha hjk, nat_power_difference_factor a hjk] at hd
theorem fixedDifferenceDivisor_odd_multiplicity {p k j : ℕ}
   (hp : p.Prime) (hodd : Odd p) (hjk : j ≤ k) :
   emultiplicity p (fixedDifferenceDivisor k j) ≤
     1 + emultiplicity p (k - j) := by
 have hn := prime_not_dvd_self_add_one hp
 have hmult := emultiplicity_le_emultiplicity_of_dvd_right
   (a := p) (fixedDifferenceDivisor_dvd_factored_value (p + 1) (by omega) hjk)
 rw [hp.emultiplicity_mul, hp.emultiplicity_pow, emultiplicity_eq_zero.mpr hn,
   mul_zero, zero_add] at hmult
 have hlift := Nat.emultiplicity_pow_sub_pow hp hodd
   (x := p + 1) (y := 1) (by simp) hn (k - j)
 simp only [one_pow, Nat.add_sub_cancel, hp.emultiplicity_self] at hlift
 rwa [hlift] at hmult
theorem five_power_sub_one_multiplicity (h : ℕ) :
   emultiplicity 2 (5 ^ h - 1 : ℕ) = 2 + emultiplicity 2 h := by
 have hpos : 0 < (5 : ℕ) ^ h := pow_pos (by decide) h
 have hlift := Int.two_pow_sub_pow' (x := 5) (y := 1) h (by decide) (by decide)
 have hfour : emultiplicity (2 : ℤ) (4 : ℤ) = 2 := by
   simpa using
     (emultiplicity_pow_self_of_prime Int.prime_two 2)
 have hnat : emultiplicity (2 : ℤ) (h : ℤ) = emultiplicity (2 : ℕ) h :=
   Int.natCast_emultiplicity 2 h
 have hleft :
     emultiplicity (2 : ℤ) ((5 : ℤ) ^ h - 1) =
       emultiplicity 2 (5 ^ h - 1 : ℕ) := by
   rw [← Int.natCast_emultiplicity 2 (5 ^ h - 1)]
   congr 1
   rw [Int.natCast_sub (by omega : 1 ≤ (5 : ℕ) ^ h), Int.natCast_pow]
   rfl
 rw [one_pow, show (5 : ℤ) - 1 = 4 by decide, hfour,
   hnat, hleft] at hlift
 exact hlift
theorem fixedDifferenceDivisor_two_multiplicity {k j : ℕ} (hjk : j ≤ k) :
   emultiplicity 2 (fixedDifferenceDivisor k j) ≤
     2 + emultiplicity 2 (k - j) := by
 have hmult := emultiplicity_le_emultiplicity_of_dvd_right
   (a := (2 : ℕ)) (fixedDifferenceDivisor_dvd_factored_value 5 (by decide) hjk)
 rw [Nat.prime_two.emultiplicity_mul, Nat.prime_two.emultiplicity_pow,
   emultiplicity_eq_zero.mpr (by decide : ¬(2 : ℕ) ∣ 5), mul_zero, zero_add,
   five_power_sub_one_multiplicity] at hmult
 exact hmult
theorem factorization_cast_eq_emultiplicity {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
   (n.factorization p : ℕ∞) = emultiplicity p n := by
 rw [Nat.factorization_def n hp]
 exact padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hn
theorem fixedDifferenceDivisor_factorization_le {p k j : ℕ}
   (hp : p.Prime) (hjk : j < k) :
   (fixedDifferenceDivisor k j).factorization p ≤
     (if p = 2 then 2 else 1) + (k - j).factorization p := by
 have hF := factorization_cast_eq_emultiplicity hp
   (Nat.ne_of_gt (fixedDifferenceDivisor_pos hjk))
 have hH := factorization_cast_eq_emultiplicity hp
   (by omega : k - j ≠ 0)
 by_cases ht : p = 2
 · subst p
   have hb := fixedDifferenceDivisor_two_multiplicity hjk.le
   rw [← hF, ← hH] at hb
   exact_mod_cast hb
 · have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left ht)
   have hb := fixedDifferenceDivisor_odd_multiplicity hp hodd hjk.le
   rw [← hF, ← hH] at hb
   simp only [ite_eq_right ht]
   exact_mod_cast hb
end E

namespace E
def shiftedPrimes (h : ℕ) : Finset ℕ :=
 (Finset.range (h + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ h)
def shiftedPrimeProduct (h : ℕ) : ℕ :=
 ∏ p ∈ shiftedPrimes h, p
theorem shiftedPrimeProduct_pos (h : ℕ) : 0 < shiftedPrimeProduct h := by
 apply Finset.prod_pos
 intro p hp
 exact (Finset.mem_filter.mp hp).2.1.pos
theorem prime_dvd_shiftedPrimeProduct {p h : ℕ}
   (hp : p.Prime) (hh : 0 < h) (hdiv : p - 1 ∣ h) :
   p ∣ shiftedPrimeProduct h := by
 have hle : p - 1 ≤ h := Nat.le_of_dvd hh hdiv
 have hmem : p ∈ shiftedPrimes h :=
   Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp.two_le; omega), hp, hdiv⟩
 exact Finset.dvd_prod_of_mem (fun p => p) hmem
theorem fixedDifferenceDivisor_dvd_shiftedPrimeBound {k j : ℕ} (hjk : j < k) :
   fixedDifferenceDivisor k j ∣
     2 * shiftedPrimeProduct (k - j) * (k - j) := by
 have hF : fixedDifferenceDivisor k j ≠ 0 := Nat.ne_of_gt (fixedDifferenceDivisor_pos hjk)
 have hH : k - j ≠ 0 := by omega
 have hD : shiftedPrimeProduct (k - j) ≠ 0 :=
   Nat.ne_of_gt (shiftedPrimeProduct_pos _)
 have h2D : 2 * shiftedPrimeProduct (k - j) ≠ 0 := mul_ne_zero (by decide) hD
 apply (Nat.factorization_le_iff_dvd hF (mul_ne_zero h2D hH)).mp
 intro p
 by_cases hp : p.Prime
 · by_cases hpf : p ∣ fixedDifferenceDivisor k j
   · have hpd : p ∣ shiftedPrimeProduct (k - j) :=
       prime_dvd_shiftedPrimeProduct hp (by omega)
         (prime_sub_one_dvd_of_fixedDifferenceDivisor hp hjk.le hpf)
     have hDp : 1 ≤ (shiftedPrimeProduct (k - j)).factorization p :=
       Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hD hpd)
     have hb := fixedDifferenceDivisor_factorization_le hp hjk
     have hprod :
         (2 * shiftedPrimeProduct (k - j) * (k - j)).factorization p =
         (2 : ℕ).factorization p + (shiftedPrimeProduct (k - j)).factorization p +
           (k - j).factorization p := by
       simp only [Nat.factorization_mul h2D hH,
         Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hD, Finsupp.add_apply]
     rw [hprod]
     by_cases hp2 : p = 2
     · subst p
       rw [Nat.prime_two.factorization_self]
       change (fixedDifferenceDivisor k j).factorization 2 ≤
         2 + (k - j).factorization 2 at hb
       omega
     · simp only [ite_eq_right hp2] at hb
       omega
   · rw [Nat.factorization_eq_zero_of_not_dvd hpf]
     exact Nat.zero_le _
 · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
   exact Nat.zero_le _
theorem reductionModulus_dvd_shiftedPrimeBound (k d : ℕ) (hd : d < k) :
   reductionModulus k d ∣
     ∏ i ∈ Finset.range d,
       2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) := by
 apply (reductionModulus_dvd_fixedProduct k d hd).trans
 apply Finset.prod_dvd_prod_of_dvd
 intro i hi
 exact fixedDifferenceDivisor_dvd_shiftedPrimeBound (by
   have := Finset.mem_range.mp hi
   omega)
end E

namespace E
open Finset
def prouhetBlock (M d : ℕ) (i : ZMod M) (n : ℕ) : ℕ :=
 i.val * M ^ (d + 1) + n
noncomputable def prouhetFamily (M : ℕ) [NeZero M] : ℕ → ZMod M → Finset ℕ
 | 0, r => {r.val}
 | d + 1, r => univ.biUnion fun i =>
     (prouhetFamily M d (r - i)).image (prouhetBlock M d i)
theorem prouhetBlock_injective (M d : ℕ) (i : ZMod M) :
   Function.Injective (prouhetBlock M d i) := by
 intro a b h
 exact Nat.add_left_cancel h
theorem prouhetBlock_unique {M d : ℕ} [NeZero M] {i j : ZMod M} {a b : ℕ}
   (ha : a < M ^ (d + 1)) (hb : b < M ^ (d + 1))
   (h : prouhetBlock M d i a = prouhetBlock M d j b) : i = j ∧ a = b := by
 have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
 have hL : 0 < M ^ (d + 1) := pow_pos hM _
 have hdiv := congrArg (fun n => n / M ^ (d + 1)) h
 have hval : i.val = j.val := by
   simpa only [prouhetBlock, Nat.mul_comm i.val, Nat.mul_comm j.val,
     Nat.mul_add_div hL, Nat.div_eq_of_lt ha,
     Nat.div_eq_of_lt hb, Nat.add_zero] using hdiv
 have hij : i = j := ZMod.val_injective M hval
 subst j
 exact ⟨rfl, Nat.add_left_cancel h⟩
theorem prouhetFamily_lt {M : ℕ} [NeZero M] (d : ℕ) (r : ZMod M)
   {n : ℕ} (hn : n ∈ prouhetFamily M d r) : n < M ^ (d + 1) := by
 induction d generalizing r n with
 | zero =>
   have heq : n = r.val := by simpa only [prouhetFamily, mem_singleton] using hn
   simpa only [heq, zero_add, pow_one] using ZMod.val_lt r
 | succ d ih =>
   obtain ⟨i, _, hni⟩ := mem_biUnion.mp hn
   obtain ⟨a, ha, rfl⟩ := mem_image.mp hni
   have haL := ih (r - i) ha
   have hi : i.val + 1 ≤ M := ZMod.val_lt i
   have hle := Nat.mul_le_mul_right (M ^ (d + 1)) hi
   calc
     prouhetBlock M d i a < (i.val + 1) * M ^ (d + 1) := by
       dsimp only [prouhetBlock]
       rw [Nat.add_mul, one_mul]
       exact Nat.add_lt_add_left haL _
     _ ≤ M * M ^ (d + 1) := hle
     _ = M ^ (d + 1 + 1) := by ring
theorem prouhetFamily_unique {M : ℕ} [NeZero M] (d : ℕ) {r s : ZMod M}
   {n : ℕ} (hr : n ∈ prouhetFamily M d r) (hs : n ∈ prouhetFamily M d s) :
   r = s := by
 induction d generalizing r s n with
 | zero =>
   have hrn : n = r.val := by simpa only [prouhetFamily, mem_singleton] using hr
   have hsn : n = s.val := by simpa only [prouhetFamily, mem_singleton] using hs
   exact ZMod.val_injective M (hrn.symm.trans hsn)
 | succ d ih =>
   obtain ⟨i, _, hni⟩ := mem_biUnion.mp hr
   obtain ⟨j, _, hnj⟩ := mem_biUnion.mp hs
   obtain ⟨a, ha, hna⟩ := mem_image.mp hni
   obtain ⟨b, hb, hnb⟩ := mem_image.mp hnj
   obtain ⟨hij, hab⟩ := prouhetBlock_unique
     (prouhetFamily_lt d _ ha) (prouhetFamily_lt d _ hb) (hna.trans hnb.symm)
   subst j
   subst b
   have hrs := ih ha hb
   exact sub_left_inj.mp hrs
theorem prouhetFamily_disjoint {M : ℕ} [NeZero M] (d : ℕ) {r s : ZMod M}
   (hrs : r ≠ s) : Disjoint (prouhetFamily M d r) (prouhetFamily M d s) := by
 apply disjoint_left.mpr
 intro n hn hs
 exact hrs (prouhetFamily_unique d hn hs)
theorem prouhetFamily_zero_mem {M : ℕ} [NeZero M] (d : ℕ) :
   0 ∈ prouhetFamily M d 0 := by
 induction d with
 | zero => simp [prouhetFamily]
 | succ d ih =>
   apply mem_biUnion.mpr
   refine ⟨0, mem_univ _, ?_⟩
   apply mem_image.mpr
   exact ⟨0, by simpa using ih, by simp [prouhetBlock]⟩
theorem prouhet_block_disjoint {M d : ℕ} [NeZero M] (r : ZMod M)
   {i j : ZMod M} (hij : i ≠ j) :
   Disjoint ((prouhetFamily M d (r - i)).image (prouhetBlock M d i))
     ((prouhetFamily M d (r - j)).image (prouhetBlock M d j)) := by
 apply disjoint_left.mpr
 intro n hn hm
 obtain ⟨a, ha, hna⟩ := mem_image.mp hn
 obtain ⟨b, hb, hnb⟩ := mem_image.mp hm
 exact hij (prouhetBlock_unique (prouhetFamily_lt d _ ha)
   (prouhetFamily_lt d _ hb) (hna.trans hnb.symm)).1
theorem sum_prouhetFamily_succ {M : ℕ} [NeZero M] (d : ℕ) (r : ZMod M)
   (f : ℕ → ℕ) :
   ∑ n ∈ prouhetFamily M (d + 1) r, f n =
     ∑ i : ZMod M, ∑ n ∈ prouhetFamily M d (r - i), f (prouhetBlock M d i n) := by
 classical
 rw [prouhetFamily, sum_biUnion]
 · apply sum_congr rfl
   intro i _
   exact sum_image (fun _ _ _ _ h => prouhetBlock_injective M d i h)
 · intro i _ j _ hij
   exact prouhet_block_disjoint r hij
def powerMoment (S : Finset ℕ) (j : ℕ) : ℕ := ∑ n ∈ S, n ^ j
theorem sum_shift_power (S : Finset ℕ) (t j : ℕ) :
   (∑ n ∈ S, (n + t) ^ j) = powerMoment S j +
     ∑ u ∈ range j, t ^ (j - u) * j.choose u * powerMoment S u := by
 calc
   (∑ n ∈ S, (n + t) ^ j) =
       ∑ u ∈ range (j + 1), t ^ (j - u) * j.choose u * powerMoment S u := by
     simp_rw [add_pow]
     rw [sum_comm]
     apply sum_congr rfl
     intro u _
     rw [powerMoment, mul_sum]
     apply sum_congr rfl
     intro n _
     simp only [Nat.cast_id]
     ring
   _ = _ := by
     rw [sum_range_succ]
     simp only [Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
     exact Nat.add_comm _ _
theorem sum_sub_color {M : ℕ} [NeZero M] (r : ZMod M) (f : ZMod M → ℕ) :
   (∑ i : ZMod M, f (r - i)) = ∑ i : ZMod M, f i := by
 let e : ZMod M ≃ ZMod M :=
   { toFun := fun i => r - i
     invFun := fun i => r - i
     left_inv := fun i => by simp
     right_inv := fun i => by simp }
 exact Equiv.sum_comp e f
theorem prouhetFamily_moment_step {M : ℕ} [NeZero M] (d j : ℕ) (r : ZMod M)
   (h : ∀ u < j, ∀ c : ZMod M,
     powerMoment (prouhetFamily M d c) u = powerMoment (prouhetFamily M d 0) u) :
   powerMoment (prouhetFamily M (d + 1) r) j =
     (∑ c : ZMod M, powerMoment (prouhetFamily M d c) j) +
     ∑ i : ZMod M, ∑ u ∈ range j,
       (i.val * M ^ (d + 1)) ^ (j - u) * j.choose u *
         powerMoment (prouhetFamily M d 0) u := by
 rw [powerMoment, sum_prouhetFamily_succ]
 have hterm (i : ZMod M) :
     (∑ n ∈ prouhetFamily M d (r - i), (prouhetBlock M d i n) ^ j) =
       powerMoment (prouhetFamily M d (r - i)) j +
       ∑ u ∈ range j, (i.val * M ^ (d + 1)) ^ (j - u) * j.choose u *
         powerMoment (prouhetFamily M d 0) u := by
   simp only [prouhetBlock, Nat.add_comm (i.val * M ^ (d + 1))]
   rw [sum_shift_power]
   congr 1
   apply sum_congr rfl
   intro u hu
   rw [h u (mem_range.mp hu)]
 simp_rw [hterm]
 rw [sum_add_distrib, sum_sub_color r (fun c => powerMoment (prouhetFamily M d c) j)]
theorem prouhetFamily_moment_eq {M : ℕ} [NeZero M] (d : ℕ) (r s : ZMod M)
   (j : ℕ) (hj : j ≤ d) :
   powerMoment (prouhetFamily M d r) j = powerMoment (prouhetFamily M d s) j := by
 induction d generalizing r s j with
 | zero =>
   have hj0 : j = 0 := by omega
   simp [hj0, powerMoment, prouhetFamily]
 | succ d ih =>
   have hlower : ∀ u < j, ∀ c : ZMod M,
       powerMoment (prouhetFamily M d c) u = powerMoment (prouhetFamily M d 0) u := by
     intro u hu c
     exact ih c 0 u (by omega)
   rw [prouhetFamily_moment_step d j r hlower,
     prouhetFamily_moment_step d j s hlower]
noncomputable def oddProuhetFamily (M : ℕ) [NeZero M] (d : ℕ) (r : ZMod M) : Finset ℕ :=
 (prouhetFamily M d r).image fun n => 2 * n + 1
theorem oddProuhet_positive_odd {M d : ℕ} [NeZero M] (r : ZMod M)
   {b : ℕ} (hb : b ∈ oddProuhetFamily M d r) : 0 < b ∧ Odd b := by
 obtain ⟨n, _, rfl⟩ := mem_image.mp hb
 exact ⟨by omega, n, rfl⟩
theorem oddProuhet_disjoint {M d : ℕ} [NeZero M] {r s : ZMod M} (h : r ≠ s) :
   Disjoint (oddProuhetFamily M d r) (oddProuhetFamily M d s) := by
 apply disjoint_left.mpr
 intro b hbr hbs
 obtain ⟨n, hn, hnb⟩ := mem_image.mp hbr
 obtain ⟨m, hm, hmb⟩ := mem_image.mp hbs
 have hnm : n = m := by omega
 subst m
 exact h (prouhetFamily_unique d hn hm)
theorem oddProuhet_moment_expansion {M d : ℕ} [NeZero M] (r : ZMod M) (j : ℕ) :
   powerMoment (oddProuhetFamily M d r) j =
     ∑ u ∈ range (j + 1), 2 ^ u * j.choose u * powerMoment (prouhetFamily M d r) u := by
 classical
 rw [powerMoment, oddProuhetFamily, sum_image]
 · simp_rw [add_pow, mul_pow, one_pow, mul_one]
   rw [sum_comm]
   apply sum_congr rfl
   intro u _
   rw [powerMoment, mul_sum]
   apply sum_congr rfl
   intro n _
   simp only [Nat.cast_id]
   ring
 · intro a _ b _ h
   dsimp only at h
   omega
theorem oddProuhet_moment_eq {M : ℕ} [NeZero M] (d : ℕ) (r s : ZMod M)
   (j : ℕ) (hj : j ≤ d) :
   powerMoment (oddProuhetFamily M d r) j =
     powerMoment (oddProuhetFamily M d s) j := by
 rw [oddProuhet_moment_expansion, oddProuhet_moment_expansion]
 apply sum_congr rfl
 intro u hu
 rw [prouhetFamily_moment_eq d r s u (by have := mem_range.mp hu; omega)]
theorem oddProuhet_one_mem {M d : ℕ} [NeZero M] :
   1 ∈ oddProuhetFamily M d 0 := by
 apply mem_image.mpr
 exact ⟨0, prouhetFamily_zero_mem d, by simp⟩
theorem exists_disjoint_odd_equal_powers (M k : ℕ) [NeZero M] :
   ∃ s : ℕ, 0 < s ∧ ∃ F : ZMod M → Finset ℕ,
     (∀ r b, b ∈ F r → 0 < b ∧ Odd b) ∧
     (∀ r t, r ≠ t → Disjoint (F r) (F t)) ∧
     (∀ r, ∑ b ∈ F r, b ^ k = s) := by
 refine ⟨powerMoment (oddProuhetFamily M k 0) k, ?_, oddProuhetFamily M k,
   fun r b hb => oddProuhet_positive_odd r hb, fun r t h => oddProuhet_disjoint h, ?_⟩
 · have hle : 1 ^ k ≤ powerMoment (oddProuhetFamily M k 0) k :=
     single_le_sum (f := fun b => b ^ k) (fun _ _ => Nat.zero_le _) oddProuhet_one_mem
   have : 1 ≤ powerMoment (oddProuhetFamily M k 0) k := by simpa only [one_pow] using hle
   omega
 · intro r
   exact oddProuhet_moment_eq k r 0 k le_rfl
end E

namespace E
def representedUpTo (k B m : ℕ) : Prop :=
 ∃ S : Finset ℕ, (∀ b ∈ S, 0 < b ∧ b ≤ B) ∧ ∑ b ∈ S, b ^ k = m
theorem representedUpTo_represented {k B m : ℕ} (h : representedUpTo k B m) :
   represented k m := by
 obtain ⟨S, hS, hs⟩ := h
 exact ⟨S, fun b hb => (hS b hb).1, hs⟩
theorem representedUpTo_mono {k B C m : ℕ} (h : representedUpTo k B m)
   (hBC : B ≤ C) : representedUpTo k C m := by
 obtain ⟨S, hS, hs⟩ := h
 exact ⟨S, fun b hb => ⟨(hS b hb).1, (hS b hb).2.trans hBC⟩, hs⟩
theorem representedUpTo_add_next {k B m : ℕ} (h : representedUpTo k B m) :
   representedUpTo k (B + 1) (m + (B + 1) ^ k) := by
 classical
 obtain ⟨S, hS, hs⟩ := h
 have hnot : B + 1 ∉ S := by
   intro hb
   have := (hS (B + 1) hb).2
   omega
 refine ⟨insert (B + 1) S, ?_, ?_⟩
 · intro b hb
   rcases Finset.mem_insert.mp hb with rfl | hb
   · exact ⟨Nat.succ_pos B, le_rfl⟩
   · exact ⟨(hS b hb).1, (hS b hb).2.trans (Nat.le_succ B)⟩
 · rw [Finset.sum_insert hnot, hs, Nat.add_comm]
def representedInterval (k B a L : ℕ) : Prop :=
 ∀ m : ℕ, a ≤ m → m ≤ a + L → representedUpTo k B m
theorem representedInterval_add_next {k B a L : ℕ}
   (h : representedInterval k B a L) (hcoin : (B + 1) ^ k ≤ L + 1) :
   representedInterval k (B + 1) a (L + (B + 1) ^ k) := by
 intro m hma hmL
 by_cases hmold : m ≤ a + L
 · exact representedUpTo_mono (h m hma hmold) (Nat.le_succ B)
 · have hcm : (B + 1) ^ k ≤ m := by omega
   have hlo : a ≤ m - (B + 1) ^ k := by omega
   have hhi : m - (B + 1) ^ k ≤ a + L := by omega
   have hnew := representedUpTo_add_next (h (m - (B + 1) ^ k) hlo hhi)
   simpa only [Nat.sub_add_cancel hcm] using hnew
theorem succ_pow_mul_sub_le (k b : ℕ) (hk : k ≤ b) :
   (b + 1) ^ k * (b - k) ≤ b ^ (k + 1) := by
 induction k with
 | zero => simp
 | succ k ih =>
   have hprev := ih (by omega : k ≤ b)
   have hstep : b - k = b - (k + 1) + 1 := by omega
   have hfactor : (b + 1) * (b - (k + 1)) ≤ b * (b - k) := by
     rw [hstep]
     nlinarith [Nat.sub_le b (k + 1)]
   calc
     (b + 1) ^ (k + 1) * (b - (k + 1)) =
         (b + 1) ^ k * ((b + 1) * (b - (k + 1))) := by ring
     _ ≤ (b + 1) ^ k * (b * (b - k)) :=
       Nat.mul_le_mul_left _ hfactor
     _ = b * ((b + 1) ^ k * (b - k)) := by ring
     _ ≤ b * b ^ (k + 1) := Nat.mul_le_mul_left b hprev
     _ = b ^ (k + 1 + 1) := by ring
theorem next_power_le_twice {k b : ℕ} (hb : 0 < b) (hk : 2 * k ≤ b) :
   (b + 1) ^ k ≤ 2 * b ^ k := by
 have hprev := succ_pow_mul_sub_le k b (by omega)
 have hfactor : b ≤ 2 * (b - k) := by omega
 have hmul := Nat.mul_le_mul_left ((b + 1) ^ k) hfactor
 have hbound : (b + 1) ^ k * b ≤ (2 * b ^ k) * b := by
   rw [pow_succ] at hprev
   nlinarith
 by_contra h
 have hstrict := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) hb
 exact (Nat.not_lt_of_ge hbound) hstrict
def tailLength (k B L n : ℕ) : ℕ :=
 L + ∑ i ∈ Finset.range n, (B + i + 1) ^ k
theorem tailLength_zero (k B L : ℕ) : tailLength k B L 0 = L := by
 simp [tailLength]
theorem tailLength_succ (k B L n : ℕ) :
   tailLength k B L (n + 1) = tailLength k B L n + (B + n + 1) ^ k := by
 simp [tailLength, Finset.sum_range_succ, Nat.add_assoc]
theorem tailInterval_invariant {k B a L : ℕ}
   (hI : representedInterval k B a L)
   (hL : (B + 1) ^ k ≤ L) (hB : 2 * k ≤ B + 1) (n : ℕ) :
   representedInterval k (B + n) a (tailLength k B L n) ∧
     (B + n + 1) ^ k ≤ tailLength k B L n ∧ n ≤ tailLength k B L n := by
 induction n with
 | zero =>
   simpa only [Nat.add_zero, tailLength_zero] using
     And.intro hI (And.intro hL (Nat.zero_le L))
 | succ n ih =>
   obtain ⟨hIn, hLn, hnn⟩ := ih
   have hcoin : 0 < (B + n + 1) ^ k := pow_pos (by omega) k
   have hnext : (B + n + 1 + 1) ^ k ≤ 2 * (B + n + 1) ^ k :=
     next_power_le_twice (by omega) (by omega)
   have hInext := representedInterval_add_next hIn (hLn.trans (Nat.le_succ _))
   rw [tailLength_succ]
   refine ⟨?_, ?_, ?_⟩
   · simpa only [Nat.add_assoc] using hInext
   · have hsum : 2 * (B + n + 1) ^ k ≤
         tailLength k B L n + (B + n + 1) ^ k := by omega
     simpa only [Nat.add_assoc] using hnext.trans hsum
   · omega
theorem threshold_of_representedInterval {k B a L : ℕ} (hk : 0 < k)
   (hI : representedInterval k B a L)
   (hL : (B + 1) ^ k ≤ L) (hB : 2 * k ≤ B + 1) :
   a ∈ thresholds (kthPowers k) := by
 intro m hma
 obtain ⟨hIm, _, hmL⟩ := tailInterval_invariant hI hL hB m
 have hrep : representedUpTo k (B + m) m :=
   hIm m hma (by omega)
 exact (represented_iff_mem_subsetSums hk).mp (representedUpTo_represented hrep)
theorem exists_least_threshold_of_threshold {A : Set ℕ} {a : ℕ}
   (ha : a ∈ thresholds A) : ∃ b : ℕ, IsLeast (thresholds A) b := by
 classical
 have hex : ∃ b : ℕ, b ∈ thresholds A := ⟨a, ha⟩
 exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hb => Nat.find_min' hex hb⟩
theorem exists_least_threshold_of_representedInterval {k B a L : ℕ} (hk : 0 < k)
   (hI : representedInterval k B a L)
   (hL : (B + 1) ^ k ≤ L) (hB : 2 * k ≤ B + 1) :
   ∃ b : ℕ, IsLeast (thresholds (kthPowers k)) b :=
 exists_least_threshold_of_threshold (threshold_of_representedInterval hk hI hL hB)
end E

namespace E
open Finset
structure OddPowerPacket (k : ℕ) where
 total : ℕ
 total_pos : 0 < total
 bases : ℕ → Finset ℕ
 positive_odd : ∀ i < 2 ^ k, ∀ b ∈ bases i, 0 < b ∧ Odd b
 disjoint : ∀ i < 2 ^ k, ∀ j < 2 ^ k, i ≠ j → Disjoint (bases i) (bases j)
 sum_eq : ∀ i < 2 ^ k, ∑ b ∈ bases i, b ^ k = total
theorem exists_oddPowerPacket (k : ℕ) : Nonempty (OddPowerPacket k) := by
 let : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
 obtain ⟨s, hs, F, hpos, hdis, hsum⟩ := exists_disjoint_odd_equal_powers (2 ^ k) k
 refine ⟨⟨s, hs, fun i => F (i : ZMod (2 ^ k)), ?_, ?_, ?_⟩⟩
 · intro i _ b hb
   exact hpos _ b hb
 · intro i hi j hj hij
   apply hdis
   intro heq
   have hv := congrArg ZMod.val heq
   simp only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
   exact hij hv
 · intro i _
   exact hsum _
theorem OddPowerPacket.base_le_total {k : ℕ} (P : OddPowerPacket k) (hk : 0 < k)
   {i b : ℕ} (hi : i < 2 ^ k) (hb : b ∈ P.bases i) : b ≤ P.total := by
 have hle : b ^ k ≤ ∑ a ∈ P.bases i, a ^ k :=
   single_le_sum (f := fun a => a ^ k) (fun _ _ => Nat.zero_le _) hb
 rw [P.sum_eq i hi] at hle
 exact (le_self_pow (by have := (P.positive_odd i hi b hb).1; omega) (Nat.ne_of_gt hk)).trans hle
noncomputable def OddPowerPacket.digitBases {k : ℕ} (P : OddPowerPacket k) (r : ℕ) :
   Finset ℕ := (range r).biUnion P.bases
theorem OddPowerPacket.digit_properties {k : ℕ} (P : OddPowerPacket k) (hk : 0 < k)
   {r : ℕ} (hr : r ≤ 2 ^ k) :
   (∀ b ∈ P.digitBases r, 0 < b ∧ Odd b ∧ b ≤ P.total) ∧
     ∑ b ∈ P.digitBases r, b ^ k = r * P.total := by
 constructor
 · intro b hb
   obtain ⟨i, hi, hb⟩ := mem_biUnion.mp hb
   have hiB : i < 2 ^ k := (mem_range.mp hi).trans_le hr
   exact ⟨(P.positive_odd i hiB b hb).1, (P.positive_odd i hiB b hb).2,
     P.base_le_total hk hiB hb⟩
 · rw [OddPowerPacket.digitBases, sum_biUnion]
   · simpa only [card_range] using
       (sum_const_nat (s := range r) (m := P.total)
         (fun i hi => P.sum_eq i ((mem_range.mp hi).trans_le hr)))
   · intro i hi j hj hij
     exact P.disjoint i ((mem_range.mp hi).trans_le hr)
       j ((mem_range.mp hj).trans_le hr) hij
def oddControlledRepresentation (k s m : ℕ) : Prop :=
 ∃ S : Finset ℕ, (∀ b ∈ S, 0 < b ∧ (Odd b → b ≤ s)) ∧ ∑ b ∈ S, b ^ k = m
theorem oddControlledRepresentation_zero (k s : ℕ) : oddControlledRepresentation k s 0 := by
 exact ⟨∅, by simp, by simp⟩
theorem oddControlledRepresentation_scaled_add {k s m t : ℕ}
   (h : oddControlledRepresentation k s m) {D : Finset ℕ}
   (hD : ∀ b ∈ D, 0 < b ∧ Odd b ∧ b ≤ s) (hDt : ∑ b ∈ D, b ^ k = t) :
   oddControlledRepresentation k s (2 ^ k * m + t) := by
 classical
 obtain ⟨S, hS, hs⟩ := h
 let T := S.image (fun b => 2 * b)
 have hT : ∀ b ∈ T, 0 < b ∧ ¬ Odd b := by
   intro b hb
   obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
   exact ⟨Nat.mul_pos (by decide) (hS a ha).1,
     Nat.not_odd_iff_even.mpr ⟨a, by omega⟩⟩
 have hdis : Disjoint T D := by
   apply disjoint_left.mpr
   intro b hb hd
   exact (hT b hb).2 (hD b hd).2.1
 refine ⟨T ∪ D, ?_, ?_⟩
 · intro b hb
   rcases mem_union.mp hb with hb | hb
   · exact ⟨(hT b hb).1, fun ho => False.elim ((hT b hb).2 ho)⟩
   · exact ⟨(hD b hb).1, fun _ => (hD b hb).2.2⟩
 · rw [sum_union hdis, hDt]
   congr 1
   rw [show T = S.image (fun b => 2 * b) from rfl, sum_image]
   · simp_rw [mul_pow]
     rw [← mul_sum, hs]
   · intro a _ b _ heq
     exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
theorem OddPowerPacket.represents_multiples {k : ℕ} (P : OddPowerPacket k)
   (hk : 0 < k) (m : ℕ) : oddControlledRepresentation k P.total (m * P.total) := by
 induction m using Nat.strong_induction_on with
 | ind m ih =>
   by_cases hm : m = 0
   · subst m
     simpa only [zero_mul] using oddControlledRepresentation_zero k P.total
   have hB : 1 < 2 ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by decide)
   have hq : m / 2 ^ k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hB
   have hr : m % 2 ^ k ≤ 2 ^ k := (Nat.mod_lt m (by positivity)).le
   obtain ⟨hD, hsD⟩ := P.digit_properties hk hr
   have hrep := oddControlledRepresentation_scaled_add (ih _ hq) hD hsD
   have heq : 2 ^ k * (m / 2 ^ k * P.total) + m % 2 ^ k * P.total = m * P.total := by
     calc
       _ = (m % 2 ^ k + 2 ^ k * (m / 2 ^ k)) * P.total := by ring
       _ = _ := by rw [Nat.mod_add_div]
   rwa [heq] at hrep
def correctionBase (s i : ℕ) : ℕ := 2 * (s * (i + 1)) + 1
theorem correctionBase_injective {s : ℕ} (hs : 0 < s) :
   Function.Injective (correctionBase s) := by
 intro i j h
 have hprod : s * (i + 1) = s * (j + 1) := by
   dsimp only [correctionBase] at h
   omega
 have := Nat.eq_of_mul_eq_mul_left hs hprod
 omega
theorem correctionBase_odd_large (s i : ℕ) :
   Odd (correctionBase s i) ∧ s < correctionBase s i := by
 have hle : s ≤ s * (i + 1) := by
   calc
     s = s * 1 := by simp
     _ ≤ s * (i + 1) := Nat.mul_le_mul_left s (by omega)
 exact ⟨⟨s * (i + 1), rfl⟩, by dsimp [correctionBase]; omega⟩
def correctionSum (k s r : ℕ) : ℕ := ∑ i ∈ range r, correctionBase s i ^ k
noncomputable def correctionSet (s r : ℕ) : Finset ℕ :=
 (range r).image (correctionBase s)
theorem correctionSum_eq_set {s : ℕ} (hs : 0 < s) (k r : ℕ) :
   ∑ b ∈ correctionSet s r, b ^ k = correctionSum k s r := by
 classical
 rw [correctionSet, sum_image]
 · rfl
 · intro _ _ _ _ h
   exact correctionBase_injective hs h
theorem correctionSum_mono (k s : ℕ) {r t : ℕ} (hrt : r ≤ t) :
   correctionSum k s r ≤ correctionSum k s t := by
 apply sum_le_sum_of_subset_of_nonneg (range_mono hrt)
 intro i _ _
 exact Nat.zero_le _
theorem correctionSum_modEq (k s r : ℕ) : Nat.ModEq s (correctionSum k s r) r := by
 have hbase (i : ℕ) : Nat.ModEq s (correctionBase s i) 1 := by
   dsimp only [Nat.ModEq, correctionBase]
   simp [Nat.add_mod, Nat.mul_mod]
 have hsum := Nat.ModEq.sum (s := range r) (fun i _ => (hbase i).pow k)
 simpa only [correctionSum, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
   Nat.cast_id] using hsum
theorem OddPowerPacket.threshold {k : ℕ} (P : OddPowerPacket k) (hk : 0 < k) :
   correctionSum k P.total P.total ∈ thresholds (kthPowers k) := by
 intro m hm
 let r := m % P.total
 have hrs : r ≤ P.total := (Nat.mod_lt m P.total_pos).le
 have hcm : correctionSum k P.total r ≤ m := (correctionSum_mono k P.total hrs).trans hm
 have hcong : Nat.ModEq P.total (correctionSum k P.total r) m :=
   (correctionSum_modEq k P.total r).trans (Nat.mod_modEq m P.total)
 obtain ⟨q, hq⟩ := hcong.dvd'
 obtain ⟨S, hS, hs⟩ := P.represents_multiples hk q
 have hdis : Disjoint S (correctionSet P.total r) := by
   apply disjoint_left.mpr
   intro b hb hc
   obtain ⟨i, _, rfl⟩ := mem_image.mp hc
   have hlarge := correctionBase_odd_large P.total i
   exact (Nat.not_lt_of_ge ((hS _ hb).2 hlarge.1)) hlarge.2
 apply (represented_iff_mem_subsetSums hk).mp
 refine ⟨S ∪ correctionSet P.total r, ?_, ?_⟩
 · intro b hb
   rcases mem_union.mp hb with hb | hb
   · exact (hS b hb).1
   · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
     exact lt_trans P.total_pos (correctionBase_odd_large P.total i).2
 · rw [sum_union hdis, hs, correctionSum_eq_set P.total_pos]
   have hq' : q * P.total = m - correctionSum k P.total r := by
     rw [Nat.mul_comm, ← hq]
   rw [hq', Nat.sub_add_cancel hcm]
theorem exists_least_powerThreshold (k : ℕ) (hk : 0 < k) :
   ∃ b : ℕ, IsLeast (thresholds (kthPowers k)) b := by
 obtain ⟨P⟩ := exists_oddPowerPacket k
 exact exists_least_threshold_of_threshold (P.threshold hk)
noncomputable def leastPowerThreshold (k : ℕ) : ℕ := by
 classical
 exact if hk : 0 < k then Nat.find (exists_least_powerThreshold k hk) else 0
theorem leastPowerThreshold_spec (k : ℕ) (hk : 0 < k) :
   IsLeast (thresholds (kthPowers k)) (leastPowerThreshold k) := by
 classical
 rw [leastPowerThreshold, dite_eq_left hk]
 exact Nat.find_spec (exists_least_powerThreshold k hk)
theorem intended_of_late_powerThreshold_inversions
   (hinv : ∀ B : ℕ, ∃ j k : ℕ,
     B ≤ j ∧ j ≤ k ∧ leastPowerThreshold k < leastPowerThreshold j) :
   IntendedStatement :=
 intended_of_thresholds_and_late_inversions leastPowerThreshold leastPowerThreshold_spec hinv
end E

namespace E
theorem prime_product_ge_two_pow_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
   2 ^ P.card ≤ ∏ p ∈ P, p := by
 calc
   2 ^ P.card = ∏ _p ∈ P, (2 : ℕ) := by simp
   _ ≤ _ := Finset.prod_le_prod (fun p hp => (hP p hp).two_le)
theorem sqrt_prime_product_ge_two_pow_half (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
   2 ^ (P.card / 2) ≤ Nat.sqrt (∏ p ∈ P, p) := by
 apply Nat.le_sqrt.mpr
 rw [← pow_two]
 calc
   (2 ^ (P.card / 2)) ^ 2 = 2 ^ (2 * (P.card / 2)) := by rw [← pow_mul, Nat.mul_comm]
   _ ≤ 2 ^ P.card := Nat.pow_le_pow_right (by decide) (by omega)
   _ ≤ _ := prime_product_ge_two_pow_card P hP
theorem power_lt_sqrt_power_sub (Q t : ℕ) (hQ : 9 ≤ Q) (ht : 2 ≤ t) :
   (Nat.sqrt Q + 1) ^ t < (Nat.sqrt Q + 1) ^ (t + 1) - Q := by
 let x := Nat.sqrt Q + 1
 have hx : 2 ≤ x := by
   have hs : 3 ≤ Nat.sqrt Q := Nat.le_sqrt.mpr (by simpa using hQ)
   dsimp only [x]
   omega
 have hQx : Q < x ^ 2 := Nat.lt_succ_sqrt' Q
 have hp : x ^ 2 ≤ x ^ t := Nat.pow_le_pow_right (by omega) ht
 have hm : 2 * x ^ t ≤ x ^ (t + 1) := by
   rw [pow_succ]
   nlinarith
 change x ^ t < x ^ (t + 1) - Q
 omega
theorem two_pow_prime_count_lt_threshold (P : Finset ℕ) (t : ℕ) (ht : 2 ≤ t)
   (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p - 1 ∣ t) (hcard : 4 ≤ P.card) :
   2 ^ ((P.card / 2) * t) < leastPowerThreshold (t + 1) := by
 have hQ : 9 ≤ ∏ p ∈ P, p := by
   have hprod := prime_product_ge_two_pow_card P hP
   have hp : 2 ^ 4 ≤ 2 ^ P.card := Nat.pow_le_pow_right (by decide) hcard
   norm_num at hp
   omega
 have hlower := threshold_lower_bound_from_shifted_primes P t (leastPowerThreshold (t + 1))
   (by omega) hP hdiv hQ (leastPowerThreshold_spec (t + 1) (by omega)).1
 have hpow := power_lt_sqrt_power_sub (∏ p ∈ P, p) t hQ ht
 have hroot := sqrt_prime_product_ge_two_pow_half P hP
 have hcompare : 2 ^ ((P.card / 2) * t) ≤ (Nat.sqrt (∏ p ∈ P, p) + 1) ^ t := by
   rw [pow_mul]
   exact Nat.pow_le_pow_left (by omega) t
 exact hcompare.trans_lt (hpow.trans hlower)
theorem log_threshold_lower_of_prime_count (P : Finset ℕ) (t : ℕ) (ht : 2 ≤ t)
   (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p - 1 ∣ t) (hcard : 4 ≤ P.card) :
   ((P.card / 2 : ℕ) : ℝ) * (t : ℝ) * Real.log 2 <
     Real.log (leastPowerThreshold (t + 1) : ℝ) := by
 have h := two_pow_prime_count_lt_threshold P t ht hP hdiv hcard
 have hr : (2 : ℝ) ^ ((P.card / 2) * t) < (leastPowerThreshold (t + 1) : ℝ) := by exact_mod_cast h
 have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ ((P.card / 2) * t)) hr
 simpa only [Real.log_pow, Nat.cast_mul] using hl
theorem shifted_prime_log_threshold_lower (t : ℕ) (ht : 2 ≤ t)
   (hcard : 4 ≤ (shiftedPrimes t).card) :
   (((shiftedPrimes t).card / 2 : ℕ) : ℝ) * (t : ℝ) * Real.log 2 <
     Real.log (leastPowerThreshold (t + 1) : ℝ) :=
 log_threshold_lower_of_prime_count (shiftedPrimes t) t ht
   (fun _p hp => (Finset.mem_filter.mp hp).2.1)
   (fun _p hp => (Finset.mem_filter.mp hp).2.2) hcard
end E

namespace E
open Finset Polynomial
noncomputable def geometricNat (n : ℕ) : ℕ[X] := ∑ j ∈ range n, X ^ j
noncomputable def flatQuotientNat (N : ℕ) (a : ℕ → ℕ) : ℕ[X] :=
 ∏ i ∈ range N, geometricNat (i + 1) ^ a i
noncomputable def flatQuotient (N : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
 (flatQuotientNat N a).map (Nat.castRingHom ℤ)
noncomputable def flatPolynomial (N : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
 ∏ i ∈ range N, (1 - X ^ (i + 1)) ^ a i
theorem geometricNat_map (n : ℕ) :
   (geometricNat n).map (Nat.castRingHom ℤ) = ∑ j ∈ range n, (X : ℤ[X]) ^ j := by
 simp [geometricNat, Polynomial.map_sum]
theorem flatQuotient_eq_product (N : ℕ) (a : ℕ → ℕ) :
   flatQuotient N a = ∏ i ∈ range N, (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j) ^ a i := by
 simp [flatQuotient, flatQuotientNat, Polynomial.map_prod, geometricNat_map]
theorem flatQuotient_coeff_nonneg (N : ℕ) (a : ℕ → ℕ) (j : ℕ) :
   0 ≤ (flatQuotient N a).coeff j := by
 simp only [flatQuotient, coeff_map]
 exact Nat.cast_nonneg _
theorem flatQuotient_eval_one (N : ℕ) (a : ℕ → ℕ) :
   (flatQuotient N a).eval 1 = (normalizedMoment N a : ℤ) := by
 rw [flatQuotient_eq_product]
 simp [normalizedMoment, eval_prod, eval_finsetSum]
theorem flatQuotient_eval_one_pos (N : ℕ) (a : ℕ → ℕ) :
   0 < (flatQuotient N a).eval 1 := by
 rw [flatQuotient_eval_one]
 exact_mod_cast normalizedMoment_pos N a
theorem flatQuotient_eval_one_dvd {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) :
   (flatQuotient N a).eval 1 ∣ ((weightMass N a).factorial : ℤ) := by
 rw [flatQuotient_eval_one]
 exact_mod_cast normalizedMoment_dvd_factorial ha
theorem flatPolynomial_factor (N : ℕ) (a : ℕ → ℕ) :
   flatPolynomial N a = (1 - X) ^ weightMass N a * flatQuotient N a := by
 rw [flatPolynomial, flatQuotient_eq_product]
 calc
   (∏ i ∈ range N, (1 - (X : ℤ[X]) ^ (i + 1)) ^ a i) =
       ∏ i ∈ range N, ((1 - X) * ∑ j ∈ range (i + 1), X ^ j) ^ a i := by
     apply prod_congr rfl
     intro i _
     rw [mul_neg_geom_sum]
   _ = (∏ i ∈ range N, (1 - X) ^ a i) *
       ∏ i ∈ range N, (∑ j ∈ range (i + 1), X ^ j) ^ a i := by
     simp only [mul_pow, prod_mul_distrib]
   _ = _ := by rw [prod_pow_eq_pow_sum]; rfl
theorem flatPolynomial_coeff_zero (N : ℕ) (a : ℕ → ℕ) :
   (flatPolynomial N a).coeff 0 = 1 := by
 rw [coeff_zero_eq_eval_zero]
 simp [flatPolynomial, eval_prod]
theorem flatPolynomial_ne_zero (N : ℕ) (a : ℕ → ℕ) : flatPolynomial N a ≠ 0 := by
 intro h
 have hc := flatPolynomial_coeff_zero N a
 rw [h, coeff_zero] at hc
 exact zero_ne_one hc
theorem one_sub_X_pow_natDegree (i : ℕ) :
   (1 - (X : ℤ[X]) ^ (i + 1)).natDegree = i + 1 := by
 have heq : (1 - (X : ℤ[X]) ^ (i + 1)) = -(X ^ (i + 1) - C 1) := by simp
 rw [heq, natDegree_neg, natDegree_X_pow_sub_C]
theorem one_sub_X_pow_leadingCoeff (i : ℕ) :
   (1 - (X : ℤ[X]) ^ (i + 1)).leadingCoeff = -1 := by
 have heq : (1 - (X : ℤ[X]) ^ (i + 1)) = -(X ^ (i + 1) - C 1) := by simp
 rw [heq, leadingCoeff_neg, leadingCoeff_X_pow_sub_C (by omega)]
theorem flatPolynomial_leadingCoeff (N : ℕ) (a : ℕ → ℕ) :
   (flatPolynomial N a).leadingCoeff = (-1 : ℤ) ^ weightMass N a := by
 simp only [flatPolynomial, leadingCoeff_prod, leadingCoeff_pow,
   one_sub_X_pow_leadingCoeff, prod_pow_eq_pow_sum, weightMass]
theorem flatPolynomial_natDegree (N : ℕ) (a : ℕ → ℕ) :
   (flatPolynomial N a).natDegree = ∑ i ∈ range N, (i + 1) * a i := by
 rw [flatPolynomial, natDegree_prod]
 · apply sum_congr rfl
   intro i _
   rw [natDegree_pow, one_sub_X_pow_natDegree, Nat.mul_comm]
 · intro i _
   apply pow_ne_zero
   intro h
   have hc : (1 - (X : ℤ[X]) ^ (i + 1)).coeff 0 = 1 := by simp
   rw [h, coeff_zero] at hc
   exact zero_ne_one hc
theorem flatPolynomial_natDegree_le (N : ℕ) (a : ℕ → ℕ) :
   (flatPolynomial N a).natDegree ≤ N * weightMass N a := by
 rw [flatPolynomial_natDegree, weightMass, mul_sum]
 apply sum_le_sum
 intro i hi
 exact Nat.mul_le_mul_right (a i) (mem_range.mp hi)
theorem one_sub_X_power_dvd_flatPolynomial (N : ℕ) (a : ℕ → ℕ) :
   ((1 - X : ℤ[X]) ^ weightMass N a) ∣ flatPolynomial N a :=
 ⟨flatQuotient N a, flatPolynomial_factor N a⟩
theorem flatPolynomial_rootMultiplicity_one (N : ℕ) (a : ℕ → ℕ) :
   (flatPolynomial N a).rootMultiplicity 1 = weightMass N a := by
 let R : ℤ[X] := (C (-1)) ^ weightMass N a * flatQuotient N a
 have hRval : R.eval 1 ≠ 0 := by
   dsimp only [R]
   rw [eval_mul, eval_pow, eval_C]
   exact mul_ne_zero (pow_ne_zero _ (by decide)) (ne_of_gt (flatQuotient_eval_one_pos N a))
 have hR : R ≠ 0 := by
   intro h
   exact hRval (by rw [h, eval_zero])
 have hroot : R.rootMultiplicity 1 = 0 :=
   rootMultiplicity_eq_zero hRval
 have hlin : (1 - X : ℤ[X]) = C (-1) * (X - C 1) := by simp
 have heq : flatPolynomial N a = R * (X - C 1) ^ weightMass N a := by
   rw [flatPolynomial_factor, hlin, mul_pow]
   dsimp only [R]
   ring
 rw [heq, rootMultiplicity_mul_X_sub_C_pow hR, hroot, zero_add]
end E

namespace E
open Finset Polynomial
noncomputable def sequenceShift (R : Type*) [CommRing R] : Module.End R (ℕ → R) where
 toFun f n := f (n + 1)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
noncomputable def shiftAction {R : Type*} [CommRing R] (p : R[X]) :
   Module.End R (ℕ → R) := aeval (sequenceShift R) p
theorem sequenceShift_pow {R : Type*} [CommRing R] (f : ℕ → R) (h n : ℕ) :
   ((sequenceShift R) ^ h) f n = f (n + h) := by
 induction h generalizing n with
 | zero => rfl
 | succ h ih =>
   rw [pow_succ', Module.End.mul_apply]
   change ((sequenceShift R) ^ h) f (n + 1) = f (n + (h + 1))
   rw [ih]
   congr 1
   omega
theorem shiftAction_mul {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
   shiftAction (p * q) f = shiftAction p (shiftAction q f) := by
 simp only [shiftAction, map_mul, Module.End.mul_apply]
theorem shiftAction_add {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
   shiftAction (p + q) f = shiftAction p f + shiftAction q f := by
 simp only [shiftAction, map_add, LinearMap.add_apply]
theorem shiftAction_sum {R : Type*} [CommRing R] (p : R[X]) (f : ℕ → R) (n : ℕ) :
   shiftAction p f n = ∑ i ∈ range (p.natDegree + 1), p.coeff i * f (n + i) := by
 rw [shiftAction, aeval_eq_sum_range]
 simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
   Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_sum_of_degree_lt {R : Type*} [CommRing R] (p : R[X])
   (f : ℕ → R) {D : ℕ} (hD : p.natDegree < D) (n : ℕ) :
   shiftAction p f n = ∑ i ∈ range D, p.coeff i * f (n + i) := by
 rw [shiftAction, aeval_eq_sum_range' hD]
 simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
   Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_zero_sequence {R : Type*} [CommRing R] (p : R[X]) :
   shiftAction p (0 : ℕ → R) = 0 := map_zero _
theorem shiftAction_X_sub_one {R : Type*} [CommRing R] (f : ℕ → R) :
   shiftAction (X - 1 : R[X]) f = difference f := by
 funext n
 simp only [shiftAction, map_sub, aeval_X, map_one, LinearMap.sub_apply,
   Module.End.one_apply, Pi.sub_apply, difference]
 rfl
theorem shiftAction_difference_power {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) :
   shiftAction ((X - 1 : R[X]) ^ s) f = iteratedDifference s f := by
 induction s with
 | zero => simp [shiftAction, iteratedDifference]
 | succ s ih =>
   rw [pow_succ', shiftAction_mul, shiftAction_X_sub_one, ih]
   rfl
theorem shiftAction_map {R S : Type*} [CommRing R] [CommRing S]
   (φ : R →+* S) (p : R[X]) (f : ℕ → R) (n : ℕ) :
   shiftAction (p.map φ) (fun i => φ (f i)) n = φ (shiftAction p f n) := by
 rw [shiftAction_sum_of_degree_lt (p.map φ) _
     ((natDegree_map_le).trans_lt (Nat.lt_succ_self p.natDegree)),
   shiftAction_sum, map_sum]
 apply sum_congr rfl
 intro i _
 rw [coeff_map, map_mul]
theorem shiftAction_annihilates_polynomial {p g : ℚ[X]} {s : ℕ}
   (hdiv : (X - 1 : ℚ[X]) ^ s ∣ p) (hg : g.natDegree < s) :
   shiftAction p (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
 have hdiff : shiftAction ((X - 1 : ℚ[X]) ^ s) (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
   rw [shiftAction_difference_power]
   funext n
   exact polynomial_iteratedDifference_zero g le_rfl hg n
 obtain ⟨Q, hQ⟩ := hdiv
 rw [hQ, mul_comm, shiftAction_mul, hdiff, shiftAction_zero_sequence]
theorem X_sub_one_power_dvd_flatPolynomial (N : ℕ) (a : ℕ → ℕ) :
   ((X - 1 : ℤ[X]) ^ weightMass N a) ∣ flatPolynomial N a := by
 refine ⟨(C (-1)) ^ weightMass N a * flatQuotient N a, ?_⟩
 rw [flatPolynomial_factor]
 have heq : (1 - X : ℤ[X]) = C (-1) * (X - 1) := by simp
 rw [heq, mul_pow]
 ring
theorem flatPolynomial_annihilates (N : ℕ) (a : ℕ → ℕ) (g : ℚ[X])
   (hg : g.natDegree < weightMass N a) :
   shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ))
     (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
 apply shiftAction_annihilates_polynomial (s := weightMass N a) _ hg
 have h := Polynomial.map_dvd (Int.castRingHom ℚ) (X_sub_one_power_dvd_flatPolynomial N a)
 simpa using h
theorem iteratedDifference_power_vanish {R : Type*} [Ring R] (k s : ℕ) (hks : k < s) :
   iteratedDifference s (fun n : ℕ => (n : R) ^ k) = 0 := by
 have heq : (fun n : ℕ => (n : R) ^ k) =
     newtonEval (fun j => (powerCoefficient k j : R)) := by
   funext n
   exact (newtonEval_powerCoefficient k n).symm
 rw [heq, iteratedDifference_newtonEval]
 funext n
 apply Finset.sum_eq_zero
 intro j _
 dsimp only
 rw [powerCoefficient_eq_zero (by omega), Nat.cast_zero, zero_mul]
theorem shiftAction_annihilates_of_difference {R : Type*} [CommRing R]
   (p : R[X]) (f : ℕ → R) (s : ℕ) (hdiv : (X - 1 : R[X]) ^ s ∣ p)
   (hdiff : iteratedDifference s f = 0) : shiftAction p f = 0 := by
 obtain ⟨Q, hQ⟩ := hdiv
 rw [hQ, mul_comm, shiftAction_mul, shiftAction_difference_power, hdiff,
   shiftAction_zero_sequence]
theorem flatPolynomial_annihilates_power {R : Type*} [CommRing R]
   (N : ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : k < weightMass N a) (c : R) :
   shiftAction ((flatPolynomial N a).map (Int.castRingHom R))
     (fun n : ℕ => c * (n : R) ^ k) = 0 := by
 let p := (flatPolynomial N a).map (Int.castRingHom R)
 have hdiv : (X - 1 : R[X]) ^ weightMass N a ∣ p := by
   have h := Polynomial.map_dvd (Int.castRingHom R) (X_sub_one_power_dvd_flatPolynomial N a)
   simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one] using h
 have hz := shiftAction_annihilates_of_difference p (fun n : ℕ => (n : R) ^ k)
   (weightMass N a) hdiv (iteratedDifference_power_vanish k _ hk)
 change shiftAction p (c • (fun n : ℕ => (n : R) ^ k)) = 0
 rw [map_smul, hz, smul_zero]
end E

namespace E
open Finset Polynomial
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem weighted_sum_square_le {ι : Type*} (S : Finset ι) (w e : ι → ℝ) :
   (∑ i ∈ S, w i * e i) ^ 2 ≤
     (∑ i ∈ S, |w i|) * ∑ i ∈ S, |w i| * e i ^ 2 := by
 apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
   (fun i _ => abs_nonneg (w i))
   (fun i _ => mul_nonneg (abs_nonneg (w i)) (sq_nonneg (e i)))
 intro i _
 rw [mul_pow, ← sq_abs (w i)]
 ring_nf
 exact le_rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shifted_nonnegative_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
   {T X h : ℕ} (hTX : T + h ≤ X) :
   (∑ n ∈ range T, f (n + h)) ≤ ∑ n ∈ range X, f n := by
 classical
 let S := (range T).image (fun n => n + h)
 have hsub : S ⊆ range X := by
   intro n hn
   obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
   apply mem_range.mpr
   have := mem_range.mp hj
   omega
 calc
   (∑ n ∈ range T, f (n + h)) = ∑ n ∈ S, f n := by
     rw [show S = (range T).image (fun n => n + h) from rfl, sum_image]
     intro a _ b _ hab
     exact Nat.add_right_cancel hab
   _ ≤ ∑ n ∈ range X, f n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem convolution_energy_le (w e : ℕ → ℝ) (D T X : ℕ) (hTX : T + D ≤ X) :
   (∑ n ∈ range T, (∑ h ∈ range (D + 1), w h * e (n + h)) ^ 2) ≤
     (∑ h ∈ range (D + 1), |w h|) ^ 2 * ∑ n ∈ range X, e n ^ 2 := by
 let W := ∑ h ∈ range (D + 1), |w h|
 have hW : 0 ≤ W := sum_nonneg (fun h _ => abs_nonneg (w h))
 calc
   (∑ n ∈ range T, (∑ h ∈ range (D + 1), w h * e (n + h)) ^ 2) ≤
       ∑ n ∈ range T, W * ∑ h ∈ range (D + 1), |w h| * e (n + h) ^ 2 := by
     apply sum_le_sum
     intro n _
     exact weighted_sum_square_le _ _ _
   _ = W * ∑ h ∈ range (D + 1), |w h| * ∑ n ∈ range T, e (n + h) ^ 2 := by
     rw [← mul_sum, sum_comm]
     congr 1
     apply sum_congr rfl
     intro h _
     rw [mul_sum]
   _ ≤ W * ∑ h ∈ range (D + 1), |w h| * ∑ n ∈ range X, e n ^ 2 := by
     apply mul_le_mul_of_nonneg_left _ hW
     apply sum_le_sum
     intro h hh
     apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
     exact shifted_nonnegative_sum_le (fun n => e n ^ 2) (fun n => sq_nonneg _)
       (by have := mem_range.mp hh; omega)
   _ = _ := by rw [← sum_mul]; dsimp only [W]; ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integer_nonzero_count_le_energy (r : ℕ → ℤ) (T : ℕ) :
   (((range T).filter (fun n => r n ≠ 0)).card : ℝ) ≤
     ∑ n ∈ range T, (r n : ℝ) ^ 2 := by
 classical
 let B := (range T).filter (fun n => r n ≠ 0)
 calc
   (B.card : ℝ) = ∑ _n ∈ B, (1 : ℝ) := by simp
   _ ≤ ∑ n ∈ B, (r n : ℝ) ^ 2 := by
     apply sum_le_sum
     intro n hn
     have hr : r n ≠ 0 := (mem_filter.mp hn).2
     have hs : (1 : ℤ) ≤ r n ^ 2 := by
       have := sq_pos_of_ne_zero hr
       omega
     exact_mod_cast hs
   _ ≤ ∑ n ∈ range T, (r n : ℝ) ^ 2 :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
noncomputable def coefficientL1 (p : ℤ[X]) : ℝ :=
 ∑ h ∈ range (p.natDegree + 1), |(p.coeff h : ℝ)|
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem coefficientL1_nonneg (p : ℤ[X]) : 0 ≤ coefficientL1 p :=
 sum_nonneg (fun _ _ => abs_nonneg _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shiftAction_error (p : ℤ[X]) (f : ℕ → ℝ) (m : ℕ → ℤ) (n : ℕ)
   (han : shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
   shiftAction (p.map (Int.castRingHom ℝ)) (fun j => f j - (m j : ℝ)) n =
     -(shiftAction p m n : ℝ) := by
 have heq := congrArg (fun g : ℕ → ℝ => g n)
   ((shiftAction (p.map (Int.castRingHom ℝ))).map_sub f (fun j => (m j : ℝ)))
 change shiftAction (p.map (Int.castRingHom ℝ)) (fun j => f j - (m j : ℝ)) n =
   shiftAction (p.map (Int.castRingHom ℝ)) f n -
     shiftAction (p.map (Int.castRingHom ℝ)) (fun j => (m j : ℝ)) n at heq
 have hmap : shiftAction (p.map (Int.castRingHom ℝ)) (fun j => (m j : ℝ)) n =
     (shiftAction p m n : ℝ) := shiftAction_map (Int.castRingHom ℝ) p m n
 rw [han, hmap, zero_sub] at heq
 exact heq
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem recurrence_residual_count_bound (p : ℤ[X]) (f : ℕ → ℝ) (m : ℕ → ℤ)
   (T X : ℕ) (hTX : T + p.natDegree ≤ X)
   (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
   (((range T).filter (fun n => shiftAction p m n ≠ 0)).card : ℝ) ≤
     coefficientL1 p ^ 2 * ∑ n ∈ range X, (f n - (m n : ℝ)) ^ 2 := by
 let e := fun n => f n - (m n : ℝ)
 have hres (n : ℕ) (hn : n < T) :
     (shiftAction p m n : ℝ) ^ 2 =
       (∑ h ∈ range (p.natDegree + 1), (p.coeff h : ℝ) * e (n + h)) ^ 2 := by
   have he := shiftAction_error p f m n (han n hn)
   rw [shiftAction_sum_of_degree_lt (p.map (Int.castRingHom ℝ)) _
     ((natDegree_map_le).trans_lt (Nat.lt_succ_self p.natDegree))] at he
   simp only [coeff_map, Int.coe_castRingHom] at he
   have hs := congrArg (fun x : ℝ => x ^ 2) he
   simpa only [neg_sq] using hs.symm
 calc
   (((range T).filter (fun n => shiftAction p m n ≠ 0)).card : ℝ) ≤
       ∑ n ∈ range T, (shiftAction p m n : ℝ) ^ 2 := integer_nonzero_count_le_energy _ _
   _ = ∑ n ∈ range T,
       (∑ h ∈ range (p.natDegree + 1), (p.coeff h : ℝ) * e (n + h)) ^ 2 := by
     apply sum_congr rfl
     intro n hn
     exact hres n (mem_range.mp hn)
   _ ≤ coefficientL1 p ^ 2 * ∑ n ∈ range X, e n ^ 2 :=
     convolution_energy_le _ _ _ _ _ hTX
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
noncomputable def discreteGram {I A : Type*} (S : Finset A)
   (v : I → A → ℂ) (i j : I) : ℂ :=
 ∑ n ∈ S, conj (v i n) * v j n
theorem complex_sq_norm_re (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
 rw [Complex.conj_mul']
 simp only [← ofReal_pow, ofReal_re]
theorem discrete_energy_gram_identity {I A : Type*} [Fintype I]
   (S : Finset A) (v : I → A → ℂ) (c : I → ℂ) :
   (∑ n ∈ S, ‖∑ i, c i * v i n‖ ^ 2) =
     ∑ i, ∑ j, (conj (c i) * c j * discreteGram S v i j).re := by
 simp_rw [complex_sq_norm_re, map_sum, map_mul, sum_mul, mul_sum, re_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro i _
 rw [sum_comm]
 apply sum_congr rfl
 intro j _
 unfold discreteGram
 rw [mul_sum, re_sum]
 apply sum_congr rfl
 intro n _
 congr 1
 ring
theorem gram_error_identity {I : Type*} [Fintype I] [DecidableEq I]
   (G : I → I → ℂ) (c : I → ℂ) :
   (∑ i, ∑ j, (conj (c i) * c j * G i j).re) - ∑ i, ‖c i‖ ^ 2 =
     ∑ i, ∑ j, (conj (c i) * c j * (G i j - if i = j then 1 else 0)).re := by
 have hdelta : (∑ i, ∑ j, (conj (c i) * c j * (if i = j then (1 : ℂ) else 0)).re) =
     ∑ i, ‖c i‖ ^ 2 := by
   apply sum_congr rfl
   intro i _
   simp only [mul_one, mul_zero, apply_ite, zero_re]
   rw [sum_ite_eq, ite_eq_left (mem_univ i)]
   exact (complex_sq_norm_re (c i)).symm
 rw [← hdelta, ← sum_sub_distrib]
 apply sum_congr rfl
 intro i _
 rw [← sum_sub_distrib]
 apply sum_congr rfl
 intro j _
 rw [mul_sub, sub_re]
theorem gram_error_le {I : Type*} [Fintype I] [DecidableEq I]
   (G : I → I → ℂ) (c : I → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
   (hG : ∀ i j, ‖G i j - if i = j then 1 else 0‖ ≤ ε) :
   |(∑ i, ∑ j, (conj (c i) * c j * G i j).re) - ∑ i, ‖c i‖ ^ 2| ≤
     ε * (Fintype.card I : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
 rw [gram_error_identity]
 have hsum : (∑ i, ‖c i‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
   simpa only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_comm] using
     sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1 : ℝ)) (fun i => ‖c i‖)
 calc
   _ ≤ ∑ i, ∑ j, |(conj (c i) * c j * (G i j - if i = j then 1 else 0)).re| :=
     (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
   _ ≤ ∑ i, ∑ j, ε * ‖c i‖ * ‖c j‖ := by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     calc
       _ ≤ ‖conj (c i) * c j * (G i j - if i = j then 1 else 0)‖ := abs_re_le_norm _
       _ = ‖c i‖ * ‖c j‖ * ‖G i j - if i = j then 1 else 0‖ := by
         rw [norm_mul, norm_mul, norm_conj]
       _ ≤ ε * ‖c i‖ * ‖c j‖ := by
         have h := mul_le_mul_of_nonneg_left (hG i j)
           (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j)))
         nlinarith
   _ = ε * (∑ i, ‖c i‖) ^ 2 := by
     simp only [← mul_sum, ← sum_mul]
     ring
   _ ≤ ε * (Fintype.card I : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
     have h := mul_le_mul_of_nonneg_left hsum hε
     nlinarith
theorem discrete_energy_lower_of_gram {I A : Type*} [Fintype I] [DecidableEq I]
   (S : Finset A) (v : I → A → ℂ) (c : I → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
   (hG : ∀ i j, ‖discreteGram S v i j - if i = j then 1 else 0‖ ≤ ε) :
   (1 - ε * (Fintype.card I : ℝ)) * ∑ i, ‖c i‖ ^ 2 ≤
     ∑ n ∈ S, ‖∑ i, c i * v i n‖ ^ 2 := by
 rw [discrete_energy_gram_identity]
 have h := (abs_le.mp (gram_error_le (discreteGram S v) c ε hε hG)).1
 nlinarith
theorem discrete_energy_half_lower_of_gram {I A : Type*} [Fintype I] [DecidableEq I]
   (S : Finset A) (v : I → A → ℂ) (c : I → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
   (hsmall : ε * (Fintype.card I : ℝ) ≤ 1 / 2)
   (hG : ∀ i j, ‖discreteGram S v i j - if i = j then 1 else 0‖ ≤ ε) :
   (∑ i, ‖c i‖ ^ 2) / 2 ≤ ∑ n ∈ S, ‖∑ i, c i * v i n‖ ^ 2 := by
 have h := discrete_energy_lower_of_gram S v c ε hε hG
 have hsum : 0 ≤ ∑ i, ‖c i‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
 nlinarith
end E

namespace E
open Finset
theorem unit_geometric_sum_norm_le (z : ℂ) (hz : ‖z‖ = 1)
   (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖) (L : ℕ) :
   ‖∑ n ∈ range L, z ^ n‖ ≤ 2 / δ := by
 have hne : z ≠ 1 := by
   intro heq
   rw [heq, sub_self, norm_zero] at hsep
   linarith
 rw [geom_sum_eq hne, norm_div]
 have hnum : ‖z ^ L - 1‖ ≤ 2 := by
   have h := norm_sub_le (z ^ L) (1 : ℂ)
   simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using h
 exact div_le_div₀ (by positivity) hnum hδ hsep
theorem oscillatory_sum_norm_le_variation (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
   (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖) (L : ℕ) :
   ‖∑ n ∈ range L, a n * z ^ n‖ ≤
     (‖a (L - 1)‖ + ∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖) * (2 / δ) := by
 have hAbel := sum_range_by_parts a (fun n => z ^ n) L
 simp only [smul_eq_mul] at hAbel
 rw [hAbel]
 calc
   _ ≤ ‖a (L - 1) * ∑ n ∈ range L, z ^ n‖ +
       ‖∑ n ∈ range (L - 1), (a (n + 1) - a n) * ∑ j ∈ range (n + 1), z ^ j‖ :=
     norm_sub_le _ _
   _ ≤ ‖a (L - 1)‖ * (2 / δ) +
       ∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖ * (2 / δ) := by
     apply add_le_add
     · rw [norm_mul]
       exact mul_le_mul_of_nonneg_left (unit_geometric_sum_norm_le z hz δ hδ hsep L) (norm_nonneg _)
     · refine (norm_sum_le _ _).trans ?_
       apply sum_le_sum
       intro n _
       rw [norm_mul]
       exact mul_le_mul_of_nonneg_left (unit_geometric_sum_norm_le z hz δ hδ hsep (n + 1))
         (norm_nonneg _)
   _ = _ := by rw [← sum_mul, add_mul]
theorem oscillatory_sum_norm_le_of_step_bound (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
   (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖)
   (L : ℕ) (hL : 0 < L) (B V : ℝ) (hV : 0 ≤ V)
   (hB : ‖a (L - 1)‖ ≤ B)
   (hstep : ∀ n < L - 1, ‖a (n + 1) - a n‖ ≤ V / L) :
   ‖∑ n ∈ range L, a n * z ^ n‖ ≤ (B + V) * (2 / δ) := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 have hsum : (∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖) ≤ V := by
   calc
     _ ≤ ∑ _n ∈ range (L - 1), V / L :=
       sum_le_sum (fun n hn => hstep n (mem_range.mp hn))
     _ = ((L - 1 : ℕ) : ℝ) * (V / L) := by simp
     _ ≤ (L : ℝ) * (V / L) := by
       apply mul_le_mul_of_nonneg_right _ (div_nonneg hV hLR.le)
       exact_mod_cast Nat.sub_le L 1
     _ = V := by field_simp
 exact (oscillatory_sum_norm_le_variation a z hz δ hδ hsep L).trans
   (mul_le_mul_of_nonneg_right (add_le_add hB hsum) (div_nonneg (by norm_num) hδ.le))
theorem product_step_norm_le (a b : ℕ → ℂ) (n : ℕ) :
   ‖a (n + 1) * b (n + 1) - a n * b n‖ ≤
     ‖a (n + 1)‖ * ‖b (n + 1) - b n‖ + ‖b n‖ * ‖a (n + 1) - a n‖ := by
 have heq : a (n + 1) * b (n + 1) - a n * b n =
     a (n + 1) * (b (n + 1) - b n) + b n * (a (n + 1) - a n) := by ring
 rw [heq]
 simpa only [norm_mul] using norm_add_le
   (a (n + 1) * (b (n + 1) - b n)) (b n * (a (n + 1) - a n))
end E

namespace E
open Finset Polynomial
theorem exists_block_avoiding (B : Finset ℕ) (T : ℕ) :
   ∃ a : ℕ, a + T / (B.card + 1) ≤ T ∧
     ∀ j < T / (B.card + 1), a + j ∉ B := by
 classical
 let L := T / (B.card + 1)
 by_cases hL : L = 0
 · refine ⟨0, ?_, ?_⟩
   · change 0 + L ≤ T
     omega
   · intro j hj
     change j < L at hj
     omega
 have hLpos : 0 < L := Nat.pos_of_ne_zero hL
 have hex : ∃ i ∈ range (B.card + 1), ∀ j < L, i * L + j ∉ B := by
   by_contra h
   push Not at h
   have hsub : range (B.card + 1) ⊆ B.image (fun n => n / L) := by
     intro i hi
     obtain ⟨j, hj, hB⟩ := h i hi
     apply mem_image.mpr
     refine ⟨i * L + j, hB, ?_⟩
     rw [Nat.mul_comm i L, Nat.mul_add_div hLpos,
       Nat.div_eq_of_lt hj, Nat.add_zero]
   have hc := card_le_card hsub
   have hi := card_image_le (s := B) (f := fun n => n / L)
   rw [card_range] at hc
   omega
 obtain ⟨i, hi, hfree⟩ := hex
 refine ⟨i * L, ?_, hfree⟩
 have hi' : i + 1 ≤ B.card + 1 := mem_range.mp hi
 have hm := Nat.mul_le_mul_right L hi'
 have ht := Nat.div_mul_le_self T (B.card + 1)
 change L * (B.card + 1) ≤ T at ht
 change i * L + L ≤ T
 nlinarith
theorem real_div_badcount_lower (T b : ℕ) (E : ℝ) (hb : (b : ℝ) ≤ E) :
   (T : ℝ) / (E + 1) - 1 ≤ ((T / (b + 1) : ℕ) : ℝ) := by
 have hE : 0 < E + 1 := by
   have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
   linarith
 have hrem := Nat.mod_lt T (by omega : 0 < b + 1)
 have hsplit := Nat.mod_add_div T (b + 1)
 have hTnat : T < (b + 1) * (T / (b + 1) + 1) := by nlinarith
 have hTR : (T : ℝ) < ((b : ℝ) + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) := by
   exact_mod_cast hTnat
 have hmul : ((b : ℝ) + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) ≤
     (E + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) :=
   mul_le_mul_of_nonneg_right (by linarith) (by positivity)
 have hdiv : (T : ℝ) / (E + 1) < ((T / (b + 1) : ℕ) : ℝ) + 1 :=
   (div_lt_iff₀ hE).mpr (by nlinarith)
 linarith
theorem exists_zero_run_of_badcount (r : ℕ → ℤ) (T : ℕ) (E : ℝ)
   (hB : (((range T).filter (fun n => r n ≠ 0)).card : ℝ) ≤ E) :
   ∃ a L : ℕ, a + L ≤ T ∧ (T : ℝ) / (E + 1) - 1 ≤ (L : ℝ) ∧
     ∀ j < L, r (a + j) = 0 := by
 classical
 let B := (range T).filter (fun n => r n ≠ 0)
 obtain ⟨a, hbound, hfree⟩ := exists_block_avoiding B T
 refine ⟨a, T / (B.card + 1), hbound, real_div_badcount_lower T B.card E hB, ?_⟩
 intro j hj
 by_contra hr
 apply hfree j hj
 exact mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩
theorem exists_zero_run_of_energy (r : ℕ → ℤ) (T : ℕ) (E : ℝ)
   (hE : (∑ n ∈ range T, (r n : ℝ) ^ 2) ≤ E) :
   ∃ a L : ℕ, a + L ≤ T ∧ (T : ℝ) / (E + 1) - 1 ≤ (L : ℝ) ∧
     ∀ j < L, r (a + j) = 0 :=
 exists_zero_run_of_badcount r T E ((integer_nonzero_count_le_energy r T).trans hE)
theorem exists_recurrence_zero_run (p : ℤ[X]) (f : ℕ → ℝ) (m : ℕ → ℤ)
   (T X : ℕ) (hTX : T + p.natDegree ≤ X)
   (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
   ∃ a L : ℕ, a + L ≤ T ∧
     (T : ℝ) / (coefficientL1 p ^ 2 * (∑ n ∈ range X, (f n - (m n : ℝ)) ^ 2) + 1) - 1
       ≤ (L : ℝ) ∧
     ∀ j < L, shiftAction p m (a + j) = 0 :=
 exists_zero_run_of_badcount (fun n => shiftAction p m n) T _
   (recurrence_residual_count_bound p f m T X hTX han)
end E

namespace E
open Finset Polynomial
noncomputable def polynomialRecurrence (p : ℤ[X]) : LinearRecurrence ℤ where
 order := p.natDegree
 coeffs i := -p.leadingCoeff * p.coeff i
theorem polynomialRecurrence_sum (p : ℤ[X]) (f : ℕ → ℤ) (n : ℕ) :
   (∑ i : Fin (polynomialRecurrence p).order, (polynomialRecurrence p).coeffs i * f (n + i)) =
     -p.leadingCoeff * ∑ i ∈ range p.natDegree, p.coeff i * f (n + i) := by
 change (∑ i : Fin p.natDegree, (-p.leadingCoeff * p.coeff i) * f (n + i)) = _
 rw [Fin.sum_univ_eq_sum_range (fun i => (-p.leadingCoeff * p.coeff i) * f (n + i))]
 simp only [mul_assoc, mul_sum]
theorem shiftAction_last (p : ℤ[X]) (f : ℕ → ℤ) (n : ℕ) :
   shiftAction p f n =
     (∑ i ∈ range p.natDegree, p.coeff i * f (n + i)) + p.leadingCoeff * f (n + p.natDegree) := by
 rw [shiftAction_sum, sum_range_succ, coeff_natDegree]
theorem polynomialRecurrence_iff (p : ℤ[X]) (hp : p.leadingCoeff ^ 2 = 1)
   (f : ℕ → ℤ) :
   (polynomialRecurrence p).IsSolution f ↔ shiftAction p f = 0 := by
 constructor
 · intro h
   funext n
   rw [shiftAction_last]
   have hn := h n
   rw [polynomialRecurrence_sum] at hn
   change f (n + p.natDegree) = _ at hn
   rw [hn]
   dsimp only [Pi.zero_apply]
   linear_combination -(∑ i ∈ range p.natDegree, p.coeff i * f (n + i)) * hp
 · intro h n
   rw [polynomialRecurrence_sum]
   change f (n + p.natDegree) = _
   have hn := congrFun h n
   rw [shiftAction_last] at hn
   dsimp only [Pi.zero_apply] at hn
   linear_combination p.leadingCoeff * hn - f (n + p.natDegree) * hp
theorem shiftAction_translate (p : ℤ[X]) (f : ℕ → ℤ) (a n : ℕ) :
   shiftAction p (fun j => f (a + j)) n = shiftAction p f (a + n) := by
 simp only [shiftAction_sum, Nat.add_assoc]
theorem local_solution_agrees_mkSol (p : ℤ[X]) (hp : p.leadingCoeff ^ 2 = 1)
   (m : ℕ → ℤ) (L : ℕ) (hrec : ∀ n < L, shiftAction p m n = 0) :
   ∀ j < p.natDegree + L,
     (polynomialRecurrence p).mkSol (fun i => m i) j = m j := by
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih =>
   intro hj
   by_cases hsmall : j < p.natDegree
   · exact (polynomialRecurrence p).mkSol_eq_init (fun i => m i) ⟨j, hsmall⟩
   have hD : p.natDegree ≤ j := Nat.le_of_not_gt hsmall
   have hstart : j - p.natDegree < L := by omega
   have hm := hrec (j - p.natDegree) hstart
   rw [shiftAction_last, Nat.sub_add_cancel hD] at hm
   have hvalue : m j = -p.leadingCoeff *
       ∑ i ∈ range p.natDegree, p.coeff i * m (j - p.natDegree + i) := by
     linear_combination p.leadingCoeff * hm - m j * hp
   have hf := (polynomialRecurrence p).is_sol_mkSol (fun i => m i) (j - p.natDegree)
   rw [polynomialRecurrence_sum] at hf
   simp only [polynomialRecurrence, Nat.sub_add_cancel hD] at hf
   have hf' : (polynomialRecurrence p).mkSol (fun i => m i) j =
       -p.leadingCoeff * ∑ i ∈ range p.natDegree,
         p.coeff i * (polynomialRecurrence p).mkSol (fun i => m i) (j - p.natDegree + i) := hf
   rw [hf', hvalue]
   congr 1
   apply sum_congr rfl
   intro i hi
   have hij : j - p.natDegree + i < j := by
     have := mem_range.mp hi
     omega
   rw [ih _ hij (by omega)]
noncomputable def prependRecurrence (p : ℤ[X]) (f : ℕ → ℤ) : ℕ → ℤ
 | 0 => -(∑ i ∈ range p.natDegree, p.coeff (i + 1) * f i)
 | n + 1 => f n
theorem prependRecurrence_solution (p : ℤ[X]) (hp : p.coeff 0 = 1)
   (f : ℕ → ℤ) (hf : shiftAction p f = 0) :
   shiftAction p (prependRecurrence p f) = 0 := by
 funext n
 cases n with
 | zero =>
   rw [shiftAction_sum, sum_range_succ']
   simp [hp, prependRecurrence]
 | succ n =>
   have hn := congrFun hf n
   simpa only [shiftAction_sum, Nat.succ_add, prependRecurrence, Pi.zero_apply] using hn
theorem exists_unshifted_recurrence (p : ℤ[X]) (hp : p.coeff 0 = 1)
   (f : ℕ → ℤ) (hf : shiftAction p f = 0) (a : ℕ) :
   ∃ g : ℕ → ℤ, shiftAction p g = 0 ∧ ∀ n, g (a + n) = f n := by
 induction a with
 | zero => exact ⟨f, hf, fun n => by simp⟩
 | succ a ih =>
   obtain ⟨g, hg, hmatch⟩ := ih
   refine ⟨prependRecurrence p g, prependRecurrence_solution p hp g hg, ?_⟩
   intro n
   simpa only [Nat.succ_add, prependRecurrence] using hmatch n
theorem exists_integral_recurrence_extension (p : ℤ[X])
   (hp0 : p.coeff 0 = 1) (hpD : p.leadingCoeff ^ 2 = 1)
   (m : ℕ → ℤ) (a L : ℕ) (hrec : ∀ n < L, shiftAction p m (a + n) = 0) :
   ∃ g : ℕ → ℤ, shiftAction p g = 0 ∧
     ∀ j < p.natDegree + L, g (a + j) = m (a + j) := by
 let init : Fin (polynomialRecurrence p).order → ℤ := fun i => m (a + i)
 let f := (polynomialRecurrence p).mkSol init
 have hf : shiftAction p f = 0 :=
   (polynomialRecurrence_iff p hpD f).mp ((polynomialRecurrence p).is_sol_mkSol init)
 obtain ⟨g, hg, hmatch⟩ := exists_unshifted_recurrence p hp0 f hf a
 refine ⟨g, hg, ?_⟩
 intro j hj
 rw [hmatch]
 exact local_solution_agrees_mkSol p hpD (fun n => m (a + n)) L
   (fun n hn => by rw [shiftAction_translate]; exact hrec n hn) j hj
theorem flatPolynomial_integral_extension (N : ℕ) (a : ℕ → ℕ)
   (m : ℕ → ℤ) (b L : ℕ)
   (hrec : ∀ n < L, shiftAction (flatPolynomial N a) m (b + n) = 0) :
   ∃ g : ℕ → ℤ, shiftAction (flatPolynomial N a) g = 0 ∧
     ∀ j < (flatPolynomial N a).natDegree + L, g (b + j) = m (b + j) := by
 apply exists_integral_recurrence_extension _ (flatPolynomial_coeff_zero N a) _ m b L hrec
 rw [flatPolynomial_leadingCoeff, ← pow_mul, Nat.mul_comm (weightMass N a) 2, pow_mul]
 norm_num
end E

namespace E
open Finset Polynomial
theorem zero_of_recurrence_initial {R : Type*} [CommRing R]
   (p : R[X]) (D : ℕ) (hdegree : p.natDegree ≤ D) (hunit : p.coeff D ^ 2 = 1)
   (f : ℕ → R) (hrec : shiftAction p f = 0) (hinit : ∀ n < D, f n = 0) :
   f = 0 := by
 funext n
 change f n = 0
 induction n using Nat.strong_induction_on with
 | ind n ih =>
   by_cases hn : n < D
   · exact hinit n hn
   have hDn : D ≤ n := Nat.le_of_not_gt hn
   have hr := congrFun hrec (n - D)
   rw [shiftAction_sum_of_degree_lt p f (by omega : p.natDegree < D + 1),
     sum_range_succ, Nat.sub_add_cancel hDn] at hr
   have hs : (∑ i ∈ range D, p.coeff i * f (n - D + i)) = 0 := by
     apply sum_eq_zero
     intro i hi
     have hij : n - D + i < n := by have := mem_range.mp hi; omega
     rw [ih _ hij, mul_zero]
   rw [hs, zero_add] at hr
   change p.coeff D * f n = 0 at hr
   calc
     f n = p.coeff D ^ 2 * f n := by rw [hunit, one_mul]
     _ = p.coeff D * (p.coeff D * f n) := by ring
     _ = 0 := by rw [hr, mul_zero]
theorem eq_of_recurrence_initial {R : Type*} [CommRing R]
   (p : R[X]) (D : ℕ) (hdegree : p.natDegree ≤ D) (hunit : p.coeff D ^ 2 = 1)
   (f g : ℕ → R) (hf : shiftAction p f = 0) (hg : shiftAction p g = 0)
   (hinit : ∀ n < D, f n = g n) : f = g := by
 have hr : shiftAction p (f - g) = 0 := by rw [map_sub, hf, hg, sub_self]
 have hz := zero_of_recurrence_initial p D hdegree hunit (f - g) hr
   (fun n hn => by simp [hinit n hn])
 exact sub_eq_zero.mp hz
theorem recurrence_congruence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (q : ℕ) (f g : ℕ → ℤ) (hf : shiftAction p f = 0)
   (hg : ∀ n, (q : ℤ) ∣ shiftAction p g n)
   (hinit : ∀ n < p.natDegree, (q : ℤ) ∣ f n - g n) :
   ∀ n, (q : ℤ) ∣ f n - g n := by
 let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
 have hfmap : shiftAction (p.map φ) (fun n => φ (f n)) = 0 := by
   funext n
   rw [shiftAction_map]
   have hn := congrFun hf n
   rw [hn]
   simp
 have hgmap : shiftAction (p.map φ) (fun n => φ (g n)) = 0 := by
   funext n
   rw [shiftAction_map]
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hg n)
 have hunitmap : (p.map φ).coeff p.natDegree ^ 2 = 1 := by
   rw [coeff_map, coeff_natDegree, ← map_pow, hunit, map_one]
 have hsame := eq_of_recurrence_initial (p.map φ) p.natDegree natDegree_map_le hunitmap
   (fun n => φ (f n)) (fun n => φ (g n)) hfmap hgmap (fun n hn => by
     have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hinit n hn)
     change φ (f n - g n) = 0 at hz
     rw [map_sub] at hz
     exact sub_eq_zero.mp hz)
 intro n
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
 change φ (f n - g n) = 0
 rw [map_sub, congrFun hsame n, sub_self]
noncomputable def generatedRecurrence (p : ℤ[X])
   (init : Fin p.natDegree → ℤ) : ℕ → ℤ :=
 (polynomialRecurrence p).mkSol init
theorem generatedRecurrence_solution (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (init : Fin p.natDegree → ℤ) : shiftAction p (generatedRecurrence p init) = 0 :=
 (polynomialRecurrence_iff p hunit _).mp ((polynomialRecurrence p).is_sol_mkSol init)
theorem generatedRecurrence_initial (p : ℤ[X]) (init : Fin p.natDegree → ℤ)
   (i : Fin p.natDegree) : generatedRecurrence p init i = init i :=
 (polynomialRecurrence p).mkSol_eq_init init i
theorem generated_power_congruence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (q k : ℕ) (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n) :
   ∀ n, (q : ℤ) ∣ generatedRecurrence p (fun i => (i : ℤ) ^ k) n - (n : ℤ) ^ k := by
 apply recurrence_congruence p hunit q _ _ (generatedRecurrence_solution p hunit _) hpower
 intro n hn
 have hinit := generatedRecurrence_initial p (fun i => (i : ℤ) ^ k) ⟨n, hn⟩
 simpa only [hinit, sub_self] using (dvd_zero (q : ℤ))
end E

namespace E
open Polynomial
theorem isCoprime_linear_of_eval_unit {R : Type*} [CommRing R]
   (Q : R[X]) (x : R) (hunit : IsUnit (Q.eval x)) :
   IsCoprime (X - C x) Q := by
 obtain ⟨u, hu⟩ := hunit
 have hdiv : (X - C x) ∣ Q - C (Q.eval x) := X_sub_C_dvd_sub_C_eval
 obtain ⟨S, hS⟩ := hdiv
 have hQ : Q = (X - C x) * S + C (Q.eval x) := sub_eq_iff_eq_add.mp hS
 let b : R := ↑(u⁻¹)
 refine ⟨-C b * S, C b, ?_⟩
 calc
   (-C b * S) * (X - C x) + C b * Q =
       C b * C (Q.eval x) := by
     conv_lhs => rw [hQ]
     ring
   _ = 1 := by rw [← hu, ← map_mul]; simp [b]
theorem cancel_unit_factor_on_polynomial_sequence {R : Type*} [CommRing R]
   (P Q : R[X]) (f : ℕ → R) (s : ℕ)
   (hunit : IsUnit (Q.eval 1)) (hdiff : iteratedDifference s f = 0)
   (hproduct : shiftAction (P * Q) f = 0) :
   shiftAction P f = 0 := by
 have hcop : IsCoprime ((X - 1 : R[X]) ^ s) Q := by
   simpa only [map_one] using (isCoprime_linear_of_eval_unit Q 1 hunit).pow_left (m := s)
 obtain ⟨A, B, hAB⟩ := hcop
 have hP : P = (A * P) * (X - 1) ^ s + B * (P * Q) := by
   calc
     P = 1 * P := by rw [one_mul]
     _ = (A * (X - 1) ^ s + B * Q) * P := by rw [hAB]
     _ = _ := by ring
 rw [hP, shiftAction_add, shiftAction_mul, shiftAction_difference_power, hdiff,
   shiftAction_zero_sequence, shiftAction_mul, hproduct, shiftAction_zero_sequence, add_zero]
theorem remove_unit_factor_from_power_annihilator (P Q : ℤ[X]) (q k : ℕ)
   (hunit : IsUnit ((Q.eval 1 : ℤ) : ZMod q))
   (hproduct : ∀ n, (q : ℤ) ∣ shiftAction (P * Q) (fun j : ℕ => (j : ℤ) ^ k) n) :
   ∀ n, (q : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n := by
 let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
 let f : ℕ → ZMod q := fun j => φ ((j : ℤ) ^ k)
 have hnil : iteratedDifference (k + 1) f = 0 := by
   funext n
   change iteratedDifference (k + 1) (fun j => φ ((j : ℤ) ^ k)) n = 0
   rw [← map_iteratedDifference]
   have hzero := congrFun (iteratedDifference_power_vanish (R := ℤ) k (k + 1) (by omega)) n
   rw [hzero]
   simp
 have hQunit : IsUnit ((Q.map φ).eval 1) := by
   rw [eval_one_map]
   exact hunit
 have hprod : shiftAction (P.map φ * Q.map φ) f = 0 := by
   funext n
   have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hproduct n)
   change φ (shiftAction (P * Q) (fun j : ℕ => (j : ℤ) ^ k) n) = 0 at hz
   rw [← shiftAction_map, Polynomial.map_mul] at hz
   exact hz
 have hrem := cancel_unit_factor_on_polynomial_sequence (P.map φ) (Q.map φ) f
   (k + 1) hQunit hnil hprod
 intro n
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
 have hz := congrFun hrem n
 change shiftAction (P.map φ) (fun j => φ ((j : ℤ) ^ k)) n = 0 at hz
 rw [shiftAction_map] at hz
 exact hz
end E

namespace E
open Finset Polynomial
theorem cyclotomic_eval_one_isUnit_primePower
   (r e n : ℕ) (hr : r.Prime) (hn : n ≠ 1)
   (hnot : ∀ a : ℕ, n ≠ r ^ (a + 1)) :
   IsUnit (((cyclotomic n ℤ).eval 1 : ℤ) : ZMod (r ^ e)) := by
 classical
 by_cases hex : ∃ p a : ℕ, p.Prime ∧ n = p ^ (a + 1)
 · obtain ⟨p, a, hp, hnp⟩ := hex
   have hpr : p ≠ r := by
     intro h
     subst p
     exact hnot a hnp
   let : Fact p.Prime := ⟨hp⟩
   rw [hnp, eval_one_cyclotomic_prime_pow]
   simp only [Int.cast_natCast]
   apply (ZMod.isUnit_iff_coprime p (r ^ e)).mpr
   exact ((Nat.coprime_primes hp hr).mpr hpr).pow_right e
 · have hfree : ∀ {p : ℕ}, p.Prime → ∀ a : ℕ, p ^ a ≠ n := by
     intro p hp a
     cases a with
     | zero => simpa only [pow_zero, ne_eq, eq_comm] using hn
     | succ a =>
       intro h
       exact hex ⟨p, a, hp, h.symm⟩
   rw [eval_one_cyclotomic_not_prime_pow hfree]
   simp
noncomputable def cyclotomicProduct (S : Finset ℕ) (m : ℕ → ℕ) : ℤ[X] :=
 ∏ n ∈ S, (cyclotomic n ℤ) ^ m n
theorem cyclotomicProduct_eval_one_isUnit (S : Finset ℕ) (m : ℕ → ℕ)
   (r e : ℕ) (hr : r.Prime)
   (hS : ∀ n ∈ S, n ≠ 1 ∧ ∀ a : ℕ, n ≠ r ^ (a + 1)) :
   IsUnit (((cyclotomicProduct S m).eval 1 : ℤ) : ZMod (r ^ e)) := by
 rw [cyclotomicProduct, eval_prod, Int.cast_prod]
 apply IsUnit.prod_iff.mpr
 intro n hn
 rw [eval_pow, Int.cast_pow]
 exact (cyclotomic_eval_one_isUnit_primePower r e n hr (hS n hn).1 (hS n hn).2).pow (m n)
theorem remove_nonprimary_cyclotomic_factors (P : ℤ[X]) (S : Finset ℕ) (m : ℕ → ℕ)
   (r e k : ℕ) (hr : r.Prime)
   (hS : ∀ n ∈ S, n ≠ 1 ∧ ∀ a : ℕ, n ≠ r ^ (a + 1))
   (han : ∀ n, ((r ^ e : ℕ) : ℤ) ∣
     shiftAction (P * cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   ∀ n, ((r ^ e : ℕ) : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n :=
 remove_unit_factor_from_power_annihilator P (cyclotomicProduct S m) (r ^ e) k
   (cyclotomicProduct_eval_one_isUnit S m r e hr hS) han
end E

namespace E
open Matrix Polynomial
theorem characteristic_eq_zero_of_unit_coordinate {ι R : Type*}
   [Fintype ι] [DecidableEq ι] [CommRing R]
   (A : Matrix ι ι R) (v : ι → R) (t : R)
   (heigen : A *ᵥ v = t • v) {i : ι} (hi : v i = 1) :
   A.charpoly.eval t = 0 := by
 have hscalar : Matrix.scalar ι t = t • (1 : Matrix ι ι R) := by
   ext j k
   by_cases hjk : j = k <;> simp [Matrix.scalar, hjk]
 have hker : (Matrix.scalar ι t - A) *ᵥ v = 0 := by
   rw [Matrix.sub_mulVec, hscalar, Matrix.smul_mulVec, Matrix.one_mulVec, heigen, sub_self]
 rw [Matrix.eval_charpoly]
 exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker (by
   rw [hi]
   exact one_mem _)
theorem characteristic_dvd_of_congruence {ι : Type*}
   [Fintype ι] [DecidableEq ι]
   (A : Matrix ι ι ℤ) (v : ι → ℤ) (t : ℤ) (q : ℕ)
   (heigen : ∀ i, (q : ℤ) ∣ (A *ᵥ v) i - t * v i)
   (hunit : ∃ i, v i = 1) :
   (q : ℤ) ∣ A.charpoly.eval t := by
 let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
 have hmap : A.map φ *ᵥ (φ ∘ v) = φ t • (φ ∘ v) := by
   funext i
   have hzero : φ ((A *ᵥ v) i - t * v i) = 0 :=
     (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (heigen i)
   simp only [map_sub, map_mul] at hzero
   change (A.map φ *ᵥ (φ ∘ v)) i = φ t * φ (v i)
   rw [← RingHom.map_mulVec]
   exact sub_eq_zero.mp hzero
 obtain ⟨i, hi⟩ := hunit
 have hchar := characteristic_eq_zero_of_unit_coordinate (A.map φ) (φ ∘ v) (φ t)
   hmap (i := i) (by simp [hi])
 rw [Matrix.charpoly_map, Polynomial.eval_map_apply] at hchar
 exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hchar
end E

namespace E
open Matrix Polynomial
noncomputable def recurrenceSolver (p : ℤ[X]) :
   (Fin p.natDegree → ℤ) →ₗ[ℤ] (ℕ → ℤ) :=
 (polynomialRecurrence p).solSpace.subtype.comp
   (polynomialRecurrence p).toInit.symm.toLinearMap
theorem recurrenceSolver_apply (p : ℤ[X]) (v : Fin p.natDegree → ℤ) (n : ℕ) :
   recurrenceSolver p v n = generatedRecurrence p v n := rfl
noncomputable def sampleDilated (D g : ℕ) : (ℕ → ℤ) →ₗ[ℤ] (Fin D → ℤ) where
 toFun f i := f (g * i)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
noncomputable def dilationLinear (p : ℤ[X]) (g : ℕ) :
   (Fin p.natDegree → ℤ) →ₗ[ℤ] (Fin p.natDegree → ℤ) :=
 (sampleDilated p.natDegree g).comp (recurrenceSolver p)
noncomputable def dilationMatrix (p : ℤ[X]) (g : ℕ) :
   Matrix (Fin p.natDegree) (Fin p.natDegree) ℤ :=
 LinearMap.toMatrix' (dilationLinear p g)
theorem dilationMatrix_mulVec (p : ℤ[X]) (g : ℕ) (v : Fin p.natDegree → ℤ)
   (i : Fin p.natDegree) :
   (dilationMatrix p g *ᵥ v) i = generatedRecurrence p v (g * i) := by
 rw [dilationMatrix, LinearMap.toMatrix'_mulVec]
 rfl
def powerInitial (p : ℤ[X]) (k : ℕ) : Fin p.natDegree → ℤ :=
 fun i => ((i : ℕ) : ℤ) ^ k
theorem dilation_power_congruence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (q k g : ℕ)
   (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n)
   (i : Fin p.natDegree) :
   (q : ℤ) ∣ (dilationMatrix p g *ᵥ powerInitial p k) i - (g : ℤ) ^ k * powerInitial p k i := by
 rw [dilationMatrix_mulVec]
 change (q : ℤ) ∣ generatedRecurrence p (fun j : Fin p.natDegree => ((j : ℕ) : ℤ) ^ k)
   (g * i) - (g : ℤ) ^ k * ((i : ℕ) : ℤ) ^ k
 have h := generated_power_congruence p hunit q k hpower (g * i)
 simpa only [Nat.cast_mul, mul_pow] using h
theorem dilation_characteristic_dvd (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (hD : 2 ≤ p.natDegree) (q k g : ℕ)
   (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n) :
   (q : ℤ) ∣ (dilationMatrix p g).charpoly.eval ((g : ℤ) ^ k) := by
 apply characteristic_dvd_of_congruence (dilationMatrix p g) (powerInitial p k) ((g : ℤ) ^ k) q
 · exact dilation_power_congruence p hunit q k g hpower
 · refine ⟨⟨1, by omega⟩, ?_⟩
   simp [powerInitial]
theorem power_annihilator_degree_ge_two (p : ℤ[X])
   (hunit : p.leadingCoeff ^ 2 = 1) (q k : ℕ) (hq : 1 < q) (hk : 0 < k)
   (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n) :
   2 ≤ p.natDegree := by
 by_contra h
 have hcases : p.natDegree = 0 ∨ p.natDegree = 1 := by omega
 have hqone : ¬ (q : ℤ) ∣ 1 := by
   intro hd
   have hdNat : q ∣ 1 := by exact_mod_cast hd
   have := Nat.dvd_one.mp hdNat
   omega
 have hd : (q : ℤ) ∣ p.leadingCoeff := by
   rcases hcases with hD | hD
   · have hc : p.coeff 0 = p.leadingCoeff := by rw [← hD, coeff_natDegree]
     simpa [shiftAction_sum, hD, hc] using hpower 1
   · have hc : p.coeff 1 = p.leadingCoeff := by rw [← hD, coeff_natDegree]
     have hzero := hpower 0
     simpa [shiftAction_sum, hD, Finset.sum_range_succ, hk.ne', hc] using hzero
 apply hqone
 rw [← hunit, pow_two]
 exact dvd_mul_of_dvd_left hd _
theorem power_annihilator_characteristic_dvd (p : ℤ[X])
   (hunit : p.leadingCoeff ^ 2 = 1) (q k g : ℕ) (hq : 1 < q) (hk : 0 < k)
   (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n) :
   (q : ℤ) ∣ (dilationMatrix p g).charpoly.eval ((g : ℤ) ^ k) :=
 dilation_characteristic_dvd p hunit
   (power_annihilator_degree_ge_two p hunit q k hq hk hpower) q k g hpower
end E

namespace E
open Finset Polynomial Matrix
theorem cyclotomic_dvd_expand {R : Type*} [CommRing R]
   (n g : ℕ) (hg : 0 < g) (hcop : g.Coprime n) :
   cyclotomic n R ∣ expand R g (cyclotomic n R) := by
 induction g using Nat.strong_induction_on with
 | ind g ih =>
   by_cases hg1 : g = 1
   · subst g
     rw [expand_one]
   obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
   obtain ⟨m, hgm⟩ := hpg
   have hmpos : 0 < m := by
     rw [hgm] at hg
     apply Nat.pos_of_ne_zero
     intro hm
     rw [hm, mul_zero] at hg
     omega
   have hmlt : m < g := by
     rw [hgm]
     nlinarith [hp.two_le]
   have hmdvd : m ∣ g := by rw [hgm]; exact dvd_mul_left m p
   have hmco : m.Coprime n := hcop.of_dvd_left hmdvd
   have hpco : p.Coprime n := hcop.of_dvd_left ⟨m, hgm⟩
   have hpn : ¬p ∣ n := (hp.coprime_iff_not_dvd).mp hpco
   have hprime : cyclotomic n R ∣ expand R p (cyclotomic n R) := by
     rw [cyclotomic_expand_eq_cyclotomic_mul hp hpn R]
     exact dvd_mul_left _ _
   have hmap := map_dvd (expand R p) (ih m hmlt hmpos hmco)
   have hresult := hprime.trans hmap
   simpa only [expand_expand, ← hgm] using hresult
theorem cyclotomicProduct_dvd_expand (S : Finset ℕ) (m : ℕ → ℕ) (g : ℕ)
   (hg : 0 < g) (hcop : ∀ n ∈ S, g.Coprime n) :
   cyclotomicProduct S m ∣ expand ℤ g (cyclotomicProduct S m) := by
 rw [cyclotomicProduct, map_prod]
 apply Finset.prod_dvd_prod_of_dvd
 intro n hn
 rw [map_pow]
 exact pow_dvd_pow_of_dvd (cyclotomic_dvd_expand n g hg (hcop n hn)) _
theorem shiftAction_dilate {R : Type*} [CommRing R] (p : R[X]) (f : ℕ → R)
   (g n : ℕ) :
   shiftAction p (fun j => f (g * j)) n =
     shiftAction (expand R g p) f (g * n) := by
 symm
 calc
   shiftAction (expand R g p) f (g * n) =
       ∑ i ∈ range (p.natDegree + 1), p.coeff i * f (g * n + g * i) := by
     rw [shiftAction, expand_aeval, aeval_eq_sum_range]
     simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
       Pi.smul_apply, smul_eq_mul, ← pow_mul, sequenceShift_pow]
   _ = shiftAction p (fun j => f (g * j)) n := by
     rw [shiftAction_sum]
     simp only [Nat.mul_add]
theorem dilation_preserves_recurrence {R : Type*} [CommRing R]
   (p : R[X]) (f : ℕ → R) (g : ℕ)
   (hdiv : p ∣ expand R g p) (hf : shiftAction p f = 0) :
   shiftAction p (fun n => f (g * n)) = 0 := by
 obtain ⟨Q, hQ⟩ := hdiv
 have hzero : shiftAction (expand R g p) f = 0 := by
   rw [hQ, mul_comm, shiftAction_mul, hf, shiftAction_zero_sequence]
 funext n
 rw [shiftAction_dilate]
 exact congrFun hzero (g * n)
theorem cyclotomic_dilation_preserves_recurrence
   (S : Finset ℕ) (m : ℕ → ℕ) (g : ℕ) (hg : 0 < g)
   (hcop : ∀ n ∈ S, g.Coprime n)
   (f : ℕ → ℤ) (hf : shiftAction (cyclotomicProduct S m) f = 0) :
   shiftAction (cyclotomicProduct S m) (fun n => f (g * n)) = 0 :=
 dilation_preserves_recurrence _ f g (cyclotomicProduct_dvd_expand S m g hg hcop) hf
theorem dilationMatrix_matches_sequence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
   (g : ℕ) (hdiv : p ∣ expand ℤ g p) (v : Fin p.natDegree → ℤ) (n : ℕ) :
   generatedRecurrence p (dilationMatrix p g *ᵥ v) n = generatedRecurrence p v (g * n) := by
 have hf := generatedRecurrence_solution p hunit v
 have hscaled := dilation_preserves_recurrence p (generatedRecurrence p v) g hdiv hf
 have hsame := eq_of_recurrence_initial p p.natDegree le_rfl
   (by simpa only [coeff_natDegree] using hunit)
   (generatedRecurrence p (dilationMatrix p g *ᵥ v))
   (fun j => generatedRecurrence p v (g * j))
   (generatedRecurrence_solution p hunit _) hscaled (fun j hj => by
     have hinit := generatedRecurrence_initial p (dilationMatrix p g *ᵥ v) ⟨j, hj⟩
     calc
       generatedRecurrence p (dilationMatrix p g *ᵥ v) j = (dilationMatrix p g *ᵥ v) ⟨j, hj⟩ := hinit
       _ = generatedRecurrence p v (g * j) := dilationMatrix_mulVec p g v ⟨j, hj⟩)
 exact congrFun hsame n
end E

namespace E
open Finset
theorem sin_pi_mul_half_lower {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
   2 * x ≤ Real.sin (Real.pi * x) := by
 have h := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
 have heq : Real.pi / 2 * (2 * x) = Real.pi * x := by ring
 rwa [heq] at h
theorem sin_pi_mul_lower {q x : ℝ} (hq : 0 < q)
   (hlo : 1 / q ≤ x) (hhi : x ≤ 1 - 1 / q) :
   2 / q ≤ Real.sin (Real.pi * x) := by
 have hqinv : 0 < 1 / q := one_div_pos.mpr hq
 simp only [div_eq_mul_inv] at *
 by_cases hh : x ≤ 1 / 2
 · have h := sin_pi_mul_half_lower (by linarith) hh
   linarith
 · have h := sin_pi_mul_half_lower (x := 1 - x) (by linarith) (by linarith)
   have heq : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
   rw [heq, Real.sin_pi_sub] at h
   linarith
theorem sin_nat_fraction_sq_lower {u q : ℕ} (hu : 0 < u) (huq : u < q) :
   4 / (q : ℝ) ^ 2 ≤ Real.sin (Real.pi * (u : ℝ) / (q : ℝ)) ^ 2 := by
 have hq : 0 < (q : ℝ) := by exact_mod_cast hu.trans huq
 have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
 have hu1q : (u : ℝ) + 1 ≤ q := by exact_mod_cast huq
 have hlo : 1 / (q : ℝ) ≤ (u : ℝ) / q := (div_le_div_iff_of_pos_right hq).mpr hu1
 have hhi : (u : ℝ) / q ≤ 1 - 1 / q := by
   apply (div_le_iff₀ hq).mpr
   simp only [sub_mul, one_mul, one_div, inv_mul_cancel₀ (ne_of_gt hq)]
   linarith
 have h := sin_pi_mul_lower hq hlo hhi
 have harg : Real.pi * ((u : ℝ) / q) = Real.pi * u / q := by ring
 rw [harg] at h
 have hsq : (2 / (q : ℝ)) ^ 2 ≤ Real.sin (Real.pi * u / q) ^ 2 :=
   pow_le_pow_left₀ (by positivity) h 2
 convert hsq using 1
 ring
theorem sin_nat_fraction_sq_mod (a q : ℕ) (hq : 0 < q) :
   Real.sin (Real.pi * (a : ℝ) / (q : ℝ)) ^ 2 =
     Real.sin (Real.pi * ((a % q : ℕ) : ℝ) / (q : ℝ)) ^ 2 := by
 have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
 have hsplit : (a : ℝ) = (a % q : ℕ) + (q : ℝ) * (a / q : ℕ) := by
   exact_mod_cast (Nat.mod_add_div a q).symm
 have harg : Real.pi * (a : ℝ) / (q : ℝ) =
     Real.pi * ((a % q : ℕ) : ℝ) / (q : ℝ) + ((a / q : ℕ) : ℝ) * Real.pi := by
   rw [hsplit]
   field_simp
 rw [harg, Real.sin_add_nat_mul_pi, mul_pow]
 have hsign : ((-1 : ℝ) ^ (a / q)) ^ 2 = 1 := by
   rw [← pow_mul, Nat.mul_comm (a / q) 2, pow_mul]
   norm_num
 rw [hsign, one_mul]
noncomputable def centerTerm (k u q n : ℕ) : ℝ :=
 Real.sin (Real.pi * (u : ℝ) * (n : ℝ) ^ k / (q : ℝ)) ^ 2
noncomputable def centerEnergy (k u q X : ℕ) : ℝ := ∑ n ∈ range X, centerTerm k u q n
theorem centerTerm_nonneg (k u q n : ℕ) : 0 ≤ centerTerm k u q n := sq_nonneg _
theorem centerTerm_residue_one (k u q j : ℕ) (hu : 0 < u) (huq : u < q) :
   4 / (q : ℝ) ^ 2 ≤ centerTerm k u q (q * j + 1) := by
 have hq : 0 < q := hu.trans huq
 have hbase : Nat.ModEq q (q * j + 1) 1 := Nat.ModEq.modulus_mul_add
 have hp : Nat.ModEq q (u * (q * j + 1) ^ k) u := by
   simpa only [one_pow, mul_one] using (Nat.ModEq.refl u).mul (hbase.pow k)
 have hmod : (u * (q * j + 1) ^ k) % q = u := by
   calc
     _ = u % q := hp
     _ = u := Nat.mod_eq_of_lt huq
 have hphase : centerTerm k u q (q * j + 1) =
     Real.sin (Real.pi * ((u * (q * j + 1) ^ k : ℕ) : ℝ) / (q : ℝ)) ^ 2 := by
   simp only [centerTerm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
 rw [hphase, sin_nat_fraction_sq_mod _ _ hq, hmod]
 exact sin_nat_fraction_sq_lower hu huq
theorem centerEnergy_lower (k u q X : ℕ) (hu : 0 < u) (huq : u < q) :
   4 * ((X / q : ℕ) : ℝ) / (q : ℝ) ^ 2 ≤ centerEnergy k u q X := by
 classical
 have hq : 0 < q := hu.trans huq
 have hq2 : 2 ≤ q := by omega
 let S := (range (X / q)).image fun j => q * j + 1
 have hsub : S ⊆ range X := by
   intro n hn
   obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
   have hj' : j + 1 ≤ X / q := mem_range.mp hj
   have hm := Nat.mul_le_mul_left q hj'
   have hdiv := Nat.div_mul_le_self X q
   rw [Nat.mul_comm (X / q) q] at hdiv
   apply mem_range.mpr
   nlinarith
 have hinj : Function.Injective (fun j : ℕ => q * j + 1) := by
   intro i j h
   exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
 have hcard : S.card = X / q := by
   rw [show S = (range (X / q)).image (fun j => q * j + 1) from rfl,
     card_image_of_injective _ hinj, card_range]
 calc
   4 * ((X / q : ℕ) : ℝ) / (q : ℝ) ^ 2 = ∑ _ ∈ S, 4 / (q : ℝ) ^ 2 := by
     simp only [sum_const, hcard, nsmul_eq_mul]
     ring
   _ ≤ ∑ n ∈ S, centerTerm k u q n := by
     apply sum_le_sum
     intro n hn
     obtain ⟨j, _, rfl⟩ := mem_image.mp hn
     exact centerTerm_residue_one k u q j hu huq
   _ ≤ centerEnergy k u q X := by
     apply sum_le_sum_of_subset_of_nonneg hsub
     intro n _ _
     exact centerTerm_nonneg k u q n
theorem centerEnergy_gt_of_cubic_bound (k u q X : ℕ)
   (hu : 0 < u) (huq : u < q) (hX : q ^ 3 * (k ^ 2 + 1) ≤ X) :
   (k : ℝ) ^ 2 < centerEnergy k u q X := by
 have hq : 0 < q := hu.trans huq
 have hcount : q ^ 2 * (k ^ 2 + 1) ≤ X / q := by
   apply (Nat.le_div_iff_mul_le hq).mpr
   calc
     q ^ 2 * (k ^ 2 + 1) * q = q ^ 3 * (k ^ 2 + 1) := by ring
     _ ≤ X := hX
 have hcountR : (q : ℝ) ^ 2 * ((k : ℝ) ^ 2 + 1) ≤ ((X / q : ℕ) : ℝ) := by
   exact_mod_cast hcount
 have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
 have hq2 : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hqR
 have hstrict : (k : ℝ) ^ 2 * (q : ℝ) ^ 2 < 4 * ((X / q : ℕ) : ℝ) := by
   nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hq2.le]
 exact ((lt_div_iff₀ hq2).mpr hstrict).trans_le (centerEnergy_lower k u q X hu huq)
theorem low_centerEnergy_forces_cubic_bound (k u q X : ℕ)
   (hu : 0 < u) (huq : u < q) (hE : centerEnergy k u q X ≤ (k : ℝ) ^ 2) :
   X < q ^ 3 * (k ^ 2 + 1) := by
 by_contra h
 exact (not_lt_of_ge hE)
   (centerEnergy_gt_of_cubic_bound k u q X hu huq (Nat.le_of_not_gt h))
end E

namespace E
open Finset
theorem rounding_error_sine_bound (x : ℝ) :
   (x - (round x : ℝ)) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 / 4 := by
 let e := x - (round x : ℝ)
 have he : |e| ≤ 1 / 2 := abs_sub_round x
 have hangle : |Real.pi * e| ≤ Real.pi / 2 := by
   rw [abs_mul, abs_of_pos Real.pi_pos]
   nlinarith [Real.pi_pos]
 have hsin := Real.mul_abs_le_abs_sin hangle
 have hscale : 2 / Real.pi * |Real.pi * e| = 2 * |e| := by
   rw [abs_mul, abs_of_pos Real.pi_pos]
   field_simp
 rw [hscale] at hsin
 have hsquared := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |e|) hsin 2
 have hperiod : Real.sin (Real.pi * e) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
   have harg : Real.pi * e = Real.pi * x - (round x : ℝ) * Real.pi := by
     dsimp only [e]
     ring
   rw [harg, Real.sin_sub_int_mul_pi, mul_pow]
   have hsign : ((-1 : ℝ) ^ round x) ^ 2 = 1 := by
     change (((-1 : ℝ) ^ round x) ^ (2 : ℤ)) = 1
     rw [← zpow_mul, Int.mul_comm (round x) 2, zpow_mul]
     norm_num
   rw [hsign, one_mul]
 rw [sq_abs, hperiod] at hsquared
 have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
 dsimp only [e] at hsquared he2
 nlinarith
noncomputable def sineEnergy (f : ℕ → ℝ) (X : ℕ) : ℝ :=
 ∑ n ∈ range X, Real.sin (Real.pi * f n) ^ 2
theorem sineEnergy_nonneg (f : ℕ → ℝ) (X : ℕ) : 0 ≤ sineEnergy f X :=
 sum_nonneg (fun _ _ => sq_nonneg _)
theorem rounding_error_energy_le (f : ℕ → ℝ) (X : ℕ) :
   (∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2) ≤ sineEnergy f X / 4 := by
 calc
   (∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2) ≤
       ∑ n ∈ range X, Real.sin (Real.pi * f n) ^ 2 / 4 :=
     sum_le_sum (fun n _ => rounding_error_sine_bound (f n))
   _ = sineEnergy f X / 4 := by rw [← sum_div]; rfl
end E

namespace E
open Finset Polynomial
theorem rounded_residual_count_bound (p : ℤ[X]) (f : ℕ → ℝ)
   (T X : ℕ) (hTX : T + p.natDegree ≤ X)
   (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
   (((range T).filter (fun n => shiftAction p (fun j => round (f j)) n ≠ 0)).card : ℝ) ≤
     coefficientL1 p ^ 2 * sineEnergy f X / 4 := by
 have hcount := recurrence_residual_count_bound p f (fun j => round (f j)) T X hTX han
 have hsum := mul_le_mul_of_nonneg_left (rounding_error_energy_le f X)
   (sq_nonneg (coefficientL1 p))
 calc
   _ ≤ coefficientL1 p ^ 2 * ∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2 := hcount
   _ ≤ coefficientL1 p ^ 2 * (sineEnergy f X / 4) := hsum
   _ = _ := by ring
theorem exists_rounded_recurrence (p : ℤ[X]) (hp0 : p.coeff 0 = 1)
   (hpD : p.leadingCoeff ^ 2 = 1) (f : ℕ → ℝ)
   (T X : ℕ) (hTX : T + p.natDegree ≤ X)
   (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
   ∃ a L : ℕ, ∃ g : ℕ → ℤ,
     a + L ≤ T ∧
     (T : ℝ) / (coefficientL1 p ^ 2 * sineEnergy f X / 4 + 1) - 1 ≤ (L : ℝ) ∧
     shiftAction p g = 0 ∧
     (∀ j < p.natDegree + L, g (a + j) = round (f (a + j))) ∧
     (∑ j ∈ range (p.natDegree + L), (f (a + j) - (g (a + j) : ℝ)) ^ 2)
       ≤ sineEnergy f X / 4 := by
 obtain ⟨a, L, ha, hL, hz⟩ := exists_zero_run_of_badcount
   (fun n => shiftAction p (fun j => round (f j)) n) T
   (coefficientL1 p ^ 2 * sineEnergy f X / 4)
   (rounded_residual_count_bound p f T X hTX han)
 obtain ⟨g, hg, hmatch⟩ := exists_integral_recurrence_extension p hp0 hpD
   (fun j => round (f j)) a L hz
 refine ⟨a, L, g, ha, hL, hg, hmatch, ?_⟩
 calc
   (∑ j ∈ range (p.natDegree + L), (f (a + j) - (g (a + j) : ℝ)) ^ 2) =
       ∑ j ∈ range (p.natDegree + L), (f (a + j) - (round (f (a + j)) : ℝ)) ^ 2 := by
     apply sum_congr rfl
     intro j hj
     rw [hmatch j (mem_range.mp hj)]
   _ ≤ ∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2 := by
     have hshift := shifted_nonnegative_sum_le
       (fun n => (f n - (round (f n) : ℝ)) ^ 2) (fun n => sq_nonneg _)
       (show p.natDegree + L + a ≤ X by omega)
     simpa only [Nat.add_comm] using hshift
   _ ≤ sineEnergy f X / 4 := rounding_error_energy_le f X
theorem exists_flat_power_recurrence (N : ℕ) (a : ℕ → ℕ) (k : ℕ)
   (hk : k < weightMass N a) (α : ℝ) (X : ℕ)
   (hX : (flatPolynomial N a).natDegree ≤ X) :
   ∃ b L : ℕ, ∃ g : ℕ → ℤ,
     b + L ≤ X - (flatPolynomial N a).natDegree ∧
     ((X - (flatPolynomial N a).natDegree : ℕ) : ℝ) /
         (coefficientL1 (flatPolynomial N a) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1)
       - 1 ≤ (L : ℝ) ∧
     shiftAction (flatPolynomial N a) g = 0 ∧
     (∀ j < (flatPolynomial N a).natDegree + L,
       g (b + j) = round (α * ((b + j : ℕ) : ℝ) ^ k)) ∧
     (∑ j ∈ range ((flatPolynomial N a).natDegree + L),
       (α * ((b + j : ℕ) : ℝ) ^ k - (g (b + j) : ℝ)) ^ 2)
       ≤ sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 := by
 apply exists_rounded_recurrence (flatPolynomial N a) (flatPolynomial_coeff_zero N a) _
   (fun n => α * (n : ℝ) ^ k) (X - (flatPolynomial N a).natDegree) X
   (by omega)
 · intro n _
   exact congrFun (flatPolynomial_annihilates_power N a k hk α) n
 · rw [flatPolynomial_leadingCoeff, ← pow_mul, Nat.mul_comm (weightMass N a) 2, pow_mul]
   norm_num
end E

namespace E
open Finset Polynomial
theorem shiftAction_C {R : Type*} [CommRing R] (c : R) (f : ℕ → R) :
   shiftAction (C c) f = c • f := by
 funext n
 simp [shiftAction_sum]
theorem shiftAction_constant {R : Type*} [CommRing R] (p : R[X]) (c : R) (n : ℕ) :
   shiftAction p (fun _ => c) n = p.eval 1 * c := by
 rw [shiftAction_sum, eval_eq_sum_range]
 simp only [one_pow, mul_one, sum_mul]
theorem shiftAction_one_sub_X_power {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) :
   shiftAction ((1 - X : R[X]) ^ s) f = (-1 : R) ^ s • iteratedDifference s f := by
 have heq : (1 - X : R[X]) ^ s = C ((-1 : R) ^ s) * (X - 1) ^ s := by
   have hlin : (1 - X : R[X]) = C (-1) * (X - 1) := by simp
   rw [hlin, mul_pow, map_pow]
 rw [heq, shiftAction_mul, shiftAction_C, shiftAction_difference_power]
theorem polynomial_top_difference_all (p : ℚ[X]) {s : ℕ}
   (hp : p.natDegree ≤ s) (n : ℕ) :
   iteratedDifference s (fun m : ℕ => p.eval (m : ℚ)) n =
     (s.factorial : ℚ) * p.coeff s := by
 let A := fun j => iteratedDifference j (fun m : ℕ => p.eval (m : ℚ)) 0
 have heq : (fun m : ℕ => p.eval (m : ℚ)) = newtonEval A := by
   funext m
   exact (newton_forward_formula (R := ℚ) (fun j : ℕ => p.eval (j : ℚ)) m).symm
 rw [heq, iteratedDifference_newtonEval]
 have hsum : newtonEval (fun j => A (j + s)) n = A s := by
   rw [newtonEval, sum_eq_single 0]
   · simp
   · intro j hj hj0
     have hjs : s < j + s := by omega
     have hz : A (j + s) = 0 := polynomial_difference_coefficient_zero p hp hjs
     rw [hz, zero_mul]
   · intro h
     exact False.elim (h (mem_range.mpr (Nat.succ_pos n)))
 rw [hsum]
 exact polynomial_top_difference p hp
theorem flatPolynomial_top_moment (N : ℕ) (a : ℕ → ℕ) (p : ℚ[X])
   (hp : p.natDegree ≤ weightMass N a) (n : ℕ) :
   shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ))
       (fun m : ℕ => p.eval (m : ℚ)) n =
     (-1 : ℚ) ^ weightMass N a * ((weightMass N a).factorial : ℚ) *
       (normalizedMoment N a : ℚ) * p.coeff (weightMass N a) := by
 have hfactor : (flatPolynomial N a).map (Int.castRingHom ℚ) =
     (flatQuotient N a).map (Int.castRingHom ℚ) * (1 - X) ^ weightMass N a := by
   rw [flatPolynomial_factor, Polynomial.map_mul, Polynomial.map_pow,
     Polynomial.map_sub, Polynomial.map_one, map_X, mul_comm]
 rw [hfactor, shiftAction_mul, shiftAction_one_sub_X_power]
 have hdiff : iteratedDifference (weightMass N a) (fun m : ℕ => p.eval (m : ℚ)) =
     fun _ => ((weightMass N a).factorial : ℚ) * p.coeff (weightMass N a) := by
   funext m
   exact polynomial_top_difference_all p hp m
 rw [hdiff]
 change shiftAction ((flatQuotient N a).map (Int.castRingHom ℚ))
   (fun _ => (-1 : ℚ) ^ weightMass N a *
     (((weightMass N a).factorial : ℚ) * p.coeff (weightMass N a))) n = _
 rw [shiftAction_constant, eval_one_map, flatQuotient_eval_one]
 simp only [Int.coe_castRingHom, Int.cast_natCast]
 ring
theorem coefficientL1_flatQuotient (N : ℕ) (a : ℕ → ℕ) :
   coefficientL1 (flatQuotient N a) = (normalizedMoment N a : ℝ) := by
 have heval := eval_eq_sum_range (p := flatQuotient N a) (1 : ℤ)
 simp only [one_pow, mul_one] at heval
 calc
   coefficientL1 (flatQuotient N a) =
       ∑ i ∈ range ((flatQuotient N a).natDegree + 1), ((flatQuotient N a).coeff i : ℝ) := by
     apply sum_congr rfl
     intro i _
     apply abs_of_nonneg
     exact_mod_cast flatQuotient_coeff_nonneg N a i
   _ = (((flatQuotient N a).eval (1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast heval.symm
   _ = (normalizedMoment N a : ℝ) := by rw [flatQuotient_eval_one]; rfl
theorem coefficientL1_flatPolynomial_ge_one (N : ℕ) (a : ℕ → ℕ) :
   1 ≤ coefficientL1 (flatPolynomial N a) := by
 have h := single_le_sum
   (f := fun i => |((flatPolynomial N a).coeff i : ℝ)|)
   (s := range ((flatPolynomial N a).natDegree + 1))
   (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.succ_pos _))
 simpa only [coefficientL1, flatPolynomial_coeff_zero, Int.cast_one, abs_one] using h
end E

namespace E
open Finset Polynomial
noncomputable def exponentialSequence {R : Type*} [CommRing R]
   (z : R) (f : ℕ → R) : ℕ → R := fun n => z ^ n * f n
noncomputable def exponentialPower {R : Type*} [CommRing R]
   (z : R) (j : ℕ) : ℕ → R := exponentialSequence z (fun n => (n : R) ^ j)
theorem shiftAction_sub {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
   shiftAction (p - q) f = shiftAction p f - shiftAction q f := by
 simp only [shiftAction, map_sub, LinearMap.sub_apply]
theorem shiftAction_X {R : Type*} [CommRing R] (f : ℕ → R) :
   shiftAction (X : R[X]) f = fun n => f (n + 1) := by
 simp only [shiftAction, aeval_X]
 rfl
theorem exponential_difference {R : Type*} [CommRing R] (z : R) (f : ℕ → R) :
   shiftAction (X - C z) (exponentialSequence z f) =
     z • exponentialSequence z (difference f) := by
 rw [shiftAction_sub, shiftAction_X, shiftAction_C]
 funext n
 simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exponentialSequence, difference,
   pow_succ]
 ring
theorem exponential_difference_power {R : Type*} [CommRing R]
   (z : R) (f : ℕ → R) (s : ℕ) :
   shiftAction ((X - C z) ^ s) (exponentialSequence z f) =
     z ^ s • exponentialSequence z (iteratedDifference s f) := by
 induction s with
 | zero => simp [shiftAction, iteratedDifference]
 | succ s ih =>
   rw [pow_succ', shiftAction_mul, ih, map_smul, exponential_difference, smul_smul]
   rw [pow_succ]
   rfl
theorem exponentialPower_annihilate {R : Type*} [CommRing R]
   (z : R) (j s : ℕ) (hjs : j < s) :
   shiftAction ((X - C z) ^ s) (exponentialPower z j) = 0 := by
 rw [exponentialPower, exponential_difference_power, iteratedDifference_power_vanish j s hjs]
 funext n
 simp [exponentialSequence]
theorem exponentialPower_top_difference {R : Type*} [CommRing R]
   (z : R) (j : ℕ) :
   shiftAction ((X - C z) ^ j) (exponentialPower z j) 0 = z ^ j * (j.factorial : R) := by
 rw [exponentialPower, exponential_difference_power]
 simp only [Pi.smul_apply, smul_eq_mul, exponentialSequence, pow_zero, one_mul,
   iteratedDifference_power_zero]
 simp [powerCoefficient, Nat.stirlingSecond_self]
theorem exponentialPower_dilate {R : Type*} [CommRing R] (z : R) (j g : ℕ) :
   (fun n : ℕ => exponentialPower z j (g * n)) =
     (g : R) ^ j • exponentialPower (z ^ g) j := by
 funext n
 simp only [exponentialPower, exponentialSequence, Nat.cast_mul, mul_pow,
   Pi.smul_apply, smul_eq_mul, ← pow_mul]
 ring
theorem exponentialPower_linearIndependent {K : Type*} [Field K] [CharZero K]
   (z : K) (hz : z ≠ 0) (m : ℕ) :
   LinearIndependent K (fun j : Fin m => exponentialPower z j) := by
 induction m with
 | zero => exact linearIndependent_empty_type
 | succ m ih =>
   apply linearIndependent_finSucc'.mpr
   constructor
   · change LinearIndependent K (fun j : Fin m => exponentialPower z j)
     exact ih
   · let L : Module.End K (ℕ → K) := shiftAction ((X - C z) ^ m)
     have hspan : Submodule.span K
         (Set.range (Fin.init (fun j : Fin (m + 1) => exponentialPower z j))) ≤ LinearMap.ker L := by
       apply Submodule.span_le.mpr
       rintro _ ⟨j, rfl⟩
       exact exponentialPower_annihilate z j m j.is_lt
     intro hmem
     have hzero := hspan hmem
     change shiftAction ((X - C z) ^ m) (exponentialPower z m) = 0 at hzero
     have hval := congrFun hzero 0
     rw [exponentialPower_top_difference] at hval
     change z ^ m * (m.factorial : K) = 0 at hval
     exact (mul_ne_zero (pow_ne_zero _ hz) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hval
end E

namespace E
open Polynomial
theorem exponentialPower_mem_genEigenspace {K : Type*} [Field K]
   (z : K) (j : ℕ) :
   exponentialPower z j ∈ (sequenceShift K).genEigenspace z ⊤ := by
 apply Module.End.mem_genEigenspace_top.mpr
 refine ⟨j + 1, ?_⟩
 change ((sequenceShift K - z • 1) ^ (j + 1)) (exponentialPower z j) = 0
 have h := exponentialPower_annihilate z j (j + 1) (Nat.lt_succ_self j)
 simpa only [shiftAction, map_pow, map_sub, aeval_X, aeval_C,
   Algebra.algebraMap_eq_smul_one] using h
theorem independent_submodules_linearIndependent_sigma
   {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
   {J : I → Type*} [∀ i, Fintype (J i)] (P : I → Submodule K V)
   (hind : iSupIndep P) (v : ∀ i, J i → V)
   (hmem : ∀ i j, v i j ∈ P i)
   (hli : ∀ i, LinearIndependent K (v i)) :
   LinearIndependent K (fun ij : Sigma J => v ij.1 ij.2) := by
 classical
 apply Fintype.linearIndependent_iff.mpr
 intro c hc ij
 have htotal : (∑ i, ∑ j, c ⟨i, j⟩ • v i j) = 0 := by
   simpa only [Fintype.sum_sigma] using hc
 have hzero (i : I) : (∑ j, c ⟨i, j⟩ • v i j) = 0 := by
   apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero P).mp hind Finset.univ
     (fun i => ∑ j, c ⟨i, j⟩ • v i j) _ htotal i (Finset.mem_univ i)
   intro a _
   exact (P a).sum_mem (fun b _ => (P a).smul_mem _ (hmem a b))
 exact (Fintype.linearIndependent_iff.mp (hli ij.1) (fun j => c ⟨ij.1, j⟩) (hzero ij.1)) ij.2
theorem exponentialPower_family_linearIndependent
   {K I : Type*} [Field K] [CharZero K] [Fintype I]
   (z : I → K) (m : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0) :
   LinearIndependent K (fun ij : (Σ i, Fin (m i)) => exponentialPower (z ij.1) ij.2) := by
 have hind : iSupIndep (fun i => (sequenceShift K).genEigenspace (z i) ⊤) :=
   ((sequenceShift K).independent_genEigenspace ⊤).comp hinj
 apply independent_submodules_linearIndependent_sigma (J := fun i => Fin (m i))
   (fun i => (sequenceShift K).genEigenspace (z i) ⊤) hind
   (fun i (j : Fin (m i)) => exponentialPower (z i) j)
 · intro i j
   exact exponentialPower_mem_genEigenspace (z i) j
 · intro i
   exact exponentialPower_linearIndependent (z i) (hz i) (m i)
end E

namespace E
open Finset Polynomial
noncomputable def recurrenceKernel {K : Type*} [Field K] (p : K[X]) :
   Submodule K (ℕ → K) := LinearMap.ker (shiftAction p)
noncomputable def recurrenceInitialMap {K : Type*} [Field K] (p : K[X]) :
   recurrenceKernel p →ₗ[K] (Fin p.natDegree → K) where
 toFun f i := f.val i
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
theorem recurrenceInitialMap_injective {K : Type*} [Field K]
   (p : K[X]) (hp : p.Monic) : Function.Injective (recurrenceInitialMap p) := by
 intro f g heq
 apply Subtype.ext
 exact eq_of_recurrence_initial p p.natDegree le_rfl
   (by simp only [coeff_natDegree, hp.leadingCoeff, one_pow]) f.val g.val f.property g.property
   (fun n hn => congrFun heq ⟨n, hn⟩)
theorem recurrenceKernel_finrank_le {K : Type*} [Field K] (p : K[X]) (hp : p.Monic) :
   Module.finrank K (recurrenceKernel p) ≤ p.natDegree := by
 have h := (recurrenceInitialMap p).finrank_le_finrank_of_injective
   (recurrenceInitialMap_injective p hp)
 simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, Nat.mul_one] using h
theorem recurrence_expansion_of_card {K I : Type*} [Field K] [Fintype I]
   (p : K[X]) (hp : p.Monic) (v : I → ℕ → K)
   (hsol : ∀ i, shiftAction p (v i) = 0) (hli : LinearIndependent K v)
   (hcard : Fintype.card I = p.natDegree)
   (f : ℕ → K) (hf : shiftAction p f = 0) :
   ∃ c : I → K, f = ∑ i, c i • v i := by
 classical
 let w : I → recurrenceKernel p := fun i => ⟨v i, hsol i⟩
 have hw : LinearIndependent K w := hli.of_comp (recurrenceKernel p).subtype
 let : FiniteDimensional K (recurrenceKernel p) :=
   FiniteDimensional.of_injective (recurrenceInitialMap p) (recurrenceInitialMap_injective p hp)
 have hlower := hw.fintype_card_le_finrank
 have hupper := recurrenceKernel_finrank_le p hp
 have hdimension : Fintype.card I = Module.finrank K (recurrenceKernel p) := by omega
 have htop := hw.span_eq_top_of_card_eq_finrank' hdimension
 have hmem : (⟨f, hf⟩ : recurrenceKernel p) ∈ Submodule.span K (Set.range w) := by
   rw [htop]
   trivial
 obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
 refine ⟨c, ?_⟩
 have hval := congrArg (recurrenceKernel p).subtype hc
 simpa [map_sum, map_smul, w] using hval.symm
noncomputable def linearFactorProduct {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) : K[X] := ∏ i, (X - C (z i)) ^ m i
theorem linearFactorProduct_monic {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) : (linearFactorProduct z m).Monic := by
 apply monic_prod_of_monic
 intro i _
 exact (monic_X_sub_C (z i)).pow (m i)
theorem linearFactorProduct_natDegree {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) : (linearFactorProduct z m).natDegree = ∑ i, m i := by
 rw [linearFactorProduct, natDegree_prod_of_monic]
 · apply sum_congr rfl
   intro i _
   simp only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
 · intro i _
   exact (monic_X_sub_C (z i)).pow (m i)
theorem linearFactorProduct_annihilates_component
   {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
   (i : I) (j : Fin (m i)) :
   shiftAction (linearFactorProduct z m) (exponentialPower (z i) j) = 0 := by
 have hdiv : (X - C (z i)) ^ m i ∣ linearFactorProduct z m :=
   dvd_prod_of_mem _ (mem_univ i)
 obtain ⟨Q, hQ⟩ := hdiv
 rw [hQ, mul_comm, shiftAction_mul, exponentialPower_annihilate (z i) j (m i) j.is_lt,
   shiftAction_zero_sequence]
theorem split_recurrence_expansion {K I : Type*} [Field K] [CharZero K] [Fintype I]
   (z : I → K) (m : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
   (f : ℕ → K) (hf : shiftAction (linearFactorProduct z m) f = 0) :
   ∃ c : (Σ i, Fin (m i)) → K,
     f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2 := by
 apply recurrence_expansion_of_card (linearFactorProduct z m) (linearFactorProduct_monic z m)
   (fun ij : (Σ i, Fin (m i)) => exponentialPower (z ij.1) ij.2)
 · intro ij
   exact linearFactorProduct_annihilates_component z m ij.1 ij.2
 · exact exponentialPower_family_linearIndependent z m hinj hz
 · simp only [Fintype.card_sigma, Fintype.card_fin, linearFactorProduct_natDegree]
 · exact hf
end E

namespace E
open Finset Polynomial
abbrev CyclotomicRootIndex (S : Finset ℕ) :=
 Σ n : S, ↥(primitiveRoots (n : ℕ) ℂ)
def cyclotomicRootValue {S : Finset ℕ} (i : CyclotomicRootIndex S) : ℂ := i.2
def cyclotomicRootMultiplicity {S : Finset ℕ} (m : ℕ → ℕ)
   (i : CyclotomicRootIndex S) : ℕ := m i.1
theorem cyclotomicRootValue_injective (S : Finset ℕ) :
   Function.Injective (@cyclotomicRootValue S) := by
 rintro ⟨⟨n, hn⟩, ⟨a, ha⟩⟩ ⟨⟨m, hm⟩, ⟨b, hb⟩⟩ hab
 change a = b at hab
 have hna := isPrimitiveRoot_of_mem_primitiveRoots ha
 have hmb := isPrimitiveRoot_of_mem_primitiveRoots hb
 have hnm : n = m := hna.unique (hab.symm ▸ hmb)
 subst m
 subst b
 rfl
theorem cyclotomicRootValue_ne_zero (S : Finset ℕ)
   (hS : ∀ n ∈ S, 0 < n) (i : CyclotomicRootIndex S) : cyclotomicRootValue i ≠ 0 := by
 have hroot := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
 exact hroot.ne_zero (Nat.ne_of_gt (hS i.1 i.1.property))
theorem cyclotomicProduct_split (S : Finset ℕ) (m : ℕ → ℕ)
   (hS : ∀ n ∈ S, 0 < n) :
   linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
     (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
 classical
 rw [linearFactorProduct, Fintype.prod_sigma]
 have hinner (n : S) :
     (∏ z : ↥(primitiveRoots (n : ℕ) ℂ), (X - C (z : ℂ)) ^ m n) =
       (cyclotomic (n : ℕ) ℂ) ^ m n := by
   rw [Finset.prod_coe_sort (primitiveRoots (n : ℕ) ℂ)
     (fun z : ℂ => (X - C z) ^ m n), Finset.prod_pow]
   congr 1
   exact (cyclotomic_eq_prod_X_sub_primitiveRoots
     (Complex.isPrimitiveRoot_exp (n : ℕ) (Nat.ne_of_gt (hS n n.property)))).symm
 calc
   _ = ∏ n : S, (cyclotomic (n : ℕ) ℂ) ^ m n := by
     apply prod_congr rfl
     intro n _
     exact hinner n
   _ = ∏ n ∈ S, (cyclotomic n ℂ) ^ m n :=
     Finset.prod_coe_sort S (fun n => (cyclotomic n ℂ) ^ m n)
   _ = (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
     simp only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic]
theorem cyclotomic_recurrence_expansion (S : Finset ℕ) (m : ℕ → ℕ)
   (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℂ)
   (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ)) f = 0) :
   ∃ c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ,
     f = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
 apply split_recurrence_expansion (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
   (cyclotomicRootValue_injective S) (cyclotomicRootValue_ne_zero S hS)
 rwa [cyclotomicProduct_split S m hS]
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
theorem unit_geometric_sum_norm_le_length (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
   ‖∑ n ∈ range L, z ^ n‖ ≤ L := by
 calc
   _ ≤ ∑ n ∈ range L, ‖z ^ n‖ := norm_sum_le _ _
   _ = (L : ℝ) := by simp only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
theorem unit_norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
   ‖z ^ L - 1‖ ≤ L * ‖z - 1‖ := by
 rw [← geom_sum_mul z L, norm_mul]
 exact mul_le_mul_of_nonneg_right (unit_geometric_sum_norm_le_length z hz L) (norm_nonneg _)
theorem root_of_unity_separation (z : ℂ) (hz : ‖z‖ = 1)
   (L : ℕ) (hL : 0 < L) (hpow : z ^ L = 1) (hne : z ≠ 1) :
   1 / (L : ℝ) ≤ ‖z - 1‖ := by
 have hsum : ∑ n ∈ range L, z ^ n = 0 := by rw [geom_sum_eq hne, hpow, sub_self, zero_div]
 have heq : (L : ℂ) = ∑ n ∈ range L, (1 - z ^ n) := by
   rw [sum_sub_distrib, hsum]
   simp only [sum_const, card_range, nsmul_eq_mul, mul_one, sub_zero]
 have hR : (0 : ℝ) < L := by exact_mod_cast hL
 have hbound : (L : ℝ) ≤ (L : ℝ) * (L * ‖z - 1‖) := by
   calc
     (L : ℝ) = ‖(L : ℂ)‖ := (Complex.norm_natCast L).symm
     _ = ‖∑ n ∈ range L, (1 - z ^ n)‖ := by rw [heq]
     _ ≤ ∑ n ∈ range L, ‖1 - z ^ n‖ := norm_sum_le _ _
     _ ≤ ∑ _n ∈ range L, (L : ℝ) * ‖z - 1‖ := by
       apply sum_le_sum
       intro n hn
       rw [norm_sub_rev]
       exact (unit_norm_pow_sub_one_le z hz n).trans
         (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hn).le) (norm_nonneg _))
     _ = _ := by simp
 apply (div_le_iff₀ hR).mpr
 nlinarith
theorem distinct_roots_ratio_separation (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
   (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hxp : x ^ m = 1) (hyp : y ^ n = 1)
   (hne : x ≠ y) :
   1 / ((m * n : ℕ) : ℝ) ≤ ‖conj x * y - 1‖ := by
 have hnorm : ‖conj x * y‖ = 1 := by rw [norm_mul, norm_conj, hx, hy, one_mul]
 have hxp' : x ^ (m * n) = 1 := by rw [pow_mul, hxp, one_pow]
 have hyp' : y ^ (m * n) = 1 := by rw [Nat.mul_comm m n, pow_mul, hyp, one_pow]
 have hpow : (conj x * y) ^ (m * n) = 1 := by
   rw [mul_pow, ← map_pow, hxp', hyp', map_one, one_mul]
 have hunit : x * conj x = 1 := by rw [Complex.mul_conj', hx]; norm_num
 have hne' : conj x * y ≠ 1 := by
   intro heq
   have h := congrArg (fun u : ℂ => x * u) heq
   rw [← mul_assoc, hunit, one_mul, mul_one] at h
   exact hne h.symm
 exact root_of_unity_separation _ hnorm (m * n) (Nat.mul_pos hm hn) hpow hne'
theorem cyclotomic_rt_separation (N : ℕ) (i j : CyclotomicRootIndex (Icc 1 N))
   (hij : i ≠ j) :
   1 / ((N : ℝ) ^ 2) ≤ ‖conj (cyclotomicRootValue i) * cyclotomicRootValue j - 1‖ := by
 have hi := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
 have hj := isPrimitiveRoot_of_mem_primitiveRoots j.2.property
 have hiN := mem_Icc.mp i.1.property
 have hjN := mem_Icc.mp j.1.property
 have hm : 0 < (i.1 : ℕ) := hiN.1
 have hn : 0 < (j.1 : ℕ) := hjN.1
 have hne : cyclotomicRootValue i ≠ cyclotomicRootValue j :=
   fun heq => hij ((cyclotomicRootValue_injective _) heq)
 have hsep := distinct_roots_ratio_separation _ _
   ((hi.isOfFinOrder (Nat.ne_of_gt hm)).norm_eq_one)
   ((hj.isOfFinOrder (Nat.ne_of_gt hn)).norm_eq_one)
   i.1 j.1 hm hn hi.pow_eq_one hj.pow_eq_one hne
 have hpos : (0 : ℝ) < ((i.1 : ℕ) * (j.1 : ℕ) : ℕ) := by exact_mod_cast Nat.mul_pos hm hn
 have hle : (((i.1 : ℕ) * (j.1 : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
   simpa only [pow_two, Nat.cast_mul] using
     (by exact_mod_cast (Nat.mul_le_mul hiN.2 hjN.2) :
       (((i.1 : ℕ) * (j.1 : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) * N)
 exact (one_div_le_one_div_of_le hpos hle).trans hsep
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
noncomputable def modulatedSequence (z : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ := a n * z ^ n
theorem modulated_discreteGram (a b : ℕ → ℂ) (x y : ℂ) (L : ℕ) :
   (∑ n ∈ range L, conj (modulatedSequence x a n) * modulatedSequence y b n) =
     ∑ n ∈ range L, (conj (a n) * b n) * (conj x * y) ^ n := by
 apply sum_congr rfl
 intro n _
 simp only [modulatedSequence, map_mul, map_pow, mul_pow]
 ring
theorem modulated_discreteGram_offDiagonal_le
   (a b : ℕ → ℂ) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
   (L : ℕ) (hL : 0 < L) (B V δ : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hδ : 0 < δ)
   (hsep : δ ≤ ‖conj x * y - 1‖)
   (ha : ∀ n < L, ‖a n‖ ≤ B) (hb : ∀ n < L, ‖b n‖ ≤ B)
   (had : ∀ n < L - 1, ‖a (n + 1) - a n‖ ≤ V / L)
   (hbd : ∀ n < L - 1, ‖b (n + 1) - b n‖ ≤ V / L) :
   ‖∑ n ∈ range L, conj (modulatedSequence x a n) * modulatedSequence y b n‖ ≤
     (B ^ 2 + 2 * B * V) * (2 / δ) := by
 rw [modulated_discreteGram]
 have hunit : ‖conj x * y‖ = 1 := by rw [norm_mul, norm_conj, hx, hy, one_mul]
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 apply oscillatory_sum_norm_le_of_step_bound (fun n => conj (a n) * b n)
   (conj x * y) hunit δ hδ hsep L hL (B ^ 2) (2 * B * V) (by positivity)
 · rw [norm_mul, norm_conj]
   exact (mul_le_mul (ha _ (by omega)) (hb _ (by omega)) (norm_nonneg _) hB).trans_eq (pow_two B).symm
 · intro n hn
   have hnL : n < L := by omega
   have hn1L : n + 1 < L := by omega
   have hdiff : ‖conj (a (n + 1)) - conj (a n)‖ ≤ V / L := by
     rw [← map_sub, norm_conj]
     exact had n hn
   calc
     _ ≤ ‖conj (a (n + 1))‖ * ‖b (n + 1) - b n‖ +
         ‖b n‖ * ‖conj (a (n + 1)) - conj (a n)‖ :=
       product_step_norm_le (fun n => conj (a n)) b n
     _ ≤ B * (V / L) + B * (V / L) := by
       apply add_le_add
       · exact mul_le_mul (by rw [norm_conj]; exact ha _ hn1L) (hbd n hn)
           (norm_nonneg _) hB
       · exact mul_le_mul (hb n hnL) hdiff (norm_nonneg _) hB
     _ = (2 * B * V) / L := by ring
theorem cyclotomic_modulated_offDiagonal_le
   (N : ℕ) (i j : CyclotomicRootIndex (Icc 1 N)) (hij : i ≠ j)
   (a b : ℕ → ℂ) (L : ℕ) (hL : 0 < L) (B V : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V)
   (ha : ∀ n < L, ‖a n‖ ≤ B) (hb : ∀ n < L, ‖b n‖ ≤ B)
   (had : ∀ n < L - 1, ‖a (n + 1) - a n‖ ≤ V / L)
   (hbd : ∀ n < L - 1, ‖b (n + 1) - b n‖ ≤ V / L) :
   ‖∑ n ∈ range L,
     conj (modulatedSequence (cyclotomicRootValue i) a n) *
       modulatedSequence (cyclotomicRootValue j) b n‖ ≤
     2 * (N : ℝ) ^ 2 * (B ^ 2 + 2 * B * V) := by
 have hi := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
 have hj := isPrimitiveRoot_of_mem_primitiveRoots j.2.property
 have hiPos : 0 < (i.1 : ℕ) := (mem_Icc.mp i.1.property).1
 have hjPos : 0 < (j.1 : ℕ) := (mem_Icc.mp j.1.property).1
 have hN : (0 : ℝ) < N := by
   exact_mod_cast hiPos.trans_le (mem_Icc.mp i.1.property).2
 have h := modulated_discreteGram_offDiagonal_le a b _ _
   ((hi.isOfFinOrder (Nat.ne_of_gt hiPos)).norm_eq_one)
   ((hj.isOfFinOrder (Nat.ne_of_gt hjPos)).norm_eq_one) L hL B V (1 / (N : ℝ) ^ 2)
   hB hV (by positivity) (cyclotomic_rt_separation N i j hij) ha hb had hbd
 change ‖∑ n ∈ range L,
   conj (modulatedSequence (cyclotomicRootValue i) a n) *
     modulatedSequence (cyclotomicRootValue j) b n‖ ≤ _ at h
 calc
   _ ≤ (B ^ 2 + 2 * B * V) * (2 / (1 / (N : ℝ) ^ 2)) := h
   _ = _ := by field_simp
end E

namespace E
open Finset Polynomial
noncomputable def shiftedChebyshev (K : Type*) [Field K] (n : ℕ) : K[X] :=
 (Chebyshev.T K (n : ℤ)).comp (C 2 * X - 1)
theorem shiftedChebyshev_natDegree (K : Type*) [Field K] [CharZero K] (n : ℕ) :
   (shiftedChebyshev K n).natDegree = n := by
 have hdeg : (C 2 * X - 1 : K[X]).natDegree = 1 := by
   simpa only [← C_1, natDegree_sub_C] using natDegree_C_mul_X (R := K) 2 (by norm_num)
 rw [shiftedChebyshev, natDegree_comp, hdeg, Chebyshev.natDegree_T,
   Int.natAbs_natCast, mul_one]
theorem shiftedChebyshev_leadingCoeff (K : Type*) [Field K] [CharZero K] (n : ℕ) :
   (shiftedChebyshev K n).leadingCoeff = (2 : K) ^ (n - 1) * 2 ^ n := by
 have hdeg : (C 2 * X - 1 : K[X]).natDegree = 1 := by
   simpa only [← C_1, natDegree_sub_C] using natDegree_C_mul_X (R := K) 2 (by norm_num)
 have hlead : (C 2 * X - 1 : K[X]).leadingCoeff = 2 := by
   rw [leadingCoeff, hdeg]
   simp [coeff_one]
 rw [shiftedChebyshev, leadingCoeff_comp (by rw [hdeg]; decide), hlead,
   Chebyshev.leadingCoeff_T, Chebyshev.natDegree_T, Int.natAbs_natCast]
theorem shiftedChebyshev_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
   shiftedChebyshev K n ≠ 0 := by
 rw [← leadingCoeff_ne_zero, shiftedChebyshev_leadingCoeff]
 exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
theorem shiftedChebyshev_degree (K : Type*) [Field K] [CharZero K] (n : ℕ) :
   (shiftedChebyshev K n).degree = n := by
 rw [degree_eq_natDegree (shiftedChebyshev_ne_zero K n), shiftedChebyshev_natDegree]
noncomputable def shiftedChebyshevSequence (K : Type*) [Field K] [CharZero K] : Sequence K where
 elems' := shiftedChebyshev K
 degree_eq' := shiftedChebyshev_degree K
theorem exists_shiftedChebyshev_expansion {K : Type*} [Field K] [CharZero K]
   (P : K[X]) (D : ℕ) (hP : P.degree < D) :
   ∃ c : Fin D → K, P = ∑ j, c j • shiftedChebyshev K j := by
 let S := shiftedChebyshevSequence K
 have hspan : Submodule.span K (Set.range (fun j : Fin D => shiftedChebyshev K j)) =
     degreeLT K D := by
   rw [← S.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)))]
   congr 1
   ext Q
   constructor
   · rintro ⟨j, rfl⟩
     exact ⟨j, j.isLt, rfl⟩
   · rintro ⟨j, hj, rfl⟩
     exact ⟨⟨j, hj⟩, rfl⟩
 have hmem : P ∈ Submodule.span K (Set.range (fun j : Fin D => shiftedChebyshev K j)) := by
   rw [hspan, mem_degreeLT]
   exact hP
 obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
 exact ⟨c, hc.symm⟩
theorem shiftedChebyshev_eval (K : Type*) [Field K] (n : ℕ) (x : K) :
   (shiftedChebyshev K n).eval x = (Chebyshev.T K (n : ℤ)).eval (2 * x - 1) := by
 simp only [shiftedChebyshev, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one]
theorem shiftedChebyshev_real_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
   |(shiftedChebyshev ℝ n).eval x| ≤ 1 := by
 rw [shiftedChebyshev_eval]
 exact Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
theorem shiftedChebyshev_real_derivative_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
   |(shiftedChebyshev ℝ n).derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 := by
 have harg : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
 have h := Chebyshev.abs_iterate_derivative_T_real_le (n : ℤ) 1 harg
 simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast] at h
 rw [shiftedChebyshev, derivative_comp]
 simp only [eval_mul, eval_comp, eval_sub, eval_C, eval_X, eval_one,
   derivative_sub, derivative_mul, derivative_C, zero_mul, derivative_X,
   mul_one, zero_add, derivative_one, sub_zero, abs_mul,
   abs_of_pos (by norm_num : (0 : ℝ) < 2)]
 nlinarith
theorem shiftedChebyshev_real_difference_le (n : ℕ) {x y : ℝ}
   (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
   |(shiftedChebyshev ℝ n).eval y - (shiftedChebyshev ℝ n).eval x| ≤
     2 * (n : ℝ) ^ 2 * |y - x| := by
 have h := Convex.norm_image_sub_le_of_norm_deriv_le
   (f := fun z => (shiftedChebyshev ℝ n).eval z)
   (fun z _ => (shiftedChebyshev ℝ n).differentiableAt)
   (fun z hz => by
     rw [Polynomial.deriv, Real.norm_eq_abs]
     exact shiftedChebyshev_real_derivative_abs_le n hz)
   (convex_Icc 0 1) hx hy
 simpa only [Real.norm_eq_abs] using h
theorem shiftedChebyshev_complex_eval (n : ℕ) (x : ℝ) :
   (shiftedChebyshev ℂ n).eval (x : ℂ) = Complex.ofReal ((shiftedChebyshev ℝ n).eval x) := by
 rw [shiftedChebyshev_eval, shiftedChebyshev_eval]
 norm_cast
theorem shiftedChebyshev_complex_norm_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
   ‖(shiftedChebyshev ℂ n).eval (x : ℂ)‖ ≤ 1 := by
 rw [shiftedChebyshev_complex_eval, Complex.norm_real, Real.norm_eq_abs]
 exact shiftedChebyshev_real_abs_le n hx
end E

namespace E
open Finset Polynomial MeasureTheory
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integral_sq_finite_sum {I A : Type*} [Fintype I] [MeasurableSpace A]
   (μ : Measure A) (v : I → A → ℝ) (c : I → ℝ)
   (hv : ∀ i j, Integrable (fun x => v i x * v j x) μ) :
   (∫ x, (∑ i, c i * v i x) ^ 2 ∂μ) =
     ∑ i, ∑ j, c i * c j * ∫ x, v i x * v j x ∂μ := by
 have hi (i j : I) : Integrable (fun x => (c i * v i x) * (c j * v j x)) μ := by
   convert (hv i j).const_mul (c i * c j) using 1
   funext x
   ring
 simp_rw [pow_two, sum_mul, mul_sum]
 rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
 apply sum_congr rfl
 intro i _
 rw [integral_finsetSum _ (fun j _ => hi i j)]
 apply sum_congr rfl
 intro j _
 have heq : (fun x => (c i * v i x) * (c j * v j x)) =
     (fun x => (c i * c j) * (v i x * v j x)) := by funext x; ring
 rw [heq, integral_const_mul]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integral_chebyshev_pair (i j : ℕ) :
   (∫ x, (Chebyshev.T ℝ i).eval x * (Chebyshev.T ℝ j).eval x ∂Chebyshev.measureT) =
     if i = j then (if i = 0 then Real.pi else Real.pi / 2) else 0 := by
 by_cases hij : i = j
 · subst j
   rw [ite_eq_left rfl]
   by_cases hi : i = 0
   · subst i
     simpa using Chebyshev.integral_eval_T_real_mul_self_measureT_zero
   · rw [ite_eq_right hi]
     exact Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hi
 · rw [ite_eq_right hij]
   exact Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
noncomputable def chebyshevRealSeries {D : ℕ} (c : Fin D → ℝ) (x : ℝ) : ℝ :=
 ∑ j, c j * (Chebyshev.T ℝ (j : ℕ)).eval x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
noncomputable def chebyshevSeries {D : ℕ} (c : Fin D → ℂ) (x : ℝ) : ℂ :=
 ∑ j, c j * Complex.ofReal ((Chebyshev.T ℝ (j : ℕ)).eval x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integral_chebyshev_realSeries_sq {D : ℕ} (c : Fin D → ℝ) :
   (∫ x, chebyshevRealSeries c x ^ 2 ∂Chebyshev.measureT) =
     ∑ j : Fin D, (if (j : ℕ) = 0 then Real.pi else Real.pi / 2) * c j ^ 2 := by
 unfold chebyshevRealSeries
 rw [integral_sq_finite_sum]
 · apply sum_congr rfl
   intro i _
   simp_rw [integral_chebyshev_pair]
   have heq (j : Fin D) : ((i : ℕ) = (j : ℕ)) ↔ i = j := Fin.val_inj
   simp_rw [heq]
   simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
   split_ifs <;> ring
 · intro i j
   exact Chebyshev.integrable_measureT (by fun_prop)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem chebyshevSeries_norm_sq {D : ℕ} (c : Fin D → ℂ) (x : ℝ) :
   ‖chebyshevSeries c x‖ ^ 2 =
     chebyshevRealSeries (fun j => (c j).re) x ^ 2 +
     chebyshevRealSeries (fun j => (c j).im) x ^ 2 := by
 rw [Complex.sq_norm]
 simp only [Complex.normSq_apply, chebyshevSeries, chebyshevRealSeries,
   Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
   Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
 ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integral_chebyshevSeries_norm_sq {D : ℕ} (c : Fin D → ℂ) :
   (∫ x, ‖chebyshevSeries c x‖ ^ 2 ∂Chebyshev.measureT) =
     ∑ j : Fin D, (if (j : ℕ) = 0 then Real.pi else Real.pi / 2) * ‖c j‖ ^ 2 := by
 simp_rw [chebyshevSeries_norm_sq]
 rw [integral_add, integral_chebyshev_realSeries_sq, integral_chebyshev_realSeries_sq,
   ← sum_add_distrib]
 · apply sum_congr rfl
   intro j _
   rw [Complex.sq_norm]
   simp only [Complex.normSq_apply]
   ring
 · exact Chebyshev.integrable_measureT (by unfold chebyshevRealSeries; fun_prop)
 · exact Chebyshev.integrable_measureT (by unfold chebyshevRealSeries; fun_prop)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cosineSeries_energy_lower {D : ℕ} (c : Fin D → ℂ) :
   (Real.pi / 2) * ∑ j, ‖c j‖ ^ 2 ≤
     ∫ θ in (0 : ℝ)..Real.pi, ‖chebyshevSeries c (Real.cos θ)‖ ^ 2 := by
 rw [← Chebyshev.integral_measureT_eq_integral_cos
   (f := fun x => ‖chebyshevSeries c x‖ ^ 2), integral_chebyshevSeries_norm_sq, mul_sum]
 apply sum_le_sum
 intro j _
 apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
 split_ifs
 · linarith [Real.pi_pos]
 · exact le_rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem chebyshevSeries_pointwise_sq_le {D : ℕ} (c : Fin D → ℂ) {x : ℝ}
   (hx : |x| ≤ 1) :
   ‖chebyshevSeries c x‖ ^ 2 ≤ (D : ℝ) * ∑ j, ‖c j‖ ^ 2 := by
 have hnorm : ‖chebyshevSeries c x‖ ≤ ∑ j, ‖c j‖ := by
   refine (norm_sum_le _ _).trans (sum_le_sum ?_)
   intro j _
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
   exact mul_le_of_le_one_right (norm_nonneg _) (Chebyshev.abs_eval_T_real_le_one (j : ℕ) hx)
 have hsq : ‖chebyshevSeries c x‖ ^ 2 ≤ (∑ j, ‖c j‖) ^ 2 :=
   pow_le_pow_left₀ (norm_nonneg _) hnorm 2
 have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D))
   (fun _ => (1 : ℝ)) (fun j => ‖c j‖)
 simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hCS
 exact hsq.trans hCS
end E

namespace E
open MeasureTheory intervalIntegral
theorem integral_split_three (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ) :
   (∫ x in a..d, f x) =
     (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
 rw [integral_add_adjacent_intervals (hf.intervalIntegrable a b) (hf.intervalIntegrable b c),
   integral_add_adjacent_intervals (hf.intervalIntegrable a c) (hf.intervalIntegrable c d)]
theorem sin_lower_on_trimmed_interval {δ x : ℝ} (hδ : 0 ≤ δ)
   (hx : x ∈ Set.Icc δ (Real.pi - δ)) : 2 * δ / Real.pi ≤ Real.sin x := by
 have hx0 : 0 ≤ x := hδ.trans hx.1
 have hxpi : x ≤ Real.pi := by linarith [hx.2]
 by_cases hhalf : x ≤ Real.pi / 2
 · calc
     _ ≤ 2 / Real.pi * x := by
       have h := mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ 2 / Real.pi)
       calc
         _ = 2 / Real.pi * δ := by ring
         _ ≤ _ := h
     _ ≤ _ := Real.mul_le_sin hx0 hhalf
 · have hrange : 0 ≤ Real.pi - x ∧ Real.pi - x ≤ Real.pi / 2 := by constructor <;> linarith
   calc
     _ ≤ 2 / Real.pi * (Real.pi - x) := by
       have h := mul_le_mul_of_nonneg_left (show δ ≤ Real.pi - x by linarith [hx.2])
         (by positivity : 0 ≤ 2 / Real.pi)
       calc
         _ = 2 / Real.pi * δ := by ring
         _ ≤ _ := h
     _ ≤ Real.sin (Real.pi - x) := Real.mul_le_sin hrange.1 hrange.2
     _ = _ := Real.sin_pi_sub x
theorem sine_weighted_integral_lower (f : ℝ → ℝ) (hf : Continuous f)
   (hnonneg : ∀ x, 0 ≤ f x) (B δ : ℝ)
   (hδ : 0 ≤ δ) (hδhalf : δ ≤ Real.pi / 2)
   (hbound : ∀ x ∈ Set.Icc 0 Real.pi, f x ≤ B) :
   ((∫ x in (0 : ℝ)..Real.pi, f x) - 2 * δ * B) * (2 * δ / Real.pi) ≤
     ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin x := by
 have hmiddle : δ ≤ Real.pi - δ := by linarith
 have hright : Real.pi - δ ≤ Real.pi := by linarith
 have hleftpi : δ ≤ Real.pi := by linarith [Real.pi_pos]
 have hleft : (∫ x in (0 : ℝ)..δ, f x) ≤ δ * B := by
   calc
     _ ≤ ∫ _x in (0 : ℝ)..δ, B := integral_mono_on hδ (hf.intervalIntegrable _ _)
       (continuous_const.intervalIntegrable _ _) (fun x hx => hbound x ⟨hx.1, hx.2.trans hleftpi⟩)
     _ = _ := by simp
 have htail : (∫ x in (Real.pi - δ)..Real.pi, f x) ≤ δ * B := by
   calc
     _ ≤ ∫ _x in (Real.pi - δ)..Real.pi, B := integral_mono_on hright (hf.intervalIntegrable _ _)
       (continuous_const.intervalIntegrable _ _) (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
     _ = _ := by simp
 have hsplit := integral_split_three f hf 0 δ (Real.pi - δ) Real.pi
 have hmass : (∫ x in (0 : ℝ)..Real.pi, f x) - 2 * δ * B ≤
     ∫ x in δ..(Real.pi - δ), f x := by linarith
 have hw : Continuous (fun x => f x * Real.sin x) := hf.mul Real.continuous_sin
 have hleftw : 0 ≤ ∫ x in (0 : ℝ)..δ, f x * Real.sin x :=
   integral_nonneg hδ (fun x hx => mul_nonneg (hnonneg x)
     (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hleftpi)))
 have hrightw : 0 ≤ ∫ x in (Real.pi - δ)..Real.pi, f x * Real.sin x :=
   integral_nonneg hright (fun x hx => mul_nonneg (hnonneg x)
     (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) hx.2))
 have hsplitw := integral_split_three (fun x => f x * Real.sin x) hw 0 δ (Real.pi - δ) Real.pi
 have hmidw : (2 * δ / Real.pi) * (∫ x in δ..(Real.pi - δ), f x) ≤
     ∫ x in δ..(Real.pi - δ), f x * Real.sin x := by
   rw [← intervalIntegral.integral_const_mul]
   apply integral_mono_on hmiddle ((continuous_const.mul hf).intervalIntegrable _ _) (hw.intervalIntegrable _ _)
   intro x hx
   have h := mul_le_mul_of_nonneg_left (sin_lower_on_trimmed_interval hδ hx) (hnonneg x)
   change (2 * δ / Real.pi) * f x ≤ f x * Real.sin x
   nlinarith
 have hscale := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * δ / Real.pi)
 nlinarith
theorem cosineSeries_sine_energy_lower {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
   Real.pi / (16 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
     ∫ θ in (0 : ℝ)..Real.pi, ‖chebyshevSeries c (Real.cos θ)‖ ^ 2 * Real.sin θ := by
 let S : ℝ := ∑ j, ‖c j‖ ^ 2
 let δ := Real.pi / (8 * (D : ℝ))
 have hDR : (0 : ℝ) < D := by exact_mod_cast hD
 have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
 have hδ : 0 ≤ δ := by dsimp [δ]; positivity
 have hδhalf : δ ≤ Real.pi / 2 := by
   dsimp [δ]
   apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by nlinarith)
 have hf : Continuous (fun θ => ‖chebyshevSeries c (Real.cos θ)‖ ^ 2) := by
   unfold chebyshevSeries
   fun_prop
 have h := sine_weighted_integral_lower _ hf (fun θ => sq_nonneg _) ((D : ℝ) * S) δ hδ hδhalf
   (fun θ _ => chebyshevSeries_pointwise_sq_le c (Real.abs_cos_le_one θ))
 have hlow := cosineSeries_energy_lower c
 have hc : 2 * δ / Real.pi = 1 / (4 * (D : ℝ)) := by
   dsimp [δ]
   field_simp
   ring
 have hloss : 2 * δ * ((D : ℝ) * S) = Real.pi / 4 * S := by
   dsimp [δ]
   field_simp
   ring
 rw [hc, hloss] at h
 have hcmp := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 1 / (4 * (D : ℝ)))
 change Real.pi / 2 * S * (1 / (4 * (D : ℝ))) ≤ _ at hcmp
 have heq : Real.pi / (16 * (D : ℝ)) * S =
     (Real.pi / 2 * S - Real.pi / 4 * S) * (1 / (4 * (D : ℝ))) := by ring
 rw [heq]
 nlinarith
end E

namespace E
open Finset Polynomial MeasureTheory intervalIntegral
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
noncomputable def shiftedChebyshevSeries {D : ℕ} (c : Fin D → ℂ) (x : ℝ) : ℂ :=
 ∑ j, c j * (shiftedChebyshev ℂ (j : ℕ)).eval (x : ℂ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shiftedChebyshevSeries_eq {D : ℕ} (c : Fin D → ℂ) (x : ℝ) :
   shiftedChebyshevSeries c x = chebyshevSeries c (2 * x - 1) := by
 unfold shiftedChebyshevSeries chebyshevSeries
 apply sum_congr rfl
 intro j _
 rw [shiftedChebyshev_complex_eval, shiftedChebyshev_eval]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem integral_cos_sine_substitution (g : ℝ → ℝ) (hg : Continuous g) :
   (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ) =
     ∫ x in (-1 : ℝ)..1, g x := by
 have h := integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
   (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := g)
   (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) hg
 simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi] at h
 have hfun : (fun θ => g (Real.cos θ) * -Real.sin θ) =
     (fun θ => -(g (Real.cos θ) * Real.sin θ)) := by funext θ; ring
 rw [hfun, intervalIntegral.integral_neg, integral_symm (a := (-1 : ℝ)) (b := 1)] at h
 exact neg_injective h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shiftedChebyshevSeries_integral_norm_sq {D : ℕ} (c : Fin D → ℂ) :
   (∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2) =
     (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ‖chebyshevSeries c x‖ ^ 2 := by
 simp_rw [shiftedChebyshevSeries_eq]
 have h := integral_comp_mul_sub (a := (0 : ℝ)) (b := (1 : ℝ))
   (fun x => ‖chebyshevSeries c x‖ ^ 2) (by norm_num : (2 : ℝ) ≠ 0) 1
 norm_num at h ⊢
 exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shiftedChebyshevSeries_continuous_energy_lower {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
   Real.pi / (32 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
     ∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2 := by
 have hg : Continuous (fun x => ‖chebyshevSeries c x‖ ^ 2) := by
   unfold chebyshevSeries
   fun_prop
 have h := cosineSeries_sine_energy_lower hD c
 rw [integral_cos_sine_substitution _ hg] at h
 rw [shiftedChebyshevSeries_integral_norm_sq]
 have hhalf := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
 convert hhalf using 1
 ring
end E

namespace E
open Finset MeasureTheory intervalIntegral
theorem uniform_cell_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   (f : ℝ → E) (hf : Continuous f)
   (K : ℝ) (hK : 0 ≤ K)
   (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
     ‖f x - f y‖ ≤ K * |x - y|)
   (L n : ℕ) (hL : 0 < L) (hn : n < L) :
   ‖(1 / (L : ℝ)) • f ((n : ℝ) / L) -
       ∫ x in ((n : ℝ) / L)..((n + 1 : ℕ) : ℝ) / L, f x‖ ≤ K / (L : ℝ) ^ 2 := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 let a : ℝ := (n : ℝ) / L
 let b : ℝ := ((n + 1 : ℕ) : ℝ) / L
 have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hLR.le
 have hb : b ≤ 1 := (div_le_one hLR).mpr (by exact_mod_cast Nat.succ_le_of_lt hn)
 have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hLR.le
 have hwidth : b - a = 1 / (L : ℝ) := by dsimp [a, b]; push_cast; ring
 have hcell : ‖∫ x in a..b, f a - f x‖ ≤ (K / L) * |b - a| := by
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro x hx
   have hxx : x ∈ Set.Icc a b := (Set.uIoc_of_le hab ▸ hx) |> Set.Ioc_subset_Icc_self
   have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hxx.1, hxx.2.trans hb⟩
   have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
   have h := hLip a ha01 x hx01
   rw [abs_of_nonpos (sub_nonpos.mpr hxx.1)] at h
   have hdx : -(a - x) ≤ 1 / (L : ℝ) := by linarith [hxx.2]
   have hmul := mul_le_mul_of_nonneg_left hdx hK
   calc
     _ ≤ K * -(a - x) := h
     _ ≤ K * (1 / L) := hmul
     _ = _ := by ring
 have heq : (1 / (L : ℝ)) • f a - (∫ x in a..b, f x) =
     ∫ x in a..b, f a - f x := by
   rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
     intervalIntegral.integral_const, hwidth]
 change ‖(1 / (L : ℝ)) • f a - (∫ x in a..b, f x)‖ ≤ _
 rw [heq]
 calc
   _ ≤ (K / L) * |b - a| := hcell
   _ = K / (L : ℝ) ^ 2 := by rw [hwidth, abs_of_pos (by positivity)]; ring
theorem uniform_sampling_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   (f : ℝ → E) (hf : Continuous f)
   (K : ℝ) (hK : 0 ≤ K)
   (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
     ‖f x - f y‖ ≤ K * |x - y|)
   (L : ℕ) (hL : 0 < L) :
   ‖(1 / (L : ℝ)) • (∑ n ∈ range L, f ((n : ℝ) / L)) -
       ∫ x in (0 : ℝ)..1, f x‖ ≤ K / L := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 have hsum := sum_integral_adjacent_intervals (f := f) (μ := volume)
   (a := fun n => (n : ℝ) / L) (n := L)
   (fun k _ => hf.intervalIntegrable ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L))
 simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hLR)] at hsum
 rw [← hsum, Finset.smul_sum, ← sum_sub_distrib]
 calc
   _ ≤ ∑ n ∈ range L,
       ‖(1 / (L : ℝ)) • f ((n : ℝ) / L) -
         ∫ x in ((n : ℝ) / L)..((n + 1 : ℕ) : ℝ) / L, f x‖ := norm_sum_le _ _
   _ ≤ ∑ _n ∈ range L, K / (L : ℝ) ^ 2 :=
     sum_le_sum (fun n hn => uniform_cell_error_le f hf K hK hLip L n hL (mem_range.mp hn))
   _ = K / L := by simp; field_simp
end E

namespace E
open Finset Polynomial MeasureTheory
noncomputable def chebyshevCoefficientMass {D : ℕ} (c : Fin D → ℂ) : ℝ := ∑ j, ‖c j‖
theorem chebyshevCoefficientMass_nonneg {D : ℕ} (c : Fin D → ℂ) :
   0 ≤ chebyshevCoefficientMass c := sum_nonneg (fun _ _ => norm_nonneg _)
theorem chebyshevCoefficientMass_sq_le {D : ℕ} (c : Fin D → ℂ) :
   chebyshevCoefficientMass c ^ 2 ≤ (D : ℝ) * ∑ j, ‖c j‖ ^ 2 := by
 have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D))
   (fun _ => (1 : ℝ)) (fun j => ‖c j‖)
 simpa only [chebyshevCoefficientMass, one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
   nsmul_eq_mul, mul_one] using h
theorem shiftedChebyshevSeries_norm_le {D : ℕ} (c : Fin D → ℂ) {x : ℝ}
   (hx : x ∈ Set.Icc (0 : ℝ) 1) :
   ‖shiftedChebyshevSeries c x‖ ≤ chebyshevCoefficientMass c := by
 refine (norm_sum_le _ _).trans (sum_le_sum ?_)
 intro j _
 rw [norm_mul]
 exact mul_le_of_le_one_right (norm_nonneg _) (shiftedChebyshev_complex_norm_le j hx)
theorem shiftedChebyshevSeries_difference_le {D : ℕ} (c : Fin D → ℂ) {x y : ℝ}
   (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
   ‖shiftedChebyshevSeries c x - shiftedChebyshevSeries c y‖ ≤
     2 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c * |x - y| := by
 unfold shiftedChebyshevSeries
 rw [← sum_sub_distrib]
 calc
   _ ≤ ∑ j, ‖c j * (shiftedChebyshev ℂ j).eval (x : ℂ) -
       c j * (shiftedChebyshev ℂ j).eval (y : ℂ)‖ := norm_sum_le _ _
   _ ≤ ∑ j, ‖c j‖ * (2 * (D : ℝ) ^ 2 * |x - y|) := by
     apply sum_le_sum
     intro j _
     rw [← mul_sub, norm_mul, shiftedChebyshev_complex_eval, shiftedChebyshev_complex_eval,
       ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
     apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
     have h := shiftedChebyshev_real_difference_le (j : ℕ) hy hx
     have hj : (j : ℝ) ≤ D := by exact_mod_cast j.isLt.le
     have hsq : (j : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg j.val (α := ℝ)]
     have hmul := mul_le_mul_of_nonneg_right hsq (abs_nonneg (x - y))
     nlinarith
   _ = _ := by rw [← sum_mul]; unfold chebyshevCoefficientMass; ring
theorem norm_sq_difference_le (u v : ℂ) (B : ℝ)
   (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
   |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * B * ‖u - v‖ := by
 have hsum : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
 have heq : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
 rw [heq, abs_mul, abs_of_nonneg hsum]
 have h := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) hsum
 have h' := mul_le_mul_of_nonneg_left (show ‖u‖ + ‖v‖ ≤ 2 * B by linarith) (norm_nonneg (u - v))
 nlinarith
theorem shiftedChebyshevSeries_norm_sq_difference_le {D : ℕ} (c : Fin D → ℂ) {x y : ℝ}
   (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
   |‖shiftedChebyshevSeries c x‖ ^ 2 - ‖shiftedChebyshevSeries c y‖ ^ 2| ≤
     4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2 * |x - y| := by
 have h := norm_sq_difference_le _ _ (chebyshevCoefficientMass c)
   (shiftedChebyshevSeries_norm_le c hx) (shiftedChebyshevSeries_norm_le c hy)
 have h' := mul_le_mul_of_nonneg_left (shiftedChebyshevSeries_difference_le c hx hy)
   (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chebyshevCoefficientMass_nonneg c))
 nlinarith
theorem shiftedChebyshevSeries_sampling_error {D : ℕ} (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
   |(1 / (L : ℝ)) * (∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) -
       ∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2| ≤
     (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L := by
 have hf : Continuous (fun x => ‖shiftedChebyshevSeries c x‖ ^ 2) := by
   unfold shiftedChebyshevSeries
   fun_prop
 simpa only [Real.norm_eq_abs, smul_eq_mul] using uniform_sampling_error_le _ hf
   (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) (by positivity)
   (fun x hx y hy => by
     rw [Real.norm_eq_abs]
     exact shiftedChebyshevSeries_norm_sq_difference_le c hx hy) L hL
theorem shiftedChebyshevSeries_sampled_energy_lower {D : ℕ} (hD : 0 < D)
   (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
   (Real.pi / (32 * (D : ℝ)) - 4 * (D : ℝ) ^ 3 / L) * (∑ j, ‖c j‖ ^ 2) ≤
     (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
 have herror := (abs_le.mp (shiftedChebyshevSeries_sampling_error c L hL)).1
 have hlow := shiftedChebyshevSeries_continuous_energy_lower hD c
 have hB := mul_le_mul_of_nonneg_left (chebyshevCoefficientMass_sq_le c)
   (by positivity : 0 ≤ 4 * (D : ℝ) ^ 2 / L)
 ring_nf at herror hlow hB ⊢
 nlinarith
theorem shiftedChebyshevSeries_sampled_half_energy_lower {D : ℕ} (hD : 0 < D)
   (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L)
   (hlarge : 256 * (D : ℝ) ^ 4 ≤ Real.pi * L) :
   Real.pi / (64 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
     (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
 have hDR : (0 : ℝ) < D := by exact_mod_cast hD
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 have he : 4 * (D : ℝ) ^ 3 / L ≤ Real.pi / (64 * (D : ℝ)) := by
   apply (div_le_div_iff₀ hLR (by positivity : 0 < 64 * (D : ℝ))).mpr
   nlinarith [hlarge]
 have h := shiftedChebyshevSeries_sampled_energy_lower hD c L hL
 have hcoef : Real.pi / (64 * (D : ℝ)) ≤
     Real.pi / (32 * (D : ℝ)) - 4 * (D : ℝ) ^ 3 / L := by
   have hp : Real.pi / (32 * (D : ℝ)) = 2 * (Real.pi / (64 * (D : ℝ))) := by ring
   linarith
 exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _ => sq_nonneg _))).trans h
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
theorem matrix_sum_re_ge_diagonal {I : Type*} [Fintype I] [DecidableEq I]
   (G : I → I → ℂ) (E : ℝ) (hE : 0 ≤ E)
   (hG : ∀ i j, i ≠ j → ‖G i j‖ ≤ E) :
   (∑ i, (G i i).re) - (Fintype.card I : ℝ) ^ 2 * E ≤
     ∑ i, ∑ j, (G i j).re := by
 have hterm (i j : I) : (if i = j then (G i i).re else 0) - E ≤ (G i j).re := by
   by_cases hij : i = j
   · subst j
     simp only [ite_true]
     linarith
   · rw [ite_eq_right hij, zero_sub]
     exact (abs_le.mp ((abs_re_le_norm (G i j)).trans (hG i j hij))).1
 have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
   sum_le_sum (s := (univ : Finset I)) (fun j _ => hterm i j))
 have heq : (∑ i, ∑ j, ((if i = j then (G i i).re else 0) - E)) =
     (∑ i, (G i i).re) - (Fintype.card I : ℝ) ^ 2 * E := by
   simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
   ring
 rwa [heq] at hsum
theorem discreteGram_self_re {I A : Type*} (S : Finset A) (v : I → A → ℂ) (i : I) :
   (discreteGram S v i i).re = ∑ n ∈ S, ‖v i n‖ ^ 2 := by
 rw [discreteGram, re_sum]
 apply sum_congr rfl
 intro n _
 exact (complex_sq_norm_re _).symm
theorem discrete_sum_energy_ge_diagonal {I A : Type*} [Fintype I] [DecidableEq I]
   (S : Finset A) (v : I → A → ℂ) (E : ℝ) (hE : 0 ≤ E)
   (hG : ∀ i j, i ≠ j → ‖discreteGram S v i j‖ ≤ E) :
   (∑ i, ∑ n ∈ S, ‖v i n‖ ^ 2) - (Fintype.card I : ℝ) ^ 2 * E ≤
     ∑ n ∈ S, ‖∑ i, v i n‖ ^ 2 := by
 have heq := discrete_energy_gram_identity S v (fun _ => (1 : ℂ))
 simp only [one_mul, map_one] at heq
 rw [heq]
 have h := matrix_sum_re_ge_diagonal (discreteGram S v) E hE hG
 simpa only [discreteGram_self_re] using h
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
theorem unitGrid_mem (L n : ℕ) (hL : 0 < L) (hn : n ≤ L) :
   (n : ℝ) / L ∈ Set.Icc (0 : ℝ) 1 := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 exact ⟨div_nonneg (Nat.cast_nonneg _) hLR.le,
   (div_le_one hLR).mpr (by exact_mod_cast hn)⟩
theorem unitGrid_step_abs (L n : ℕ) (hL : 0 < L) :
   |((n + 1 : ℕ) : ℝ) / L - (n : ℝ) / L| = 1 / (L : ℝ) := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 have heq : ((n + 1 : ℕ) : ℝ) / L - (n : ℝ) / L = 1 / (L : ℝ) := by push_cast; ring
 rw [heq, abs_of_pos (by positivity)]
noncomputable def chebyshevPhase {D : ℕ} (z : ℂ) (c : Fin D → ℂ) (L n : ℕ) : ℂ :=
 modulatedSequence z (fun n => shiftedChebyshevSeries c ((n : ℝ) / L)) n
theorem chebyshevPhase_norm {D : ℕ} (z : ℂ) (hz : ‖z‖ = 1)
   (c : Fin D → ℂ) (L n : ℕ) :
   ‖chebyshevPhase z c L n‖ = ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ := by
 simp only [chebyshevPhase, modulatedSequence, norm_mul, norm_pow, hz, one_pow, mul_one]
theorem chebyshev_sample_step_le {D : ℕ} (c : Fin D → ℂ) (B : ℝ)
   (hB : chebyshevCoefficientMass c ≤ B) (L : ℕ) (hL : 0 < L)
   (n : ℕ) (hn : n < L - 1) :
   ‖shiftedChebyshevSeries c (((n + 1 : ℕ) : ℝ) / L) -
     shiftedChebyshevSeries c ((n : ℝ) / L)‖ ≤ (2 * (D : ℝ) ^ 2 * B) / L := by
 have h := shiftedChebyshevSeries_difference_le c
   (unitGrid_mem L (n + 1) hL (by omega)) (unitGrid_mem L n hL (by omega))
 rw [unitGrid_step_abs L n hL] at h
 have hmul := mul_le_mul_of_nonneg_left hB
   (by positivity : 0 ≤ 2 * (D : ℝ) ^ 2 * (1 / L))
 ring_nf at h hmul ⊢
 nlinarith
theorem chebyshevPhase_cross_bound {D : ℕ} (a b : Fin D → ℂ)
   (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
   (B δ : ℝ) (hB : 0 ≤ B) (ha : chebyshevCoefficientMass a ≤ B)
   (hb : chebyshevCoefficientMass b ≤ B) (hδ : 0 < δ) (hsep : δ ≤ ‖conj x * y - 1‖)
   (L : ℕ) (hL : 0 < L) :
   ‖∑ n ∈ range L, conj (chebyshevPhase x a L n) * chebyshevPhase y b L n‖ ≤
     (1 + 4 * (D : ℝ) ^ 2) * B ^ 2 * (2 / δ) := by
 have h := modulated_discreteGram_offDiagonal_le
   (fun n => shiftedChebyshevSeries a ((n : ℝ) / L))
   (fun n => shiftedChebyshevSeries b ((n : ℝ) / L)) x y hx hy L hL B
   (2 * (D : ℝ) ^ 2 * B) δ hB (by positivity) hδ hsep
   (fun n hn => (shiftedChebyshevSeries_norm_le a (unitGrid_mem L n hL hn.le)).trans ha)
   (fun n hn => (shiftedChebyshevSeries_norm_le b (unitGrid_mem L n hL hn.le)).trans hb)
   (fun n hn => chebyshev_sample_step_le a B ha L hL n hn)
   (fun n hn => chebyshev_sample_step_le b B hb L hL n hn)
 change ‖∑ n ∈ range L, conj (chebyshevPhase x a L n) * chebyshevPhase y b L n‖ ≤ _ at h
 convert h using 1
 ring
theorem chebyshev_sample_energy_mass_lower {D : ℕ} (hD : 0 < D)
   (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
   (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
     4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2 ≤
       ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 have he := (abs_le.mp (shiftedChebyshevSeries_sampling_error c L hL)).1
 have hl := shiftedChebyshevSeries_continuous_energy_lower hD c
 have hn : (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
     (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L ≤
       (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by linarith
 have hmul := mul_le_mul_of_nonneg_left hn hLR.le
 calc
   _ = (L : ℝ) * ((Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
       (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L) := by field_simp
   _ ≤ (L : ℝ) * ((1 / (L : ℝ)) * ∑ n ∈ range L,
       ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) := hmul
   _ = _ := by field_simp
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
noncomputable def totalChebyshevMass {I : Type*} [Fintype I] {D : ℕ}
   (c : I → Fin D → ℂ) : ℝ := ∑ i, chebyshevCoefficientMass (c i)
theorem totalChebyshevMass_nonneg {I : Type*} [Fintype I] {D : ℕ}
   (c : I → Fin D → ℂ) : 0 ≤ totalChebyshevMass c :=
 sum_nonneg (fun i _ => chebyshevCoefficientMass_nonneg (c i))
theorem chebyshevMass_le_total {I : Type*} [Fintype I] {D : ℕ}
   (c : I → Fin D → ℂ) (i : I) : chebyshevCoefficientMass (c i) ≤ totalChebyshevMass c :=
 single_le_sum (fun j _ => chebyshevCoefficientMass_nonneg (c j)) (mem_univ i)
theorem totalChebyshevMass_sq_le {I : Type*} [Fintype I] {D : ℕ}
   (c : I → Fin D → ℂ) :
   totalChebyshevMass c ^ 2 ≤ (Fintype.card I : ℝ) * D * ∑ i, ∑ j, ‖c i j‖ ^ 2 := by
 have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Fin D))
   (fun _ => (1 : ℝ)) (fun ij => ‖c ij.1 ij.2‖)
 simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
   nsmul_eq_mul, mul_one, Fintype.sum_prod_type, Nat.cast_mul,
   totalChebyshevMass, chebyshevCoefficientMass] using h
noncomputable def chebyshevMixingCost (R D : ℕ) (δ : ℝ) : ℝ :=
 4 * R * (D : ℝ) ^ 2 + (R : ℝ) ^ 2 * (1 + 4 * (D : ℝ) ^ 2) * (2 / δ)
theorem mixedChebyshev_energy_mass_lower {I : Type*} [Fintype I] [DecidableEq I]
   {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
   (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
   (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
   (L : ℕ) (hL : 0 < L) :
   (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) -
       chebyshevMixingCost (Fintype.card I) D δ * totalChebyshevMass c ^ 2 ≤
     ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
 let B := totalChebyshevMass c
 let R := Fintype.card I
 let E := (1 + 4 * (D : ℝ) ^ 2) * B ^ 2 * (2 / δ)
 let v : I → ℕ → ℂ := fun i => chebyshevPhase (z i) (c i) L
 have hB := totalChebyshevMass_nonneg c
 have hBi (i : I) : chebyshevCoefficientMass (c i) ≤ B := chebyshevMass_le_total c i
 have hcross := discrete_sum_energy_ge_diagonal (range L) v E (by dsimp [E]; positivity)
   (fun i j hij => chebyshevPhase_cross_bound (c i) (c j) (z i) (z j) (hz i) (hz j)
     B δ hB (hBi i) (hBi j) hδ (hsep i j hij) L hL)
 have hdiag (i : I) :
     (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c i j‖ ^ 2) -
       4 * (D : ℝ) ^ 2 * B ^ 2 ≤ ∑ n ∈ range L, ‖v i n‖ ^ 2 := by
   have h := chebyshev_sample_energy_mass_lower hD (c i) L hL
   have hsquare := pow_le_pow_left₀ (chebyshevCoefficientMass_nonneg (c i)) (hBi i) 2
   have hcost := mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 4 * (D : ℝ) ^ 2)
   have hv : (∑ n ∈ range L, ‖v i n‖ ^ 2) =
       ∑ n ∈ range L, ‖shiftedChebyshevSeries (c i) ((n : ℝ) / L)‖ ^ 2 := by
     apply sum_congr rfl
     intro n _
     dsimp only [v]
     rw [chebyshevPhase_norm _ (hz i)]
   rw [hv]
   linarith
 have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ => hdiag i)
 simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
 dsimp only [E, R] at hcross
 change _ ≤ ∑ n ∈ range L, ‖∑ i, v i n‖ ^ 2
 unfold chebyshevMixingCost
 change (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) -
     (4 * (Fintype.card I : ℝ) * (D : ℝ) ^ 2 +
       (Fintype.card I : ℝ) ^ 2 * (1 + 4 * (D : ℝ) ^ 2) * (2 / δ)) * B ^ 2 ≤ _
 nlinarith
theorem mixedChebyshev_energy_lower {I : Type*} [Fintype I] [DecidableEq I]
   {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
   (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
   (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
   (L : ℕ) (hL : 0 < L) :
   ((L : ℝ) * (Real.pi / (32 * (D : ℝ))) -
       chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D) *
         (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
     ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
 have h := mixedChebyshev_energy_mass_lower hD c z hz δ hδ hsep L hL
 have hcost : 0 ≤ chebyshevMixingCost (Fintype.card I) D δ := by
   unfold chebyshevMixingCost
   positivity
 have hm := mul_le_mul_of_nonneg_left (totalChebyshevMass_sq_le c) hcost
 nlinarith
theorem mixedChebyshev_half_energy_lower {I : Type*} [Fintype I] [DecidableEq I]
   {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
   (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
   (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
   (L : ℕ) (hL : 0 < L)
   (hbudget : chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D ≤
     (L : ℝ) * (Real.pi / (64 * (D : ℝ)))) :
   (L : ℝ) * (Real.pi / (64 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
     ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
 have h := mixedChebyshev_energy_lower hD c z hz δ hδ hsep L hL
 have hp : Real.pi / (32 * (D : ℝ)) = 2 * (Real.pi / (64 * (D : ℝ))) := by ring
 have hcoef : (L : ℝ) * (Real.pi / (64 * (D : ℝ))) ≤
     (L : ℝ) * (Real.pi / (32 * (D : ℝ))) -
       chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D := by
   rw [hp]
   linarith
 exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _ => sum_nonneg
   (fun _ _ => sq_nonneg _)))).trans h
end E

namespace E
open Finset Complex
open scoped ComplexConjugate
theorem cyclotomicRootIndex_card_le (N : ℕ) :
   Fintype.card (CyclotomicRootIndex (Icc 1 N)) ≤ N ^ 2 := by
 classical
 change Fintype.card (Σ n : ↥(Icc 1 N), ↥(primitiveRoots (n : ℕ) ℂ)) ≤ N ^ 2
 rw [Fintype.card_sigma]
 have hcard (n : ↥(Icc 1 N)) : Fintype.card ↥(primitiveRoots (n : ℕ) ℂ) =
     (n : ℕ).totient := by
   rw [Fintype.card_coe]
   exact (isPrimitiveRoot_exp (n : ℕ) (Nat.ne_of_gt (mem_Icc.mp n.property).1)).card_primitiveRoots
 simp_rw [hcard]
 calc
   (∑ n : ↥(Icc 1 N), (n : ℕ).totient) ≤ ∑ _n : ↥(Icc 1 N), N := by
     apply sum_le_sum
     intro n _
     exact (Nat.totient_le n).trans (mem_Icc.mp n.property).2
   _ = N ^ 2 := by simp [Nat.card_Icc, pow_two]
theorem chebyshevMixingCost_polynomial_bound (R D N : ℕ)
   (hD : 0 < D) (hN : 0 < N) (hR : R ≤ N ^ 2) :
   chebyshevMixingCost R D (1 / (N : ℝ) ^ 2) * (R : ℝ) * D ≤
     16 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by
 have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
 have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
 have hRR : (R : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hR
 have hN4 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hNR (by omega)
 have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ hDR (by omega)
 calc
   _ = 4 * (R : ℝ) ^ 2 * (D : ℝ) ^ 3 +
       2 * (R : ℝ) ^ 3 * (N : ℝ) ^ 2 * D +
       8 * (R : ℝ) ^ 3 * (N : ℝ) ^ 2 * (D : ℝ) ^ 3 := by
     unfold chebyshevMixingCost
     field_simp
     ring
   _ ≤ 4 * ((N : ℝ) ^ 2) ^ 2 * (D : ℝ) ^ 3 +
       2 * ((N : ℝ) ^ 2) ^ 3 * (N : ℝ) ^ 2 * D +
       8 * ((N : ℝ) ^ 2) ^ 3 * (N : ℝ) ^ 2 * (D : ℝ) ^ 3 := by gcongr
   _ = 4 * (N : ℝ) ^ 4 * (D : ℝ) ^ 3 +
       2 * (N : ℝ) ^ 8 * D + 8 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by ring
   _ ≤ 4 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 +
       2 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 + 8 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by gcongr
   _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 8 * (D : ℝ) ^ 3 by positivity]
theorem cyclotomicChebyshev_energy_lower (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
   (c : CyclotomicRootIndex (Icc 1 N) → Fin D → ℂ) :
   (L : ℝ) * (Real.pi / (64 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
     ∑ n ∈ range L, ‖∑ i, chebyshevPhase (cyclotomicRootValue i) (c i) L n‖ ^ 2 := by
 classical
 have hDR : (0 : ℝ) < D := by exact_mod_cast hD
 have hNR : (0 : ℝ) < N := by exact_mod_cast hN
 apply mixedChebyshev_half_energy_lower hD c (@cyclotomicRootValue (Icc 1 N))
   (fun i => ((isPrimitiveRoot_of_mem_primitiveRoots i.2.property).isOfFinOrder
     (Nat.ne_of_gt (mem_Icc.mp i.1.property).1)).norm_eq_one)
   (1 / (N : ℝ) ^ 2) (by positivity)
   (fun i j hij => cyclotomic_rt_separation N i j hij) L hL
 have hcost := chebyshevMixingCost_polynomial_bound
   (Fintype.card (CyclotomicRootIndex (Icc 1 N))) D N hD hN (cyclotomicRootIndex_card_le N)
 have hbudget : 16 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 ≤
     (L : ℝ) * (Real.pi / (64 * (D : ℝ))) := by
   have heq : (L : ℝ) * (Real.pi / (64 * (D : ℝ))) =
       ((L : ℝ) * Real.pi) / (64 * (D : ℝ)) := by ring
   rw [heq]
   apply (le_div_iff₀ (by positivity : 0 < 64 * (D : ℝ))).mpr
   nlinarith [hlarge]
 exact hcost.trans hbudget
end E

namespace E
open Finset
def padFin {R : Type*} [Zero R] {m D : ℕ} (a : Fin m → R) (j : Fin D) : R :=
 if h : j.val < m then a ⟨j.val, h⟩ else 0
theorem padFin_castLE {R : Type*} [Zero R] {m D : ℕ}
   (a : Fin m → R) (hm : m ≤ D) (i : Fin m) :
   padFin a (Fin.castLE hm i) = a i := by
 simp [padFin, i.isLt]
theorem padFin_eq_zero {R : Type*} [Zero R] {m D : ℕ}
   (a : Fin m → R) (j : Fin D) (hj : m ≤ j.val) : padFin a j = 0 := by
 simp only [padFin, dite_eq_right (by omega : ¬j.val < m)]
theorem sum_padFin_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
   {m D : ℕ} (a : Fin m → R) (hm : m ≤ D) (v : Fin D → M) :
   (∑ j : Fin D, padFin a j • v j) = ∑ i : Fin m, a i • v (Fin.castLE hm i) := by
 classical
 let S := (univ : Finset (Fin m)).image (Fin.castLE hm)
 calc
   _ = ∑ j ∈ S, padFin a j • v j := by
     symm
     apply sum_subset (subset_univ S)
     intro j _ hj
     have hlarge : m ≤ j.val := by
       by_contra h
       have hjm : j.val < m := by omega
       have heq : Fin.castLE hm (⟨j.val, hjm⟩ : Fin m) = j := by apply Fin.ext; rfl
       exact hj (mem_image.mpr ⟨⟨j.val, hjm⟩, mem_univ _, heq⟩)
     rw [padFin_eq_zero a j hlarge, zero_smul]
   _ = _ := by
     rw [show S = (univ : Finset (Fin m)).image (Fin.castLE hm) from rfl,
       sum_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
     apply sum_congr rfl
     intro i _
     rw [padFin_castLE]
end E

namespace E
open Finset Polynomial
theorem shiftedChebyshev_expansion_top_coeff {K : Type*} [Field K] [CharZero K]
   {m : ℕ} (a : Fin m → K) (hm : 0 < m) :
   (∑ j, a j • shiftedChebyshev K j).coeff (m - 1) =
     a ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1)) := by
 rw [finsetSum_coeff, sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
 · simp only [Polynomial.coeff_smul, smul_eq_mul]
   congr 1
   rw [← shiftedChebyshev_leadingCoeff K (m - 1), leadingCoeff, shiftedChebyshev_natDegree]
 · intro j _ hj
   have hjlt : j.val < m - 1 := by
     have hjne : j.val ≠ m - 1 := fun h => hj (Fin.ext h)
     omega
   rw [Polynomial.coeff_smul, coeff_eq_zero_of_natDegree_lt (by rw [shiftedChebyshev_natDegree]; exact hjlt), smul_zero]
 · intro h
   exact False.elim (h (mem_univ _))
theorem exists_supported_chebyshev_expansion {K : Type*} [Field K] [CharZero K]
   (P : K[X]) (m D : ℕ) (hmD : m ≤ D) (hP : P.degree < m) :
   ∃ c : Fin D → K,
     (∀ j : Fin D, m ≤ j.val → c j = 0) ∧
     P = ∑ j, c j • shiftedChebyshev K j ∧
     (∀ hm : 0 < m,
       P.coeff (m - 1) = c ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1))) := by
 obtain ⟨a, ha⟩ := exists_shiftedChebyshev_expansion P m hP
 refine ⟨padFin a, fun j hj => padFin_eq_zero a j hj, ?_, ?_⟩
 · rw [sum_padFin_smul a hmD]
   exact ha
 · intro hm
   have hc := shiftedChebyshev_expansion_top_coeff a hm
   rw [← ha] at hc
   simpa [padFin, show m - 1 < m by omega] using hc
theorem exists_scaled_chebyshev_expansion {K : Type*} [Field K] [CharZero K]
   (P : K[X]) (s : K) (hs : s ≠ 0) (m D : ℕ) (hmD : m ≤ D) (hP : P.degree < m) :
   ∃ c : Fin D → K,
     (∀ j : Fin D, m ≤ j.val → c j = 0) ∧
     P.comp (C s * X) = ∑ j, c j • shiftedChebyshev K j ∧
     (∀ hm : 0 < m,
       P.coeff (m - 1) * s ^ (m - 1) =
         c ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1))) := by
 have hcomp : (P.comp (C s * X)).degree < m := by
   rw [degree_comp (by rw [degree_C_mul_X hs]; norm_num), degree_C_mul_X hs, mul_one]
   exact hP
 obtain ⟨c, hc0, hc, hctop⟩ := exists_supported_chebyshev_expansion (P.comp (C s * X)) m D hmD hcomp
 refine ⟨c, hc0, hc, ?_⟩
 intro hm
 simpa only [comp_C_mul_X_coeff] using hctop hm
theorem shiftedChebyshev_topScale_norm_le (b : ℕ) :
   ‖((2 : ℂ) ^ (b - 1) * 2 ^ b)‖ ≤ (4 : ℝ) ^ b := by
 have hn : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
 rw [norm_mul, norm_pow, norm_pow, hn]
 calc
   (2 : ℝ) ^ (b - 1) * 2 ^ b ≤ 2 ^ b * 2 ^ b := by
     apply mul_le_mul_of_nonneg_right _ (by positivity)
     exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le b 1)
   _ = 4 ^ b := by rw [← mul_pow]; norm_num
theorem scaled_chebyshev_top_norm_lower (P : ℂ[X]) (s : ℂ) (b : ℕ) (d : ℂ)
   (htop : P.coeff b * s ^ b = d * ((2 : ℂ) ^ (b - 1) * 2 ^ b)) :
   ‖P.coeff b‖ * ‖s‖ ^ b / (4 : ℝ) ^ b ≤ ‖d‖ := by
 have hn := congrArg norm htop
 simp only [norm_mul, norm_pow] at hn
 apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ b)).mpr
 calc
   _ = ‖d‖ * ‖((2 : ℂ) ^ (b - 1) * 2 ^ b)‖ := by simpa only [norm_mul, norm_pow] using hn
   _ ≤ ‖d‖ * (4 : ℝ) ^ b :=
     mul_le_mul_of_nonneg_left (shiftedChebyshev_topScale_norm_le b) (norm_nonneg _)
end E

namespace E
open Finset Polynomial
noncomputable def polynomialFrequencySum {I : Type*} [Fintype I]
   (P : I → ℂ[X]) (z : I → ℂ) (n : ℕ) : ℂ :=
 ∑ i, z i ^ n * (P i).eval (n : ℂ)
theorem scaled_chebyshev_samples {D : ℕ} (P : ℂ[X]) (d : Fin D → ℂ)
   (L : ℕ) (hL : 0 < L)
   (hd : P.comp (C (L : ℂ) * X) = ∑ j, d j • shiftedChebyshev ℂ j) (n : ℕ) :
   shiftedChebyshevSeries d ((n : ℝ) / L) = P.eval (n : ℂ) := by
 have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
 have hx : (L : ℂ) * (((n : ℝ) / L : ℝ) : ℂ) = n := by push_cast; field_simp
 have h := congrArg (fun Q : ℂ[X] => Q.eval (((n : ℝ) / L : ℝ) : ℂ)) hd
 simp only [eval_comp, eval_mul, eval_C, eval_X, hx, eval_finsetSum, eval_smul, smul_eq_mul] at h
 exact h.symm
theorem polynomialFrequency_energy_lower
   (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
   (m : CyclotomicRootIndex (Icc 1 N) → ℕ)
   (hmD : ∀ i, m i ≤ D)
   (P : CyclotomicRootIndex (Icc 1 N) → ℂ[X])
   (hP : ∀ i, (P i).degree < m i)
   (i : CyclotomicRootIndex (Icc 1 N)) (hmi : 0 < m i) :
   (L : ℝ) * (Real.pi / (64 * (D : ℝ))) *
       (‖(P i).coeff (m i - 1)‖ * (L : ℝ) ^ (m i - 1) / (4 : ℝ) ^ (m i - 1)) ^ 2 ≤
     ∑ n ∈ range L,
       ‖polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n‖ ^ 2 := by
 classical
 have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
 have hex (j : CyclotomicRootIndex (Icc 1 N)) :=
   exists_scaled_chebyshev_expansion (P j) (L : ℂ) hLc (m j) D (hmD j) (hP j)
 choose d hd0 hd hdtop using hex
 have hsample (j : CyclotomicRootIndex (Icc 1 N)) (n : ℕ) :
     chebyshevPhase (cyclotomicRootValue j) (d j) L n =
       cyclotomicRootValue j ^ n * (P j).eval (n : ℂ) := by
   rw [chebyshevPhase, modulatedSequence, scaled_chebyshev_samples (P j) (d j) L hL (hd j), mul_comm]
 have he := cyclotomicChebyshev_energy_lower N D L hN hD hL hlarge d
 have hsum : (∑ n ∈ range L, ‖∑ j, chebyshevPhase (cyclotomicRootValue j) (d j) L n‖ ^ 2) =
     ∑ n ∈ range L, ‖polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n‖ ^ 2 := by
   apply sum_congr rfl
   intro n _
   simp_rw [hsample]
   rfl
 rw [hsum] at he
 let top : Fin D := ⟨m i - 1, by have := hmD i; omega⟩
 have htop := scaled_chebyshev_top_norm_lower (P i) (L : ℂ) (m i - 1) (d i top) (hdtop i hmi)
 rw [Complex.norm_natCast] at htop
 have hpos : 0 ≤ ‖(P i).coeff (m i - 1)‖ * (L : ℝ) ^ (m i - 1) /
     (4 : ℝ) ^ (m i - 1) := by positivity
 have hsq := pow_le_pow_left₀ hpos htop 2
 have hrow : ‖d i top‖ ^ 2 ≤ ∑ j, ‖d i j‖ ^ 2 :=
   single_le_sum (f := fun j => ‖d i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ top)
 have hall : (∑ j, ‖d i j‖ ^ 2) ≤ ∑ j, ∑ k, ‖d j k‖ ^ 2 :=
   single_le_sum (f := fun j => ∑ k, ‖d j k‖ ^ 2)
     (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)
 have hscale : 0 ≤ (L : ℝ) * (Real.pi / (64 * (D : ℝ))) := by positivity
 exact (mul_le_mul_of_nonneg_left (hsq.trans (hrow.trans hall)) hscale).trans he
end E

namespace E
open Finset Polynomial
noncomputable def ordinaryComponentPolynomial {m : ℕ} (a : Fin m → ℂ) : ℂ[X] :=
 ∑ j : Fin m, monomial (j : ℕ) (a j)
theorem ordinaryComponentPolynomial_degree {m : ℕ} (a : Fin m → ℂ) :
   (ordinaryComponentPolynomial a).degree < m := by
 apply mem_degreeLT.mp
 exact (degreeLT ℂ m).sum_mem (fun j _ => monomial_coe_mem_degreeLT j (a j))
theorem ordinaryComponentPolynomial_coeff {m : ℕ} (a : Fin m → ℂ) (j : Fin m) :
   (ordinaryComponentPolynomial a).coeff j = a j := by
 rw [ordinaryComponentPolynomial, finsetSum_coeff, sum_eq_single j]
 · simp
 · intro i _ hij
   rw [coeff_monomial]
   exact Finsupp.single_eq_of_ne (fun h => hij (Fin.ext h.symm))
 · intro h
   exact False.elim (h (mem_univ _))
theorem ordinaryComponentPolynomial_eval {m : ℕ} (a : Fin m → ℂ) (x : ℂ) :
   (ordinaryComponentPolynomial a).eval x = ∑ j, a j * x ^ (j : ℕ) := by
 simp only [ordinaryComponentPolynomial, eval_finsetSum, eval_monomial]
theorem ordinary_expansion_as_frequency_sum {I : Type*} [Fintype I]
   (m : I → ℕ) (z : I → ℂ) (c : (Σ i, Fin (m i)) → ℂ) (f : ℕ → ℂ)
   (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2) (n : ℕ) :
   f n = polynomialFrequencySum
     (fun i => ordinaryComponentPolynomial (fun j => c ⟨i, j⟩)) z n := by
 have h := congrFun hrep n
 simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma,
   exponentialPower, exponentialSequence] at h
 rw [h]
 unfold polynomialFrequencySum
 apply sum_congr rfl
 intro i _
 rw [ordinaryComponentPolynomial_eval, mul_sum]
 apply sum_congr rfl
 intro j _
 ring
theorem ordinary_cyclotomic_expansion_energy_lower
   (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
   (m : ℕ → ℕ) (hmD : ∀ t ∈ Icc 1 N, m t ≤ D)
   (f : ℕ → ℂ)
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : f = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (i : CyclotomicRootIndex (Icc 1 N)) (hmi : 0 < m i.1) :
   (L : ℝ) * (Real.pi / (64 * (D : ℝ))) *
       (‖c ⟨i, ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩⟩‖ * (L : ℝ) ^ (m i.1 - 1) /
         (4 : ℝ) ^ (m i.1 - 1)) ^ 2 ≤
     ∑ n ∈ range L, ‖f n‖ ^ 2 := by
 let P : CyclotomicRootIndex (Icc 1 N) → ℂ[X] :=
   fun j => ordinaryComponentPolynomial (fun k => c ⟨j, k⟩)
 have h := polynomialFrequency_energy_lower N D L hN hD hL hlarge
   (cyclotomicRootMultiplicity m) (fun j => hmD j.1 j.1.property) P
   (fun j => ordinaryComponentPolynomial_degree (fun k => c ⟨j, k⟩)) i hmi
 have htop : (P i).coeff (m i.1 - 1) =
     c ⟨i, ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩⟩ :=
   ordinaryComponentPolynomial_coeff (fun k => c ⟨i, k⟩)
     ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩
 simp only [cyclotomicRootMultiplicity] at h
 rw [htop] at h
 have hf (n : ℕ) : f n = polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n :=
   ordinary_expansion_as_frequency_sum (cyclotomicRootMultiplicity m)
     (@cyclotomicRootValue (Icc 1 N)) c f hrep n
 simp_rw [← hf] at h
 exact h
end E

namespace E
open Polynomial
def sequenceAnnihilator {R : Type*} [CommRing R] (f : ℕ → R) : Ideal R[X] :=
 { carrier := {p | shiftAction p f = 0}, zero_mem' := by simp [shiftAction], add_mem' := fun {p q} hp hq => by change shiftAction (p + q) f = 0; rw [shiftAction_add, hp, hq, add_zero], smul_mem' := fun {p q} hq => by change shiftAction (p * q) f = 0; rw [shiftAction_mul, hq, shiftAction_zero_sequence] }
noncomputable def minimalAnnihilator {K : Type*} [Field K] (f : ℕ → K) : K[X] := by
 classical
 exact normalize (Submodule.IsPrincipal.generator (sequenceAnnihilator f))
theorem minimalAnnihilator_dvd_iff {K : Type*} [Field K] (f : ℕ → K) (p : K[X]) :
   minimalAnnihilator f ∣ p ↔ shiftAction p f = 0 := by
 classical
 rw [minimalAnnihilator, normalize_dvd_iff,
   ← Submodule.IsPrincipal.mem_iff_generator_dvd (sequenceAnnihilator f)]
 rfl
theorem minimalAnnihilator_annihilates {K : Type*} [Field K] (f : ℕ → K) :
   shiftAction (minimalAnnihilator f) f = 0 :=
 (minimalAnnihilator_dvd_iff f _).mp dvd_rfl
theorem minimalAnnihilator_ne_zero {K : Type*} [Field K] (f : ℕ → K)
   (p : K[X]) (hp : p ≠ 0) (hf : shiftAction p f = 0) :
   minimalAnnihilator f ≠ 0 := by
 intro hz
 have hd := (minimalAnnihilator_dvd_iff f p).mpr hf
 rw [hz, zero_dvd_iff] at hd
 exact hp hd
theorem minimalAnnihilator_monic {K : Type*} [Field K] (f : ℕ → K)
   (p : K[X]) (hp : p ≠ 0) (hf : shiftAction p f = 0) :
   (minimalAnnihilator f).Monic := by
 classical
 have hn := minimalAnnihilator_ne_zero f p hp hf
 unfold minimalAnnihilator at hn ⊢
 exact monic_normalize (fun hz => hn (by rw [hz, normalize_zero]))
theorem minimalAnnihilator_natDegree_le {K : Type*} [Field K] (f : ℕ → K)
   (p : K[X]) (hp : p ≠ 0) (hf : shiftAction p f = 0) :
   (minimalAnnihilator f).natDegree ≤ p.natDegree :=
 (minimalAnnihilator_monic f p hp hf).natDegree_le_of_dvd hp
   ((minimalAnnihilator_dvd_iff f p).mpr hf)
theorem minimalAnnihilator_unique {K : Type*} [Field K] (f : ℕ → K)
   (p q : K[X]) (hp : p.Monic) (hq : q.Monic)
   (hpd : ∀ r : K[X], p ∣ r ↔ shiftAction r f = 0)
   (hqd : ∀ r : K[X], q ∣ r ↔ shiftAction r f = 0) : p = q := by
 apply eq_of_monic_of_dvd_of_natDegree_le hq hp
 · exact (hqd p).mpr ((hpd p).mp dvd_rfl)
 · exact hp.natDegree_le_of_dvd hq.ne_zero ((hpd q).mpr ((hqd q).mp dvd_rfl))
theorem exists_integral_minimalAnnihilator (f : ℕ → ℚ) (P : ℤ[X]) (hP : P.Monic)
   (hf : shiftAction (P.map (Int.castRingHom ℚ)) f = 0) :
   ∃ C : ℤ[X], C.Monic ∧ C ∣ P ∧
     C.map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
     ∀ Q : ℚ[X], C.map (Int.castRingHom ℚ) ∣ Q ↔ shiftAction Q f = 0 := by
 let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
 have hPm : (P.map (Int.castRingHom ℚ)).Monic := hP.map _
 have hmonic := minimalAnnihilator_monic f _ hPm.ne_zero hf
 have hdiv := (minimalAnnihilator_dvd_iff f _).mpr hf
 have hdiv' : minimalAnnihilator f ∣ P.map (algebraMap ℤ ℚ) := hdiv
 obtain ⟨C, hC⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hdiv'
 rw [hmonic.leadingCoeff, Polynomial.C_1, mul_one] at hC
 have hC' : C.map (Int.castRingHom ℚ) = minimalAnnihilator f := hC
 have hCm : C.Monic := monic_of_injective (Int.cast_injective (α := ℚ)) (hC' ▸ hmonic)
 refine ⟨C, hCm, ?_, hC', ?_⟩
 · exact hP.dvd_of_fraction_map_dvd_fraction_map hCm (hC ▸ hdiv')
 · intro Q
   rw [hC']
   exact minimalAnnihilator_dvd_iff f Q
end E

namespace E
open Finset Polynomial
def initialShiftFamily {R : Type*} (f : ℕ → R) (D d : ℕ) : Fin d → Fin D → R :=
 fun i n => f ((n : ℕ) + i)
theorem shiftAction_monomial {R : Type*} [CommRing R]
   (f : ℕ → R) (i n : ℕ) (c : R) :
   shiftAction (monomial i c) f n = c * f (n + i) := by
 simp only [shiftAction, aeval_monomial, Module.End.mul_apply,
   Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
   Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_ofFn {R : Type*} [CommRing R] [DecidableEq R]
   (f : ℕ → R) (d n : ℕ) (c : Fin d → R) :
   shiftAction (ofFn d c) f n = ∑ i, c i * f (n + i) := by
 rw [ofFn_eq_sum_monomial]
 simp only [shiftAction, map_sum, LinearMap.sum_apply, Finset.sum_apply]
 apply sum_congr rfl
 intro i _
 exact shiftAction_monomial f i n (c i)
theorem initialShiftFamily_linearIndependent {K : Type*} [Field K]
   (f : ℕ → K) (P : K[X]) (hP : P.Monic) (hf : shiftAction P f = 0) :
   LinearIndependent K (initialShiftFamily f P.natDegree (minimalAnnihilator f).natDegree) := by
 classical
 apply Fintype.linearIndependent_iff.mpr
 intro c hc i
 let Q := ofFn (minimalAnnihilator f).natDegree c
 have hrec : shiftAction P (shiftAction Q f) = 0 := by
   rw [← shiftAction_mul, mul_comm P Q, shiftAction_mul, hf, shiftAction_zero_sequence]
 have hinit : ∀ n < P.natDegree, shiftAction Q f n = 0 := by
   intro n hn
   have hv := congrFun hc ⟨n, hn⟩
   simpa only [Q, shiftAction_ofFn, LinearMap.sum_apply, Finset.sum_apply,
     Pi.smul_apply, smul_eq_mul, initialShiftFamily, Pi.zero_apply] using hv
 have hQann := zero_of_recurrence_initial P P.natDegree le_rfl
   (by simp only [coeff_natDegree, hP.leadingCoeff, one_pow])
   (shiftAction Q f) hrec hinit
 have hdvd := (minimalAnnihilator_dvd_iff f Q).mpr hQann
 have hQ : Q = 0 := by
   by_contra hnz
   have hdegree := (minimalAnnihilator_monic f P hP.ne_zero hf).natDegree_le_of_dvd hnz hdvd
   have hsmall : Q.natDegree < (minimalAnnihilator f).natDegree :=
     ofFn_natDegree_lt (by have := i.is_lt; omega) c
   omega
 have hcoeff := congrArg (fun p : K[X] => p.coeff i) hQ
 simpa only [Q, ofFn_coeff_eq_val_of_lt c i.is_lt, coeff_zero] using hcoeff
theorem no_small_annihilator_of_initial_independent
   {K : Type*} [Field K] (f : ℕ → K) (D d : ℕ)
   (hli : LinearIndependent K (initialShiftFamily f D d))
   (Q : K[X]) (hdeg : Q.natDegree < d) (hQ : shiftAction Q f = 0) : Q = 0 := by
 classical
 have hc : ∑ i, (toFn d Q) i • initialShiftFamily f D d i = 0 := by
   funext n
   have hv := congrFun hQ n
   rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, shiftAction_ofFn] at hv
   simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, initialShiftFamily,
     Pi.zero_apply] using hv
 have hz := Fintype.linearIndependent_iff.mp hli (toFn d Q) hc
 have hzero : toFn d Q = 0 := funext hz
 rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, hzero, map_zero]
theorem shiftAction_map_annihilates {K L : Type*} [Field K] [Field L] [Algebra K L]
   (f : ℕ → K) (P : K[X]) (hP : shiftAction P f = 0) :
   shiftAction (P.map (algebraMap K L)) (fun n => algebraMap K L (f n)) = 0 := by
 funext n
 simp only [shiftAction_map, congrFun hP n, Pi.zero_apply, map_zero]
theorem minimalAnnihilator_map {K L : Type*} [Field K] [Field L] [Algebra K L]
   (f : ℕ → K) (P : K[X]) (hP : P.Monic) (hf : shiftAction P f = 0) :
   (minimalAnnihilator f).map (algebraMap K L) =
     minimalAnnihilator (fun n => algebraMap K L (f n)) := by
 classical
 let fL : ℕ → L := fun n => algebraMap K L (f n)
 have hCm := minimalAnnihilator_monic f P hP.ne_zero hf
 have hCann := shiftAction_map_annihilates f (minimalAnnihilator f)
   (minimalAnnihilator_annihilates f) (L := L)
 have hRm := minimalAnnihilator_monic fL _ (hCm.map (algebraMap K L)).ne_zero hCann
 have hdiv := (minimalAnnihilator_dvd_iff fL _).mpr hCann
 apply eq_of_monic_of_dvd_of_natDegree_le hRm (hCm.map (algebraMap K L)) hdiv
 rw [hCm.natDegree_map]
 by_contra hle
 have hdeg : (minimalAnnihilator fL).natDegree < (minimalAnnihilator f).natDegree := by omega
 have hli := initialShiftFamily_linearIndependent f P hP hf
 have hliL : LinearIndependent L
     (initialShiftFamily fL P.natDegree (minimalAnnihilator f).natDegree) := by
   exact (linearIndependent_algebraMap_comp_iff (S := L)).mpr hli
 have hz := no_small_annihilator_of_initial_independent fL P.natDegree
   (minimalAnnihilator f).natDegree hliL (minimalAnnihilator fL) hdeg
   (minimalAnnihilator_annihilates fL)
 exact hRm.ne_zero hz
end E

namespace E
open Finset Polynomial
noncomputable def sequenceDilation (R : Type*) [CommRing R] (g : ℕ) :
   Module.End R (ℕ → R) where
 toFun f n := f (g * n)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
noncomputable def dilationAction {R : Type*} [CommRing R] (g : ℕ) (H : R[X]) :
   Module.End R (ℕ → R) := aeval (sequenceDilation R g) H
theorem sequenceDilation_pow {R : Type*} [CommRing R]
   (g h : ℕ) (f : ℕ → R) (n : ℕ) :
   (sequenceDilation R g ^ h) f n = f (g ^ h * n) := by
 induction h generalizing n with
 | zero => simp [sequenceDilation]
 | succ h ih =>
   rw [pow_succ', Module.End.mul_apply]
   change (sequenceDilation R g ^ h) f (g * n) = f (g ^ (h + 1) * n)
   rw [ih, pow_succ]
   congr 1
   ring
theorem dilationAction_sum {R : Type*} [CommRing R]
   (g : ℕ) (H : R[X]) (f : ℕ → R) (n : ℕ) :
   dilationAction g H f n =
     ∑ j ∈ range (H.natDegree + 1), H.coeff j * f (g ^ j * n) := by
 rw [dilationAction, aeval_eq_sum_range]
 simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
   Pi.smul_apply, smul_eq_mul, sequenceDilation_pow]
theorem dilationAction_mul {R : Type*} [CommRing R]
   (g : ℕ) (P Q : R[X]) (f : ℕ → R) :
   dilationAction g (P * Q) f = dilationAction g P (dilationAction g Q f) := by
 simp only [dilationAction, map_mul, Module.End.mul_apply]
theorem dilationAction_map {R S : Type*} [CommRing R] [CommRing S]
   (φ : R →+* S) (g : ℕ) (H : R[X]) (f : ℕ → R) (n : ℕ) :
   dilationAction g (H.map φ) (fun j => φ (f j)) n = φ (dilationAction g H f n) := by
 rw [dilationAction, aeval_eq_sum_range'
   (natDegree_map_le.trans_lt (Nat.lt_succ_self H.natDegree))]
 simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
   Pi.smul_apply, smul_eq_mul, sequenceDilation_pow, coeff_map]
 rw [dilationAction_sum, map_sum]
 apply sum_congr rfl
 intro j _
 rw [map_mul]
theorem dilationAction_factor_exponential {K : Type*} [Field K]
   (g j L : ℕ) (z : K) (hperiod : z ^ (g ^ L) = z) :
   dilationAction g (X ^ L - C ((g : K) ^ (j * L))) (exponentialPower z j) = 0 := by
 have hiter : (sequenceDilation K g ^ L) (exponentialPower z j) =
     (g : K) ^ (j * L) • exponentialPower z j := by
   funext n
   rw [sequenceDilation_pow]
   have hexp := congrFun (exponentialPower_dilate z j (g ^ L)) n
   rw [hperiod] at hexp
   simpa only [Nat.cast_pow, Pi.smul_apply, smul_eq_mul, ← pow_mul, Nat.mul_comm L j] using hexp
 simp only [dilationAction, map_sub, aeval_X_pow, aeval_C,
   Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
 rw [hiter, sub_self]
theorem dilationAction_multiple_kills_exponential {K : Type*} [Field K]
   (g j L : ℕ) (z : K) (hperiod : z ^ (g ^ L) = z) (H : K[X])
   (hdiv : (X ^ L - C ((g : K) ^ (j * L))) ∣ H) :
   dilationAction g H (exponentialPower z j) = 0 := by
 obtain ⟨Q, hQ⟩ := hdiv
 rw [hQ, mul_comm, dilationAction_mul, dilationAction_factor_exponential g j L z hperiod, map_zero]
theorem split_dilation_annihilator {K I : Type*} [Field K] [CharZero K] [Fintype I]
   (z : I → K) (m L : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
   (g : ℕ) (H : K[X]) (hperiod : ∀ i, z i ^ (g ^ L i) = z i)
   (hdiv : ∀ i (j : Fin (m i)), (X ^ L i - C ((g : K) ^ ((j : ℕ) * L i))) ∣ H)
   (f : ℕ → K) (hf : shiftAction (linearFactorProduct z m) f = 0) :
   dilationAction g H f = 0 := by
 obtain ⟨c, hc⟩ := split_recurrence_expansion z m hinj hz f hf
 rw [hc, map_sum]
 apply sum_eq_zero
 intro ij _
 rw [map_smul, dilationAction_multiple_kills_exponential g ij.2 (L ij.1) (z ij.1)
   (hperiod ij.1) H (hdiv ij.1 ij.2), smul_zero]
theorem dilationAction_power_at_one (g k : ℕ) (H : ℤ[X]) :
   dilationAction g H (fun n : ℕ => (n : ℤ) ^ k) 1 = H.eval ((g : ℤ) ^ k) := by
 rw [dilationAction_sum, eval_eq_sum_range]
 apply sum_congr rfl
 intro j _
 simp only [Nat.mul_one, Nat.cast_pow, ← pow_mul, Nat.mul_comm j k]
theorem dilationAction_congruence (g q : ℕ) (H : ℤ[X]) (f h : ℕ → ℤ)
   (hcong : ∀ n, (q : ℤ) ∣ f n - h n) (n : ℕ) :
   (q : ℤ) ∣ dilationAction g H f n - dilationAction g H h n := by
 rw [dilationAction_sum, dilationAction_sum, ← sum_sub_distrib]
 apply Finset.dvd_sum
 intro j _
 rw [← mul_sub]
 exact dvd_mul_of_dvd_right (hcong _) _
theorem dilation_annihilator_divides_value (g q k : ℕ) (H : ℤ[X]) (f : ℕ → ℤ)
   (hcong : ∀ n, (q : ℤ) ∣ f n - (n : ℤ) ^ k) (hH : dilationAction g H f = 0) :
   (q : ℤ) ∣ H.eval ((g : ℤ) ^ k) := by
 have h := dilationAction_congruence g q H f (fun n : ℕ => (n : ℤ) ^ k) hcong 1
 rw [congrFun hH 1, dilationAction_power_at_one] at h
 simpa only [Pi.zero_apply, zero_sub, dvd_neg] using h
end E

namespace E
open Finset Polynomial
noncomputable def dilationBoundPolynomial (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ) : ℤ[X] :=
 ∏ n ∈ S, ∏ j ∈ range (m n), (X ^ L n - C ((g : ℤ) ^ (j * L n)))
theorem cyclotomicProduct_monic (S : Finset ℕ) (m : ℕ → ℕ) :
   (cyclotomicProduct S m).Monic := by
 apply monic_prod_of_monic
 intro n _
 exact (cyclotomic.monic n ℤ).pow (m n)
theorem dilationBoundPolynomial_eval (S : Finset ℕ) (m L : ℕ → ℕ) (g k : ℕ) :
   (dilationBoundPolynomial S m L g).eval ((g : ℤ) ^ k) =
     ∏ n ∈ S, ∏ j ∈ range (m n), ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
 simp only [dilationBoundPolynomial, eval_prod, eval_sub, eval_pow, eval_X, eval_C, ← pow_mul]
theorem dilationBoundPolynomial_factor (S : Finset ℕ) (m L : ℕ → ℕ) (g n j : ℕ)
   (hn : n ∈ S) (hj : j < m n) :
   (X ^ L n - C ((g : ℤ) ^ (j * L n))) ∣ dilationBoundPolynomial S m L g := by
 have hinner : (X ^ L n - C ((g : ℤ) ^ (j * L n))) ∣
     ∏ t ∈ range (m n), (X ^ L n - C ((g : ℤ) ^ (t * L n))) :=
   dvd_prod_of_mem _ (mem_range.mpr hj)
 exact hinner.trans (dvd_prod_of_mem _ hn)
theorem dilationBoundPolynomial_annihilates_complex
   (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ)
   (hS : ∀ n ∈ S, 0 < n)
   (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
   (f : ℕ → ℂ)
   (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ)) f = 0) :
   dilationAction g ((dilationBoundPolynomial S m L g).map (Int.castRingHom ℂ)) f = 0 := by
 let z := @cyclotomicRootValue S
 let d := cyclotomicRootMultiplicity (S := S) m
 let ell : CyclotomicRootIndex S → ℕ := fun i => L i.1
 refine split_dilation_annihilator z d ell (cyclotomicRootValue_injective S)
   (cyclotomicRootValue_ne_zero S hS) g
   ((dilationBoundPolynomial S m L g).map (Int.castRingHom ℂ)) ?_ ?_ f ?_
 · intro i
   have hroot := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
   have hpow := pow_eq_pow_of_modEq (hperiod i.1 i.1.property) hroot.pow_eq_one
   simpa only [z, ell, cyclotomicRootValue, pow_one] using hpow
 · intro i j
   have hdiv := Polynomial.map_dvd (Int.castRingHom ℂ)
     (dilationBoundPolynomial_factor S m L g i.1 j i.1.property j.is_lt)
   simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_X,
     Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast] using hdiv
 · rwa [cyclotomicProduct_split S m hS]
theorem dilationBoundPolynomial_annihilates_integer
   (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ)
   (hS : ∀ n ∈ S, 0 < n)
   (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
   (f : ℕ → ℤ) (hf : shiftAction (cyclotomicProduct S m) f = 0) :
   dilationAction g (dilationBoundPolynomial S m L g) f = 0 := by
 let φ : ℤ →+* ℂ := Int.castRingHom ℂ
 have hfC : shiftAction ((cyclotomicProduct S m).map φ) (fun j => φ (f j)) = 0 := by
   funext n
   rw [shiftAction_map, congrFun hf n]
   simp
 have hC := dilationBoundPolynomial_annihilates_complex S m L g hS hperiod
   (fun j => φ (f j)) hfC
 funext n
 apply Int.cast_injective (α := ℂ)
 have hn := congrFun hC n
 rw [dilationAction_map] at hn
 simpa only [φ, Int.coe_castRingHom, Pi.zero_apply, Int.cast_zero] using hn
theorem power_annihilator_dilation_product_dvd
   (S : Finset ℕ) (m L : ℕ → ℕ) (g q k : ℕ)
   (hS : ∀ n ∈ S, 0 < n)
   (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
   (hpower : ∀ n, (q : ℤ) ∣ shiftAction (cyclotomicProduct S m)
     (fun j : ℕ => (j : ℤ) ^ k) n) :
   (q : ℤ) ∣ ∏ n ∈ S, ∏ j ∈ range (m n),
     ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
 let p := cyclotomicProduct S m
 have hunit : p.leadingCoeff ^ 2 = 1 := by
   rw [(cyclotomicProduct_monic S m).leadingCoeff]
   norm_num
 let f := generatedRecurrence p (fun i => (i : ℤ) ^ k)
 have hf : shiftAction p f = 0 := generatedRecurrence_solution p hunit _
 have hcong : ∀ n, (q : ℤ) ∣ f n - (n : ℤ) ^ k :=
   generated_power_congruence p hunit q k hpower
 have hH := dilationBoundPolynomial_annihilates_integer S m L g hS hperiod f hf
 have hd := dilation_annihilator_divides_value g q k (dilationBoundPolynomial S m L g) f hcong hH
 rwa [dilationBoundPolynomial_eval] at hd
end E

namespace E
open Finset Polynomial
theorem monic_divisor_of_prime_product
   {K I : Type*} [Field K] (S : Finset I) (p : I → K[X]) (m : I → ℕ)
   (hp : ∀ i ∈ S, Prime (p i)) (hmonic : ∀ i ∈ S, (p i).Monic)
   (C : K[X]) (hC : C.Monic) (hdiv : C ∣ ∏ i ∈ S, p i ^ m i) :
   ∃ h : I → ℕ, (∀ i ∈ S, h i ≤ m i) ∧ C = ∏ i ∈ S, p i ^ h i := by
 classical
 induction S using Finset.induction_on generalizing C with
 | empty =>
   have heq : C = 1 := hC.eq_one_of_isUnit (isUnit_iff_dvd_one.mpr (by simpa using hdiv))
   exact ⟨fun _ => 0, by simp, by simpa using heq⟩
 | @insert a S ha ih =>
   rw [prod_insert ha] at hdiv
   obtain ⟨A, B, hA, hB, hAB⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
   have hpa := hp a (mem_insert_self _ _)
   have hpaMonic := hmonic a (mem_insert_self _ _)
   obtain ⟨j, hj, hAj⟩ := (dvd_prime_pow hpa (m a)).mp hA
   have hAnorm : normalize A = p a ^ j := by
     rw [normalize_eq_normalize_iff_associated.mpr hAj, (hpaMonic.pow j).normalize_eq_self]
   have hprodMonic : (∏ i ∈ S, p i ^ m i).Monic := by
     apply monic_prod_of_monic
     intro i hi
     exact (hmonic i (mem_insert_of_mem hi)).pow (m i)
   have hBnz : B ≠ 0 := ne_zero_of_dvd_ne_zero hprodMonic.ne_zero hB
   obtain ⟨h, hhm, hhprod⟩ := ih
     (fun i hi => hp i (mem_insert_of_mem hi))
     (fun i hi => hmonic i (mem_insert_of_mem hi))
     (normalize B) (monic_normalize hBnz) (normalize_dvd_iff.mpr hB)
   refine ⟨Function.update h a j, ?_, ?_⟩
   · intro i hi
     rcases mem_insert.mp hi with heq | hi
     · subst i
       simpa only [Function.update_self] using hj
     · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
       exact hhm i hi
   · calc
       C = normalize C := hC.normalize_eq_self.symm
       _ = normalize A * normalize B := by rw [hAB, normalize_mul]
       _ = p a ^ j * ∏ i ∈ S, p i ^ h i := by rw [hAnorm, hhprod]
       _ = ∏ i ∈ insert a S, p i ^ Function.update h a j i := by
         rw [prod_insert ha, Function.update_self]
         congr 1
         apply prod_congr rfl
         intro i hi
         rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
theorem monic_divisor_of_cyclotomicProduct
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
   (C : ℚ[X]) (hC : C.Monic)
   (hdiv : C ∣ (cyclotomicProduct S m).map (Int.castRingHom ℚ)) :
   ∃ h : ℕ → ℕ, (∀ n ∈ S, h n ≤ m n) ∧
     C = (cyclotomicProduct S h).map (Int.castRingHom ℚ) := by
 have hmap : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     ∏ n ∈ S, (cyclotomic n ℚ) ^ m n := by
   simp only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic]
 rw [hmap] at hdiv
 obtain ⟨h, hbound, heq⟩ := monic_divisor_of_prime_product S (fun n => cyclotomic n ℚ) m
   (fun n hn => (cyclotomic.irreducible_rat (hS n hn)).prime)
   (fun n _ => cyclotomic.monic n ℚ) C hC hdiv
 refine ⟨h, hbound, ?_⟩
 simpa only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic] using heq
theorem exists_minimal_cyclotomic_annihilator
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℚ)
   (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) f = 0) :
   ∃ h : ℕ → ℕ, (∀ n ∈ S, h n ≤ m n) ∧
     (cyclotomicProduct S h).map (Int.castRingHom ℚ) = minimalAnnihilator f := by
 have hm : ((cyclotomicProduct S m).map (Int.castRingHom ℚ)).Monic :=
   (cyclotomicProduct_monic S m).map _
 obtain ⟨h, hh, heq⟩ := monic_divisor_of_cyclotomicProduct S m hS
   (minimalAnnihilator f) (minimalAnnihilator_monic f _ hm.ne_zero hf)
   ((minimalAnnihilator_dvd_iff f _).mpr hf)
 exact ⟨h, hh, heq.symm⟩
end E

namespace E
open Finset Polynomial
theorem minimal_split_expansion_top_ne_zero
   {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
   (f : ℕ → K) (hminimal : linearFactorProduct z m = minimalAnnihilator f)
   (c : (Σ i, Fin (m i)) → K)
   (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
   (i : I) (hmi : 0 < m i) :
   c ⟨i, ⟨m i - 1, by omega⟩⟩ ≠ 0 := by
 classical
 intro hzero
 let m' : I → ℕ := Function.update m i (m i - 1)
 let Q := linearFactorProduct z m'
 have hQann : shiftAction Q f = 0 := by
   rw [hrep, map_sum]
   apply sum_eq_zero
   rintro ⟨a, j⟩ _
   by_cases hc : c ⟨a, j⟩ = 0
   · rw [hc, zero_smul, map_zero]
   · have hj : (j : ℕ) < m' a := by
       by_cases ha : a = i
       · subst a
         have hlast : (j : ℕ) ≠ m i - 1 := by
           intro heq
           have hjeq : j = ⟨m i - 1, by omega⟩ := Fin.ext heq
           exact hc (hjeq ▸ hzero)
         simp only [m', Function.update_self]
         have := j.is_lt
         omega
       · simpa only [m', Function.update_of_ne ha] using j.is_lt
     have hkill : shiftAction Q (exponentialPower (z a) j) = 0 :=
       linearFactorProduct_annihilates_component z m' a ⟨j, hj⟩
     rw [map_smul, hkill, smul_zero]
 have hdvd : linearFactorProduct z m ∣ Q := by
   rw [hminimal]
   exact (minimalAnnihilator_dvd_iff f Q).mpr hQann
 have hdegree := (linearFactorProduct_monic z m).natDegree_le_of_dvd
   (linearFactorProduct_monic z m').ne_zero hdvd
 have hstrict : (∑ a, m' a) < ∑ a, m a := by
   apply sum_lt_sum
   · intro a _
     by_cases ha : a = i
     · subst a
       simp only [m', Function.update_self]
       omega
     · simp only [m', Function.update_of_ne ha, le_refl]
   · refine ⟨i, mem_univ i, ?_⟩
     simp only [m', Function.update_self]
     omega
 change (linearFactorProduct z m).natDegree ≤ (linearFactorProduct z m').natDegree at hdegree
 rw [linearFactorProduct_natDegree, linearFactorProduct_natDegree] at hdegree
 omega
theorem minimal_cyclotomic_expansion_top_ne_zero
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℚ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (i : CyclotomicRootIndex S) (hmi : 0 < cyclotomicRootMultiplicity m i) :
   c ⟨i, ⟨cyclotomicRootMultiplicity m i - 1, by omega⟩⟩ ≠ 0 := by
 have hann : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) f = 0 := by
   rw [hminimal]
   exact minimalAnnihilator_annihilates f
 have hbase := minimalAnnihilator_map (L := ℂ) f
   ((cyclotomicProduct S m).map (Int.castRingHom ℚ))
   ((cyclotomicProduct_monic S m).map _) hann
 change (minimalAnnihilator f).map (algebraMap ℚ ℂ) =
   minimalAnnihilator (fun n => (f n : ℂ)) at hbase
 have hsplit : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
     minimalAnnihilator (fun n => (f n : ℂ)) := by
   rw [cyclotomicProduct_split S m hS]
   rw [← hbase, ← hminimal, Polynomial.map_map]
   rfl
 exact minimal_split_expansion_top_ne_zero (@cyclotomicRootValue S)
   (cyclotomicRootMultiplicity m) (fun n => (f n : ℂ)) hsplit c hrep i hmi
end E

namespace E
open Finset Polynomial
theorem divisors_eq_filter_Icc {h N : ℕ} (hh : 0 < h) (hN : h ≤ N) :
   h.divisors = (Icc 1 N).filter (fun n => n ∣ h) := by
 ext n
 simp only [Nat.mem_divisors, mem_filter, mem_Icc]
 constructor
 · intro hn
   exact ⟨⟨Nat.pos_of_dvd_of_pos hn.1 hh, (Nat.le_of_dvd hh hn.1).trans hN⟩, hn.1⟩
 · intro hn
   exact ⟨hn.2, Nat.ne_of_gt hh⟩
theorem X_power_sub_one_power_cyclotomic (N i b : ℕ) (hi : i < N) :
   ((X : ℤ[X]) ^ (i + 1) - 1) ^ b =
     ∏ n ∈ Icc 1 N, (cyclotomic n ℤ) ^ (if n ∣ i + 1 then b else 0) := by
 rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < i + 1),
   ← Finset.prod_pow, divisors_eq_filter_Icc (h := i + 1) (N := N) (by omega) (by omega),
   prod_filter]
 apply prod_congr rfl
 intro n _
 split_ifs <;> simp
theorem flatPolynomial_cyclotomic_factorization (N : ℕ) (a : ℕ → ℕ) :
   ((-1 : ℤ[X]) ^ weightMass N a) * flatPolynomial N a =
     cyclotomicProduct (Icc 1 N) (rootSlots N a) := by
 have hswap : (∏ i ∈ range N, ((X : ℤ[X]) ^ (i + 1) - 1) ^ a i) =
     cyclotomicProduct (Icc 1 N) (rootSlots N a) := by
   calc
     _ = ∏ i ∈ range N, ∏ n ∈ Icc 1 N,
         (cyclotomic n ℤ) ^ (if n ∣ i + 1 then a i else 0) := by
       apply prod_congr rfl
       intro i hi
       exact X_power_sub_one_power_cyclotomic N i (a i) (mem_range.mp hi)
     _ = ∏ n ∈ Icc 1 N, ∏ i ∈ range N,
         (cyclotomic n ℤ) ^ (if n ∣ i + 1 then a i else 0) := prod_comm
     _ = _ := by
       apply prod_congr rfl
       intro n _
       rw [prod_pow_eq_pow_sum]
       rfl
 have hsign : flatPolynomial N a =
     (-1 : ℤ[X]) ^ weightMass N a * ∏ i ∈ range N, (X ^ (i + 1) - 1) ^ a i := by
   rw [flatPolynomial]
   calc
     _ = ∏ i ∈ range N, ((-1 : ℤ[X]) * (X ^ (i + 1) - 1)) ^ a i := by
       apply prod_congr rfl
       intro i _
       congr 1
       ring
     _ = _ := by
       simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, weightMass]
 rw [hsign, ← mul_assoc, ← mul_pow]
 norm_num only [neg_mul_neg, one_mul, one_pow]
 exact hswap
theorem flatCyclotomic_annihilates (N : ℕ) (a : ℕ → ℕ) (f : ℕ → ℚ)
   (hf : shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ)) f = 0) :
   shiftAction ((cyclotomicProduct (Icc 1 N) (rootSlots N a)).map (Int.castRingHom ℚ)) f = 0 := by
 rw [← flatPolynomial_cyclotomic_factorization, Polynomial.map_mul,
   shiftAction_mul, hf, shiftAction_zero_sequence]
theorem exists_minimal_flat_cyclotomic_annihilator (N : ℕ) (a : ℕ → ℕ) (f : ℕ → ℚ)
   (hf : shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ)) f = 0) :
   ∃ h : ℕ → ℕ, (∀ n ∈ Icc 1 N, h n ≤ rootSlots N a n) ∧
     (cyclotomicProduct (Icc 1 N) h).map (Int.castRingHom ℚ) = minimalAnnihilator f := by
 exact exists_minimal_cyclotomic_annihilator (Icc 1 N) (rootSlots N a)
   (fun n hn => (mem_Icc.mp hn).1) f (flatCyclotomic_annihilates N a f hf)
theorem exists_minimal_flat_slot_bound {N : ℕ} {a : ℕ → ℕ}
   (ha : AntitoneOn a (Set.Iio N)) (f : ℕ → ℚ)
   (hf : shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ)) f = 0) :
   ∃ h : ℕ → ℕ,
     (∀ n ∈ Icc 1 N, h n ≤ rootSlots N a n ∧ n * h n ≤ weightMass N a) ∧
     (cyclotomicProduct (Icc 1 N) h).map (Int.castRingHom ℚ) = minimalAnnihilator f := by
 obtain ⟨h, hh, heq⟩ := exists_minimal_flat_cyclotomic_annihilator N a f hf
 refine ⟨h, ?_, heq⟩
 intro n hn
 exact ⟨hh n hn, (Nat.mul_le_mul_left n (hh n hn)).trans (rootSlots_mul_le_mass ha n)⟩
end E

namespace E
open Finset Polynomial
theorem iteratedDifference_power_self {R : Type*} [CommRing R] (j n : ℕ) :
   iteratedDifference j (fun a : ℕ => (a : R) ^ j) n = (j.factorial : R) := by
 have hdiff := iteratedDifference_power_vanish (R := R) j (j + 1) (by omega)
 induction n with
 | zero =>
   rw [iteratedDifference_power_zero]
   simp only [powerCoefficient, Nat.stirlingSecond_self, mul_one]
 | succ n ih =>
   have hn := congrFun hdiff n
   change iteratedDifference j (fun a : ℕ => (a : R) ^ j) (n + 1) -
     iteratedDifference j (fun a : ℕ => (a : R) ^ j) n = 0 at hn
   exact (sub_eq_zero.mp hn).trans ih
theorem exponentialPower_top_filter {R : Type*} [CommRing R] (z : R) (j : ℕ) :
   shiftAction ((X - C z) ^ j) (exponentialPower z j) =
     (z ^ j * (j.factorial : R)) • exponentialPower z 0 := by
 rw [exponentialPower, exponential_difference_power]
 funext n
 simp only [Pi.smul_apply, smul_eq_mul, exponentialSequence, iteratedDifference_power_self,
   exponentialPower, pow_zero, mul_one]
 ring
theorem shiftAction_exponential {R : Type*} [CommRing R] (P : R[X]) (z : R) :
   shiftAction P (exponentialPower z 0) = P.eval z • exponentialPower z 0 := by
 funext n
 rw [shiftAction_sum, eval_eq_sum_range]
 simp only [Pi.smul_apply, smul_eq_mul, exponentialPower, exponentialSequence, pow_zero, mul_one]
 rw [Finset.sum_mul]
 apply sum_congr rfl
 intro j _
 rw [pow_add]
 ring
theorem shiftAction_annihilates_multiple {R : Type*} [CommRing R]
   (P Q : R[X]) (f : ℕ → R) (hdiv : P ∣ Q) (hP : shiftAction P f = 0) :
   shiftAction Q f = 0 := by
 obtain ⟨A, rfl⟩ := hdiv
 rw [mul_comm, shiftAction_mul, hP, shiftAction_zero_sequence]
noncomputable def complementFactor {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) : K[X] := by
 classical
 exact ∏ a ∈ (univ.erase i), (X - C (z a)) ^ m a
noncomputable def componentFilter {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) : K[X] :=
 complementFactor z m i * (X - C (z i)) ^ (m i - 1)
theorem complementFactor_monic {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) : (complementFactor z m i).Monic := by
 apply monic_prod_of_monic
 intro a _
 exact (monic_X_sub_C (z a)).pow (m a)
theorem componentFilter_monic {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) : (componentFilter z m i).Monic :=
 (complementFactor_monic z m i).mul ((monic_X_sub_C (z i)).pow (m i - 1))
theorem componentFilter_dvd {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) : componentFilter z m i ∣ linearFactorProduct z m := by
 classical
 have hp : (X - C (z i)) ^ (m i - 1) ∣ (X - C (z i)) ^ m i :=
   pow_dvd_pow _ (Nat.sub_le _ _)
 have heq : linearFactorProduct z m = complementFactor z m i * (X - C (z i)) ^ m i := by
   exact (prod_erase_mul _ _ (mem_univ i)).symm
 rw [heq, componentFilter]
 exact mul_dvd_mul_left _ hp
theorem componentFilter_top {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) :
   shiftAction (componentFilter z m i) (exponentialPower (z i) (m i - 1)) =
     ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) * (complementFactor z m i).eval (z i)) •
       exponentialPower (z i) 0 := by
 rw [componentFilter, shiftAction_mul, exponentialPower_top_filter, map_smul,
   shiftAction_exponential, smul_smul]
theorem componentFilter_other {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i a : I) (j : Fin (m a))
   (hother : a ≠ i ∨ (j : ℕ) < m i - 1) :
   shiftAction (componentFilter z m i) (exponentialPower (z a) j) = 0 := by
 classical
 by_cases ha : a = i
 · subst a
   have hj := hother.resolve_left (by simp)
   apply shiftAction_annihilates_multiple ((X - C (z i)) ^ (m i - 1))
     (componentFilter z m i) (exponentialPower (z i) j)
   · exact dvd_mul_left _ _
   · exact exponentialPower_annihilate (z i) j (m i - 1) hj
 · have hd : (X - C (z a)) ^ m a ∣ componentFilter z m i := by
     have hd' : (X - C (z a)) ^ m a ∣ complementFactor z m i :=
       dvd_prod_of_mem (fun b => (X - C (z b)) ^ m b) (mem_erase.mpr ⟨ha, mem_univ a⟩)
     exact hd'.trans (dvd_mul_right _ _)
   exact shiftAction_annihilates_multiple _ _ _ hd
     (exponentialPower_annihilate (z a) j (m a) j.is_lt)
end E

namespace E
open Finset Polynomial
theorem componentFilter_expansion_at_zero
   {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
   (f : ℕ → K) (c : (Σ i, Fin (m i)) → K)
   (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
   (i : I) (hmi : 0 < m i) :
   shiftAction (componentFilter z m i) f 0 =
     c ⟨i, ⟨m i - 1, by omega⟩⟩ *
       ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) *
         (complementFactor z m i).eval (z i)) := by
 classical
 let last : (Σ a, Fin (m a)) := ⟨i, ⟨m i - 1, by omega⟩⟩
 have hother (aj : Σ a, Fin (m a)) (hne : aj ≠ last) :
     aj.1 ≠ i ∨ (aj.2 : ℕ) < m i - 1 := by
   rcases aj with ⟨a, j⟩
   by_cases ha : a = i
   · subst a
     apply Or.inr
     have hjne : (j : ℕ) ≠ m i - 1 := by
       intro hj
       have hjeq : j = ⟨m i - 1, by omega⟩ := Fin.ext hj
       apply hne
       simp only [last, hjeq]
     have := j.is_lt
     change (j : ℕ) < m i - 1
     omega
   · exact Or.inl ha
 rw [hrep, map_sum, Finset.sum_apply]
 rw [Finset.sum_eq_single last]
 · dsimp only [last]
   rw [map_smul, componentFilter_top]
   simp only [Pi.smul_apply, smul_eq_mul, exponentialPower, exponentialSequence,
     pow_zero, mul_one]
 · intro aj _ hne
   rw [map_smul, componentFilter_other z m i aj.1 aj.2 (hother aj hne), smul_zero]
   rfl
 · simp
theorem isIntegral_shiftAction {K : Type*} [Field K] [Algebra ℤ K]
   (P : K[X]) (f : ℕ → K)
   (hcoeff : ∀ j, IsIntegral ℤ (P.coeff j)) (hf : ∀ n, IsIntegral ℤ (f n)) (n : ℕ) :
   IsIntegral ℤ (shiftAction P f n) := by
 rw [shiftAction_sum]
 exact IsIntegral.sum _ (fun j _ => (hcoeff j).mul (hf (n + j)))
theorem filtered_top_isIntegral
   {I : Type*} [Fintype I] (z : I → ℂ) (m : I → ℕ)
   (C : ℤ[X]) (hC : C.Monic)
   (hsplit : linearFactorProduct z m = C.map (Int.castRingHom ℂ))
   (f : ℕ → ℂ) (hf : ∀ n, IsIntegral ℤ (f n))
   (c : (Σ i, Fin (m i)) → ℂ)
   (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
   (i : I) (hmi : 0 < m i) :
   IsIntegral ℤ (c ⟨i, ⟨m i - 1, by omega⟩⟩ *
     ((z i ^ (m i - 1) * ((m i - 1).factorial : ℂ)) *
       (complementFactor z m i).eval (z i))) := by
 have hdiv : componentFilter z m i ∣ C.map (Int.castRingHom ℂ) :=
   hsplit ▸ componentFilter_dvd z m i
 have hcoeff : ∀ j, IsIntegral ℤ ((componentFilter z m i).coeff j) :=
   fun j => Polynomial.isIntegral_coeff_of_dvd C (componentFilter z m i) hC
     (componentFilter_monic z m i) hdiv j
 have hv := isIntegral_shiftAction (componentFilter z m i) f hcoeff hf 0
 rwa [componentFilter_expansion_at_zero z m f c hrep i hmi] at hv
theorem complementFactor_eval_ne_zero
   {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
   (hinj : Function.Injective z) (i : I) : (complementFactor z m i).eval (z i) ≠ 0 := by
 classical
 rw [complementFactor, eval_prod]
 apply prod_ne_zero_iff.mpr
 intro a ha
 rw [eval_pow, eval_sub, eval_X, eval_C]
 exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => (mem_erase.mp ha).1 (hinj he).symm))
theorem filtered_top_ne_zero
   {K I : Type*} [Field K] [CharZero K] [Fintype I] (z : I → K) (m : I → ℕ)
   (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
   (f : ℕ → K) (hminimal : linearFactorProduct z m = minimalAnnihilator f)
   (c : (Σ i, Fin (m i)) → K)
   (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
   (i : I) (hmi : 0 < m i) :
   c ⟨i, ⟨m i - 1, by omega⟩⟩ *
     ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) *
       (complementFactor z m i).eval (z i)) ≠ 0 := by
 exact mul_ne_zero (minimal_split_expansion_top_ne_zero z m f hminimal c hrep i hmi)
   (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hz i))
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (complementFactor_eval_ne_zero z m hinj i))
end E

namespace E
open Finset Polynomial
noncomputable def cofactorWitness (P : ℤ[X]) (f : ℕ → ℤ) : ℤ[X] :=
 ∑ n ∈ range P.natDegree,
   C (f n) * ∑ h ∈ Icc (n + 1) P.natDegree, C (P.coeff h) * X ^ (h - (n + 1))
theorem cofactorWitness_eval (P : ℤ[X]) (f : ℕ → ℤ) (z : ℂ)
   (hD : 0 < P.natDegree) :
   (cofactorWitness P f).eval₂ (Int.castRingHom ℂ) z =
     shiftAction (P.map (Int.castRingHom ℂ) /ₘ (X - C z)) (fun n => (f n : ℂ)) 0 := by
 have hmap : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
   natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) P
 have hq : (P.map (Int.castRingHom ℂ) /ₘ (X - C z)).natDegree < P.natDegree := by
   rw [natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C, hmap]
   omega
 rw [shiftAction_sum_of_degree_lt _ _ hq]
 simp only [cofactorWitness, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
   Nat.zero_add]
 apply sum_congr rfl
 intro n _
 rw [coeff_divByMonic_X_sub_C, hmap]
 simp only [coeff_map, sum_mul, mul_sum, Int.coe_castRingHom]
 apply sum_congr rfl
 intro h _
 ring
theorem componentFilter_mul_linear {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) (hmi : 0 < m i) :
   componentFilter z m i * (X - C (z i)) = linearFactorProduct z m := by
 classical
 have heq : linearFactorProduct z m = complementFactor z m i * (X - C (z i)) ^ m i :=
   (prod_erase_mul _ _ (mem_univ i)).symm
 rw [heq, componentFilter, mul_assoc, ← pow_succ, Nat.sub_add_cancel hmi]
theorem componentFilter_eq_div {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m : I → ℕ) (i : I) (hmi : 0 < m i) :
   componentFilter z m i = linearFactorProduct z m /ₘ (X - C (z i)) := by
 rw [← componentFilter_mul_linear z m i hmi, mul_comm (componentFilter z m i),
   mul_divByMonic_cancel_left _ (monic_X_sub_C (z i))]
theorem cofactorWitness_eq_top
   {I : Type*} [Fintype I] (z : I → ℂ) (m : I → ℕ)
   (P : ℤ[X]) (hD : 0 < P.natDegree)
   (hsplit : linearFactorProduct z m = P.map (Int.castRingHom ℂ))
   (f : ℕ → ℤ) (c : (Σ i, Fin (m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
   (i : I) (hmi : 0 < m i) :
   (cofactorWitness P f).eval₂ (Int.castRingHom ℂ) (z i) =
     c ⟨i, ⟨m i - 1, by omega⟩⟩ *
       ((z i ^ (m i - 1) * ((m i - 1).factorial : ℂ)) *
         (complementFactor z m i).eval (z i)) := by
 rw [cofactorWitness_eval P f (z i) hD, ← hsplit, ← componentFilter_eq_div z m i hmi]
 exact componentFilter_expansion_at_zero z m _ c hrep i hmi
end E

namespace E
open Finset Polynomial
theorem cyclotomic_resultant_eq_product (t : ℕ) (ht : 0 < t) (A : ℤ[X]) :
   ((resultant (cyclotomic t ℤ) A : ℤ) : ℂ) =
     ∏ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z := by
 let φ : ℤ →+* ℂ := Int.castRingHom ℂ
 let : NeZero (t : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)⟩
 have hdegree : ((cyclotomic t ℤ).map φ).natDegree = (cyclotomic t ℤ).natDegree :=
   (cyclotomic.monic t ℤ).natDegree_map φ
 have hres := resultant_eq_prod_eval ((cyclotomic t ℤ).map φ) (A.map φ)
   A.natDegree natDegree_map_le (IsAlgClosed.splits _)
 rw [hdegree, resultant_map_map, (cyclotomic.monic t ℤ).map φ |>.leadingCoeff,
   one_pow, one_mul, map_cyclotomic, cyclotomic.roots_eq_primitiveRoots_val] at hres
 change φ (resultant (cyclotomic t ℤ) A) = _
 rw [hres]
 simp only [eval_map, φ]
 rfl
theorem one_le_norm_intCast (a : ℤ) (ha : a ≠ 0) : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
 rw [Complex.norm_intCast, ← Int.cast_abs]
 have h : (1 : ℤ) ≤ |a| := by have := abs_pos.mpr ha; omega
 exact_mod_cast h
theorem primitive_value_norm_product_ge_one
   (t : ℕ) (ht : 0 < t) (A : ℤ[X])
   (hA : ∀ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z ≠ 0) :
   (1 : ℝ) ≤ ∏ z ∈ primitiveRoots t ℂ, ‖A.eval₂ (Int.castRingHom ℂ) z‖ := by
 have hp : (∏ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z) ≠ 0 :=
   prod_ne_zero_iff.mpr hA
 have heq := cyclotomic_resultant_eq_product t ht A
 have hres : resultant (cyclotomic t ℤ) A ≠ 0 := by
   intro h
   rw [h, Int.cast_zero] at heq
   exact hp heq.symm
 have hnorm := one_le_norm_intCast _ hres
 rwa [heq, norm_prod] at hnorm
end E

namespace E
open Finset Polynomial
theorem cyclotomicProduct_degree_pos
   (S : Finset ℕ) (m : ℕ → ℕ) {t : ℕ} (ht : t ∈ S) (ht0 : 0 < t) (hm : 0 < m t) :
   0 < (cyclotomicProduct S m).natDegree := by
 have hdvd : (cyclotomic t ℤ) ^ m t ∣ cyclotomicProduct S m := dvd_prod_of_mem _ ht
 have hdegree := ((cyclotomic.monic t ℤ).pow (m t)).natDegree_le_of_dvd
   (cyclotomicProduct_monic S m).ne_zero hdvd
 have hpos : 0 < ((cyclotomic t ℤ) ^ m t).natDegree := by
   rw [natDegree_pow, natDegree_cyclotomic]
   exact Nat.mul_pos hm (Nat.totient_pos.mpr ht0)
 exact hpos.trans_le hdegree
theorem integer_minimal_cyclotomic_complex
   (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ))) :
   (cyclotomicProduct S m).map (Int.castRingHom ℂ) =
     minimalAnnihilator (fun n => (f n : ℂ)) := by
 let fQ : ℕ → ℚ := fun n => f n
 have hfQ : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) fQ = 0 := by
   rw [hminimal]
   exact minimalAnnihilator_annihilates fQ
 have hb := minimalAnnihilator_map (L := ℂ) fQ
   ((cyclotomicProduct S m).map (Int.castRingHom ℚ))
   ((cyclotomicProduct_monic S m).map _) hfQ
 change (minimalAnnihilator fQ).map (algebraMap ℚ ℂ) =
   minimalAnnihilator (fun n => (fQ n : ℂ)) at hb
 have hmap : ((cyclotomicProduct S m).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
     (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
   ext n
   simp only [coeff_map, Int.coe_castRingHom]
   rfl
 rw [← hminimal] at hb
 rw [hmap] at hb
 simpa only [fQ, Rat.cast_intCast] using hb
theorem minimal_cyclotomic_witness_norm_lower
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   {t : ℕ} (ht : t ∈ S) (hmt : 0 < m t) :
   (1 : ℝ) ≤ ∏ z ∈ primitiveRoots t ℂ,
     ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ := by
 let z := @cyclotomicRootValue S
 let d := cyclotomicRootMultiplicity (S := S) m
 have hminC := integer_minimal_cyclotomic_complex S m f hminimal
 have hrecC : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ))
     (fun n => (f n : ℂ)) = 0 := by
   rw [hminC]
   exact minimalAnnihilator_annihilates _
 obtain ⟨c, hc⟩ := cyclotomic_recurrence_expansion S m hS (fun n => (f n : ℂ)) hrecC
 have hsplit : linearFactorProduct z d = (cyclotomicProduct S m).map (Int.castRingHom ℂ) :=
   cyclotomicProduct_split S m hS
 have hminimalC : linearFactorProduct z d = minimalAnnihilator (fun n => (f n : ℂ)) :=
   hsplit.trans hminC
 apply primitive_value_norm_product_ge_one t (hS t ht)
 intro w hw
 let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, ⟨w, hw⟩⟩
 have hdi : 0 < d i := hmt
 have heq := cofactorWitness_eq_top z d (cyclotomicProduct S m)
   (cyclotomicProduct_degree_pos S m ht (hS t ht) hmt) hsplit f c hc i hdi
 change (cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) (z i) ≠ 0
 rw [heq]
 exact filtered_top_ne_zero z d (cyclotomicRootValue_injective S)
   (cyclotomicRootValue_ne_zero S hS) _ hminimalC c hc i hdi
end E

namespace E
open Finset Polynomial
theorem primitive_power_difference_product_eq_norm
   {n : ℕ} (hn : 0 < n) {L : Type*} [Field L] [Algebra ℚ L]
   [IsCyclotomicExtension {n} ℚ L] {z : L} (hz : IsPrimitiveRoot z n) (h : ℕ) :
   (∏ w ∈ primitiveRoots n ℂ, (w ^ h - 1)) =
     algebraMap ℚ ℂ (Algebra.norm ℚ (z ^ h - 1)) := by
 classical
 let : NeZero n := ⟨Nat.ne_of_gt hn⟩
 let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
 let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
 rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Finset.prod_coe_sort (primitiveRoots n ℂ)
   (fun w : ℂ => w ^ h - 1)]
 symm
 apply Fintype.prod_equiv (hz.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hn))
 intro σ
 simp only [map_sub, map_pow, map_one, IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
theorem prime_primitive_sub_one_norm_product (p : ℕ) (hp : p.Prime) :
   (∏ w ∈ primitiveRoots p ℂ, ‖w - 1‖) = (p : ℝ) := by
 let : Fact p.Prime := ⟨hp⟩
 have hpoly := cyclotomic_eq_prod_X_sub_primitiveRoots
   (Complex.isPrimitiveRoot_exp p hp.ne_zero)
 have hvalue := congrArg (Polynomial.eval (1 : ℂ)) hpoly
 simp only [eval_prod, eval_sub, eval_X, eval_C] at hvalue
 have hone : (cyclotomic p ℂ).eval 1 = (p : ℂ) := by
   simpa only [Nat.zero_add, pow_one] using (eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) 0)
 calc
   (∏ w ∈ primitiveRoots p ℂ, ‖w - 1‖) = ∏ w ∈ primitiveRoots p ℂ, ‖1 - w‖ := by
     apply prod_congr rfl
     intro w _
     exact norm_sub_rev w 1
   _ = ‖∏ w ∈ primitiveRoots p ℂ, (1 - w)‖ := (norm_prod _ _).symm
   _ = (p : ℝ) := by rw [← hvalue, hone, Complex.norm_natCast]
theorem primePower_pure_power_norm_product
   (p k s : ℕ) (hp : p.Prime) (hs : s ≤ k) :
   (∏ w ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖w ^ (p ^ s) - 1‖) =
     (p : ℝ) ^ (p ^ s) := by
 classical
 by_cases hk : k = 0
 · have hs0 : s = 0 := by omega
   subst k
   subst s
   simpa only [Nat.zero_add, pow_zero, pow_one] using prime_primitive_sub_one_norm_product p hp
 · let L := CyclotomicField (p ^ (k + 1)) ℚ
   let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
   let : NeZero ((p ^ (k + 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
   let : IsCyclotomicExtension {p ^ (k + 1)} ℚ L :=
     CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
   let : Fact p.Prime := ⟨hp⟩
   let z : L := IsCyclotomicExtension.zeta (p ^ (k + 1)) ℚ L
   have hz : IsPrimitiveRoot z (p ^ (k + 1)) := IsCyclotomicExtension.zeta_spec _ _ _
   have hnorm := hz.norm_pow_sub_one_eq_prime_pow_of_ne_zero
     (cyclotomic.irreducible_rat (pow_pos hp.pos _)) hs hk
   have hprod := primitive_power_difference_product_eq_norm (pow_pos hp.pos _) hz (p ^ s)
   rw [hnorm] at hprod
   rw [← norm_prod, hprod]
   simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
end E

namespace E
open Finset
theorem primitive_power_norm_coprime_invariant
   (n a u : ℕ) (hn : 0 < n) (hu : u.Coprime n) :
   (∏ w ∈ primitiveRoots n ℂ, ‖w ^ (a * u) - 1‖) =
     ∏ w ∈ primitiveRoots n ℂ, ‖w ^ a - 1‖ := by
 classical
 let : NeZero n := ⟨Nat.ne_of_gt hn⟩
 rw [← prod_coe_sort (primitiveRoots n ℂ) (fun w : ℂ => ‖w ^ (a * u) - 1‖),
   ← prod_coe_sort (primitiveRoots n ℂ) (fun w : ℂ => ‖w ^ a - 1‖)]
 apply Fintype.prod_equiv (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime (R := ℂ) hu)
 intro w
 simp only [IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime_apply_coe, ← pow_mul,
   Nat.mul_comm a u]
theorem primePower_general_power_norm_product
   (p k h : ℕ) (hp : p.Prime) (hh : 0 < h) (hnot : ¬p ^ (k + 1) ∣ h) :
   (∏ w ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖w ^ h - 1‖) =
     (p : ℝ) ^ (p ^ h.factorization p) := by
 let s := h.factorization p
 let u := h / p ^ s
 have hdecomp : p ^ s * u = h := Nat.ordProj_mul_ordCompl_eq_self h p
 have hcoprime : u.Coprime (p ^ (k + 1)) :=
   (Nat.coprime_ordCompl hp (Nat.ne_of_gt hh)).symm.pow_right _
 have hs : s ≤ k := by
   by_contra hsk
   have hle : k + 1 ≤ h.factorization p := by dsimp only [s] at hsk; omega
   exact hnot ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hh)).mpr hle)
 have heq := primitive_power_norm_coprime_invariant (p ^ (k + 1)) (p ^ s) u
   (pow_pos hp.pos _) hcoprime
 rw [hdecomp] at heq
 exact heq.trans (primePower_pure_power_norm_product p k s hp hs)
end E

namespace E
open Finset
theorem primePowerValuation_le_divisor_sum
   (p a n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hnot : ¬p ^ a ∣ n) :
   p ^ n.factorization p ≤ ∑ b ∈ range a, if p ^ b ∣ n then p ^ b else 0 := by
 have hv : n.factorization p < a := by
   by_contra h
   exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
 have hd : p ^ n.factorization p ∣ n :=
   (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
 have hle := single_le_sum
   (f := fun b => if p ^ b ∣ n then p ^ b else 0)
   (fun b _ => Nat.zero_le _) (mem_range.mpr hv)
 simpa only [ite_eq_left hd] using hle
def nonvanishingPrimeWeight (N : ℕ) (w : ℕ → ℕ) (p a : ℕ) : ℕ :=
 ∑ i ∈ range N, if p ^ a ∣ i + 1 then 0 else w i * p ^ (i + 1).factorization p
theorem nonvanishingPrimeWeight_le_slot_sum
   (N : ℕ) (w : ℕ → ℕ) (p a : ℕ) (hp : p.Prime) :
   nonvanishingPrimeWeight N w p a ≤ ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) := by
 calc
   nonvanishingPrimeWeight N w p a ≤
       ∑ i ∈ range N, w i * ∑ b ∈ range a, if p ^ b ∣ i + 1 then p ^ b else 0 := by
     apply sum_le_sum
     intro i _
     by_cases hd : p ^ a ∣ i + 1
     · simp only [ite_eq_left hd]
       exact Nat.zero_le _
     · simp only [ite_eq_right hd]
       exact Nat.mul_le_mul_left (w i)
         (primePowerValuation_le_divisor_sum p a (i + 1) hp (by omega) hd)
   _ = ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) := by
     simp only [mul_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro b _
     rw [rootSlots, mul_sum]
     apply sum_congr rfl
     intro i _
     split_ifs <;> simp [Nat.mul_comm]
theorem nonvanishingPrimeWeight_le_mass
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (p a : ℕ) (hp : p.Prime) :
   nonvanishingPrimeWeight N w p a ≤ a * weightMass N w := by
 calc
   nonvanishingPrimeWeight N w p a ≤ ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) :=
     nonvanishingPrimeWeight_le_slot_sum N w p a hp
   _ ≤ ∑ _b ∈ range a, weightMass N w := by
     apply sum_le_sum
     intro b _
     exact rootSlots_mul_le_mass hw (p ^ b)
   _ = a * weightMass N w := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
end E

namespace E
open Finset Polynomial
theorem cyclotomicProduct_add (S : Finset ℕ) (a b : ℕ → ℕ) :
   cyclotomicProduct S (fun n => a n + b n) = cyclotomicProduct S a * cyclotomicProduct S b := by
 simp only [cyclotomicProduct, pow_add, prod_mul_distrib]
theorem cyclotomicProduct_congr (S : Finset ℕ) (a b : ℕ → ℕ)
   (hab : ∀ n ∈ S, a n = b n) : cyclotomicProduct S a = cyclotomicProduct S b := by
 apply prod_congr rfl
 intro n hn
 rw [hab n hn]
noncomputable def regularizedCyclotomicValue (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) (z : ℂ) : ℂ :=
 ((cyclotomic t ℤ).derivative.eval₂ (Int.castRingHom ℂ) z) ^ m t *
   (cyclotomicProduct (S.erase t) m).eval₂ (Int.castRingHom ℂ) z
noncomputable def regularizedCyclotomicNorm (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) : ℝ :=
 ∏ z ∈ primitiveRoots t ℂ, ‖regularizedCyclotomicValue S m t z‖
theorem cyclotomic_derivative_eval_ne_zero (t : ℕ) (ht : 0 < t) (z : ℂ)
   (hz : z ∈ primitiveRoots t ℂ) :
   (cyclotomic t ℤ).derivative.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
 let : NeZero (t : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)⟩
 have hr : (cyclotomic t ℂ).IsRoot z :=
   (isRoot_cyclotomic_iff_charZero ht).mpr (isPrimitiveRoot_of_mem_primitiveRoots hz)
 have hd := (separable_cyclotomic t ℂ).eval₂_derivative_ne_zero (RingHom.id ℂ)
   (by simpa only [eval₂_id, Polynomial.IsRoot] using hr)
 rw [eval₂_eq_eval_map, ← derivative_map, map_cyclotomic]
 simpa only [eval₂_id] using hd
theorem cyclotomicComplement_eval_ne_zero
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
   (t : ℕ) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
   (cyclotomicProduct (S.erase t) m).eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
 simp only [eval₂_eq_eval_map, cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow,
   map_cyclotomic, eval_prod, eval_pow]
 apply prod_ne_zero_iff.mpr
 intro n hn
 apply pow_ne_zero
 intro heq
 have hnr : IsPrimitiveRoot z n :=
   (isRoot_cyclotomic_iff_charZero (hS n (mem_of_mem_erase hn))).mp heq
 have htr := isPrimitiveRoot_of_mem_primitiveRoots hz
 exact (mem_erase.mp hn).1 (hnr.unique htr)
theorem regularizedCyclotomicValue_ne_zero
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
   (t : ℕ) (ht : 0 < t) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
   regularizedCyclotomicValue S m t z ≠ 0 :=
 mul_ne_zero (pow_ne_zero _ (cyclotomic_derivative_eval_ne_zero t ht z hz))
   (cyclotomicComplement_eval_ne_zero S m hS t z hz)
theorem regularizedCyclotomicNorm_ge_one
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : 0 < t) :
   1 ≤ regularizedCyclotomicNorm S m t := by
 let A : ℤ[X] := (cyclotomic t ℤ).derivative ^ m t * cyclotomicProduct (S.erase t) m
 have hn : ∀ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
   intro z hz
   simpa only [A, eval₂_mul, eval₂_pow, regularizedCyclotomicValue] using
     regularizedCyclotomicValue_ne_zero S m hS t ht z hz
 simpa only [A, eval₂_mul, eval₂_pow, regularizedCyclotomicValue, regularizedCyclotomicNorm] using
   primitive_value_norm_product_ge_one t ht A hn
theorem regularizedCyclotomicValue_add (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) (z : ℂ) :
   regularizedCyclotomicValue S (fun n => a n + b n) t z =
     regularizedCyclotomicValue S a t z * regularizedCyclotomicValue S b t z := by
 rw [regularizedCyclotomicValue, cyclotomicProduct_add, eval₂_mul, pow_add]
 unfold regularizedCyclotomicValue
 ring
theorem regularizedCyclotomicNorm_add (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) :
   regularizedCyclotomicNorm S (fun n => a n + b n) t =
     regularizedCyclotomicNorm S a t * regularizedCyclotomicNorm S b t := by
 simp only [regularizedCyclotomicNorm, regularizedCyclotomicValue_add, norm_mul, prod_mul_distrib]
theorem regularizedCyclotomicValue_congr
   (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) (ht : t ∈ S) (z : ℂ)
   (hab : ∀ n ∈ S, a n = b n) :
   regularizedCyclotomicValue S a t z = regularizedCyclotomicValue S b t z := by
 rw [regularizedCyclotomicValue, regularizedCyclotomicValue, hab t ht,
   cyclotomicProduct_congr (S.erase t) a b (fun n hn => hab n (mem_of_mem_erase hn))]
theorem regularizedCyclotomicNorm_mono
   (S : Finset ℕ) (a b : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : t ∈ S)
   (hab : ∀ n ∈ S, a n ≤ b n) :
   regularizedCyclotomicNorm S a t ≤ regularizedCyclotomicNorm S b t := by
 let d : ℕ → ℕ := fun n => b n - a n
 have heq : regularizedCyclotomicNorm S b t = regularizedCyclotomicNorm S a t *
     regularizedCyclotomicNorm S d t := by
   rw [← regularizedCyclotomicNorm_add]
   apply prod_congr rfl
   intro z _
   congr 1
   exact regularizedCyclotomicValue_congr S b (fun n => a n + d n) t ht z
     (fun n hn => (Nat.add_sub_of_le (hab n hn)).symm)
 have hd := regularizedCyclotomicNorm_ge_one S d hS t (hS t ht)
 have ha : 0 ≤ regularizedCyclotomicNorm S a t := prod_nonneg (fun _ _ => norm_nonneg _)
 rw [heq]
 nlinarith
end E

namespace E
open Finset Polynomial
theorem cyclotomicProduct_factor (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) (ht : t ∈ S) :
   cyclotomicProduct S m = (cyclotomic t ℤ) ^ m t * cyclotomicProduct (S.erase t) m := by
 rw [mul_comm]
 exact (prod_erase_mul _ _ ht).symm
theorem eval_divByMonic_X_sub_C_eq_derivative {K : Type*} [Field K] (P : K[X]) (z : K) :
   (P /ₘ (X - C z)).eval z = P.derivative.eval z := by
 have h := congrArg (fun Q : K[X] => Q.eval z)
   (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P z)
 simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] using h
theorem complementFactor_of_factorization
   {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ) (i : I)
   (U V F : K[X]) (hF : (X - C (z i)) * U = F)
   (hfactor : linearFactorProduct z m = F ^ m i * V) :
   complementFactor z m i = U ^ m i * V := by
 classical
 apply mul_left_cancel₀ (pow_ne_zero (m i) (X_sub_C_ne_zero (z i)))
 calc
   (X - C (z i)) ^ m i * complementFactor z m i = linearFactorProduct z m := by
     rw [mul_comm]
     exact prod_erase_mul _ _ (mem_univ i)
   _ = F ^ m i * V := hfactor
   _ = (X - C (z i)) ^ m i * (U ^ m i * V) := by rw [← hF, mul_pow, mul_assoc]
theorem complementFactor_eval_eq_regularized
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (i : CyclotomicRootIndex S) :
   (complementFactor (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) i).eval
       (cyclotomicRootValue i) =
     regularizedCyclotomicValue S m i.1 (cyclotomicRootValue i) := by
 let z := cyclotomicRootValue i
 let F := cyclotomic (i.1 : ℕ) ℂ
 let U := F /ₘ (X - C z)
 let V := (cyclotomicProduct (S.erase i.1) m).map (Int.castRingHom ℂ)
 have hroot : F.IsRoot z :=
   (isRoot_cyclotomic_iff_charZero (hS i.1 i.1.property)).mpr
     (isPrimitiveRoot_of_mem_primitiveRoots i.2.property)
 have hlinear : (X - C z) * U = F := mul_divByMonic_eq_iff_isRoot.mpr hroot
 have hfactor : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
     F ^ m i.1 * V := by
   rw [cyclotomicProduct_split S m hS, cyclotomicProduct_factor S m i.1 i.1.property,
     Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic]
 have heq := complementFactor_of_factorization (@cyclotomicRootValue S)
   (cyclotomicRootMultiplicity m) i U V F hlinear hfactor
 rw [heq, eval_mul, eval_pow]
 change (F /ₘ (X - C z)).eval z ^ m i.1 * V.eval z = _
 rw [eval_divByMonic_X_sub_C_eq_derivative]
 simp only [regularizedCyclotomicValue, V, F, z, eval₂_eq_eval_map,
   ← derivative_map, map_cyclotomic]
end E

namespace E
open Finset Polynomial
noncomputable def regularizedPowerFactor (t h : ℕ) (z : ℂ) : ℂ[X] :=
 if t ∣ h then (X ^ h - 1) /ₘ (X - C z) else X ^ h - 1
noncomputable def regularizedPowerProduct (N : ℕ) (w : ℕ → ℕ) (t : ℕ) (z : ℂ) : ℂ[X] :=
 ∏ i ∈ range N, regularizedPowerFactor t (i + 1) z ^ w i
noncomputable def rawFlatPolynomial (N : ℕ) (w : ℕ → ℕ) : ℤ[X] :=
 ∏ i ∈ range N, (X ^ (i + 1) - 1) ^ w i
theorem rawFlatPolynomial_eq_cyclotomic (N : ℕ) (w : ℕ → ℕ) :
   rawFlatPolynomial N w = cyclotomicProduct (Icc 1 N) (rootSlots N w) := by
 rw [← flatPolynomial_cyclotomic_factorization]
 symm
 calc
   (-1 : ℤ[X]) ^ weightMass N w * flatPolynomial N w =
       ∏ i ∈ range N, (-1 : ℤ[X]) ^ w i * (1 - X ^ (i + 1)) ^ w i := by
     rw [weightMass, ← prod_pow_eq_pow_sum, flatPolynomial, prod_mul_distrib]
   _ = rawFlatPolynomial N w := by
     apply prod_congr rfl
     intro i _
     rw [← mul_pow]
     congr 1
     ring
theorem regularizedPowerFactor_factor
   (t h a : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z t) :
   (X - C z) ^ (if t ∣ h then a else 0) * regularizedPowerFactor t h z ^ a =
     ((X : ℂ[X]) ^ h - 1) ^ a := by
 by_cases hd : t ∣ h
 · have hzh : z ^ h = 1 := by
     obtain ⟨v, rfl⟩ := hd
     rw [pow_mul, hz.pow_eq_one, one_pow]
   have hroot : ((X : ℂ[X]) ^ h - 1).IsRoot z := by
     simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one, hzh, sub_self]
   have heq := mul_divByMonic_eq_iff_isRoot.mpr hroot
   rw [regularizedPowerFactor, ite_eq_left hd, ite_eq_left hd, ← mul_pow, heq]
 · simp only [regularizedPowerFactor, ite_eq_right hd, pow_zero, one_mul]
theorem regularizedPowerProduct_factor
   (N : ℕ) (w : ℕ → ℕ) (t : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z t) :
   (X - C z) ^ rootSlots N w t * regularizedPowerProduct N w t z =
     (rawFlatPolynomial N w).map (Int.castRingHom ℂ) := by
 rw [regularizedPowerProduct, rootSlots, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
 simp only [rawFlatPolynomial, Polynomial.map_prod, Polynomial.map_pow,
   Polynomial.map_sub, map_X, Polynomial.map_one]
 apply prod_congr rfl
 intro i _
 exact regularizedPowerFactor_factor t (i + 1) (w i) z hz
theorem regularizedPowerFactor_norm_of_dvd
   (t h : ℕ) (ht : 0 < t) (z : ℂ) (hz : IsPrimitiveRoot z t) (hd : t ∣ h) :
   ‖(regularizedPowerFactor t h z).eval z‖ = (h : ℝ) := by
 have hnorm : ‖z‖ = 1 := (hz.isOfFinOrder (Nat.ne_of_gt ht)).norm_eq_one
 rw [regularizedPowerFactor, ite_eq_left hd, eval_divByMonic_X_sub_C_eq_derivative]
 simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
   eval_C, eval_pow, eval_X, norm_mul, Complex.norm_natCast, norm_pow, hnorm,
   one_pow, mul_one]
theorem regularizedPowerFactor_primitive_norm_product
   (p k h : ℕ) (hp : p.Prime) (hh : 0 < h) :
   (∏ z ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖(regularizedPowerFactor (p ^ (k + 1)) h z).eval z‖) =
     if p ^ (k + 1) ∣ h then (h : ℝ) ^ (p ^ (k + 1)).totient
     else (p : ℝ) ^ (p ^ h.factorization p) := by
 by_cases hd : p ^ (k + 1) ∣ h
 · rw [ite_eq_left hd]
   have hn := pow_pos hp.pos (k + 1)
   have hcard : (primitiveRoots (p ^ (k + 1)) ℂ).card = (p ^ (k + 1)).totient :=
     (Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt hn)).card_primitiveRoots
   calc
     _ = ∏ _z ∈ primitiveRoots (p ^ (k + 1)) ℂ, (h : ℝ) := by
       apply prod_congr rfl
       intro z hz
       exact regularizedPowerFactor_norm_of_dvd _ _ hn z
         (isPrimitiveRoot_of_mem_primitiveRoots hz) hd
     _ = _ := by rw [prod_const, hcard]
 · rw [ite_eq_right hd]
   simp only [regularizedPowerFactor, ite_eq_right hd, eval_sub, eval_pow, eval_X, eval_one]
   exact primePower_general_power_norm_product p k h hp hh hd
end E

namespace E
open Finset Polynomial
theorem flat_regularizedValue_eq (N : ℕ) (w : ℕ → ℕ) (t : ℕ)
   (ht : t ∈ Icc 1 N) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
   regularizedCyclotomicValue (Icc 1 N) (rootSlots N w) t z =
     (regularizedPowerProduct N w t z).eval z := by
 let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨t, ht⟩, ⟨z, hz⟩⟩
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hfactor : linearFactorProduct (@cyclotomicRootValue (Icc 1 N))
     (cyclotomicRootMultiplicity (rootSlots N w)) =
     (X - C z) ^ rootSlots N w t * regularizedPowerProduct N w t z := by
   rw [cyclotomicProduct_split _ _ hS, ← rawFlatPolynomial_eq_cyclotomic]
   exact (regularizedPowerProduct_factor N w t z (isPrimitiveRoot_of_mem_primitiveRoots hz)).symm
 have hcomp := complementFactor_of_factorization (@cyclotomicRootValue (Icc 1 N))
   (cyclotomicRootMultiplicity (rootSlots N w)) i 1 (regularizedPowerProduct N w t z)
   (X - C z) (by simp [i, cyclotomicRootValue]) hfactor
 simp only [one_pow, one_mul] at hcomp
 have hv := complementFactor_eval_eq_regularized (Icc 1 N) (rootSlots N w) hS i
 rw [hcomp] at hv
 exact hv.symm
noncomputable def vanishingPowerProduct (N : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℝ :=
 ∏ i ∈ range N, if t ∣ i + 1 then ((i + 1 : ℕ) : ℝ) ^ w i else 1
theorem vanishingPowerProduct_nonneg (N : ℕ) (w : ℕ → ℕ) (t : ℕ) :
   0 ≤ vanishingPowerProduct N w t := by
 apply prod_nonneg
 intro i _
 split_ifs
 · exact pow_nonneg (Nat.cast_nonneg _) _
 · exact zero_le_one
theorem vanishingPowerProduct_le (N : ℕ) (w : ℕ → ℕ) (t : ℕ) :
   vanishingPowerProduct N w t ≤ (N : ℝ) ^ rootSlots N w t := by
 calc
   vanishingPowerProduct N w t ≤
       ∏ i ∈ range N, (N : ℝ) ^ (if t ∣ i + 1 then w i else 0) := by
     apply prod_le_prod₀
     · intro i _
       split_ifs
       · exact pow_nonneg (Nat.cast_nonneg _) _
       · exact zero_le_one
     · intro i hi
       by_cases hd : t ∣ i + 1
       · simp only [ite_eq_left hd]
         have hle : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
         exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
       · simp only [ite_eq_right hd, pow_zero, le_refl]
   _ = (N : ℝ) ^ rootSlots N w t := by rw [prod_pow_eq_pow_sum]; rfl
theorem flat_regularizedNorm_formula
   (N : ℕ) (w : ℕ → ℕ) (p k : ℕ) (hp : p.Prime)
   (ht : p ^ (k + 1) ∈ Icc 1 N) :
   regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) (p ^ (k + 1)) =
     vanishingPowerProduct N w (p ^ (k + 1)) ^ (p ^ (k + 1)).totient *
       (p : ℝ) ^ nonvanishingPrimeWeight N w p (k + 1) := by
 let t := p ^ (k + 1)
 have hstart : regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) t =
     ∏ i ∈ range N, (∏ z ∈ primitiveRoots t ℂ,
       ‖(regularizedPowerFactor t (i + 1) z).eval z‖) ^ w i := by
   unfold regularizedCyclotomicNorm
   trans ∏ z ∈ primitiveRoots t ℂ, ∏ i ∈ range N,
     ‖(regularizedPowerFactor t (i + 1) z).eval z‖ ^ w i
   · apply prod_congr rfl
     intro z hz
     rw [flat_regularizedValue_eq N w t ht z hz]
     simp only [regularizedPowerProduct, eval_prod, norm_prod, eval_pow, norm_pow]
   · rw [prod_comm]
     apply prod_congr rfl
     intro i _
     exact Finset.prod_pow _ _ _
 rw [hstart]
 trans ∏ i ∈ range N,
   (if t ∣ i + 1 then ((i + 1 : ℕ) : ℝ) ^ w i else 1) ^ t.totient *
     (p : ℝ) ^ (if t ∣ i + 1 then 0 else w i * p ^ (i + 1).factorization p)
 · apply prod_congr rfl
   intro i _
   rw [regularizedPowerFactor_primitive_norm_product p k (i + 1) hp (by omega)]
   by_cases hd : t ∣ i + 1
   · simp only [t] at hd ⊢
     simp only [ite_eq_left hd, pow_zero, mul_one, ← pow_mul, Nat.mul_comm]
   · simp only [t] at hd ⊢
     simp only [ite_eq_right hd, one_pow, one_mul, ← pow_mul, Nat.mul_comm]
 · simp only [prod_mul_distrib, Finset.prod_pow, prod_pow_eq_pow_sum,
     vanishingPowerProduct, nonvanishingPrimeWeight, t]
theorem flat_regularizedNorm_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) (p ^ (k + 1)) ≤
     ((N : ℝ) ^ rootSlots N w (p ^ (k + 1))) ^ (p ^ (k + 1)).totient *
       (p : ℝ) ^ ((k + 1) * weightMass N w) := by
 rw [flat_regularizedNorm_formula N w p k hp ht]
 have hv := vanishingPowerProduct_le N w (p ^ (k + 1))
 have hn := vanishingPowerProduct_nonneg N w (p ^ (k + 1))
 have he := nonvanishingPrimeWeight_le_mass hw p (k + 1) hp
 have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
 gcongr
end E

namespace E
open Finset
theorem log_regularizedNorm_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
     ((p ^ (k + 1)).totient : ℝ) * (rootSlots N w (p ^ (k + 1)) : ℝ) * Real.log N +
       ((k + 1) * weightMass N w : ℕ) * Real.log p := by
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hbound := (regularizedCyclotomicNorm_mono (Icc 1 N) m (rootSlots N w) hS
   (p ^ (k + 1)) ht hm).trans (flat_regularizedNorm_le hw p k hp ht)
 have hpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1)) :=
   lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one (Icc 1 N) m hS
     (p ^ (k + 1)) (pow_pos hp.pos _))
 have hN : (N : ℝ) ≠ 0 := by
   have ht' := mem_Icc.mp ht
   have : 0 < N := lt_of_lt_of_le (pow_pos hp.pos _) ht'.2
   exact_mod_cast Nat.ne_of_gt this
 have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
 have hlog := Real.log_le_log hpos hbound
 rw [Real.log_mul (pow_ne_zero _ (pow_ne_zero _ hN)) (pow_ne_zero _ hp0),
   Real.log_pow, Real.log_pow, Real.log_pow] at hlog
 nlinarith [hlog]
theorem primePower_le_twice_totient (p k : ℕ) (hp : p.Prime) :
   p ^ (k + 1) ≤ 2 * (p ^ (k + 1)).totient := by
 rw [Nat.totient_prime_pow_succ hp, pow_succ]
 have hp' : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
 have hm := Nat.mul_le_mul_left (p ^ k) hp'
 nlinarith
theorem scaled_log_regularizedNorm_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   (p ^ (k + 1) : ℕ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
     ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) *
       (Real.log N + 2 * Real.log (p ^ (k + 1) : ℕ)) := by
 have hb := mul_le_mul_of_nonneg_left (log_regularizedNorm_le hw m hm p k hp ht)
   (Nat.cast_nonneg (p ^ (k + 1)))
 have hslot : (p ^ (k + 1) : ℕ) * (rootSlots N w (p ^ (k + 1)) : ℝ) ≤ weightMass N w := by
   exact_mod_cast rootSlots_mul_le_mass hw (p ^ (k + 1))
 have hratio : (p ^ (k + 1) : ℕ) ≤ (2 : ℝ) * (p ^ (k + 1)).totient := by
   exact_mod_cast primePower_le_twice_totient p k hp
 have hN := Real.log_natCast_nonneg N
 have hpLog := Real.log_natCast_nonneg p
 have hterm1 := mul_le_mul_of_nonneg_right hslot
   (mul_nonneg (Nat.cast_nonneg ((p ^ (k + 1)).totient)) hN)
 have hterm2 := mul_le_mul_of_nonneg_right hratio
   (mul_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (weightMass N w))) hpLog)
 have htLog : Real.log (p ^ (k + 1) : ℕ) = ((k + 1 : ℕ) : ℝ) * Real.log p := by
   rw [Nat.cast_pow, Real.log_pow]
 rw [htLog]
 simp only [Nat.cast_mul] at hb
 nlinarith [hb, hterm1, hterm2]
theorem scaled_log_regularizedNorm_le_three
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   (p ^ (k + 1) : ℕ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
     3 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N := by
 have hb := scaled_log_regularizedNorm_le hw m hm p k hp ht
 have hlog : Real.log (p ^ (k + 1) : ℕ) ≤ Real.log N := by
   apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos (k + 1))
   exact_mod_cast (mem_Icc.mp ht).2
 have hmul := mul_le_mul_of_nonneg_right hlog
   (mul_nonneg (Nat.cast_nonneg ((p ^ (k + 1)).totient)) (Nat.cast_nonneg (weightMass N w)))
 nlinarith [hb, hmul]
end E

namespace E
open Finset
theorem exists_factor_ge_exp_neg {I : Type*} [Fintype I] [Nonempty I]
   (g : I → ℝ) (hg : ∀ i, 0 < g i) (D B : ℝ) (hD : 0 < D)
   (hproduct : 1 ≤ (∏ i, g i) * D)
   (hbudget : Real.log D ≤ (Fintype.card I : ℝ) * B) :
   ∃ i, Real.exp (-B) ≤ g i := by
 classical
 have hp : (∏ i, g i) ≠ 0 := ne_of_gt (prod_pos (fun i _ => hg i))
 have hlog : 0 ≤ (∑ i, Real.log (g i)) + Real.log D := by
   have hh := Real.log_nonneg hproduct
   rwa [Real.log_mul hp (ne_of_gt hD), Real.log_prod (fun i _ => ne_of_gt (hg i))] at hh
 by_contra h
 push Not at h
 have hstrict : (∑ i, Real.log (g i)) < ∑ _i : I, -B := by
   apply sum_lt_sum
   · intro i _
     have hh := Real.log_lt_log (hg i) (h i)
     rw [Real.log_exp] at hh
     exact hh.le
   · obtain ⟨i⟩ := ‹Nonempty I›
     refine ⟨i, mem_univ i, ?_⟩
     have hh := Real.log_lt_log (hg i) (h i)
     rwa [Real.log_exp] at hh
 simp only [sum_const, card_univ, nsmul_eq_mul] at hstrict
 nlinarith
end E

namespace E
open Finset
noncomputable def topDenominator (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) : ℝ :=
 (((m t - 1).factorial : ℝ) ^ t.totient) * regularizedCyclotomicNorm S m t
theorem topDenominator_pos
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : 0 < t) :
   0 < topDenominator S m t := by
 have hf : (0 : ℝ) < (m t - 1).factorial := by exact_mod_cast Nat.factorial_pos _
 exact mul_pos (pow_pos hf _) (lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one S m hS t ht))
theorem scaled_log_topDenominator_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   (p ^ (k + 1) : ℕ) * Real.log (topDenominator (Icc 1 N) m (p ^ (k + 1))) ≤
     4 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N := by
 let t := p ^ (k + 1)
 let b := m t - 1
 have ht0 : 0 < t := pow_pos hp.pos _
 have hslot := rootSlots_mul_le_mass hw t
 have hslots : rootSlots N w t ≤ weightMass N w := by nlinarith
 have hbN : b ≤ N := (Nat.sub_le _ _).trans ((hm t ht).trans (hslots.trans hMass))
 have hbt : t * b ≤ weightMass N w :=
   (Nat.mul_le_mul_left t ((Nat.sub_le _ _).trans (hm t ht))).trans hslot
 have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
 have hfbound : (b.factorial : ℝ) ≤ (N : ℝ) ^ b := by
   exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left hbN b)
 have hlogf := Real.log_le_log hf hfbound
 rw [Real.log_pow] at hlogf
 have hbtR : (t : ℝ) * b ≤ weightMass N w := by exact_mod_cast hbt
 have hlogN := Real.log_natCast_nonneg N
 have hfscaled : (t : ℝ) * Real.log (b.factorial : ℝ) ≤ (weightMass N w : ℝ) * Real.log N := by
   have h1 := mul_le_mul_of_nonneg_left hlogf (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
   have h2 := mul_le_mul_of_nonneg_right hbtR hlogN
   nlinarith
 have hR := scaled_log_regularizedNorm_le_three hw m hm p k hp ht
 have hphi := mul_le_mul_of_nonneg_left hfscaled (Nat.cast_nonneg t.totient : (0 : ℝ) ≤ t.totient)
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hRpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m t :=
   lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one _ _ hS t ht0)
 change (t : ℝ) * Real.log ((b.factorial : ℝ) ^ t.totient * regularizedCyclotomicNorm (Icc 1 N) m t) ≤ _
 rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hf)) (ne_of_gt hRpos), Real.log_pow]
 change (t : ℝ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m t) ≤ _ at hR
 nlinarith [hR, hphi]
theorem log_topDenominator_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
   Real.log (topDenominator (Icc 1 N) m (p ^ (k + 1))) ≤
     ((p ^ (k + 1)).totient : ℝ) *
       (4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N) := by
 have ht0 : (0 : ℝ) < (p ^ (k + 1) : ℕ) := by exact_mod_cast pow_pos hp.pos (k + 1)
 have h := scaled_log_topDenominator_le hw hMass m hm p k hp ht
 calc
   _ ≤ (4 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N) /
       (p ^ (k + 1) : ℕ) := (le_div_iff₀ ht0).mpr (by nlinarith [h])
   _ = _ := by ring
end E

namespace E
open Finset Polynomial
def primitiveTopCoefficient (S : Finset ℕ) (m : ℕ → ℕ)
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) : ℂ :=
 c ⟨⟨⟨t, ht⟩, z⟩, ⟨m t - 1, by change m t - 1 < m t; omega⟩⟩
theorem primitiveTopCoefficient_norm_identity
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
   ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ =
     ‖primitiveTopCoefficient S m c t ht hmt z‖ * ((m t - 1).factorial : ℝ) *
       ‖regularizedCyclotomicValue S m t z‖ := by
 let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, z⟩
 have hz : ‖(z : ℂ)‖ = 1 :=
   ((isPrimitiveRoot_of_mem_primitiveRoots z.property).isOfFinOrder (Nat.ne_of_gt (hS t ht))).norm_eq_one
 have heq := cofactorWitness_eq_top (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
   (cyclotomicProduct S m) (cyclotomicProduct_degree_pos S m ht (hS t ht) hmt)
   (cyclotomicProduct_split S m hS) f c hrep i hmt
 rw [complementFactor_eval_eq_regularized S m hS i] at heq
 have hn := congrArg norm heq
 simp only [norm_mul, norm_pow, Complex.norm_natCast] at hn
 change ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ =
   ‖primitiveTopCoefficient S m c t ht hmt z‖ *
     ((‖(z : ℂ)‖ ^ (m t - 1) * ((m t - 1).factorial : ℝ)) *
       ‖regularizedCyclotomicValue S m t z‖) at hn
 rw [hz, one_pow, one_mul] at hn
 nlinarith [hn]
theorem primitiveTopCoefficient_product_identity
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) :
   (∏ z ∈ primitiveRoots t ℂ,
     ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖) =
     (∏ z : ↥(primitiveRoots t ℂ), ‖primitiveTopCoefficient S m c t ht hmt z‖) *
       topDenominator S m t := by
 have hcard : Fintype.card ↥(primitiveRoots t ℂ) = t.totient := by
   rw [Fintype.card_coe]
   exact (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt (hS t ht))).card_primitiveRoots
 rw [← prod_coe_sort (primitiveRoots t ℂ)
   (fun z : ℂ => ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖)]
 simp_rw [primitiveTopCoefficient_norm_identity S m hS f c hrep t ht hmt]
 rw [prod_mul_distrib, prod_mul_distrib, prod_const, Finset.card_univ, hcard,
   prod_coe_sort (primitiveRoots t ℂ) (fun z : ℂ => ‖regularizedCyclotomicValue S m t z‖)]
 unfold topDenominator regularizedCyclotomicNorm
 ring
theorem primitiveTopCoefficient_ne_zero
   (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
   primitiveTopCoefficient S m c t ht hmt z ≠ 0 := by
 have hm := (cyclotomicProduct_split S m hS).trans
   (integer_minimal_cyclotomic_complex S m f hminimal)
 exact minimal_split_expansion_top_ne_zero (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
   (fun n => (f n : ℂ)) hm c hrep ⟨⟨t, ht⟩, z⟩ hmt
theorem exists_large_primePower_top_coefficient
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1))) :
   ∃ z : ↥(primitiveRoots (p ^ (k + 1)) ℂ),
     Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) ≤
       ‖primitiveTopCoefficient (Icc 1 N) m c (p ^ (k + 1)) ht hmt z‖ := by
 classical
 let t := p ^ (k + 1)
 let S := Icc 1 N
 have hS : ∀ n ∈ S, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have ht0 : 0 < t := pow_pos hp.pos _
 have hcard : Fintype.card ↥(primitiveRoots t ℂ) = t.totient := by
   rw [Fintype.card_coe]
   exact (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt ht0)).card_primitiveRoots
 let : Nonempty ↥(primitiveRoots t ℂ) := Fintype.card_pos_iff.mp
   (by rw [hcard]; exact Nat.totient_pos.mpr ht0)
 let g : ↥(primitiveRoots t ℂ) → ℝ := fun z => ‖primitiveTopCoefficient S m c t ht hmt z‖
 have hg : ∀ z, 0 < g z := fun z => norm_pos_iff.mpr
   (primitiveTopCoefficient_ne_zero S m hS f hminimal c hrep t ht hmt z)
 have hprod := minimal_cyclotomic_witness_norm_lower S m hS f hminimal ht hmt
 rw [primitiveTopCoefficient_product_identity S m hS f c hrep t ht hmt] at hprod
 have hbudget := log_topDenominator_le hw hMass m hm p k hp ht
 rw [← hcard] at hbudget
 exact exists_factor_ge_exp_neg g hg (topDenominator S m t)
   (4 * ((weightMass N w : ℝ) / t) * Real.log N) (topDenominator_pos S m hS t ht0) hprod hbudget
end E

namespace E
open Finset Polynomial IsPrimitiveRoot
theorem flat_regularizedNorm_one (N : ℕ) (w : ℕ → ℕ) (hN : 1 ≤ N) :
   regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) 1 =
     (normalizedMoment N w : ℝ) := by
 have ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
 have hz : (1 : ℂ) ∈ primitiveRoots 1 ℂ := by simp [primitiveRoots_one]
 rw [regularizedCyclotomicNorm, primitiveRoots_one, prod_singleton,
   flat_regularizedValue_eq N w 1 ht 1 hz]
 simp only [regularizedPowerProduct, eval_prod, norm_prod, eval_pow, norm_pow]
 trans ∏ i ∈ range N, ((i + 1 : ℕ) : ℝ) ^ w i
 · apply prod_congr rfl
   intro i _
   rw [regularizedPowerFactor_norm_of_dvd 1 (i + 1) zero_lt_one 1
     (IsPrimitiveRoot.one_right_iff.mpr rfl) (one_dvd _)]
 · simp only [normalizedMoment, Nat.cast_prod, Nat.cast_pow]
theorem log_topDenominator_one_le
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) :
   Real.log (topDenominator (Icc 1 N) m 1) ≤
     2 * (weightMass N w : ℝ) * Real.log N := by
 let J := weightMass N w
 let b := m 1 - 1
 have ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hslot : rootSlots N w 1 ≤ J := by simpa only [one_mul] using rootSlots_mul_le_mass hw 1
 have hb : b ≤ J := (Nat.sub_le _ _).trans ((hm 1 ht).trans hslot)
 have hJF : (J.factorial : ℝ) ≤ (N : ℝ) ^ J := by
   exact_mod_cast (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left hMass J)
 have hbF : (b.factorial : ℝ) ≤ (N : ℝ) ^ J := by
   have hle : (b.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hb
   exact hle.trans hJF
 have hR : regularizedCyclotomicNorm (Icc 1 N) m 1 ≤ (N : ℝ) ^ J := by
   calc
     _ ≤ regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) 1 :=
       regularizedCyclotomicNorm_mono _ _ _ hS 1 ht hm
     _ = (normalizedMoment N w : ℝ) := flat_regularizedNorm_one N w hN
     _ ≤ J.factorial := by
       exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos J) (normalizedMoment_dvd_factorial hw)
     _ ≤ (N : ℝ) ^ J := hJF
 have hbpos : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
 have hRpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m 1 :=
   lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one _ _ hS 1 zero_lt_one)
 have hlogb := Real.log_le_log hbpos hbF
 have hlogR := Real.log_le_log hRpos hR
 rw [Real.log_pow] at hlogb hlogR
 change Real.log ((b.factorial : ℝ) ^ Nat.totient 1 *
   regularizedCyclotomicNorm (Icc 1 N) m 1) ≤ _
 rw [Nat.totient_one, pow_one, Real.log_mul (ne_of_gt hbpos) (ne_of_gt hRpos)]
 change _ ≤ 2 * (J : ℝ) * Real.log N
 linarith
theorem exists_large_rootOne_top_coefficient
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) =
     ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (hmt : 0 < m 1) :
   ∃ z : ↥(primitiveRoots 1 ℂ),
     Real.exp (-(2 * (weightMass N w : ℝ) * Real.log N)) ≤
       ‖primitiveTopCoefficient (Icc 1 N) m c 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
 classical
 let S := Icc 1 N
 have hS : ∀ n ∈ S, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have ht : 1 ∈ S := mem_Icc.mpr ⟨le_refl 1, hN⟩
 have hcard : Fintype.card ↥(primitiveRoots 1 ℂ) = 1 := by simp [primitiveRoots_one]
 let : Nonempty ↥(primitiveRoots 1 ℂ) := ⟨⟨1, by simp [primitiveRoots_one]⟩⟩
 let g : ↥(primitiveRoots 1 ℂ) → ℝ := fun z => ‖primitiveTopCoefficient S m c 1 ht hmt z‖
 have hg : ∀ z, 0 < g z := fun z => norm_pos_iff.mpr
   (primitiveTopCoefficient_ne_zero S m hS f hminimal c hrep 1 ht hmt z)
 have hprod := minimal_cyclotomic_witness_norm_lower S m hS f hminimal ht hmt
 rw [primitiveTopCoefficient_product_identity S m hS f c hrep 1 ht hmt] at hprod
 have hbudget : Real.log (topDenominator S m 1) ≤
     (Fintype.card ↥(primitiveRoots 1 ℂ) : ℝ) *
       (2 * (weightMass N w : ℝ) * Real.log N) := by
   rw [hcard, Nat.cast_one, one_mul]
   exact log_topDenominator_one_le hw hMass hN m hm
 exact exists_factor_ge_exp_neg g hg (topDenominator S m 1)
   (2 * (weightMass N w : ℝ) * Real.log N)
   (topDenominator_pos S m hS 1 zero_lt_one) hprod hbudget
end E

namespace E
open Finset Polynomial
theorem sequenceAnnihilator_smul {K : Type*} [Field K]
   (f : ℕ → K) (a : K) (ha : a ≠ 0) :
   sequenceAnnihilator (a • f) = sequenceAnnihilator f := by
 ext p
 change shiftAction p (a • f) = 0 ↔ shiftAction p f = 0
 rw [map_smul, smul_eq_zero, or_iff_right ha]
theorem minimalAnnihilator_smul {K : Type*} [Field K]
   (f : ℕ → K) (a : K) (ha : a ≠ 0) :
   minimalAnnihilator (a • f) = minimalAnnihilator f := by
 classical
 exact congrArg (fun I : Ideal K[X] => normalize (Submodule.IsPrincipal.generator I))
   (sequenceAnnihilator_smul f a ha)
theorem scale_finite_expansion {I : Type*} [Fintype I]
   (v : I → ℕ → ℂ) (c : I → ℂ) (a : ℂ) :
   a • (∑ i, c i • v i) = ∑ i, (a * c i) • v i := by
 simp only [Finset.smul_sum, smul_smul]
theorem primitiveTopCoefficient_scale
   (S : Finset ℕ) (m : ℕ → ℕ)
   (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (a : ℂ) (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
   primitiveTopCoefficient S m (fun i => a * c i) t ht hmt z =
     a * primitiveTopCoefficient S m c t ht hmt z := rfl
theorem norm_ge_exp_of_scaled (q B : ℝ) (hq : 0 < q) (a : ℂ)
   (h : Real.exp (-B) ≤ ‖(q : ℂ) * a‖) :
   Real.exp (-(Real.log q + B)) ≤ ‖a‖ := by
 have heq : Real.exp (-(Real.log q + B)) = Real.exp (-B) / q := by
   rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hq]
   ring
 rw [heq]
 apply (div_le_iff₀ hq).mpr
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at h
 nlinarith
theorem exists_large_scaled_rootOne_top_coefficient
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (q : ℝ) (hq : 0 < q)
   (hrep : (fun n => (f n : ℂ)) = (q : ℂ) •
     (∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2))
   (hmt : 0 < m 1) :
   ∃ z : ↥(primitiveRoots 1 ℂ),
     Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) ≤
       ‖primitiveTopCoefficient (Icc 1 N) m c 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
 have hrep' : (fun n => (f n : ℂ)) = ∑ ij, ((q : ℂ) * c ij) •
     exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
   rw [hrep, scale_finite_expansion]
 obtain ⟨z, hz⟩ := exists_large_rootOne_top_coefficient hw hMass hN m hm f hminimal
   (fun ij => (q : ℂ) * c ij) hrep' hmt
 refine ⟨z, ?_⟩
 rw [primitiveTopCoefficient_scale] at hz
 exact norm_ge_exp_of_scaled q (2 * (weightMass N w : ℝ) * Real.log N) hq _ hz
end E

namespace E
open Finset Polynomial
theorem flat_multiplicity_le_dimension {N : ℕ} {w : ℕ → ℕ}
   (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) :
   ∀ n ∈ Icc 1 N, m n ≤ N := by
 intro n hn
 have hn1 := (mem_Icc.mp hn).1
 have hslots := rootSlots_mul_le_mass hw n
 have hbound := hm n hn
 nlinarith
theorem integer_recurrence_primePower_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
   (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) *
         (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤
     ∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2 := by
 obtain ⟨z, hz⟩ := exists_large_primePower_top_coefficient hw hMass m hm f hminimal c hrep p k hp ht hmt
 let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨p ^ (k + 1), ht⟩, z⟩
 have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
 have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
   (flat_multiplicity_le_dimension hw hMass m hm) (fun n => (f n : ℂ)) c hrep i hmt
 change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
     (‖primitiveTopCoefficient (Icc 1 N) m c (p ^ (k + 1)) ht hmt z‖ *
       (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤ _ at he
 refine le_trans ?_ he
 gcongr
theorem integer_recurrence_rootOne_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (hrep : (fun n => (f n : ℂ)) = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (hmt : 0 < m 1) (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(2 * (weightMass N w : ℝ) * Real.log N)) *
         (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤
     ∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2 := by
 obtain ⟨z, hz⟩ := exists_large_rootOne_top_coefficient hw hMass hN m hm f hminimal c hrep hmt
 let ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
 let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨1, ht⟩, z⟩
 have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
   (flat_multiplicity_le_dimension hw hMass m hm) (fun n => (f n : ℂ)) c hrep i hmt
 change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
     (‖primitiveTopCoefficient (Icc 1 N) m c 1 ht hmt z‖ *
       (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤ _ at he
 refine le_trans ?_ he
 gcongr
theorem minimal_integer_primePower_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
   (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) *
         (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤
     ∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2 := by
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hc := integer_minimal_cyclotomic_complex (Icc 1 N) m f hminimal
 have hrec : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
     (fun n => (f n : ℂ)) = 0 := by
   rw [hc]
   exact minimalAnnihilator_annihilates _
 obtain ⟨c, hrep⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun n => (f n : ℂ)) hrec
 exact integer_recurrence_primePower_energy_lower hw hMass m hm f hminimal c hrep p k hp ht hmt L hL hlarge
theorem minimal_integer_rootOne_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (hmt : 0 < m 1) (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(2 * (weightMass N w : ℝ) * Real.log N)) *
         (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤
     ∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2 := by
 have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
 have hc := integer_minimal_cyclotomic_complex (Icc 1 N) m f hminimal
 have hrec : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
     (fun n => (f n : ℂ)) = 0 := by
   rw [hc]
   exact minimalAnnihilator_annihilates _
 obtain ⟨c, hrep⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun n => (f n : ℂ)) hrec
 exact integer_recurrence_rootOne_energy_lower hw hMass hN m hm f hminimal c hrep hmt L hL hlarge
end E

namespace E
open Finset Polynomial
theorem shiftAction_translate_general {R : Type*} [CommRing R]
   (P : R[X]) (f : ℕ → R) (a n : ℕ) :
   shiftAction P (fun j => f (a + j)) n = shiftAction P f (a + n) := by
 simp only [shiftAction_sum, Nat.add_assoc]
theorem recurrence_zero_of_zero_tail {K : Type*} [Field K]
   (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
   (hrec : shiftAction P f = 0) (a : ℕ) (htail : ∀ n, a ≤ n → f n = 0) : f = 0 := by
 have hall : ∀ d n : ℕ, a - n = d → f n = 0 := by
   intro d
   induction d using Nat.strong_induction_on with
   | ind d ih =>
     intro n hdn
     by_cases han : a ≤ n
     · exact htail n han
     have hrow := congrFun hrec n
     rw [shiftAction_sum, sum_range_succ'] at hrow
     have hrest : (∑ j ∈ range P.natDegree, P.coeff (j + 1) * f (n + (j + 1))) = 0 := by
       apply sum_eq_zero
       intro j _
       have hsmall : a - (n + (j + 1)) < d := by omega
       rw [ih _ hsmall _ rfl, mul_zero]
     have hzero : P.coeff 0 * f n = 0 := by
       simpa only [hrest, Nat.add_zero, zero_add, add_zero, Pi.zero_apply] using hrow
     exact (mul_eq_zero.mp hzero).resolve_left hP
 exact funext (fun n => hall (a - n) n rfl)
theorem sequenceAnnihilator_translate {K : Type*} [Field K]
   (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
   (hrec : shiftAction P f = 0) (a : ℕ) :
   sequenceAnnihilator (fun n => f (a + n)) = sequenceAnnihilator f := by
 ext Q
 change shiftAction Q (fun n => f (a + n)) = 0 ↔ shiftAction Q f = 0
 constructor
 · intro hQ
   have hg : shiftAction P (shiftAction Q f) = 0 := by
     rw [← shiftAction_mul, mul_comm P Q, shiftAction_mul, hrec, shiftAction_zero_sequence]
   apply recurrence_zero_of_zero_tail P hP (shiftAction Q f) hg a
   intro n hn
   have h := congrFun hQ (n - a)
   rw [shiftAction_translate_general, Nat.add_sub_of_le hn] at h
   exact h
 · intro hQ
   funext n
   rw [shiftAction_translate_general]
   exact congrFun hQ (a + n)
theorem minimalAnnihilator_translate {K : Type*} [Field K]
   (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
   (hrec : shiftAction P f = 0) (a : ℕ) :
   minimalAnnihilator (fun n => f (a + n)) = minimalAnnihilator f := by
 classical
 exact congrArg (fun I : Ideal K[X] => normalize (Submodule.IsPrincipal.generator I))
   (sequenceAnnihilator_translate P hP f hrec a)
theorem minimalAnnihilator_flat_translate {N : ℕ} (w : ℕ → ℕ) (f : ℕ → ℚ)
   (hf : shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) f = 0) (a : ℕ) :
   minimalAnnihilator (fun n => f (a + n)) = minimalAnnihilator f := by
 apply minimalAnnihilator_translate _ _ f hf a
 simp only [coeff_map, flatPolynomial_coeff_zero, map_one, ne_eq, one_ne_zero, not_false_eq_true]
end E

namespace E
open Finset Polynomial
theorem multiplicity_log_bound_of_energy (m : ℕ) (hm : 0 < m)
   (L K B E : ℝ) (hL : 0 < L) (hK : 0 < K)
   (hscale : 2 * Real.log 4 ≤ Real.log L)
   (henergy : L * K * (Real.exp (-B) * L ^ (m - 1) / (4 : ℝ) ^ (m - 1)) ^ 2 ≤ E) :
   (m : ℝ) * Real.log L ≤ Real.log E + 2 * B - Real.log K := by
 let b := m - 1
 let A := Real.exp (-B) * L ^ b / (4 : ℝ) ^ b
 have hA : 0 < A := by dsimp [A]; positivity
 have hLA : 0 < L * K * A ^ 2 := mul_pos (mul_pos hL hK) (pow_pos hA _)
 have hlog := Real.log_le_log hLA henergy
 have hlogA : Real.log A = -B + (b : ℝ) * Real.log L - (b : ℝ) * Real.log 4 := by
   dsimp [A]
   rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hL _)))
     (pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)),
     Real.log_mul (ne_of_gt (Real.exp_pos _)) (pow_ne_zero _ (ne_of_gt hL)),
     Real.log_exp, Real.log_pow, Real.log_pow]
 change Real.log (L * K * A ^ 2) ≤ Real.log E at hlog
 rw [Real.log_mul (ne_of_gt (mul_pos hL hK)) (pow_ne_zero _ (ne_of_gt hA)),
   Real.log_mul (ne_of_gt hL) (ne_of_gt hK), Real.log_pow, hlogA] at hlog
 have hm' : (m : ℝ) = (b : ℝ) + 1 := by
   exact_mod_cast (Nat.sub_add_cancel hm : m - 1 + 1 = m).symm
 have hnonneg : 0 ≤ (b : ℝ) * (Real.log L - 2 * Real.log 4) :=
   mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hscale)
 norm_num only [Nat.cast_ofNat] at hlog
 rw [hm']
 nlinarith
theorem multiplicity_bound_of_energy (m : ℕ) (hm : 0 < m)
   (L K B E : ℝ) (hL : 16 ≤ L) (hK : 0 < K)
   (henergy : L * K * (Real.exp (-B) * L ^ (m - 1) / (4 : ℝ) ^ (m - 1)) ^ 2 ≤ E) :
   (m : ℝ) ≤ (Real.log E + 2 * B - Real.log K) / Real.log L := by
 have hLpos : 0 < L := by linarith
 have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
 have hscale : 2 * Real.log 4 ≤ Real.log L := by
   have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hL
   have heq : Real.log (16 : ℝ) = 2 * Real.log 4 := by
     rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]
     norm_num
   rwa [heq] at h
 exact (le_div_iff₀ hlogL).mpr
   (multiplicity_log_bound_of_energy m hm L K B E hLpos hK hscale henergy)
theorem minimal_integer_primePower_multiplicity_bound
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
   (L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2) ≤ E) :
   (m (p ^ (k + 1)) : ℝ) ≤
     (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
       Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
 have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
 have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
 have henergy := (minimal_integer_primePower_energy_lower hw hMass m hm f hminimal
   p k hp ht hmt L hLn hlarge).trans hE
 have h := multiplicity_bound_of_energy (m (p ^ (k + 1))) hmt (L : ℝ)
   (Real.pi / (64 * (N : ℝ))) (4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)
   E hL (by positivity) henergy
 convert h using 1
 ring
theorem minimal_integer_rootOne_multiplicity_bound
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
   (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ)))
   (hmt : 0 < m 1) (L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ n ∈ range L, ‖(f n : ℂ)‖ ^ 2) ≤ E) :
   (m 1 : ℝ) ≤ (Real.log E + 4 * (weightMass N w : ℝ) * Real.log N -
     Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
 have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
 have henergy := (minimal_integer_rootOne_energy_lower hw hMass hN m hm f hminimal hmt L hLn hlarge).trans hE
 have h := multiplicity_bound_of_energy (m 1) hmt (L : ℝ)
   (Real.pi / (64 * (N : ℝ))) (2 * (weightMass N w : ℝ) * Real.log N)
   E hL (by positivity) henergy
 convert h using 1
 ring
end E

namespace E
open Finset Polynomial
def padExpansionCoefficient {K I : Type*} [Zero K] {m M : I → ℕ}
   (a : (Σ i, Fin (m i)) → K) (ij : (Σ i, Fin (M i))) : K :=
 padFin (fun j => a ⟨ij.1, j⟩) ij.2
theorem pad_exponential_expansion {K I : Type*} [Field K] [Fintype I]
   (z : I → K) (m M : I → ℕ) (hm : ∀ i, m i ≤ M i)
   (a : (Σ i, Fin (m i)) → K) :
   (∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient a ij • exponentialPower (z ij.1) ij.2) =
     ∑ ij : (Σ i, Fin (m i)), a ij • exponentialPower (z ij.1) ij.2 := by
 rw [Fintype.sum_sigma, Fintype.sum_sigma]
 apply sum_congr rfl
 intro i _
 exact sum_padFin_smul (fun j => a ⟨i, j⟩) (hm i)
   (fun j => exponentialPower (z i) j)
def polynomialExpansionCoefficient {K I : Type*} [Field K] [DecidableEq I]
   (M : I → ℕ) (i₀ : I) (P : K[X]) (ij : (Σ i, Fin (M i))) : K :=
 if ij.1 = i₀ then P.coeff ij.2 else 0
theorem polynomial_exponential_expansion {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
   (z : I → K) (M : I → ℕ) (i₀ : I) (hz : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀) :
   (fun n : ℕ => P.eval (n : K)) =
     ∑ ij : (Σ i, Fin (M i)), polynomialExpansionCoefficient M i₀ P ij •
       exponentialPower (z ij.1) ij.2 := by
 rw [Fintype.sum_sigma, sum_eq_single i₀]
 · funext n
   have h := eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hP) (n : K)
   change P.eval (n : K) = ∑ j : Fin (M i₀), P.coeff j * (n : K) ^ (j : ℕ) at h
   simpa only [polynomialExpansionCoefficient, ite_true, Finset.sum_apply, Pi.smul_apply,
     smul_eq_mul, exponentialPower, exponentialSequence, hz, one_pow, one_mul] using h
 · intro i _ hi
   apply sum_eq_zero
   intro j _
   simp only [polynomialExpansionCoefficient, ite_eq_right hi, zero_smul]
 · intro h
   exact False.elim (h (mem_univ _))
theorem nonunit_expansion_sum_zero {K I : Type*} [Field K] [CharZero K]
   [Fintype I] [DecidableEq I]
   (z : I → K) (M : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
   (i₀ : I) (hroot : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀)
   (f g : ℕ → K) (hfP : f + g = fun n : ℕ => P.eval (n : K))
   (a b : (Σ i, Fin (M i)) → K)
   (ha : f = ∑ ij, a ij • exponentialPower (z ij.1) ij.2)
   (hb : g = ∑ ij, b ij • exponentialPower (z ij.1) ij.2) :
   ∀ i, i ≠ i₀ → ∀ j : Fin (M i), a ⟨i, j⟩ + b ⟨i, j⟩ = 0 := by
 have hpoly := polynomial_exponential_expansion z M i₀ hroot P hP
 have hzero : (∑ ij, (a ij + b ij - polynomialExpansionCoefficient M i₀ P ij) •
     exponentialPower (z ij.1) ij.2) = 0 := by
   simp_rw [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
   rw [← ha, ← hb, ← hpoly, hfP, sub_self]
 have hli := exponentialPower_family_linearIndependent z M hinj hz
 intro i hi j
 have h := Fintype.linearIndependent_iff.mp hli _ hzero ⟨i, j⟩
 simpa only [polynomialExpansionCoefficient, ite_eq_right hi, sub_zero] using h
theorem multiplicity_le_of_padded_sum_zero {K : Type*} [Field K]
   {m n M : ℕ} (a : Fin m → K) (b : Fin n → K)
   (hm : m ≤ M)
   (ha : ∀ hp : 0 < m, a ⟨m - 1, by omega⟩ ≠ 0)
   (hsum : ∀ j : Fin M, padFin a j + padFin b j = 0) : m ≤ n := by
 by_contra hmn
 have hp : 0 < m := by omega
 let j : Fin M := ⟨m - 1, by omega⟩
 have h := hsum j
 have hjm : m - 1 < m := by omega
 have hjn : ¬m - 1 < n := by omega
 change (if h : m - 1 < m then a ⟨m - 1, h⟩ else 0) +
   (if h : m - 1 < n then b ⟨m - 1, h⟩ else 0) = 0 at h
 rw [dite_eq_left hjm, dite_eq_right hjn, add_zero] at h
 exact ha hp h
theorem multiplicities_eq_of_padded_sum_zero {K : Type*} [Field K]
   {m n M : ℕ} (a : Fin m → K) (b : Fin n → K)
   (hm : m ≤ M) (hn : n ≤ M)
   (ha : ∀ hp : 0 < m, a ⟨m - 1, by omega⟩ ≠ 0)
   (hb : ∀ hp : 0 < n, b ⟨n - 1, by omega⟩ ≠ 0)
   (hsum : ∀ j : Fin M, padFin a j + padFin b j = 0) : m = n := by
 apply Nat.le_antisymm (multiplicity_le_of_padded_sum_zero a b hm ha hsum)
 apply multiplicity_le_of_padded_sum_zero b a hn hb
 intro j
 rw [add_comm]
 exact hsum j
end E

namespace E
open Finset Polynomial
theorem minimal_nonunit_component_comparison {K I : Type*} [Field K] [CharZero K]
   [Fintype I] [DecidableEq I]
   (z : I → K) (m n M : I → ℕ) (hm : ∀ i, m i ≤ M i) (hn : ∀ i, n i ≤ M i)
   (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
   (i₀ : I) (hroot : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀)
   (f g : ℕ → K) (hfP : f + g = fun j : ℕ => P.eval (j : K))
   (a : (Σ i, Fin (m i)) → K) (b : (Σ i, Fin (n i)) → K)
   (ha : f = ∑ ij, a ij • exponentialPower (z ij.1) ij.2)
   (hb : g = ∑ ij, b ij • exponentialPower (z ij.1) ij.2)
   (hminf : linearFactorProduct z m = minimalAnnihilator f)
   (hming : linearFactorProduct z n = minimalAnnihilator g) :
   (∀ i, i ≠ i₀ → m i = n i) ∧
     (∀ i, i ≠ i₀ → ∀ j : ℕ, ∀ hjm : j < m i, ∀ hjn : j < n i,
       a ⟨i, ⟨j, hjm⟩⟩ + b ⟨i, ⟨j, hjn⟩⟩ = 0) := by
 have ha' : f = ∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient a ij •
     exponentialPower (z ij.1) ij.2 := by rw [pad_exponential_expansion z m M hm a]; exact ha
 have hb' : g = ∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient b ij •
     exponentialPower (z ij.1) ij.2 := by rw [pad_exponential_expansion z n M hn b]; exact hb
 have hcompare := nonunit_expansion_sum_zero z M hinj hz i₀ hroot P hP f g hfP
   (padExpansionCoefficient a) (padExpansionCoefficient b) ha' hb'
 constructor
 · intro i hi
   apply multiplicities_eq_of_padded_sum_zero (fun j => a ⟨i, j⟩) (fun j => b ⟨i, j⟩)
     (hm i) (hn i)
   · intro hp
     exact minimal_split_expansion_top_ne_zero z m f hminf a ha i hp
   · intro hp
     exact minimal_split_expansion_top_ne_zero z n g hming b hb i hp
   · intro j
     exact hcompare i hi j
 · intro i hi j hjm hjn
   have hjM : j < M i := hjm.trans_le (hm i)
   have h := hcompare i hi ⟨j, hjM⟩
   simpa only [padExpansionCoefficient, padFin, dite_eq_left hjm, dite_eq_left hjn] using h
theorem rational_minimal_cyclotomic_complex
   (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f) :
   (cyclotomicProduct S m).map (Int.castRingHom ℂ) =
     minimalAnnihilator (fun n => (f n : ℂ)) := by
 have hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) f = 0 := by
   rw [hminimal]
   exact minimalAnnihilator_annihilates f
 have hb := minimalAnnihilator_map (L := ℂ) f ((cyclotomicProduct S m).map (Int.castRingHom ℚ))
   ((cyclotomicProduct_monic S m).map _) hf
 rw [← hminimal, Polynomial.map_map] at hb
 exact hb
noncomputable def unitCyclotomicIndex (S : Finset ℕ) (hS : 1 ∈ S) : CyclotomicRootIndex S :=
 ⟨⟨1, hS⟩, ⟨1, by simp [IsPrimitiveRoot.primitiveRoots_one]⟩⟩
theorem unitCyclotomicIndex_value (S : Finset ℕ) (hS : 1 ∈ S) :
   cyclotomicRootValue (unitCyclotomicIndex S hS) = 1 := rfl
theorem cyclotomic_index_ne_unit (S : Finset ℕ) (hS : 1 ∈ S)
   (i : CyclotomicRootIndex S) (hi : (i.1 : ℕ) ≠ 1) : i ≠ unitCyclotomicIndex S hS := by
 intro heq
 have h := congrArg (fun j : CyclotomicRootIndex S => (j.1 : ℕ)) heq
 exact hi h
end E

namespace E
open Finset Polynomial
theorem rootSlots_one (N : ℕ) (w : ℕ → ℕ) : rootSlots N w 1 = weightMass N w := by
 simp only [rootSlots, one_dvd, ite_true, weightMass]
theorem rational_polynomial_perturbation_components
   (S : Finset ℕ) (hS : ∀ t ∈ S, 0 < t) (h1 : 1 ∈ S)
   (m n M : ℕ → ℕ) (hm : ∀ t ∈ S, m t ≤ M t) (hn : ∀ t ∈ S, n t ≤ M t)
   (f g : ℕ → ℚ)
   (hminf : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hming : (cyclotomicProduct S n).map (Int.castRingHom ℚ) = minimalAnnihilator g)
   (a : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (b : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity n i)) → ℂ)
   (ha : (fun k => (f k : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (hb : (fun k => (g k : ℂ)) = ∑ ij, b ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (P : ℂ[X]) (hP : P.degree < M 1)
   (hfg : (fun k => (f k : ℂ)) + (fun k => (g k : ℂ)) = fun k : ℕ => P.eval (k : ℂ)) :
   (∀ t ∈ S, t ≠ 1 → m t = n t) ∧
     (∀ i : CyclotomicRootIndex S, (i.1 : ℕ) ≠ 1 → ∀ j : ℕ,
       ∀ hjm : j < m i.1, ∀ hjn : j < n i.1,
         a ⟨i, ⟨j, hjm⟩⟩ + b ⟨i, ⟨j, hjn⟩⟩ = 0) := by
 classical
 have hcf : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
     minimalAnnihilator (fun k => (f k : ℂ)) :=
   (cyclotomicProduct_split S m hS).trans (rational_minimal_cyclotomic_complex S m f hminf)
 have hcg : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity n) =
     minimalAnnihilator (fun k => (g k : ℂ)) :=
   (cyclotomicProduct_split S n hS).trans (rational_minimal_cyclotomic_complex S n g hming)
 have hc := minimal_nonunit_component_comparison (@cyclotomicRootValue S)
   (cyclotomicRootMultiplicity m) (cyclotomicRootMultiplicity n) (cyclotomicRootMultiplicity M)
   (fun i => hm i.1 i.1.property) (fun i => hn i.1 i.1.property)
   (cyclotomicRootValue_injective S) (cyclotomicRootValue_ne_zero S hS)
   (unitCyclotomicIndex S h1) (unitCyclotomicIndex_value S h1) P hP
   (fun k => (f k : ℂ)) (fun k => (g k : ℂ)) hfg a b ha hb hcf hcg
 constructor
 · intro t ht ht1
   have hcard : (primitiveRoots t ℂ).card = t.totient :=
     (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt (hS t ht))).card_primitiveRoots
   have hpos : 0 < (primitiveRoots t ℂ).card := by rw [hcard]; exact Nat.totient_pos.mpr (hS t ht)
   obtain ⟨z, hz⟩ := card_pos.mp hpos
   let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, ⟨z, hz⟩⟩
   exact hc.1 i (cyclotomic_index_ne_unit S h1 i ht1)
 · intro i hi j hjm hjn
   exact hc.2 i (cyclotomic_index_ne_unit S h1 i hi) j hjm hjn
theorem complex_polynomial_sum_of_rational (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hfg : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ)) :
   (fun n => (f n : ℂ)) + (fun n => (g n : ℂ)) =
     fun n : ℕ => (P.map (algebraMap ℚ ℂ)).eval (n : ℂ) := by
 funext n
 have h := congrArg (algebraMap ℚ ℂ) (hfg n)
 have heval : (P.map (algebraMap ℚ ℂ)).eval (n : ℂ) = (algebraMap ℚ ℂ) (P.eval (n : ℚ)) := by
   rw [eval_map, ← map_natCast (algebraMap ℚ ℂ) n, eval₂_at_apply]
 change (f n : ℂ) + (g n : ℂ) = _
 rw [heval]
 simpa only [map_add, map_intCast, eq_ratCast] using h
end E

namespace E
open Finset Polynomial
theorem top_norm_eq_of_component_sum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
   (hmn : m = n) (a : Fin m → ℂ) (b : Fin n → ℂ)
   (hsum : ∀ j : ℕ, ∀ hjm : j < m, ∀ hjn : j < n, a ⟨j, hjm⟩ + b ⟨j, hjn⟩ = 0) :
   ‖a ⟨m - 1, by omega⟩‖ = ‖b ⟨n - 1, by omega⟩‖ := by
 subst n
 have h := hsum (m - 1) (by omega) (by omega)
 rw [eq_neg_of_add_eq_zero_left h, norm_neg]
theorem rational_error_primePower_coefficient_height
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.degree < weightMass N w)
   (m n : ℕ → ℕ)
   (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun j => (g j : ℚ)))
   (a : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (ha : (fun j => (f j : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1))) :
   ∃ z : ↥(primitiveRoots (p ^ (k + 1)) ℂ),
     Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) ≤
       ‖primitiveTopCoefficient (Icc 1 N) m a (p ^ (k + 1)) ht hmt z‖ := by
 classical
 let S := Icc 1 N
 have hS : ∀ t ∈ S, 0 < t := fun t ht => (mem_Icc.mp ht).1
 have htpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
 have ht1 : p ^ (k + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega : k + 1 ≠ 0))
 have hN : 0 < N := htpos.trans_le (mem_Icc.mp ht).2
 have h1 : 1 ∈ S := mem_Icc.mpr ⟨le_refl 1, hN⟩
 have hcg := integer_minimal_cyclotomic_complex S n g hming
 have hrecg : shiftAction ((cyclotomicProduct S n).map (Int.castRingHom ℂ))
     (fun j => (g j : ℂ)) = 0 := by rw [hcg]; exact minimalAnnihilator_annihilates _
 obtain ⟨b, hb⟩ := cyclotomic_recurrence_expansion S n hS (fun j => (g j : ℂ)) hrecg
 have hb' : (fun j => ((g j : ℚ) : ℂ)) =
     ∑ ij, b ij • exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
   simpa only [Rat.cast_intCast] using hb
 have hP : (P.map (algebraMap ℚ ℂ)).degree < rootSlots N w 1 := by
   rw [rootSlots_one]
   exact degree_map_le.trans_lt hdeg
 have hphaseC : (fun j => (f j : ℂ)) + (fun j => ((g j : ℚ) : ℂ)) =
     fun j : ℕ => (P.map (algebraMap ℚ ℂ)).eval (j : ℂ) := by
   simpa only [Rat.cast_intCast] using complex_polynomial_sum_of_rational f g P hphase
 have hcompare := rational_polynomial_perturbation_components S hS h1 m n (rootSlots N w)
   hm hn f (fun j => (g j : ℚ)) hminf hming a b ha hb' (P.map (algebraMap ℚ ℂ)) hP hphaseC
 have hmn : m (p ^ (k + 1)) = n (p ^ (k + 1)) := hcompare.1 _ ht ht1
 have hnt : 0 < n (p ^ (k + 1)) := by omega
 obtain ⟨z, hz⟩ := exists_large_primePower_top_coefficient hw hMass n hn g hming b hb p k hp ht hnt
 let i : CyclotomicRootIndex S := ⟨⟨p ^ (k + 1), ht⟩, z⟩
 have hnorm := top_norm_eq_of_component_sum _ _ hmt hnt hmn
   (fun j => a ⟨i, j⟩) (fun j => b ⟨i, j⟩)
   (fun j hjm hjn => hcompare.2 i ht1 j hjm hjn)
 change ‖primitiveTopCoefficient S m a (p ^ (k + 1)) ht hmt z‖ =
   ‖primitiveTopCoefficient S n b (p ^ (k + 1)) ht hnt z‖ at hnorm
 exact ⟨z, hz.trans_eq hnorm.symm⟩
end E

namespace E
open Finset Polynomial
theorem rational_error_primePower_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.degree < weightMass N w)
   (m n : ℕ → ℕ)
   (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun j => (g j : ℚ)))
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
   (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) *
         (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤
     ∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2 := by
 have hS : ∀ t ∈ Icc 1 N, 0 < t := fun t ht => (mem_Icc.mp ht).1
 have hcf := rational_minimal_cyclotomic_complex (Icc 1 N) m f hminf
 have hrecf : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
     (fun j => (f j : ℂ)) = 0 := by rw [hcf]; exact minimalAnnihilator_annihilates _
 obtain ⟨a, ha⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun j => (f j : ℂ)) hrecf
 obtain ⟨z, hz⟩ := rational_error_primePower_coefficient_height hw hMass f g P hphase hdeg
   m n hm hn hminf hming a ha p k hp ht hmt
 let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨p ^ (k + 1), ht⟩, z⟩
 have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
 have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
   (flat_multiplicity_le_dimension hw hMass m hm) (fun j => (f j : ℂ)) a ha i hmt
 change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
     (‖primitiveTopCoefficient (Icc 1 N) m a (p ^ (k + 1)) ht hmt z‖ *
       (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤ _ at he
 refine le_trans ?_ he
 gcongr
theorem rational_error_primePower_multiplicity_bound
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.degree < weightMass N w)
   (m n : ℕ → ℕ)
   (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun j => (g j : ℚ)))
   (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
   (L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
   (m (p ^ (k + 1)) : ℝ) ≤
     (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
       Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
 have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
 have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
 have henergy := (rational_error_primePower_energy_lower hw hMass f g P hphase hdeg
   m n hm hn hminf hming p k hp ht hmt L hLn hlarge).trans hE
 have h := multiplicity_bound_of_energy (m (p ^ (k + 1))) hmt (L : ℝ)
   (Real.pi / (64 * (N : ℝ))) (4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)
   E hL (by positivity) henergy
 convert h using 1
 ring
end E

namespace E
open Finset Polynomial
theorem integer_multiple_minimal_cyclotomic
   (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ) (g : ℕ → ℤ) (q : ℕ) (hq : 0 < q)
   (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f) :
   (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun j => (g j : ℚ)) := by
 have hseq : (fun j => (g j : ℚ)) = (q : ℚ) • f := funext hscale
 rw [hseq, minimalAnnihilator_smul f (q : ℚ) (by exact_mod_cast Nat.ne_of_gt hq)]
 exact hminimal
theorem complex_integer_multiple (f : ℕ → ℚ) (g : ℕ → ℤ) (q : ℕ)
   (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j) :
   (fun j => (g j : ℂ)) = (q : ℂ) • (fun j => (f j : ℂ)) := by
 funext j
 have h := congrArg (algebraMap ℚ ℂ) (hscale j)
 simpa only [map_mul, map_intCast, map_natCast, eq_ratCast, Pi.smul_apply, smul_eq_mul] using h
theorem rational_error_rootOne_coefficient_height
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
   (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
   (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (a : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
   (ha : (fun j => (f j : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
   (hmt : 0 < m 1) :
   ∃ z : ↥(primitiveRoots 1 ℂ),
     Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) ≤
       ‖primitiveTopCoefficient (Icc 1 N) m a 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
 have hming := integer_multiple_minimal_cyclotomic (Icc 1 N) m f g q hq hscale hminf
 have hqC : ((q : ℝ) : ℂ) = (q : ℂ) := by norm_cast
 have hg : (fun j => (g j : ℂ)) = ((q : ℝ) : ℂ) •
     (∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2) := by
   rw [hqC, ← ha]
   exact complex_integer_multiple f g q hscale
 exact exists_large_scaled_rootOne_top_coefficient hw hMass hN m hm g hming a
   (q : ℝ) (by exact_mod_cast hq) hg hmt
theorem rational_error_rootOne_energy_lower
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
   (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
   (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hmt : 0 < m 1) (L : ℕ) (hL : 0 < L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
       (Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) *
         (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤
     ∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2 := by
 have hS : ∀ t ∈ Icc 1 N, 0 < t := fun t ht => (mem_Icc.mp ht).1
 have hcf := rational_minimal_cyclotomic_complex (Icc 1 N) m f hminf
 have hrecf : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
     (fun j => (f j : ℂ)) = 0 := by rw [hcf]; exact minimalAnnihilator_annihilates _
 obtain ⟨a, ha⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun j => (f j : ℂ)) hrecf
 obtain ⟨z, hz⟩ := rational_error_rootOne_coefficient_height hw hMass hN f g q hq hscale m hm hminf a ha hmt
 let ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
 let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨1, ht⟩, z⟩
 have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
   (flat_multiplicity_le_dimension hw hMass m hm) (fun j => (f j : ℂ)) a ha i hmt
 change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
     (‖primitiveTopCoefficient (Icc 1 N) m a 1 ht hmt z‖ *
       (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤ _ at he
 refine le_trans ?_ he
 gcongr
theorem rational_error_rootOne_multiplicity_bound
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
   (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
   (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
   (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hmt : 0 < m 1) (L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
   (m 1 : ℝ) ≤ (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
     Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
 have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
 have henergy := (rational_error_rootOne_energy_lower hw hMass hN f g q hq hscale m hm hminf hmt
   L hLn hlarge).trans hE
 have h := multiplicity_bound_of_energy (m 1) hmt (L : ℝ)
   (Real.pi / (64 * (N : ℝ))) (Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)
   E hL (by positivity) henergy
 convert h using 1
 ring
end E

namespace E
open Finset Polynomial
theorem rational_cast_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
   (hg : shiftAction (flatPolynomial N w) g = 0) :
   shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) (fun j => (g j : ℚ)) = 0 := by
 funext j
 change shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ))
   (fun k => (Int.castRingHom ℚ) (g k)) j = 0
 rw [shiftAction_map, congrFun hg j]
 rfl
theorem flat_error_annihilation (N : ℕ) (w : ℕ → ℕ) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0) :
   shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) f = 0 := by
 have hfg : f = (fun j : ℕ => P.eval (j : ℚ)) - (fun j => (g j : ℚ)) := by
   funext j
   exact eq_sub_of_add_eq (hphase j)
 rw [hfg, map_sub, flatPolynomial_annihilates N w P hdeg,
   rational_cast_flat_recurrence N w g hg, sub_self]
theorem exists_flat_error_minimal_pair (N : ℕ) (w : ℕ → ℕ)
   (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0) :
   ∃ m n : ℕ → ℕ,
     (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
     (∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t) ∧
     (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
     (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
       minimalAnnihilator (fun j => (g j : ℚ)) := by
 obtain ⟨m, hm, hmf⟩ := exists_minimal_flat_cyclotomic_annihilator N w f
   (flat_error_annihilation N w f g P hphase hdeg hg)
 obtain ⟨n, hn, hng⟩ := exists_minimal_flat_cyclotomic_annihilator N w (fun j => (g j : ℚ))
   (rational_cast_flat_recurrence N w g hg)
 exact ⟨m, n, hm, hn, hmf, hng⟩
theorem exists_flat_error_multiplicity_bounds
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0)
   (q : ℕ) (hq : 0 < q) (hqf : ∀ j, (z j : ℚ) = (q : ℚ) * f j)
   (L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
   ∃ m : ℕ → ℕ,
     (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
     (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
     (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
       (m (p ^ (k + 1)) : ℝ) ≤
         (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
           Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
     (0 < m 1 → (m 1 : ℝ) ≤
       (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
         Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
 obtain ⟨m, n, hm, hn, hmf, hng⟩ := exists_flat_error_minimal_pair N w f g P hphase hdeg hg
 have hP : P.degree < weightMass N w := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)
 have hN : 1 ≤ N := (Nat.succ_le_of_lt (Nat.zero_le P.natDegree |>.trans_lt hdeg)).trans hMass
 refine ⟨m, hm, hmf, ?_, ?_⟩
 · intro p k hp ht hmt
   exact rational_error_primePower_multiplicity_bound hw hMass f g P hphase hP
     m n hm hn hmf hng p k hp ht hmt L hL hlarge E hE
 · intro hmt
   exact rational_error_rootOne_multiplicity_bound hw hMass hN f z q hq hqf m hm hmf hmt
     L hL hlarge E hE
end E

namespace E
open Finset Polynomial
theorem translated_phase_identity (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ)) (a j : ℕ) :
   f (a + j) + (g (a + j) : ℚ) = (P.comp (X + C (a : ℚ))).eval (j : ℚ) := by
 simpa only [eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, add_comm] using hphase (a + j)
theorem translated_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
   (hg : shiftAction (flatPolynomial N w) g = 0) (a : ℕ) :
   shiftAction (flatPolynomial N w) (fun j => g (a + j)) = 0 := by
 funext j
 rw [shiftAction_translate_general]
 exact congrFun hg (a + j)
theorem exists_integer_error_multiple (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ)) (q : ℕ)
   (hInt : integerValuedPolynomial (C (q : ℚ) * P)) :
   ∃ z : ℕ → ℤ, ∀ j, (z j : ℚ) = (q : ℚ) * f j := by
 have hint (j : ℕ) : ∃ z : ℤ, (q : ℚ) * P.eval (j : ℚ) = (z : ℚ) := by
   simpa only [eval_mul, eval_C, Int.cast_natCast] using hInt (j : ℤ)
 choose A hA using hint
 refine ⟨fun j => A j - (q : ℤ) * g j, ?_⟩
 intro j
 simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
 rw [← hA j, ← hphase j]
 ring
theorem exists_flat_error_window_multiplicity_bounds
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
   (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
   (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0)
   (q : ℕ) (hq : 0 < q) (hqf : ∀ j, (z j : ℚ) = (q : ℚ) * f j)
   (a L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range L, ‖(f (a + j) : ℂ)‖ ^ 2) ≤ E) :
   ∃ m : ℕ → ℕ,
     (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
     (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
     (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
       (m (p ^ (k + 1)) : ℝ) ≤
         (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
           Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
     (0 < m 1 → (m 1 : ℝ) ≤
       (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
         Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
 have hdeg' : (P.comp (X + C (a : ℚ))).natDegree < weightMass N w := by
   simpa only [natDegree_comp, natDegree_X_add_C, mul_one] using hdeg
 obtain ⟨m, hm, hmin, hp, hroot⟩ := exists_flat_error_multiplicity_bounds hw hMass
   (fun j => f (a + j)) (fun j => g (a + j)) (fun j => z (a + j))
   (P.comp (X + C (a : ℚ))) (translated_phase_identity f g P hphase a) hdeg'
   (translated_flat_recurrence N w g hg a) q hq (fun j => hqf (a + j)) L hL hlarge E hE
 refine ⟨m, hm, ?_, hp, hroot⟩
 exact hmin.trans (minimalAnnihilator_flat_translate w f (flat_error_annihilation N w f g P hphase hdeg hg) a)
theorem exists_rational_phase_height_bounds
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
   (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0)
   (q : ℕ) (hq : 0 < q) (hInt : integerValuedPolynomial (C (q : ℚ) * P))
   (a L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range L, ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E) :
   ∃ m : ℕ → ℕ,
     (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
     (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
       minimalAnnihilator (fun j : ℕ => P.eval (j : ℚ) - (g j : ℚ)) ∧
     (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
       (m (p ^ (k + 1)) : ℝ) ≤
         (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
           Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
     (0 < m 1 → (m 1 : ℝ) ≤
       (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
         Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
 let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
 have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by intro j; simp only [f, sub_add_cancel]
 obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
 exact exists_flat_error_window_multiplicity_bounds hw hMass f g z P hphase hdeg hg q hq hz
   a L hL hlarge E hE
end E

namespace E
open Finset Polynomial
theorem integer_annihilator_of_rational_map (P : ℤ[X]) (f : ℕ → ℤ)
   (hf : shiftAction (P.map (Int.castRingHom ℚ)) (fun n => (f n : ℚ)) = 0) :
   shiftAction P f = 0 := by
 funext n
 have h := congrFun hf n
 change shiftAction (P.map (Int.castRingHom ℚ)) (fun n => (Int.castRingHom ℚ) (f n)) n = 0 at h
 rw [shiftAction_map] at h
 change ((shiftAction P f n : ℤ) : ℚ) = 0 at h
 change shiftAction P f n = 0
 exact_mod_cast h
theorem minimal_integer_cyclotomic_annihilates (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℤ)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
     minimalAnnihilator (fun n => (f n : ℚ))) :
   shiftAction (cyclotomicProduct S m) f = 0 := by
 apply integer_annihilator_of_rational_map
 rw [hminimal]
 exact minimalAnnihilator_annihilates _
theorem annihilator_transfer_to_power (P : ℤ[X]) (f : ℕ → ℤ)
   (hf : shiftAction P f = 0) (q u k : ℕ) (hu : u.Coprime q)
   (hcong : ∀ n, (q : ℤ) ∣ f n - (u : ℤ) * (n : ℤ) ^ k) :
   ∀ n, (q : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n := by
 let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
 have hmap : shiftAction (P.map φ) (fun n => φ (f n)) = 0 := by
   funext n
   simp only [shiftAction_map, congrFun hf n, Pi.zero_apply, map_zero]
 have hseq : (fun n => φ (f n)) = (u : ZMod q) • (fun n : ℕ => φ ((n : ℤ) ^ k)) := by
   funext n
   have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hcong n)
   change φ (f n - (u : ℤ) * (n : ℤ) ^ k) = 0 at h
   rw [map_sub, map_mul] at h
   simpa only [Pi.smul_apply, smul_eq_mul, φ, Int.coe_castRingHom, Int.cast_natCast] using sub_eq_zero.mp h
 rw [hseq, map_smul] at hmap
 have hunit : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
 have hpower := hunit.smul_eq_zero.mp hmap
 intro n
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
 have h := congrFun hpower n
 rw [shiftAction_map] at h
 exact h
theorem integer_error_power_congruence (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
   (q u k : ℕ)
   (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
   (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
   ∀ n, (q : ℤ) ∣ z n - (u : ℤ) * (n : ℤ) ^ k := by
 intro n
 obtain ⟨A, hA, hmod⟩ := hPmod n
 have heqQ : (A : ℚ) = (z n : ℚ) + (q : ℚ) * (g n : ℚ) := by
   rw [← hA, ← hphase n, hscale n]
   ring
 have heq : A = z n + (q : ℤ) * g n := by exact_mod_cast heqQ
 have h := dvd_sub hmod (dvd_mul_right (q : ℤ) (g n))
 rw [heq] at h
 convert h using 1
 ring
theorem rational_error_annihilator_mod_power (S : Finset ℕ) (m : ℕ → ℕ)
   (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X]) (q u k : ℕ) (hq : 0 < q) (hu : u.Coprime q)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
   (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
   ∀ n, (q : ℤ) ∣ shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n := by
 have hminz := integer_multiple_minimal_cyclotomic S m f z q hq hscale hminimal
 exact annihilator_transfer_to_power (cyclotomicProduct S m) z
   (minimal_integer_cyclotomic_annihilates S m z hminz) q u k hu
   (integer_error_power_congruence f g z P q u k hphase hscale hPmod)
end E

namespace E
open Finset
def valuationWindow (p k m : ℕ) : ℕ :=
 ∑ j ∈ range m, (k - j).factorization p
theorem valuationWindow_eq (p k m : ℕ) (hm : m ≤ k) :
   valuationWindow p k m = m.factorial.factorization p + (k.choose m).factorization p := by
 have hprod := Nat.factorization_prod_apply (p := p)
   (S := range m) (g := fun j => k - j) (fun j hj => by
     have hjm := mem_range.mp hj
     omega)
 rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose] at hprod
 rw [Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.choose_ne_zero hm), Finsupp.add_apply] at hprod
 exact hprod.symm
theorem factorial_valuation_scaled_le (p m : ℕ) (hp : p.Prime) :
   (p - 1) * m.factorial.factorization p ≤ m := by
 let : Fact p.Prime := ⟨hp⟩
 rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
 exact Nat.sub_le _ _
 exact hp
theorem valuationWindow_scaled_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
   (p - 1) * valuationWindow p k m ≤ m + (p - 1) * Nat.log p k := by
 rw [valuationWindow_eq p k m hm, Nat.mul_add]
 exact Nat.add_le_add (factorial_valuation_scaled_le p m hp)
   (Nat.mul_le_mul_left _ Nat.factorization_choose_le_log)
theorem valuationWindow_real_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
   (valuationWindow p k m : ℝ) ≤
     (m : ℝ) / ((p : ℝ) - 1) + (Nat.log p k : ℝ) := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 have hbound : ((p : ℝ) - 1) * (valuationWindow p k m : ℝ) ≤
     (m : ℝ) + ((p : ℝ) - 1) * (Nat.log p k : ℝ) := by
   have h := valuationWindow_scaled_le p k m hp hm
   have hpNat : 1 ≤ p := hp.one_lt.le
   exact_mod_cast h
 have hd : 0 < (p : ℝ) - 1 := by linarith
 calc
   (valuationWindow p k m : ℝ) ≤
       ((m : ℝ) + ((p : ℝ) - 1) * (Nat.log p k : ℝ)) / ((p : ℝ) - 1) :=
     (le_div_iff₀ hd).mpr (by nlinarith [hbound])
   _ = (m : ℝ) / ((p : ℝ) - 1) + (Nat.log p k : ℝ) := by field_simp
def multipleWindow (d k m : ℕ) : Finset ℕ :=
 (range m).filter fun j => d ∣ k - j
theorem multipleWindow_card_le (d k m : ℕ) (hm : m ≤ k) :
   (multipleWindow d k m).card ≤ m / d + 1 := by
 classical
 have hmod (j : ℕ) (hj : j ∈ multipleWindow d k m) : j % d = k % d := by
   have hjm := mem_range.mp (mem_filter.mp hj).1
   exact (Nat.modEq_iff_dvd' (by omega : j ≤ k)).mpr (mem_filter.mp hj).2
 have hinj : Set.InjOn (fun j : ℕ => j / d) (↑(multipleWindow d k m) : Set ℕ) := by
   intro i hi j hj hdiv
   have hiMod := hmod i hi
   have hjMod := hmod j hj
   have hiSplit := Nat.div_add_mod i d
   have hjSplit := Nat.div_add_mod j d
   dsimp only at hdiv
   rw [hdiv, hiMod] at hiSplit
   rw [hjMod] at hjSplit
   omega
 have hsub : (multipleWindow d k m).image (fun j => j / d) ⊆ range (m / d + 1) := by
   intro b hb
   obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
   have hjm := mem_range.mp (mem_filter.mp hj).1
   have hdiv : j / d ≤ m / d := Nat.div_le_div_right (show j ≤ m by omega)
   exact mem_range.mpr (by omega)
 calc
   (multipleWindow d k m).card =
       ((multipleWindow d k m).image (fun j => j / d)).card :=
     (card_image_of_injOn hinj).symm
   _ ≤ (range (m / d + 1)).card := card_le_card hsub
   _ = m / d + 1 := card_range _
theorem multipleWindow_card_scaled_le (d k m : ℕ) (hm : m ≤ k) :
   d * (multipleWindow d k m).card ≤ m + d := by
 have hcount := Nat.mul_le_mul_left d (multipleWindow_card_le d k m hm)
 have hfloor := Nat.div_mul_le_self m d
 nlinarith
def rootOneWindow (p k m : ℕ) : ℕ :=
 ∑ j ∈ multipleWindow (p - 1) k m, (1 + (k - j).factorization p)
theorem rootOneWindow_le (p k m : ℕ) :
   rootOneWindow p k m ≤ (multipleWindow (p - 1) k m).card + valuationWindow p k m := by
 rw [rootOneWindow, sum_add_distrib]
 simp only [sum_const, smul_eq_mul, mul_one]
 apply Nat.add_le_add_left
 exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
theorem rootOneWindow_scaled_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
   (p - 1) * rootOneWindow p k m ≤ 2 * m + (p - 1) * (Nat.log p k + 1) := by
 have hcount := multipleWindow_card_scaled_le (p - 1) k m hm
 have hval := valuationWindow_scaled_le p k m hp hm
 calc
   (p - 1) * rootOneWindow p k m ≤
       (p - 1) * (multipleWindow (p - 1) k m).card + (p - 1) * valuationWindow p k m := by
     simpa only [Nat.mul_add] using Nat.mul_le_mul_left (p - 1) (rootOneWindow_le p k m)
   _ ≤ (m + (p - 1)) + (m + (p - 1) * Nat.log p k) := Nat.add_le_add hcount hval
   _ = _ := by ring
theorem rootOneWindow_real_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
   (rootOneWindow p k m : ℝ) ≤
     2 * (m : ℝ) / ((p : ℝ) - 1) + (Nat.log p k : ℝ) + 1 := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 have hd : 0 < (p : ℝ) - 1 := by linarith
 have hbound : ((p : ℝ) - 1) * (rootOneWindow p k m : ℝ) ≤
     2 * (m : ℝ) + ((p : ℝ) - 1) * ((Nat.log p k : ℝ) + 1) := by
   have h := rootOneWindow_scaled_le p k m hp hm
   have hpNat : 1 ≤ p := hp.one_lt.le
   exact_mod_cast h
 calc
   (rootOneWindow p k m : ℝ) ≤
       (2 * (m : ℝ) + ((p : ℝ) - 1) * ((Nat.log p k : ℝ) + 1)) / ((p : ℝ) - 1) :=
     (le_div_iff₀ hd).mpr (by nlinarith)
   _ = _ := by field_simp; ring
end E

namespace E
open Finset
def dilationDifference (g k j L : ℕ) : ℕ := g ^ (k * L) - g ^ (j * L)
theorem dilationDifference_pos {g k j L : ℕ}
   (hg : 1 < g) (hj : j < k) (hL : 0 < L) :
   0 < dilationDifference g k j L := by
 exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hg (Nat.mul_lt_mul_of_pos_right hj hL))
theorem dilationDifference_cast {g k j L : ℕ} (hg : 1 ≤ g) (hj : j ≤ k) :
   (dilationDifference g k j L : ℤ) =
     (g : ℤ) ^ (k * L) - (g : ℤ) ^ (j * L) := by
 rw [dilationDifference, Int.natCast_sub
   (Nat.pow_le_pow_right hg (Nat.mul_le_mul_right L hj))]
 simp only [Int.natCast_pow]
theorem dilationDifference_factor {g k j L : ℕ} (hj : j ≤ k) :
   dilationDifference g k j L = g ^ (j * L) * (g ^ ((k - j) * L) - 1) := by
 rw [dilationDifference, nat_power_difference_factor g (Nat.mul_le_mul_right L hj),
   ← Nat.sub_mul]
theorem primePower_le_dilation_valuation_sum
   (S : Finset ℕ) (m L : ℕ → ℕ) (g p e k : ℕ)
   (hp : p.Prime) (hg : 1 < g) (hS : ∀ n ∈ S, 0 < n)
   (hL : ∀ n ∈ S, 0 < L n) (hm : ∀ n ∈ S, m n ≤ k)
   (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
   (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   e ≤ ∑ n ∈ S, ∑ j ∈ range (m n),
     (dilationDifference g k j (L n)).factorization p := by
 have hpos (n : ℕ) (hn : n ∈ S) (j : ℕ) (hj : j ∈ range (m n)) :
     0 < dilationDifference g k j (L n) :=
   dilationDifference_pos hg (lt_of_lt_of_le (mem_range.mp hj) (hm n hn)) (hL n hn)
 have hcast :
     ((∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n) : ℕ) : ℤ) =
       ∏ n ∈ S, ∏ j ∈ range (m n),
         ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
   push_cast
   apply prod_congr rfl
   intro n hn
   apply prod_congr rfl
   intro j hj
   exact dilationDifference_cast hg.le (le_trans (mem_range.mp hj).le (hm n hn))
 have hd : p ^ e ∣ ∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n) := by
   apply Int.natCast_dvd_natCast.mp
   rw [hcast]
   exact power_annihilator_dilation_product_dvd S m L g (p ^ e) k hS hperiod hpower
 have hnonzero : (∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n)) ≠ 0 := by
   apply ne_of_gt
   apply prod_pos
   intro n hn
   exact prod_pos (hpos n hn)
 have hb := (hp.pow_dvd_iff_le_factorization hnonzero).mp hd
 rw [Nat.factorization_prod_apply (fun n hn =>
   (ne_of_gt (prod_pos (hpos n hn))))] at hb
 calc
   e ≤ ∑ n ∈ S, (∏ j ∈ range (m n), dilationDifference g k j (L n)).factorization p := hb
   _ = _ := by
     apply sum_congr rfl
     intro n hn
     exact Nat.factorization_prod_apply (fun j hj => ne_of_gt (hpos n hn j hj))
theorem dilationDifference_five_factorization {k j L : ℕ}
   (hj : j < k) (hL : 0 < L) :
   (dilationDifference 5 k j L).factorization 2 =
     2 + (k - j).factorization 2 + L.factorization 2 := by
 have hdiff : k - j ≠ 0 := by omega
 have hmain : emultiplicity 2 (dilationDifference 5 k j L) =
     2 + emultiplicity 2 (k - j) + emultiplicity 2 L := by
   rw [dilationDifference_factor hj.le, Nat.prime_two.emultiplicity_mul,
     Nat.prime_two.emultiplicity_pow, emultiplicity_eq_zero.mpr (by decide : ¬2 ∣ (5 : ℕ)),
     mul_zero, zero_add, five_power_sub_one_multiplicity,
     Nat.prime_two.emultiplicity_mul, add_assoc]
 rw [← factorization_cast_eq_emultiplicity Nat.prime_two
     (Nat.ne_of_gt (dilationDifference_pos (by decide) hj hL)),
   ← factorization_cast_eq_emultiplicity Nat.prime_two hdiff,
   ← factorization_cast_eq_emultiplicity Nat.prime_two (Nat.ne_of_gt hL)] at hmain
 exact_mod_cast hmain
end E

namespace E
theorem natCast_power_eq_one_iff_dvd_sub (g N n : ℕ) (hg : 1 ≤ g) :
   (g : ZMod N) ^ n = 1 ↔ N ∣ g ^ n - 1 := by
 rw [← sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_one,
   ← Nat.cast_sub (one_le_pow₀ hg), ZMod.natCast_eq_zero_iff]
theorem odd_prime_lift_dvd {p g n : ℕ} (hp : p.Prime) (hodd : Odd p)
   (hg : 1 < g) (hpg : ¬p ∣ g) (hd : p ∣ g ^ n - 1) :
   p ^ 2 ∣ g ^ (n * p) - 1 := by
 by_cases hn : n = 0
 · simp [hn]
 · have hNZ : g ^ n - 1 ≠ 0 :=
     Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg hn))
   have hNP : g ^ (n * p) - 1 ≠ 0 :=
     Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg (mul_ne_zero hn hp.ne_zero)))
   have hh := Nat.emultiplicity_pow_sub_pow hp hodd (x := g ^ n) (y := 1)
     hd (fun h => hpg (hp.dvd_of_dvd_pow h)) p
   rw [one_pow, ← pow_mul, hp.emultiplicity_self,
     ← factorization_cast_eq_emultiplicity hp hNZ,
     ← factorization_cast_eq_emultiplicity hp hNP] at hh
   have heq : (g ^ (n * p) - 1).factorization p = (g ^ n - 1).factorization p + 1 := by
     exact_mod_cast hh
   apply (hp.pow_dvd_iff_le_factorization hNP).mpr
   have h1 := (hp.dvd_iff_one_le_factorization hNZ).mp hd
   omega
theorem exists_odd_dilation_generator (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
   ∃ g : ℕ, 1 < g ∧ ¬p ∣ g ∧
     (∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n) ∧
     (g ^ (p - 1) - 1).factorization p = 1 := by
 classical
 let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
 have hcyclic := ZMod.isCyclic_units_of_prime_pow p hp hp2 2
 obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyclic
 let g : ℕ := (u : ZMod (p ^ 2)).val
 have hcast : (g : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) := ZMod.natCast_zmod_val _
 have ho : orderOf (g : ZMod (p ^ 2)) = p * (p - 1) := by
   have hi := orderOf_injective (Units.coeHom (ZMod (p ^ 2))) Units.coeHom_injective u
   change orderOf (u : ZMod (p ^ 2)) = orderOf u at hi
   rw [hcast, hi, hu,
     Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
   simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
 have hgp2 : g.Coprime (p ^ 2) :=
   (ZMod.isUnit_iff_coprime g (p ^ 2)).mp (hcast.symm ▸ u.isUnit)
 have hgp : g.Coprime p := hgp2.coprime_dvd_right (dvd_pow_self p (by decide))
 have hpg : ¬p ∣ g := fun hd => hp.not_dvd_one
   (hgp.symm.dvd_of_dvd_mul_left (by simpa only [mul_one] using hd : p ∣ g * 1))
 have hp3 : 3 ≤ p := by have := hp.two_le; omega
 have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
 have hg : 1 < g := by
   by_contra h
   have hcases : g = 0 ∨ g = 1 := by omega
   rcases hcases with hz | h1
   · exact hpg (hz ▸ dvd_zero p)
   · rw [h1, Nat.cast_one, orderOf_one] at ho
     nlinarith
 have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp2)
 have horder (n : ℕ) : p ^ 2 ∣ g ^ n - 1 ↔ p * (p - 1) ∣ n := by
   rw [← natCast_power_eq_one_iff_dvd_sub g (p ^ 2) n hg.le,
     ← orderOf_dvd_iff_pow_eq_one, ho]
 have hfermat : Nat.ModEq p (g ^ (p - 1)) 1 := by
   simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hgp
 have hclass (n : ℕ) : p ∣ g ^ n - 1 ↔ p - 1 ∣ n := by
   constructor
   · intro hd
     have hd2 := odd_prime_lift_dvd hp hodd hg hpg hd
     have hmul := (horder (n * p)).mp hd2
     have hc : (p - 1) * p ∣ n * p := by simpa only [Nat.mul_comm p (p - 1)] using hmul
     exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hc
   · rintro ⟨t, rfl⟩
     have ht := hfermat.pow t
     have hmod : Nat.ModEq p 1 (g ^ ((p - 1) * t)) := by
       simpa only [← pow_mul, one_pow] using ht.symm
     exact (Nat.modEq_iff_dvd' (one_le_pow₀ hg.le)).mp hmod
 have hNZ : g ^ (p - 1) - 1 ≠ 0 :=
   Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg (by omega)))
 have hlow : 1 ≤ (g ^ (p - 1) - 1).factorization p :=
   (hp.dvd_iff_one_le_factorization hNZ).mp ((hclass (p - 1)).mpr dvd_rfl)
 have hupper : ¬2 ≤ (g ^ (p - 1) - 1).factorization p := by
   intro h
   have hd := (horder (p - 1)).mp ((hp.pow_dvd_iff_le_factorization hNZ).mpr h)
   have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hd
   nlinarith
 exact ⟨g, hg, hpg, hclass, by omega⟩
end E

namespace E
theorem prime_not_dvd_pred {p : ℕ} (hp : p.Prime) : ¬p ∣ p - 1 := by
 exact Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega) (by have := hp.pos; omega)
theorem generator_power_sub_one_factorization
   {p g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
   (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
   (hbase : (g ^ (p - 1) - 1).factorization p = 1)
   {h : ℕ} (hh : 0 < h) :
   (g ^ h - 1).factorization p = if p - 1 ∣ h then 1 + h.factorization p else 0 := by
 by_cases hd : p - 1 ∣ h
 · rw [ite_eq_left hd]
   obtain ⟨t, ht⟩ := hd
   have ht0 : t ≠ 0 := by intro hz; rw [hz, mul_zero] at ht; omega
   have hpred : p - 1 ≠ 0 := by have := hp.one_lt; omega
   have hNZ : g ^ h - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
     (one_lt_pow₀ hg (Nat.ne_of_gt hh)))
   have hNZbase : g ^ (p - 1) - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
     (one_lt_pow₀ hg hpred))
   have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp2)
   have hlift := Nat.emultiplicity_pow_sub_pow hp hodd (x := g ^ (p - 1)) (y := 1)
     ((hclass (p - 1)).mpr dvd_rfl) (fun hd => hpg (hp.dvd_of_dvd_pow hd)) t
   rw [one_pow, ← pow_mul, ← ht,
     ← factorization_cast_eq_emultiplicity hp hNZ,
     ← factorization_cast_eq_emultiplicity hp hNZbase,
     ← factorization_cast_eq_emultiplicity hp ht0, hbase] at hlift
   have heq : (g ^ h - 1).factorization p = 1 + t.factorization p := by
     exact_mod_cast hlift
   rw [heq]
   congr 1
   rw [ht, Nat.factorization_mul hpred ht0, Finsupp.add_apply,
     Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_pred hp), zero_add]
 · rw [ite_eq_right hd]
   exact Nat.factorization_eq_zero_of_not_dvd ((hclass h).not.mpr hd)
theorem dilationDifference_odd_factorization
   {p g k j L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
   (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
   (hbase : (g ^ (p - 1) - 1).factorization p = 1)
   (hj : j < k) (hL : 0 < L) :
   (dilationDifference g k j L).factorization p =
     if p - 1 ∣ (k - j) * L then 1 + (k - j).factorization p + L.factorization p else 0 := by
 have hdiff : k - j ≠ 0 := by omega
 have hL0 := Nat.ne_of_gt hL
 have hlen : 0 < (k - j) * L := Nat.mul_pos (by omega) hL
 have hNZ : g ^ ((k - j) * L) - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
   (one_lt_pow₀ hg (Nat.ne_of_gt hlen)))
 rw [dilationDifference_factor hj.le, Nat.factorization_mul
   (pow_ne_zero _ (by omega : g ≠ 0)) hNZ, Finsupp.add_apply,
   Nat.factorization_eq_zero_of_not_dvd (fun hd => hpg (hp.dvd_of_dvd_pow hd)), zero_add,
   generator_power_sub_one_factorization hp hp2 hg hpg hclass hbase hlen,
   Nat.factorization_mul hdiff hL0, Finsupp.add_apply, add_assoc]
theorem generator_coprime {p g : ℕ} (hp : p.Prime) (hpg : ¬p ∣ g) : g.Coprime p :=
 (hp.coprime_iff_not_dvd.mpr hpg).symm
theorem odd_generator_prime_power_period {p g : ℕ}
   (hp : p.Prime) (hpg : ¬p ∣ g) (a : ℕ) :
   Nat.ModEq (p ^ (a + 1)) (g ^ (p ^ a * (p - 1))) 1 := by
 simpa only [Nat.totient_prime_pow_succ hp] using
   Nat.ModEq.pow_totient ((generator_coprime hp hpg).pow_right (a + 1))
theorem generator_prime_power_period_factorization {p : ℕ} (hp : p.Prime) (a : ℕ) :
   (p ^ a * (p - 1)).factorization p = a := by
 rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
   (by have := hp.one_lt; omega : p - 1 ≠ 0), Finsupp.add_apply,
   Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_pred hp), add_zero]
 simp only [Nat.factorization_pow, Finsupp.nsmul_apply, hp.factorization_self,
   nsmul_eq_mul, mul_one, Nat.cast_id]
end E

namespace E
open Finset
def oddPrimeDilationPeriod (_p n : ℕ) : ℕ := if n = 1 then 1 else n.totient
theorem oddPrimeDilationPeriod_one (p : ℕ) : oddPrimeDilationPeriod p 1 = 1 := by
 simp [oddPrimeDilationPeriod]
theorem oddPrimeDilationPeriod_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
   oddPrimeDilationPeriod p (p ^ (a + 1)) = p ^ a * (p - 1) := by
 have hn : p ^ (a + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
 rw [oddPrimeDilationPeriod, ite_eq_right hn, Nat.totient_prime_pow_succ hp]
theorem oddPrimeDilationPeriod_pos {p n : ℕ} (hp : p.Prime)
   (hn : ∃ a : ℕ, n = p ^ a) : 0 < oddPrimeDilationPeriod p n := by
 obtain ⟨a, rfl⟩ := hn
 cases a with
 | zero => simp [oddPrimeDilationPeriod]
 | succ a =>
   rw [oddPrimeDilationPeriod_pow_succ hp]
   exact Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.one_lt; omega)
theorem oddPrimeDilationPeriod_period {p g n : ℕ} (hp : p.Prime) (hpg : ¬p ∣ g)
   (hn : ∃ a : ℕ, n = p ^ a) :
   Nat.ModEq n (g ^ oddPrimeDilationPeriod p n) 1 := by
 obtain ⟨a, rfl⟩ := hn
 cases a with
 | zero => simp [oddPrimeDilationPeriod, Nat.ModEq, Nat.mod_one]
 | succ a =>
   rw [oddPrimeDilationPeriod_pow_succ hp]
   exact odd_generator_prime_power_period hp hpg a
theorem odd_dilation_rt_one_sum
   {p g k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
   (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
   (hbase : (g ^ (p - 1) - 1).factorization p = 1) (hm : m ≤ k) :
   (∑ j ∈ range m, (dilationDifference g k j 1).factorization p) = rootOneWindow p k m := by
 rw [rootOneWindow, multipleWindow, sum_filter]
 apply sum_congr rfl
 intro j hj
 rw [dilationDifference_odd_factorization hp hp2 hg hpg hclass hbase
   (lt_of_lt_of_le (mem_range.mp hj) hm) (by decide)]
 simp only [Nat.mul_one, Nat.factorization_one, Finsupp.zero_apply, add_zero]
theorem odd_dilation_primary_sum
   {p g k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
   (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
   (hbase : (g ^ (p - 1) - 1).factorization p = 1) (hm : m ≤ k) (a : ℕ) :
   (∑ j ∈ range m, (dilationDifference g k j (p ^ a * (p - 1))).factorization p) =
     (a + 1) * m + valuationWindow p k m := by
 have hL : 0 < p ^ a * (p - 1) :=
   Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.one_lt; omega)
 calc
   (∑ j ∈ range m, (dilationDifference g k j (p ^ a * (p - 1))).factorization p) =
       ∑ j ∈ range m, ((a + 1) + (k - j).factorization p) := by
     apply sum_congr rfl
     intro j hj
     have hd : p - 1 ∣ (k - j) * (p ^ a * (p - 1)) := ⟨(k - j) * p ^ a, by ring⟩
     rw [dilationDifference_odd_factorization hp hp2 hg hpg hclass hbase
       (lt_of_lt_of_le (mem_range.mp hj) hm) hL, ite_eq_left hd,
       generator_prime_power_period_factorization hp a]
     omega
   _ = _ := by
     rw [sum_add_distrib]
     simp only [sum_const, card_range, smul_eq_mul, valuationWindow]
     ring
theorem oddPrime_cyclotomic_multiplicity_bound
   (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
   (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
   (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   e ≤ ∑ n ∈ S, if n = 1 then rootOneWindow p k (m n) else
     Nat.log p n * m n + valuationWindow p k (m n) := by
 obtain ⟨g, hg, hpg, hclass, hbase⟩ := exists_odd_dilation_generator p hp hp2
 have hval := primePower_le_dilation_valuation_sum S m (oddPrimeDilationPeriod p)
   g p e k hp hg
   (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact Nat.pow_pos hp.pos)
   (fun n hn => oddPrimeDilationPeriod_pos hp (hS n hn)) hm
   (fun n hn => oddPrimeDilationPeriod_period hp hpg (hS n hn)) hpower
 apply hval.trans_eq
 apply sum_congr rfl
 intro n hn
 by_cases h1 : n = 1
 · rw [h1, ite_eq_left rfl, oddPrimeDilationPeriod_one]
   exact odd_dilation_rt_one_sum hp hp2 hg hpg hclass hbase (hm 1 (h1 ▸ hn))
 · rw [ite_eq_right h1]
   obtain ⟨a, ha⟩ := hS n hn
   cases a with
   | zero => simp only [pow_zero] at ha; exact (h1 ha).elim
   | succ a =>
     have hmm : m (p ^ (a + 1)) ≤ k := by simpa only [ha] using hm n hn
     rw [ha, oddPrimeDilationPeriod_pow_succ hp,
       odd_dilation_primary_sum hp hp2 hg hpg hclass hbase hmm,
       Nat.log_pow hp.one_lt]
theorem oddPrime_cyclotomic_multiplicity_log_bound
   (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
   (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
   (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   (p - 1) * e ≤ ∑ n ∈ S,
     if n = 1 then 2 * m n + (p - 1) * (Nat.log p k + 1) else
       ((p - 1) * Nat.log p n + 1) * m n + (p - 1) * Nat.log p k := by
 have hb := Nat.mul_le_mul_left (p - 1)
   (oddPrime_cyclotomic_multiplicity_bound S m p e k hp hp2 hS hm hpower)
 rw [mul_sum] at hb
 apply hb.trans
 apply sum_le_sum
 intro n hn
 by_cases h1 : n = 1
 · simp only [ite_eq_left h1]
   exact rootOneWindow_scaled_le p k (m n) hp (hm n hn)
 · simp only [ite_eq_right h1]
   have hw := valuationWindow_scaled_le p k (m n) hp (hm n hn)
   nlinarith
end E

namespace E
open Finset
theorem five_period_two_power (a : ℕ) :
   Nat.ModEq (2 ^ a) (5 ^ (2 ^ (a - 2))) 1 := by
 by_cases ha : a < 2
 · interval_cases a <;> decide
 · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
   have hpow := pow_orderOf_eq_one (5 : ZMod (2 ^ (b + 2)))
   rw [ZMod.orderOf_five] at hpow
   have hcast : ((5 ^ (2 ^ b) : ℕ) : ZMod (2 ^ (b + 2))) = (1 : ℕ) := by
     simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hpow
   simpa only [Nat.add_comm 2 b, Nat.add_sub_cancel] using
     (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
def twoPowerDilationPeriod (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n - 2)
theorem twoPowerDilationPeriod_pos (n : ℕ) : 0 < twoPowerDilationPeriod n :=
 Nat.pow_pos (by decide)
theorem twoPowerDilationPeriod_period (a : ℕ) :
   Nat.ModEq (2 ^ a) (5 ^ twoPowerDilationPeriod (2 ^ a)) 1 := by
 simpa only [twoPowerDilationPeriod, Nat.log_pow (by decide : 1 < (2 : ℕ))] using
   five_period_two_power a
theorem twoAdic_cyclotomic_multiplicity_bound
   (S : Finset ℕ) (m : ℕ → ℕ) (e k : ℕ)
   (hS : ∀ n ∈ S, ∃ a : ℕ, n = 2 ^ a)
   (hm : ∀ n ∈ S, m n ≤ k)
   (hpower : ∀ n, ((2 ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   e ≤ ∑ n ∈ S, ((2 + (Nat.log 2 n - 2)) * m n + valuationWindow 2 k (m n)) := by
 have hp := primePower_le_dilation_valuation_sum S m twoPowerDilationPeriod
   5 2 e k Nat.prime_two (by decide)
   (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact Nat.pow_pos (by decide))
   (fun n _ => twoPowerDilationPeriod_pos n) hm
   (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact twoPowerDilationPeriod_period a)
   hpower
 calc
   e ≤ ∑ n ∈ S, ∑ j ∈ range (m n),
       (dilationDifference 5 k j (twoPowerDilationPeriod n)).factorization 2 := hp
   _ = _ := by
     apply sum_congr rfl
     intro n hn
     calc
       (∑ j ∈ range (m n),
           (dilationDifference 5 k j (twoPowerDilationPeriod n)).factorization 2) =
           ∑ j ∈ range (m n), (2 + (Nat.log 2 n - 2) + (k - j).factorization 2) := by
         apply sum_congr rfl
         intro j hj
         rw [dilationDifference_five_factorization
           (lt_of_lt_of_le (mem_range.mp hj) (hm n hn)) (twoPowerDilationPeriod_pos n),
           twoPowerDilationPeriod]
         simp only [Nat.factorization_pow, Finsupp.nsmul_apply,
           Nat.prime_two.factorization_self, nsmul_eq_mul, mul_one, Nat.cast_id]
         ring
       _ = _ := by
         rw [sum_add_distrib]
         simp only [sum_const, card_range, smul_eq_mul, valuationWindow]
         ring
theorem twoAdic_cyclotomic_multiplicity_log_bound
   (S : Finset ℕ) (m : ℕ → ℕ) (e k : ℕ)
   (hS : ∀ n ∈ S, ∃ a : ℕ, n = 2 ^ a)
   (hm : ∀ n ∈ S, m n ≤ k)
   (hpower : ∀ n, ((2 ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   e ≤ ∑ n ∈ S, ((3 + (Nat.log 2 n - 2)) * m n + Nat.log 2 k) := by
 apply (twoAdic_cyclotomic_multiplicity_bound S m e k hS hm hpower).trans
 apply sum_le_sum
 intro n hn
 have hw := valuationWindow_scaled_le 2 k (m n) Nat.prime_two (hm n hn)
 norm_num at hw
 nlinarith
end E

namespace E
open Finset
theorem local_scaling_multiplicity_bound
   (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
   (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
   (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   (p - 1) * e ≤ ∑ n ∈ S, if n = 1 then
     3 * m n + (p - 1) * (Nat.log p k + 1) else
     (p - 1) * ((Nat.log p n + 2) * m n + Nat.log p k + 1) := by
 by_cases hp2 : p = 2
 · subst p
   simp only [Nat.reduceSub, one_mul]
   apply (twoAdic_cyclotomic_multiplicity_log_bound S m e k hS hm hpower).trans
   apply sum_le_sum
   intro n hn
   by_cases h1 : n = 1
   · rw [ite_eq_left h1, h1, Nat.log_one_right]
     simp only [Nat.zero_sub, add_zero]
     omega
   · rw [ite_eq_right h1]
     obtain ⟨a, ha⟩ := hS n hn
     have hlog : Nat.log 2 n = a := by rw [ha, Nat.log_pow (by decide : 1 < (2 : ℕ))]
     rw [hlog]
     have hc : 3 + (a - 2) ≤ a + 2 := by
       have ha1 : 1 ≤ a := by
         by_contra h
         have ha0 : a = 0 := by omega
         simp only [ha0, pow_zero] at ha
         exact h1 ha
       omega
     have hmul := Nat.mul_le_mul_right (m n) hc
     omega
 · apply (oddPrime_cyclotomic_multiplicity_log_bound S m p e k hp hp2 hS hm hpower).trans
   apply sum_le_sum
   intro n hn
   by_cases h1 : n = 1
   · simp only [ite_eq_left h1]
     omega
   · simp only [ite_eq_right h1]
     have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
     have hc : (p - 1) * Nat.log p n + 1 ≤ (p - 1) * (Nat.log p n + 2) := by
       nlinarith
     have hmul := Nat.mul_le_mul_right (m n) hc
     have htail := Nat.mul_le_mul_left (p - 1) (Nat.le_succ (Nat.log p k))
     calc
       ((p - 1) * Nat.log p n + 1) * m n + (p - 1) * Nat.log p k ≤
           ((p - 1) * (Nat.log p n + 2)) * m n + (p - 1) * (Nat.log p k + 1) :=
         Nat.add_le_add hmul htail
       _ = _ := by ring
end E

namespace E
open Finset Polynomial
noncomputable def primaryOrders (S : Finset ℕ) (p : ℕ) : Finset ℕ := by
 classical
 exact S.filter (fun n => ∃ a : ℕ, n = p ^ a)
noncomputable def nonprimaryOrders (S : Finset ℕ) (p : ℕ) : Finset ℕ := by
 classical
 exact S.filter (fun n => ¬∃ a : ℕ, n = p ^ a)
theorem mem_primaryOrders (S : Finset ℕ) (p n : ℕ) :
   n ∈ primaryOrders S p ↔ n ∈ S ∧ ∃ a : ℕ, n = p ^ a := by
 classical
 exact mem_filter
theorem mem_nonprimaryOrders (S : Finset ℕ) (p n : ℕ) :
   n ∈ nonprimaryOrders S p ↔ n ∈ S ∧ ¬∃ a : ℕ, n = p ^ a := by
 classical
 exact mem_filter
theorem cyclotomicProduct_primary_split (S : Finset ℕ) (m : ℕ → ℕ) (p : ℕ) :
   cyclotomicProduct S m =
     cyclotomicProduct (primaryOrders S p) m * cyclotomicProduct (nonprimaryOrders S p) m := by
 classical
 symm
 exact prod_filter_mul_prod_filter_not S (fun n => ∃ a : ℕ, n = p ^ a)
   (fun n => (cyclotomic n ℤ) ^ m n)
theorem nonprimaryOrders_exclude_primePowers (S : Finset ℕ) (p n : ℕ)
   (hn : n ∈ nonprimaryOrders S p) : n ≠ 1 ∧ ∀ a : ℕ, n ≠ p ^ (a + 1) := by
 have hnot := ((mem_nonprimaryOrders S p n).mp hn).2
 constructor
 · intro h
   exact hnot ⟨0, by simpa using h⟩
 · intro a h
   exact hnot ⟨a + 1, h⟩
theorem primary_power_annihilator (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct (primaryOrders S p) m) (fun j : ℕ => (j : ℤ) ^ k) n := by
 apply remove_nonprimary_cyclotomic_factors (cyclotomicProduct (primaryOrders S p) m)
   (nonprimaryOrders S p) m p e k hp
   (fun n hn => nonprimaryOrders_exclude_primePowers S p n hn)
 intro n
 rw [← cyclotomicProduct_primary_split]
 exact hglobal n
theorem primary_local_scaling_bound (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
   (hm : ∀ n ∈ S, m n ≤ k)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   (p - 1) * e ≤ ∑ n ∈ primaryOrders S p, if n = 1 then
     3 * m n + (p - 1) * (Nat.log p k + 1) else
     (p - 1) * ((Nat.log p n + 2) * m n + Nat.log p k + 1) := by
 apply local_scaling_multiplicity_bound (primaryOrders S p) m p e k hp
 · intro n hn
   exact ((mem_primaryOrders S p n).mp hn).2
 · intro n hn
   exact hm n ((mem_primaryOrders S p n).mp hn).1
 · exact primary_power_annihilator S m p e k hp hglobal
theorem rational_error_local_scaling_bound (S : Finset ℕ) (m : ℕ → ℕ)
   (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X]) (q u k : ℕ) (hq : 0 < q) (hu : u.Coprime q)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
   (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (p e : ℕ) (hp : p.Prime) (hpeq : p ^ e ∣ q) (hm : ∀ n ∈ S, m n ≤ k) :
   (p - 1) * e ≤ ∑ n ∈ primaryOrders S p, if n = 1 then
     3 * m n + (p - 1) * (Nat.log p k + 1) else
     (p - 1) * ((Nat.log p n + 2) * m n + Nat.log p k + 1) := by
 have hglobal := rational_error_annihilator_mod_power S m f g z P q u k hq hu hminimal hphase hscale hPmod
 have hdiv : ((p ^ e : ℕ) : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpeq
 exact primary_local_scaling_bound S m p e k hp hm (fun n => hdiv.trans (hglobal n))
end E

namespace E
open Finset Polynomial
theorem iteratedDifference_add {R : Type*} [Sub R] (f : ℕ → R) (a b : ℕ) :
   iteratedDifference (a + b) f = iteratedDifference b (iteratedDifference a f) := by
 induction b with
 | zero => rfl
 | succ b ih =>
   change difference (iteratedDifference (a + b) f) =
     difference (iteratedDifference b (iteratedDifference a f))
   exact congrArg difference ih
theorem difference_annihilator_reduction (q k h : ℕ) (hh : 0 < h)
   (hann : ∀ n, (q : ℤ) ∣ iteratedDifference h (fun j : ℕ => (j : ℤ) ^ k) n) :
   q ∣ reductionModulus k (h - 1) := by
 rw [dvd_reductionModulus_iff]
 intro j hj
 have hhj : h ≤ j := by omega
 have h := dvd_iteratedDifference (q : ℤ) (iteratedDifference h (fun n : ℕ => (n : ℤ) ^ k))
   hann (j - h) 0
 rw [← iteratedDifference_add, Nat.add_sub_of_le hhj, iteratedDifference_power_zero] at h
 exact_mod_cast h
theorem zeroth_difference_modulus_one (q k : ℕ)
   (hann : ∀ n, (q : ℤ) ∣ iteratedDifference 0 (fun j : ℕ => (j : ℤ) ^ k) n) : q = 1 := by
 have h := hann 1
 simp only [iteratedDifference, Nat.cast_one, one_pow] at h
 have hq : q ∣ 1 := by exact_mod_cast h
 exact Nat.dvd_one.mp hq
theorem primaryProduct_eq_rootOne (S : Finset ℕ) (m : ℕ → ℕ) (p : ℕ)
   (h1 : 1 ∈ S) (hzero : ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0) :
   cyclotomicProduct (primaryOrders S p) m = (X - 1 : ℤ[X]) ^ m 1 := by
 classical
 rw [cyclotomicProduct, prod_eq_single 1]
 · simp only [cyclotomic_one]
 · intro n hn hn1
   rw [hzero n hn hn1, pow_zero]
 · intro hnot
   exact False.elim (hnot ((mem_primaryOrders S p 1).mpr ⟨h1, ⟨0, by simp⟩⟩))
theorem primary_multiplicity_zero_of_large_prime (S : Finset ℕ) (m : ℕ → ℕ)
   (p : ℕ) (hp : p.Prime) (T : ℝ) (hpT : T < p)
   (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
   ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0 := by
 intro n hn hn1
 obtain ⟨a, ha⟩ := ((mem_primaryOrders S p n).mp hn).2
 have ha0 : a ≠ 0 := by intro h; subst a; simp only [pow_zero] at ha; exact hn1 ha
 have hpn : p ≤ n := by rw [ha]; exact le_self_pow₀ hp.one_lt.le ha0
 have hpnR : (p : ℝ) ≤ n := by exact_mod_cast hpn
 have hb := hbound n hn hn1
 by_contra hm
 have hm1 : (1 : ℝ) ≤ m n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
 have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
 have hprod := mul_le_mul_of_nonneg_left hm1 hn0
 nlinarith
theorem primary_rootOne_reduction (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ)
   (hp : p.Prime) (h1 : 1 ∈ S)
   (hzero : ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   (m 1 = 0 → p ^ e = 1) ∧
     (0 < m 1 → p ^ e ∣ reductionModulus k (m 1 - 1)) := by
 have hprimary := primary_power_annihilator S m p e k hp hglobal
 rw [primaryProduct_eq_rootOne S m p h1 hzero] at hprimary
 have hdiff : ∀ n, ((p ^ e : ℕ) : ℤ) ∣ iteratedDifference (m 1) (fun j : ℕ => (j : ℤ) ^ k) n := by
   intro n
   simpa only [shiftAction_difference_power] using hprimary n
 constructor
 · intro hm
   rw [hm] at hdiff
   exact zeroth_difference_modulus_one (p ^ e) k hdiff
 · intro hm
   exact difference_annihilator_reduction (p ^ e) k (m 1) hm hdiff
theorem large_prime_power_reduction (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ)
   (hp : p.Prime) (h1 : 1 ∈ S) (T : ℝ) (hpT : T < p)
   (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
   (m 1 = 0 → p ^ e = 1) ∧
     (0 < m 1 → p ^ e ∣ reductionModulus k (m 1 - 1)) :=
 primary_rootOne_reduction S m p e k hp h1
   (primary_multiplicity_zero_of_large_prime S m p hp T hpT hbound) hglobal
end E

namespace E
open Finset
theorem primary_order_ge_prime (S : Finset ℕ) (p n : ℕ) (hp : p.Prime)
   (hn : n ∈ primaryOrders S p) (hn1 : n ≠ 1) : p ≤ n := by
 obtain ⟨a, ha⟩ := ((mem_primaryOrders S p n).mp hn).2
 have ha0 : a ≠ 0 := by intro h; subst a; simp only [pow_zero] at ha; exact hn1 ha
 rw [ha]
 exact le_self_pow₀ hp.one_lt.le ha0
theorem primaryOrders_card_le_log (S : Finset ℕ) (p N : ℕ) (hp : p.Prime)
   (hmax : ∀ n ∈ S, n ≤ N) : (primaryOrders S p).card ≤ Nat.log p N + 1 := by
 have hle : (primaryOrders S p).card ≤ (range (Nat.log p N + 1)).card := by
   apply card_le_card_of_injOn (Nat.log p)
   · intro n hn
     exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hmax n ((mem_primaryOrders S p n).mp hn).1)))
   · intro a ha b hb hab
     obtain ⟨i, hi⟩ := ((mem_primaryOrders S p a).mp ha).2
     obtain ⟨j, hj⟩ := ((mem_primaryOrders S p b).mp hb).2
     rw [hi, hj, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at hab
     rw [hi, hj, hab]
 simpa only [card_range] using hle
theorem primary_exponent_bound (S : Finset ℕ) (m : ℕ → ℕ) (p e k N : ℕ) (hp : p.Prime)
   (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
   (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
   (e : ℝ) ≤
     (((Nat.log p N : ℝ) + 1) * ((Nat.log p N : ℝ) + 5) * T) / ((p - 1 : ℕ) : ℝ) +
       ((Nat.log p N : ℝ) + 1) * ((Nat.log p k : ℝ) + 1) := by
 let A := Nat.log p N
 let W : ℝ := (Nat.log p k : ℝ) + 1
 let b : ℝ := (p - 1 : ℕ)
 let H : ℝ := ((A : ℝ) + 5) * T + b * W
 have hb : 0 < b := by dsimp [b]; exact_mod_cast (by have := hp.two_le; omega : 0 < p - 1)
 have hW : 0 ≤ W := by dsimp [W]; positivity
 have hH : 0 ≤ H := by dsimp [H]; positivity
 have hlocal := primary_local_scaling_bound S m p e k hp hm hglobal
 have hlocalR : b * (e : ℝ) ≤ ∑ n ∈ primaryOrders S p, if n = 1 then
     3 * (m n : ℝ) + b * W else b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W) := by
   dsimp only [b, W]
   exact_mod_cast hlocal
 have hterm : ∀ n ∈ primaryOrders S p,
     (if n = 1 then 3 * (m n : ℝ) + b * W else
       b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W)) ≤ H := by
   intro n hn
   by_cases hn1 : n = 1
   · rw [ite_eq_left hn1, hn1]
     dsimp only [H]
     have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
     nlinarith
   · rw [ite_eq_right hn1]
     have hpn : p ≤ n := primary_order_ge_prime S p n hp hn hn1
     have hbn : b ≤ (n : ℝ) := by
       dsimp [b]
       exact_mod_cast (Nat.sub_le p 1).trans hpn
     have hmul : b * (m n : ℝ) ≤ T :=
       (mul_le_mul_of_nonneg_right hbn (Nat.cast_nonneg _)).trans (hbound n hn hn1)
     have hlog : (Nat.log p n : ℝ) ≤ A := by
       exact_mod_cast Nat.log_mono_right (hmax n ((mem_primaryOrders S p n).mp hn).1)
     have hstep : ((Nat.log p n : ℝ) + 2) * (b * (m n : ℝ)) ≤ ((A : ℝ) + 2) * T := by
       exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans
         (mul_le_mul_of_nonneg_right (by linarith) hT)
     dsimp only [H]
     nlinarith
 have hsum : (∑ n ∈ primaryOrders S p, if n = 1 then
     3 * (m n : ℝ) + b * W else b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W)) ≤
       ((primaryOrders S p).card : ℝ) * H := by
   calc
     _ ≤ ∑ _n ∈ primaryOrders S p, H := sum_le_sum hterm
     _ = _ := by simp
 have hcard : ((primaryOrders S p).card : ℝ) ≤ (A : ℝ) + 1 := by
   exact_mod_cast primaryOrders_card_le_log S p N hp hmax
 have htotal : b * (e : ℝ) ≤ ((A : ℝ) + 1) * H :=
   (hlocalR.trans hsum).trans (mul_le_mul_of_nonneg_right hcard hH)
 have hbp : ((p - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hb
 calc
   (e : ℝ) ≤ (((A : ℝ) + 1) * H) / b := (le_div_iff₀ hb).mpr (by nlinarith)
   _ = _ := by
     dsimp [H, b, W, A]
     field_simp [hbp]
end E

namespace E
open Finset
theorem power_dvd_factorial_of_mul_le (p e M : ℕ) (hp : 0 < p) (hpe : p * e ≤ M) :
   p ^ e ∣ M.factorial := by
 have hfirst : p ^ e ∣ p.factorial ^ e :=
   pow_dvd_pow_of_dvd (Nat.dvd_factorial hp le_rfl) e
 have hsecond : p.factorial ^ e ∣ (p * e).factorial := by
   simpa only [prod_const, card_range, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] using
     Nat.prod_factorial_dvd_factorial_sum (range e) (fun _ => p)
 exact hfirst.trans (hsecond.trans (Nat.factorial_dvd_factorial hpe))
theorem prime_scaled_exponent_bound (p e : ℕ) (hp : p.Prime)
   (A B T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
   (hpT : (p : ℝ) ≤ T)
   (he : (e : ℝ) ≤ A * T / ((p - 1 : ℕ) : ℝ) + B) :
   (p : ℝ) * e ≤ (2 * A + B) * T := by
 have hb : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
   exact_mod_cast (by have := hp.two_le; omega : 0 < p - 1)
 have hp2 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
   exact_mod_cast (by have := hp.two_le; omega : p ≤ 2 * (p - 1))
 have hratio : (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 2 :=
   (div_le_iff₀ hb).mpr hp2
 calc
   (p : ℝ) * e ≤ p * (A * T / ((p - 1 : ℕ) : ℝ) + B) :=
     mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p)
   _ = ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * (A * T) + p * B := by ring
   _ ≤ 2 * (A * T) + T * B := add_le_add
     (mul_le_mul_of_nonneg_right hratio (mul_nonneg hA hT))
     (mul_le_mul_of_nonneg_right hpT hB)
   _ = (2 * A + B) * T := by ring
def conductorCoefficient (N k : ℕ) : ℝ :=
 2 * (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5)) +
   ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1)
theorem conductorCoefficient_ge_one (N k : ℕ) : 1 ≤ conductorCoefficient N k := by
 have hN : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
 have hk : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
 unfold conductorCoefficient
 nlinarith [sq_nonneg (Nat.log 2 N : ℝ), mul_nonneg hN hk]
theorem primary_uniform_exponent_bound (S : Finset ℕ) (m : ℕ → ℕ)
   (p e k N : ℕ) (hp : p.Prime)
   (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
   (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
   (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
   (e : ℝ) ≤
     (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5) * T) /
       ((p - 1 : ℕ) : ℝ) +
     ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) := by
 have hN : (Nat.log p N : ℝ) ≤ Nat.log 2 N := by
   exact_mod_cast Nat.log_anti_left (by decide : 1 < 2) hp.two_le
 have hk : (Nat.log p k : ℝ) ≤ Nat.log 2 k := by
   exact_mod_cast Nat.log_anti_left (by decide : 1 < 2) hp.two_le
 have hA : ((Nat.log p N : ℝ) + 1) * ((Nat.log p N : ℝ) + 5) ≤
     ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5) :=
   mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
 have hB : ((Nat.log p N : ℝ) + 1) * ((Nat.log p k : ℝ) + 1) ≤
     ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) :=
   mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
 exact (primary_exponent_bound S m p e k N hp hmax hm hglobal T hT hroot hbound).trans
   (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hT)
     (Nat.cast_nonneg (p - 1))) hB)
end E

namespace E
def divisorCount (n : ℕ) : ℕ := n.divisors.card
theorem sum_divisorCount (N : ℕ) :
   (∑ n ∈ Finset.Ioc 0 N, divisorCount n) =
     ∑ n ∈ Finset.Ioc 0 N, N / n := by
 simpa only [divisorCount, ArithmeticFunction.sigma_zero_apply] using
   ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
theorem harmonic_eq_sum_Ioc (N : ℕ) :
   harmonic N = ∑ n ∈ Finset.Ioc 0 N, (n : ℚ)⁻¹ := by
 rw [harmonic, Finset.range_eq_Ico,
   Finset.sum_Ico_add' (fun n : ℕ => (n : ℚ)⁻¹) 0 N (c := 1)]
 have hset : Finset.Ico 1 (N + 1) = Finset.Ioc 0 N := by
   ext n
   simp only [Finset.mem_Ico, Finset.mem_Ioc]
   omega
 simp only [zero_add, hset]
theorem sum_divisorCount_le_harmonic (N : ℕ) :
   (∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ)) ≤ (N : ℚ) * harmonic N := by
 calc
   (∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ)) =
       ((∑ n ∈ Finset.Ioc 0 N, divisorCount n : ℕ) : ℚ) := by
     rw [Nat.cast_sum]
   _ = ((∑ n ∈ Finset.Ioc 0 N, N / n : ℕ) : ℚ) :=
     congrArg (fun m : ℕ => (m : ℚ)) (sum_divisorCount N)
   _ = ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℚ) := by rw [Nat.cast_sum]
   _ ≤ ∑ n ∈ Finset.Ioc 0 N, (N : ℚ) / (n : ℚ) :=
     Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
   _ = (N : ℚ) * ∑ n ∈ Finset.Ioc 0 N, (n : ℚ)⁻¹ := by
     rw [Finset.mul_sum]
     simp only [div_eq_mul_inv]
   _ = (N : ℚ) * harmonic N := by rw [harmonic_eq_sum_Ioc]
end E

namespace E
theorem exists_simultaneous_bound {ι κ : Type*}
   (I : Finset ι) (S : Finset κ) (hS : S.Nonempty)
   (w : ι → κ → ℚ) (M B : ℚ)
   (hw : ∀ i ∈ I, ∀ k ∈ S, 0 ≤ w i k)
   (hm : ∀ i ∈ I, ∑ k ∈ S, w i k ≤ M)
   (hbudget : (I.card : ℚ) * M ≤ (S.card : ℚ) * B) :
   ∃ k ∈ S, ∀ i ∈ I, w i k ≤ B := by
 classical
 by_contra hnone
 push Not at hnone
 have hbad : ∀ k ∈ S, B < ∑ i ∈ I, w i k := by
   intro k hk
   obtain ⟨i, hi, hlt⟩ := hnone k hk
   exact hlt.trans_le (Finset.single_le_sum (fun j hj => hw j hj k hk) hi)
 obtain ⟨k₀, hk₀⟩ := hS
 have hstrict : (∑ k ∈ S, B) < ∑ k ∈ S, ∑ i ∈ I, w i k :=
   Finset.sum_lt_sum (fun k hk => (hbad k hk).le) ⟨k₀, hk₀, hbad k₀ hk₀⟩
 have hupper : (∑ k ∈ S, ∑ i ∈ I, w i k) ≤ (I.card : ℚ) * M := by
   rw [Finset.sum_comm]
   calc
     (∑ i ∈ I, ∑ k ∈ S, w i k) ≤ ∑ i ∈ I, M :=
       Finset.sum_le_sum (fun i hi => hm i hi)
     _ = (I.card : ℚ) * M := by simp
 have hlower : (S.card : ℚ) * B < ∑ k ∈ S, ∑ i ∈ I, w i k := by
   simpa using hstrict
 exact (not_lt_of_ge hbudget) (hlower.trans_le hupper)
theorem exists_simultaneous_weighted_bound {ι κ : Type*}
   (I : Finset ι) (S : Finset κ) (hS : S.Nonempty)
   (A : ι → κ → ℚ) (d : ι → ℚ) (M B : ℚ)
   (hd : ∀ i ∈ I, 0 < d i)
   (hA : ∀ i ∈ I, ∀ k ∈ S, 0 ≤ A i k)
   (hm : ∀ i ∈ I, ∑ k ∈ S, A i k ≤ M * d i)
   (hbudget : (I.card : ℚ) * M ≤ (S.card : ℚ) * B) :
   ∃ k ∈ S, ∀ i ∈ I, A i k ≤ B * d i := by
 obtain ⟨k, hk, hbound⟩ :=
   exists_simultaneous_bound I S hS (fun i k => A i k / d i) M B
     (fun i hi k hk => div_nonneg (hA i hi k hk) (hd i hi).le)
     (fun i hi => by
       rw [← Finset.sum_div]
       exact (div_le_iff₀ (hd i hi)).mpr (hm i hi)) hbudget
 exact ⟨k, hk, fun i hi => (div_le_iff₀ (hd i hi)).mp (hbound i hi)⟩
end E

namespace E
theorem translated_sum_le (S U : Finset ℤ) (f : ℤ → ℚ) (t : ℤ)
   (hsub : ∀ k ∈ S, k - t ∈ U) (hf : ∀ u ∈ U, 0 ≤ f u) :
   (∑ k ∈ S, f (k - t)) ≤ ∑ u ∈ U, f u := by
 classical
 have hinj : ∀ a ∈ S, ∀ b ∈ S, a - t = b - t → a = b := by
   intro a _ b _ h
   omega
 have himage : S.image (fun k => k - t) ⊆ U := by
   intro u hu
   obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
   exact hsub k hk
 calc
   (∑ k ∈ S, f (k - t)) = ∑ u ∈ S.image (fun k => k - t), f u :=
     (Finset.sum_image hinj).symm
   _ ≤ ∑ u ∈ U, f u :=
     Finset.sum_le_sum_of_subset_of_nonneg himage (fun u hu _ => hf u hu)
theorem translated_sum_le_support (S U : Finset ℤ) (f : ℤ → ℚ) (t : ℤ)
   (hzero : ∀ z : ℤ, z ∉ U → f z = 0) (hf : ∀ z : ℤ, 0 ≤ f z) :
   (∑ k ∈ S, f (k - t)) ≤ ∑ u ∈ U, f u := by
 classical
 let V := S.image (fun k => k - t)
 have heq : (∑ u ∈ U, f u) = ∑ u ∈ U ∪ V, f u :=
   Finset.sum_subset Finset.subset_union_left (fun z _ hz => hzero z hz)
 have hsub : ∀ k ∈ S, k - t ∈ U ∪ V := by
   intro k hk
   exact Finset.mem_union_right U (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
 rw [heq]
 exact translated_sum_le S (U ∪ V) f t hsub (fun z _ => hf z)
theorem sum_backward_prefix_le_support (S U T : Finset ℤ) (f : ℤ → ℚ)
   (hzero : ∀ z : ℤ, z ∉ U → f z = 0) (hf : ∀ z : ℤ, 0 ≤ f z) :
   (∑ k ∈ S, ∑ t ∈ T, f (k - t)) ≤
     (T.card : ℚ) * ∑ u ∈ U, f u := by
 rw [Finset.sum_comm]
 calc
   (∑ t ∈ T, ∑ k ∈ S, f (k - t)) ≤ ∑ _t ∈ T, ∑ u ∈ U, f u :=
     Finset.sum_le_sum (fun t _ => translated_sum_le_support S U f t hzero hf)
   _ = (T.card : ℚ) * ∑ u ∈ U, f u := by simp
theorem sum_backward_prefix_le (S U T : Finset ℤ) (f : ℤ → ℚ)
   (hsub : ∀ k ∈ S, ∀ t ∈ T, k - t ∈ U)
   (hf : ∀ u ∈ U, 0 ≤ f u) :
   (∑ k ∈ S, ∑ t ∈ T, f (k - t)) ≤
     (T.card : ℚ) * ∑ u ∈ U, f u := by
 rw [Finset.sum_comm]
 calc
   (∑ t ∈ T, ∑ k ∈ S, f (k - t)) ≤ ∑ _t ∈ T, ∑ u ∈ U, f u :=
     Finset.sum_le_sum (fun t ht => translated_sum_le S U f t
       (fun k hk => hsub k hk t ht) hf)
   _ = (T.card : ℚ) * ∑ u ∈ U, f u := by simp
theorem exists_simultaneous_backward_averages {ι : Type*}
   (I : Finset ι) (S U : Finset ℤ) (T : ι → Finset ℤ) (f : ℤ → ℚ)
   (hS : S.Nonempty) (hT : ∀ i ∈ I, (T i).Nonempty)
   (hsub : ∀ i ∈ I, ∀ k ∈ S, ∀ t ∈ T i, k - t ∈ U)
   (hf : ∀ u ∈ U, 0 ≤ f u) (B : ℚ)
   (hbudget : (I.card : ℚ) * (∑ u ∈ U, f u) ≤ (S.card : ℚ) * B) :
   ∃ k ∈ S, ∀ i ∈ I,
     (∑ t ∈ T i, f (k - t)) ≤ B * ((T i).card : ℚ) := by
 apply exists_simultaneous_weighted_bound I S hS
   (fun i k => ∑ t ∈ T i, f (k - t)) (fun i => ((T i).card : ℚ))
   (∑ u ∈ U, f u) B
 · intro i hi
   exact_mod_cast Finset.card_pos.mpr (hT i hi)
 · intro i hi k hk
   exact Finset.sum_nonneg (fun t ht => hf (k - t) (hsub i hi k hk t ht))
 · intro i hi
   simpa [mul_comm] using sum_backward_prefix_le S U (T i) f
     (hsub i hi) hf
 · exact hbudget
theorem exists_simultaneous_backward_averages_support {ι : Type*}
   (I : Finset ι) (S U : Finset ℤ) (T : ι → Finset ℤ) (f : ℤ → ℚ)
   (hS : S.Nonempty) (hT : ∀ i ∈ I, (T i).Nonempty)
   (hzero : ∀ z : ℤ, z ∉ U → f z = 0)
   (hf : ∀ z : ℤ, 0 ≤ f z) (B : ℚ)
   (hbudget : (I.card : ℚ) * (∑ u ∈ U, f u) ≤ (S.card : ℚ) * B) :
   ∃ k ∈ S, ∀ i ∈ I,
     (∑ t ∈ T i, f (k - t)) ≤ B * ((T i).card : ℚ) := by
 apply exists_simultaneous_weighted_bound I S hS
   (fun i k => ∑ t ∈ T i, f (k - t)) (fun i => ((T i).card : ℚ))
   (∑ u ∈ U, f u) B
 · intro i hi
   exact_mod_cast Finset.card_pos.mpr (hT i hi)
 · intro i _ k _
   exact Finset.sum_nonneg (fun t _ => hf (k - t))
 · intro i _
   simpa [mul_comm] using sum_backward_prefix_le_support S U (T i) f hzero hf
 · exact hbudget
end E

namespace E
def divisorSupport (N : ℕ) : Finset ℤ :=
 (Finset.Ioc 0 N).image (fun n : ℕ => (n : ℤ))
def divisorWeight (N : ℕ) (z : ℤ) : ℚ :=
 if z ∈ divisorSupport N then (divisorCount z.toNat : ℚ) else 0
theorem divisorWeight_nonneg (N : ℕ) (z : ℤ) : 0 ≤ divisorWeight N z := by
 unfold divisorWeight
 split
 · exact Nat.cast_nonneg _
 · exact le_refl 0
theorem divisorWeight_zero (N : ℕ) (z : ℤ) (hz : z ∉ divisorSupport N) :
   divisorWeight N z = 0 := by
 simp [divisorWeight, hz]
theorem divisorWeight_nat {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
   divisorWeight N (n : ℤ) = (divisorCount n : ℚ) := by
 have hm : (n : ℤ) ∈ divisorSupport N :=
   Finset.mem_image.mpr ⟨n, Finset.mem_Ioc.mpr ⟨hn, hN⟩, rfl⟩
 simp [divisorWeight, hm]
theorem sum_divisorWeight (N : ℕ) :
   (∑ z ∈ divisorSupport N, divisorWeight N z) =
     ∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ) := by
 rw [divisorSupport, Finset.sum_image]
 · apply Finset.sum_congr rfl
   intro n hn
   exact divisorWeight_nat (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2
 · intro a _ b _ hab
   exact Int.ofNat_injective hab
theorem sum_divisorWeight_le (N : ℕ) :
   (∑ z ∈ divisorSupport N, divisorWeight N z) ≤ (N : ℚ) * harmonic N := by
 rw [sum_divisorWeight]
 exact sum_divisorCount_le_harmonic N
end E

namespace E
theorem dyadic_cover_below {d L : ℕ} (hd : 0 < d) (hL : d < 2 ^ L) :
   ∃ i : ℕ, i ≤ L ∧ d ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * d := by
 let i := Nat.log 2 d + 1
 have hlog : Nat.log 2 d < L :=
   (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hd)).mpr hL
 have hlo : d < 2 ^ i :=
   (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hd)).mp (Nat.lt_succ_self _)
 have hbase : 2 ^ Nat.log 2 d ≤ d :=
   Nat.pow_le_of_le_log (Nat.ne_of_gt hd) le_rfl
 refine ⟨i, ?_, hlo.le, ?_⟩
 · dsimp [i]
   omega
 · calc
     2 ^ i = 2 * 2 ^ Nat.log 2 d := by simp [i, pow_succ, mul_comm]
     _ ≤ 2 * d := Nat.mul_le_mul_left 2 hbase
def backwardPrefix (f : ℤ → ℚ) (k : ℤ) (d : ℕ) : ℚ :=
 ∑ t ∈ Finset.range d, f (k - (t : ℤ) - 1)
theorem backwardPrefix_mono (f : ℤ → ℚ) (hf : ∀ z, 0 ≤ f z)
   (k : ℤ) {d D : ℕ} (h : d ≤ D) :
   backwardPrefix f k d ≤ backwardPrefix f k D := by
 apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
 intro t _ _
 exact hf _
theorem backwardPrefix_bound_of_dyadic (f : ℤ → ℚ) (hf : ∀ z, 0 ≤ f z)
   (k : ℤ) (L : ℕ) (B : ℚ) (hB : 0 ≤ B)
   (hgood : ∀ i : ℕ, i ≤ L → backwardPrefix f k (2 ^ i) ≤ (2 ^ i : ℕ) * B)
   {d : ℕ} (hd : 0 < d) (hlen : d < 2 ^ L) :
   backwardPrefix f k d ≤ 2 * (d : ℚ) * B := by
 obtain ⟨i, hi, hlow, hhigh⟩ := dyadic_cover_below hd hlen
 have hc : ((2 ^ i : ℕ) : ℚ) ≤ 2 * (d : ℚ) := by exact_mod_cast hhigh
 calc
   backwardPrefix f k d ≤ backwardPrefix f k (2 ^ i) :=
     backwardPrefix_mono f hf k hlow
   _ ≤ ((2 ^ i : ℕ) : ℚ) * B := hgood i hi
   _ ≤ 2 * (d : ℚ) * B := mul_le_mul_of_nonneg_right hc hB
end E

namespace E
def degreeInterval (Y : ℕ) : Finset ℤ :=
 (Finset.range (Y + 1)).image (fun n => ((Y + n : ℕ) : ℤ))
def dyadicShifts (i : ℕ) : Finset ℤ :=
 (Finset.range (2 ^ i)).image (fun n : ℕ => (n : ℤ) + 1)
theorem degreeInterval_card (Y : ℕ) : (degreeInterval Y).card = Y + 1 := by
 rw [degreeInterval, Finset.card_image_of_injective, Finset.card_range]
 intro a b hab
 exact Nat.add_left_cancel (Int.ofNat_injective hab)
theorem degreeInterval_nonempty (Y : ℕ) : (degreeInterval Y).Nonempty := by
 refine ⟨(Y : ℤ), Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩
 · exact Finset.mem_range.mpr (Nat.succ_pos Y)
 · simp
theorem dyadicShifts_card (i : ℕ) : (dyadicShifts i).card = 2 ^ i := by
 rw [dyadicShifts, Finset.card_image_of_injective, Finset.card_range]
 intro a b hab
 exact Int.ofNat_injective (add_right_cancel hab)
theorem dyadicShifts_nonempty (i : ℕ) : (dyadicShifts i).Nonempty := by
 apply Finset.card_pos.mp
 rw [dyadicShifts_card]
 exact pow_pos (by decide) i
theorem sum_dyadicShifts (f : ℤ → ℚ) (k : ℤ) (i : ℕ) :
   (∑ t ∈ dyadicShifts i, f (k - t)) = backwardPrefix f k (2 ^ i) := by
 rw [dyadicShifts, Finset.sum_image]
 · apply Finset.sum_congr rfl
   intro t _
   congr 1
   omega
 · intro a _ b _ hab
   exact Int.ofNat_injective (add_right_cancel hab)
theorem harmonic_nonneg (N : ℕ) : 0 ≤ harmonic N :=
 Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
theorem exists_good_dyadic_degree (Y L : ℕ) :
   ∃ k ∈ degreeInterval Y, ∀ i : ℕ, i ≤ L →
     backwardPrefix (divisorWeight (2 * Y)) k (2 ^ i) ≤
       (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) * ((2 ^ i : ℕ) : ℚ) := by
 let B : ℚ := 2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)
 have hB : 0 ≤ B :=
   mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _)) (harmonic_nonneg _)
 have hbudget :
     ((Finset.range (L + 1)).card : ℚ) *
       (∑ u ∈ divisorSupport (2 * Y), divisorWeight (2 * Y) u) ≤
       ((degreeInterval Y).card : ℚ) * B := by
   rw [Finset.card_range, degreeInterval_card]
   calc
     ((L + 1 : ℕ) : ℚ) *
         (∑ u ∈ divisorSupport (2 * Y), divisorWeight (2 * Y) u) ≤
         ((L + 1 : ℕ) : ℚ) * ((2 * Y : ℕ) : ℚ) * harmonic (2 * Y) := by
       simpa [mul_assoc] using mul_le_mul_of_nonneg_left
         (sum_divisorWeight_le (2 * Y)) (Nat.cast_nonneg (L + 1))
     _ = (Y : ℚ) * B := by dsimp [B]; push_cast; ring
     _ ≤ ((Y + 1 : ℕ) : ℚ) * B :=
       mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ Y) hB
 obtain ⟨k, hk, hgood⟩ := exists_simultaneous_backward_averages_support
   (Finset.range (L + 1)) (degreeInterval Y) (divisorSupport (2 * Y))
   dyadicShifts (divisorWeight (2 * Y)) (degreeInterval_nonempty Y)
   (fun i _ => dyadicShifts_nonempty i) (divisorWeight_zero (2 * Y))
   (divisorWeight_nonneg (2 * Y)) B hbudget
 refine ⟨k, hk, ?_⟩
 intro i hi
 have h := hgood i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
 simpa only [sum_dyadicShifts, dyadicShifts_card] using h
theorem exists_good_prefix_degree (Y L : ℕ) :
   ∃ k ∈ degreeInterval Y, ∀ d : ℕ, 0 < d → d < 2 ^ L →
     backwardPrefix (divisorWeight (2 * Y)) k d ≤
       4 * (d : ℚ) * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y) := by
 obtain ⟨k, hk, hgood⟩ := exists_good_dyadic_degree Y L
 refine ⟨k, hk, ?_⟩
 intro d hd hlen
 have hB : 0 ≤ (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) :=
   mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _)) (harmonic_nonneg _)
 have h := backwardPrefix_bound_of_dyadic (divisorWeight (2 * Y))
   (divisorWeight_nonneg (2 * Y)) k L
   (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) hB
   (fun i hi => by simpa only [mul_comm] using hgood i hi) hd hlen
 convert h using 1; ring
theorem exists_good_degree (Y : ℕ) (hY : 0 < Y) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ d : ℕ, 0 < d → d < k →
       (∑ t ∈ Finset.range d, (divisorCount (k - t - 1) : ℚ)) ≤
         4 * (d : ℚ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℚ) * harmonic (2 * Y) := by
 let L := Nat.log 2 (2 * Y) + 1
 have hlen : 2 * Y < 2 ^ L :=
   (Nat.log_lt_iff_lt_pow (by decide) (by omega : 2 * Y ≠ 0)).mp
     (Nat.lt_succ_self _)
 obtain ⟨k, hk, hgood⟩ := exists_good_prefix_degree Y L
 obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
 have hnY : n ≤ Y := by
   have := Finset.mem_range.mp hn
   omega
 refine ⟨Y + n, by omega, by omega, ?_⟩
 intro d hd hdk
 have hdlen : d < 2 ^ L := by omega
 have hraw := hgood d hd hdlen
 have heq :
     backwardPrefix (divisorWeight (2 * Y)) ((Y + n : ℕ) : ℤ) d =
       ∑ t ∈ Finset.range d, (divisorCount (Y + n - t - 1) : ℚ) := by
   apply Finset.sum_congr rfl
   intro t ht
   have htd : t < d := Finset.mem_range.mp ht
   have hpos : 0 < Y + n - t - 1 := by omega
   have hle : Y + n - t - 1 ≤ 2 * Y := by omega
   have hz :
       ((Y + n : ℕ) : ℤ) - (t : ℤ) - 1 =
         ((Y + n - t - 1 : ℕ) : ℤ) := by omega
   rw [hz]
   exact divisorWeight_nat hpos hle
 rw [heq] at hraw
 simpa [L, Nat.add_assoc] using hraw
end E

namespace E
theorem shiftedPrimes_card_le_divisorCount {h : ℕ} (hh : 0 < h) :
   (shiftedPrimes h).card ≤ divisorCount h := by
 classical
 have hinj : Set.InjOn (fun p : ℕ => p - 1) (↑(shiftedPrimes h) : Set ℕ) := by
   intro a ha b hb he
   have ha2 := (Finset.mem_filter.mp ha).2.1.two_le
   have hb2 := (Finset.mem_filter.mp hb).2.1.two_le
   dsimp only at he
   omega
 have hsub : (shiftedPrimes h).image (fun p => p - 1) ⊆ h.divisors := by
   intro d hd
   obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
   exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2.2, Nat.ne_of_gt hh⟩
 calc
   (shiftedPrimes h).card =
       ((shiftedPrimes h).image (fun p => p - 1)).card :=
     (Finset.card_image_of_injOn hinj).symm
   _ ≤ h.divisors.card := Finset.card_le_card hsub
   _ = divisorCount h := rfl
theorem shiftedPrimeProduct_le {h : ℕ} (hh : 0 < h) :
   shiftedPrimeProduct h ≤ (h + 1) ^ divisorCount h := by
 have hprod : shiftedPrimeProduct h ≤ (h + 1) ^ (shiftedPrimes h).card := by
   calc
     shiftedPrimeProduct h ≤ ∏ _p ∈ shiftedPrimes h, (h + 1) := by
       change (∏ p ∈ shiftedPrimes h, p) ≤ ∏ _p ∈ shiftedPrimes h, (h + 1)
       apply Finset.prod_le_prod
       intro p hp
       have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
       omega
     _ = (h + 1) ^ (shiftedPrimes h).card := by simp
 exact hprod.trans (Nat.pow_le_pow_right (by omega)
   (shiftedPrimes_card_le_divisorCount hh))
theorem reductionModulus_le_divisorEnvelope (k d : ℕ) (hd : d < k) :
   reductionModulus k d ≤
     (2 * k) ^ d * k ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
 have hpos :
     0 < ∏ i ∈ Finset.range d,
       2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) := by
   apply Finset.prod_pos
   intro i hi
   have hi' := Finset.mem_range.mp hi
   exact mul_pos (mul_pos (by decide) (shiftedPrimeProduct_pos _)) (by omega)
 calc
   reductionModulus k d ≤
       ∏ i ∈ Finset.range d,
         2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) :=
     Nat.le_of_dvd hpos (reductionModulus_dvd_shiftedPrimeBound k d hd)
   _ ≤ ∏ i ∈ Finset.range d, (2 * k) * k ^ divisorCount (k - (i + 1)) := by
     apply Finset.prod_le_prod
     intro i hi
     have hi' := Finset.mem_range.mp hi
     have hh : 0 < k - (i + 1) := by omega
     have hb : k - (i + 1) + 1 ≤ k := by omega
     have hD := (shiftedPrimeProduct_le hh).trans
       (Nat.pow_le_pow_left hb (divisorCount (k - (i + 1))))
     calc
       2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) =
           2 * (shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1))) := by ring
       _ ≤ 2 * (k ^ divisorCount (k - (i + 1)) * k) :=
         Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD (by omega))
       _ = (2 * k) * k ^ divisorCount (k - (i + 1)) := by ring
   _ = (2 * k) ^ d * k ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
     rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
     simp
theorem log_reductionModulus_le (k d : ℕ) (hd : d < k) :
   Real.log (reductionModulus k d : ℝ) ≤
     (d : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
       (∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) * Real.log (k : ℝ) := by
 have hk : 0 < k := by omega
 have hg : 0 < (reductionModulus k d : ℝ) := by
   exact_mod_cast reductionModulus_pos hd
 have hbase : ((2 * k : ℕ) : ℝ) ≠ 0 := by
   exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by decide) hk)
 have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
 have henv :
     (reductionModulus k d : ℝ) ≤
       ((2 * k : ℕ) : ℝ) ^ d *
         (k : ℝ) ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
   exact_mod_cast reductionModulus_le_divisorEnvelope k d hd
 have hlog := Real.log_le_log hg henv
 rw [Real.log_mul (pow_ne_zero _ hbase) (pow_ne_zero _ hk'),
   Real.log_pow, Real.log_pow] at hlog
 exact hlog
end E

namespace E
theorem exists_good_reduction_degree (Y : ℕ) (hY : 0 < Y) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ d : ℕ, 0 < d → d < k →
     Real.log (reductionModulus k d : ℝ) ≤
       (d : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
         (4 * (d : ℝ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
           (harmonic (2 * Y) : ℝ)) * Real.log (k : ℝ) := by
 obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_degree Y hY
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro d hd hdk
 have hsumQ :
     ((∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) : ℚ) ≤
       4 * (d : ℚ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℚ) * harmonic (2 * Y) := by
   simpa only [Nat.cast_sum, Nat.sub_sub] using hgood d hd hdk
 have hsumR :
     ((∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) : ℝ) ≤
       4 * (d : ℝ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
         (harmonic (2 * Y) : ℝ) := by exact_mod_cast hsumQ
 have hk : 0 < k := hY.trans_le hkY
 have hlogk : 0 ≤ Real.log (k : ℝ) :=
   Real.log_nonneg (by exact_mod_cast hk)
 exact (log_reductionModulus_le k d hdk).trans
   (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsumR hlogk))
end E

namespace E
theorem dvd_reductionModulus_self (q k : ℕ) : q ∣ reductionModulus k k := by
 rw [dvd_reductionModulus_iff]
 intro j hj
 rw [powerCoefficient_eq_zero hj]
 exact dvd_zero q
theorem exists_reduction_degree (q k : ℕ) : ∃ d : ℕ, q ∣ reductionModulus k d :=
 ⟨k, dvd_reductionModulus_self q k⟩
def minimalReductionDegree (q k : ℕ) : ℕ := Nat.find (exists_reduction_degree q k)
theorem minimalReductionDegree_spec (q k : ℕ) :
   q ∣ reductionModulus k (minimalReductionDegree q k) :=
 Nat.find_spec (exists_reduction_degree q k)
theorem minimalReductionDegree_le {q k d : ℕ} (hd : q ∣ reductionModulus k d) :
   minimalReductionDegree q k ≤ d := Nat.find_min' (exists_reduction_degree q k) hd
theorem minimalReductionDegree_le_self (q k : ℕ) : minimalReductionDegree q k ≤ k :=
 minimalReductionDegree_le (dvd_reductionModulus_self q k)
theorem minimalReductionDegree_le_iff (q k d : ℕ) :
   minimalReductionDegree q k ≤ d ↔ q ∣ reductionModulus k d := by
 constructor
 · intro h
   exact (minimalReductionDegree_spec q k).trans (reductionModulus_mono_dvd k h)
 · exact minimalReductionDegree_le
theorem minimalReductionDegree_pos {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
   0 < minimalReductionDegree q k := by
 by_contra h
 have hz : minimalReductionDegree q k = 0 := by omega
 have hd := minimalReductionDegree_spec q k
 rw [hz, reductionModulus_zero hk] at hd
 have := Nat.dvd_one.mp hd
 omega
theorem minimalReductionDegree_polynomial (q k : ℕ) :
   hasGlobalIntegerPolynomialReduction q k (minimalReductionDegree q k) :=
 (hasGlobalIntegerPolynomialReduction_iff_dvd q k _).mpr (minimalReductionDegree_spec q k)
theorem minimalReductionDegree_le_of_contraction {q k : ℕ} (hq : 1 < q) (hk : 0 < k)
   {a b : ℝ} (ha : a < 1)
   (hcontract : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
     ∃ e : ℕ, q ∣ reductionModulus k e ∧ (e : ℝ) ≤ a * (d : ℝ) + b) :
   (minimalReductionDegree q k : ℝ) ≤ b / (1 - a) := by
 obtain ⟨e, he, hbound⟩ := hcontract (minimalReductionDegree q k)
   (minimalReductionDegree_pos hq hk) (minimalReductionDegree_le_self q k)
   (minimalReductionDegree_spec q k)
 have hmin : (minimalReductionDegree q k : ℝ) ≤ (e : ℝ) := by
   exact_mod_cast minimalReductionDegree_le he
 apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
 nlinarith
theorem log_modulus_le_of_contraction {q k : ℕ} (hq : 1 < q) (hk : 0 < k)
   {a b L : ℝ} (ha : a < 1) (hL : 0 ≤ L) (hproper : b / (1 - a) < k)
   (hcontract : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
     ∃ e : ℕ, q ∣ reductionModulus k e ∧ (e : ℝ) ≤ a * (d : ℝ) + b)
   (henvelope : ∀ d : ℕ, 0 < d → d < k →
     Real.log (reductionModulus k d : ℝ) ≤ L * (d : ℝ)) :
   Real.log (q : ℝ) ≤ L * (b / (1 - a)) := by
 have hbound := minimalReductionDegree_le_of_contraction hq hk ha hcontract
 have hdlt : minimalReductionDegree q k < k := by
   exact_mod_cast hbound.trans_lt hproper
 have hdpos := minimalReductionDegree_pos hq hk
 have hqg : q ≤ reductionModulus k (minimalReductionDegree q k) :=
   Nat.le_of_dvd (reductionModulus_pos hdlt) (minimalReductionDegree_spec q k)
 calc
   Real.log (q : ℝ) ≤ Real.log (reductionModulus k (minimalReductionDegree q k) : ℝ) :=
     Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hqg)
   _ ≤ L * (minimalReductionDegree q k : ℝ) := henvelope _ hdpos hdlt
   _ ≤ L * (b / (1 - a)) := mul_le_mul_of_nonneg_left hbound hL
end E

namespace E
open Finset Polynomial
theorem conductor_divisibility_of_heights (S : Finset ℕ) (m : ℕ → ℕ)
   (q k N M : ℕ) (h1 : 1 ∈ S) (hmax : ∀ n ∈ S, n ≤ N)
   (hm : ∀ n ∈ S, m n ≤ k)
   (hglobal : ∀ n, (q : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
   (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ p : ℕ, p.Prime →
     ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
   (hbudget : conductorCoefficient N k * T ≤ M) :
   q ∣ reductionModulus k M := by
 have hTM : T ≤ (M : ℝ) := by
   have h := mul_le_mul_of_nonneg_right (conductorCoefficient_ge_one N k) hT
   have h' : T ≤ conductorCoefficient N k * T := by simpa only [one_mul] using h
   exact h'.trans hbudget
 have hrootM : m 1 ≤ M := by exact_mod_cast hroot.trans hTM
 apply (Nat.dvd_iff_prime_pow_dvd_dvd (reductionModulus k M) q).mpr
 intro p e hp hpeq
 have hpeqZ : ((p ^ e : ℕ) : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpeq
 have hpe : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n :=
   fun n => hpeqZ.trans (hglobal n)
 by_cases hpT : (p : ℝ) ≤ T
 · have he := primary_uniform_exponent_bound S m p e k N hp hmax hm hpe
     T hT hroot (hbound p hp)
   have hscaled := prime_scaled_exponent_bound p e hp
     (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5))
     (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1)) T
     (by positivity) (by positivity) hT hpT he
   have hpeM : p * e ≤ M := by
     have h : (p : ℝ) * e ≤ (M : ℝ) := hscaled.trans hbudget
     exact_mod_cast h
   exact (power_dvd_factorial_of_mul_le p e M hp.pos hpeM).trans
     (factorial_dvd_reductionModulus k M)
 · have hlarge := large_prime_power_reduction S m p e k hp h1 T
     (lt_of_not_ge hpT) (hbound p hp) hpe
   by_cases hm0 : m 1 = 0
   · rw [hlarge.1 hm0]
     exact one_dvd _
   · exact (hlarge.2 (Nat.pos_of_ne_zero hm0)).trans
       (reductionModulus_mono_dvd k ((Nat.sub_le (m 1) 1).trans hrootM))
theorem conductor_minimal_degree_bound (S : Finset ℕ) (m : ℕ → ℕ)
   (q k N M : ℕ) (h1 : 1 ∈ S) (hmax : ∀ n ∈ S, n ≤ N)
   (hm : ∀ n ∈ S, m n ≤ k)
   (hglobal : ∀ n, (q : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
   (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ p : ℕ, p.Prime →
     ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
   (hbudget : conductorCoefficient N k * T ≤ M) :
   minimalReductionDegree q k ≤ M :=
 minimalReductionDegree_le
   (conductor_divisibility_of_heights S m q k N M h1 hmax hm hglobal T hT hroot hbound hbudget)
theorem rational_error_conductor_divisibility (S : Finset ℕ) (m : ℕ → ℕ)
   (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X]) (q u k N M : ℕ)
   (hq : 0 < q) (hu : u.Coprime q)
   (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
   (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
   (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (h1 : 1 ∈ S) (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
   (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ p : ℕ, p.Prime →
     ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
   (hbudget : conductorCoefficient N k * T ≤ M) :
   q ∣ reductionModulus k M :=
 conductor_divisibility_of_heights S m q k N M h1 hmax hm
   (rational_error_annihilator_mod_power S m f g z P q u k hq hu hminimal hphase hscale hPmod)
   T hT hroot hbound hbudget
end E

namespace E
open Finset
noncomputable def energyHeightConstant (N : ℕ) (E : ℝ) : ℝ :=
 max 0 (Real.log E - Real.log (Real.pi / (64 * (N : ℝ))))
noncomputable def windowHeightBudget (N J q L : ℕ) (E : ℝ) : ℝ :=
 max 0 (max
   ((energyHeightConstant N E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N) / Real.log L)
   (((N : ℝ) * energyHeightConstant N E + 8 * (J : ℝ) * Real.log N) / Real.log L))
theorem windowHeightBudget_nonneg (N J q L : ℕ) (E : ℝ) :
   0 ≤ windowHeightBudget N J q L E := le_max_left _ _
theorem weighted_primePower_height_bound (N J L t m : ℕ) (ht : 0 < t) (htN : t ≤ N)
   (hL : (16 : ℝ) ≤ L) (E : ℝ)
   (hm : (m : ℝ) ≤
     (Real.log E + 8 * ((J : ℝ) / t) * Real.log N -
       Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :
   (t : ℝ) * m ≤
     ((N : ℝ) * energyHeightConstant N E + 8 * (J : ℝ) * Real.log N) / Real.log L := by
 have htR : (0 : ℝ) < t := by exact_mod_cast ht
 have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
 have htNR : (t : ℝ) ≤ N := by exact_mod_cast htN
 have hC : Real.log E - Real.log (Real.pi / (64 * (N : ℝ))) ≤ energyHeightConstant N E :=
   le_max_right _ _
 have hC0 : 0 ≤ energyHeightConstant N E := le_max_left _ _
 have hprod : (t : ℝ) * (Real.log E - Real.log (Real.pi / (64 * (N : ℝ)))) ≤
     (N : ℝ) * energyHeightConstant N E :=
   (mul_le_mul_of_nonneg_left hC htR.le).trans (mul_le_mul_of_nonneg_right htNR hC0)
 calc
   (t : ℝ) * m ≤ t * ((Real.log E + 8 * ((J : ℝ) / t) * Real.log N -
       Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :=
     mul_le_mul_of_nonneg_left hm htR.le
   _ = ((t : ℝ) * (Real.log E - Real.log (Real.pi / (64 * (N : ℝ)))) +
       8 * (J : ℝ) * Real.log N) / Real.log L := by
     field_simp [ne_of_gt htR, ne_of_gt hlog]
     ring
   _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hlog.le
theorem height_bounds_to_uniform (N J q L : ℕ) (m : ℕ → ℕ)
   (hL : (16 : ℝ) ≤ L) (E : ℝ)
   (hprime : ∀ p a : ℕ, p.Prime → p ^ (a + 1) ∈ Icc 1 N → 0 < m (p ^ (a + 1)) →
     (m (p ^ (a + 1)) : ℝ) ≤
       (Real.log E + 8 * ((J : ℝ) / (p ^ (a + 1) : ℕ)) * Real.log N -
         Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L)
   (hroot : 0 < m 1 → (m 1 : ℝ) ≤
     (Real.log E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N -
       Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :
   (m 1 : ℝ) ≤ windowHeightBudget N J q L E ∧
     ∀ p : ℕ, p.Prime → ∀ n ∈ primaryOrders (Icc 1 N) p, n ≠ 1 →
       (n : ℝ) * m n ≤ windowHeightBudget N J q L E := by
 have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
 have hC : Real.log E - Real.log (Real.pi / (64 * (N : ℝ))) ≤ energyHeightConstant N E :=
   le_max_right _ _
 constructor
 · by_cases hm : m 1 = 0
   · rw [hm, Nat.cast_zero]
     exact windowHeightBudget_nonneg _ _ _ _ _
   · calc
       (m 1 : ℝ) ≤ _ := hroot (Nat.pos_of_ne_zero hm)
       _ ≤ (energyHeightConstant N E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N) / Real.log L :=
         div_le_div_of_nonneg_right (by linarith) hlog.le
       _ ≤ windowHeightBudget N J q L E := (le_max_left _ _).trans (le_max_right _ _)
 · intro p hp n hn hn1
   by_cases hm : m n = 0
   · rw [hm, Nat.cast_zero, mul_zero]
     exact windowHeightBudget_nonneg _ _ _ _ _
   · obtain ⟨hnS, a, ha⟩ := (mem_primaryOrders (Icc 1 N) p n).mp hn
     cases a with
     | zero => simp only [pow_zero] at ha; exact False.elim (hn1 ha)
     | succ a =>
       rw [ha]
       have ht : p ^ (a + 1) ∈ Icc 1 N := by simpa only [ha] using hnS
       have hmt : 0 < m (p ^ (a + 1)) := by simpa only [ha] using Nat.pos_of_ne_zero hm
       exact (weighted_primePower_height_bound N J L (p ^ (a + 1)) (m (p ^ (a + 1)))
         (pow_pos hp.pos _) (mem_Icc.mp ht).2 hL E (hprime p a hp ht hmt)).trans
         ((le_max_right _ _).trans (le_max_right _ _))
theorem flat_multiplicity_le_power_degree {N : ℕ} {w : ℕ → ℕ}
   (hw : AntitoneOn w (Set.Iio N)) (k : ℕ) (hk : 0 < k)
   (hMass : weightMass N w ≤ k + 1) (m : ℕ → ℕ)
   (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) (hroot : m 1 ≤ k) :
   ∀ n ∈ Icc 1 N, m n ≤ k := by
 intro n hn
 by_cases hn1 : n = 1
 · simpa only [hn1] using hroot
 · have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
   have hslots := rootSlots_mul_le_mass hw n
   have hbound := hm n hn
   nlinarith
end E

namespace E
open Finset Polynomial
theorem rational_phase_window_reduction
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hN : 1 ≤ N) (hMass : weightMass N w ≤ N)
   (k : ℕ) (hk : 0 < k) (hMassK : weightMass N w ≤ k + 1)
   (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0)
   (q u : ℕ) (hq : 0 < q) (hu : u.Coprime q)
   (hInt : integerValuedPolynomial (C (q : ℚ) * P))
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (a L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ)
   (hE : (∑ j ∈ range L,
     ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E)
   (M : ℕ)
   (hsmall : windowHeightBudget N (weightMass N w) q L E ≤ k)
   (hbudget : conductorCoefficient N k * windowHeightBudget N (weightMass N w) q L E ≤ M) :
   q ∣ reductionModulus k M ∧ minimalReductionDegree q k ≤ M ∧
     hasGlobalIntegerPolynomialReduction q k M := by
 let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
 have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by
   intro j
   simp only [f, sub_add_cancel]
 obtain ⟨m, hm, hmin, hprime, hroot⟩ := exists_rational_phase_height_bounds
   hw hMass g P hdeg hg q hq hInt a L hL hlarge E hE
 have hheight := height_bounds_to_uniform N (weightMass N w) q L m hL E hprime hroot
 have hrootk : m 1 ≤ k := by exact_mod_cast hheight.1.trans hsmall
 have hmk := flat_multiplicity_le_power_degree hw k hk hMassK m hm hrootk
 obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
 have hdiv : q ∣ reductionModulus k M :=
   rational_error_conductor_divisibility (Icc 1 N) m f g z P q u k N M hq hu hmin
     hphase hz hPmod (mem_Icc.mpr ⟨le_rfl, hN⟩)
     (fun n hn => (mem_Icc.mp hn).2) hmk
     (windowHeightBudget N (weightMass N w) q L E)
     (windowHeightBudget_nonneg _ _ _ _ _) hheight.1 hheight.2 hbudget
 exact ⟨hdiv, minimalReductionDegree_le hdiv,
   (hasGlobalIntegerPolynomialReduction_iff_dvd q k M).mpr hdiv⟩
end E

namespace E
open Finset Polynomial
theorem exists_rational_reduction_phase (q u k d : ℕ) (hq : 0 < q)
   (hred : q ∣ reductionModulus k d) :
   ∃ P : ℚ[X], P.natDegree ≤ d ∧ integerValuedPolynomial (C (q : ℚ) * P) ∧
     ∀ n : ℤ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
       (q : ℤ) ∣ A - (u : ℤ) * n ^ k := by
 obtain ⟨R, hdegree, hInt, hmod⟩ :=
   (hasGlobalIntegerPolynomialReduction_iff_dvd q k d).mpr hred
 let P : ℚ[X] := C ((u : ℚ) / q) * R
 have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
 have hpoly : C (q : ℚ) * P = C (u : ℚ) * R := by
   dsimp only [P]
   rw [← mul_assoc, ← C_mul]
   congr 2
   field_simp
 have heval (n : ℤ) : (q : ℚ) * P.eval (n : ℚ) = (u : ℚ) * R.eval (n : ℚ) := by
   have h := congrArg (fun A : ℚ[X] => A.eval (n : ℚ)) hpoly
   simpa only [eval_mul, eval_C] using h
 refine ⟨P, ?_, ?_, ?_⟩
 · exact (natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hdegree))
 · rw [hpoly]
   intro n
   obtain ⟨z, hz⟩ := hInt n
   refine ⟨(u : ℤ) * z, ?_⟩
   simp only [eval_mul, eval_C, hz, Int.cast_mul, Int.cast_natCast]
 · intro n
   obtain ⟨z, hz, hdiv⟩ := hmod n
   refine ⟨(u : ℤ) * z, ?_, ?_⟩
   · simpa only [hz, Int.cast_mul, Int.cast_natCast] using heval n
   · have h := dvd_neg.mpr (dvd_mul_of_dvd_right hdiv (u : ℤ))
     convert h using 1
     ring
theorem rational_phase_int_shift (P : ℚ[X]) (q u k n : ℕ) (hq : 0 < q)
   (hmod : ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
   ∃ z : ℤ, P.eval (n : ℚ) = (u : ℚ) / q * (n : ℚ) ^ k + (z : ℚ) := by
 obtain ⟨A, hA, z, hz⟩ := hmod
 have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
 have hzQ : (A : ℚ) - (u : ℚ) * (n : ℚ) ^ k = (q : ℚ) * z := by exact_mod_cast hz
 refine ⟨z, ?_⟩
 apply (mul_left_cancel₀ hqQ)
 rw [hA]
 field_simp
 nlinarith
theorem sin_pi_sq_int_shift (x : ℝ) (z : ℤ) :
   Real.sin (Real.pi * (x + z)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
 rw [show Real.pi * (x + z) = Real.pi * x + (z : ℝ) * Real.pi by ring,
   Real.sin_add_int_mul_pi, mul_pow]
 have hsign : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
   change (((-1 : ℝ) ^ z) ^ (2 : ℤ)) = 1
   rw [← zpow_mul, Int.mul_comm z 2, zpow_mul]
   norm_num
 rw [hsign, one_mul]
theorem rational_phase_sineEnergy_eq_center (P : ℚ[X]) (q u k X : ℕ) (hq : 0 < q)
   (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
   sineEnergy (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ)) X = centerEnergy k u q X := by
 unfold sineEnergy centerEnergy
 apply sum_congr rfl
 intro n _
 obtain ⟨z, hz⟩ := rational_phase_int_shift P q u k n hq (hmod n)
 have hzR : ((P.eval (n : ℚ) : ℚ) : ℝ) = (u : ℝ) / q * (n : ℝ) ^ k + (z : ℝ) := by
   simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
     Rat.cast_natCast, Rat.cast_intCast] using congrArg (fun x : ℚ => (x : ℝ)) hz
 change Real.sin (Real.pi * ((P.eval (n : ℚ) : ℚ) : ℝ)) ^ 2 = _
 rw [hzR, sin_pi_sq_int_shift]
 unfold centerTerm
 congr 2
 ring
end E

namespace E
open Finset Polynomial
theorem real_cast_flat_polynomial_annihilation (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
   (hdeg : P.natDegree < weightMass N w) :
   shiftAction ((flatPolynomial N w).map (Int.castRingHom ℝ))
     (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ)) = 0 := by
 let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
 have hmap : ((flatPolynomial N w).map (Int.castRingHom ℚ)).map φ =
     (flatPolynomial N w).map (Int.castRingHom ℝ) := by
   rw [Polynomial.map_map]
   congr 1
 have hrec := flatPolynomial_annihilates N w P hdeg
 funext n
 change shiftAction ((flatPolynomial N w).map (Int.castRingHom ℝ))
   (fun j : ℕ => φ (P.eval (j : ℚ))) n = 0
 rw [← hmap, shiftAction_map, congrFun hrec n]
 exact map_zero φ
theorem exists_reduced_phase_recurrence (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
   (hdeg : P.natDegree < weightMass N w) (q u k X : ℕ) (hq : 0 < q)
   (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (hX : (flatPolynomial N w).natDegree ≤ X) :
   ∃ a L : ℕ, ∃ g : ℕ → ℤ,
     a + L ≤ X - (flatPolynomial N w).natDegree ∧
     ((X - (flatPolynomial N w).natDegree : ℕ) : ℝ) /
         (coefficientL1 (flatPolynomial N w) ^ 2 * centerEnergy k u q X / 4 + 1) - 1 ≤ (L : ℝ) ∧
     shiftAction (flatPolynomial N w) g = 0 ∧
     (∀ j < (flatPolynomial N w).natDegree + L,
       g (a + j) = round ((P.eval ((a + j : ℕ) : ℚ) : ℚ) : ℝ)) ∧
     (∑ j ∈ range ((flatPolynomial N w).natDegree + L),
       ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2)
       ≤ centerEnergy k u q X / 4 := by
 have hlead : (flatPolynomial N w).leadingCoeff ^ 2 = 1 := by
   rw [flatPolynomial_leadingCoeff, ← pow_mul, Nat.mul_comm (weightMass N w) 2, pow_mul]
   norm_num
 have hann := real_cast_flat_polynomial_annihilation N w P hdeg
 obtain ⟨a, L, g, ha, hL, hg, hmatch, henergy⟩ := exists_rounded_recurrence
   (flatPolynomial N w) (flatPolynomial_coeff_zero N w) hlead
   (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ))
   (X - (flatPolynomial N w).natDegree) X (by omega)
   (fun n _ => congrFun hann n)
 rw [rational_phase_sineEnergy_eq_center P q u k X hq hmod] at hL henergy
 refine ⟨a, L, g, ha, hL, hg, hmatch, ?_⟩
 convert henergy using 1
 apply sum_congr rfl
 intro j _
 rw [Complex.norm_ratCast, sq_abs, Rat.cast_sub, Rat.cast_intCast]
end E

namespace E
theorem windowHeightBudget_antitone_length (N J q W L : ℕ) (hN : 1 ≤ N)
   (hq : 0 < q) (hW : (16 : ℝ) ≤ W) (hWL : W ≤ L) (E : ℝ) :
   windowHeightBudget N J q L E ≤ windowHeightBudget N J q W E := by
 have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
 have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
 have hC : 0 ≤ energyHeightConstant N E := le_max_left _ _
 have hlogW : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
 have hlogWL : Real.log (W : ℝ) ≤ Real.log (L : ℝ) :=
   Real.log_le_log (by linarith) (by exact_mod_cast hWL)
 unfold windowHeightBudget
 apply max_le_max le_rfl
 apply max_le_max
 · exact div_le_div_of_nonneg_left (by positivity) hlogW hlogWL
 · exact div_le_div_of_nonneg_left (by positivity) hlogW hlogWL
theorem windowHeightBudget_le_explicit (N J q L : ℕ) (hN : 1 ≤ N)
   (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (E : ℝ) :
   windowHeightBudget N J q L E ≤
     (2 * Real.log q + (N : ℝ) * energyHeightConstant N E +
       8 * (J : ℝ) * Real.log N) / Real.log L := by
 have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
 have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
 have hC : 0 ≤ energyHeightConstant N E := le_max_left _ _
 have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
 have hNC : energyHeightConstant N E ≤ (N : ℝ) * energyHeightConstant N E := by
   nlinarith
 have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
 have hterm : 0 ≤ (J : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) hlogN
 unfold windowHeightBudget
 apply max_le
 · apply div_nonneg
   · positivity
   · exact hlogL.le
 · apply max_le
   · exact div_le_div_of_nonneg_right (by linarith) hlogL.le
   · exact div_le_div_of_nonneg_right (by linarith) hlogL.le
theorem windowHeightBudget_le_log_envelope (N J q L : ℕ) (hN : 1 ≤ N)
   (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (hJN : J ≤ N) (E R K : ℝ)
   (hC : energyHeightConstant N E ≤ R) (hK : Real.log (N : ℝ) ≤ K) :
   windowHeightBudget N J q L E ≤
     (2 * Real.log q + (N : ℝ) * (R + 8 * K)) / Real.log L := by
 have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
 have hC0 : 0 ≤ energyHeightConstant N E := le_max_left _ _
 have hK0 : 0 ≤ K := hlogN.trans hK
 have hJN' : (J : ℝ) ≤ N := by exact_mod_cast hJN
 have hprod : (J : ℝ) * Real.log N ≤ (N : ℝ) * K :=
   mul_le_mul hJN' hK hlogN (Nat.cast_nonneg _)
 have hNC : (N : ℝ) * energyHeightConstant N E ≤ (N : ℝ) * R :=
   mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
 refine (windowHeightBudget_le_explicit N J q L hN hq hL E).trans ?_
 apply div_le_div_of_nonneg_right
 · nlinarith
 · exact (Real.log_pos (by linarith : (1 : ℝ) < L)).le
theorem windowHeightBudget_le_linear_degree (d J q L : ℕ) (hd : 0 < d)
   (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (hJ : J ≤ d + 1) (E R K H : ℝ)
   (hC : energyHeightConstant (d + 1) E ≤ R)
   (hK : Real.log ((d + 1 : ℕ) : ℝ) ≤ K)
   (hlogq : Real.log (q : ℝ) ≤ H * d) :
   windowHeightBudget (d + 1) J q L E ≤
     ((2 * H + 2 * R + 16 * K) / Real.log L) * d := by
 have hC0 : 0 ≤ energyHeightConstant (d + 1) E := le_max_left _ _
 have hR0 : 0 ≤ R := hC0.trans hC
 have hK0 : 0 ≤ K := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega))).trans hK
 have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
 have hprod : ((d + 1 : ℕ) : ℝ) * (R + 8 * K) ≤ (2 * d : ℝ) * (R + 8 * K) := by
   push_cast
   nlinarith
 refine (windowHeightBudget_le_log_envelope (d + 1) J q L (by omega) hq hL hJ E R K hC hK).trans ?_
 calc
   _ ≤ ((2 * H + 2 * R + 16 * K) * d) / Real.log L := by
     apply div_le_div_of_nonneg_right
     · nlinarith
     · exact (Real.log_pos (by linarith : (1 : ℝ) < L)).le
   _ = _ := by ring
end E

namespace E
open Finset Polynomial
theorem exists_reduced_phase_long_window (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
   (hdeg : P.natDegree < weightMass N w) (q u k X W : ℕ) (hq : 0 < q)
   (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (B E : ℝ) (hB : coefficientL1 (flatPolynomial N w) ≤ B)
   (hcenter : centerEnergy k u q X ≤ E)
   (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
     (N : ℝ) * weightMass N w ≤ X) :
   ∃ a L : ℕ, ∃ g : ℕ → ℤ, W ≤ L ∧ a + L ≤ X ∧
     shiftAction (flatPolynomial N w) g = 0 ∧
     (∑ j ∈ range L,
       ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E / 4 := by
 let D := (flatPolynomial N w).natDegree
 let b := coefficientL1 (flatPolynomial N w)
 let F := centerEnergy k u q X
 have hb : 0 ≤ b := coefficientL1_nonneg _
 have hB0 : 0 ≤ B := hb.trans hB
 have hF : 0 ≤ F := sum_nonneg (fun n _ => centerTerm_nonneg k u q n)
 have hE : 0 ≤ E := hF.trans hcenter
 have hD : (D : ℝ) ≤ (N : ℝ) * weightMass N w := by
   exact_mod_cast flatPolynomial_natDegree_le N w
 have hsize0 : (N : ℝ) * weightMass N w ≤ X := by
   have hpos : 0 ≤ ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) := by positivity
   linarith
 have hDX : D ≤ X := by exact_mod_cast hD.trans hsize0
 have hprod : b ^ 2 * F ≤ B ^ 2 * E :=
   mul_le_mul (by nlinarith) hcenter hF (sq_nonneg B)
 have hden : b ^ 2 * F / 4 + 1 ≤ B ^ 2 * E / 4 + 1 := by linarith
 have hdenpos : 0 < b ^ 2 * F / 4 + 1 := by positivity
 have hscaled := mul_le_mul_of_nonneg_left hden (show 0 ≤ (W : ℝ) + 1 by positivity)
 have hremain : ((W : ℝ) + 1) * (b ^ 2 * F / 4 + 1) ≤ ((X - D : ℕ) : ℝ) := by
   rw [Nat.cast_sub hDX]
   nlinarith
 have hfrac : (W : ℝ) + 1 ≤ ((X - D : ℕ) : ℝ) / (b ^ 2 * F / 4 + 1) :=
   (le_div_iff₀ hdenpos).mpr hremain
 obtain ⟨a, L, g, ha, hL, hg, _hmatch, henergy⟩ :=
   exists_reduced_phase_recurrence N w P hdeg q u k X hq hmod hDX
 have hWL : W ≤ L := by
   have hLR : (W : ℝ) ≤ L := by dsimp only [D, b, F] at hfrac; linarith
   exact_mod_cast hLR
 refine ⟨a, D + L, g, hWL.trans (Nat.le_add_left L D), ?_, hg, ?_⟩
 · change a + L ≤ X - D at ha
   omega
 · exact henergy.trans (by linarith)
end E

namespace E
open Finset Polynomial
theorem exact_reduction_step (q u k d X W M : ℕ)
   (hq : 0 < q) (hu : u.Coprime q) (hk : 0 < k) (hdk : d ≤ k)
   (hred : q ∣ reductionModulus k d)
   (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
   (hmass : weightMass (d + 1) w = d + 1)
   (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
   (hcenter : centerEnergy k u q X ≤ E)
   (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
   (hW : (16 : ℝ) ≤ W)
   (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ k)
   (hbudget : conductorCoefficient (d + 1) k *
     windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ M) :
   q ∣ reductionModulus k M := by
 obtain ⟨P, hdegree, hInt, hmod⟩ := exists_rational_reduction_phase q u k d hq hred
 have hdeg : P.natDegree < weightMass (d + 1) w := by omega
 have hmodNat : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k := by
   intro n
   simpa only [Int.cast_natCast] using hmod (n : ℤ)
 have hsize' : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
     ((d + 1 : ℕ) : ℝ) * weightMass (d + 1) w ≤ X := by
   rw [hmass]
   simpa only [pow_two] using hsize
 obtain ⟨a, L, g, hWL, _ha, hg, henergy⟩ := exists_reduced_phase_long_window
   (d + 1) w P hdeg q u k X W hq hmodNat B E hB hcenter hsize'
 have hLR : (W : ℝ) ≤ L := by exact_mod_cast hWL
 have hL : (16 : ℝ) ≤ L := hW.trans hLR
 have hlargeL : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
   hlarge.trans (mul_le_mul_of_nonneg_left hLR Real.pi_pos.le)
 have hT := windowHeightBudget_antitone_length (d + 1) (d + 1) q W L (by omega) hq hW hWL (E / 4)
 have hC : 0 ≤ conductorCoefficient (d + 1) k :=
   le_trans (by norm_num) (conductorCoefficient_ge_one _ _)
 have hsmallL : windowHeightBudget (d + 1) (weightMass (d + 1) w) q L (E / 4) ≤ k := by
   rw [hmass]
   exact hT.trans hsmall
 have hbudgetL : conductorCoefficient (d + 1) k *
     windowHeightBudget (d + 1) (weightMass (d + 1) w) q L (E / 4) ≤ M := by
   rw [hmass]
   exact (mul_le_mul_of_nonneg_left hT hC).trans hbudget
 exact (rational_phase_window_reduction hw (by omega) hmass.le k hk (by omega)
   g P hdeg hg q u hq hu hInt hmodNat a L hL hlargeL (E / 4) henergy M hsmallL hbudgetL).1
theorem exists_exact_reduction_step (q u k d X W : ℕ)
   (hq : 0 < q) (hu : u.Coprime q) (hk : 0 < k) (hdk : d ≤ k)
   (hred : q ∣ reductionModulus k d)
   (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
   (hmass : weightMass (d + 1) w = d + 1)
   (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
   (hcenter : centerEnergy k u q X ≤ E)
   (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
   (hW : (16 : ℝ) ≤ W)
   (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ k) :
   ∃ M : ℕ, q ∣ reductionModulus k M ∧ (M : ℝ) <
     conductorCoefficient (d + 1) k * windowHeightBudget (d + 1) (d + 1) q W (E / 4) + 1 := by
 let R := conductorCoefficient (d + 1) k * windowHeightBudget (d + 1) (d + 1) q W (E / 4)
 have hR : 0 ≤ R := mul_nonneg
   (le_trans (by norm_num) (conductorCoefficient_ge_one _ _)) (windowHeightBudget_nonneg _ _ _ _ _)
 refine ⟨Nat.ceil R, ?_, Nat.ceil_lt_add_one hR⟩
 exact exact_reduction_step q u k d X W (Nat.ceil R) hq hu hk hdk hred w hw hmass
   B E hB hcenter hsize hW hlarge hsmall (Nat.le_ceil R)
end E

namespace E
open Finset Polynomial
theorem power_modulus_one_of_small_heights (S : Finset ℕ) (m : ℕ → ℕ)
   (q k : ℕ) (h1 : 1 ∈ S)
   (hglobal : ∀ n, (q : ℤ) ∣
     shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
   (T : ℝ) (hT : T < 1) (hroot : (m 1 : ℝ) ≤ T)
   (hbound : ∀ p : ℕ, p.Prime →
     ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) : q = 1 := by
 have hm0 : m 1 = 0 := by
   by_contra hm
   have hpos : (1 : ℝ) ≤ m 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
   linarith
 apply Nat.dvd_one.mp
 apply (Nat.dvd_iff_prime_pow_dvd_dvd 1 q).mpr
 intro p e hp hpeq
 have hdiv : ((p ^ e : ℕ) : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpeq
 have hpT : T < (p : ℝ) := hT.trans (by exact_mod_cast hp.one_lt)
 have h := (large_prime_power_reduction S m p e k hp h1 T hpT (hbound p hp)
   (fun n => hdiv.trans (hglobal n))).1 hm0
 rw [h]
theorem rational_phase_window_modulus_one
   {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
   (hN : 1 ≤ N) (hMass : weightMass N w ≤ N)
   (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
   (hg : shiftAction (flatPolynomial N w) g = 0)
   (q u k : ℕ) (hq : 0 < q) (hu : u.Coprime q)
   (hInt : integerValuedPolynomial (C (q : ℚ) * P))
   (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
   (a L : ℕ) (hL : (16 : ℝ) ≤ L)
   (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ)
   (hE : (∑ j ∈ range L,
     ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E)
   (hsmall : windowHeightBudget N (weightMass N w) q L E < 1) : q = 1 := by
 let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
 have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by
   intro j
   simp only [f, sub_add_cancel]
 obtain ⟨m, _hm, hmin, hprime, hroot⟩ := exists_rational_phase_height_bounds
   hw hMass g P hdeg hg q hq hInt a L hL hlarge E hE
 have hheight := height_bounds_to_uniform N (weightMass N w) q L m hL E hprime hroot
 obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
 exact power_modulus_one_of_small_heights (Icc 1 N) m q k (mem_Icc.mpr ⟨le_rfl, hN⟩)
   (rational_error_annihilator_mod_power (Icc 1 N) m f g z P q u k hq hu hmin hphase hz hPmod)
   (windowHeightBudget N (weightMass N w) q L E) hsmall hheight.1 hheight.2
theorem exact_reduction_step_modulus_one (q u k d X W : ℕ)
   (hq : 0 < q) (hu : u.Coprime q) (hred : q ∣ reductionModulus k d)
   (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
   (hmass : weightMass (d + 1) w = d + 1)
   (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
   (hcenter : centerEnergy k u q X ≤ E)
   (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
   (hW : (16 : ℝ) ≤ W)
   (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) < 1) : q = 1 := by
 obtain ⟨P, hdegree, hInt, hmod⟩ := exists_rational_reduction_phase q u k d hq hred
 have hdeg : P.natDegree < weightMass (d + 1) w := by omega
 have hmodNat : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
     (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k := by
   intro n
   simpa only [Int.cast_natCast] using hmod (n : ℤ)
 have hsize' : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
     ((d + 1 : ℕ) : ℝ) * weightMass (d + 1) w ≤ X := by
   rw [hmass]
   simpa only [pow_two] using hsize
 obtain ⟨a, L, g, hWL, _ha, hg, henergy⟩ := exists_reduced_phase_long_window
   (d + 1) w P hdeg q u k X W hq hmodNat B E hB hcenter hsize'
 have hLR : (W : ℝ) ≤ L := by exact_mod_cast hWL
 have hL : (16 : ℝ) ≤ L := hW.trans hLR
 have hlargeL : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
   hlarge.trans (mul_le_mul_of_nonneg_left hLR Real.pi_pos.le)
 have hT := windowHeightBudget_antitone_length (d + 1) (d + 1) q W L (by omega) hq hW hWL (E / 4)
 apply rational_phase_window_modulus_one hw (by omega) hmass.le g P hdeg hg q u k hq hu
   hInt hmodNat a L hL hlargeL (E / 4) henergy
 rw [hmass]
 exact hT.trans_lt hsmall
end E

namespace E
theorem energyHeightConstant_mono (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (E : ℝ) :
   energyHeightConstant N E ≤ energyHeightConstant M E := by
 have hNR : (0 : ℝ) < N := by exact_mod_cast hN
 have hMR : (0 : ℝ) < M := hNR.trans_le (by exact_mod_cast hNM)
 have hfrac : Real.pi / (64 * (M : ℝ)) ≤ Real.pi / (64 * (N : ℝ)) :=
   div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
     (mul_le_mul_of_nonneg_left (by exact_mod_cast hNM) (by norm_num))
 have hlog := Real.log_le_log (by positivity : 0 < Real.pi / (64 * (M : ℝ))) hfrac
 unfold energyHeightConstant
 exact max_le_max le_rfl (by linarith)
theorem conductorCoefficient_mono (N M k : ℕ) (hNM : N ≤ M) :
   conductorCoefficient N k ≤ conductorCoefficient M k := by
 have hlog : (Nat.log 2 N : ℝ) ≤ Nat.log 2 M := by exact_mod_cast Nat.log_mono_right hNM
 unfold conductorCoefficient
 gcongr
theorem log_bound_for_all_reductions (q k : ℕ) (hq : 0 < q) (H : ℝ)
   (hinitial : Real.log (q : ℝ) ≤ H * k)
   (hproper : ∀ d : ℕ, 0 < d → d < k → Real.log (reductionModulus k d : ℝ) ≤ H * d) :
   ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d → Real.log (q : ℝ) ≤ H * d := by
 intro d hd hdk hred
 by_cases h : d = k
 · simpa only [h] using hinitial
 · have hdlt : d < k := lt_of_le_of_ne hdk h
   have hqg : q ≤ reductionModulus k d := Nat.le_of_dvd (reductionModulus_pos hdlt) hred
   exact (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqg)).trans (hproper d hd hdlt)
end E

namespace E
theorem centerEnergy_gt_of_flat_family (q u k X W : ℕ)
   (hq : 1 < q) (hu : u.Coprime q) (hk : 0 < k) (B E H : ℝ) (hH : 0 ≤ H)
   (hflat : ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
     AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
       coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
   (hlog : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
     Real.log (q : ℝ) ≤ H * d)
   (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2 ≤ X)
   (hW : (16 : ℝ) ≤ W)
   (hlarge : 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hcontract : conductorCoefficient (k + 1) k *
     ((2 * H + 2 * energyHeightConstant (k + 1) (E / 4) +
       16 * Real.log ((k + 1 : ℕ) : ℝ)) / Real.log W) ≤ 1 / 4) :
   E < centerEnergy k u q X := by
 by_contra hnot
 have hcenter : centerEnergy k u q X ≤ E := le_of_not_gt hnot
 let d := minimalReductionDegree q k
 have hd : 0 < d := minimalReductionDegree_pos hq hk
 have hdk : d ≤ k := minimalReductionDegree_le_self q k
 have hred : q ∣ reductionModulus k d := minimalReductionDegree_spec q k
 have hq0 : 0 < q := by omega
 obtain ⟨w, hw, hmass, hB⟩ := hflat d hd hdk
 let R := energyHeightConstant (k + 1) (E / 4)
 let K := Real.log ((k + 1 : ℕ) : ℝ)
 let C := conductorCoefficient (k + 1) k
 let a := (2 * H + 2 * R + 16 * K) / Real.log W
 let T := windowHeightBudget (d + 1) (d + 1) q W (E / 4)
 have hR : 0 ≤ R := le_max_left _ _
 have hK : 0 ≤ K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
 have hlogW : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
 have ha : 0 ≤ a := by dsimp only [a]; positivity
 have hC : 1 ≤ C := conductorCoefficient_ge_one _ _
 have hCa : C * a ≤ 1 / 4 := hcontract
 have hCN : conductorCoefficient (d + 1) k ≤ C :=
   conductorCoefficient_mono _ _ _ (Nat.succ_le_succ hdk)
 have hT : T ≤ a * d := by
   apply windowHeightBudget_le_linear_degree d (d + 1) q W hd hq0 hW le_rfl
   · exact energyHeightConstant_mono _ _ (by omega) (Nat.succ_le_succ hdk) (E / 4)
   · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hdk)
   · exact hlog d hd hdk hred
 have hT0 : 0 ≤ T := windowHeightBudget_nonneg _ _ _ _ _
 have hbudget : conductorCoefficient (d + 1) k * T ≤ (d : ℝ) / 4 := by
   calc
     _ ≤ C * (a * d) := mul_le_mul hCN hT hT0 (le_trans (by norm_num) hC)
     _ = (C * a) * d := by ring
     _ ≤ (1 / 4 : ℝ) * d := mul_le_mul_of_nonneg_right hCa (Nat.cast_nonneg _)
     _ = _ := by ring
 have hTfactor : T ≤ conductorCoefficient (d + 1) k * T := by
   simpa only [one_mul] using mul_le_mul_of_nonneg_right (conductorCoefficient_ge_one (d + 1) k) hT0
 have hTquarter : T ≤ (d : ℝ) / 4 := hTfactor.trans hbudget
 have hsmall : T ≤ k := by
   have hdkR : (d : ℝ) ≤ k := by exact_mod_cast hdk
   linarith
 have hsizeD : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X := by
   have hquad : (((d + 1 : ℕ) : ℝ) ^ 2) ≤ (((k + 1 : ℕ) : ℝ) ^ 2) := by
     gcongr
   linarith
 have hlargeD : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W := by
   refine le_trans ?_ hlarge
   gcongr
 obtain ⟨M, hM, hMbound⟩ := exists_exact_reduction_step q u k d X W hq0 hu hk hdk hred
   w hw hmass B E hB hcenter hsizeD hW hlargeD hsmall
 have hdM : (d : ℝ) ≤ M := by exact_mod_cast minimalReductionDegree_le hM
 have hdsmall : (d : ℝ) < 2 := by
   change (M : ℝ) < conductorCoefficient (d + 1) k * T + 1 at hMbound
   linarith
 have hd1 : d = 1 := by
   have : d < 2 := by exact_mod_cast hdsmall
   omega
 have hTone : T < 1 := by rw [hd1] at hTquarter; norm_num at hTquarter; linarith
 have hqone := exact_reduction_step_modulus_one q u k d X W hq0 hu hred w hw hmass
   B E hB hcenter hsizeD hW hlargeD hTone
 omega
end E

namespace E
theorem factorial_conductor_log_bound (q k : ℕ) (hq : 0 < q) (hk : 0 < k)
   (hdiv : q ∣ k.factorial * (k + 1).factorial) :
   Real.log (q : ℝ) ≤ 3 * (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
 have hfirst : k.factorial ≤ (k + 1) ^ k :=
   k.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
 have hprod : k.factorial * (k + 1).factorial ≤ (k + 1) ^ (k + (k + 1)) := by
   rw [pow_add]
   exact Nat.mul_le_mul hfirst (k + 1).factorial_le_pow
 have hpow : (k + 1) ^ (k + (k + 1)) ≤ (k + 1) ^ (3 * k) :=
   Nat.pow_le_pow_right (by omega) (by omega)
 have hqpow : q ≤ (k + 1) ^ (3 * k) :=
   (Nat.le_of_dvd (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hdiv).trans (hprod.trans hpow)
 have hlog := Real.log_le_log (by exact_mod_cast hq) (show (q : ℝ) ≤ ((k + 1) ^ (3 * k) : ℕ) by exact_mod_cast hqpow)
 simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hlog
noncomputable def goodConductorEnvelope (Y k : ℕ) : ℝ :=
 Real.log ((2 * k : ℕ) : ℝ) +
   4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) * (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) +
   3 * Real.log ((k + 1 : ℕ) : ℝ)
theorem goodConductorEnvelope_nonneg (Y k : ℕ) (hk : 0 < k) :
   0 ≤ goodConductorEnvelope Y k := by
 have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
 have hlogk1 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
 have hlog2k : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
 have hhar : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
 unfold goodConductorEnvelope
 positivity
theorem exists_good_conductor_degree (Y : ℕ) (hY : 0 < Y) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ q : ℕ, 0 < q → q ∣ k.factorial * (k + 1).factorial →
       ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
         Real.log (q : ℝ) ≤ goodConductorEnvelope Y k * d := by
 obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_reduction_degree Y hY
 have hk : 0 < k := hY.trans_le hkY
 have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
 have hlogk1 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
 have hlog2k : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
 have hhar : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
 have hrest : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) +
     4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) * (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) := by positivity
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro q hq hdiv
 apply log_bound_for_all_reductions q k hq (goodConductorEnvelope Y k)
 · have h := factorial_conductor_log_bound q k hq hk hdiv
   unfold goodConductorEnvelope
   have hmul := mul_nonneg hrest (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
   nlinarith
 · intro d hd hdk
   have h := hgood d hd hdk
   unfold goodConductorEnvelope
   have hmul := mul_nonneg hlogk1 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
   nlinarith
end E

namespace E
noncomputable def centerWindowExponent (k : ℕ) (E H : ℝ) : ℝ :=
 4 * conductorCoefficient (k + 1) k *
   (2 * H + 2 * energyHeightConstant (k + 1) (E / 4) + 16 * Real.log ((k + 1 : ℕ) : ℝ))
noncomputable def sufficientCenterWindow (k : ℕ) (E H : ℝ) : ℕ :=
 Nat.ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
   Real.exp (centerWindowExponent k E H))
noncomputable def sufficientCenterPrefix (k W : ℕ) (B E : ℝ) : ℕ :=
 Nat.ceil (((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2)
theorem sufficientCenterWindow_ge_sixteen (k : ℕ) (E H : ℝ) :
   (16 : ℝ) ≤ sufficientCenterWindow k E H := by
 have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
   Real.exp (centerWindowExponent k E H))
 change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
 have hpos : 0 ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi := by positivity
 have hexp := (Real.exp_pos (centerWindowExponent k E H)).le
 linarith
theorem sufficientCenterWindow_large (k : ℕ) (E H : ℝ) :
   1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤
     Real.pi * sufficientCenterWindow k E H := by
 have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
   Real.exp (centerWindowExponent k E H))
 change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
 have hexp := (Real.exp_pos (centerWindowExponent k E H)).le
 have hdiv : 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi ≤
     sufficientCenterWindow k E H := by linarith
 have hmul := (div_le_iff₀ Real.pi_pos).mp hdiv
 simpa only [mul_comm] using hmul
theorem sufficientCenterWindow_contracts (k : ℕ) (E H : ℝ) :
   conductorCoefficient (k + 1) k *
     ((2 * H + 2 * energyHeightConstant (k + 1) (E / 4) +
       16 * Real.log ((k + 1 : ℕ) : ℝ)) / Real.log (sufficientCenterWindow k E H)) ≤ 1 / 4 := by
 have hW := sufficientCenterWindow_ge_sixteen k E H
 have hlogW : 0 < Real.log (sufficientCenterWindow k E H : ℝ) := Real.log_pos (by linarith)
 have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
   Real.exp (centerWindowExponent k E H))
 change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
 have hpos : 0 ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi := by positivity
 have hexp : Real.exp (centerWindowExponent k E H) ≤ sufficientCenterWindow k E H := by linarith
 have hlog := Real.log_le_log (Real.exp_pos _) hexp
 rw [Real.log_exp] at hlog
 rw [← mul_div_assoc]
 apply (div_le_iff₀ hlogW).mpr
 unfold centerWindowExponent at hlog
 nlinarith
theorem centerEnergy_gt_sufficientPrefix (q u k : ℕ) (hq : 1 < q) (hu : u.Coprime q)
   (hk : 0 < k) (B E H : ℝ) (hH : 0 ≤ H)
   (hflat : ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
     AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
       coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
   (hlog : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d → Real.log (q : ℝ) ≤ H * d) :
   E < centerEnergy k u q (sufficientCenterPrefix k (sufficientCenterWindow k E H) B E) := by
 exact centerEnergy_gt_of_flat_family q u k _ _ hq hu hk B E H hH hflat hlog
   (Nat.le_ceil _) (sufficientCenterWindow_ge_sixteen k E H)
   (sufficientCenterWindow_large k E H) (sufficientCenterWindow_contracts k E H)
theorem exists_good_degree_explicit_center_bound (Y : ℕ) (hY : 0 < Y) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ B E : ℝ,
       (∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
         AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
           coefficientL1 (flatPolynomial (d + 1) w) ≤ B) →
       ∀ q u : ℕ, 1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
         E < centerEnergy k u q
           (sufficientCenterPrefix k (sufficientCenterWindow k E (goodConductorEnvelope Y k)) B E) := by
 obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_conductor_degree Y hY
 have hk : 0 < k := hY.trans_le hkY
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro B E hflat q u hq hu hdiv
 exact centerEnergy_gt_sufficientPrefix q u k hq hu hk B E (goodConductorEnvelope Y k)
   (goodConductorEnvelope_nonneg Y k hk) hflat (hgood q (by omega) hdiv)
end E

namespace E
noncomputable def logScale (k : ℕ) : ℝ := 1 + Real.log ((2 * k : ℕ) : ℝ)
theorem logScale_ge_one (k : ℕ) (hk : 0 < k) : 1 ≤ logScale k := by
 have h : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
   Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
 exact le_add_of_nonneg_right h
theorem natLog_two_le_real_log (n : ℕ) :
   (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
 Real.natLog_le_logb n 2
theorem conductorCoefficient_le_logScale (k : ℕ) (hk : 0 < k) :
   conductorCoefficient (k + 1) k ≤
     3 * (1 / Real.log 2 + 5) ^ 2 * logScale k ^ 2 := by
 let K := logScale k
 let A := 1 / Real.log 2 + 5
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
 have hA : 0 ≤ A := by dsimp only [A]; positivity
 have hNlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
   have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
     (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
   change _ ≤ 1 + Real.log ((2 * k : ℕ) : ℝ)
   linarith
 have hklog : Real.log (k : ℝ) ≤ K := by
   have h := Real.log_le_log (by exact_mod_cast hk)
     (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
   exact h.trans hNlog
 have hN : (Nat.log 2 (k + 1) : ℝ) ≤ K / Real.log 2 :=
   (natLog_two_le_real_log (k + 1)).trans (div_le_div_of_nonneg_right hNlog hlog2.le)
 have hn : (Nat.log 2 k : ℝ) ≤ K / Real.log 2 :=
   (natLog_two_le_real_log k).trans (div_le_div_of_nonneg_right hklog hlog2.le)
 have hcommon : K / Real.log 2 + 5 ≤ A * K := by
   dsimp only [A]
   simp only [div_eq_mul_inv, one_mul]
   nlinarith
 have hA5 : (Nat.log 2 (k + 1) : ℝ) + 5 ≤ A * K := by linarith
 have hA1 : (Nat.log 2 (k + 1) : ℝ) + 1 ≤ A * K := by linarith
 have hB1 : (Nat.log 2 k : ℝ) + 1 ≤ A * K := by linarith
 have hprodA := mul_le_mul hA1 hA5 (by positivity : 0 ≤ (Nat.log 2 (k + 1) : ℝ) + 5)
   (mul_nonneg hA (by linarith : 0 ≤ K))
 have hprodB := mul_le_mul hA1 hB1 (by positivity : 0 ≤ (Nat.log 2 k : ℝ) + 1)
   (mul_nonneg hA (by linarith : 0 ≤ K))
 unfold conductorCoefficient
 change _ ≤ 3 * A ^ 2 * K ^ 2
 nlinarith
theorem goodConductorEnvelope_le_logScale (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
   goodConductorEnvelope Y k ≤ (4 / Real.log 2 + 12) * logScale k ^ 3 := by
 let K := logScale k
 let A := 1 / Real.log 2 + 2
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK0 : 0 ≤ K := by linarith
 have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
 have hA : 0 ≤ A := by dsimp only [A]; positivity
 have hlog2k : Real.log ((2 * k : ℕ) : ℝ) ≤ K := by dsimp only [K, logScale]; linarith
 have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
 have hlogkK : Real.log (k : ℝ) ≤ K :=
   (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast (show k ≤ 2 * k by omega))).trans hlog2k
 have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ K :=
   (Real.log_le_log (by positivity) (by exact_mod_cast (show k + 1 ≤ 2 * k by omega))).trans hlog2k
 have hnum : (Nat.log 2 (2 * Y) : ℝ) ≤ K / Real.log 2 := by
   have hnat : Nat.log 2 (2 * Y) ≤ Nat.log 2 (2 * k) := Nat.log_mono_right (by omega)
   exact (show (Nat.log 2 (2 * Y) : ℝ) ≤ Nat.log 2 (2 * k) by exact_mod_cast hnat).trans
     ((natLog_two_le_real_log (2 * k)).trans (div_le_div_of_nonneg_right hlog2k hlog2.le))
 have hcoef : ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) ≤ A * K := by
   push_cast
   dsimp only [A]
   simp only [div_eq_mul_inv, one_mul] at hnum ⊢
   nlinarith
 have hhar0 : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
 have hhar : (harmonic (2 * Y) : ℝ) ≤ K := by
   refine (harmonic_le_one_add_log (2 * Y)).trans ?_
   by_cases hY : Y = 0
   · subst Y
     simp only [mul_zero, Nat.cast_zero, Real.log_zero, add_zero]
     exact hK
   · have hlog := Real.log_le_log
       (show (0 : ℝ) < ((2 * Y : ℕ) : ℝ) by exact_mod_cast (show 0 < 2 * Y by omega))
       (show ((2 * Y : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show 2 * Y ≤ 2 * k by omega))
     change _ ≤ 1 + Real.log ((2 * k : ℕ) : ℝ)
     linarith
 have hmain : 4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
     (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) ≤ 4 * A * K ^ 3 := by
   calc
     _ ≤ 4 * (A * K) * K * K := by gcongr
     _ = _ := by ring
 have hKcube : K ≤ K ^ 3 := by
   have hpow := pow_le_pow_right₀ hK (by decide : 1 ≤ (3 : ℕ))
   simpa only [pow_one] using hpow
 unfold goodConductorEnvelope
 change _ ≤ (4 / Real.log 2 + 12) * K ^ 3
 dsimp only [A] at hmain
 simp only [div_eq_mul_inv, one_mul] at hmain ⊢
 nlinarith
end E

namespace E
theorem energyHeightConstant_le_logScale (k : ℕ) (hk : 0 < k) :
   energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) ≤ (3 + Real.log 64) * logScale k := by
 let K := logScale k
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hlogk : Real.log (k : ℝ) ≤ K := by
   have h := Real.log_le_log hkR (show (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k ≤ 2 * k by omega))
   dsimp only [K, logScale]
   linarith
 have hlogN : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
   have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
     (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
   dsimp only [K, logScale]
   linarith
 have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by have := Real.one_le_pi_div_two; linarith)
 have hfour : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
 have hsixtyfour : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
 have hE : Real.log ((k : ℝ) ^ 2 / 4) = 2 * Real.log k - Real.log 4 := by
   rw [Real.log_div (ne_of_gt (sq_pos_of_pos hkR)) (by norm_num), Real.log_pow]
   norm_num
 have hden : Real.log (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) =
     Real.log Real.pi - Real.log 64 - Real.log ((k + 1 : ℕ) : ℝ) := by
   rw [Real.log_div (ne_of_gt Real.pi_pos) (by positivity), Real.log_mul (by norm_num) (by positivity)]
   ring
 unfold energyHeightConstant
 change max 0 _ ≤ (3 + Real.log 64) * K
 apply max_le
 · positivity
 · rw [hE, hden]
   have hmul := mul_nonneg hsixtyfour (sub_nonneg.mpr hK)
   nlinarith
noncomputable def centerExponentConstant : ℝ :=
 4 * (3 * (1 / Real.log 2 + 5) ^ 2) *
   (2 * (4 / Real.log 2 + 12) + 2 * (3 + Real.log 64) + 16)
theorem centerExponentConstant_nonneg : 0 ≤ centerExponentConstant := by
 have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
 have hlog64 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
 unfold centerExponentConstant
 positivity
theorem centerWindowExponent_le_logScale (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
   centerWindowExponent k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k) ≤
     centerExponentConstant * logScale k ^ 5 := by
 let K := logScale k
 let Cc := 3 * (1 / Real.log 2 + 5) ^ 2
 let Ch := 4 / Real.log 2 + 12
 let Cr := 3 + Real.log 64
 let Cd := 2 * Ch + 2 * Cr + 16
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK0 : 0 ≤ K := by linarith
 have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
 have hlog64 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
 have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
 have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
 have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
 have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
 have hc : conductorCoefficient (k + 1) k ≤ Cc * K ^ 2 := conductorCoefficient_le_logScale k hk
 have hh : goodConductorEnvelope Y k ≤ Ch * K ^ 3 := goodConductorEnvelope_le_logScale Y k hk hYk
 have hr : energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) ≤ Cr * K := energyHeightConstant_le_logScale k hk
 have hlogN : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
   have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
     (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
   dsimp only [K, logScale]
   linarith
 have hlogN0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
 have hh0 := goodConductorEnvelope_nonneg Y k hk
 have hr0 : 0 ≤ energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) := le_max_left _ _
 have hKcube : K ≤ K ^ 3 := by
   simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (3 : ℕ))
 have hlinear : (2 * Cr + 16) * K ≤ (2 * Cr + 16) * K ^ 3 :=
   mul_le_mul_of_nonneg_left hKcube (by positivity)
 have hD : 2 * goodConductorEnvelope Y k +
     2 * energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) + 16 * Real.log ((k + 1 : ℕ) : ℝ) ≤
       Cd * K ^ 3 := by
   dsimp only [Cd]
   nlinarith
 unfold centerWindowExponent
 calc
   _ ≤ 4 * (Cc * K ^ 2) * (Cd * K ^ 3) := by gcongr
   _ = centerExponentConstant * logScale k ^ 5 := by
     dsimp only [Cc, Ch, Cr, Cd, K, centerExponentConstant]
     ring
end E

namespace E
noncomputable def centerWindowLogConstant : ℝ := centerExponentConstant + 2048
theorem centerWindowLogConstant_nonneg : 0 ≤ centerWindowLogConstant := by
 unfold centerWindowLogConstant
 have := centerExponentConstant_nonneg
 linarith
theorem log_succ_le_logScale (k : ℕ) (hk : 0 < k) :
   Real.log ((k + 1 : ℕ) : ℝ) ≤ logScale k := by
 have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
   (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
 unfold logScale
 linarith
theorem log_sufficientCenterWindow_le (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
   Real.log (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k) : ℝ) ≤
     centerWindowLogConstant * logScale k ^ 5 := by
 let K := logScale k
 let A := centerExponentConstant + 12
 let Z := A * K ^ 5
 let R := 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi
 let V := centerWindowExponent k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
 let W := sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK0 : 0 ≤ K := by linarith
 have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
 have hKle : K ≤ K ^ 5 := by
   simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (5 : ℕ))
 have hC : 0 ≤ centerExponentConstant := centerExponentConstant_nonneg
 have hA : 0 ≤ A := by dsimp only [A]; linarith
 have hZ : 0 ≤ Z := mul_nonneg hA (pow_nonneg hK0 _)
 have hV : V ≤ Z := by
   have h := centerWindowExponent_le_logScale Y k hk hYk
   dsimp only [V, Z, A]
   change _ ≤ (centerExponentConstant + 12) * K ^ 5
   nlinarith
 have h12 : 12 * K ≤ Z := by dsimp only [Z, A]; nlinarith
 have hN12 : ((k + 1 : ℕ) : ℝ) ^ 12 ≤ Real.exp (12 * K) := by
   apply (Real.log_le_iff_le_exp (by positivity)).mp
   rw [Real.log_pow]
   norm_num only [Nat.cast_ofNat]
   exact mul_le_mul_of_nonneg_left (log_succ_le_logScale k hk) (by norm_num)
 have hR0 : 0 ≤ R := by dsimp only [R]; positivity
 have hR : R ≤ 1024 * Real.exp Z := by
   have hpi : 1 ≤ Real.pi := by have := Real.one_le_pi_div_two; linarith
   calc
     R ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 :=
       div_le_self (by positivity) hpi
     _ = 1024 * ((k + 1 : ℕ) : ℝ) ^ 12 := by ring
     _ ≤ 1024 * Real.exp (12 * K) := mul_le_mul_of_nonneg_left hN12 (by norm_num)
     _ ≤ 1024 * Real.exp Z := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) (by norm_num)
 have hexp1 : 1 ≤ Real.exp Z := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hZ
 have hceil : (W : ℝ) < 17 + R + Real.exp V := by
   have h := Nat.ceil_lt_add_one (show 0 ≤ 16 + R + Real.exp V by positivity)
   change (W : ℝ) < 16 + R + Real.exp V + 1 at h
   linarith
 have hWle : (W : ℝ) ≤ 1042 * Real.exp Z := by
   have hev := Real.exp_le_exp.mpr hV
   nlinarith
 have hWpos : (0 : ℝ) < W := by
   have h := sufficientCenterWindow_ge_sixteen k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
   change (16 : ℝ) ≤ W at h
   linarith
 have hlog := Real.log_le_log hWpos hWle
 rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos Z)), Real.log_exp] at hlog
 have hnum : Real.log (1042 : ℝ) ≤ 1042 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1042)
   linarith
 change Real.log (W : ℝ) ≤ centerWindowLogConstant * K ^ 5
 dsimp only [centerWindowLogConstant, Z, A] at *
 nlinarith
end E

namespace E
theorem sufficientCenterPrefix_pos (k W : ℕ) (B E : ℝ) (hE : 0 ≤ E) :
   0 < sufficientCenterPrefix k W B E := by
 have hpos : 0 < ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
 have h : (0 : ℝ) < (sufficientCenterPrefix k W B E : ℝ) := hpos.trans_le (Nat.le_ceil _)
 exact_mod_cast h
theorem log_sufficientCenterPrefix_le (k W : ℕ) (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
   Real.log (sufficientCenterPrefix k W B E : ℝ) ≤
     Real.log 3 + Real.log ((W : ℝ) + 1) + 2 * Real.log (B + 1) +
       Real.log (E + 1) + 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
 let D := (B + 1) ^ 2 * (E + 1)
 let N := ((k + 1 : ℕ) : ℝ) ^ 2
 let U := ((W : ℝ) + 1) * D * N
 have hD : 1 ≤ D := by
   dsimp only [D]
   have hb : (1 : ℝ) ≤ (B + 1) ^ 2 := by nlinarith
   have he : (1 : ℝ) ≤ E + 1 := by linarith
   nlinarith
 have hN : 1 ≤ N := by
   dsimp only [N]
   have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
   nlinarith
 have hbase : B ^ 2 * E / 4 + 1 ≤ D := by
   have hprod : 0 ≤ B ^ 2 * E := mul_nonneg (sq_nonneg B) hE
   have hcompare : (B ^ 2 + 1) * (E + 1) ≤ D := by
     dsimp only [D]
     exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
   nlinarith [sq_nonneg B]
 have hWD : 1 ≤ ((W : ℝ) + 1) * D := by
   have hw0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
   have hw : (1 : ℝ) ≤ (W : ℝ) + 1 := by linarith
   nlinarith
 have hU1 : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) ≤ U := by
   have h := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (W : ℝ) + 1 by positivity)
   dsimp only [U]
   nlinarith
 have hUN : N ≤ U := by dsimp only [U]; nlinarith
 have hU : 1 ≤ U := hN.trans hUN
 have hceil := Nat.ceil_lt_add_one
   (show 0 ≤ ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + N by dsimp only [N]; positivity)
 change (sufficientCenterPrefix k W B E : ℝ) < ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + N + 1 at hceil
 have hXU : (sufficientCenterPrefix k W B E : ℝ) ≤ 3 * U := by linarith
 have hXpos : (0 : ℝ) < sufficientCenterPrefix k W B E := by exact_mod_cast sufficientCenterPrefix_pos k W B E hE
 have hlog := Real.log_le_log hXpos hXU
 have hlogD : Real.log D = 2 * Real.log (B + 1) + Real.log (E + 1) := by
   dsimp only [D]
   rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
   norm_num
 have hlogU : Real.log U = Real.log ((W : ℝ) + 1) + Real.log D + 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
   dsimp only [U, N]
   rw [Real.log_mul (by positivity) (by positivity),
     Real.log_mul (by positivity) (by linarith), Real.log_pow]
   norm_num
 rw [Real.log_mul (by norm_num) (by linarith), hlogU, hlogD] at hlog
 linarith
noncomputable def centerPrefixLogConstant : ℝ := centerWindowLogConstant + 9
theorem centerPrefixLogConstant_nonneg : 0 ≤ centerPrefixLogConstant := by
 unfold centerPrefixLogConstant
 have := centerWindowLogConstant_nonneg
 linarith
theorem log_sufficientCenterPrefix_square_le (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
   (B : ℝ) (hB : 0 ≤ B) :
   Real.log (sufficientCenterPrefix k
     (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)) B ((k : ℝ) ^ 2) : ℝ) ≤
     2 * Real.log (B + 1) + centerPrefixLogConstant * logScale k ^ 5 := by
 let W := sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
 let K := logScale k
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
 have hKle : K ≤ K ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (5 : ℕ))
 have hW : (1 : ℝ) ≤ W := by have h := sufficientCenterWindow_ge_sixteen k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k); change (16 : ℝ) ≤ W at h; linarith
 have hWplus : Real.log ((W : ℝ) + 1) ≤ Real.log 2 + Real.log (W : ℝ) := by
   have h := Real.log_le_log (by positivity : 0 < (W : ℝ) + 1) (show (W : ℝ) + 1 ≤ 2 * W by linarith)
   rwa [Real.log_mul (by norm_num) (by linarith)] at h
 have hEplus : Real.log ((k : ℝ) ^ 2 + 1) ≤ 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
   have hsq : (k : ℝ) ^ 2 + 1 ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
   have h := Real.log_le_log (by positivity : 0 < (k : ℝ) ^ 2 + 1) hsq
   simpa only [Real.log_pow, Nat.cast_ofNat] using h
 have hN := log_succ_le_logScale k hk
 have hlogW := log_sufficientCenterWindow_le Y k hk hYk
 have h3 : Real.log (3 : ℝ) ≤ 3 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
 have h2 : Real.log (2 : ℝ) ≤ 2 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
 have h := log_sufficientCenterPrefix_le k W B ((k : ℝ) ^ 2) hB (sq_nonneg _)
 change Real.log (sufficientCenterPrefix k W B ((k : ℝ) ^ 2) : ℝ) ≤
   2 * Real.log (B + 1) + centerPrefixLogConstant * K ^ 5
 dsimp only [centerPrefixLogConstant]
 change Real.log (W : ℝ) ≤ centerWindowLogConstant * K ^ 5 at hlogW
 change Real.log ((k + 1 : ℕ) : ℝ) ≤ K at hN
 nlinarith
end E

namespace E
noncomputable def centerPrefixPowerConstant (C : ℝ) : ℝ := 2 * C + centerPrefixLogConstant + 2
noncomputable def quasipolynomialCenterPrefix (k : ℕ) (C : ℝ) : ℕ :=
 Nat.ceil (Real.exp (centerPrefixPowerConstant C * logScale k ^ 6))
theorem log_sufficientCenterPrefix_exp_bound (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
   (C : ℝ) (hC : 0 ≤ C) :
   Real.log (sufficientCenterPrefix k
     (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
     (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) : ℝ) ≤
       centerPrefixPowerConstant C * logScale k ^ 6 := by
 let K := logScale k
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
 have hK56 : K ^ 5 ≤ K ^ 6 := pow_le_pow_right₀ hK (by decide)
 have hB1 : 1 ≤ Real.exp (C * K ^ 6) := by
   simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hC (pow_nonneg (by linarith) _))
 have hlogB : Real.log (Real.exp (C * K ^ 6) + 1) ≤ Real.log 2 + C * K ^ 6 := by
   have h := Real.log_le_log (by positivity : 0 < Real.exp (C * K ^ 6) + 1)
     (show Real.exp (C * K ^ 6) + 1 ≤ 2 * Real.exp (C * K ^ 6) by linarith)
   rwa [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
 have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
   linarith
 have hpoly := mul_le_mul_of_nonneg_left hK56 centerPrefixLogConstant_nonneg
 have h := log_sufficientCenterPrefix_square_le Y k hk hYk (Real.exp (C * K ^ 6)) (Real.exp_pos _).le
 change _ ≤ centerPrefixPowerConstant C * K ^ 6
 unfold centerPrefixPowerConstant
 change Real.log (sufficientCenterPrefix k
   (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
   (Real.exp (C * K ^ 6)) ((k : ℝ) ^ 2) : ℝ) ≤ _ at h
 nlinarith
theorem sufficientCenterPrefix_le_quasipolynomial (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
   (C : ℝ) (hC : 0 ≤ C) :
   sufficientCenterPrefix k
     (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
     (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) ≤ quasipolynomialCenterPrefix k C := by
 have hpos : (0 : ℝ) < (sufficientCenterPrefix k
     (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
     (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) : ℝ) := by
   exact_mod_cast sufficientCenterPrefix_pos k _ _ _ (sq_nonneg (k : ℝ))
 have h := (Real.log_le_iff_le_exp hpos).mp (log_sufficientCenterPrefix_exp_bound Y k hk hYk C hC)
 have hceil := h.trans (Nat.le_ceil _)
 change _ ≤ (quasipolynomialCenterPrefix k C : ℝ) at hceil
 exact_mod_cast hceil
theorem centerEnergy_mono (k u q : ℕ) {X Z : ℕ} (hXZ : X ≤ Z) :
   centerEnergy k u q X ≤ centerEnergy k u q Z := by
 apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXZ)
 intro n _ _
 exact centerTerm_nonneg k u q n
theorem exists_good_quasipolynomial_center_bound (Y : ℕ) (hY : 0 < Y) (C : ℝ) (hC : 0 ≤ C) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ((∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
       AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
         coefficientL1 (flatPolynomial (d + 1) w) ≤ Real.exp (C * logScale k ^ 6)) →
     ∀ q u : ℕ, 1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
       (k : ℝ) ^ 2 < centerEnergy k u q (quasipolynomialCenterPrefix k C)) := by
 obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_degree_explicit_center_bound Y hY
 have hk : 0 < k := hY.trans_le hkY
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro hflat q u hq hu hdiv
 have h := hgood (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) hflat q u hq hu hdiv
 exact h.trans_le (centerEnergy_mono k u q (sufficientCenterPrefix_le_quasipolynomial Y k hk hkY C hC))
end E

namespace E
open Finset Polynomial
theorem unit_circle_radial_norm (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
   (1 + r) * ‖1 - z‖ ≤ 2 * ‖1 - (r : ℂ) * z‖ := by
 have hcircle : z.re ^ 2 + z.im ^ 2 = 1 := by
   have h := congrArg (fun x : ℝ => x ^ 2) hz
   rw [Complex.sq_norm, Complex.normSq_apply] at h
   nlinarith
 have hre : -1 ≤ z.re := by
   have h := (abs_le.mp (by simpa only [hz] using Complex.abs_re_le_norm z)).1
   exact h
 have ha : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
   rw [Complex.sq_norm, Complex.normSq_apply]
   simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
   nlinarith
 have hb : ‖1 - (r : ℂ) * z‖ ^ 2 = 1 + r ^ 2 - 2 * r * z.re := by
   rw [Complex.sq_norm, Complex.normSq_apply]
   simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
     Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
   have h := congrArg (fun x : ℝ => r ^ 2 * x) hcircle
   nlinarith
 have hproduct : 0 ≤ (1 - r) ^ 2 * (1 + z.re) := mul_nonneg (sq_nonneg _) (by linarith)
 have hsquare : ((1 + r) * ‖1 - z‖) ^ 2 ≤ (2 * ‖1 - (r : ℂ) * z‖) ^ 2 := by
   rw [mul_pow, mul_pow, ha, hb]
   nlinarith
 have hleft : 0 ≤ (1 + r) * ‖1 - z‖ := mul_nonneg (by linarith) (norm_nonneg _)
 have hright : 0 ≤ 2 * ‖1 - (r : ℂ) * z‖ := by positivity
 nlinarith
theorem unit_circle_radial_ratio (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
   ‖1 - z‖ ≤ (2 / (1 + r)) * ‖1 - (r : ℂ) * z‖ := by
 have h := unit_circle_radial_norm z hz r hr
 have hp : 0 < 1 + r := by linarith
 calc
   ‖1 - z‖ ≤ (2 * ‖1 - (r : ℂ) * z‖) / (1 + r) := (le_div_iff₀ hp).mpr (by nlinarith)
   _ = _ := by ring
noncomputable def radialFlatProduct (N : ℕ) (w : ℕ → ℕ) (r : ℝ) (z : ℂ) : ℂ :=
 ∏ i ∈ range N, (1 - (r : ℂ) * z ^ (i + 1)) ^ w i
theorem radialFlatProduct_norm (N : ℕ) (w : ℕ → ℕ) (r : ℝ) (z : ℂ) :
   ‖radialFlatProduct N w r z‖ =
     ∏ i ∈ range N, ‖1 - (r : ℂ) * z ^ (i + 1)‖ ^ w i := by
 simp only [radialFlatProduct, norm_prod, norm_pow]
theorem flatPolynomial_norm_le_radial (N : ℕ) (w : ℕ → ℕ)
   (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
   ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
     (2 / (1 + r)) ^ weightMass N w * ‖radialFlatProduct N w r z‖ := by
 have hC : 0 ≤ 2 / (1 + r) := by positivity
 simp only [flatPolynomial, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
   Polynomial.map_one, Polynomial.map_X, eval_prod, eval_pow, eval_sub, eval_one, eval_X,
   norm_prod, norm_pow]
 calc
   _ ≤ ∏ i ∈ range N, ((2 / (1 + r)) * ‖1 - (r : ℂ) * z ^ (i + 1)‖) ^ w i := by
     apply Finset.prod_le_prod₀
     · intro i _
       positivity
     · intro i _
       apply pow_le_pow_left₀ (norm_nonneg _)
       exact unit_circle_radial_ratio (z ^ (i + 1)) (by simp only [norm_pow, hz, one_pow]) r hr
   _ = _ := by
     simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, radialFlatProduct_norm, weightMass]
end E

namespace E
open Finset
theorem unit_radial_factor_ne_zero (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
   (hr : 0 ≤ r) (hr1 : r < 1) : 1 - (r : ℂ) * z ≠ 0 := by
 intro h
 have heq := congrArg norm (sub_eq_zero.mp h)
 simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one] at heq
 linarith
theorem unit_radial_log_hasSum (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
   (hr : 0 ≤ r) (hr1 : r < 1) :
   HasSum (fun m : ℕ => (r ^ m / (m : ℝ)) * (z ^ m).re)
     (-Real.log ‖1 - (r : ℂ) * z‖) := by
 have hnorm : ‖(r : ℂ) * z‖ < 1 := by
   simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one] using hr1
 have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hnorm)
 convert h using 1
 · funext m
   rw [mul_pow, ← Complex.ofReal_pow]
   change _ = (((r ^ m : ℝ) : ℂ) * z ^ m / ((m : ℝ) : ℂ)).re
   rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
   ring
 · simp only [Complex.neg_re, Complex.log_re]
theorem log_radialFlatProduct (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
   (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
   Real.log ‖radialFlatProduct N w r z‖ =
     ∑ i ∈ range N, (w i : ℝ) * Real.log ‖1 - (r : ℂ) * z ^ (i + 1)‖ := by
 rw [radialFlatProduct_norm, Real.log_prod]
 · apply sum_congr rfl
   intro i _
   exact Real.log_pow _ _
 · intro i _
   exact pow_ne_zero _ (norm_ne_zero_iff.mpr
     (unit_radial_factor_ne_zero (z ^ (i + 1)) (by simp only [norm_pow, hz, one_pow]) r hr hr1))
theorem radialFlatProduct_log_hasSum (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
   (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
   HasSum (fun m : ℕ => (r ^ m / (m : ℝ)) *
     ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re)
     (-Real.log ‖radialFlatProduct N w r z‖) := by
 have hsum := hasSum_sum (s := range N) (f := fun i m : ℕ =>
   (w i : ℝ) * ((r ^ m / (m : ℝ)) * ((z ^ (i + 1)) ^ m).re))
   (fun i _ => (unit_radial_log_hasSum (z ^ (i + 1))
     (by simp only [norm_pow, hz, one_pow]) r hr hr1).mul_left (w i : ℝ))
 convert hsum using 1
 · funext m
   rw [mul_sum]
   apply sum_congr rfl
   intro i _
   rw [← pow_mul]
   ring
 · rw [log_radialFlatProduct N w z hz r hr hr1, ← sum_neg_distrib]
   apply sum_congr rfl
   intro i _
   ring
end E

namespace E
open Finset
def flatCosineNonnegative (N : ℕ) (w : ℕ → ℕ) (a : ℝ) : Prop :=
 ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + ∑ i ∈ range N, (w i : ℝ) * (z ^ (i + 1)).re
theorem radialFlatProduct_ne_zero (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
   (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : radialFlatProduct N w r z ≠ 0 := by
 apply Finset.prod_ne_zero_iff.mpr
 intro i _
 exact pow_ne_zero _ (unit_radial_factor_ne_zero (z ^ (i + 1))
   (by simp only [norm_pow, hz, one_pow]) r hr hr1)
theorem radial_log_upper_of_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
   (hcos : flatCosineNonnegative N w a) (z : ℂ) (hz : ‖z‖ = 1)
   (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
   Real.log ‖radialFlatProduct N w r z‖ ≤ a * Real.log (1 / (1 - r)) := by
 have hnorm : ‖1 - (r : ℂ) * 1‖ = 1 - r := by
   have heq : (1 - (r : ℂ) * 1) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
   rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
 have hb : HasSum (fun m : ℕ => r ^ m / (m : ℝ)) (-Real.log (1 - r)) := by
   have h := unit_radial_log_hasSum (1 : ℂ) (by norm_num) r hr hr1
   rw [hnorm] at h
   simpa only [one_pow, Complex.one_re, mul_one] using h
 have hsum := radialFlatProduct_log_hasSum N w z hz r hr hr1
 have hleft := hb.mul_left (-a)
 have hpoint : ∀ m : ℕ, (-a) * (r ^ m / (m : ℝ)) ≤
     (r ^ m / (m : ℝ)) * ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re := by
   intro m
   have h := hcos (z ^ m) (by simp only [norm_pow, hz, one_pow])
   have heq : (∑ i ∈ range N, (w i : ℝ) * ((z ^ m) ^ (i + 1)).re) =
       ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re := by
     apply sum_congr rfl
     intro i _
     rw [← pow_mul, Nat.mul_comm m (i + 1)]
   rw [heq] at h
   have hnonneg : 0 ≤ r ^ m / (m : ℝ) := div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
   have hm := mul_le_mul_of_nonneg_left (show -a ≤ ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re by linarith) hnonneg
   nlinarith
 have hbound := hasSum_le hpoint hleft hsum
 rw [Real.log_div one_ne_zero (ne_of_gt (sub_pos.mpr hr1)), Real.log_one, zero_sub]
 nlinarith
theorem flatPolynomial_sup_norm_from_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
   (hcos : flatCosineNonnegative N w a) (z : ℂ) (hz : ‖z‖ = 1)
   (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
   ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
     Real.exp ((weightMass N w : ℝ) * Real.log (2 / (1 + r)) + a * Real.log (1 / (1 - r))) := by
 have hrad : ‖radialFlatProduct N w r z‖ ≤ Real.exp (a * Real.log (1 / (1 - r))) :=
   (Real.log_le_iff_le_exp (norm_pos_iff.mpr (radialFlatProduct_ne_zero N w z hz r hr hr1))).mp
     (radial_log_upper_of_cosine N w a hcos z hz r hr hr1)
 have h := (flatPolynomial_norm_le_radial N w z hz r hr).trans
   (mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ (2 / (1 + r)) ^ weightMass N w))
 have hpow : (2 / (1 + r)) ^ weightMass N w =
     Real.exp ((weightMass N w : ℝ) * Real.log (2 / (1 + r))) := by
   rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 2 / (1 + r))]
 rw [hpow, ← Real.exp_add] at h
 exact h
theorem flatPolynomial_sup_norm_mass_bound (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
   (hcos : flatCosineNonnegative N w a) (hJ : 0 < weightMass N w)
   (z : ℂ) (hz : ‖z‖ = 1) :
   ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
     Real.exp (1 + a * Real.log (weightMass N w : ℝ)) := by
 let J : ℝ := weightMass N w
 let r := 1 - 1 / J
 have hJ1 : 1 ≤ J := by dsimp only [J]; exact_mod_cast (show 1 ≤ weightMass N w from hJ)
 have hJpos : 0 < J := by linarith
 have hr : 0 ≤ r := by
   dsimp only [r]
   have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hJ1
   norm_num only [one_div_one] at h
   exact sub_nonneg.mpr h
 have hr1 : r < 1 := by dsimp only [r]; have h := one_div_pos.mpr hJpos; linarith
 have hp : 0 < 1 + r := by linarith
 have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hp)
 have hratio : J * (2 / (1 + r) - 1) ≤ 1 := by
   have hJr : J * r = J - 1 := by dsimp only [r]; field_simp [ne_of_gt hJpos]
   calc
     _ = (2 * J - J * (1 + r)) / (1 + r) := by field_simp [ne_of_gt hp]
     _ ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith)
 have hscale : J * Real.log (2 / (1 + r)) ≤ 1 :=
   (mul_le_mul_of_nonneg_left hlog hJpos.le).trans hratio
 have hinv : 1 / (1 - r) = J := by dsimp only [r]; field_simp [ne_of_gt hJpos]; ring
 have h := flatPolynomial_sup_norm_from_cosine N w a hcos z hz r hr hr1
 rw [hinv] at h
 exact h.trans (Real.exp_le_exp.mpr (by change J * Real.log (2 / (1 + r)) + _ ≤ _; linarith))
end E

namespace E
open Finset Polynomial
theorem complex_coefficient_norm_le_unit_bound (p : ℂ[X]) (M : ℝ) (hM : 0 ≤ M)
   (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) (j : ℕ) : ‖p.coeff j‖ ≤ M := by
 have hf : CircleIntegrable (fun z : ℂ => ‖p.eval z‖ ^ 2) 0 1 :=
   (p.continuous.norm.pow 2).continuousOn.circleIntegrable'
 have havg : Real.circleAverage (fun z : ℂ => ‖p.eval z‖ ^ 2) 0 1 ≤ M ^ 2 := by
   apply Real.circleAverage_mono_on_of_le_circle hf
   intro z hz
   have hz1 : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz
   exact pow_le_pow_left₀ (norm_nonneg _) (hbound z hz1) 2
 rw [← p.sum_sq_norm_coeff_eq_circleAverage] at havg
 by_cases hj : p.coeff j = 0
 · simpa only [hj, norm_zero] using hM
 · have hmem : j ∈ p.support := mem_support_iff.mpr hj
   have hterm : ‖p.coeff j‖ ^ 2 ≤ ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 :=
     single_le_sum (fun i _ => sq_nonneg ‖p.coeff i‖) hmem
   have hn : 0 ≤ ‖p.coeff j‖ := norm_nonneg _
   nlinarith
theorem coefficientL1_le_unit_bound (p : ℤ[X]) (M : ℝ) (hM : 0 ≤ M)
   (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(p.map (Int.castRingHom ℂ)).eval z‖ ≤ M) :
   coefficientL1 p ≤ ((p.natDegree : ℝ) + 1) * M := by
 unfold coefficientL1
 calc
   _ ≤ ∑ _i ∈ range (p.natDegree + 1), M := by
     apply sum_le_sum
     intro i _
     have h := complex_coefficient_norm_le_unit_bound (p.map (Int.castRingHom ℂ)) M hM hbound i
     simpa only [coeff_map, Int.coe_castRingHom, Complex.norm_intCast] using h
   _ = _ := by simp
theorem coefficientL1_flat_from_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
   (hcos : flatCosineNonnegative N w a) (hJ : 0 < weightMass N w) :
   coefficientL1 (flatPolynomial N w) ≤
     ((N : ℝ) * weightMass N w + 1) * Real.exp (1 + a * Real.log (weightMass N w : ℝ)) := by
 have h := coefficientL1_le_unit_bound (flatPolynomial N w)
   (Real.exp (1 + a * Real.log (weightMass N w : ℝ))) (Real.exp_pos _).le
   (fun z hz => flatPolynomial_sup_norm_mass_bound N w a hcos hJ z hz)
 have hdegree : ((flatPolynomial N w).natDegree : ℝ) ≤ (N : ℝ) * weightMass N w := by
   exact_mod_cast flatPolynomial_natDegree_le N w
 exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
end E

namespace E
noncomputable def flatNormConstant : ℝ := (2 : ℝ) ^ 32 + 5
theorem flatNormConstant_nonneg : 0 ≤ flatNormConstant := by unfold flatNormConstant; positivity
theorem flat_coefficient_norm_from_cosine (J : ℕ) (hJ : 0 < J) (w : ℕ → ℕ) (a : ℝ)
   (hmass : weightMass J w = J) (hcos : flatCosineNonnegative J w a)
   (ha : a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   coefficientL1 (flatPolynomial J w) ≤
     Real.exp (flatNormConstant * (1 + Real.log (J : ℝ)) ^ 6) := by
 let L := Real.log (J : ℝ)
 let K := 1 + L
 have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from hJ)
 have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
 have hL : 0 ≤ L := Real.log_nonneg hJ1
 have hK : 1 ≤ K := by dsimp only [K]; linarith
 have hK0 : 0 ≤ K := by linarith
 have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
 have hKle : K ≤ K ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (6 : ℕ))
 have hcoef := coefficientL1_flat_from_cosine J w a hcos (by omega)
 rw [hmass] at hcoef
 have hsize : (J : ℝ) * J + 1 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
 have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
   linarith
 have hlogJ1 : Real.log ((J : ℝ) + 1) ≤ 1 + L := by
   have h := Real.log_le_log (by positivity : (0 : ℝ) < (J : ℝ) + 1)
     (show (J : ℝ) + 1 ≤ 2 * J by linarith)
   rw [Real.log_mul (by norm_num) (ne_of_gt hJpos)] at h
   dsimp only [L]
   linarith
 have haL : a * L ≤ (2 : ℝ) ^ 32 * K ^ 6 := by
   have h1 := mul_le_mul_of_nonneg_right ha hL
   have h2 : K ^ 5 * L ≤ K ^ 6 := by
     have h := mul_le_mul_of_nonneg_left (show L ≤ K by dsimp only [K]; linarith) (pow_nonneg hK0 5)
     simpa only [← pow_succ] using h
   have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ) ^ 32 by positivity)
   dsimp only [K, L] at h1 h3 ⊢
   nlinarith
 have hexponent : 2 * Real.log ((J : ℝ) + 1) + 1 + a * L ≤ flatNormConstant * K ^ 6 := by
   unfold flatNormConstant
   nlinarith
 calc
   coefficientL1 (flatPolynomial J w) ≤ ((J : ℝ) * J + 1) * Real.exp (1 + a * L) := hcoef
   _ ≤ ((J : ℝ) + 1) ^ 2 * Real.exp (1 + a * L) :=
     mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
   _ = Real.exp (2 * Real.log ((J : ℝ) + 1) + 1 + a * L) := by
     have hp : ((J : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((J : ℝ) + 1)) := by
       rw [show 2 * Real.log ((J : ℝ) + 1) = Real.log ((J : ℝ) + 1) + Real.log ((J : ℝ) + 1) by ring,
         Real.exp_add, Real.exp_log (by positivity : 0 < (J : ℝ) + 1), pow_two]
     rw [hp, ← Real.exp_add]
     congr 1
     ring
   _ ≤ _ := Real.exp_le_exp.mpr hexponent
theorem flat_coefficient_norm_below_degree (k J : ℕ) (hk : 0 < k) (hJ : 0 < J)
   (hJk : J ≤ k + 1) (w : ℕ → ℕ) (a : ℝ)
   (hmass : weightMass J w = J) (hcos : flatCosineNonnegative J w a)
   (ha : a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   coefficientL1 (flatPolynomial J w) ≤ Real.exp (flatNormConstant * logScale k ^ 6) := by
 have hlog : 1 + Real.log (J : ℝ) ≤ logScale k := by
   have h := Real.log_le_log (by exact_mod_cast hJ)
     (show (J : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show J ≤ 2 * k by omega))
   unfold logScale
   linarith
 have hnonneg : 0 ≤ 1 + Real.log (J : ℝ) := by
   have h := Real.log_nonneg (show (1 : ℝ) ≤ J by exact_mod_cast (show 1 ≤ J from hJ))
   linarith
 exact (flat_coefficient_norm_from_cosine J hJ w a hmass hcos ha).trans
   (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hlog 6) flatNormConstant_nonneg))
end E

namespace E
open Finset
theorem flatCosineNonnegative_of_real (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
   (hcos : ∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range N,
     (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) :
   flatCosineNonnegative N w a := by
 intro z hz
 obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
 have heq : (∑ i ∈ range N, (w i : ℝ) *
     (Complex.exp ((θ : ℂ) * Complex.I) ^ (i + 1)).re) =
     ∑ i ∈ range N, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
   apply sum_congr rfl
   intro i _
   rw [← Complex.exp_nat_mul]
   have harg : ((i + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
       ((((i + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
   rw [harg, Complex.exp_ofReal_mul_I_re]
 rw [heq]
 exact hcos θ
theorem flat_family_from_cosine_existence
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range J, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
   (k : ℕ) (hk : 0 < k) :
   ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
     AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
       coefficientL1 (flatPolynomial (d + 1) w) ≤ Real.exp (flatNormConstant * logScale k ^ 6) := by
 intro d _hd hdk
 obtain ⟨w, a, hw, hmass, hcos, ha⟩ := hinput (d + 1) (Nat.succ_pos _)
 exact ⟨w, hw, hmass, flat_coefficient_norm_below_degree k (d + 1) hk (Nat.succ_pos _)
   (Nat.succ_le_succ hdk) w a hmass (flatCosineNonnegative_of_real (d + 1) w a hcos) ha⟩
theorem exists_good_center_bound_from_cosine_existence
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range J, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
   (Y : ℕ) (hY : 0 < Y) :
   ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ q u : ℕ,
     1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
       (k : ℝ) ^ 2 < centerEnergy k u q (quasipolynomialCenterPrefix k flatNormConstant) := by
 obtain ⟨k, hkY, hk2Y, hcenter⟩ :=
   exists_good_quasipolynomial_center_bound Y hY flatNormConstant flatNormConstant_nonneg
 refine ⟨k, hkY, hk2Y, ?_⟩
 exact hcenter (flat_family_from_cosine_existence hinput k (hY.trans_le hkY))
end E

namespace E
theorem centerPrefixPowerConstant_nonneg (C : ℝ) (hC : 0 ≤ C) :
   0 ≤ centerPrefixPowerConstant C := by
 unfold centerPrefixPowerConstant
 have := centerPrefixLogConstant_nonneg
 linarith
theorem quasipolynomialCenterPrefix_pos (k : ℕ) (C : ℝ) :
   0 < quasipolynomialCenterPrefix k C := by
 have h : (0 : ℝ) < (quasipolynomialCenterPrefix k C : ℝ) :=
   (Real.exp_pos _).trans_le (Nat.le_ceil _)
 exact_mod_cast h
theorem log_quasipolynomialCenterPrefix_le (k : ℕ) (hk : 0 < k) (C : ℝ) (hC : 0 ≤ C) :
   Real.log (quasipolynomialCenterPrefix k C : ℝ) ≤
     (centerPrefixPowerConstant C + 1) * logScale k ^ 6 := by
 let A := centerPrefixPowerConstant C * logScale k ^ 6
 have hA : 0 ≤ A := mul_nonneg (centerPrefixPowerConstant_nonneg C hC)
   (pow_nonneg (le_trans (by norm_num) (logScale_ge_one k hk)) _)
 have he : 1 ≤ Real.exp A := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hA
 have hceil := Nat.ceil_lt_add_one (Real.exp_pos A).le
 change (quasipolynomialCenterPrefix k C : ℝ) < Real.exp A + 1 at hceil
 have hbound : (quasipolynomialCenterPrefix k C : ℝ) ≤ 2 * Real.exp A := by linarith
 have hpos : (0 : ℝ) < quasipolynomialCenterPrefix k C := by exact_mod_cast quasipolynomialCenterPrefix_pos k C
 have hlog := Real.log_le_log hpos hbound
 rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
 have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
   linarith
 have hK6 : 1 ≤ logScale k ^ 6 := one_le_pow₀ (logScale_ge_one k hk)
 dsimp only [A] at hlog
 nlinarith
theorem quasipolynomialCenterPrefix_le_seventh_scale (k : ℕ) (hk : 0 < k)
   (C : ℝ) (hC : 0 ≤ C) (hK : centerPrefixPowerConstant C + 1 ≤ logScale k) :
   quasipolynomialCenterPrefix k C ≤ Nat.ceil (Real.exp (logScale k ^ 7)) := by
 have hlog := log_quasipolynomialCenterPrefix_le k hk C hC
 have hmul := mul_le_mul_of_nonneg_right hK (pow_nonneg (le_trans (by norm_num) (logScale_ge_one k hk)) 6)
 have hpower : logScale k * logScale k ^ 6 = logScale k ^ 7 := by ring
 rw [hpower] at hmul
 have hpos : (0 : ℝ) < quasipolynomialCenterPrefix k C := by exact_mod_cast quasipolynomialCenterPrefix_pos k C
 have h := (Real.log_le_iff_le_exp hpos).mp (hlog.trans hmul)
 have hceil := h.trans (Nat.le_ceil _)
 exact_mod_cast hceil
theorem eventually_logScale_ge (R : ℝ) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → R ≤ logScale k := by
 refine ⟨Nat.ceil (Real.exp R) + 1, ?_⟩
 intro k hk
 have hkpos : 0 < k := by omega
 have hceil := Nat.le_ceil (Real.exp R)
 have hnat : Nat.ceil (Real.exp R) ≤ k := by omega
 have hcast : (Nat.ceil (Real.exp R) : ℝ) ≤ k := by exact_mod_cast hnat
 have hlog := Real.log_le_log (Real.exp_pos R) (hceil.trans hcast)
 rw [Real.log_exp] at hlog
 have hsecond := Real.log_le_log (show (0 : ℝ) < k by exact_mod_cast hkpos)
   (show (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k ≤ 2 * k by omega))
 unfold logScale
 linarith
theorem eventually_quasipolynomialCenterPrefix_le_seventh_scale (C : ℝ) (hC : 0 ≤ C) :
   ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
     quasipolynomialCenterPrefix k C ≤ Nat.ceil (Real.exp (logScale k ^ 7)) := by
 obtain ⟨N, hN⟩ := eventually_logScale_ge (centerPrefixPowerConstant C + 1)
 refine ⟨max 1 N, ?_⟩
 intro k hk
 have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_left 1 N).trans hk)
 exact quasipolynomialCenterPrefix_le_seventh_scale k hkpos C hC
   (hN k ((le_max_right 1 N).trans hk))
end E

namespace E
open Filter
open scoped Topology
theorem tendsto_logScale_atTop : Tendsto logScale atTop atTop := by
 apply tendsto_atTop.mpr
 intro b
 obtain ⟨N, hN⟩ := eventually_logScale_ge b
 exact eventually_atTop.mpr ⟨N, hN⟩
theorem exp_logScale (k : ℕ) (hk : 0 < k) :
   Real.exp (logScale k) = 2 * Real.exp 1 * (k : ℝ) := by
 unfold logScale
 rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ))]
 push_cast
 ring
theorem logScale_pow_div_identity (k n : ℕ) (hk : 0 < k) :
   logScale k ^ n / (k : ℝ) =
     (2 * Real.exp 1) * (logScale k ^ n * Real.exp (-logScale k)) := by
 have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
 rw [Real.exp_neg, exp_logScale k hk]
 field_simp
theorem tendsto_logScale_pow_div (n : ℕ) :
   Tendsto (fun k : ℕ => logScale k ^ n / (k : ℝ)) atTop (𝓝 0) := by
 have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_logScale_atTop
 have hm := ht.const_mul (2 * Real.exp 1)
 simp only [mul_zero] at hm
 apply hm.congr'
 filter_upwards [eventually_ge_atTop 1] with k hk
 exact (logScale_pow_div_identity k n (by omega)).symm
theorem eventually_logScale_pow_small (n : ℕ) (C D : ℝ) (hD : 0 < D) :
   ∀ᶠ k : ℕ in atTop, C * logScale k ^ n ≤ D * (k : ℝ) := by
 have ht := (tendsto_logScale_pow_div n).const_mul C
 simp only [mul_zero] at ht
 have he := ht.eventually (gt_mem_nhds hD)
 filter_upwards [he, eventually_ge_atTop 1] with k hk hk1
 have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
 have hratio : C * logScale k ^ n / (k : ℝ) < D := by
   convert hk using 1
   ring
 exact ((div_lt_iff₀ hkR).mp hratio).le
theorem eventually_sixth_power_below_eighth (C : ℝ) :
   ∀ᶠ k : ℕ in atTop, C * logScale k ^ 6 ≤ logScale k ^ 8 / 4 := by
 obtain ⟨N, hN⟩ := eventually_logScale_ge (max 1 (4 * C))
 filter_upwards [eventually_ge_atTop N] with k hk
 have hK1 : 1 ≤ logScale k := (le_max_left _ _).trans (hN k hk)
 have hKC : 4 * C ≤ logScale k := (le_max_right _ _).trans (hN k hk)
 have hK2 : 4 * C ≤ logScale k ^ 2 := by nlinarith
 have hm := mul_le_mul_of_nonneg_left hK2 (pow_nonneg (by linarith : 0 ≤ logScale k) 6)
 have hp : logScale k ^ 6 * logScale k ^ 2 = logScale k ^ 8 := by ring
 rw [hp] at hm
 nlinarith
end E

namespace E
open Filter
theorem degree_le_exp_logScale (k : ℕ) (hk : 0 < k) : (k : ℝ) ≤ Real.exp (logScale k) := by
 have he : 1 ≤ Real.exp (1 : ℝ) := (Real.one_le_exp_iff).mpr (by norm_num)
 have hm := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)
 rw [exp_logScale k hk]
 nlinarith [Nat.cast_nonneg (α := ℝ) k]
theorem monomial_exp_logScale_bound (k a b : ℕ) (hk : 0 < k) (C D : ℝ) (hD : 0 ≤ D) :
   D * (k : ℝ) ^ a * logScale k ^ b * Real.exp (C * logScale k ^ 6) ≤
     Real.exp ((D + (a : ℝ) + b + C) * logScale k ^ 6) := by
 let K := logScale k
 have hK : 1 ≤ K := logScale_ge_one k hk
 have hK0 : 0 ≤ K := by linarith
 have hDexp : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
 have hkexp : (k : ℝ) ^ a ≤ Real.exp K ^ a :=
   pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_le_exp_logScale k hk) a
 have hKexp : K ^ b ≤ Real.exp K ^ b :=
   pow_le_pow_left₀ hK0 (by linarith [Real.add_one_le_exp K]) b
 have hm : D * (k : ℝ) ^ a * K ^ b * Real.exp (C * K ^ 6) ≤
     Real.exp D * Real.exp K ^ a * Real.exp K ^ b * Real.exp (C * K ^ 6) := by
   gcongr
 have heq : Real.exp D * Real.exp K ^ a * Real.exp K ^ b * Real.exp (C * K ^ 6) =
     Real.exp (D + (a : ℝ) * K + (b : ℝ) * K + C * K ^ 6) := by
   rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
 have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
 have hK16 : K ≤ K ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ 6 by decide)
 have hD6 := mul_le_mul_of_nonneg_left hK6 hD
 have ha6 := mul_le_mul_of_nonneg_left hK16 (Nat.cast_nonneg (α := ℝ) a)
 have hb6 := mul_le_mul_of_nonneg_left hK16 (Nat.cast_nonneg (α := ℝ) b)
 exact (hm.trans_eq heq).trans (Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith))
theorem eventually_monomial_exp_dominated (a b : ℕ) (C D : ℝ) (hD : 0 ≤ D) :
   ∀ᶠ k : ℕ in atTop,
     D * (k : ℝ) ^ a * logScale k ^ b * Real.exp (C * logScale k ^ 6) ≤
       Real.exp (logScale k ^ 8 / 4) := by
 filter_upwards [eventually_ge_atTop 1,
   eventually_sixth_power_below_eighth (D + (a : ℝ) + b + C)] with k hk hbound
 exact (monomial_exp_logScale_bound k a b (by omega) C D hD).trans (Real.exp_le_exp.mpr hbound)
end E

namespace E
open Finset Polynomial
theorem polynomial_of_vanishing_difference (f : ℕ → ℤ) (k : ℕ)
   (hf : iteratedDifference (k + 1) f = 0) :
   ∃ P : ℚ[X], ∃ u : ℤ, P.natDegree ≤ k ∧ integerValuedPolynomial P ∧
     (∀ n : ℕ, P.eval (n : ℚ) = (f n : ℚ)) ∧ P.coeff k = (u : ℚ) / k.factorial := by
 let A : ℕ → ℤ := fun j => iteratedDifference j f 0
 have htail : ∀ j : ℕ, k < j → A j = 0 := by
   intro j hj
   have heq : j = (k + 1) + (j - (k + 1)) := by omega
   dsimp only [A]
   rw [heq, iteratedDifference_add, hf]
   exact iteratedDifference_zero_of_prefix 0 _ _ (fun i _ => rfl)
 have htr : truncateCoefficients A k = A := by
   funext j
   by_cases hj : j ≤ k
   · simp only [truncateCoefficients, ite_eq_left hj]
   · simp only [truncateCoefficients, ite_eq_right hj, htail j (by omega)]
 refine ⟨newtonPolynomial (fun j => (A j : ℚ)) k, A k,
   newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued A k, ?_, ?_⟩
 · intro n
   rw [newtonPolynomial_eval_nat]
   have h := newton_forward_formula f n
   change newtonEval A n = f n at h
   rw [← htr, newtonEval_truncate_eq_sum] at h
   exact_mod_cast h
 · rw [newtonPolynomial_coeff_top]
   rfl
theorem flat_quotient_vanishing_difference (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
   (hg : shiftAction (flatPolynomial N w) g = 0) :
   iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) = 0 := by
 rw [flatPolynomial_factor, shiftAction_mul, shiftAction_one_sub_X_power] at hg
 funext n
 have h := congrFun hg n
 change (-1 : ℤ) ^ weightMass N w *
   iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) n = 0 at h
 change iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) n = 0
 exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by decide))
theorem exists_flat_quotient_polynomial (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ) (k : ℕ)
   (hmass : weightMass N w = k + 1) (hg : shiftAction (flatPolynomial N w) g = 0) :
   ∃ P : ℚ[X], ∃ u : ℤ, P.natDegree ≤ k ∧ integerValuedPolynomial P ∧
     (∀ n : ℕ, P.eval (n : ℚ) = (shiftAction (flatQuotient N w) g n : ℚ)) ∧
     P.coeff k = (u : ℚ) / k.factorial := by
 have h := flat_quotient_vanishing_difference N w g hg
 rw [hmass] at h
 exact polynomial_of_vanishing_difference _ k h
end E

namespace E
open Finset Polynomial
noncomputable def polynomialShiftAction {R : Type*} [CommRing R] (Q P : R[X]) : R[X] :=
 ∑ i ∈ range (Q.natDegree + 1), C (Q.coeff i) * taylor (i : R) P
theorem polynomialShiftAction_eval {R : Type*} [CommRing R] (Q P : R[X]) (n : ℕ) :
   (polynomialShiftAction Q P).eval (n : R) =
     shiftAction Q (fun j : ℕ => P.eval (j : R)) n := by
 rw [polynomialShiftAction, eval_finsetSum, shiftAction_sum]
 apply sum_congr rfl
 intro i _
 simp only [eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X, Nat.cast_add]
theorem polynomialShiftAction_degree {R : Type*} [CommRing R]
   (Q P : R[X]) (k : ℕ) (hP : P.natDegree ≤ k) :
   (polynomialShiftAction Q P).natDegree ≤ k := by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_C_mul_le _ _).trans (by simpa only [natDegree_taylor] using hP)
theorem taylor_coeff_of_natDegree_le {R : Type*} [CommRing R] (P : R[X]) (a : R)
   (k : ℕ) (hP : P.natDegree ≤ k) : (taylor a P).coeff k = P.coeff k := by
 by_cases h : P.natDegree = k
 · have hc := coeff_taylor_natDegree (r := a) (f := P)
   rw [h, leadingCoeff, h] at hc
   exact hc
 · have hlt : P.natDegree < k := by omega
   have ht : (taylor a P).natDegree < k := by simpa only [natDegree_taylor] using hlt
   rw [coeff_eq_zero_of_natDegree_lt ht, coeff_eq_zero_of_natDegree_lt hlt]
theorem polynomialShiftAction_top {R : Type*} [CommRing R]
   (Q P : R[X]) (k : ℕ) (hP : P.natDegree ≤ k) :
   (polynomialShiftAction Q P).coeff k = Q.eval 1 * P.coeff k := by
 rw [polynomialShiftAction, finsetSum_coeff]
 simp only [coeff_C_mul, taylor_coeff_of_natDegree_le P _ k hP]
 rw [← sum_mul, eval_eq_sum_range]
 simp only [one_pow, mul_one]
end E

namespace E
open Finset Polynomial
theorem polynomial_sample_energy_lower (P : ℂ[X]) (k L : ℕ)
   (hP : P.natDegree ≤ k) (hL : 0 < L)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (‖P.coeff k‖ * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
       ∑ n ∈ range L, ‖P.eval (n : ℂ)‖ ^ 2 := by
 have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
 have hdeg : P.degree < (k + 1 : ℕ) :=
   degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
 obtain ⟨c, _hc0, hc, hctop⟩ := exists_scaled_chebyshev_expansion P (L : ℂ) hLc
   (k + 1) (k + 1) le_rfl hdeg
 have htop := scaled_chebyshev_top_norm_lower P (L : ℂ) k (c ⟨k, by omega⟩)
   (by simpa only [Nat.add_sub_cancel] using hctop (Nat.succ_pos k))
 rw [Complex.norm_natCast] at htop
 have hsq := pow_le_pow_left₀
   (show 0 ≤ ‖P.coeff k‖ * (L : ℝ) ^ k / (4 : ℝ) ^ k by positivity) htop 2
 have hsingle : ‖c ⟨k, by omega⟩‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 :=
   single_le_sum (fun j _ => sq_nonneg ‖c j‖) (mem_univ _)
 have he := shiftedChebyshevSeries_sampled_half_energy_lower (Nat.succ_pos k) c L hL hlarge
 have hscale : 0 ≤ (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) := by positivity
 have hLR : (0 : ℝ) < L := by exact_mod_cast hL
 calc
   _ ≤ (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) * (∑ j, ‖c j‖ ^ 2) :=
     mul_le_mul_of_nonneg_left (hsq.trans hsingle) hscale
   _ ≤ (L : ℝ) * ((1 / (L : ℝ)) *
       ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) := by
     have h := mul_le_mul_of_nonneg_left he hLR.le
     simpa only [mul_assoc] using h
   _ = ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
     field_simp
   _ = _ := by
     apply sum_congr rfl
     intro n _
     rw [scaled_chebyshev_samples P c L hL hc n]
theorem real_polynomial_sample_energy_lower (P : ℝ[X]) (k L : ℕ)
   (hP : P.natDegree ≤ k) (hL : 0 < L)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L) :
   (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|P.coeff k| * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
       ∑ n ∈ range L, (P.eval (n : ℝ)) ^ 2 := by
 have h := polynomial_sample_energy_lower (P.map (algebraMap ℝ ℂ)) k L
   (natDegree_map_le.trans hP) hL hlarge
 have heval (n : ℕ) : (P.map (algebraMap ℝ ℂ)).eval (n : ℂ) = (algebraMap ℝ ℂ) (P.eval (n : ℝ)) := by
   simpa only [map_natCast] using
     (eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (n : ℝ))
 simp only [heval, coeff_map, norm_algebraMap', Real.norm_eq_abs, sq_abs] at h
 exact h
end E

namespace E
open Finset Polynomial
theorem exists_inverse_error_polynomial (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
   (k : ℕ) (hmass : weightMass N w = k + 1)
   (hg : shiftAction (flatPolynomial N w) g = 0) (α : ℝ) :
   ∃ u : ℤ, ∃ P : ℝ[X], P.natDegree ≤ k ∧
     P.coeff k = (normalizedMoment N w : ℝ) *
       (α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)) ∧
     ∀ n : ℕ, P.eval (n : ℝ) =
       shiftAction ((flatQuotient N w).map (Int.castRingHom ℝ))
         (fun j : ℕ => α * (j : ℝ) ^ k - (g j : ℝ)) n := by
 obtain ⟨B, u, hB, _hInt, hBeval, hBtop⟩ := exists_flat_quotient_polynomial N w g k hmass hg
 let Q := (flatQuotient N w).map (Int.castRingHom ℝ)
 let F : ℝ[X] := C α * X ^ k
 let P := polynomialShiftAction Q F - B.map (algebraMap ℚ ℝ)
 have hF : F.natDegree ≤ k := by
   exact (natDegree_C_mul_le α (X ^ k)).trans (by simp)
 have hP : P.natDegree ≤ k := (natDegree_sub_le _ _).trans
   (max_le (polynomialShiftAction_degree Q F k hF) (natDegree_map_le.trans hB))
 have hQeval : Q.eval 1 = (normalizedMoment N w : ℝ) := by
   dsimp only [Q]
   rw [eval_one_map, flatQuotient_eval_one]
   simp only [Int.coe_castRingHom, Int.cast_natCast]
 have hBtopR : (B.map (algebraMap ℚ ℝ)).coeff k = (u : ℝ) / (k.factorial : ℝ) := by
   rw [coeff_map, hBtop]
   simp only [map_div₀, map_intCast, map_natCast]
 have hBevalR (n : ℕ) : (B.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
     (shiftAction (flatQuotient N w) g n : ℝ) := by
   have h := congrArg (algebraMap ℚ ℝ) (hBeval n)
   have he := eval_map_apply (f := algebraMap ℚ ℝ) (p := B) (n : ℚ)
   rw [map_natCast] at he
   exact he.trans (by simpa only [map_intCast] using h)
 refine ⟨u, P, hP, ?_, ?_⟩
 · dsimp only [P]
   rw [coeff_sub, polynomialShiftAction_top Q F k hF, hQeval, hBtopR]
   have hFtop : F.coeff k = α := by simp [F]
   rw [hFtop]
   have hM : (normalizedMoment N w : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (normalizedMoment_pos N w)
   have hkfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
   push_cast
   field_simp
 · intro n
   dsimp only [P]
   rw [eval_sub, polynomialShiftAction_eval, hBevalR]
   have hQg := shiftAction_map (Int.castRingHom ℝ) (flatQuotient N w) g n
   change shiftAction Q (fun j : ℕ => (g j : ℝ)) n =
     (shiftAction (flatQuotient N w) g n : ℝ) at hQg
   rw [← hQg]
   have heq : (fun j : ℕ => F.eval (j : ℝ)) = (fun j : ℕ => α * (j : ℝ) ^ k) := by
     funext j
     simp only [F, eval_mul, eval_C, eval_pow, eval_X]
   rw [heq]
   exact (congrFun (map_sub (shiftAction Q) (fun j : ℕ => α * (j : ℝ) ^ k) (fun j : ℕ => (g j : ℝ))) n).symm
theorem flatQuotient_natDegree_le (N : ℕ) (w : ℕ → ℕ) :
   (flatQuotient N w).natDegree ≤ (flatPolynomial N w).natDegree := by
 have hdiv : flatQuotient N w ∣ flatPolynomial N w := by
   refine ⟨(1 - X) ^ weightMass N w, ?_⟩
   rw [mul_comm]
   exact flatPolynomial_factor N w
 exact natDegree_le_of_dvd hdiv (flatPolynomial_ne_zero N w)
end E

namespace E
open Finset Polynomial
theorem shiftAction_window_energy_le (p : ℤ[X]) (f : ℕ → ℝ) (a L T : ℕ)
   (hLT : L + p.natDegree ≤ T) (E : ℝ)
   (hE : (∑ j ∈ range T, f (a + j) ^ 2) ≤ E) :
   (∑ j ∈ range L, (shiftAction (p.map (Int.castRingHom ℝ)) f (a + j)) ^ 2) ≤
     coefficientL1 p ^ 2 * E := by
 have heval (j : ℕ) : shiftAction (p.map (Int.castRingHom ℝ)) f (a + j) =
     ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * f (a + (j + i)) := by
   rw [shiftAction_sum_of_degree_lt _ _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
   simp only [coeff_map, Int.coe_castRingHom, Nat.add_assoc]
 have h := convolution_energy_le (fun i => (p.coeff i : ℝ)) (fun j => f (a + j)) p.natDegree L T hLT
 calc
   _ = ∑ j ∈ range L, (∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * f (a + (j + i))) ^ 2 := by
     simp only [heval]
   _ ≤ coefficientL1 p ^ 2 * ∑ j ∈ range T, f (a + j) ^ 2 := h
   _ ≤ _ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
theorem inverse_energy_from_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
   (k : ℕ) (hmass : weightMass N w = k + 1)
   (hg : shiftAction (flatPolynomial N w) g = 0) (α : ℝ) (a L T : ℕ)
   (hLT : L + (flatQuotient N w).natDegree ≤ T) (hL : 0 < L)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L)
   (E : ℝ) (hE : (∑ j ∈ range T, (α * ((a + j : ℕ) : ℝ) ^ k - (g (a + j) : ℝ)) ^ 2) ≤ E) :
   ∃ u : ℤ, (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
       (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ E := by
 obtain ⟨u, P, hP, htop, heval⟩ := exists_inverse_error_polynomial N w g k hmass hg α
 let R := taylor (a : ℝ) P
 have hR : R.natDegree ≤ k := by simpa only [R, natDegree_taylor] using hP
 have hRtop : R.coeff k = P.coeff k := taylor_coeff_of_natDegree_le P (a : ℝ) k hP
 have hRval (j : ℕ) : R.eval (j : ℝ) =
     shiftAction ((flatQuotient N w).map (Int.castRingHom ℝ))
       (fun n : ℕ => α * (n : ℝ) ^ k - (g n : ℝ)) (a + j) := by
   have h := heval (a + j)
   simpa only [R, taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, add_comm] using h
 have hconv := shiftAction_window_energy_le (flatQuotient N w)
   (fun n : ℕ => α * (n : ℝ) ^ k - (g n : ℝ)) a L T hLT E hE
 have henergy : (∑ j ∈ range L, R.eval (j : ℝ) ^ 2) ≤
     (normalizedMoment N w : ℝ) ^ 2 * E := by
   simpa only [hRval, coefficientL1_flatQuotient] using hconv
 have hlow := (real_polynomial_sample_energy_lower R k L hR hL hlarge).trans henergy
 rw [hRtop, htop, abs_mul] at hlow
 have hMpos : (0 : ℝ) < normalizedMoment N w := by exact_mod_cast normalizedMoment_pos N w
 rw [abs_of_pos hMpos] at hlow
 have heq : (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     ((normalizedMoment N w : ℝ) * |α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
       (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 =
     (normalizedMoment N w : ℝ) ^ 2 * ((L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
       (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2) := by ring
 rw [heq] at hlow
 exact ⟨u, (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hMpos)).mp hlow⟩
end E

namespace E
theorem inverse_energy_mono_length (k : ℕ) (δ : ℝ) (W L : ℕ) (hWL : W ≤ L) :
   (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
   (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|δ| * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 := by
 gcongr
theorem flat_inverse_energy (N : ℕ) (w : ℕ → ℕ) (k X W : ℕ)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (α : ℝ) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) *
     (coefficientL1 (flatPolynomial N w) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1) +
       (flatPolynomial N w).natDegree ≤ X) :
   0 < k.factorial * normalizedMoment N w ∧
     k.factorial * normalizedMoment N w ∣ k.factorial * (k + 1).factorial ∧
     ∃ u : ℤ, (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
       (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
         (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 := by
 let D := (flatPolynomial N w).natDegree
 let F := sineEnergy (fun n => α * (n : ℝ) ^ k) X
 let A := coefficientL1 (flatPolynomial N w) ^ 2 * F / 4 + 1
 have hF : 0 ≤ F := sineEnergy_nonneg _ _
 have hA : 0 < A := by dsimp only [A]; positivity
 have hD : D ≤ X := by
   have hnonneg : 0 ≤ ((W : ℝ) + 1) * A := by positivity
   have hDR : (D : ℝ) ≤ X := by change ((W : ℝ) + 1) * A + (D : ℝ) ≤ X at hsize; linarith
   exact_mod_cast hDR
 have hfrac : (W : ℝ) + 1 ≤ ((X - D : ℕ) : ℝ) / A := by
   apply (le_div_iff₀ hA).mpr
   rw [Nat.cast_sub hD]
   change ((W : ℝ) + 1) * A + (D : ℝ) ≤ X at hsize
   linarith
 obtain ⟨a, L, g, _ha, hL, hg, _hmatch, henergy⟩ :=
   exists_flat_power_recurrence N w k (by omega) α X hD
 have hWL : W ≤ L := by
   have hR : (W : ℝ) ≤ L := by change _ / A - 1 ≤ (L : ℝ) at hL; linarith
   exact_mod_cast hR
 have hLpos : 0 < L := hW.trans_le hWL
 have hlargeL : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
   hlarge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hWL) Real.pi_pos.le)
 have hLT : L + (flatQuotient N w).natDegree ≤ D + L := by
   have h := flatQuotient_natDegree_le N w
   dsimp only [D]
   omega
 obtain ⟨u, hu⟩ := inverse_energy_from_flat_recurrence N w g k hmass hg α a L (D + L)
   hLT hLpos hlargeL (F / 4) henergy
 have hMdiv := normalizedMoment_dvd_factorial hw
 rw [hmass] at hMdiv
 refine ⟨mul_pos (Nat.factorial_pos k) (normalizedMoment_pos N w),
   Nat.mul_dvd_mul_left k.factorial hMdiv, u, ?_⟩
 exact (inverse_energy_mono_length k
   (α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)) W L hWL).trans hu
end E

namespace E
noncomputable def flatInverseRadius (k W : ℕ) (E : ℝ) : ℝ :=
 (4 : ℝ) ^ k / (W : ℝ) ^ k * Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) * E / (Real.pi * W))
theorem abs_le_flatInverseRadius (k W : ℕ) (hW : 0 < W) (δ E : ℝ) (hE : 0 ≤ E)
   (henergy : (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
     (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ E / 4) :
   |δ| ≤ flatInverseRadius k W E := by
 let A := (W : ℝ) ^ k / (4 : ℝ) ^ k
 let c := (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ)))
 let R := 16 * ((k + 1 : ℕ) : ℝ) * E / (Real.pi * W)
 have hWR : (0 : ℝ) < W := by exact_mod_cast hW
 have hA : 0 < A := by dsimp only [A]; positivity
 have hc : 0 < c := by dsimp only [c]; positivity
 have hR : 0 ≤ R := by dsimp only [R]; positivity
 have hscale : (E / 4) / c = R := by dsimp only [c, R]; field_simp; ring
 have henergy' : c * (|δ| * A) ^ 2 ≤ E / 4 := by
   calc
     _ = (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
         (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 := by dsimp only [A, c]; ring
     _ ≤ _ := henergy
 have hquad : (|δ| * A) ^ 2 ≤ R := by
   rw [← hscale]
   exact (le_div_iff₀ hc).mpr (by nlinarith)
 have hsqrt : |δ| * A ≤ Real.sqrt R := by
   have h := Real.sq_sqrt hR
   have hpos := Real.sqrt_nonneg R
   nlinarith [mul_nonneg (abs_nonneg δ) hA.le]
 calc
   |δ| ≤ Real.sqrt R / A := (le_div_iff₀ hA).mpr hsqrt
   _ = flatInverseRadius k W E := by
     dsimp only [R, A, flatInverseRadius]
     field_simp
theorem flat_inverse_of_energy_le (N : ℕ) (w : ℕ → ℕ) (k X W : ℕ)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (α E : ℝ) (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ E)
   (hW : 0 < W) (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * E / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ X) :
   0 < k.factorial * normalizedMoment N w ∧
     k.factorial * normalizedMoment N w ∣ k.factorial * (k + 1).factorial ∧
     ∃ u : ℤ, |α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| ≤
       flatInverseRadius k W E := by
 have hE : 0 ≤ E := (sineEnergy_nonneg _ _).trans henergy
 have hsize' : ((W : ℝ) + 1) *
     (coefficientL1 (flatPolynomial N w) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1) +
       (flatPolynomial N w).natDegree ≤ X := by
   have h := mul_le_mul_of_nonneg_left henergy (sq_nonneg (coefficientL1 (flatPolynomial N w)))
   have h' := mul_le_mul_of_nonneg_left (show coefficientL1 (flatPolynomial N w) ^ 2 *
       sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1 ≤
     coefficientL1 (flatPolynomial N w) ^ 2 * E / 4 + 1 by linarith)
     (show 0 ≤ (W : ℝ) + 1 by positivity)
   linarith
 obtain ⟨hB, hdiv, u, hu⟩ := flat_inverse_energy N w k X W hw hmass α hW hlarge hsize'
 refine ⟨hB, hdiv, u, ?_⟩
 exact abs_le_flatInverseRadius k W hW _ E hE (hu.trans (by linarith))
end E

namespace E
noncomputable def gridNear (q : ℕ) (c r : ℝ) : Finset ℕ :=
 (Finset.range q).filter (fun h => |(h : ℝ) / q - c| ≤ r)
theorem mem_gridNear (q h : ℕ) (c r : ℝ) :
   h ∈ gridNear q c r ↔ h < q ∧ |(h : ℝ) / q - c| ≤ r := by
 classical
 simp only [gridNear, Finset.mem_filter, Finset.mem_range]
theorem card_gridNear_le (q : ℕ) (hq : 0 < q) (c r : ℝ) :
   (gridNear q c r).card ≤ ⌈2 * (q : ℝ) * r⌉₊ + 1 := by
 classical
 let s := gridNear q c r
 change s.card ≤ _
 by_cases hs : s.Nonempty
 · let a := s.min' hs
   let b := s.max' hs
   have ha : a ∈ s := s.min'_mem hs
   have hb : b ∈ s := s.max'_mem hs
   have hab : a ≤ b := s.min'_le_max' hs
   have hsub : s ⊆ Finset.Icc a b := by
     intro h hh
     exact Finset.mem_Icc.mpr ⟨s.min'_le h hh, s.le_max' h hh⟩
   have hc : s.card ≤ b + 1 - a := by
     simpa only [Nat.card_Icc] using Finset.card_le_card hsub
   have hqR : (0 : ℝ) < q := by exact_mod_cast hq
   have hal := (abs_le.mp ((mem_gridNear q a c r).mp ha).2).1
   have hbu := (abs_le.mp ((mem_gridNear q b c r).mp hb).2).2
   have hal' : (c - r) * q ≤ (a : ℝ) :=
     (le_div_iff₀ hqR).mp (by linarith)
   have hbu' : (b : ℝ) ≤ (c + r) * q :=
     (div_le_iff₀ hqR).mp (by linarith)
   have hspan : (b : ℝ) - a ≤ 2 * q * r := by nlinarith
   have hceil : 2 * (q : ℝ) * r ≤ (⌈2 * (q : ℝ) * r⌉₊ : ℝ) := Nat.le_ceil _
   have hspan' : ((b - a : ℕ) : ℝ) ≤ (⌈2 * (q : ℝ) * r⌉₊ : ℝ) := by
     rw [Nat.cast_sub hab]
     exact hspan.trans hceil
   have hnat : b - a ≤ ⌈2 * (q : ℝ) * r⌉₊ := by exact_mod_cast hspan'
   omega
 · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
   simp only [Finset.card_empty, Nat.zero_le]
def centerNumerators (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) (2 * (B : ℤ))
theorem card_centerNumerators (B : ℕ) : (centerNumerators B).card = 3 * B + 1 := by
 simp only [centerNumerators, Int.card_Icc]
 have h : 2 * (B : ℤ) + 1 - -(B : ℤ) = (3 * B + 1 : ℕ) := by push_cast; ring
 rw [h, Int.toNat_natCast]
noncomputable def commonRationalArcs (q B : ℕ) (r : ℝ) : Finset ℕ :=
 (centerNumerators B).biUnion (fun u => gridNear q ((u : ℝ) / B) r)
theorem card_commonRationalArcs_le (q B : ℕ) (hq : 0 < q) (r : ℝ) :
   (commonRationalArcs q B r).card ≤ (3 * B + 1) * (⌈2 * (q : ℝ) * r⌉₊ + 1) := by
 classical
 calc
   _ ≤ ∑ u ∈ centerNumerators B, (gridNear q ((u : ℝ) / B) r).card :=
     Finset.card_biUnion_le
   _ ≤ ∑ _u ∈ centerNumerators B, (⌈2 * (q : ℝ) * r⌉₊ + 1) :=
     Finset.sum_le_sum (fun u _ => card_gridNear_le q hq ((u : ℝ) / B) r)
   _ = _ := by simp [Finset.sum_const, card_centerNumerators]
theorem mem_commonRationalArcs_of_near (q B h : ℕ) (hq : 0 < q) (hB : 0 < B)
   (hh : h < q) (r : ℝ) (hr : r ≤ 1) (u : ℤ)
   (hnear : |(h : ℝ) / q - (u : ℝ) / B| ≤ r) :
   h ∈ commonRationalArcs q B r := by
 classical
 have hqR : (0 : ℝ) < q := by exact_mod_cast hq
 have hBR : (0 : ℝ) < B := by exact_mod_cast hB
 have hhR : (h : ℝ) < q := by exact_mod_cast hh
 have hα0 : 0 ≤ (h : ℝ) / q := by positivity
 have hα1 : (h : ℝ) / q < 1 := (div_lt_one hqR).mpr hhR
 have hbounds := abs_le.mp hnear
 have hul : -(B : ℝ) ≤ (u : ℝ) := by
   have hu : (-1 : ℝ) ≤ (u : ℝ) / B := by linarith
   have hu' := (le_div_iff₀ hBR).mp hu
   nlinarith
 have huu : (u : ℝ) ≤ 2 * B := by
   have hu : (u : ℝ) / B ≤ 2 := by linarith
   exact (div_le_iff₀ hBR).mp hu
 have humem : u ∈ centerNumerators B := by
   apply Finset.mem_Icc.mpr
   constructor
   · exact_mod_cast hul
   · exact_mod_cast huu
 apply Finset.mem_biUnion.mpr
 exact ⟨u, humem, (mem_gridNear q h ((u : ℝ) / B) r).mpr ⟨hh, hnear⟩⟩
end E

namespace E
noncomputable def naturalWindow (a b : ℝ) : Finset ℕ := Finset.Icc ⌈a⌉₊ ⌊b⌋₊
theorem mem_naturalWindow (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
   n ∈ naturalWindow a b ↔ a ≤ n ∧ (n : ℝ) ≤ b := by
 simp only [naturalWindow, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hb]
theorem naturalWindow_card_half_length (a b : ℝ) (ha : 0 ≤ a) (hlen : 2 ≤ b - a) :
   (b - a) / 2 ≤ ((naturalWindow a b).card : ℝ) := by
 let m := ⌈a⌉₊
 let n := ⌊b⌋₊
 have hm : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
 have hn : b < (n : ℝ) + 1 := Nat.lt_floor_add_one b
 have hmnR : (m : ℝ) ≤ n := by linarith
 have hmn : m ≤ n := by exact_mod_cast hmnR
 have hcard : ((naturalWindow a b).card : ℝ) = (n : ℝ) + 1 - m := by
   change (((Finset.Icc m n).card : ℕ) : ℝ) = _
   rw [Nat.card_Icc, Nat.cast_sub (show m ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
 rw [hcard]
 linarith
end E

namespace E
noncomputable def finiteSineEnergy (R : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
 ∑ n ∈ R, Real.sin (Real.pi * f n) ^ 2
noncomputable def finiteCosineMean (R : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
 (∑ n ∈ R, Real.cos (Real.pi * f n) ^ 2) / R.card
theorem finiteSineEnergy_nonneg (R : Finset ℕ) (f : ℕ → ℝ) :
   0 ≤ finiteSineEnergy R f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem finiteSineEnergy_le_card (R : Finset ℕ) (f : ℕ → ℝ) :
   finiteSineEnergy R f ≤ R.card := by
 calc
   _ ≤ ∑ _n ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
     nlinarith [Real.sin_sq_add_cos_sq (Real.pi * f n),
       sq_nonneg (Real.cos (Real.pi * f n))])
   _ = _ := by simp
theorem finiteCosineMean_nonneg (R : Finset ℕ) (f : ℕ → ℝ) :
   0 ≤ finiteCosineMean R f :=
 div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
theorem finiteCosineMean_eq_one_sub (R : Finset ℕ) (hR : R.Nonempty) (f : ℕ → ℝ) :
   finiteCosineMean R f = 1 - finiteSineEnergy R f / R.card := by
 have hM : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
 have hsum : finiteSineEnergy R f +
     (∑ n ∈ R, Real.cos (Real.pi * f n) ^ 2) = R.card := by
   rw [finiteSineEnergy, ← Finset.sum_add_distrib]
   simp only [Real.sin_sq_add_cos_sq, Finset.sum_const, nsmul_eq_mul, mul_one]
 dsimp only [finiteCosineMean]
 field_simp
 linarith
theorem finiteCosineMean_le_one (R : Finset ℕ) (hR : R.Nonempty) (f : ℕ → ℝ) :
   finiteCosineMean R f ≤ 1 := by
 rw [finiteCosineMean_eq_one_sub R hR f]
 have h := div_nonneg (finiteSineEnergy_nonneg R f) (Nat.cast_nonneg (α := ℝ) R.card)
 linarith
theorem finiteCosineMean_pow_le (R : Finset ℕ) (hR : R.Nonempty) (f : ℕ → ℝ) (t : ℕ) :
   finiteCosineMean R f ^ t ≤
     Real.exp (-(t : ℝ) * finiteSineEnergy R f / R.card) := by
 have h : finiteCosineMean R f ≤ Real.exp (-(finiteSineEnergy R f / R.card)) := by
   rw [finiteCosineMean_eq_one_sub R hR f]
   exact Real.one_sub_le_exp_neg _
 calc
   _ ≤ Real.exp (-(finiteSineEnergy R f / R.card)) ^ t :=
     pow_le_pow_left₀ (finiteCosineMean_nonneg R f) h t
   _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
theorem finiteCosineMean_pow_le_of_energy (R : Finset ℕ) (hR : R.Nonempty)
   (f : ℕ → ℝ) (t : ℕ) (H : ℝ) (hH : H ≤ finiteSineEnergy R f) :
   finiteCosineMean R f ^ t ≤ Real.exp (-(t : ℝ) * H / R.card) := by
 refine (finiteCosineMean_pow_le R hR f t).trans (Real.exp_le_exp.mpr ?_)
 have hM : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
 exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonpos_left hH (neg_nonpos.mpr (Nat.cast_nonneg _))) hM
theorem sum_cosineMean_pow_le_of_energy (R S : Finset ℕ) (hR : R.Nonempty)
   (f : ℕ → ℕ → ℝ) (t : ℕ) (H : ℝ)
   (hH : ∀ h ∈ S, H ≤ finiteSineEnergy R (f h)) :
   (∑ h ∈ S, finiteCosineMean R (f h) ^ t) ≤
     S.card * Real.exp (-(t : ℝ) * H / R.card) := by
 calc
   _ ≤ ∑ _h ∈ S, Real.exp (-(t : ℝ) * H / R.card) :=
     Finset.sum_le_sum (fun h hh => finiteCosineMean_pow_le_of_energy R hR (f h) t H (hH h hh))
   _ = _ := by simp
end E

namespace E
theorem finiteSineEnergy_range (f : ℕ → ℝ) (V : ℕ) :
   finiteSineEnergy (Finset.range V) f = sineEnergy f V := rfl
theorem finiteSineEnergy_mono (R S : Finset ℕ) (hRS : R ⊆ S) (f : ℕ → ℝ) :
   finiteSineEnergy R f ≤ finiteSineEnergy S f :=
 Finset.sum_le_sum_of_subset_of_nonneg hRS (fun _ _ _ => sq_nonneg _)
theorem finiteSineEnergy_le_add_missing (R S : Finset ℕ) (f : ℕ → ℝ) :
   finiteSineEnergy S f ≤ finiteSineEnergy R f + (S \ R).card := by
 classical
 let A := S ∩ R
 have hAS : A ⊆ S := Finset.inter_subset_left
 have hAR : A ⊆ R := Finset.inter_subset_right
 have hdiff : S \ A = S \ R := by ext n; simp [A]
 have hsplit : finiteSineEnergy (S \ A) f + finiteSineEnergy A f =
     finiteSineEnergy S f := Finset.sum_sdiff hAS
 rw [hdiff] at hsplit
 have hbound := add_le_add (finiteSineEnergy_le_card (S \ R) f)
   (finiteSineEnergy_mono A R hAR f)
 linarith
theorem prefixEnergy_le_population_add_missing (R : Finset ℕ) (f : ℕ → ℝ) (V : ℕ) :
   sineEnergy f V ≤ finiteSineEnergy R f + ((Finset.range V) \ R).card :=
 finiteSineEnergy_le_add_missing R (Finset.range V) f
theorem populationEnergy_ge_prefix_sub_missing (R : Finset ℕ) (f : ℕ → ℝ)
   (V : ℕ) (D H : ℝ) (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hprefix : H ≤ sineEnergy f V) :
   H - D ≤ finiteSineEnergy R f := by
 have h := prefixEnergy_le_population_add_missing R f V
 linarith
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem sin_square_sub_integer (x : ℝ) (z : ℤ) :
   Real.sin (Real.pi * (x - z)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
 have harg : Real.pi * (x - z) = Real.pi * x - (z : ℝ) * Real.pi := by ring
 rw [harg, Real.sin_sub_int_mul_pi, mul_pow]
 have hs : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
   change (((-1 : ℝ) ^ z) ^ (2 : ℤ)) = 1
   rw [← zpow_mul, Int.mul_comm z 2, zpow_mul]
   norm_num
 rw [hs, one_mul]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem sine_square_lower_on_phase_window (x : ℝ) (z : ℤ)
   (hl : (z : ℝ) + 1 / 8 ≤ x) (hu : x ≤ (z : ℝ) + 1 / 4) :
   (1 : ℝ) / 16 ≤ Real.sin (Real.pi * x) ^ 2 := by
 let y := x - z
 have hy0 : 0 ≤ y := by dsimp only [y]; linarith
 have hy : y ≤ 1 / 4 := by dsimp only [y]; linarith
 have hyL : 1 / 8 ≤ y := by dsimp only [y]; linarith
 have hangle : |Real.pi * y| ≤ Real.pi / 2 := by
   rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy0)]
   nlinarith [Real.pi_pos]
 have hs := Real.mul_abs_le_abs_sin hangle
 have hscale : 2 / Real.pi * |Real.pi * y| = 2 * y := by
   rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy0)]
   field_simp
 rw [hscale] at hs
 have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * y) hs 2
 rw [sq_abs] at hsq
 have hp := sin_square_sub_integer x z
 change Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * x) ^ 2 at hp
 have hyL2 : (1 : ℝ) / 4 ≤ 2 * y := by linarith only [hyL]
 have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hyL2 2
 norm_num at hlo
 exact hp ▸ hlo.trans hsq
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem finiteSineEnergy_phase_window_lower (R : Finset ℕ) (f : ℕ → ℝ)
   (z : ℤ) (hphase : ∀ n ∈ R, (z : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z : ℝ) + 1 / 4) :
   (R.card : ℝ) / 16 ≤ finiteSineEnergy R f := by
 calc
   _ = ∑ _n ∈ R, (1 : ℝ) / 16 := by simp [div_eq_mul_inv]
   _ ≤ _ := Finset.sum_le_sum (fun n hn =>
     sine_square_lower_on_phase_window (f n) z (hphase n hn).1 (hphase n hn).2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem naturalWindow_energy_lower (R : Finset ℕ) (f : ℕ → ℝ) (a b : ℝ)
   (ha : 0 ≤ a) (hlen : 2 ≤ b - a) (hsub : naturalWindow a b ⊆ R)
   (z : ℤ) (hphase : ∀ n ∈ naturalWindow a b,
     (z : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z : ℝ) + 1 / 4) :
   (b - a) / 32 ≤ finiteSineEnergy R f := by
 have hc := naturalWindow_card_half_length a b ha hlen
 have he := finiteSineEnergy_phase_window_lower (naturalWindow a b) f z hphase
 have hm := finiteSineEnergy_mono (naturalWindow a b) R hsub f
 linarith
end E

namespace E
theorem phaseWindows_pairwise_disjoint (J : Finset ℕ) (f : ℕ → ℝ)
   (a b : ℕ → ℝ) (z : ℕ → ℤ) (hz : Set.InjOn z (J : Set ℕ))
   (hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
     (z j : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z j : ℝ) + 1 / 4) :
   (J : Set ℕ).PairwiseDisjoint (fun j => naturalWindow (a j) (b j)) := by
 intro i hi j hj hij
 apply Finset.disjoint_left.mpr
 intro n hni hnj
 have hiB := hphase i hi n hni
 have hjB := hphase j hj n hnj
 have hne : z i ≠ z j := fun he => hij (hz hi hj he)
 have hsep : z i + 1 ≤ z j ∨ z j + 1 ≤ z i := by omega
 rcases hsep with hsep | hsep
 · have hR : (z i : ℝ) + 1 ≤ z j := by exact_mod_cast hsep
   linarith
 · have hR : (z j : ℝ) + 1 ≤ z i := by exact_mod_cast hsep
   linarith
theorem stacked_naturalWindow_energy_lower (R J : Finset ℕ) (f : ℕ → ℝ)
   (a b : ℕ → ℝ) (z : ℕ → ℤ) (hz : Set.InjOn z (J : Set ℕ))
   (ha : ∀ j ∈ J, 0 ≤ a j) (hlen : ∀ j ∈ J, 2 ≤ b j - a j)
   (hsub : ∀ j ∈ J, naturalWindow (a j) (b j) ⊆ R)
   (hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
     (z j : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z j : ℝ) + 1 / 4) :
   (∑ j ∈ J, (b j - a j)) / 32 ≤ finiteSineEnergy R f := by
 have hdisj := phaseWindows_pairwise_disjoint J f a b z hz hphase
 have hsum : (∑ j ∈ J, finiteSineEnergy (naturalWindow (a j) (b j)) f) =
     finiteSineEnergy (J.biUnion (fun j => naturalWindow (a j) (b j))) f := by
   unfold finiteSineEnergy
   rw [Finset.sum_biUnion hdisj]
 have hu : J.biUnion (fun j => naturalWindow (a j) (b j)) ⊆ R := by
   intro n hn
   obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
   exact hsub j hj hnj
 calc
   _ = ∑ j ∈ J, (b j - a j) / 32 := by rw [Finset.sum_div]
   _ ≤ ∑ j ∈ J, finiteSineEnergy (naturalWindow (a j) (b j)) f :=
     Finset.sum_le_sum (fun j hj => naturalWindow_energy_lower _ f (a j) (b j)
       (ha j hj) (hlen j hj) (fun _ h => h) (z j) (hphase j hj))
   _ = _ := hsum
   _ ≤ _ := finiteSineEnergy_mono _ R hu f
end E

namespace E
theorem rpow_increment_lower (x y p : ℝ) (hx : 0 < x) (hxy : x < y)
   (hy : 1 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
   p * (y - x) / y ≤ y ^ p - x ^ p := by
 have hy0 : 0 < y := hx.trans hxy
 have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le hy0.le hxy
   (Real.hasDerivAt_rpow_const (Or.inl hy0.ne'))
 rw [slope_def_field] at hs
 have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
 have hyPow : 1 ≤ y ^ p := Real.one_le_rpow hy hp0
 have hc : p / y ≤ p * y ^ (p - 1) := by
   rw [Real.rpow_sub_one hy0.ne']
   calc
     p / y = p * (1 / y) := by ring
     _ ≤ p * (y ^ p / y) := mul_le_mul_of_nonneg_left
       (div_le_div_of_nonneg_right hyPow hy0.le) hp0
 calc
   p * (y - x) / y = (p / y) * (y - x) := by ring
   _ ≤ (p * y ^ (p - 1)) * (y - x) :=
     mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy.le)
   _ ≤ _ := hm
noncomputable def powerWindowLower (r : ℝ) (k j : ℕ) : ℝ :=
 r * ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹)
noncomputable def powerWindowUpper (r : ℝ) (k j : ℕ) : ℝ :=
 r * ((j : ℝ) + 1 / 4) ^ ((k : ℝ)⁻¹)
theorem powerWindowLower_nonneg (r : ℝ) (hr : 0 ≤ r) (k j : ℕ) :
   0 ≤ powerWindowLower r k j := by
 unfold powerWindowLower
 positivity
theorem powerWindow_length_lower (r : ℝ) (hr : 0 ≤ r) (k j : ℕ)
   (hk : 0 < k) (hj : 1 ≤ j) :
   r / (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤
     powerWindowUpper r k j - powerWindowLower r k j := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
 let p := (k : ℝ)⁻¹
 let x := (j : ℝ) + 1 / 8
 let y := (j : ℝ) + 1 / 4
 have hp0 : 0 ≤ p := by dsimp only [p]; positivity
 have hp1 : p ≤ 1 := by dsimp only [p]; exact inv_le_one_of_one_le₀ hk1
 have hinc := rpow_increment_lower x y p (by dsimp only [x]; positivity)
   (by dsimp only [x, y]; linarith) (by dsimp only [y]; linarith) hp0 hp1
 have hd : 0 < 8 * (k : ℝ) * ((j : ℝ) + 1 / 4) := by positivity
 have hden : 8 * (k : ℝ) * ((j : ℝ) + 1 / 4) ≤
     8 * (k : ℝ) * ((j : ℝ) + 1) := by nlinarith
 have hrat : 1 / (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤ p * (y - x) / y := by
   calc
     _ ≤ 1 / (8 * (k : ℝ) * ((j : ℝ) + 1 / 4)) :=
       div_le_div_of_nonneg_left (by norm_num) hd hden
     _ = _ := by dsimp only [p, x, y]; field_simp; ring
 have hm := mul_le_mul_of_nonneg_left (hrat.trans hinc) hr
 simpa only [powerWindowUpper, powerWindowLower, mul_sub, mul_one_div] using hm
theorem powerWindow_phase (r : ℝ) (hr : 0 < r) (k j n : ℕ) (hk : 0 < k)
   (hn : n ∈ naturalWindow (powerWindowLower r k j) (powerWindowUpper r k j)) :
   (j : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧
     ((n : ℝ) / r) ^ k ≤ (j : ℝ) + 1 / 4 := by
 have hb : 0 ≤ powerWindowUpper r k j := by unfold powerWindowUpper; positivity
 obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
 have hlo : ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹) ≤ (n : ℝ) / r :=
   (le_div_iff₀ hr).mpr (by simpa only [powerWindowLower, mul_comm] using hl)
 have hup : (n : ℝ) / r ≤ ((j : ℝ) + 1 / 4) ^ ((k : ℝ)⁻¹) :=
   (div_le_iff₀ hr).mpr (by simpa only [powerWindowUpper, mul_comm] using hu)
 have hlo' := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hlo k
 have hup' := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) / r by positivity) hup k
 rw [Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hk)] at hlo' hup'
 exact ⟨hlo', hup'⟩
end E

namespace E
theorem unit_rpow_tangent (x p : ℝ) (hx : 0 < x) (hx1 : x < 1)
   (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ 1 - p * (1 - x) := by
 have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le (by norm_num) hx1
   (Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0)))
 simp only [Real.one_rpow, mul_one, slope_def_field] at hs
 have hm := (le_div_iff₀ (sub_pos.mpr hx1)).mp hs
 linarith
theorem quarter_rt_le_one_sub_inv (k : ℕ) (hk : 20 ≤ k) :
   (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ 1 - (k : ℝ)⁻¹ := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hk0 : (0 : ℝ) < k := by linarith
 let p := (k : ℝ)⁻¹
 have hp0 : 0 ≤ p := by dsimp only [p]; positivity
 have hp20 : p ≤ 1 / 20 := by
   dsimp only [p]
   exact (inv_le_comm₀ hk0 (by norm_num)).mpr (by simpa only [one_div, inv_inv] using hkR)
 have hp1 : p ≤ 1 := by linarith
 have hb : (1 / 4 : ℝ) ≤ (13 / 20 : ℝ) ^ 3 := by norm_num
 have hroot := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hb hp0
 rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 13 / 20)] at hroot
 have ht := unit_rpow_tangent (13 / 20) p (by norm_num) (by norm_num) hp0 hp1
 have ht3 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ht 3
 have hp2 : p ^ 2 ≤ p / 20 := by
   have hm := mul_le_mul_of_nonneg_left hp20 hp0
   nlinarith only [hm]
 have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 _
 have hb3 : (1 - p * (1 - 13 / 20)) ^ 3 ≤ 1 - p := by
   nlinarith only [hp0, hp2, hp3]
 exact hroot.trans (ht3.trans hb3)
end E

namespace E
def unreservedEndpoint (N k : ℕ) : ℕ := N - N / k
def unreservedPopulation (N k : ℕ) : Finset ℕ :=
 Finset.Icc 1 (unreservedEndpoint N k) \ Finset.Icc 2 257
theorem mem_unreservedPopulation (N k n : ℕ) :
   n ∈ unreservedPopulation N k ↔ n ≤ unreservedEndpoint N k ∧ (n = 1 ∨ 258 ≤ n) := by
 simp only [unreservedPopulation, Finset.mem_sdiff, Finset.mem_Icc]
 omega
theorem unreservedEndpoint_cast (N k : ℕ) :
   (unreservedEndpoint N k : ℝ) = (N : ℝ) - ((N / k : ℕ) : ℝ) := by
 exact Nat.cast_sub (Nat.div_le_self N k)
theorem unreservedEndpoint_ge_three_quarters (N k : ℕ) (hk : 4 ≤ k) :
   3 * (N : ℝ) / 4 ≤ unreservedEndpoint N k := by
 have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
 have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
 have hratio : (N : ℝ) / k ≤ (N : ℝ) / 4 :=
   div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hkR
 rw [unreservedEndpoint_cast]
 linarith
theorem quarter_rt_endpoint_le (N k : ℕ) (hk : 20 ≤ k) :
   (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ unreservedEndpoint N k := by
 have hroot := mul_le_mul_of_nonneg_left (quarter_rt_le_one_sub_inv k hk) (Nat.cast_nonneg N)
 have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
 calc
   _ ≤ (N : ℝ) * (1 - (k : ℝ)⁻¹) := hroot
   _ = (N : ℝ) - (N : ℝ) / k := by ring
   _ ≤ (N : ℝ) - ((N / k : ℕ) : ℝ) := by linarith
   _ = _ := (unreservedEndpoint_cast N k).symm
theorem unreservedPopulation_contains_band (N k : ℕ) :
   Finset.Icc 258 (unreservedEndpoint N k) ⊆ unreservedPopulation N k := by
 intro n hn
 obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
 exact (mem_unreservedPopulation N k n).mpr ⟨hu, Or.inr hl⟩
theorem unreservedPopulation_nonempty (N k : ℕ) (hU : 1 ≤ unreservedEndpoint N k) :
   (unreservedPopulation N k).Nonempty :=
 ⟨1, (mem_unreservedPopulation N k 1).mpr ⟨hU, Or.inl rfl⟩⟩
theorem unreservedPopulation_missing_le (N k V : ℕ) (hV : V ≤ unreservedEndpoint N k + 1) :
   ((Finset.range V) \ unreservedPopulation N k).card ≤ 257 := by
 have hsub : (Finset.range V) \ unreservedPopulation N k ⊆ (Finset.range 258).erase 1 := by
   intro n hn
   obtain ⟨hnV, hnR⟩ := Finset.mem_sdiff.mp hn
   have hnV' := Finset.mem_range.mp hnV
   rw [mem_unreservedPopulation] at hnR
   apply Finset.mem_erase.mpr
   constructor
   · omega
   · apply Finset.mem_range.mpr
     omega
 have hc := Finset.card_le_card hsub
 simpa using hc
end E

namespace E
theorem rpow_increment_lower_small (x y p : ℝ) (hx : 0 < x) (hxy : x < y)
   (hy : y ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
   p * (y - x) ≤ y ^ p - x ^ p := by
 have hy0 : 0 < y := hx.trans hxy
 have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le hy0.le hxy
   (Real.hasDerivAt_rpow_const (Or.inl hy0.ne'))
 rw [slope_def_field] at hs
 have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
 have hyPow : 1 ≤ y ^ (p - 1) :=
   Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy (by linarith)
 have hc := mul_le_mul_of_nonneg_left hyPow hp0
 have hc' := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy.le)
 nlinarith only [hm, hc']
theorem firstPowerWindow_length_lower (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
   r / (8 * (k : ℝ)) ≤ powerWindowUpper r k 0 - powerWindowLower r k 0 := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have h := rpow_increment_lower_small (1 / 8) (1 / 4) ((k : ℝ)⁻¹)
   (by norm_num) (by norm_num) (by norm_num) (by positivity) (inv_le_one_of_one_le₀ hk1)
 have hm := mul_le_mul_of_nonneg_left h hr
 simp only [powerWindowUpper, powerWindowLower, Nat.cast_zero, zero_add]
 convert hm using 1 <;> ring
theorem firstPowerWindow_lower_ge (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
   r / 8 ≤ powerWindowLower r k 0 := by
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hp : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ ((k : ℝ)⁻¹) := by
   have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 8)
     (by norm_num : (1 / 8 : ℝ) ≤ 1) (inv_le_one_of_one_le₀ hk1)
   simpa only [Real.rpow_one] using h
 have hm := mul_le_mul_of_nonneg_left hp hr
 simpa only [powerWindowLower, Nat.cast_zero, zero_add, mul_one_div] using hm
theorem firstPowerWindow_energy_lower (R : Finset ℕ) (A U k : ℕ) (hk : 0 < k)
   (r : ℝ) (hr : 0 < r) (hsize : 16 * (k : ℝ) ≤ r)
   (hA : (A : ℝ) ≤ r / 8) (hU : r * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
   (hpopulation : Finset.Icc A U ⊆ R) :
   r / (256 * (k : ℝ)) ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hlen := firstPowerWindow_length_lower r hr.le k hk
 have hlen2 : 2 ≤ powerWindowUpper r k 0 - powerWindowLower r k 0 := by
   have hd : 0 < 8 * (k : ℝ) := by positivity
   have h : 2 ≤ r / (8 * (k : ℝ)) := (le_div_iff₀ hd).mpr (by linarith)
   exact h.trans hlen
 have hsub : naturalWindow (powerWindowLower r k 0) (powerWindowUpper r k 0) ⊆ R := by
   intro n hn
   have hb : 0 ≤ powerWindowUpper r k 0 := by unfold powerWindowUpper; positivity
   obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
   have hnA : (A : ℝ) ≤ n := hA.trans ((firstPowerWindow_lower_ge r hr.le k hk).trans hl)
   have hnU : (n : ℝ) ≤ U := by
     have htop : powerWindowUpper r k 0 ≤ U := by
       simpa only [powerWindowUpper, Nat.cast_zero, zero_add] using hU
     exact hu.trans htop
   exact hpopulation (Finset.mem_Icc.mpr ⟨by exact_mod_cast hnA, by exact_mod_cast hnU⟩)
 have hphase : ∀ n ∈ naturalWindow (powerWindowLower r k 0) (powerWindowUpper r k 0),
     (0 : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧ ((n : ℝ) / r) ^ k ≤ 0 + 1 / 4 := by
   intro n hn
   simpa only [Nat.cast_zero] using powerWindow_phase r hr k 0 n hk hn
 have he := naturalWindow_energy_lower R (fun n => ((n : ℝ) / r) ^ k)
   (powerWindowLower r k 0) (powerWindowUpper r k 0)
   (powerWindowLower_nonneg r hr.le k 0) hlen2 hsub 0 (by simpa only [Int.cast_zero] using hphase)
 have hd := div_le_div_of_nonneg_right hlen (by norm_num : (0 : ℝ) ≤ 32)
 have hf := hd.trans he
 convert hf using 1
 ring
theorem large_scale_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
   (r : ℝ) (hrN : (N : ℝ) / 2 ≤ r) (hrtop : r ≤ N)
   (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
   (hU : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
   (hpopulation : Finset.Icc A U ⊆ R) :
   (N : ℝ) / (512 * (k : ℝ)) ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hr : 0 < r := by linarith
 have hsize : 16 * (k : ℝ) ≤ r := by linarith
 have hA : (A : ℝ) ≤ r / 8 := by linarith
 have htop : r * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U :=
   (mul_le_mul_of_nonneg_right hrtop (Real.rpow_nonneg (by norm_num) _)).trans hU
 have he := firstPowerWindow_energy_lower R A U k hk r hr hsize hA htop hpopulation
 have hcmp : (N : ℝ) / (512 * (k : ℝ)) ≤ r / (256 * (k : ℝ)) := by
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   nlinarith only [hrN, hkR]
 exact hcmp.trans he
end E

namespace E
theorem powerWindowLower_ge_scale (r : ℝ) (hr : 0 ≤ r) (k j : ℕ) (hj : 1 ≤ j) :
   r ≤ powerWindowLower r k j := by
 have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
 have hp : 1 ≤ ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹) :=
   Real.one_le_rpow (by linarith) (by positivity)
 simpa only [powerWindowLower, mul_one] using mul_le_mul_of_nonneg_left hp hr
theorem powerWindowUpper_le_bound (r : ℝ) (hr : 0 ≤ r) (k j Y : ℕ) (hjY : j ≤ Y) :
   powerWindowUpper r k j ≤ r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) := by
 have hjYR : (j : ℝ) ≤ Y := by exact_mod_cast hjY
 exact mul_le_mul_of_nonneg_left
   (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hr
theorem powerWindow_subset_population (R : Finset ℕ) (A U k j Y : ℕ)
   (r : ℝ) (hr : 0 ≤ r) (hj : 1 ≤ j) (hjY : j ≤ Y)
   (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
   (hpopulation : Finset.Icc A U ⊆ R) :
   naturalWindow (powerWindowLower r k j) (powerWindowUpper r k j) ⊆ R := by
 intro n hn
 have hb : 0 ≤ powerWindowUpper r k j := by unfold powerWindowUpper; positivity
 obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
 have hnA : (A : ℝ) ≤ n := hA.trans ((powerWindowLower_ge_scale r hr k j hj).trans hl)
 have hnU : (n : ℝ) ≤ U := hu.trans ((powerWindowUpper_le_bound r hr k j Y hjY).trans hU)
 apply hpopulation
 exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hnA, by exact_mod_cast hnU⟩
theorem powerWindow_length_ge_two (r : ℝ) (hr : 0 ≤ r) (k j Y : ℕ)
   (hk : 0 < k) (hj : 1 ≤ j) (hjY : j ≤ Y)
   (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r) :
   2 ≤ powerWindowUpper r k j - powerWindowLower r k j := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hjYR : (j : ℝ) ≤ Y := by exact_mod_cast hjY
 have hd : 0 < 8 * (k : ℝ) * ((j : ℝ) + 1) := by positivity
 have hn : 2 * (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤ r := by nlinarith
 exact ((le_div_iff₀ hd).mpr hn).trans (powerWindow_length_lower r hr k j hk hj)
theorem powerWindows_energy_lower (R : Finset ℕ) (A U k Y : ℕ) (hk : 0 < k)
   (r : ℝ) (hr : 0 < r)
   (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r)
   (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
   (hpopulation : Finset.Icc A U ⊆ R) :
   r / (256 * (k : ℝ)) * (∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1)) ≤
     finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 let J := Finset.Icc 1 Y
 let a := powerWindowLower r k
 let b := powerWindowUpper r k
 let z := fun j : ℕ => (j : ℤ)
 have hz : Set.InjOn z (J : Set ℕ) := by
   intro i _ j _ hij
   change (i : ℤ) = (j : ℤ) at hij
   exact_mod_cast hij
 have hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
     (z j : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧
     ((n : ℝ) / r) ^ k ≤ (z j : ℝ) + 1 / 4 := by
   intro j _ n hn
   simpa only [z, Int.cast_natCast] using powerWindow_phase r hr k j n hk hn
 have henergy := stacked_naturalWindow_energy_lower R J (fun n => ((n : ℝ) / r) ^ k)
   a b z hz (fun j _ => powerWindowLower_nonneg r hr.le k j)
   (fun j hj => powerWindow_length_ge_two r hr.le k j Y hk
     (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hsize)
   (fun j hj => powerWindow_subset_population R A U k j Y r hr.le
     (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hA hU hpopulation) hphase
 have hsum : r / (8 * (k : ℝ)) * (∑ j ∈ J, 1 / ((j : ℝ) + 1)) ≤
     ∑ j ∈ J, (b j - a j) := by
   calc
     _ = ∑ j ∈ J, r / (8 * (k : ℝ) * ((j : ℝ) + 1)) := by
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro j _
       rw [div_mul_div_comm, mul_one]
     _ ≤ _ := Finset.sum_le_sum (fun j hj => powerWindow_length_lower r hr.le k j hk
       (Finset.mem_Icc.mp hj).1)
 have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 32)
 have hfinal := hdiv.trans henergy
 convert hfinal using 1
 dsimp only [J]
 ring
end E

namespace E
theorem reciprocal_window_sum (Y : ℕ) :
   (∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1)) = (harmonic (Y + 1) : ℝ) - 1 := by
 induction Y with
 | zero => simp [harmonic]
 | succ Y ih =>
   rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ (Y + 1)]
   push_cast
   ring
theorem reciprocal_window_sum_log_lower (Y : ℕ) :
   Real.log ((Y : ℝ) + 2) - 1 ≤ ∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1) := by
 rw [reciprocal_window_sum]
 have h := log_add_one_le_harmonic (Y + 1)
 push_cast at h
 have he : (Y : ℝ) + 1 + 1 = (Y : ℝ) + 2 := by ring
 rw [he] at h
 linarith
theorem powerWindows_log_energy_lower (R : Finset ℕ) (A U k Y : ℕ) (hk : 0 < k)
   (r : ℝ) (hr : 0 < r)
   (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r)
   (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
   (hpopulation : Finset.Icc A U ⊆ R) :
   r / (256 * (k : ℝ)) * (Real.log ((Y : ℝ) + 2) - 1) ≤
     finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 exact (mul_le_mul_of_nonneg_left (reciprocal_window_sum_log_lower Y) (by positivity)).trans
   (powerWindows_energy_lower R A U k Y hk r hr hsize hA hU hpopulation)
end E

namespace E
noncomputable def stackWindowCount (r : ℝ) (k : ℕ) : ℕ := ⌊r / (1000 * (k : ℝ))⌋₊
theorem stackWindowCount_size (r : ℝ) (k : ℕ) (hk : 0 < k) (hr : 1000 * (k : ℝ) ≤ r) :
   16 * (k : ℝ) * ((stackWindowCount r k : ℝ) + 1) ≤ r := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hr0 : 0 ≤ r := by linarith
 have hfloor : (stackWindowCount r k : ℝ) ≤ r / (1000 * (k : ℝ)) :=
   Nat.floor_le (by positivity)
 have hm := (le_div_iff₀ (show 0 < 1000 * (k : ℝ) by positivity)).mp hfloor
 nlinarith
theorem stackWindowCount_le (r : ℝ) (k N : ℕ) (hk : 0 < k) (hr : 0 ≤ r)
   (hrN : r ≤ N) : stackWindowCount r k ≤ N := by
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hd : (1 : ℝ) ≤ 1000 * k := by linarith
 have hfloor : (stackWindowCount r k : ℝ) ≤ r / (1000 * (k : ℝ)) :=
   Nat.floor_le (by positivity)
 have h := hfloor.trans ((div_le_self hr hd).trans hrN)
 exact_mod_cast h
theorem stackWindowCount_log (r : ℝ) (k : ℕ) (hk : 0 < k) (hr : 0 < r) :
   Real.log (r / (1000 * (k : ℝ))) ≤ Real.log ((stackWindowCount r k : ℝ) + 2) := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hfloor : r / (1000 * (k : ℝ)) < (stackWindowCount r k : ℝ) + 1 :=
   Nat.lt_floor_add_one _
 exact Real.log_le_log (by positivity) (by linarith)
theorem middle_scale_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
   (r : ℝ) (hr : 1000 * (k : ℝ) ≤ r) (hrN : r ≤ (N : ℝ) / 2)
   (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
   (hU : 3 * (N : ℝ) / 4 ≤ U) (hA : (A : ℝ) ≤ r)
   (hpopulation : Finset.Icc A U ⊆ R) :
   r / (256 * (k : ℝ)) * (Real.log (r / (1000 * (k : ℝ))) - 1) ≤
     finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hr0 : 0 < r := by linarith
 have hYN := stackWindowCount_le r k N hk hr0.le (by linarith)
 have hrootY : ((stackWindowCount r k : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2 := by
   apply le_trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hroot
   exact_mod_cast Nat.add_le_add_right hYN 1
 have htop : r * ((stackWindowCount r k : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U := by
   have h := mul_le_mul_of_nonneg_left hrootY hr0.le
   nlinarith
 have he := powerWindows_log_energy_lower R A U k (stackWindowCount r k) hk r hr0
   (stackWindowCount_size r k hk hr) hA htop hpopulation
 have hl := stackWindowCount_log r k hk hr0
 have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hl 1)
   (show 0 ≤ r / (256 * (k : ℝ)) by positivity)
 exact hm.trans he
end E

namespace E
theorem sum_cosineMean_pow_split (R S A : Finset ℕ) (hR : R.Nonempty) (hAS : A ⊆ S)
   (f : ℕ → ℕ → ℝ) (t : ℕ) (Hhigh Hlow : ℝ)
   (hhigh : ∀ h ∈ S \ A, Hhigh ≤ finiteSineEnergy R (f h))
   (hlow : ∀ h ∈ A, Hlow ≤ finiteSineEnergy R (f h)) :
   (∑ h ∈ S, finiteCosineMean R (f h) ^ t) ≤
     S.card * Real.exp (-(t : ℝ) * Hhigh / R.card) +
     A.card * Real.exp (-(t : ℝ) * Hlow / R.card) := by
 classical
 have hsplit : (∑ h ∈ S \ A, finiteCosineMean R (f h) ^ t) +
     (∑ h ∈ A, finiteCosineMean R (f h) ^ t) =
     ∑ h ∈ S, finiteCosineMean R (f h) ^ t := Finset.sum_sdiff hAS
 calc
   _ = (∑ h ∈ S \ A, finiteCosineMean R (f h) ^ t) +
       (∑ h ∈ A, finiteCosineMean R (f h) ^ t) := hsplit.symm
   _ ≤ (S \ A).card * Real.exp (-(t : ℝ) * Hhigh / R.card) +
       A.card * Real.exp (-(t : ℝ) * Hlow / R.card) := add_le_add (sum_cosineMean_pow_le_of_energy R (S \ A) hR f t Hhigh hhigh)
       (sum_cosineMean_pow_le_of_energy R A hR f t Hlow hlow)
   _ ≤ _ := by
     have hc : (((S \ A).card : ℕ) : ℝ) ≤ S.card := by
       exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : S \ A ⊆ S)
     exact add_le_add (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)) le_rfl
def nonzeroFrequencies (q : ℕ) : Finset ℕ := (Finset.range q).erase 0
noncomputable def powerCollisionSum (R : Finset ℕ) (k q t : ℕ) : ℝ :=
 ∑ h ∈ nonzeroFrequencies q,
   finiteCosineMean R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) ^ t
theorem mem_nonzeroFrequencies (q h : ℕ) :
   h ∈ nonzeroFrequencies q ↔ h ≠ 0 ∧ h < q := by
 simp only [nonzeroFrequencies, Finset.mem_erase, Finset.mem_range]
theorem card_nonzeroFrequencies_le (q : ℕ) : (nonzeroFrequencies q).card ≤ q := by
 exact (Finset.card_le_card (Finset.erase_subset 0 (Finset.range q))).trans_eq (Finset.card_range q)
theorem powerCollisionSum_nonneg (R : Finset ℕ) (k q t : ℕ) :
   0 ≤ powerCollisionSum R k q t :=
 Finset.sum_nonneg (fun _ _ => pow_nonneg (finiteCosineMean_nonneg _ _) _)
end E

namespace E
def smallNumeratorFrequencies (q A : ℕ) : Finset ℕ :=
 (nonzeroFrequencies q).filter (fun h => min h (q - h) ≤ A)
theorem mem_smallNumeratorFrequencies (q A h : ℕ) :
   h ∈ smallNumeratorFrequencies q A ↔ h ≠ 0 ∧ h < q ∧ min h (q - h) ≤ A := by
 simp only [smallNumeratorFrequencies, Finset.mem_filter, mem_nonzeroFrequencies]
 tauto
theorem card_smallNumeratorFrequencies_le (q A : ℕ) :
   (smallNumeratorFrequencies q A).card ≤ 2 * A := by
 have hsub : smallNumeratorFrequencies q A ⊆
     Finset.Icc 1 A ∪ (Finset.Icc 1 A).image (fun a => q - a) := by
   intro h hh
   obtain ⟨hn, hq, hmin⟩ := (mem_smallNumeratorFrequencies q A h).mp hh
   rcases min_le_iff.mp hmin with ha | hb
   · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, ha⟩)
   · apply Finset.mem_union_right
     apply Finset.mem_image.mpr
     exact ⟨q - h, Finset.mem_Icc.mpr ⟨by omega, hb⟩, by omega⟩
 calc
   _ ≤ (Finset.Icc 1 A ∪ (Finset.Icc 1 A).image (fun a => q - a)).card :=
     Finset.card_le_card hsub
   _ ≤ (Finset.Icc 1 A).card + ((Finset.Icc 1 A).image (fun a => q - a)).card :=
     Finset.card_union_le _ _
   _ ≤ (Finset.Icc 1 A).card + (Finset.Icc 1 A).card :=
     Nat.add_le_add_left Finset.card_image_le _
   _ = 2 * A := by simp [Nat.card_Icc]; omega
theorem near_integer_implies_small_numerator (q h : ℕ) (hq : 0 < q) (hh : h < q)
   (r : ℝ) (z : ℤ) (hnear : |(h : ℝ) / q - z| ≤ r) :
   min h (q - h) ≤ ⌊(q : ℝ) * r⌋₊ := by
 have hqR : (0 : ℝ) < q := by exact_mod_cast hq
 have hb := abs_le.mp hnear
 rcases le_or_gt z 0 with hz | hz
 · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
   have hs : (h : ℝ) ≤ (q : ℝ) * r := by
     have ht : (h : ℝ) / q ≤ r := by linarith
     have := (div_le_iff₀ hqR).mp ht
     nlinarith
   exact (min_le_left _ _).trans (Nat.le_floor hs)
 · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
   have hs : ((q - h : ℕ) : ℝ) ≤ (q : ℝ) * r := by
     rw [Nat.cast_sub hh.le]
     have ht : 1 - (h : ℝ) / q ≤ r := by linarith
     have ht' : (q : ℝ) - h ≤ r * q := by
       have := (le_div_iff₀ hqR).mp (show 1 - r ≤ (h : ℝ) / q by linarith)
       nlinarith
     nlinarith
   exact (min_le_right _ _).trans (Nat.le_floor hs)
theorem nonzero_integerArcs_subset_smallNumerators (q : ℕ) (hq : 0 < q) (r : ℝ) :
   nonzeroFrequencies q ∩ commonRationalArcs q 1 r ⊆
     smallNumeratorFrequencies q ⌊(q : ℝ) * r⌋₊ := by
 intro h hh
 obtain ⟨hhS, hhA⟩ := Finset.mem_inter.mp hh
 obtain ⟨hn, hhq⟩ := (mem_nonzeroFrequencies q h).mp hhS
 change h ∈ (centerNumerators 1).biUnion (fun z => gridNear q ((z : ℝ) / (1 : ℕ)) r) at hhA
 obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hhA
 have hz' : h < q ∧ |(h : ℝ) / q - (z : ℝ) / ((1 : ℕ) : ℝ)| ≤ r :=
   (mem_gridNear q h ((z : ℝ) / ((1 : ℕ) : ℝ)) r).mp hz
 have hnear : |(h : ℝ) / q - (z : ℝ)| ≤ r := by
   simpa only [Nat.cast_one, div_one] using hz'.2
 exact (mem_smallNumeratorFrequencies q _ h).mpr
   ⟨hn, hhq, near_integer_implies_small_numerator q h hq hhq r z hnear⟩
theorem card_nonzero_integerArcs_le (q : ℕ) (hq : 0 < q) (r : ℝ) :
   (nonzeroFrequencies q ∩ commonRationalArcs q 1 r).card ≤ 2 * ⌊(q : ℝ) * r⌋₊ :=
 (Finset.card_le_card (nonzero_integerArcs_subset_smallNumerators q hq r)).trans
   (card_smallNumeratorFrequencies_le q _)
end E

namespace E
noncomputable def positivePhaseScale (q h k : ℕ) : ℝ :=
 ((q : ℝ) / h) ^ ((k : ℝ)⁻¹)
theorem positivePhaseScale_pos (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) :
   0 < positivePhaseScale q h k := by
 unfold positivePhaseScale
 apply Real.rpow_pos_of_pos
 positivity
theorem positivePhaseScale_pow (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
   positivePhaseScale q h k ^ k = (q : ℝ) / h := by
 unfold positivePhaseScale
 exact Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hk)
theorem power_phase_eq_scaled (q h k n : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
   (h : ℝ) / q * (n : ℝ) ^ k = ((n : ℝ) / positivePhaseScale q h k) ^ k := by
 have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
 have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
 rw [div_pow, positivePhaseScale_pow q h k hq hh hk]
 field_simp
theorem finiteSineEnergy_eq_scaled (R : Finset ℕ) (q h k : ℕ)
   (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
   finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) =
     finiteSineEnergy R (fun n => ((n : ℝ) / positivePhaseScale q h k) ^ k) := by
 unfold finiteSineEnergy
 apply Finset.sum_congr rfl
 intro n _
 dsimp only
 rw [power_phase_eq_scaled q h k n hq hh hk]
theorem sine_square_complement_numerator (q h k n : ℕ) (hq : 0 < q) (hh : h ≤ q) :
   Real.sin (Real.pi * ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k) ^ 2 =
     Real.sin (Real.pi * (h : ℝ) / q * (n : ℝ) ^ k) ^ 2 := by
 have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
 let x := (h : ℝ) / q * (n : ℝ) ^ k
 let z : ℤ := (n ^ k : ℕ)
 have harg : Real.pi * ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k =
     -(Real.pi * (x - (z : ℝ))) := by
   dsimp only [x, z]
   rw [Nat.cast_sub hh, Int.cast_natCast, Nat.cast_pow]
   field_simp
   ring
 rw [harg, Real.sin_neg, neg_sq, sin_square_sub_integer]
 dsimp only [x]
 congr 2
 ring
theorem finiteSineEnergy_complement_numerator (R : Finset ℕ) (q h k : ℕ)
   (hq : 0 < q) (hh : h ≤ q) :
   finiteSineEnergy R (fun n => ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k) =
     finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
 unfold finiteSineEnergy
 apply Finset.sum_congr rfl
 intro n _
 simpa only [mul_div_assoc, mul_assoc] using sine_square_complement_numerator q h k n hq hh
theorem finiteSineEnergy_min_numerator (R : Finset ℕ) (q h k : ℕ)
   (hq : 0 < q) (hh : h ≤ q) :
   finiteSineEnergy R (fun n => ((min h (q - h) : ℕ) : ℝ) / q * (n : ℝ) ^ k) =
     finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
 by_cases he : h ≤ q - h
 · simp only [min_eq_left he]
 · rw [min_eq_right (le_of_not_ge he)]
   exact finiteSineEnergy_complement_numerator R q h k hq hh
end E

namespace E
theorem positivePhaseScale_ge (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k)
   (s : ℝ) (hs : 0 ≤ s) (hbudget : (h : ℝ) * s ^ k ≤ q) :
   s ≤ positivePhaseScale q h k := by
 have hhR : (0 : ℝ) < h := by exact_mod_cast hh
 apply (pow_le_pow_iff_left₀ hs (positivePhaseScale_pos q h k hq hh).le (Nat.ne_of_gt hk)).mp
 rw [positivePhaseScale_pow q h k hq hh hk]
 exact (le_div_iff₀ hhR).mpr (by nlinarith only [hbudget])
theorem positivePhaseScale_le (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k)
   (s : ℝ) (hs : 0 ≤ s) (hbudget : (q : ℝ) ≤ h * s ^ k) :
   positivePhaseScale q h k ≤ s := by
 have hhR : (0 : ℝ) < h := by exact_mod_cast hh
 apply (pow_le_pow_iff_left₀ (positivePhaseScale_pos q h k hq hh).le hs (Nat.ne_of_gt hk)).mp
 rw [positivePhaseScale_pow q h k hq hh hk]
 exact (div_le_iff₀ hhR).mpr (by nlinarith only [hbudget])
theorem positivePhaseScale_le_base (c h k : ℕ) (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) :
   positivePhaseScale (c ^ k) h k ≤ c := by
 have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
 apply positivePhaseScale_le (c ^ k) h k (pow_pos hc _) hh hk (c : ℝ) (Nat.cast_nonneg _)
 have hp : 0 ≤ (c : ℝ) ^ k := by positivity
 simpa only [Nat.cast_pow, one_mul] using mul_le_mul_of_nonneg_right hhR hp
end E

namespace E
noncomputable def windowEnergyFloor (N k : ℕ) (s : ℝ) : ℝ :=
 min ((N : ℝ) / (512 * (k : ℝ)))
   (s / (256 * (k : ℝ)) * (Real.log (s / (1000 * (k : ℝ))) - 1))
theorem uniform_scaled_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
   (s r : ℝ) (hs : 1000 * (k : ℝ) ≤ s) (hsr : s ≤ r) (hrN : r ≤ N)
   (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
   (hA : (A : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
   (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
   (hfirst : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
   (hmiddle : 3 * (N : ℝ) / 4 ≤ U) (hpopulation : Finset.Icc A U ⊆ R) :
   windowEnergyFloor N k s ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hs0 : 0 < s := by linarith
 have hr0 : 0 < r := hs0.trans_le hsr
 by_cases hrhalf : r ≤ (N : ℝ) / 2
 · have he := middle_scale_energy_lower R A U N k hk r (hs.trans hsr) hrhalf
     hroot hmiddle (hA.trans hsr) hpopulation
   have hratio : s / (1000 * (k : ℝ)) ≤ r / (1000 * (k : ℝ)) := by gcongr
   have hl : Real.log (s / (1000 * (k : ℝ))) ≤ Real.log (r / (1000 * (k : ℝ))) :=
     Real.log_le_log (by positivity) hratio
   have hp : s / (256 * (k : ℝ)) * (Real.log (s / (1000 * (k : ℝ))) - 1) ≤
       r / (256 * (k : ℝ)) * (Real.log (r / (1000 * (k : ℝ))) - 1) := by
     exact mul_le_mul (by gcongr) (sub_le_sub_right hl 1) (sub_nonneg.mpr hlog) (by positivity)
   exact (min_le_right _ _).trans (hp.trans he)
 · have he := large_scale_energy_lower R A U N k hk r (le_of_not_ge hrhalf)
     hrN hNk hNA hfirst hpopulation
   exact (min_le_left _ _).trans he
theorem small_numerator_energy_lower (R : Finset ℕ) (A U N c k : ℕ)
   (hc : 0 < c) (hcN : c ≤ N) (hk : 0 < k) (s ρ : ℝ)
   (hs : 1000 * (k : ℝ) ≤ s) (hρ : 0 ≤ ρ) (hρs : ρ * s ^ k ≤ 1)
   (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
   (hA : (A : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
   (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
   (hfirst : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
   (hmiddle : 3 * (N : ℝ) / 4 ≤ U) (hpopulation : Finset.Icc A U ⊆ R)
   (h : ℕ) (hh : h ∈ smallNumeratorFrequencies (c ^ k) ⌊((c ^ k : ℕ) : ℝ) * ρ⌋₊) :
   windowEnergyFloor N k s ≤
     finiteSineEnergy R (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
 let q := c ^ k
 let m := min h (q - h)
 obtain ⟨hh0, hhq, hmBound⟩ := (mem_smallNumeratorFrequencies q _ h).mp hh
 have hq : 0 < q := pow_pos hc _
 have hm : 0 < m := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hhq)
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hs0 : 0 < s := by linarith
 have hmρ : (m : ℝ) ≤ (q : ℝ) * ρ :=
   (by exact_mod_cast hmBound : (m : ℝ) ≤ (⌊(q : ℝ) * ρ⌋₊ : ℝ)).trans
     (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hρ))
 have hmPower : (m : ℝ) * s ^ k ≤ q := by
   calc
     _ ≤ ((q : ℝ) * ρ) * s ^ k := mul_le_mul_of_nonneg_right hmρ (pow_nonneg hs0.le _)
     _ = (q : ℝ) * (ρ * s ^ k) := by ring
     _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hρs (Nat.cast_nonneg _)
     _ = _ := mul_one _
 have hsr := positivePhaseScale_ge q m k hq hm hk s hs0.le hmPower
 have hrN : positivePhaseScale q m k ≤ N :=
   (positivePhaseScale_le_base c m k hc hm hk).trans (by exact_mod_cast hcN)
 have he := uniform_scaled_energy_lower R A U N k hk s (positivePhaseScale q m k)
   hs hsr hrN hlog hA hNk hNA hroot hfirst hmiddle hpopulation
 rw [← finiteSineEnergy_eq_scaled R q m k hq hm hk] at he
 exact he.trans_eq (finiteSineEnergy_min_numerator R q h k hq hhq.le)
end E

namespace E
theorem rpow_inv_le_of_log_budget (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
   (k : ℕ) (hk : 0 < k) (hlog : Real.log x ≤ (k : ℝ) * Real.log y) :
   x ^ ((k : ℝ)⁻¹) ≤ y := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 rw [Real.rpow_def_of_pos hx, ← Real.exp_log hy]
 apply Real.exp_le_exp.mpr
 have h : Real.log x / (k : ℝ) ≤ Real.log y :=
   (div_le_iff₀ hkR).mpr (by nlinarith only [hlog])
 simpa only [div_eq_mul_inv] using h
theorem unreserved_small_numerator_energy_lower (N c k : ℕ)
   (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k) (s ρ : ℝ)
   (hs : 1000 * (k : ℝ) ≤ s) (hρ : 0 ≤ ρ) (hρs : ρ * s ^ k ≤ 1)
   (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
   (hA : (258 : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : (4128 : ℝ) ≤ N)
   (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2))
   (h : ℕ) (hh : h ∈ smallNumeratorFrequencies (c ^ k) ⌊((c ^ k : ℕ) : ℝ) * ρ⌋₊) :
   windowEnergyFloor N k s ≤
     finiteSineEnergy (unreservedPopulation N k)
       (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
 have hk0 : 0 < k := by omega
 apply small_numerator_energy_lower (unreservedPopulation N k) 258 (unreservedEndpoint N k)
   N c k hc hcN hk0 s ρ hs hρ hρs hlog hA hNk
 · norm_num
   exact_mod_cast hNA
 · exact rpow_inv_le_of_log_budget ((N : ℝ) + 1) (3 / 2) (by positivity) (by norm_num) k hk0 hroot
 · exact quarter_rt_endpoint_le N k hk
 · exact unreservedEndpoint_ge_three_quarters N k (by omega)
 · exact unreservedPopulation_contains_band N k
 · exact hh
end E

namespace E
noncomputable def lowEnergyGrid (q k V : ℕ) (H : ℝ) : Finset ℕ :=
 (Finset.range q).filter (fun h =>
   sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V ≤ H)
theorem mem_lowEnergyGrid (q k V h : ℕ) (H : ℝ) :
   h ∈ lowEnergyGrid q k V H ↔ h < q ∧
     sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V ≤ H := by
 classical
 simp only [lowEnergyGrid, Finset.mem_filter, Finset.mem_range]
theorem lowEnergyGrid_subset_commonRationalArcs (N : ℕ) (w : ℕ → ℕ)
   (q k V W : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (H : ℝ) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hr : flatInverseRadius k W H ≤ 1) :
   lowEnergyGrid q k V H ⊆
     commonRationalArcs q (k.factorial * normalizedMoment N w) (flatInverseRadius k W H) := by
 intro h hh
 obtain ⟨hhq, hhE⟩ := (mem_lowEnergyGrid q k V h H).mp hh
 obtain ⟨hB, _, u, hnear⟩ := flat_inverse_of_energy_le N w k V W hw hmass
   ((h : ℝ) / q) H hhE hW hlarge hsize
 exact mem_commonRationalArcs_of_near q _ h hq hB hhq _ hr u hnear
theorem card_lowEnergyGrid_le (N : ℕ) (w : ℕ → ℕ) (q k V W : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (H : ℝ) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hr : flatInverseRadius k W H ≤ 1) :
   (lowEnergyGrid q k V H).card ≤ (3 * (k.factorial * normalizedMoment N w) + 1) *
     (⌈2 * (q : ℝ) * flatInverseRadius k W H⌉₊ + 1) := by
 exact (Finset.card_le_card (lowEnergyGrid_subset_commonRationalArcs N w q k V W hq
   hw hmass H hW hlarge hsize hr)).trans (card_commonRationalArcs_le q _ hq _)
end E

namespace E
open Finset
theorem sine_square_perturbation (x y : ℝ) :
   Real.sin (Real.pi * x) ^ 2 ≤ 2 * Real.sin (Real.pi * y) ^ 2 +
     2 * Real.pi ^ 2 * (x - y) ^ 2 := by
 have h := Real.abs_sin_sub_sin_le (Real.pi * x) (Real.pi * y)
 rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at h
 have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
 simp only [sq_abs, mul_pow] at hs
 nlinarith [sq_nonneg (Real.sin (Real.pi * x) - 2 * Real.sin (Real.pi * y))]
theorem sineEnergy_perturbation (f g : ℕ → ℝ) (X : ℕ) :
   sineEnergy f X ≤ 2 * sineEnergy g X +
     2 * Real.pi ^ 2 * ∑ n ∈ range X, (f n - g n) ^ 2 := by
 unfold sineEnergy
 calc
   _ ≤ ∑ n ∈ range X, (2 * Real.sin (Real.pi * g n) ^ 2 +
       2 * Real.pi ^ 2 * (f n - g n) ^ 2) :=
     sum_le_sum (fun n _ => sine_square_perturbation (f n) (g n))
   _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
theorem power_phase_squared_distance_sum_le (α β : ℝ) (k X : ℕ) :
   (∑ n ∈ range X, (α * (n : ℝ) ^ k - β * (n : ℝ) ^ k) ^ 2) ≤
     (X : ℝ) * (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
 calc
   _ = ∑ n ∈ range X, (α - β) ^ 2 * ((n : ℝ) ^ k) ^ 2 := by
     apply sum_congr rfl
     intro n _
     ring
   _ ≤ ∑ _n ∈ range X, (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
     apply sum_le_sum
     intro n hn
     have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_range.mp hn).le
     gcongr
   _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
theorem power_sineEnergy_perturbation (α β : ℝ) (k X : ℕ) :
   sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤
     2 * sineEnergy (fun n => β * (n : ℝ) ^ k) X +
       2 * Real.pi ^ 2 * (X : ℝ) * (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
 have h := sineEnergy_perturbation (fun n => α * (n : ℝ) ^ k) (fun n => β * (n : ℝ) ^ k) X
 have he := mul_le_mul_of_nonneg_left (power_phase_squared_distance_sum_le α β k X)
   (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
 nlinarith
theorem sineEnergy_mono (f : ℕ → ℝ) {X Y : ℕ} (hXY : X ≤ Y) :
   sineEnergy f X ≤ sineEnergy f Y := by
 apply sum_le_sum_of_subset_of_nonneg (range_mono hXY)
 intro n _ _
 exact sq_nonneg _
end E

namespace E
open Finset
theorem power_sineEnergy_abs (α : ℝ) (k X : ℕ) :
   sineEnergy (fun n => α * (n : ℝ) ^ k) X =
     sineEnergy (fun n => |α| * (n : ℝ) ^ k) X := by
 by_cases hα : 0 ≤ α
 · rw [abs_of_nonneg hα]
 · rw [abs_of_neg (lt_of_not_ge hα)]
   unfold sineEnergy
   apply sum_congr rfl
   intro n _
   rw [show Real.pi * ((-α) * (n : ℝ) ^ k) = -(Real.pi * (α * (n : ℝ) ^ k)) by ring,
     Real.sin_neg, neg_sq]
theorem rational_sineEnergy_eq_center (β : ℚ) (k X : ℕ) :
   sineEnergy (fun n => (β : ℝ) * (n : ℝ) ^ k) X =
     centerEnergy k β.num.natAbs β.den X := by
 have hden : (0 : ℝ) < β.den := by exact_mod_cast β.den_pos
 have habs : |(β : ℝ)| = (β.num.natAbs : ℝ) / (β.den : ℝ) := by
   rw [Rat.cast_def, abs_div, abs_of_pos hden, Nat.cast_natAbs, Int.cast_abs]
 rw [power_sineEnergy_abs, habs]
 unfold sineEnergy centerEnergy centerTerm
 apply sum_congr rfl
 intro n _
 congr 2
 ring
theorem rational_fraction_den_dvd (u : ℤ) (B : ℕ) : ((u : ℚ) / B).den ∣ B := by
 have h := Rat.den_dvd u (B : ℤ)
 rw [Rat.divInt_eq_div, Int.cast_natCast] at h
 exact_mod_cast h
theorem rational_fraction_den_gt_one (u : ℤ) (B : ℕ) (hB : 0 < B)
   (hnot : ¬(B : ℤ) ∣ u) : 1 < ((u : ℚ) / B).den := by
 have hden : ((u : ℚ) / B).den ≠ 1 := by
   intro h
   have heq := Rat.den_div_intCast_eq_one_iff u (B : ℤ) (by exact_mod_cast Nat.ne_of_gt hB)
   rw [Int.cast_natCast] at heq
   exact hnot (heq.mp h)
 have hpos := ((u : ℚ) / B).den_pos
 omega
theorem rational_center_energy_gt (k X B : ℕ) (hB : 0 < B) (E : ℝ)
   (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ B → E < centerEnergy k v q X)
   (u : ℤ) (hnot : ¬(B : ℤ) ∣ u) :
   E < sineEnergy (fun n => ((u : ℝ) / B) * (n : ℝ) ^ k) X := by
 let β : ℚ := (u : ℚ) / B
 have hq : 1 < β.den := rational_fraction_den_gt_one u B hB hnot
 have hd : β.den ∣ B := rational_fraction_den_dvd u B
 have h := hcenter β.den β.num.natAbs hq β.reduced hd
 rw [← rational_sineEnergy_eq_center β k X] at h
 simpa only [β, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using h
end E

namespace E
theorem low_energy_center_numerator_divisible (k X B : ℕ) (hB : 0 < B)
   (E H r α : ℝ)
   (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ B → E < centerEnergy k v q X)
   (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ H)
   (u : ℤ) (hnear : |α - (u : ℝ) / B| ≤ r)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * r ^ 2 * ((X : ℝ) ^ k) ^ 2 ≤ E) :
   (B : ℤ) ∣ u := by
 by_contra hnot
 have hhigh := rational_center_energy_gt k X B hB E hcenter u hnot
 have hlow := power_sineEnergy_perturbation ((u : ℝ) / B) α k X
 have hr : 0 ≤ r := (abs_nonneg _).trans hnear
 have hsq : ((u : ℝ) / B - α) ^ 2 ≤ r ^ 2 := by
   have h := pow_le_pow_left₀ (abs_nonneg _) hnear 2
   simpa only [sq_abs, sub_sq_comm] using h
 have herror := mul_le_mul_of_nonneg_left hsq
   (show 0 ≤ 2 * Real.pi ^ 2 * (X : ℝ) * ((X : ℝ) ^ k) ^ 2 by positivity)
 nlinarith
theorem integer_near_of_numerator_divisible (B : ℕ) (hB : 0 < B) (u : ℤ)
   (hdiv : (B : ℤ) ∣ u) (α r : ℝ) (hnear : |α - (u : ℝ) / B| ≤ r) :
   ∃ z : ℤ, |α - (z : ℝ)| ≤ r := by
 obtain ⟨z, hz⟩ := hdiv
 refine ⟨z, ?_⟩
 have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hB
 have hquot : (u : ℝ) / B = (z : ℝ) := by
   rw [hz, Int.cast_mul, Int.cast_natCast]
   field_simp
 simpa only [hquot] using hnear
theorem low_energy_near_factorial_center_is_near_integer (k X B : ℕ) (hB : 0 < B)
   (hBdiv : B ∣ k.factorial * (k + 1).factorial) (E H r α : ℝ)
   (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k v q X)
   (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ H)
   (u : ℤ) (hnear : |α - (u : ℝ) / B| ≤ r)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * r ^ 2 * ((X : ℝ) ^ k) ^ 2 ≤ E) :
   ∃ z : ℤ, |α - (z : ℝ)| ≤ r := by
 have hdiv := low_energy_center_numerator_divisible k X B hB E H r α
   (fun q v hq hv hd => hcenter q v hq hv (hd.trans hBdiv)) henergy u hnear hbudget
 exact integer_near_of_numerator_divisible B hB u hdiv α r hnear
theorem flat_inverse_integer_center (N : ℕ) (w : ℕ → ℕ) (k V W X : ℕ)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (α H E : ℝ) (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) V ≤ H)
   (hXV : X ≤ V) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k v q X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E) :
   ∃ z : ℤ, |α - (z : ℝ)| ≤ flatInverseRadius k W H := by
 obtain ⟨hB, hBdiv, u, hnear⟩ := flat_inverse_of_energy_le N w k V W hw hmass α H
   henergy hW hlarge hsize
 have htrim := (sineEnergy_mono (fun n => α * (n : ℝ) ^ k) hXV).trans henergy
 exact low_energy_near_factorial_center_is_near_integer k X (k.factorial * normalizedMoment N w)
   hB hBdiv E H (flatInverseRadius k W H) α hcenter htrim u hnear hbudget
end E

namespace E
theorem lowEnergyGrid_subset_integerArcs (N : ℕ) (w : ℕ → ℕ)
   (q k V W X : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (H E : ℝ) (hXV : X ≤ V) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k u b X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E)
   (hr : flatInverseRadius k W H ≤ 1) :
   lowEnergyGrid q k V H ⊆ commonRationalArcs q 1 (flatInverseRadius k W H) := by
 intro h hh
 obtain ⟨hhq, hhE⟩ := (mem_lowEnergyGrid q k V h H).mp hh
 obtain ⟨z, hz⟩ := flat_inverse_integer_center N w k V W X hw hmass ((h : ℝ) / q)
   H E hhE hXV hW hlarge hsize hcenter hbudget
 exact mem_commonRationalArcs_of_near q 1 h hq (by decide) hhq _ hr z (by simpa using hz)
theorem card_lowEnergyGrid_integer_le (N : ℕ) (w : ℕ → ℕ)
   (q k V W X : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (H E : ℝ) (hXV : X ≤ V) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k u b X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E)
   (hr : flatInverseRadius k W H ≤ 1) :
   (lowEnergyGrid q k V H).card ≤ 4 * (⌈2 * (q : ℝ) * flatInverseRadius k W H⌉₊ + 1) := by
 have hs := lowEnergyGrid_subset_integerArcs N w q k V W X hq hw hmass H E
   hXV hW hlarge hsize hcenter hbudget hr
 simpa only [Nat.mul_one, Nat.reduceAdd] using
   (Finset.card_le_card hs).trans (card_commonRationalArcs_le q 1 hq (flatInverseRadius k W H))
end E

namespace E
theorem powerCollisionSum_le_exceptional_count (R : Finset ℕ) (hR : R.Nonempty)
   (q k t V L : ℕ) (D H Hlow : ℝ)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hcount : (nonzeroFrequencies q ∩ lowEnergyGrid q k V H).card ≤ L)
   (hlow : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
     Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
     (L : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card) := by
 classical
 let S := nonzeroFrequencies q
 let A := S ∩ lowEnergyGrid q k V H
 let f := fun h n : ℕ => (h : ℝ) / q * (n : ℝ) ^ k
 have hhigh : ∀ h ∈ S \ A, H - D ≤ finiteSineEnergy R (f h) := by
   intro h hh
   obtain ⟨hhS, hhA⟩ := Finset.mem_sdiff.mp hh
   have hhq : h < q := ((mem_nonzeroFrequencies q h).mp hhS).2
   have hnlow : h ∉ lowEnergyGrid q k V H := by
     intro hl
     exact hhA (Finset.mem_inter.mpr ⟨hhS, hl⟩)
   have hprefix : H ≤ sineEnergy (f h) V := by
     by_contra hnot
     have hle : sineEnergy (f h) V ≤ H := le_of_lt (lt_of_not_ge hnot)
     exact hnlow ((mem_lowEnergyGrid q k V h H).mpr ⟨hhq, hle⟩)
   exact populationEnergy_ge_prefix_sub_missing R (f h) V D H hmissing hprefix
 have hlowA : ∀ h ∈ A, Hlow ≤ finiteSineEnergy R (f h) := by
   intro h hh
   obtain ⟨hhS, hhL⟩ := Finset.mem_inter.mp hh
   exact hlow h hhS hhL
 have hs := sum_cosineMean_pow_split R S A hR Finset.inter_subset_left f t (H - D)
   Hlow hhigh hlowA
 have hScard : (S.card : ℝ) ≤ q := by exact_mod_cast card_nonzeroFrequencies_le q
 have hAcard : (A.card : ℝ) ≤ L := by
   exact_mod_cast hcount
 have hbounds := add_le_add
   (mul_le_mul_of_nonneg_right hScard (Real.exp_nonneg (-(t : ℝ) * (H - D) / R.card)))
   (mul_le_mul_of_nonneg_right hAcard (Real.exp_nonneg (-(t : ℝ) * Hlow / R.card)))
 exact hs.trans hbounds
theorem powerCollisionSum_le_grid_count (R : Finset ℕ) (hR : R.Nonempty)
   (q k t V L : ℕ) (D H Hlow : ℝ)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hcount : (lowEnergyGrid q k V H).card ≤ L)
   (hlow : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
     Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
     (L : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card) := by
 exact powerCollisionSum_le_exceptional_count R hR q k t V L D H Hlow hmissing
   ((Finset.card_le_card Finset.inter_subset_right).trans hcount) hlow
theorem powerCollisionSum_le_flat_grid (R : Finset ℕ) (hR : R.Nonempty)
   (N : ℕ) (w : ℕ → ℕ) (q k t V W : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (D H Hlow : ℝ) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hr : flatInverseRadius k W H ≤ 1)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hlow : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
     Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
     (((3 * (k.factorial * normalizedMoment N w) + 1) *
       (⌈2 * (q : ℝ) * flatInverseRadius k W H⌉₊ + 1) : ℕ) : ℝ) *
         Real.exp (-(t : ℝ) * Hlow / R.card) := by
 exact powerCollisionSum_le_grid_count R hR q k t V _ D H Hlow hmissing
   (card_lowEnergyGrid_le N w q k V W hq hw hmass H hW hlarge hsize hr) hlow
end E

namespace E
theorem powerCollisionSum_le_integer_localized (R : Finset ℕ) (hR : R.Nonempty)
   (q k t V : ℕ) (hq : 0 < q) (D H Hlow r : ℝ)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hinclusion : lowEnergyGrid q k V H ⊆ commonRationalArcs q 1 r)
   (hsmall : ∀ h ∈ smallNumeratorFrequencies q ⌊(q : ℝ) * r⌋₊,
     Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
     ((2 * ⌊(q : ℝ) * r⌋₊ : ℕ) : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card) := by
 have hsub : nonzeroFrequencies q ∩ lowEnergyGrid q k V H ⊆
     nonzeroFrequencies q ∩ commonRationalArcs q 1 r := by
   intro h hh
   obtain ⟨hhS, hhE⟩ := Finset.mem_inter.mp hh
   exact Finset.mem_inter.mpr ⟨hhS, hinclusion hhE⟩
 have hcount := (Finset.card_le_card hsub).trans (card_nonzero_integerArcs_le q hq r)
 apply powerCollisionSum_le_exceptional_count R hR q k t V _ D H Hlow hmissing hcount
 intro h hhS hhE
 apply hsmall
 exact nonzero_integerArcs_subset_smallNumerators q hq r
   (Finset.mem_inter.mpr ⟨hhS, hinclusion hhE⟩)
theorem powerCollisionSum_le_integer_inverse (R : Finset ℕ) (hR : R.Nonempty)
   (N : ℕ) (w : ℕ → ℕ) (q k t V W X : ℕ) (hq : 0 < q)
   (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
   (D H E Hlow : ℝ) (hXV : X ≤ V) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
     (flatPolynomial N w).natDegree ≤ V)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k u b X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E)
   (hr : flatInverseRadius k W H ≤ 1)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hsmall : ∀ h ∈ smallNumeratorFrequencies q ⌊(q : ℝ) * flatInverseRadius k W H⌋₊,
     Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
     ((2 * ⌊(q : ℝ) * flatInverseRadius k W H⌋₊ : ℕ) : ℝ) *
       Real.exp (-(t : ℝ) * Hlow / R.card) := by
 exact powerCollisionSum_le_integer_localized R hR q k t V hq D H Hlow
   (flatInverseRadius k W H) hmissing
   (lowEnergyGrid_subset_integerArcs N w q k V W X hq hw hmass H E hXV hW
     hlarge hsize hcenter hbudget hr) hsmall
end E

namespace E
theorem unreservedPopulation_subset_prefix (N k : ℕ) :
   unreservedPopulation N k ⊆ Finset.range (unreservedEndpoint N k + 1) := by
 intro n hn
 apply Finset.mem_range.mpr
 have h := ((mem_unreservedPopulation N k n).mp hn).1
 omega
theorem population_energy_le_prefix (R : Finset ℕ) (V : ℕ) (hR : R ⊆ Finset.range V)
   (f : ℕ → ℝ) : finiteSineEnergy R f ≤ sineEnergy f V :=
 finiteSineEnergy_mono R (Finset.range V) hR f
theorem nonzero_lowEnergyGrid_empty (R : Finset ℕ) (q k V : ℕ) (hq : 0 < q)
   (H ρ : ℝ) (hR : R ⊆ Finset.range V)
   (hinclusion : lowEnergyGrid q k V H ⊆ commonRationalArcs q 1 ρ)
   (hsmall : ∀ h ∈ smallNumeratorFrequencies q ⌊(q : ℝ) * ρ⌋₊,
     H < finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅ := by
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro h hh
 obtain ⟨hhS, hhE⟩ := Finset.mem_inter.mp hh
 have hhsmall := nonzero_integerArcs_subset_smallNumerators q hq ρ
   (Finset.mem_inter.mpr ⟨hhS, hinclusion hhE⟩)
 have hlow := ((mem_lowEnergyGrid q k V h H).mp hhE).2
 have hle := (population_energy_le_prefix R V hR
   (fun n => (h : ℝ) / q * (n : ℝ) ^ k)).trans hlow
 exact (hsmall h hhsmall).not_ge hle
theorem flatInverseRadius_nonneg (k W : ℕ) (H : ℝ) : 0 ≤ flatInverseRadius k W H := by
 unfold flatInverseRadius
 positivity
theorem unreserved_lowEnergyGrid_empty (N c k F W X : ℕ) (w : ℕ → ℕ)
   (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k)
   (hw : AntitoneOn w (Set.Iio F)) (hmass : weightMass F w = k + 1)
   (H E s : ℝ) (hXV : X ≤ unreservedEndpoint N k + 1) (hW : 0 < W)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial F w) ^ 2 * H / 4 + 1) +
     (flatPolynomial F w).natDegree ≤ unreservedEndpoint N k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k u b X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E)
   (hρ : flatInverseRadius k W H ≤ 1)
   (hs : 1000 * (k : ℝ) ≤ s) (hρs : flatInverseRadius k W H * s ^ k ≤ 1)
   (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
   (hA : (258 : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : (4128 : ℝ) ≤ N)
   (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2))
   (hfloor : H < windowEnergyFloor N k s) :
   nonzeroFrequencies (c ^ k) ∩
     lowEnergyGrid (c ^ k) k (unreservedEndpoint N k + 1) H = ∅ := by
 apply nonzero_lowEnergyGrid_empty (unreservedPopulation N k) (c ^ k) k
   (unreservedEndpoint N k + 1) (pow_pos hc _) H (flatInverseRadius k W H)
   (unreservedPopulation_subset_prefix N k)
 · exact lowEnergyGrid_subset_integerArcs F w (c ^ k) k (unreservedEndpoint N k + 1)
     W X (pow_pos hc _) hw hmass H E hXV hW hlarge
     (by simpa only [Nat.cast_add, Nat.cast_one] using hsize) hcenter hbudget hρ
 · intro h hh
   exact hfloor.trans_le (unreserved_small_numerator_energy_lower N c k hc hcN hk s
     (flatInverseRadius k W H) hs (flatInverseRadius_nonneg k W H) hρs hlog hA hNk hNA hroot h hh)
theorem powerCollisionSum_le_of_empty_exceptional (R : Finset ℕ) (hR : R.Nonempty)
   (q k t V : ℕ) (H D : ℝ)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅) :
   powerCollisionSum R k q t ≤ (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) := by
 have hc : (nonzeroFrequencies q ∩ lowEnergyGrid q k V H).card ≤ 0 := by simp only [hempty, Finset.card_empty, le_refl]
 have hs : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
     (0 : ℝ) ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) :=
   fun h _ _ => finiteSineEnergy_nonneg R _
 have h := powerCollisionSum_le_exceptional_count R hR q k t V 0 D H 0 hmissing hc hs
 simpa only [Nat.cast_zero, zero_mul, add_zero] using h
theorem unreserved_collisionSum_le (N q k t : ℕ) (hk : 20 ≤ k)
   (hNk : 32 * (k : ℝ) ≤ N) (H : ℝ)
   (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k (unreservedEndpoint N k + 1) H = ∅) :
   powerCollisionSum (unreservedPopulation N k) k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * (H - 257) / (unreservedPopulation N k).card) := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hU := unreservedEndpoint_ge_three_quarters N k (by omega)
 have hU1 : 1 ≤ unreservedEndpoint N k := by
   have h : (1 : ℝ) ≤ unreservedEndpoint N k := by linarith
   exact_mod_cast h
 apply powerCollisionSum_le_of_empty_exceptional (unreservedPopulation N k)
   (unreservedPopulation_nonempty N k hU1) q k t (unreservedEndpoint N k + 1) H 257
 · exact_mod_cast unreservedPopulation_missing_le N k (unreservedEndpoint N k + 1) le_rfl
 · exact hempty
end E

namespace E
theorem flatInverseRadius_le_power (k W : ℕ) (hW : 0 < W) (H : ℝ)
   (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
   flatInverseRadius k W H ≤ ((4 : ℝ) / W) ^ k := by
 have hWR : (0 : ℝ) < W := by exact_mod_cast hW
 have hs : Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) * H / (Real.pi * W)) ≤ 1 := by
   apply Real.sqrt_le_one.mpr
   exact (div_le_one (by positivity)).mpr hbudget
 have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (4 : ℝ) ^ k / (W : ℝ) ^ k by positivity)
 simpa only [flatInverseRadius, mul_one, div_pow] using hm
theorem flatInverseRadius_eighth_scale (k W : ℕ) (hW : 0 < W) (H : ℝ)
   (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
   flatInverseRadius k W H * ((W : ℝ) / 8) ^ k ≤ 1 := by
 have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW
 calc
   _ ≤ ((4 : ℝ) / W) ^ k * ((W : ℝ) / 8) ^ k :=
     mul_le_mul_of_nonneg_right (flatInverseRadius_le_power k W hW H hbudget) (by positivity)
   _ = (1 / 2 : ℝ) ^ k := by
     rw [← mul_pow]
     congr 1
     field_simp
     norm_num
   _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem flatInverseRadius_le_one (k W : ℕ) (hW : 4 ≤ W) (H : ℝ)
   (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
   flatInverseRadius k W H ≤ 1 := by
 have hW0 : 0 < W := by omega
 have hWR : (4 : ℝ) ≤ W := by exact_mod_cast hW
 have hbase : (4 : ℝ) / W ≤ 1 := (div_le_one (by positivity)).mpr hWR
 exact (flatInverseRadius_le_power k W hW0 H hbudget).trans
   (pow_le_one₀ (by positivity) hbase)
end E

namespace E
theorem log_sixteen_ge_two : (2 : ℝ) ≤ Real.log 16 := by
 have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
 norm_num at h
 have he : Real.log (16 : ℝ) = 4 * Real.log 2 := by
   rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
   norm_num
 linarith
theorem coarseWindowScale_conditions (k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
   (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
   1000 * (k : ℝ) ≤ (W : ℝ) / 8 ∧ (258 : ℝ) ≤ (W : ℝ) / 8 ∧
     2 ≤ Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hk0 : (0 : ℝ) < k := by linarith
 have hbase : 128000 * (k : ℝ) ≤ W := by nlinarith [mul_nonneg hk0.le hH]
 have hratio : (16 : ℝ) ≤ ((W : ℝ) / 8) / (1000 * (k : ℝ)) := by
   apply (le_div_iff₀ (by positivity)).mpr
   linarith
 refine ⟨by linarith, by linarith, ?_⟩
 exact log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) hratio)
theorem coarseWindowFloor_gt (N k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
   (hWN : W ≤ N) (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
   H < windowEnergyFloor N k ((W : ℝ) / 8) := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hk0 : (0 : ℝ) < k := by linarith
 have hWN' : (W : ℝ) ≤ N := by exact_mod_cast hWN
 have hkH : 0 ≤ (k : ℝ) * H := mul_nonneg hk0.le hH
 have hn : H < (N : ℝ) / (512 * (k : ℝ)) := by
   apply (lt_div_iff₀ (by positivity)).mpr
   nlinarith
 have hw : H < ((W : ℝ) / 8) / (256 * (k : ℝ)) := by
   apply (lt_div_iff₀ (by positivity)).mpr
   nlinarith
 have hlog := (coarseWindowScale_conditions k W hk H hH hW).2.2
 have hs0 : 0 ≤ ((W : ℝ) / 8) / (256 * (k : ℝ)) := by positivity
 have hm := mul_le_mul_of_nonneg_left (show 1 ≤
     Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) - 1 by linarith) hs0
 have hs : H < ((W : ℝ) / 8) / (256 * (k : ℝ)) *
     (Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) - 1) := by
   exact hw.trans_le (by simpa only [mul_one] using hm)
 exact lt_min hn hs
theorem coarseWindowRadius_budget (k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
   (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
   16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
 have hπW := mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) W)
 have hkH := mul_nonneg hk0 hH
 push_cast
 nlinarith
end E

namespace E
theorem nat_mul_exp_le_exp (n : ℕ) (x y : ℝ) (h : Real.log (n : ℝ) + x ≤ y) :
   (n : ℝ) * Real.exp x ≤ Real.exp y := by
 by_cases hn : n = 0
 · simp only [hn, Nat.cast_zero, zero_mul]
   exact Real.exp_nonneg y
 · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
   calc
     _ = Real.exp (Real.log (n : ℝ) + x) := by rw [Real.exp_add, Real.exp_log hnR]
     _ ≤ _ := Real.exp_le_exp.mpr h
theorem powerCollisionSum_le_two_exp (R : Finset ℕ) (q k t L : ℕ)
   (Hhigh Hlow s : ℝ)
   (hbound : powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * Hhigh / R.card) +
     (L : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card))
   (hhigh : Real.log (q : ℝ) - (t : ℝ) * Hhigh / R.card ≤ -s)
   (hlow : Real.log (L : ℝ) - (t : ℝ) * Hlow / R.card ≤ -s) :
   powerCollisionSum R k q t ≤ 2 * Real.exp (-s) := by
 have hq := nat_mul_exp_le_exp q (-(t : ℝ) * Hhigh / R.card) (-s)
   (by simpa only [sub_eq_add_neg, neg_mul, neg_div] using hhigh)
 have hL := nat_mul_exp_le_exp L (-(t : ℝ) * Hlow / R.card) (-s)
   (by simpa only [sub_eq_add_neg, neg_mul, neg_div] using hlow)
 linarith
theorem two_exp_neg_lt_one (s : ℝ) (hs : Real.log 2 < s) : 2 * Real.exp (-s) < 1 := by
 have h : Real.exp (Real.log 2 - s) < 1 := by
   simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show Real.log 2 - s < 0 by linarith)
 calc
   2 * Real.exp (-s) = Real.exp (Real.log 2 - s) := by
     rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg, div_eq_mul_inv]
   _ < 1 := h
theorem powerCollisionSum_lt_one_of_log_budgets (R : Finset ℕ) (q k t L : ℕ)
   (Hhigh Hlow s : ℝ)
   (hbound : powerCollisionSum R k q t ≤
     (q : ℝ) * Real.exp (-(t : ℝ) * Hhigh / R.card) +
     (L : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card))
   (hhigh : Real.log (q : ℝ) - (t : ℝ) * Hhigh / R.card ≤ -s)
   (hlow : Real.log (L : ℝ) - (t : ℝ) * Hlow / R.card ≤ -s)
   (hs : Real.log 2 < s) : powerCollisionSum R k q t < 1 :=
 (powerCollisionSum_le_two_exp R q k t L Hhigh Hlow s hbound hhigh hlow).trans_lt
   (two_exp_neg_lt_one s hs)
end E

namespace E
theorem coarse_unreserved_frequency_bound (N c k F W X : ℕ) (w : ℕ → ℕ)
   (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k)
   (hw : AntitoneOn w (Set.Iio F)) (hmass : weightMass F w = k + 1)
   (H E : ℝ) (hH : 0 ≤ H) (hWN : W ≤ N)
   (hW : 128000 * (k : ℝ) * (H + 1) ≤ W)
   (hXV : X ≤ unreservedEndpoint N k + 1)
   (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
   (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial F w) ^ 2 * H / 4 + 1) +
     (flatPolynomial F w).natDegree ≤ unreservedEndpoint N k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     E < centerEnergy k u b X)
   (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E)
   (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2)) :
   (nonzeroFrequencies (c ^ k) ∩ lowEnergyGrid (c ^ k) k (unreservedEndpoint N k + 1) H = ∅) ∧
   ∀ t : ℕ, powerCollisionSum (unreservedPopulation N k) k (c ^ k) t ≤
     ((c ^ k : ℕ) : ℝ) *
       Real.exp (-(t : ℝ) * (H - 257) / (unreservedPopulation N k).card) := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
 have hbase : 128000 * (k : ℝ) ≤ W := by nlinarith [mul_nonneg hk0 hH]
 have hW4 : 4 ≤ W := by
   have h : (4 : ℝ) ≤ W := by linarith
   exact_mod_cast h
 have hW0 : 0 < W := by omega
 have hWN' : (W : ℝ) ≤ N := by exact_mod_cast hWN
 have hNk : 32 * (k : ℝ) ≤ N := by linarith
 have hNA : (4128 : ℝ) ≤ N := by linarith
 have hscale := coarseWindowScale_conditions k W hk H hH hW
 have hradius := coarseWindowRadius_budget k W hk H hH hW
 have hempty := unreserved_lowEnergyGrid_empty N c k F W X w hc hcN hk hw hmass H E
   ((W : ℝ) / 8) hXV hW0 hlarge hsize hcenter hbudget
   (flatInverseRadius_le_one k W hW4 H hradius) hscale.1
   (flatInverseRadius_eighth_scale k W hW0 H hradius) (by linarith [hscale.2.2])
   hscale.2.1 hNk hNA hroot (coarseWindowFloor_gt N k W hk H hH hWN hW)
 exact ⟨hempty, fun t => unreserved_collisionSum_le N (c ^ k) k t hk hNk H hempty⟩
theorem unreserved_collision_le_exp_margin (N q k t : ℕ) (hk : 20 ≤ k)
   (hNk : 32 * (k : ℝ) ≤ N) (H s : ℝ)
   (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k (unreservedEndpoint N k + 1) H = ∅)
   (hmargin : Real.log (q : ℝ) - (t : ℝ) * (H - 257) / (unreservedPopulation N k).card ≤ -s) :
   powerCollisionSum (unreservedPopulation N k) k q t ≤ Real.exp (-s) := by
 have h := unreserved_collisionSum_le N q k t hk hNk H hempty
 apply h.trans
 apply nat_mul_exp_le_exp
 simpa only [sub_eq_add_neg, neg_mul, neg_div] using hmargin
end E

namespace E
noncomputable def fourierN (k : ℕ) : ℕ := ⌈Real.exp (logScale k ^ 8)⌉₊
noncomputable def fourierW (k : ℕ) : ℕ := ⌈Real.exp (logScale k ^ 8 / 2)⌉₊
noncomputable def fourierH (k : ℕ) : ℝ := 65536 * (k : ℝ) * logScale k ^ 8 + 514
noncomputable def fourierT (k : ℕ) : ℕ := fourierN k / 8192
theorem fourierN_pos (k : ℕ) : 0 < fourierN k := by
 have h : (0 : ℝ) < fourierN k := (Real.exp_pos _).trans_le (Nat.le_ceil _)
 exact_mod_cast h
theorem fourierW_pos (k : ℕ) : 0 < fourierW k := by
 have h : (0 : ℝ) < fourierW k := (Real.exp_pos _).trans_le (Nat.le_ceil _)
 exact_mod_cast h
theorem fourierW_le_N (k : ℕ) : fourierW k ≤ fourierN k := by
 apply Nat.ceil_mono
 apply Real.exp_le_exp.mpr
 have h : 0 ≤ logScale k ^ 8 := by positivity
 linarith
theorem fourierH_nonneg (k : ℕ) : 0 ≤ fourierH k := by unfold fourierH; positivity
theorem fourierH_add_one_le (k : ℕ) (hk : 0 < k) :
   fourierH k + 1 ≤ 66051 * (k : ℝ) * logScale k ^ 8 := by
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hK8 : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk)
 have hp : 1 ≤ (k : ℝ) * logScale k ^ 8 := by nlinarith
 unfold fourierH
 nlinarith
theorem fourierN_bounds (k : ℕ) :
   Real.exp (logScale k ^ 8) ≤ (fourierN k : ℝ) ∧
     (fourierN k : ℝ) ≤ 2 * Real.exp (logScale k ^ 8) := by
 have hA : 0 ≤ logScale k ^ 8 := by positivity
 have he : 1 ≤ Real.exp (logScale k ^ 8) := (Real.one_le_exp_iff).mpr hA
 have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8)).le
 exact ⟨Nat.le_ceil _, by dsimp only [fourierN]; linarith⟩
theorem fourierW_bounds (k : ℕ) :
   Real.exp (logScale k ^ 8 / 2) ≤ (fourierW k : ℝ) ∧
     (fourierW k : ℝ) + 1 ≤ 3 * Real.exp (logScale k ^ 8 / 2) := by
 have hA : 0 ≤ logScale k ^ 8 / 2 := by positivity
 have he : 1 ≤ Real.exp (logScale k ^ 8 / 2) := (Real.one_le_exp_iff).mpr hA
 have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8 / 2)).le
 exact ⟨Nat.le_ceil _, by dsimp only [fourierW]; linarith⟩
theorem log_fourierN_add_one_le (k : ℕ) :
   Real.log ((fourierN k : ℝ) + 1) ≤ logScale k ^ 8 + 2 := by
 have hA : 0 ≤ logScale k ^ 8 := by positivity
 have he : 1 ≤ Real.exp (logScale k ^ 8) := (Real.one_le_exp_iff).mpr hA
 have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8)).le
 have hbound : (fourierN k : ℝ) + 1 ≤ 3 * Real.exp (logScale k ^ 8) := by
   dsimp only [fourierN]
   linarith
 have hl := Real.log_le_log (by positivity : (0 : ℝ) < (fourierN k : ℝ) + 1) hbound
 rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
 have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
 linarith
end E

namespace E
theorem flat_radius_perturbation_le_eight (k X W : ℕ) (hk : 0 < k) (hX : 0 < X)
   (hW : 0 < W) (H : ℝ)
   (hheight : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W)
   (hWX : 8 * (X : ℝ) ^ 2 ≤ W) :
   2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ 8 := by
 have hXR : (0 : ℝ) < X := by exact_mod_cast hX
 have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
 have hWR : (0 : ℝ) < W := by exact_mod_cast hW
 have hbase : (4 : ℝ) * X / W ≤ 1 / (2 * X) := by
   apply (div_le_div_iff₀ hWR (by positivity)).mpr
   nlinarith only [hWX]
 have hbase1 : (4 : ℝ) * X / W ≤ 1 :=
   hbase.trans ((div_le_one (by positivity)).mpr (by linarith))
 have hp : ((4 : ℝ) * X / W) ^ k ≤ 1 / (2 * X) :=
   (pow_le_of_le_one (by positivity) hbase1 (Nat.ne_of_gt hk)).trans hbase
 have hnear : flatInverseRadius k W H * (X : ℝ) ^ k ≤ 1 / (2 * X) := by
   calc
     _ ≤ ((4 : ℝ) / W) ^ k * (X : ℝ) ^ k :=
       mul_le_mul_of_nonneg_right (flatInverseRadius_le_power k W hW H hheight) (by positivity)
     _ = ((4 : ℝ) * X / W) ^ k := by rw [← mul_pow]; congr 1; ring
     _ ≤ _ := hp
 have hsquare := pow_le_pow_left₀
   (mul_nonneg (flatInverseRadius_nonneg k W H) (by positivity)) hnear 2
 have hm := mul_le_mul_of_nonneg_left hsquare
   (show 0 ≤ 2 * Real.pi ^ 2 * (X : ℝ) by positivity)
 have hcollapse : 2 * Real.pi ^ 2 * (X : ℝ) * (1 / (2 * X)) ^ 2 =
     Real.pi ^ 2 / (2 * X) := by field_simp
 have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
 have hfinal : Real.pi ^ 2 / (2 * X) ≤ 8 := by
   apply (div_le_iff₀ (by positivity)).mpr
   nlinarith
 rw [hcollapse] at hm
 nlinarith only [hm, hfinal]
theorem perturbation_budget_of_separation (k X W : ℕ) (hk : 0 < k) (hX : 0 < X)
   (hW : 0 < W) (H E : ℝ)
   (hheight : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W)
   (hWX : 8 * (X : ℝ) ^ 2 ≤ W) (hmargin : 2 * H + 8 ≤ E) :
   2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
     ((X : ℝ) ^ k) ^ 2 ≤ E := by
 have h := flat_radius_perturbation_le_eight k X W hk hX hW H hheight hWX
 linarith
end E

namespace E
open Filter
theorem eventually_fourier_energy_margin :
   ∀ᶠ k : ℕ in atTop, 2 * fourierH k + 8 ≤ (k : ℝ) ^ 2 := by
 filter_upwards [eventually_logScale_pow_small 8 262144 1 (by norm_num),
   eventually_ge_atTop 2048] with k hK hk
 have hkR : (2048 : ℝ) ≤ k := by exact_mod_cast hk
 have hprod := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) k)
 have hsq : (2048 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
 unfold fourierH
 nlinarith
theorem eventually_fourier_rt_budget :
   ∀ᶠ k : ℕ in atTop,
     Real.log ((fourierN k : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2) := by
 have hL : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
 filter_upwards [eventually_logScale_pow_small 8 2 (Real.log (3 / 2)) hL,
   eventually_logScale_pow_small 0 4 (Real.log (3 / 2)) hL] with k hK hconst
 have hb := log_fourierN_add_one_le k
 simp only [pow_zero, mul_one] at hconst
 nlinarith
theorem exp_quarter_le_exp_half (k : ℕ) :
   Real.exp (logScale k ^ 8 / 4) ≤ Real.exp (logScale k ^ 8 / 2) := by
 apply Real.exp_le_exp.mpr
 have h : 0 ≤ logScale k ^ 8 := by positivity
 linarith
theorem eventually_fourier_coarse_window :
   ∀ᶠ k : ℕ in atTop, 128000 * (k : ℝ) * (fourierH k + 1) ≤ fourierW k := by
 filter_upwards [eventually_monomial_exp_dominated 2 8 0 (128000 * 66051) (by norm_num),
   eventually_ge_atTop 1] with k hm hk
 simp only [zero_mul, Real.exp_zero, mul_one] at hm
 have hh := mul_le_mul_of_nonneg_left (fourierH_add_one_le k (by omega))
   (show 0 ≤ 128000 * (k : ℝ) by positivity)
 calc
   _ ≤ 128000 * (k : ℝ) * (66051 * (k : ℝ) * logScale k ^ 8) := hh
   _ = (128000 * 66051) * (k : ℝ) ^ 2 * logScale k ^ 8 := by ring
   _ ≤ Real.exp (logScale k ^ 8 / 4) := hm
   _ ≤ Real.exp (logScale k ^ 8 / 2) := exp_quarter_le_exp_half k
   _ ≤ _ := (fourierW_bounds k).1
theorem eventually_fourier_chebyshev_length :
   ∀ᶠ k : ℕ in atTop,
     256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * fourierW k := by
 filter_upwards [eventually_monomial_exp_dominated 4 0 0 4096 (by norm_num),
   eventually_ge_atTop 1] with k hm hk
 simp only [zero_mul, pow_zero, Real.exp_zero, mul_one] at hm
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hp : (((k + 1 : ℕ) : ℝ)) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 := by
   gcongr
   push_cast
   linarith
 have hp' : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 4096 * (k : ℝ) ^ 4 := by nlinarith only [hp]
 have hW := (exp_quarter_le_exp_half k).trans (fourierW_bounds k).1
 have hpi : (fourierW k : ℝ) ≤ Real.pi * fourierW k := by
   have h := mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) (fourierW k))
   nlinarith [Nat.cast_nonneg (α := ℝ) (fourierW k)]
 exact hp'.trans (hm.trans (hW.trans hpi))
theorem eventually_fourier_center_separation (C : ℝ) (hC : 0 ≤ C) :
   ∀ᶠ k : ℕ in atTop,
     8 * (quasipolynomialCenterPrefix k C : ℝ) ^ 2 ≤ fourierW k := by
 let A := centerPrefixPowerConstant C + 1
 filter_upwards [eventually_monomial_exp_dominated 0 0 (2 * A) 8 (by norm_num),
   eventually_ge_atTop 1] with k hm hk
 simp only [pow_zero, mul_one] at hm
 have hXpos : (0 : ℝ) < quasipolynomialCenterPrefix k C := by
   exact_mod_cast quasipolynomialCenterPrefix_pos k C
 have hX : (quasipolynomialCenterPrefix k C : ℝ) ≤ Real.exp (A * logScale k ^ 6) :=
   (Real.log_le_iff_le_exp hXpos).mp (log_quasipolynomialCenterPrefix_le k (by omega) C hC)
 have hs := pow_le_pow_left₀ hXpos.le hX 2
 have heq : Real.exp (A * logScale k ^ 6) ^ 2 = Real.exp ((2 * A) * logScale k ^ 6) := by
   rw [pow_two, ← Real.exp_add]
   congr 1
   ring
 rw [heq] at hs
 exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8)).trans
   (hm.trans ((exp_quarter_le_exp_half k).trans (fourierW_bounds k).1))
end E

namespace E
open Filter
theorem eventually_inverse_factor_bound (C : ℝ) (hC : 0 ≤ C) :
   ∀ᶠ k : ℕ in atTop,
     Real.exp (C * logScale k ^ 6) ^ 2 * fourierH k / 4 + 1 ≤
       Real.exp (logScale k ^ 8 / 4) := by
 filter_upwards [eventually_monomial_exp_dominated 1 8 (2 * C) 66051 (by norm_num),
   eventually_ge_atTop 1] with k hm hk
 simp only [pow_one] at hm
 let B := Real.exp (C * logScale k ^ 6)
 have hB : 1 ≤ B := by
   apply Real.one_le_exp_iff.mpr
   exact mul_nonneg hC (pow_nonneg (by linarith [logScale_ge_one k (by omega)]) 6)
 have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
 have hBH : 0 ≤ B ^ 2 * fourierH k := mul_nonneg (sq_nonneg B) (fourierH_nonneg k)
 have hM : B ^ 2 * fourierH k / 4 + 1 ≤ B ^ 2 * (fourierH k + 1) := by nlinarith
 have heq : B ^ 2 = Real.exp ((2 * C) * logScale k ^ 6) := by
   dsimp only [B]
   rw [pow_two, ← Real.exp_add]
   congr 1
   ring
 calc
   _ ≤ B ^ 2 * (fourierH k + 1) := hM
   _ ≤ B ^ 2 * (66051 * (k : ℝ) * logScale k ^ 8) :=
     mul_le_mul_of_nonneg_left (fourierH_add_one_le k (by omega)) (sq_nonneg B)
   _ = 66051 * (k : ℝ) * logScale k ^ 8 * Real.exp ((2 * C) * logScale k ^ 6) := by rw [heq]; ring
   _ ≤ _ := hm
theorem eventually_fourier_degree_bound :
   ∀ᶠ k : ℕ in atTop, (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.exp (logScale k ^ 8 / 4) := by
 filter_upwards [eventually_monomial_exp_dominated 2 0 0 4 (by norm_num),
   eventually_ge_atTop 1] with k hm hk
 simp only [pow_zero, zero_mul, Real.exp_zero, mul_one] at hm
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have h : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
   have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
   have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ)) hle 2
   nlinarith only [hp]
 exact h.trans hm
theorem eventually_exp_quarter_ge_eight :
   ∀ᶠ k : ℕ in atTop, 8 ≤ Real.exp (logScale k ^ 8 / 4) := by
 have h := eventually_monomial_exp_dominated 0 0 0 8 (by norm_num)
 simpa only [pow_zero, zero_mul, Real.exp_zero, mul_one] using h
theorem eventually_fourier_inverse_size (C : ℝ) (hC : 0 ≤ C) :
   ∀ᶠ k : ℕ in atTop, ∀ w : ℕ → ℕ,
     weightMass (k + 1) w = k + 1 →
     coefficientL1 (flatPolynomial (k + 1) w) ≤ Real.exp (C * logScale k ^ 6) →
     ((fourierW k : ℝ) + 1) *
       (coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1) +
       (flatPolynomial (k + 1) w).natDegree ≤ unreservedEndpoint (fourierN k) k + 1 := by
 filter_upwards [eventually_inverse_factor_bound C hC, eventually_fourier_degree_bound,
   eventually_exp_quarter_ge_eight, eventually_ge_atTop 4] with k hfactor hdegree hQ8 hk
 intro w hmass hnorm
 let A := logScale k ^ 8
 let Q := Real.exp (A / 4)
 let R := Real.exp (A / 2)
 let M := coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1
 have hA : 0 ≤ A := by dsimp only [A]; positivity
 have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
 have hR1 : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
 have hH0 := fourierH_nonneg k
 have hM0 : 0 ≤ M := by dsimp only [M]; positivity
 have hnorm2 := pow_le_pow_left₀ (coefficientL1_nonneg _) hnorm 2
 have hM : M ≤ Q := by
   have h := mul_le_mul_of_nonneg_right hnorm2 (fourierH_nonneg k)
   dsimp only [M, Q, A]
   linarith
 have hdNat : (flatPolynomial (k + 1) w).natDegree ≤ (k + 1) ^ 2 := by
   simpa only [hmass, pow_two] using flatPolynomial_natDegree_le (k + 1) w
 have hdCast : ((flatPolynomial (k + 1) w).natDegree : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := by
   exact_mod_cast hdNat
 have hd : ((flatPolynomial (k + 1) w).natDegree : ℝ) ≤ Q := hdCast.trans hdegree
 have hW : (fourierW k : ℝ) + 1 ≤ 3 * R := (fourierW_bounds k).2
 have hstart : ((fourierW k : ℝ) + 1) * M +
     (flatPolynomial (k + 1) w).natDegree ≤ 3 * R * Q + Q := by gcongr
 have hsum : 3 * R * Q + Q ≤ 4 * R * Q := by nlinarith only [hR1, hQ0]
 have heq : R * Q * Q = Real.exp A := by
   dsimp only [R, Q]
   rw [← Real.exp_add, ← Real.exp_add]
   congr 1
   ring
 have hscale := mul_le_mul_of_nonneg_left hQ8 (show 0 ≤ R * Q by positivity)
 change R * Q * 8 ≤ R * Q * Q at hscale
 rw [heq] at hscale
 have hhalf : 4 * R * Q ≤ (fourierN k : ℝ) / 2 := by
   have hn := (fourierN_bounds k).1
   change Real.exp A ≤ (fourierN k : ℝ) at hn
   nlinarith only [hscale, hn]
 have hU := unreservedEndpoint_ge_three_quarters (fourierN k) k hk
 change ((fourierW k : ℝ) + 1) * M + (flatPolynomial (k + 1) w).natDegree ≤ _
 have hm := hstart.trans (hsum.trans hhalf)
 linarith
theorem eventually_fourier_center_prefix (C : ℝ) (hC : 0 ≤ C) :
   ∀ᶠ k : ℕ in atTop,
     quasipolynomialCenterPrefix k C ≤ unreservedEndpoint (fourierN k) k + 1 := by
 filter_upwards [eventually_fourier_center_separation C hC, eventually_ge_atTop 4] with k hsep hk
 let X := quasipolynomialCenterPrefix k C
 have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast quasipolynomialCenterPrefix_pos k C
 have hXsq : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
 have hWN : (fourierW k : ℝ) ≤ fourierN k := by exact_mod_cast fourierW_le_N k
 have hU := unreservedEndpoint_ge_three_quarters (fourierN k) k hk
 have h : (X : ℝ) ≤ ((unreservedEndpoint (fourierN k) k + 1 : ℕ) : ℝ) := by
   push_cast
   change 8 * (X : ℝ) ^ 2 ≤ _ at hsep
   nlinarith
 exact_mod_cast h
end E

namespace E
open Filter
structure FourierParameterConditions (C : ℝ) (k : ℕ) (w : ℕ → ℕ) : Prop where
 degree_large : 20 ≤ k
 coarse_window : 128000 * (k : ℝ) * (fourierH k + 1) ≤ fourierW k
 center_inside : quasipolynomialCenterPrefix k C ≤ unreservedEndpoint (fourierN k) k + 1
 sampling_length : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * fourierW k
 inverse_size : ((fourierW k : ℝ) + 1) *
   (coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1) +
   (flatPolynomial (k + 1) w).natDegree ≤ unreservedEndpoint (fourierN k) k + 1
 perturbation : 2 * fourierH k + 2 * Real.pi ^ 2 * (quasipolynomialCenterPrefix k C : ℝ) *
   (flatInverseRadius k (fourierW k) (fourierH k)) ^ 2 *
   ((quasipolynomialCenterPrefix k C : ℝ) ^ k) ^ 2 ≤ (k : ℝ) ^ 2
 root_budget : Real.log ((fourierN k : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2)
theorem eventually_fourier_parameter_conditions (C : ℝ) (hC : 0 ≤ C) :
   ∀ᶠ k : ℕ in atTop, ∀ w : ℕ → ℕ,
     weightMass (k + 1) w = k + 1 →
     coefficientL1 (flatPolynomial (k + 1) w) ≤ Real.exp (C * logScale k ^ 6) →
     FourierParameterConditions C k w := by
 filter_upwards [eventually_ge_atTop 20, eventually_fourier_coarse_window,
   eventually_fourier_center_prefix C hC, eventually_fourier_chebyshev_length,
   eventually_fourier_inverse_size C hC, eventually_fourier_energy_margin,
   eventually_fourier_center_separation C hC, eventually_fourier_rt_budget]
   with k hk hcoarse hinside hlength hsize henergy hsep hroot
 intro w hmass hnorm
 refine ⟨hk, hcoarse, hinside, hlength, hsize w hmass hnorm, ?_, hroot⟩
 apply perturbation_budget_of_separation k (quasipolynomialCenterPrefix k C)
   (fourierW k) (by omega) (quasipolynomialCenterPrefix_pos k C) (fourierW_pos k)
   (fourierH k) ((k : ℝ) ^ 2)
 · exact coarseWindowRadius_budget k (fourierW k) hk (fourierH k) (fourierH_nonneg k) hcoarse
 · exact hsep
 · exact henergy
end E

namespace E
theorem unreservedPopulation_card_le (N k : ℕ) : (unreservedPopulation N k).card ≤ N := by
 have hs : unreservedPopulation N k ⊆ Finset.Icc 1 N := by
   intro n hn
   have h := (mem_unreservedPopulation N k n).mp hn
   apply Finset.mem_Icc.mpr
   constructor
   · rcases h.2 with h | h <;> omega
   · exact h.1.trans (Nat.sub_le _ _)
 simpa using Finset.card_le_card hs
theorem unreservedPopulation_nonempty_of_large (N k : ℕ) (hk : 20 ≤ k)
   (hN : 32 * (k : ℝ) ≤ N) : (unreservedPopulation N k).Nonempty := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 have hU := unreservedEndpoint_ge_three_quarters N k (by omega)
 apply unreservedPopulation_nonempty
 have h : (1 : ℝ) ≤ unreservedEndpoint N k := by linarith
 exact_mod_cast h
theorem sample_floor_lower (N : ℕ) (hN : 16384 ≤ N) :
   (N : ℝ) ≤ 16384 * ((N / 8192 : ℕ) : ℝ) := by
 have heq := Nat.mod_add_div N 8192
 have hm := Nat.mod_lt N (by decide : 0 < 8192)
 have h : N ≤ 16384 * (N / 8192) := by omega
 exact_mod_cast h
theorem sampling_fraction_lower (N k : ℕ) (hR : (unreservedPopulation N k).Nonempty)
   (hN : 16384 ≤ N) :
   (1 : ℝ) / 16384 ≤ ((N / 8192 : ℕ) : ℝ) / (unreservedPopulation N k).card := by
 have hM : (0 : ℝ) < (unreservedPopulation N k).card := by
   exact_mod_cast Finset.card_pos.mpr hR
 have hc : ((unreservedPopulation N k).card : ℝ) ≤ N := by
   exact_mod_cast unreservedPopulation_card_le N k
 have hs := sample_floor_lower N hN
 apply (le_div_iff₀ hM).mpr
 nlinarith
theorem log_fourierN_le (k : ℕ) : Real.log (fourierN k : ℝ) ≤ logScale k ^ 8 + 2 := by
 have hNpos : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
 exact (Real.log_le_log hNpos (by linarith : (fourierN k : ℝ) ≤ (fourierN k : ℝ) + 1)).trans
   (log_fourierN_add_one_le k)
theorem fourier_collision_margin (k c : ℕ) (hk : 20 ≤ k) (hc : 0 < c)
   (hcN : c ≤ fourierN k) (hN : 16384 ≤ fourierN k)
   (hNk : 32 * (k : ℝ) ≤ fourierN k) :
   Real.log ((c ^ k : ℕ) : ℝ) - (fourierT k : ℝ) * (fourierH k - 257) /
     (unreservedPopulation (fourierN k) k).card ≤ -(k : ℝ) * logScale k ^ 8 := by
 have hk0 : 0 < k := by omega
 have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
 have hR := unreservedPopulation_nonempty_of_large (fourierN k) k hk hNk
 have hratio := sampling_fraction_lower (fourierN k) k hR hN
 have hH : 0 ≤ fourierH k - 257 := by
   have h : 0 ≤ 65536 * (k : ℝ) * logScale k ^ 8 := by positivity
   unfold fourierH
   linarith
 have he := mul_le_mul_of_nonneg_right hratio hH
 change (1 : ℝ) / 16384 * (fourierH k - 257) ≤
   (fourierT k : ℝ) / (unreservedPopulation (fourierN k) k).card * (fourierH k - 257) at he
 have he' : 4 * (k : ℝ) * logScale k ^ 8 ≤
     (fourierT k : ℝ) * (fourierH k - 257) / (unreservedPopulation (fourierN k) k).card := by
   have hrearrange : (fourierT k : ℝ) / (unreservedPopulation (fourierN k) k).card *
       (fourierH k - 257) = (fourierT k : ℝ) * (fourierH k - 257) /
       (unreservedPopulation (fourierN k) k).card := by ring
   rw [hrearrange] at he
   unfold fourierH at he ⊢
   nlinarith only [he]
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc
 have hclog : Real.log (c : ℝ) ≤ logScale k ^ 8 + 2 :=
   (Real.log_le_log hcR (by exact_mod_cast hcN)).trans (log_fourierN_le k)
 have hlogq : Real.log ((c ^ k : ℕ) : ℝ) ≤ (k : ℝ) * (logScale k ^ 8 + 2) := by
   rw [Nat.cast_pow, Real.log_pow]
   exact mul_le_mul_of_nonneg_left hclog hkR
 have hK8 : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk0)
 have hKk := mul_le_mul_of_nonneg_left hK8 hkR
 nlinarith only [he', hlogq, hKk]
end E

namespace E
open Filter
theorem collision_decay_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
   (hp : FourierParameterConditions C k w)
   (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
   (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) :
   powerCollisionSum (unreservedPopulation (fourierN k) k) k (c ^ k) (fourierT k) ≤
     Real.exp (-(k : ℝ) * logScale k ^ 8) := by
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hp.degree_large
 have hcoarse := hp.coarse_window
 have hH := fourierH_nonneg k
 have hkH := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hH
 have hWN : (fourierW k : ℝ) ≤ fourierN k := by exact_mod_cast fourierW_le_N k
 have hbase : 128000 * (k : ℝ) ≤ fourierN k := by nlinarith
 have hNk : 32 * (k : ℝ) ≤ fourierN k := by linarith
 have hN : 16384 ≤ fourierN k := by
   have h : (16384 : ℝ) ≤ fourierN k := by linarith
   exact_mod_cast h
 have hempty := (coarse_unreserved_frequency_bound (fourierN k) c k (k + 1)
   (fourierW k) (quasipolynomialCenterPrefix k C) w hc hcN hp.degree_large hw hmass
   (fourierH k) ((k : ℝ) ^ 2) hH (fourierW_le_N k) hp.coarse_window hp.center_inside
   hp.sampling_length hp.inverse_size hcenter hp.perturbation hp.root_budget).1
 have h := unreserved_collision_le_exp_margin (fourierN k) (c ^ k) k (fourierT k)
   hp.degree_large hNk (fourierH k) ((k : ℝ) * logScale k ^ 8) hempty
   (by simpa only [neg_mul] using fourier_collision_margin k c hp.degree_large hc hcN hN hNk)
 simpa only [neg_mul] using h
theorem good_degrees_fourier_decay
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ c : ℕ, 0 < c → c ≤ fourierN k →
       powerCollisionSum (unreservedPopulation (fourierN k) k) k (c ^ k) (fourierT k) ≤
         Real.exp (-(k : ℝ) * logScale k ^ 8) := by
 obtain ⟨K, hK⟩ := eventually_atTop.mp
   (eventually_fourier_parameter_conditions flatNormConstant flatNormConstant_nonneg)
 refine ⟨max 1 K, ?_⟩
 intro Y hY
 have hYpos : 0 < Y := by omega
 obtain ⟨k, hkY, hk2Y, hcenter⟩ := exists_good_center_bound_from_cosine_existence hinput Y hYpos
 have hkpos : 0 < k := hYpos.trans_le hkY
 obtain ⟨w, hw, hmass, hnorm⟩ := flat_family_from_cosine_existence hinput k hkpos k hkpos le_rfl
 have hparams := hK k (by omega) w hmass hnorm
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro c hc hcN
 exact collision_decay_of_parameters flatNormConstant k w hparams hw hmass hcenter c hc hcN
end E

namespace E
open Filter
theorem population_energy_gt_of_empty (R : Finset ℕ) (q k V : ℕ) (H D : ℝ)
   (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
   (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅)
   (h : ℕ) (hh : h ∈ nonzeroFrequencies q) :
   H - D < finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
 have hhq := ((mem_nonzeroFrequencies q h).mp hh).2
 have hprefix : H < sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V := by
   by_contra hnot
   have hm : h ∈ nonzeroFrequencies q ∩ lowEnergyGrid q k V H :=
     Finset.mem_inter.mpr ⟨hh, (mem_lowEnergyGrid q k V h H).mpr ⟨hhq, le_of_not_gt hnot⟩⟩
   rw [hempty] at hm
   exact Finset.notMem_empty h hm
 have hp := prefixEnergy_le_population_add_missing R
   (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V
 linarith
theorem uniform_energy_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
   (hp : FourierParameterConditions C k w)
   (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
   (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (h : ℕ)
   (hh : h ∈ nonzeroFrequencies (c ^ k)) :
   fourierH k - 257 < finiteSineEnergy (unreservedPopulation (fourierN k) k)
     (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
 have hempty := (coarse_unreserved_frequency_bound (fourierN k) c k (k + 1)
   (fourierW k) (quasipolynomialCenterPrefix k C) w hc hcN hp.degree_large hw hmass
   (fourierH k) ((k : ℝ) ^ 2) (fourierH_nonneg k) (fourierW_le_N k) hp.coarse_window
   hp.center_inside hp.sampling_length hp.inverse_size hcenter hp.perturbation hp.root_budget).1
 apply population_energy_gt_of_empty (unreservedPopulation (fourierN k) k) (c ^ k) k
   (unreservedEndpoint (fourierN k) k + 1) (fourierH k) 257 _ hempty h hh
 exact_mod_cast unreservedPopulation_missing_le (fourierN k) k
   (unreservedEndpoint (fourierN k) k + 1) le_rfl
theorem good_degrees_uniform_energy
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ c : ℕ, 0 < c → c ≤ fourierN k → ∀ h ∈ nonzeroFrequencies (c ^ k),
       fourierH k - 257 < finiteSineEnergy (unreservedPopulation (fourierN k) k)
         (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
 obtain ⟨K, hK⟩ := eventually_atTop.mp
   (eventually_fourier_parameter_conditions flatNormConstant flatNormConstant_nonneg)
 refine ⟨max 1 K, ?_⟩
 intro Y hY
 have hYpos : 0 < Y := by omega
 obtain ⟨k, hkY, hk2Y, hcenter⟩ := exists_good_center_bound_from_cosine_existence hinput Y hYpos
 have hkpos : 0 < k := hYpos.trans_le hkY
 obtain ⟨w, hw, hmass, hnorm⟩ := flat_family_from_cosine_existence hinput k hkpos k hkpos le_rfl
 have hparams := hK k (by omega) w hmass hnorm
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro c hc hcN h hh
 exact uniform_energy_of_parameters flatNormConstant k w hparams hw hmass hcenter c hc hcN h hh
end E

namespace E
noncomputable def uniformMean {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
   (f : α → 𝕂) : 𝕂 := (∑ a, f a) / (Fintype.card α : 𝕂)
theorem uniformMean_const {α 𝕂 : Type*} [Fintype α] [Nonempty α] [Field 𝕂] [CharZero 𝕂]
   (c : 𝕂) : uniformMean (fun _ : α => c) = c := by
 have hc : (Fintype.card α : 𝕂) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty α›).ne'
 simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
 field_simp
theorem uniformMean_add {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
   (f g : α → 𝕂) : uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
 simp only [uniformMean, Finset.sum_add_distrib, add_div]
theorem uniformMean_sum {α β 𝕂 : Type*} [Fintype α] [Fintype β] [Field 𝕂] [CharZero 𝕂]
   (f : α → β → 𝕂) : uniformMean (fun a => ∑ b, f a b) = ∑ b, uniformMean (fun a => f a b) := by
 simp only [uniformMean, Finset.sum_div]
 rw [Finset.sum_comm]
theorem uniformMean_finset_sum {α β 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
   (S : Finset β) (f : α → β → 𝕂) :
   uniformMean (fun a => ∑ b ∈ S, f a b) = ∑ b ∈ S, uniformMean (fun a => f a b) := by
 simp only [uniformMean, Finset.sum_div]
 rw [Finset.sum_comm]
theorem uniformMean_mul_const {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
   (f : α → 𝕂) (c : 𝕂) : uniformMean (fun a => f a * c) = uniformMean f * c := by
 simp only [uniformMean]
 rw [← Finset.sum_mul]
 ring
theorem uniformMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
   0 ≤ uniformMean f := by
 apply div_nonneg (Finset.sum_nonneg (fun a _ => hf a)) (Nat.cast_nonneg _)
theorem uniformMean_mono {α : Type*} [Fintype α] (f g : α → ℝ) (hfg : ∀ a, f a ≤ g a) :
   uniformMean f ≤ uniformMean g := by
 exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hfg a)) (Nat.cast_nonneg _)
theorem uniformMean_pi_prod {ι κ 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
   [Field 𝕂] [CharZero 𝕂] (f : ι → κ → 𝕂) :
   uniformMean (fun ω : ι → κ => ∏ i, f i (ω i)) = ∏ i, uniformMean (f i) := by
 classical
 simp only [uniformMean, Fintype.card_fun, Nat.cast_pow, ← Fintype.prod_sum,
   Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
theorem uniformMean_ite_eq {α 𝕂 : Type*} [Fintype α] [DecidableEq α]
   [Field 𝕂] [CharZero 𝕂] (a₀ : α) (x : 𝕂) :
   uniformMean (fun a : α => if a = a₀ then x else 1) =
     1 - (1 - x) / (Fintype.card α : 𝕂) := by
 have hcN : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
 have hc : (Fintype.card α : 𝕂) ≠ 0 := by exact_mod_cast hcN.ne'
 have hsum : (∑ a : α, if a = a₀ then x else 1) = (Fintype.card α : 𝕂) + (x - 1) := by
   calc
     _ = ∑ a : α, (1 + if a = a₀ then x - 1 else 0) := by
       apply Finset.sum_congr rfl
       intro a _
       by_cases h : a = a₀ <;> simp [h]
     _ = _ := by simp [Finset.sum_add_distrib]
 unfold uniformMean
 rw [hsum]
 field_simp
 ring
end E

namespace E
open scoped ComplexConjugate
theorem cyclic_character_sum {q : ℕ} [NeZero q] (x : ZMod q) :
   (∑ h : ZMod q, ZMod.stdAddChar (h * x)) = if x = 0 then (q : ℂ) else 0 := by
 classical
 by_cases hx : x = 0
 · simp [hx, ZMod.card]
 · rw [ite_eq_right hx]
   have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hx)
   simpa only [AddChar.mulShift_apply, mul_comm] using h
noncomputable def cyclicFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (h : ZMod q) : ℂ :=
 ∑ x : ZMod q, f x * ZMod.stdAddChar (h * x)
theorem cyclicFourier_zero {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
   cyclicFourier f 0 = ∑ x, f x := by simp [cyclicFourier]
theorem cyclic_character_pair {q : ℕ} [NeZero q] (h x y : ZMod q) (a b : ℂ) :
   (a * ZMod.stdAddChar (h * x)) * conj (b * ZMod.stdAddChar (h * y)) =
     (a * conj b) * ZMod.stdAddChar (h * (x - y)) := by
 rw [map_mul (starRingEnd ℂ) b (ZMod.stdAddChar (h * y))]
 rw [← AddChar.map_neg_eq_conj (ZMod.stdAddChar : AddChar (ZMod q) ℂ) (h * y)]
 have heq : h * (x - y) = h * x + -(h * y) := by ring
 rw [heq, AddChar.map_add_eq_mul]
 ring
theorem cyclic_parseval_complex {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
   (∑ h : ZMod q, cyclicFourier f h * conj (cyclicFourier f h)) =
     (q : ℂ) * ∑ x : ZMod q, f x * conj (f x) := by
 classical
 have hexpand (h : ZMod q) : cyclicFourier f h * conj (cyclicFourier f h) =
     ∑ x : ZMod q, ∑ y : ZMod q, (f x * conj (f y)) * ZMod.stdAddChar (h * (x - y)) := by
   unfold cyclicFourier
   rw [map_sum, Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro x _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro y _
   exact cyclic_character_pair h x y (f x) (f y)
 simp_rw [hexpand]
 rw [Finset.sum_comm]
 calc
   _ = ∑ x : ZMod q, ∑ y : ZMod q,
       (f x * conj (f y)) * (∑ h : ZMod q, ZMod.stdAddChar (h * (x - y))) := by
     apply Finset.sum_congr rfl
     intro x _
     rw [Finset.sum_comm]
     apply Finset.sum_congr rfl
     intro y _
     rw [Finset.mul_sum]
   _ = ∑ x : ZMod q, (q : ℂ) * (f x * conj (f x)) := by
     apply Finset.sum_congr rfl
     intro x _
     simp only [cyclic_character_sum, sub_eq_zero, mul_ite, mul_zero]
     simp [mul_comm]
   _ = _ := (Finset.mul_sum _ _ _).symm
theorem cyclic_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
   (∑ h : ZMod q, ‖cyclicFourier f h‖ ^ 2) = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
 have h := cyclic_parseval_complex f
 simp only [Complex.mul_conj'] at h
 exact_mod_cast h
end E

namespace E
theorem uniformMean_complex_cast {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
   ((uniformMean f : ℝ) : ℂ) = uniformMean (fun ω => (f ω : ℂ)) := by
 unfold uniformMean
 push_cast
 rfl
noncomputable def residueMass {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) (r : ZMod q) : ℝ :=
 uniformMean (fun ω => if X ω = r then 1 else 0)
def residueSupport {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) : Finset (ZMod q) := Finset.univ.image X
theorem residueMass_nonneg {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) (r : ZMod q) : 0 ≤ residueMass X r := by
 apply uniformMean_nonneg
 intro ω
 split_ifs <;> norm_num
theorem residueMass_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) : (∑ r : ZMod q, residueMass X r) = 1 := by
 unfold residueMass
 rw [← uniformMean_sum]
 have heq : (fun ω : Ω => ∑ r : ZMod q, if X ω = r then (1 : ℝ) else 0) = fun _ => 1 := by
   funext ω
   simp
 rw [heq, uniformMean_const]
theorem residueMass_zero_outside {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) (r : ZMod q) (hr : r ∉ residueSupport X) : residueMass X r = 0 := by
 have hn : ∀ ω, X ω ≠ r := by
   intro ω h
   exact hr (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h⟩)
 simp [residueMass, uniformMean, hn]
theorem residueMass_sum_support {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) : (∑ r ∈ residueSupport X, residueMass X r) = 1 := by
 refine Eq.trans ?_ (residueMass_sum X)
 apply Finset.sum_subset (Finset.subset_univ _)
 intro r _ hr
 exact residueMass_zero_outside X r hr
theorem residueMass_fourier {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) (h : ZMod q) :
   cyclicFourier (fun r => (residueMass X r : ℂ)) h =
     uniformMean (fun ω => ZMod.stdAddChar (h * X ω)) := by
 unfold cyclicFourier
 calc
   _ = ∑ r : ZMod q, uniformMean (fun ω : Ω =>
       if X ω = r then ZMod.stdAddChar (h * r) else (0 : ℂ)) := by
     apply Finset.sum_congr rfl
     intro r _
     change ((uniformMean (fun ω : Ω => if X ω = r then (1 : ℝ) else 0) : ℝ) : ℂ) *
       ZMod.stdAddChar (h * r) = _
     rw [uniformMean_complex_cast, ← uniformMean_mul_const]
     congr 1
     funext ω
     split_ifs <;> simp
   _ = uniformMean (fun ω : Ω => ∑ r : ZMod q,
       if X ω = r then ZMod.stdAddChar (h * r) else (0 : ℂ)) := (uniformMean_sum _).symm
   _ = _ := by
     congr 1
     funext ω
     simp
end E

namespace E
theorem addChar_sum_product {ι A : Type*} [AddCommMonoid A]
   (ψ : AddChar A ℂ) (S : Finset ι) (f : ι → A) :
   ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert a S ha ih =>
   rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
noncomputable def bitSum {ι : Type*} [Fintype ι] {q : ℕ} (a : ι → ZMod q)
   (ω : ι → Bool) : ZMod q := ∑ i, if ω i then a i else 0
theorem character_bitSum {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
   (a : ι → ZMod q) (h : ZMod q) (ω : ι → Bool) :
   ZMod.stdAddChar (h * bitSum a ω) =
     ∏ i, if ω i then ZMod.stdAddChar (h * a i) else 1 := by
 unfold bitSum
 rw [Finset.mul_sum, addChar_sum_product]
 apply Finset.prod_congr rfl
 intro i _
 cases ω i <;> simp
theorem bitSum_fourier_product {ι : Type*} [Fintype ι] [DecidableEq ι]
   {q : ℕ} [NeZero q] (a : ι → ZMod q) (h : ZMod q) :
   cyclicFourier (fun r => (residueMass (bitSum a) r : ℂ)) h =
     ∏ i, (1 + ZMod.stdAddChar (h * a i)) / 2 := by
 rw [residueMass_fourier]
 have heq : (fun ω : ι → Bool => ZMod.stdAddChar (h * bitSum a ω)) =
     (fun ω : ι → Bool => ∏ i, if ω i then ZMod.stdAddChar (h * a i) else 1) := by
   funext ω
   exact character_bitSum a h ω
 rw [heq, uniformMean_pi_prod (fun (i : ι) (b : Bool) =>
   if b then ZMod.stdAddChar (h * a i) else 1)]
 apply Finset.prod_congr rfl
 intro i _
 simp [uniformMean]
 ring
theorem half_character_norm (θ : ℝ) :
   ‖(1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) / 2‖ ^ 2 = Real.cos θ ^ 2 := by
 rw [norm_div, div_pow]
 rw [show ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) by norm_num]
 rw [Complex.sq_norm, Complex.normSq_apply]
 simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
   Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
 have hs := Real.sin_sq_add_cos_sq (2 * θ)
 have hc := Real.cos_two_mul θ
 nlinarith
theorem half_stdAddChar_norm (q h a : ℕ) [NeZero q] :
   ‖(1 + ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q))) / 2‖ ^ 2 =
     Real.cos (Real.pi * ((h : ℝ) / q * a)) ^ 2 := by
 have heq : ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) =
     Complex.exp (((2 * (Real.pi * ((h : ℝ) / q * a)) : ℝ) : ℂ) * Complex.I) := by
   rw [← Nat.cast_mul]
   have hcast : ((h * a : ℕ) : ZMod q) = ((h * a : ℕ) : ℤ) := by simp
   rw [hcast, ZMod.stdAddChar_coe]
   congr 1
   push_cast
   ring
 rw [heq]
 exact half_character_norm _
end E

namespace E
noncomputable def residueCollision {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) : ℝ :=
 ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
   ‖cyclicFourier (fun r => (residueMass X r : ℂ)) h‖ ^ 2
theorem residueCollision_nonneg {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) : 0 ≤ residueCollision X := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem residueCollision_identity {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) :
   residueCollision X + 1 = (q : ℝ) * ∑ r : ZMod q, residueMass X r ^ 2 := by
 have hz : cyclicFourier (fun r => (residueMass X r : ℂ)) (0 : ZMod q) = 1 := by
   rw [cyclicFourier_zero]
   exact_mod_cast residueMass_sum X
 have hnorm : (∑ r : ZMod q, ‖(residueMass X r : ℂ)‖ ^ 2) =
     ∑ r : ZMod q, residueMass X r ^ 2 := by
   apply Finset.sum_congr rfl
   intro r _
   simp
 have hsum := Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
   (fun h => ‖cyclicFourier (fun r => (residueMass X r : ℂ)) h‖ ^ 2) (Finset.mem_univ 0)
 rw [hz, norm_one, one_pow, cyclic_parseval, hnorm] at hsum
 exact hsum
theorem residueSupport_collision_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
   (X : Ω → ZMod q) :
   (q : ℝ) ≤ (residueSupport X).card * (residueCollision X + 1) := by
 let S := residueSupport X
 have hsum : (∑ r ∈ S, residueMass X r) = 1 := residueMass_sum_support X
 have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun r => residueMass X r)
 simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum] at hcs
 have hsub : (∑ r ∈ S, residueMass X r ^ 2) ≤ ∑ r : ZMod q, residueMass X r ^ 2 :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
 have hmul := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (α := ℝ) S.card)
 have hbase : (1 : ℝ) ≤ S.card * ∑ r : ZMod q, residueMass X r ^ 2 := by nlinarith only [hcs, hmul]
 calc
   (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
   _ ≤ (q : ℝ) * (S.card * ∑ r : ZMod q, residueMass X r ^ 2) :=
     mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
   _ = S.card * ((q : ℝ) * ∑ r : ZMod q, residueMass X r ^ 2) := by ring
   _ = _ := by rw [← residueCollision_identity X]
theorem residueSupport_large_of_collision_le_three {Ω : Type*} [Fintype Ω] [Nonempty Ω]
   {q : ℕ} [NeZero q] (X : Ω → ZMod q) (hX : residueCollision X ≤ 3) :
   (q : ℝ) / 4 ≤ (residueSupport X).card := by
 have h := residueSupport_collision_bound X
 have hmul := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) (residueSupport X).card)
 nlinarith
end E

namespace E
theorem nonzero_zmod_sum_eq_nat {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
   (∑ z ∈ (Finset.univ : Finset (ZMod q)).erase 0, f z) =
     ∑ h ∈ nonzeroFrequencies q, f (h : ZMod q) := by
 classical
 symm
 apply Finset.sum_bij (fun (h : ℕ) (_ : h ∈ nonzeroFrequencies q) => (h : ZMod q))
 · intro h hh
   have hb := (mem_nonzeroFrequencies q h).mp hh
   apply Finset.mem_erase.mpr
   refine ⟨?_, Finset.mem_univ _⟩
   intro hz
   have he := congrArg ZMod.val hz
   rw [ZMod.val_natCast_of_lt hb.2, ZMod.val_zero] at he
   exact hb.1 he
 · intro h hh l hl he
   have hhq := ((mem_nonzeroFrequencies q h).mp hh).2
   have hlq := ((mem_nonzeroFrequencies q l).mp hl).2
   have hv := congrArg ZMod.val he
   simpa only [ZMod.val_natCast_of_lt hhq, ZMod.val_natCast_of_lt hlq] using hv
 · intro z hz
   have hz0 := (Finset.mem_erase.mp hz).1
   refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
   apply (mem_nonzeroFrequencies q z.val).mpr
   exact ⟨fun h => hz0 ((ZMod.val_eq_zero z).mp h), ZMod.val_lt z⟩
 · intro h _
   rfl
end E

namespace E
def labelGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (ω : ι → Fin M) (j : Fin M) : Finset ι := Finset.univ.filter (fun i => ω i = j)
theorem mem_labelGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (ω : ι → Fin M) (j : Fin M) (i : ι) : i ∈ labelGroup ω j ↔ ω i = j := by
 simp only [labelGroup, Finset.mem_filter, Finset.mem_univ, true_and]
theorem labelGroup_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (ω : ι → Fin M) (j l : Fin M) (hjl : j ≠ l) : Disjoint (labelGroup ω j) (labelGroup ω l) := by
 apply Finset.disjoint_left.mpr
 intro i hi hj
 exact hjl (((mem_labelGroup ω j i).mp hi).symm.trans ((mem_labelGroup ω l i).mp hj))
theorem label_product_mean {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
   [Field 𝕂] [CharZero 𝕂] {M : ℕ} (j : Fin M) (w : ι → 𝕂) :
   uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) =
     ∏ i, (1 - (1 - w i) / (M : 𝕂)) := by
 have heq : (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) =
     (fun ω : ι → Fin M => ∏ i, if ω i = j then w i else 1) := by
   funext ω
   simp only [labelGroup, Finset.prod_filter]
 rw [heq, uniformMean_pi_prod (fun (i : ι) (a : Fin M) => if a = j then w i else 1)]
 apply Finset.prod_congr rfl
 intro i _
 simpa only [Fintype.card_fin] using uniformMean_ite_eq j (w i)
theorem label_product_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
   {M : ℕ} (j : Fin M) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
   uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) ≤
     Real.exp (-(∑ i, (1 - w i)) / (M : ℝ)) := by
 rw [label_product_mean]
 have hfactor : ∀ i, 0 ≤ 1 - (1 - w i) / (M : ℝ) := by
   intro i
   have h := uniformMean_nonneg (fun a : Fin M => if a = j then w i else 1) (by
     intro a
     split_ifs
     · exact hw i
     · norm_num)
   simpa only [uniformMean_ite_eq, Fintype.card_fin] using h
 calc
   _ ≤ ∏ i, Real.exp (-((1 - w i) / (M : ℝ))) := by
     apply Finset.prod_le_prod₀ (fun i _ => hfactor i)
     intro i _
     exact Real.one_sub_le_exp_neg _
   _ = Real.exp (∑ i, -((1 - w i) / (M : ℝ))) := (Real.exp_sum _ _).symm
   _ = _ := by
     congr 1
     rw [Finset.sum_neg_distrib, ← Finset.sum_div]
     ring
theorem label_cosine_product_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
   {M : ℕ} (j : Fin M) (φ : ι → ℝ) :
   uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j,
     Real.cos (Real.pi * φ i) ^ 2) ≤
     Real.exp (-(∑ i, Real.sin (Real.pi * φ i) ^ 2) / (M : ℝ)) := by
 have h := label_product_exp_bound j (fun i => Real.cos (Real.pi * φ i) ^ 2)
   (fun i => sq_nonneg _)
 have heq : ∀ i, 1 - Real.cos (Real.pi * φ i) ^ 2 = Real.sin (Real.pi * φ i) ^ 2 := by
   intro i
   nlinarith [Real.sin_sq_add_cos_sq (Real.pi * φ i)]
 simpa only [heq] using h
def sampledBases (R : Finset ℕ) {M : ℕ} (ω : R → Fin M) (j : Fin M) : Finset ℕ :=
 (labelGroup ω j).image (fun n => n.val)
theorem sampledBases_subset (R : Finset ℕ) {M : ℕ} (ω : R → Fin M) (j : Fin M) :
   sampledBases R ω j ⊆ R := by
 intro n hn
 obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
 exact i.prop
theorem sampledBases_disjoint (R : Finset ℕ) {M : ℕ} (ω : R → Fin M)
   (j l : Fin M) (hjl : j ≠ l) : Disjoint (sampledBases R ω j) (sampledBases R ω l) := by
 apply Finset.disjoint_left.mpr
 intro n hn hm
 obtain ⟨i, hi, hni⟩ := Finset.mem_image.mp hn
 obtain ⟨v, hv, hnv⟩ := Finset.mem_image.mp hm
 have hiv : i = v := Subtype.ext (hni.trans hnv.symm)
 subst v
 exact Finset.disjoint_left.mp (labelGroup_disjoint ω j l hjl) hi hv
theorem prod_sampledBases {𝕂 : Type*} [CommMonoid 𝕂] (R : Finset ℕ) {M : ℕ}
   (ω : R → Fin M) (j : Fin M) (w : ℕ → 𝕂) :
   (∏ n ∈ sampledBases R ω j, w n) = ∏ i ∈ labelGroup ω j, w i.val := by
 apply Finset.prod_image
 intro i _ v _ hiv
 exact Subtype.ext hiv
end E

namespace E
open Filter
open scoped Topology
theorem tendsto_fourier_decay_zero :
   Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) * logScale k ^ 8)) atTop (𝓝 0) := by
 have hg : Tendsto (fun k : ℕ => (k : ℝ) * logScale k ^ 8) atTop atTop := by
   refine tendsto_atTop_mono' atTop ?_
     (show Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
   filter_upwards [eventually_ge_atTop 1] with k hk
   have hK : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k (by omega))
   simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) k)
 simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hg
theorem eventually_fourier_decay_small (ε : ℝ) (hε : 0 < ε) :
   ∀ᶠ k : ℕ in atTop, Real.exp (-(k : ℝ) * logScale k ^ 8) < ε :=
 tendsto_fourier_decay_zero.eventually (gt_mem_nhds hε)
theorem good_degrees_collision_small
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
   (ε : ℝ) (hε : 0 < ε) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ c : ℕ, 0 < c → c ≤ fourierN k →
       powerCollisionSum (unreservedPopulation (fourierN k) k) k (c ^ k) (fourierT k) < ε := by
 obtain ⟨K₁, hK₁⟩ := good_degrees_fourier_decay hinput
 obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (eventually_fourier_decay_small ε hε)
 refine ⟨max K₁ K₂, ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hdecay⟩ := hK₁ Y (by omega)
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro c hc hcN
 exact (hdecay c hc hcN).trans_lt (hK₂ k (by omega))
end E

namespace E
noncomputable def subsetCosineProduct (G : Finset ℕ) (k q h : ℕ) : ℝ :=
 ∏ n ∈ G, Real.cos (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2
noncomputable def subsetCosineSum (G : Finset ℕ) (k q : ℕ) : ℝ :=
 ∑ h ∈ nonzeroFrequencies q, subsetCosineProduct G k q h
theorem subsetCosineProduct_nonneg (G : Finset ℕ) (k q h : ℕ) :
   0 ≤ subsetCosineProduct G k q h := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
theorem subsetCosineSum_nonneg (G : Finset ℕ) (k q : ℕ) :
   0 ≤ subsetCosineSum G k q := Finset.sum_nonneg (fun h _ => subsetCosineProduct_nonneg G k q h)
theorem mean_sampled_cosineProduct_le (R : Finset ℕ) (k q h : ℕ) {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : R → Fin M => subsetCosineProduct (sampledBases R ω j) k q h) ≤
     Real.exp (-finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) / M) := by
 calc
   _ = uniformMean (fun ω : R → Fin M => ∏ i ∈ labelGroup ω j,
       Real.cos (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) := by
     congr 1
     funext ω
     exact prod_sampledBases R ω j _
   _ ≤ Real.exp (-(∑ i : R, Real.sin (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) / M) :=
     label_cosine_product_bound j (fun i : R => (h : ℝ) / q * (i.val : ℝ) ^ k)
   _ = _ := by
     have hs : (∑ i : R, Real.sin (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) =
         finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) :=
       Finset.sum_coe_sort R (fun n : ℕ => Real.sin (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2)
     rw [hs]
theorem mean_sampled_cosineSum_le (R : Finset ℕ) (k q : ℕ) {M : ℕ} (j : Fin M)
   (H : ℝ) (hH : ∀ h ∈ nonzeroFrequencies q,
     H ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
   uniformMean (fun ω : R → Fin M => subsetCosineSum (sampledBases R ω j) k q) ≤
     (q : ℝ) * Real.exp (-H / M) := by
 have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M from j.isLt.trans_le' (Nat.zero_le _))
 change uniformMean (fun ω : R → Fin M => ∑ h ∈ nonzeroFrequencies q,
   subsetCosineProduct (sampledBases R ω j) k q h) ≤ _
 rw [uniformMean_finset_sum]
 calc
   _ ≤ ∑ _h ∈ nonzeroFrequencies q, Real.exp (-H / M) := by
     apply Finset.sum_le_sum
     intro h hh
     apply (mean_sampled_cosineProduct_le R k q h j).trans
     apply Real.exp_le_exp.mpr
     exact div_le_div_of_nonneg_right (neg_le_neg (hH h hh)) hM.le
   _ = ((nonzeroFrequencies q).card : ℝ) * Real.exp (-H / M) := by simp
   _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_nonzeroFrequencies_le q) (Real.exp_nonneg _)
theorem mean_label_cosine_decay_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
   (hp : FourierParameterConditions C k w)
   (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
   (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (j : Fin 8192) :
   uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 =>
     subsetCosineSum (sampledBases (unreservedPopulation (fourierN k) k) ω j) k (c ^ k)) ≤
       Real.exp (-(k : ℝ) * logScale k ^ 8) := by
 have he := mean_sampled_cosineSum_le (unreservedPopulation (fourierN k) k) k (c ^ k) j
   (fourierH k - 257) (fun h hh =>
     (uniform_energy_of_parameters C k w hp hw hmass hcenter c hc hcN h hh).le)
 have hk0 : 0 < k := by have := hp.degree_large; omega
 have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc
 have hlogc : Real.log (c : ℝ) ≤ logScale k ^ 8 + 2 :=
   (Real.log_le_log hcR (by exact_mod_cast hcN)).trans (log_fourierN_le k)
 have hlogq : Real.log ((c ^ k : ℕ) : ℝ) ≤ (k : ℝ) * (logScale k ^ 8 + 2) := by
   rw [Nat.cast_pow, Real.log_pow]
   exact mul_le_mul_of_nonneg_left hlogc hkR
 have hK8 : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk0)
 have hKk := mul_le_mul_of_nonneg_left hK8 hkR
 have hbudget : Real.log ((c ^ k : ℕ) : ℝ) + -(fourierH k - 257) / (8192 : ℝ) ≤
     -(k : ℝ) * logScale k ^ 8 := by
   unfold fourierH
   nlinarith only [hlogq, hKk]
 exact he.trans (nat_mul_exp_le_exp (c ^ k) _ _ hbudget)
end E

namespace E
noncomputable def powerBitSum (G : Finset ℕ) (k q : ℕ) (ω : G → Bool) : ZMod q :=
 bitSum (fun i : G => ((i.val ^ k : ℕ) : ZMod q)) ω
theorem powerBit_fourier_norm (G : Finset ℕ) (k q h : ℕ) [NeZero q] :
   ‖cyclicFourier (fun r => (residueMass (powerBitSum G k q) r : ℂ)) (h : ZMod q)‖ ^ 2 =
     subsetCosineProduct G k q h := by
 change ‖cyclicFourier (fun r => (residueMass
   (bitSum (fun i : G => ((i.val ^ k : ℕ) : ZMod q))) r : ℂ)) (h : ZMod q)‖ ^ 2 = _
 rw [bitSum_fourier_product, norm_prod, ← Finset.prod_pow]
 have hterm (i : G) :
     ‖(1 + ZMod.stdAddChar ((h : ZMod q) * ((i.val ^ k : ℕ) : ZMod q))) / 2‖ ^ 2 =
       Real.cos (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2 := by
   simpa only [Nat.cast_pow] using half_stdAddChar_norm q h (i.val ^ k)
 simp_rw [hterm]
 exact Finset.prod_coe_sort G (fun n : ℕ => Real.cos (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2)
theorem powerBit_collision_eq (G : Finset ℕ) (k q : ℕ) [NeZero q] :
   residueCollision (powerBitSum G k q) = subsetCosineSum G k q := by
 unfold residueCollision
 rw [nonzero_zmod_sum_eq_nat]
 apply Finset.sum_congr rfl
 intro h _
 exact powerBit_fourier_norm G k q h
noncomputable def representedResidues (G : Finset ℕ) (k q : ℕ) : Finset (ZMod q) :=
 G.powerset.image (fun S => ∑ n ∈ S, ((n ^ k : ℕ) : ZMod q))
theorem powerBit_support_subset_represented (G : Finset ℕ) (k q : ℕ) [NeZero q] :
   residueSupport (powerBitSum G k q) ⊆ representedResidues G k q := by
 classical
 intro r hr
 obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp hr
 let T : Finset G := Finset.univ.filter (fun i => ω i)
 let S : Finset ℕ := T.image (fun i => i.val)
 have hSG : S ⊆ G := by
   intro n hn
   obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
   exact i.prop
 have hsum : (∑ n ∈ S, ((n ^ k : ℕ) : ZMod q)) = powerBitSum G k q ω := by
   change (∑ n ∈ T.image (fun i => i.val), ((n ^ k : ℕ) : ZMod q)) = _
   rw [Finset.sum_image (by intro i _ j _ hij; exact Subtype.ext hij)]
   simp only [T, Finset.sum_filter, powerBitSum, bitSum]
 apply Finset.mem_image.mpr
 exact ⟨S, Finset.mem_powerset.mpr hSG, hsum.trans hω⟩
theorem representedResidues_large_of_cosineSum (G : Finset ℕ) (k q : ℕ) [NeZero q]
   (hsmall : subsetCosineSum G k q ≤ 3) :
   (q : ℝ) / 4 ≤ (representedResidues G k q).card := by
 have hc : residueCollision (powerBitSum G k q) ≤ 3 := by
   simpa only [powerBit_collision_eq] using hsmall
 have hs := residueSupport_large_of_collision_le_three (powerBitSum G k q) hc
 have hcard : ((residueSupport (powerBitSum G k q)).card : ℝ) ≤
     (representedResidues G k q).card := by
   exact_mod_cast Finset.card_le_card (powerBit_support_subset_represented G k q)
 exact hs.trans hcard
end E

namespace E
noncomputable def naturalResidueImage (A : Finset ℕ) (q : ℕ) : Finset (ZMod q) :=
 A.image (fun n : ℕ => (n : ZMod q))
theorem exists_new_residue_endpoint (A : Finset ℕ) (q : ℕ) (hq : 0 < q)
   (r : ZMod q) (hr : r ∈ naturalResidueImage A q) :
   ∃ n : ℕ, n ∈ A.image (fun a => a + q) ∧ n ∉ A ∧ (n : ZMod q) = r := by
 classical
 obtain ⟨a₀, ha₀, hr₀⟩ := Finset.mem_image.mp hr
 let S := A.filter (fun a : ℕ => (a : ZMod q) = r)
 have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hr₀⟩⟩
 let a := S.max' hS
 have haS : a ∈ S := Finset.max'_mem S hS
 have haA : a ∈ A := (Finset.mem_filter.mp haS).1
 have har : (a : ZMod q) = r := (Finset.mem_filter.mp haS).2
 have hnew : ((a + q : ℕ) : ZMod q) = r := by
   simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using har
 refine ⟨a + q, Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_, hnew⟩
 intro hn
 have hle := Finset.le_max' S (a + q) (Finset.mem_filter.mpr ⟨hn, hnew⟩)
 change a + q ≤ a at hle
 omega
theorem residue_endpoint_card_growth (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
   A.card + (naturalResidueImage A q).card ≤
     (A ∪ A.image (fun a => a + q)).card := by
 classical
 let R := naturalResidueImage A q
 choose f hf using (fun r : R => exists_new_residue_endpoint A q hq r.val r.prop)
 let D := (A.image (fun a => a + q)) \ A
 have hmap : ∀ r : R, f r ∈ D := by
   intro r
   exact Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
 have hinj : Function.Injective f := by
   intro r s hrs
   apply Subtype.ext
   exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hrs).trans (hf s).2.2)
 let g : R → D := fun r => ⟨f r, hmap r⟩
 have hg : Function.Injective g := by
   intro r s hrs
   exact hinj (congrArg Subtype.val hrs)
 have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
 have heq : (A ∪ A.image (fun a => a + q)).card = A.card + D.card := by
   rw [← Finset.union_sdiff_self_eq_union]
   apply Finset.card_union_of_disjoint
   apply Finset.disjoint_left.mpr
   intro n hn hm
   exact (Finset.mem_sdiff.mp hm).2 hn
 rw [heq]
 exact Nat.add_le_add_left hc _
end E

namespace E
def finitePowerSums (G : Finset ℕ) (k : ℕ) : Finset ℕ :=
 G.powerset.image (fun S => ∑ n ∈ S, n ^ k)
theorem zero_mem_finitePowerSums (G : Finset ℕ) (k : ℕ) :
   0 ∈ finitePowerSums G k := by
 classical
 exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
theorem finitePowerSums_mono {G H : Finset ℕ} (h : G ⊆ H) (k : ℕ) :
   finitePowerSums G k ⊆ finitePowerSums H k := by
 classical
 intro m hm
 obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
 exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans h), rfl⟩
theorem naturalResidueImage_finitePowerSums (G : Finset ℕ) (k q : ℕ) :
   naturalResidueImage (finitePowerSums G k) q = representedResidues G k q := by
 classical
 unfold naturalResidueImage finitePowerSums representedResidues
 rw [Finset.image_image]
 apply Finset.image_congr
 intro S _
 simp only [Function.comp_apply, Nat.cast_sum]
theorem finitePowerSums_insert (G : Finset ℕ) (k b : ℕ) (hb : b ∉ G) :
   finitePowerSums (insert b G) k =
     finitePowerSums G k ∪ (finitePowerSums G k).image (fun a => a + b ^ k) := by
 classical
 unfold finitePowerSums
 rw [Finset.powerset_insert, Finset.image_union, Finset.image_image]
 congr 1
 rw [Finset.image_image]
 apply Finset.image_congr
 intro S hS
 have hbS : b ∉ S := fun h => hb ((Finset.mem_powerset.mp hS) h)
 simp only [Function.comp_apply, Finset.sum_insert hbS, Nat.add_comm]
theorem finitePowerSums_insert_growth (G : Finset ℕ) (k b : ℕ)
   (hb0 : 0 < b) (hb : b ∉ G) :
   (finitePowerSums G k).card + (representedResidues G k (b ^ k)).card ≤
     (finitePowerSums (insert b G) k).card := by
 rw [finitePowerSums_insert G k b hb]
 have h := residue_endpoint_card_growth (finitePowerSums G k) (b ^ k) (by positivity)
 simpa only [naturalResidueImage_finitePowerSums] using h
theorem representedResidues_mono {G H : Finset ℕ} (h : G ⊆ H) (k q : ℕ) :
   representedResidues G k q ⊆ representedResidues H k q := by
 classical
 rw [← naturalResidueImage_finitePowerSums, ← naturalResidueImage_finitePowerSums]
 exact Finset.image_subset_image (finitePowerSums_mono h k)
theorem finitePowerSums_union_growth (G B : Finset ℕ) (k : ℕ)
   (hdisj : Disjoint G B) (hpos : ∀ b ∈ B, 0 < b) :
   (finitePowerSums G k).card +
     (∑ b ∈ B, (representedResidues G k (b ^ k)).card) ≤
     (finitePowerSums (G ∪ B) k).card := by
 classical
 induction B using Finset.induction_on with
 | empty => simp [finitePowerSums]
 | @insert b B hb ih =>
   have hGB : Disjoint G B := hdisj.mono_right (Finset.subset_insert _ _)
   have hbG : b ∉ G := fun h => (Finset.disjoint_left.mp hdisj) h (Finset.mem_insert_self _ _)
   have hbGB : b ∉ G ∪ B := by simp only [Finset.mem_union, not_or]; exact ⟨hbG, hb⟩
   have hbase := ih hGB (fun c hc => hpos c (Finset.mem_insert_of_mem hc))
   have hnew := finitePowerSums_insert_growth (G ∪ B) k b
     (hpos b (Finset.mem_insert_self _ _)) hbGB
   have hres := Finset.card_le_card (representedResidues_mono
     (show G ⊆ G ∪ B from Finset.subset_union_left) k (b ^ k))
   have hset : G ∪ insert b B = insert b (G ∪ B) := by
     ext n
     simp only [Finset.mem_union, Finset.mem_insert]
     tauto
   rw [Finset.sum_insert hb, hset]
   omega
end E

namespace E
theorem exists_disjoint_subsets_of_uniform_card {ι α : Type*} [Fintype ι]
   [DecidableEq ι] [DecidableEq α] (F : ι → Finset α) (s : ℕ)
   (hF : ∀ i, Fintype.card ι * s ≤ (F i).card) :
   ∃ B : ι → Finset α, (∀ i, B i ⊆ F i) ∧ (∀ i, (B i).card = s) ∧
     ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
 classical
 let T : ι × Fin s → Finset α := fun x => F x.1
 have hhall : ∀ A : Finset (ι × Fin s), A.card ≤ (A.biUnion T).card := by
   intro A
   by_cases hA : A.Nonempty
   · obtain ⟨x, hx⟩ := hA
     calc
       A.card ≤ Fintype.card (ι × Fin s) := Finset.card_le_univ A
       _ = Fintype.card ι * s := by simp
       _ ≤ (F x.1).card := hF x.1
       _ ≤ (A.biUnion T).card := Finset.card_le_card (by
         intro a ha
         exact Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)
   · simp only [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty,
       Finset.biUnion_empty]
     exact Nat.zero_le _
 obtain ⟨f, hf, hmem⟩ :=
   (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hhall
 let B : ι → Finset α := fun i => Finset.univ.image (fun t : Fin s => f (i, t))
 refine ⟨B, ?_, ?_, ?_⟩
 · intro i a ha
   obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
   exact hmem (i, t)
 · intro i
   have hinj : Function.Injective (fun t : Fin s => f (i, t)) := by
     intro t u htu
     exact congrArg Prod.snd (hf htu)
   change (Finset.univ.image (fun t : Fin s => f (i, t))).card = s
   rw [Finset.card_image_of_injective _ hinj]
   simp
 · intro i j hij
   apply Finset.disjoint_left.mpr
   intro a hai haj
   obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hai
   obtain ⟨u, _, hu⟩ := Finset.mem_image.mp haj
   exact hij (congrArg Prod.fst (hf (ht.trans hu.symm)))
end E

namespace E
theorem uniformMean_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
   uniformMean (fun ω => f ω - g ω) = uniformMean f - uniformMean g := by
 simp only [uniformMean, Finset.sum_sub_distrib, sub_div]
theorem uniformMean_comm {Ω Α : Type*} [Fintype Ω] [Fintype Α] (f : Ω → Α → ℝ) :
   uniformMean (fun ω => uniformMean (f ω)) =
     uniformMean (fun a => uniformMean (fun ω => f ω a)) := by
 simp only [uniformMean, ← Finset.sum_div, div_div]
 rw [Finset.sum_comm, mul_comm]
theorem uniformMean_pi_eval {ι κ : Type*} [Fintype ι] [DecidableEq ι]
   [Fintype κ] [Nonempty κ] (i₀ : ι) (f : κ → ℝ) :
   uniformMean (fun ω : ι → κ => f (ω i₀)) = uniformMean f := by
 have hp := uniformMean_pi_prod (fun (i : ι) (a : κ) => if i = i₀ then f a else (1 : ℝ))
 have hleft : (fun ω : ι → κ => ∏ i, if i = i₀ then f (ω i) else (1 : ℝ)) =
     (fun ω : ι → κ => f (ω i₀)) := by
   funext ω
   simp
 have hlocal (i : ι) : uniformMean (fun a : κ => if i = i₀ then f a else (1 : ℝ)) =
     if i = i₀ then uniformMean f else 1 := by
   by_cases hi : i = i₀ <;> simp [hi, uniformMean_const]
 rw [hleft] at hp
 simp_rw [hlocal] at hp
 simpa using hp
theorem uniformMean_pi_two {ι κ : Type*} [Fintype ι] [DecidableEq ι]
   [Fintype κ] [Nonempty κ] (i j : ι) (hij : i ≠ j) (f g : κ → ℝ) :
   uniformMean (fun ω : ι → κ => f (ω i) * g (ω j)) = uniformMean f * uniformMean g := by
 have hp := uniformMean_pi_prod (fun (l : ι) (a : κ) =>
   (if l = i then f a else (1 : ℝ)) * (if l = j then g a else 1))
 have hleft : (fun ω : ι → κ => ∏ l,
     (if l = i then f (ω l) else (1 : ℝ)) * (if l = j then g (ω l) else 1)) =
     (fun ω : ι → κ => f (ω i) * g (ω j)) := by
   funext ω
   rw [Finset.prod_mul_distrib]
   simp
 have hlocal (l : ι) : uniformMean (fun a : κ =>
     (if l = i then f a else (1 : ℝ)) * (if l = j then g a else 1)) =
     (if l = i then uniformMean f else 1) * (if l = j then uniformMean g else 1) := by
   by_cases hli : l = i
   · subst l
     simp [hij]
   · by_cases hlj : l = j
     · subst l
       simp [hli]
     · simp [hli, hlj, uniformMean_const]
 rw [hleft] at hp
 simp_rw [hlocal] at hp
 rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq'] at hp
 exact hp
end E

namespace E
def labelHit {M : ℕ} (j a : Fin M) : ℝ := if a = j then 1 else 0
noncomputable def centeredLabelHit {M : ℕ} (j a : Fin M) : ℝ := labelHit j a - 1 / (M : ℝ)
theorem mean_labelHit {M : ℕ} (j : Fin M) : uniformMean (labelHit j) = 1 / (M : ℝ) := by
 simp [uniformMean, labelHit]
theorem mean_centeredLabelHit {M : ℕ} (j : Fin M) : uniformMean (centeredLabelHit j) = 0 := by
 let _ : Nonempty (Fin M) := ⟨j⟩
 change uniformMean (fun a : Fin M => labelHit j a - (fun _ : Fin M => 1 / (M : ℝ)) a) = 0
 rw [uniformMean_sub, mean_labelHit, uniformMean_const, sub_self]
theorem mean_centeredLabelHit_square {M : ℕ} (j : Fin M) :
   uniformMean (fun a : Fin M => centeredLabelHit j a ^ 2) =
     (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) := by
 let _ : Nonempty (Fin M) := ⟨j⟩
 have heq : (fun a : Fin M => centeredLabelHit j a ^ 2) =
     (fun a : Fin M => labelHit j a * (1 - 2 / (M : ℝ)) + (1 / (M : ℝ)) ^ 2) := by
   funext a
   by_cases ha : a = j
   · simp only [centeredLabelHit, labelHit, ite_eq_left ha]
     ring
   · simp only [centeredLabelHit, labelHit, ite_eq_right ha, zero_mul, zero_add, zero_sub, neg_sq]
 rw [heq, uniformMean_add, uniformMean_mul_const, mean_labelHit, uniformMean_const]
 ring
theorem mean_centeredLabelHit_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (j : Fin M) (a b : ι) :
   uniformMean (fun ω : ι → Fin M => centeredLabelHit j (ω a) * centeredLabelHit j (ω b)) =
     if a = b then (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) else 0 := by
 let _ : Nonempty (Fin M) := ⟨j⟩
 by_cases hab : a = b
 · subst b
   rw [ite_eq_left rfl]
   have heq : (fun ω : ι → Fin M => centeredLabelHit j (ω a) * centeredLabelHit j (ω a)) =
       (fun ω : ι → Fin M => centeredLabelHit j (ω a) ^ 2) := by funext ω; ring
   rw [heq, uniformMean_pi_eval a (fun x : Fin M => centeredLabelHit j x ^ 2), mean_centeredLabelHit_square]
 · rw [ite_eq_right hab, uniformMean_pi_two a b hab, mean_centeredLabelHit, mul_zero]
end E

namespace E
theorem uniformMean_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
   uniformMean (fun ω => c * f ω) = c * uniformMean f := by
 simpa only [mul_comm] using uniformMean_mul_const f c
noncomputable def labelWeightSum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) : ℝ := ∑ i ∈ labelGroup ω j, a i
theorem labelWeightSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) :
   labelWeightSum a ω j = ∑ i, a i * labelHit j (ω i) := by
 simp only [labelWeightSum, labelGroup, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro i _
 by_cases hi : ω i = j <;> simp [labelHit, hi]
theorem mean_labelWeightSum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (j : Fin M) :
   uniformMean (fun ω : ι → Fin M => labelWeightSum a ω j) = (1 / (M : ℝ)) * ∑ i, a i := by
 let _ : Nonempty (Fin M) := ⟨j⟩
 simp only [labelWeightSum_eq, uniformMean_sum, uniformMean_const_mul,
   uniformMean_pi_eval, mean_labelHit]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 ring
theorem centered_labelWeightSum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) :
   labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i =
     ∑ i, a i * centeredLabelHit j (ω i) := by
 rw [labelWeightSum_eq]
 simp only [centeredLabelHit, mul_sub, Finset.sum_sub_distrib]
 rw [← Finset.sum_mul]
 ring
theorem labelWeight_variance {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (j : Fin M) :
   uniformMean (fun ω : ι → Fin M =>
     (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) =
       (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) * ∑ i, a i ^ 2 := by
 let _ : Nonempty (Fin M) := ⟨j⟩
 have heq : (fun ω : ι → Fin M =>
     (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) =
     (fun ω : ι → Fin M => ∑ i, ∑ l,
       (a i * a l) * (centeredLabelHit j (ω i) * centeredLabelHit j (ω l))) := by
   funext ω
   rw [centered_labelWeightSum, pow_two, Fintype.sum_mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   apply Finset.sum_congr rfl
   intro l _
   ring
 rw [heq]
 simp_rw [uniformMean_sum, uniformMean_const_mul, mean_centeredLabelHit_pair]
 simp only [mul_ite, mul_zero]
 simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 ring
theorem labelWeight_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
   (a : ι → ℝ) (j : Fin M) :
   uniformMean (fun ω : ι → Fin M =>
     (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) ≤
       (1 / (M : ℝ)) * ∑ i, a i ^ 2 := by
 rw [labelWeight_variance]
 have hp : (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ≤ 1 / (M : ℝ) := by nlinarith [sq_nonneg (1 / (M : ℝ))]
 exact mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
end E

namespace E
theorem positive_power_sum_bound (U k : ℕ) :
   (∑ n ∈ Finset.Icc 1 U, (n : ℝ) ^ k) ≤
     ((U + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
 have hmono : MonotoneOn (fun x : ℝ => x ^ k) (Set.Icc ((1 : ℕ) : ℝ) ((U + 1 : ℕ) : ℝ)) := by
   intro a ha b _ hab
   exact pow_le_pow_left₀ (by linarith [ha.1]) hab k
 have hi := hmono.sum_le_integral_Ico (show 1 ≤ U + 1 by omega)
 simp only [Nat.cast_one] at hi
 rw [integral_pow, one_pow] at hi
 have hi' : (∑ n ∈ Finset.Ico 1 (U + 1), (n : ℝ) ^ k) ≤
     (((U + 1 : ℕ) : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := by
   simpa only [Nat.cast_add, Nat.cast_one] using hi
 have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
 have hfinal : (∑ n ∈ Finset.Ico 1 (U + 1), (n : ℝ) ^ k) ≤
     ((U + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
   have hdiv := div_le_div_of_nonneg_right
     (show ((U + 1 : ℕ) : ℝ) ^ (k + 1) - 1 ≤ ((U + 1 : ℕ) : ℝ) ^ (k + 1) by linarith) hk.le
   exact hi'.trans hdiv
 simpa only [Finset.Ico_add_one_right_eq_Icc] using hfinal
theorem unreservedEndpoint_add_one_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
   unreservedEndpoint N k + 1 ≤ N := by
 have hdiv : 1 ≤ N / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkN)
 have hle : N / k ≤ N := Nat.div_le_self N k
 unfold unreservedEndpoint
 omega
theorem unreserved_power_sum_bound (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) (d : ℕ) :
   (∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ d) ≤
     (N : ℝ) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
 have hsub : unreservedPopulation N k ⊆ Finset.Icc 1 (unreservedEndpoint N k) :=
   Finset.sdiff_subset
 have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
   (fun n _ _ => pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d)
 have hpow : ((unreservedEndpoint N k + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (d + 1) := by
   gcongr
   exact_mod_cast unreservedEndpoint_add_one_le N k hk hkN
 exact hsum.trans ((positive_power_sum_bound (unreservedEndpoint N k) d).trans
   (div_le_div_of_nonneg_right hpow (by positivity)))
theorem unreserved_power_square_sum_bound (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
   (∑ n ∈ unreservedPopulation N k, ((n : ℝ) ^ k) ^ 2) ≤ (N : ℝ) ^ (2 * k + 1) := by
 have hsum := unreserved_power_sum_bound N k hk hkN (2 * k)
 have hden : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
 have hdiv := div_le_self (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) (2 * k + 1)) hden
 calc
   _ = ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ (2 * k) := by
     apply Finset.sum_congr rfl
     intro n _
     rw [← pow_mul, Nat.mul_comm k 2]
   _ ≤ _ := hsum.trans hdiv
end E

namespace E
noncomputable def sampledPowerSum (R : Finset ℕ) (k : ℕ) {M : ℕ}
   (ω : R → Fin M) (j : Fin M) : ℝ := ∑ n ∈ sampledBases R ω j, (n : ℝ) ^ k
theorem sampledPowerSum_eq (R : Finset ℕ) (k : ℕ) {M : ℕ}
   (ω : R → Fin M) (j : Fin M) :
   sampledPowerSum R k ω j = labelWeightSum (fun i : R => (i.val : ℝ) ^ k) ω j := by
 apply Finset.sum_image
 intro i _ v _ hiv
 exact Subtype.ext hiv
theorem mean_sampledPowerSum (R : Finset ℕ) (k : ℕ) {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : R → Fin M => sampledPowerSum R k ω j) =
     (1 / (M : ℝ)) * ∑ n ∈ R, (n : ℝ) ^ k := by
 simp only [sampledPowerSum_eq, mean_labelWeightSum]
 have hs : (∑ i : R, (i.val : ℝ) ^ k) = ∑ n ∈ R, (n : ℝ) ^ k :=
   Finset.sum_coe_sort R (fun n : ℕ => (n : ℝ) ^ k)
 rw [hs]
theorem sampledPowerSum_variance_le (R : Finset ℕ) (k : ℕ) {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : R → Fin M =>
     (sampledPowerSum R k ω j - (1 / (M : ℝ)) * ∑ n ∈ R, (n : ℝ) ^ k) ^ 2) ≤
       (1 / (M : ℝ)) * ∑ n ∈ R, ((n : ℝ) ^ k) ^ 2 := by
 have h := labelWeight_variance_le (fun i : R => (i.val : ℝ) ^ k) j
 have hs : (∑ i : R, (i.val : ℝ) ^ k) = ∑ n ∈ R, (n : ℝ) ^ k :=
   Finset.sum_coe_sort R (fun n : ℕ => (n : ℝ) ^ k)
 have hs2 : (∑ i : R, ((i.val : ℝ) ^ k) ^ 2) = ∑ n ∈ R, ((n : ℝ) ^ k) ^ 2 :=
   Finset.sum_coe_sort R (fun n : ℕ => ((n : ℝ) ^ k) ^ 2)
 simpa only [sampledPowerSum_eq, hs, hs2] using h
theorem unreserved_span_mean_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
   {M : ℕ} (j : Fin M) :
   (1 / (M : ℝ)) * (∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k) ≤
     (N : ℝ) ^ (k + 1) / ((M : ℝ) * k) := by
 have hM : (0 : ℝ) < M := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hsum := unreserved_power_sum_bound N k hk hkN k
 calc
   _ ≤ (1 / (M : ℝ)) * ((N : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
     mul_le_mul_of_nonneg_left hsum (by positivity)
   _ = (N : ℝ) ^ (k + 1) / ((M : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
   _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; nlinarith)
theorem unreserved_span_variance_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
   {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : unreservedPopulation N k → Fin M =>
     (sampledPowerSum (unreservedPopulation N k) k ω j -
       (1 / (M : ℝ)) * ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k) ^ 2) ≤
         (N : ℝ) ^ (2 * k + 1) / M := by
 have h := sampledPowerSum_variance_le (unreservedPopulation N k) k j
 have hb := mul_le_mul_of_nonneg_left (unreserved_power_square_sum_bound N k hk hkN)
   (show 0 ≤ 1 / (M : ℝ) by positivity)
 exact h.trans (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hb)
end E

namespace E
noncomputable def eventIndicator (P : Prop) : ℝ := by
 classical
 exact if P then 1 else 0
theorem eventIndicator_nonneg (P : Prop) : 0 ≤ eventIndicator P := by
 classical
 unfold eventIndicator
 split_ifs <;> norm_num
theorem exists_lt_of_uniformMean_lt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
   (f : Ω → ℝ) (a : ℝ) (hmean : uniformMean f < a) : ∃ ω, f ω < a := by
 by_contra h
 push Not at h
 have hm := uniformMean_mono (fun _ : Ω => a) f h
 rw [uniformMean_const] at hm
 linarith
theorem uniformMean_event_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (P : Ω → Prop)
   (B : ℝ) (hB : 0 < B) (hf : ∀ ω, 0 ≤ f ω)
   (hP : ∀ ω, P ω → B ≤ f ω) :
   uniformMean (fun ω => eventIndicator (P ω)) ≤ uniformMean f / B := by
 classical
 have hpoint : ∀ ω, eventIndicator (P ω) * B ≤ f ω := by
   intro ω
   by_cases h : P ω
   · simpa only [eventIndicator, ite_eq_left h, one_mul] using hP ω h
   · simpa only [eventIndicator, ite_eq_right h, zero_mul] using hf ω
 have hm := uniformMean_mono (fun ω => eventIndicator (P ω) * B) f hpoint
 rw [uniformMean_mul_const] at hm
 exact (le_div_iff₀ hB).mpr hm
theorem finite_bad_event_selection {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
   (P : ι → Ω → Prop)
   (hbad : (∑ i, uniformMean (fun ω => eventIndicator (P i ω))) < 1) :
   ∃ ω : Ω, ∀ i, ¬ P i ω := by
 classical
 have hm : uniformMean (fun ω => ∑ i, eventIndicator (P i ω)) < 1 := by
   rw [uniformMean_sum]
   exact hbad
 obtain ⟨ω, hω⟩ := exists_lt_of_uniformMean_lt _ 1 hm
 refine ⟨ω, ?_⟩
 intro i hi
 have hle : eventIndicator (P i ω) ≤ ∑ j, eventIndicator (P j ω) :=
   Finset.single_le_sum (fun j _ => eventIndicator_nonneg (P j ω)) (Finset.mem_univ i)
 have hI : eventIndicator (P i ω) = 1 := by simp only [eventIndicator, ite_eq_left hi]
 rw [hI] at hle
 linarith
end E

namespace E
theorem span_variance_ratio (N k M : ℕ) (hN : 0 < N) (hk : 0 < k) (hM : 0 < M) :
   ((N : ℝ) ^ (2 * k + 1) / M) / ((N : ℝ) ^ (k + 1) / ((M : ℝ) * k)) ^ 2 =
     (M : ℝ) * (k : ℝ) ^ 2 / N := by
 have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
 have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
 have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
 have hp : (N : ℝ) ^ (2 * k + 1) = ((N : ℝ) ^ k) ^ 2 * N := by
   rw [show 2 * k + 1 = k * 2 + 1 by omega, pow_add, pow_mul, pow_one]
 rw [hp, pow_succ]
 field_simp
 ring
theorem mean_large_span_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : unreservedPopulation N k → Fin M => eventIndicator
     (4 * ((N : ℝ) ^ (k + 1) / ((M : ℝ) * k)) ≤
       sampledPowerSum (unreservedPopulation N k) k ω j)) ≤
         (M : ℝ) * (k : ℝ) ^ 2 / N := by
 have hN : 0 < N := hk.trans_le hkN
 have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hNR : (0 : ℝ) < N := by exact_mod_cast hN
 have hMR : (0 : ℝ) < M := by exact_mod_cast hM
 let A := (N : ℝ) ^ (k + 1) / ((M : ℝ) * k)
 let μ := (1 / (M : ℝ)) * ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k
 have hA : 0 < A := by dsimp only [A]; positivity
 have hμ : μ ≤ A := unreserved_span_mean_le N k hk hkN j
 have hpoint : ∀ ω : unreservedPopulation N k → Fin M,
     4 * A ≤ sampledPowerSum (unreservedPopulation N k) k ω j →
     A ^ 2 ≤ (sampledPowerSum (unreservedPopulation N k) k ω j - μ) ^ 2 := by
   intro ω hω
   have hdiff : A ≤ sampledPowerSum (unreservedPopulation N k) k ω j - μ := by linarith
   exact pow_le_pow_left₀ hA.le hdiff 2
 have hmark := uniformMean_event_le
   (fun ω : unreservedPopulation N k → Fin M => (sampledPowerSum (unreservedPopulation N k) k ω j - μ) ^ 2)
   (fun ω => 4 * A ≤ sampledPowerSum (unreservedPopulation N k) k ω j)
   (A ^ 2) (by positivity) (fun _ => sq_nonneg _) hpoint
 have hvar := unreserved_span_variance_le N k hk hkN j
 have hdiv := div_le_div_of_nonneg_right hvar (sq_nonneg A)
 have hratio := span_variance_ratio N k M hN hk hM
 exact hmark.trans (hdiv.trans_eq hratio)
end E

namespace E
open Filter
theorem degree_le_fourierN (k : ℕ) : k ≤ fourierN k := by
 by_cases hk : k = 0
 · simp only [hk, Nat.zero_le]
 · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
   have hK : 1 ≤ logScale k := logScale_ge_one k hk0
   have hp : logScale k ≤ logScale k ^ 8 := by
     simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ 8 by decide)
   have h := (degree_le_exp_logScale k hk0).trans
     ((Real.exp_le_exp.mpr hp).trans (fourierN_bounds k).1)
   exact_mod_cast h
theorem eventually_span_failure_small (ε : ℝ) (hε : 0 < ε) :
   ∀ᶠ k : ℕ in atTop, (8192 : ℝ) * (k : ℝ) ^ 2 / fourierN k < ε := by
 filter_upwards [eventually_monomial_exp_dominated 2 0 0 (16384 / ε) (by positivity)] with k hk
 simp only [pow_zero, zero_mul, Real.exp_zero, mul_one] at hk
 have hA : 0 ≤ logScale k ^ 8 := by positivity
 have hdom : (16384 / ε) * (k : ℝ) ^ 2 ≤ fourierN k :=
   hk.trans ((Real.exp_le_exp.mpr (by linarith : logScale k ^ 8 / 4 ≤ logScale k ^ 8)).trans
     (fourierN_bounds k).1)
 have hm := mul_le_mul_of_nonneg_right hdom hε.le
 have heq : (16384 / ε) * (k : ℝ) ^ 2 * ε = 16384 * (k : ℝ) ^ 2 := by
   field_simp
 rw [heq] at hm
 have hN : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
 have hh : (8192 : ℝ) * (k : ℝ) ^ 2 / fourierN k ≤ ε / 2 := by
   apply (div_le_iff₀ hN).mpr
   nlinarith
 exact hh.trans_lt (by linarith)
end E

namespace E
noncomputable def finiteRowMean {Ω Α : Type*} (S : Finset Α) (f : Ω → Α → ℝ) (ω : Ω) : ℝ :=
 (∑ a ∈ S, f ω a) / S.card
theorem mean_finiteRowMean {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (f : Ω → Α → ℝ) :
   uniformMean (finiteRowMean S f) = (∑ a ∈ S, uniformMean (fun ω => f ω a)) / S.card := by
 unfold finiteRowMean
 simp only [div_eq_mul_inv]
 rw [uniformMean_mul_const, uniformMean_finset_sum]
theorem finiteRowMean_nonneg {Ω Α : Type*} (S : Finset Α) (f : Ω → Α → ℝ)
   (hf : ∀ ω a, a ∈ S → 0 ≤ f ω a) (ω : Ω) : 0 ≤ finiteRowMean S f ω := by
 exact div_nonneg (Finset.sum_nonneg (fun a ha => hf ω a ha)) (Nat.cast_nonneg _)
theorem mean_finiteRowMean_le {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (hS : S.Nonempty)
   (f : Ω → Α → ℝ) (δ : ℝ) (hf : ∀ a ∈ S, uniformMean (fun ω => f ω a) ≤ δ) :
   uniformMean (finiteRowMean S f) ≤ δ := by
 have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
 rw [mean_finiteRowMean]
 apply (div_le_iff₀ hcard).mpr
 have h := Finset.sum_le_sum hf
 simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
theorem eventIndicator_sum_card {Α : Type*} (S : Finset Α) (P : Α → Prop) [DecidablePred P] :
   (∑ a ∈ S, eventIndicator (P a)) = ((S.filter P).card : ℝ) := by
 classical
 calc
   _ = ∑ a ∈ S, if P a then (1 : ℝ) else 0 := by
     apply Finset.sum_congr rfl
     intro a _
     by_cases h : P a <;> simp [eventIndicator, h]
   _ = _ := Finset.sum_boole P S
theorem complement_filter_half {Α : Type*} (S : Finset Α) (hS : S.Nonempty) (P : Α → Prop) [DecidablePred P]
   (hmean : (∑ a ∈ S, eventIndicator (P a)) / S.card < (1 : ℝ) / 2) :
   (S.card : ℝ) / 2 ≤ ((S.filter (fun a => ¬ P a)).card : ℝ) := by
 classical
 have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
 have hsum : (∑ a ∈ S, eventIndicator (P a)) +
     (∑ a ∈ S, eventIndicator (¬ P a)) = S.card := by
   rw [← Finset.sum_add_distrib]
   have hp : ∀ a, eventIndicator (P a) + eventIndicator (¬ P a) = 1 := by
     intro a
     by_cases h : P a <;> simp [eventIndicator, h]
   simp only [hp, Finset.sum_const, nsmul_eq_mul, mul_one]
 rw [eventIndicator_sum_card] at hsum
 have hmul := (div_lt_iff₀ hcard).mp hmean
 rw [eventIndicator_sum_card] at hmul
 rw [eventIndicator_sum_card] at hsum
 linarith
theorem mean_bad_row_le {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (hS : S.Nonempty)
   (P : Ω → Α → Prop) (δ : ℝ)
   (hP : ∀ a ∈ S, uniformMean (fun ω => eventIndicator (P ω a)) ≤ δ) :
   uniformMean (fun ω => eventIndicator
     ((1 : ℝ) / 2 ≤ finiteRowMean S (fun ω a => eventIndicator (P ω a)) ω)) ≤ 2 * δ := by
 have hm := mean_finiteRowMean_le S hS (fun ω a => eventIndicator (P ω a)) δ hP
 have hmark := uniformMean_event_le
   (finiteRowMean S (fun ω a => eventIndicator (P ω a)))
   (fun ω => (1 : ℝ) / 2 ≤ finiteRowMean S (fun ω a => eventIndicator (P ω a)) ω)
   (1 / 2) (by norm_num)
   (finiteRowMean_nonneg S _ (fun _ _ _ => eventIndicator_nonneg _)) (fun _ h => h)
 linarith
end E

namespace E
open Filter
theorem mean_bad_support_le_cosineMean (R : Finset ℕ) (k q : ℕ) [NeZero q]
   {M : ℕ} (j : Fin M) :
   uniformMean (fun ω : R → Fin M => eventIndicator
     (((representedResidues (sampledBases R ω j) k q).card : ℝ) < (q : ℝ) / 4)) ≤
       uniformMean (fun ω : R → Fin M => subsetCosineSum (sampledBases R ω j) k q) / 3 := by
 apply uniformMean_event_le _ _ 3 (by norm_num)
 · intro ω
   exact subsetCosineSum_nonneg _ _ _
 · intro ω hbad
   by_contra hnot
   have hsmall : subsetCosineSum (sampledBases R ω j) k q ≤ 3 := by linarith
   have hsupport := representedResidues_large_of_cosineSum (sampledBases R ω j) k q hsmall
   linarith
theorem mean_bad_support_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
   (hp : FourierParameterConditions C k w)
   (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
   (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
     (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
   (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (j : Fin 8192) :
   uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 => eventIndicator
     (((representedResidues (sampledBases (unreservedPopulation (fourierN k) k) ω j)
       k (c ^ k)).card : ℝ) < ((c ^ k : ℕ) : ℝ) / 4)) ≤
         Real.exp (-(k : ℝ) * logScale k ^ 8) / 3 := by
 let _ : NeZero (c ^ k) := ⟨Nat.ne_of_gt (pow_pos hc _)⟩
 exact (mean_bad_support_le_cosineMean (unreservedPopulation (fourierN k) k) k (c ^ k) j).trans
   (div_le_div_of_nonneg_right (mean_label_cosine_decay_of_parameters C k w hp hw hmass
     hcenter c hc hcN j) (by norm_num))
theorem good_degrees_label_support_small
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
   (ε : ℝ) (hε : 0 < ε) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ c : ℕ, 0 < c → c ≤ fourierN k → ∀ j : Fin 8192,
       uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 => eventIndicator
         (((representedResidues (sampledBases (unreservedPopulation (fourierN k) k) ω j)
           k (c ^ k)).card : ℝ) < ((c ^ k : ℕ) : ℝ) / 4)) < ε := by
 obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
   (eventually_fourier_parameter_conditions flatNormConstant flatNormConstant_nonneg)
 obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (eventually_fourier_decay_small ε hε)
 refine ⟨max 1 (max K₁ K₂), ?_⟩
 intro Y hY
 have hYpos : 0 < Y := by omega
 obtain ⟨k, hkY, hk2Y, hcenter⟩ := exists_good_center_bound_from_cosine_existence hinput Y hYpos
 have hkpos : 0 < k := hYpos.trans_le hkY
 obtain ⟨w, hw, hmass, hnorm⟩ := flat_family_from_cosine_existence hinput k hkpos k hkpos le_rfl
 have hp := hK₁ k (by omega) w hmass hnorm
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro c hc hcN j
 have hb := mean_bad_support_of_parameters flatNormConstant k w hp hw hmass hcenter c hc hcN j
 have hsmall : Real.exp (-(k : ℝ) * logScale k ^ 8) / 3 ≤
     Real.exp (-(k : ℝ) * logScale k ^ 8) := by nlinarith [Real.exp_pos (-(k : ℝ) * logScale k ^ 8)]
 exact (hb.trans hsmall).trans_lt (hK₂ k (by omega))
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def groupLabel (j : Fin 128) : Fin 8192 := ⟨j.val, by omega⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem groupLabel_injective : Function.Injective groupLabel := by
 intro i j h
 apply Fin.ext
 exact congrArg (fun x : Fin 8192 => x.val) h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def supportBad (R : Finset ℕ) (k : ℕ) (ω : R → Fin 8192) (j : Fin 128) (c : ℕ) : Prop :=
 ((representedResidues (sampledBases R ω (groupLabel j)) k (c ^ k)).card : ℝ) <
   ((c ^ k : ℕ) : ℝ) / 4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
noncomputable def supportBadFraction (R C : Finset ℕ) (k : ℕ)
   (ω : R → Fin 8192) (j : Fin 128) : ℝ :=
 finiteRowMean C (fun ω c => eventIndicator (supportBad R k ω j c)) ω
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem select_groups_with_support_and_span (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
   (C : Finset ℕ) (hC : C.Nonempty)
   (hsupport : ∀ c ∈ C, ∀ j : Fin 128,
     uniformMean (fun ω : unreservedPopulation N k → Fin 8192 =>
       eventIndicator (supportBad (unreservedPopulation N k) k ω j c)) ≤ (1 : ℝ) / 4096)
   (hspan : (8192 : ℝ) * (k : ℝ) ^ 2 / N ≤ (1 : ℝ) / 4096) :
   ∃ ω : unreservedPopulation N k → Fin 8192, ∀ j : Fin 128,
     supportBadFraction (unreservedPopulation N k) C k ω j < (1 : ℝ) / 2 ∧
     sampledPowerSum (unreservedPopulation N k) k ω (groupLabel j) <
       4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k)) := by
 classical
 let R := unreservedPopulation N k
 let B := 4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))
 let P := fun (z : Fin 128 × Bool) (ω : R → Fin 8192) =>
   if z.2 then B ≤ sampledPowerSum R k ω (groupLabel z.1)
   else (1 : ℝ) / 2 ≤ supportBadFraction R C k ω z.1
 have hprob : ∀ z : Fin 128 × Bool,
     uniformMean (fun ω : R → Fin 8192 => eventIndicator (P z ω)) ≤ (1 : ℝ) / 2048 := by
   rintro ⟨j, b⟩
   cases b
   · have hrow := mean_bad_row_le C hC (fun ω c => supportBad R k ω j c) (1 / 4096)
       (fun c hc => hsupport c hc j)
     change uniformMean (fun ω : R → Fin 8192 => eventIndicator
       ((1 : ℝ) / 2 ≤ supportBadFraction R C k ω j)) ≤ _
     exact hrow.trans (by norm_num)
   · have hs := (mean_large_span_le N k hk hkN (groupLabel j)).trans hspan
     change uniformMean (fun ω : R → Fin 8192 => eventIndicator
       (B ≤ sampledPowerSum R k ω (groupLabel j))) ≤ _
     exact hs.trans (by norm_num)
 have hsum : (∑ z : Fin 128 × Bool, uniformMean (fun ω : R → Fin 8192 => eventIndicator (P z ω))) < 1 := by
   have h := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (Fin 128 × Bool))) => hprob z)
   norm_num at h
   linarith
 obtain ⟨ω, hω⟩ := finite_bad_event_selection P hsum
 refine ⟨ω, ?_⟩
 intro j
 have hs := hω (j, false)
 have hb := hω (j, true)
 exact ⟨lt_of_not_ge hs, lt_of_not_ge hb⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem good_degrees_selected_groups
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
     ∀ C : Finset ℕ, C.Nonempty → (∀ c ∈ C, 0 < c ∧ c ≤ fourierN k) →
       ∃ G : Fin 128 → Finset ℕ,
         (∀ j, G j ⊆ unreservedPopulation (fourierN k) k) ∧
         (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
         (∀ j, (∑ n ∈ G j, (n : ℝ) ^ k) <
           4 * ((fourierN k : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) ∧
         (∀ j, (C.card : ℝ) / 2 ≤
           ((C.filter (fun c => ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) := by
 classical
 obtain ⟨K₁, hK₁⟩ := good_degrees_label_support_small hinput (1 / 4096) (by norm_num)
 obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (eventually_span_failure_small (1 / 4096) (by norm_num))
 refine ⟨max 20 (max K₁ K₂), ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hsupport⟩ := hK₁ Y (by omega)
 have hk : 0 < k := by omega
 refine ⟨k, hkY, hk2Y, ?_⟩
 intro C hC hCN
 obtain ⟨ω, hω⟩ := select_groups_with_support_and_span (fourierN k) k hk (degree_le_fourierN k) C hC
   (fun c hc j => (hsupport c (hCN c hc).1 (hCN c hc).2 (groupLabel j)).le)
   (hK₂ k (by omega)).le
 let G := fun j : Fin 128 => sampledBases (unreservedPopulation (fourierN k) k) ω (groupLabel j)
 refine ⟨G, ?_, ?_, ?_, ?_⟩
 · intro j
   exact sampledBases_subset _ _ _
 · intro i j hij
   exact sampledBases_disjoint _ _ _ _ (fun h => hij (groupLabel_injective h))
 · intro j
   exact (hω j).2
 · intro j
   have hhalf := complement_filter_half C hC
     (supportBad (unreservedPopulation (fourierN k) k) k ω j) (hω j).1
   simpa only [supportBad, not_lt] using hhalf
end E

namespace E
def reserveCount (N k : ℕ) : ℕ := 512 * (N / (512 * k))
def reservedBases (N k : ℕ) : Finset ℕ := Finset.Icc (N - reserveCount N k + 1) N
theorem reserveCount_le_div (N k : ℕ) : reserveCount N k ≤ N / k := by
 unfold reserveCount
 rw [Nat.mul_comm 512 k, ← Nat.div_div_eq_div_mul]
 exact Nat.mul_div_le _ _
theorem reserveCount_le (N k : ℕ) : reserveCount N k ≤ N :=
 (reserveCount_le_div N k).trans (Nat.div_le_self N k)
theorem reserveCount_pos (N k : ℕ) (hk : 0 < k) (hN : 512 * k ≤ N) : 0 < reserveCount N k := by
 have hd : 1 ≤ N / (512 * k) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hN)
 unfold reserveCount
 omega
theorem reservedBases_card (N k : ℕ) : (reservedBases N k).card = reserveCount N k := by
 have h := reserveCount_le N k
 rw [reservedBases, Nat.card_Icc]
 omega
theorem reservedBases_nonempty (N k : ℕ) (hk : 0 < k) (hN : 512 * k ≤ N) :
   (reservedBases N k).Nonempty := by
 rw [← Finset.card_pos, reservedBases_card]
 exact reserveCount_pos N k hk hN
theorem reservedBases_positive (N k c : ℕ) (hc : c ∈ reservedBases N k) : 0 < c ∧ c ≤ N := by
 obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hc
 exact ⟨by omega, hu⟩
theorem reservedBases_above_unreserved (N k c : ℕ) (hc : c ∈ reservedBases N k) :
   unreservedEndpoint N k < c := by
 have hS := reserveCount_le_div N k
 have hl := (Finset.mem_Icc.mp hc).1
 unfold unreservedEndpoint
 omega
theorem reservedBases_disjoint (N k : ℕ) :
   Disjoint (reservedBases N k) (unreservedPopulation N k) := by
 apply Finset.disjoint_left.mpr
 intro c hc hr
 have hl := reservedBases_above_unreserved N k c hc
 have hu := ((mem_unreservedPopulation N k c).mp hr).1
 omega
theorem reserveCount_lower (N k : ℕ) (hk : 0 < k) (hN : 2048 * k ≤ N) :
   3 * (N : ℝ) / (4 * (k : ℝ)) ≤ reserveCount N k := by
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hrem := Nat.mod_lt N (show 0 < 512 * k by positivity)
 have heq := Nat.mod_add_div N (512 * k)
 have heqR : (N : ℝ) = ((N % (512 * k) : ℕ) : ℝ) + (reserveCount N k : ℝ) * k := by
   rw [reserveCount, Nat.cast_mul]
   have h := congrArg (fun a : ℕ => (a : ℝ)) heq
   push_cast at h
   nlinarith only [h]
 have hremR : ((N % (512 * k) : ℕ) : ℝ) < 512 * (k : ℝ) := by exact_mod_cast hrem
 have hNR : 2048 * (k : ℝ) ≤ N := by exact_mod_cast hN
 apply (div_le_iff₀ (by positivity)).mpr
 nlinarith
theorem reserved_power_lower (N k c : ℕ) (hk : 20 ≤ k) (hc : c ∈ reservedBases N k) :
   (N : ℝ) ^ k / 4 ≤ (c : ℝ) ^ k := by
 have hroot := quarter_rt_endpoint_le N k hk
 have hcU : (unreservedEndpoint N k : ℝ) ≤ c := by
   exact_mod_cast (reservedBases_above_unreserved N k c hc).le
 have hpow := pow_le_pow_left₀
   (show 0 ≤ (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) by positivity) (hroot.trans hcU) k
 rw [mul_pow, Real.rpow_inv_natCast_pow (by norm_num) (show k ≠ 0 by omega)] at hpow
 simpa only [div_eq_mul_inv, one_div, one_mul] using hpow
end E

namespace E
open Filter
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem eventually_reserve_large : ∀ᶠ k : ℕ in atTop, 2048 * k ≤ fourierN k := by
 filter_upwards [eventually_monomial_exp_dominated 1 0 0 2048 (by norm_num)] with k hk
 simp only [pow_one, pow_zero, zero_mul, Real.exp_zero, mul_one] at hk
 have hA : 0 ≤ logScale k ^ 8 := by positivity
 have hN : (2048 : ℝ) * k ≤ fourierN k := hk.trans
   ((Real.exp_le_exp.mpr (by linarith : logScale k ^ 8 / 4 ≤ logScale k ^ 8)).trans (fourierN_bounds k).1)
 exact_mod_cast hN
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem good_degrees_reserved_groups
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
     ∃ G : Fin 128 → Finset ℕ,
       (∀ j, G j ⊆ unreservedPopulation (fourierN k) k) ∧
       (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
       (∀ j, (∑ n ∈ G j, (n : ℝ) ^ k) <
         4 * ((fourierN k : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) ∧
       (∀ j, (reserveCount (fourierN k) k : ℝ) / 2 ≤
         (((reservedBases (fourierN k) k).filter (fun c =>
           ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) := by
 classical
 obtain ⟨K₁, hK₁⟩ := good_degrees_selected_groups hinput
 obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp eventually_reserve_large
 refine ⟨max 20 (max K₁ K₂), ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hgroups⟩ := hK₁ Y (by omega)
 have hk20 : 20 ≤ k := by omega
 have hlarge : 2048 * k ≤ fourierN k := hK₂ k (by omega)
 have hk0 : 0 < k := by omega
 have hreserve : (reservedBases (fourierN k) k).Nonempty :=
   reservedBases_nonempty (fourierN k) k hk0 (by omega)
 obtain ⟨G, hsub, hdisj, hspan, hgood⟩ := hgroups (reservedBases (fourierN k) k) hreserve
   (fun c hc => reservedBases_positive (fourierN k) k c hc)
 refine ⟨k, hkY, hk2Y, hk20, hlarge, G, hsub, hdisj, hspan, ?_⟩
 intro j
 simpa only [reservedBases_card] using hgood j
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def reserveGroupSize (N k : ℕ) : ℕ := N / (512 * k)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem reserved_good_allocation (N k : ℕ) (G : Fin 128 → Finset ℕ)
   (hgood : ∀ j, (reserveCount N k : ℝ) / 2 ≤
     (((reservedBases N k).filter (fun c =>
       ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) :
   ∃ B : Fin 128 → Finset ℕ,
     (∀ j, B j ⊆ reservedBases N k) ∧
     (∀ j, (B j).card = reserveGroupSize N k) ∧
     (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
     ∀ j c, c ∈ B j →
       ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card := by
 classical
 let F := fun j : Fin 128 => (reservedBases N k).filter (fun c =>
   ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)
 have hF : ∀ j, Fintype.card (Fin 128) * reserveGroupSize N k ≤ (F j).card := by
   intro j
   have h := hgood j
   change (reserveCount N k : ℝ) / 2 ≤ ((F j).card : ℝ) at h
   have hR : (reserveCount N k : ℝ) ≤ 2 * ((F j).card : ℝ) := by linarith
   have hN : reserveCount N k ≤ 2 * (F j).card := by exact_mod_cast hR
   simp only [Fintype.card_fin, reserveCount, reserveGroupSize] at *
   omega
 obtain ⟨B, hsub, hcard, hdisj⟩ :=
   exists_disjoint_subsets_of_uniform_card F (reserveGroupSize N k) hF
 refine ⟨B, ?_, hcard, hdisj, ?_⟩
 · intro j c hc
   exact (Finset.mem_filter.mp (hsub j hc)).1
 · intro j c hc
   exact (Finset.mem_filter.mp (hsub j hc)).2
end E

namespace E
theorem reserved_augmentation_card_lower (N k : ℕ) (G B : Finset ℕ)
   (hk : 20 ≤ k) (hB : B ⊆ reservedBases N k) (hdisj : Disjoint G B)
   (hgood : ∀ b ∈ B,
     ((b ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues G k (b ^ k)).card) :
   (B.card : ℝ) * (N : ℝ) ^ k / 16 ≤ (finitePowerSums (G ∪ B) k).card := by
 have hgrowth := finitePowerSums_union_growth G B k hdisj
   (fun b hb => (reservedBases_positive N k b (hB hb)).1)
 have hR : ((finitePowerSums G k).card : ℝ) +
     (∑ b ∈ B, ((representedResidues G k (b ^ k)).card : ℝ)) ≤
     (finitePowerSums (G ∪ B) k).card := by exact_mod_cast hgrowth
 have heach (b : ℕ) (hb : b ∈ B) :
     (N : ℝ) ^ k / 16 ≤ (representedResidues G k (b ^ k)).card := by
   have hp := reserved_power_lower N k b hk (hB hb)
   have hs := hgood b hb
   simp only [Nat.cast_pow] at hs
   linarith
 have hsum := Finset.sum_le_sum heach
 have hsum' : (B.card : ℝ) * (N : ℝ) ^ k / 16 ≤
     ∑ b ∈ B, ((representedResidues G k (b ^ k)).card : ℝ) := by
   simpa only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc] using hsum
 have hz : (0 : ℝ) ≤ (finitePowerSums G k).card := Nat.cast_nonneg _
 linarith
theorem reserveGroupSize_lower (N k : ℕ) (hk : 0 < k) (hN : 2048 * k ≤ N) :
   3 * (N : ℝ) / (2048 * (k : ℝ)) ≤ reserveGroupSize N k := by
 have h := reserveCount_lower N k hk hN
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have heq : (reserveCount N k : ℝ) = 512 * (reserveGroupSize N k : ℝ) := by
   simp only [reserveCount, reserveGroupSize, Nat.cast_mul, Nat.cast_ofNat]
 rw [heq] at h
 apply (div_le_iff₀ (by positivity)).mpr
 have h' := (div_le_iff₀ (show (0 : ℝ) < 4 * k by positivity)).mp h
 nlinarith
theorem selected_span_le_reserve_third (N k : ℕ) (hk : 0 < k)
   (hN : 2048 * k ≤ N) :
   4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k)) ≤
     (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k / 3 := by
 have hs := reserveGroupSize_lower N k hk hN
 have hkR : (0 : ℝ) < k := by exact_mod_cast hk
 have hmul := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (N : ℝ) ^ k by positivity)
 rw [pow_succ]
 calc
   4 * ((N : ℝ) ^ k * N / ((8192 : ℝ) * k)) =
       (3 * (N : ℝ) / (2048 * k) * (N : ℝ) ^ k) / 3 := by field_simp; ring
   _ ≤ _ := div_le_div_of_nonneg_right hmul (by norm_num)
theorem reserved_augmentation_span_upper (N k : ℕ) (G B : Finset ℕ)
   (hk : 0 < k) (hN : 2048 * k ≤ N) (hdisj : Disjoint G B)
   (hB : B ⊆ reservedBases N k) (hcard : B.card = reserveGroupSize N k)
   (hspan : (∑ n ∈ G, (n : ℝ) ^ k) <
     4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) :
   (∑ n ∈ G ∪ B, (n : ℝ) ^ k) <
     (4 : ℝ) / 3 * (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k := by
 have hG := hspan.trans_le (selected_span_le_reserve_third N k hk hN)
 have hBsum : (∑ n ∈ B, (n : ℝ) ^ k) ≤
     (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k := by
   calc
     (∑ n ∈ B, (n : ℝ) ^ k) ≤ ∑ _n ∈ B, (N : ℝ) ^ k := by
       apply Finset.sum_le_sum
       intro n hn
       exact pow_le_pow_left₀ (Nat.cast_nonneg n)
         (by exact_mod_cast (reservedBases_positive N k n (hB hn)).2) k
     _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]
 rw [Finset.sum_union hdisj]
 linarith
end E

namespace E
def auxiliaryPair (j : Fin 128) : Finset ℕ := {2 * j.val + 2, 2 * j.val + 3}
theorem auxiliaryPair_subset (j : Fin 128) : auxiliaryPair j ⊆ Finset.Icc 2 257 := by
 intro n hn
 have hj := j.isLt
 simp only [auxiliaryPair, Finset.mem_insert, Finset.mem_singleton] at hn
 apply Finset.mem_Icc.mpr
 omega
theorem auxiliaryPair_disjoint (i j : Fin 128) (hij : i ≠ j) :
   Disjoint (auxiliaryPair i) (auxiliaryPair j) := by
 apply Finset.disjoint_left.mpr
 intro n hi hj
 simp only [auxiliaryPair, Finset.mem_insert, Finset.mem_singleton] at hi hj
 have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
 omega
theorem auxiliaryPair_powers_coprime (j : Fin 128) (k : ℕ) :
   Nat.Coprime ((2 * j.val + 2) ^ k) ((2 * j.val + 3) ^ k) := by
 apply Nat.Coprime.pow k k
 rw [Nat.coprime_iff_gcd_eq_one]
 have heq : 2 * j.val + 3 = 1 + (2 * j.val + 2) := by omega
 rw [heq, Nat.gcd_add_self_right, Nat.gcd_one_right]
theorem self_power_mem_finitePowerSums {G : Finset ℕ} {b : ℕ} (hb : b ∈ G) (k : ℕ) :
   b ^ k ∈ finitePowerSums G k := by
 apply Finset.mem_image.mpr
 refine ⟨{b}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb), ?_⟩
 simp
theorem auxiliaryPair_no_proper_progression (G : Finset ℕ) (j : Fin 128) (k d a : ℕ)
   (h : ∀ n ∈ finitePowerSums (G ∪ auxiliaryPair j) k, n % d = a % d) : d = 1 := by
 have hzero := h 0 (zero_mem_finitePowerSums _ _)
 have hleft := h _ (self_power_mem_finitePowerSums
   (show 2 * j.val + 2 ∈ G ∪ auxiliaryPair j by simp [auxiliaryPair]) k)
 have hright := h _ (self_power_mem_finitePowerSums
   (show 2 * j.val + 3 ∈ G ∪ auxiliaryPair j by simp [auxiliaryPair]) k)
 have hl : d ∣ (2 * j.val + 2) ^ k := Nat.dvd_of_mod_eq_zero (hleft.trans hzero.symm)
 have hr : d ∣ (2 * j.val + 3) ^ k := Nat.dvd_of_mod_eq_zero (hright.trans hzero.symm)
 have hg := Nat.dvd_gcd hl hr
 rw [(auxiliaryPair_powers_coprime j k).gcd_eq_one] at hg
 exact Nat.dvd_one.mp hg
theorem reservedBases_auxiliary_disjoint (N k : ℕ) (hk : 20 ≤ k) (hN : 2048 * k ≤ N) :
   Disjoint (reservedBases N k) (Finset.Icc 2 257) := by
 apply Finset.disjoint_left.mpr
 intro n hn ha
 have hU := unreservedEndpoint_ge_three_quarters N k (by omega)
 have hnU : (unreservedEndpoint N k : ℝ) < n := by
   exact_mod_cast reservedBases_above_unreserved N k n hn
 have hnA : (n : ℝ) ≤ 257 := by exact_mod_cast (Finset.mem_Icc.mp ha).2
 have hNk : (2048 : ℝ) * k ≤ N := by exact_mod_cast hN
 have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
 linarith
theorem auxiliaryPair_span_le (N k : ℕ) (j : Fin 128) (hk : 2 ≤ k) (hN : 514 ≤ N) :
   (∑ n ∈ auxiliaryPair j, (n : ℝ) ^ k) ≤ (N : ℝ) ^ k / 2 := by
 have heach (n : ℕ) (hn : n ∈ auxiliaryPair j) : (n : ℝ) ^ k ≤ (N : ℝ) ^ k / 4 := by
   have hn257 := (Finset.mem_Icc.mp (auxiliaryPair_subset j hn)).2
   have hnN : (2 : ℝ) * n ≤ N := by exact_mod_cast (show 2 * n ≤ N by omega)
   have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * n by positivity) hnN k
   have hfour : (4 : ℝ) ≤ 2 ^ k := by
     convert (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk) using 1
     norm_num
   have hmul := mul_le_mul_of_nonneg_right hfour (show (0 : ℝ) ≤ (n : ℝ) ^ k by positivity)
   rw [mul_pow] at hp
   linarith
 have hs := Finset.sum_le_sum heach
 have hc : (auxiliaryPair j).card = 2 := by simp [auxiliaryPair]
 simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat] at hs
 linarith
end E

namespace E
theorem good_degrees_augmented_groups
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
     ∃ H : Fin 128 → Finset ℕ,
       (∀ j, H j ⊆ Finset.Icc 1 (fourierN k)) ∧
       (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
       (∀ j, Disjoint (H j) (Finset.Icc 2 257)) ∧
       (∀ j, (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k / 16 ≤
         (finitePowerSums (H j) k).card) ∧
       (∀ j, (∑ n ∈ H j, (n : ℝ) ^ k) <
         (4 : ℝ) / 3 * (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k) := by
 classical
 obtain ⟨K, hK⟩ := good_degrees_reserved_groups hinput
 refine ⟨K, ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hk20, hlarge, G, hGsub, hGdisj, hGspan, hgood⟩ := hK Y hY
 obtain ⟨B, hBsub, hBcard, hBdisj, hBgood⟩ := reserved_good_allocation (fourierN k) k G hgood
 have hcross (i j : Fin 128) : Disjoint (G i) (B j) :=
   (reservedBases_disjoint (fourierN k) k).symm.mono (hGsub i) (hBsub j)
 refine ⟨k, hkY, hk2Y, hk20, hlarge, (fun j => G j ∪ B j), ?_, ?_, ?_, ?_, ?_⟩
 · intro j n hn
   rcases Finset.mem_union.mp hn with hn | hn
   · have h := (mem_unreservedPopulation (fourierN k) k n).mp (hGsub j hn)
     apply Finset.mem_Icc.mpr
     exact ⟨by omega, h.1.trans (Nat.sub_le _ _)⟩
   · have h := reservedBases_positive (fourierN k) k n (hBsub j hn)
     exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
 · intro i j hij
   rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
   exact ⟨⟨hGdisj i j hij, hcross i j⟩, ⟨(hcross j i).symm, hBdisj i j hij⟩⟩
 · intro j
   apply Finset.disjoint_left.mpr
   intro n hn ha
   rcases Finset.mem_union.mp hn with hn | hn
   · exact (Finset.mem_sdiff.mp (hGsub j hn)).2 ha
   · exact (Finset.disjoint_left.mp (reservedBases_auxiliary_disjoint
       (fourierN k) k hk20 hlarge)) (hBsub j hn) ha
 · intro j
   have h := reserved_augmentation_card_lower (fourierN k) k (G j) (B j)
     hk20 (hBsub j) (hcross j j) (hBgood j)
   simpa only [hBcard] using h
 · intro j
   exact reserved_augmentation_span_upper (fourierN k) k (G j) (B j)
     (by omega) hlarge (hcross j j) (hBsub j) (hBcard j) (hGspan j)
end E

namespace E
theorem good_degrees_gcd_one_groups
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
     ∃ J : Fin 128 → Finset ℕ,
       (∀ j, J j ⊆ Finset.Icc 1 (fourierN k)) ∧
       (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
       (∀ j, (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k / 16 ≤
         (finitePowerSums (J j) k).card) ∧
       (∀ j, (∑ n ∈ J j, (n : ℝ) ^ k) <
         2 * (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k) ∧
       (∀ (j : Fin 128) (d a : ℕ),
         (∀ n ∈ finitePowerSums (J j) k, n % d = a % d) → d = 1) := by
 classical
 obtain ⟨K, hK⟩ := good_degrees_augmented_groups hinput
 refine ⟨K, ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hk20, hlarge, H, hsub, hdisj, havoid, hcard, hspan⟩ := hK Y hY
 have hcross (i j : Fin 128) : Disjoint (H i) (auxiliaryPair j) :=
   (havoid i).mono_right (auxiliaryPair_subset j)
 have hN : 514 ≤ fourierN k := by omega
 have hs : 1 ≤ reserveGroupSize (fourierN k) k := by
   unfold reserveGroupSize
   apply (Nat.le_div_iff_mul_le (show 0 < 512 * k by omega)).mpr
   omega
 refine ⟨k, hkY, hk2Y, hk20, hlarge, (fun j => H j ∪ auxiliaryPair j), ?_, ?_, ?_, ?_, ?_⟩
 · intro j n hn
   rcases Finset.mem_union.mp hn with hn | hn
   · exact hsub j hn
   · have hp := Finset.mem_Icc.mp (auxiliaryPair_subset j hn)
     exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
 · intro i j hij
   rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
   exact ⟨⟨hdisj i j hij, hcross i j⟩, ⟨(hcross j i).symm, auxiliaryPair_disjoint i j hij⟩⟩
 · intro j
   have hc : ((finitePowerSums (H j) k).card : ℝ) ≤
       (finitePowerSums (H j ∪ auxiliaryPair j) k).card := by
     exact_mod_cast Finset.card_le_card (finitePowerSums_mono
       (show H j ⊆ H j ∪ auxiliaryPair j from Finset.subset_union_left) k)
   exact (hcard j).trans hc
 · intro j
   rw [Finset.sum_union (hcross j j)]
   have ha := auxiliaryPair_span_le (fourierN k) k j (by omega) hN
   have hsR : (1 : ℝ) ≤ reserveGroupSize (fourierN k) k := by exact_mod_cast hs
   have hmul := mul_le_mul_of_nonneg_right hsR
     (show (0 : ℝ) ≤ (fourierN k : ℝ) ^ k by positivity)
   have hh := hspan j
   have ht : (0 : ℝ) ≤ (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k := by
     positivity
   linarith
 · intro j d a h
   exact auxiliaryPair_no_proper_progression (H j) j k d a h
end E

namespace E
theorem finitePowerSums_le_span (G : Finset ℕ) (k m : ℕ)
   (hm : m ∈ finitePowerSums G k) : m ≤ ∑ n ∈ G, n ^ k := by
 obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
 exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)
theorem finitePowerSums_subset_interval (G : Finset ℕ) (k l : ℕ)
   (hspan : (∑ n ∈ G, n ^ k) ≤ l) :
   finitePowerSums G k ⊆ Finset.Icc 0 l := by
 intro m hm
 exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, (finitePowerSums_le_span G k m hm).trans hspan⟩
theorem representedUpTo_of_group_sums {ι : Type*} [Fintype ι] [DecidableEq ι]
   (H : ι → Finset ℕ) (k N : ℕ) (hsub : ∀ i, H i ⊆ Finset.Icc 1 N)
   (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
   (a : ι → ℕ) (ha : ∀ i, a i ∈ finitePowerSums (H i) k) :
   representedUpTo k N (∑ i, a i) := by
 classical
 have hex : ∀ i, ∃ S : Finset ℕ, S ⊆ H i ∧ (∑ n ∈ S, n ^ k) = a i := by
   intro i
   obtain ⟨S, hS, heq⟩ := Finset.mem_image.mp (ha i)
   exact ⟨S, Finset.mem_powerset.mp hS, heq⟩
 choose S hS hsum using hex
 have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) S := by
   intro i _ j _ hij
   exact (hdisj i j hij).mono (hS i) (hS j)
 refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
 · intro n hn
   obtain ⟨i, _, hni⟩ := Finset.mem_biUnion.mp hn
   exact Finset.mem_Icc.mp (hsub i (hS i hni))
 · rw [Finset.sum_biUnion hpair]
   exact Finset.sum_congr rfl (fun i _ => hsum i)
end E

namespace E
open scoped Pointwise
theorem mem_indexed_sumset {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (m : ℕ) :
   m ∈ ∑ i ∈ I, A i ↔
     ∃ f : ι → ℕ, (∀ i ∈ I, f i ∈ A i) ∧ ∑ i ∈ I, f i = m := by
 change m ∈ ((∑ i ∈ I, A i : Finset ℕ) : Set ℕ) ↔ _
 rw [Finset.coe_sum, Set.mem_finsetSum]
 constructor
 · rintro ⟨f, hf, hsum⟩
   exact ⟨f, fun i hi => hf hi, hsum⟩
 · rintro ⟨f, hf, hsum⟩
   exact ⟨f, fun hi => hf _ hi, hsum⟩
theorem indexed_sumset_nonempty {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
   (∑ i ∈ I, A i).Nonempty := by
 classical
 have hex : ∀ i, ∃ a : ℕ, i ∈ I → a ∈ A i := by
   intro i
   by_cases hi : i ∈ I
   · obtain ⟨a, ha⟩ := hA i hi
     exact ⟨a, fun _ => ha⟩
   · exact ⟨0, fun h => False.elim (hi h)⟩
 choose f hf using hex
 exact ⟨∑ i ∈ I, f i, (mem_indexed_sumset I A _).mpr ⟨f, hf, rfl⟩⟩
theorem indexed_sumset_bound {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (L : ι → ℕ)
   (hA : ∀ i ∈ I, A i ⊆ Finset.Icc 0 (L i)) :
   (∑ i ∈ I, A i) ⊆ Finset.Icc 0 (∑ i ∈ I, L i) := by
 intro m hm
 obtain ⟨f, hf, rfl⟩ := (mem_indexed_sumset I A m).mp hm
 apply Finset.mem_Icc.mpr
 exact ⟨Nat.zero_le _, Finset.sum_le_sum (fun i hi => (Finset.mem_Icc.mp (hA i hi (hf i hi))).2)⟩
theorem indexed_sumset_card_lower {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
   (∑ i ∈ I, ((A i).card - 1)) + 1 ≤ (∑ i ∈ I, A i).card := by
 classical
 induction I using Finset.induction_on with
 | empty => simp
 | @insert i I hi ih =>
   have hAi := hA i (Finset.mem_insert_self _ _)
   have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
   have hI := indexed_sumset_nonempty I A hrest
   have hstep := cauchy_davenport_add_of_linearOrder_isCancelAdd hAi hI
   have hrec := ih hrest
   rw [Finset.sum_insert hi, Finset.sum_insert hi]
   have hpos := Finset.card_pos.mpr hAi
   omega
end E

namespace E
open scoped Pointwise
theorem endpoint_extension_card_growth (A S : Finset ℕ) (q : ℕ) (hq : 0 < q)
   (hA : A ⊆ S) (htranslate : A.image (fun a => a + q) ⊆ S) :
   A.card + (naturalResidueImage S q).card ≤ S.card := by
 classical
 let R := naturalResidueImage S q
 have hex : ∀ r : R, ∃ n : ℕ, n ∈ S ∧ n ∉ A ∧ (n : ZMod q) = r.val := by
   intro r
   by_cases hr : r.val ∈ naturalResidueImage A q
   · obtain ⟨n, hn, hnot, hcast⟩ := exists_new_residue_endpoint A q hq r.val hr
     exact ⟨n, htranslate hn, hnot, hcast⟩
   · obtain ⟨n, hn, hcast⟩ := Finset.mem_image.mp r.prop
     refine ⟨n, hn, ?_, hcast⟩
     intro hnA
     exact hr (Finset.mem_image.mpr ⟨n, hnA, hcast⟩)
 choose f hf using hex
 let D := S \ A
 have hmem (r : R) : f r ∈ D := Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
 let g : R → D := fun r => ⟨f r, hmem r⟩
 have hg : Function.Injective g := by
   intro r s hrs
   apply Subtype.ext
   have hfs : f r = f s := congrArg Subtype.val hrs
   exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hfs).trans (hf s).2.2)
 have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
 have hd : D.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
 change A.card + R.card ≤ S.card
 omega
theorem sumset_residue_growth (A B : Finset ℕ) (q : ℕ) (hq : 0 < q)
   (hzero : 0 ∈ B) (hqB : q ∈ B) :
   A.card + (naturalResidueImage (A + B) q).card ≤ (A + B).card := by
 apply endpoint_extension_card_growth A (A + B) q hq
 · intro a ha
   exact Finset.mem_add.mpr ⟨a, ha, 0, hzero, by omega⟩
 · intro n hn
   obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
   exact Finset.mem_add.mpr ⟨a, ha, q, hqB, rfl⟩
end E

namespace E
theorem fiber_card_defect_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
   (S : Finset α) (f : α → β) (b : β) (d : ℕ)
   (hb : b ∈ S.image f) (hf : ∀ c ∈ S.image f, (S.filter (fun a => f a = c)).card ≤ d) :
   S.card + d ≤ (S.filter (fun a => f a = b)).card + (S.image f).card * d := by
 classical
 let R := S.image f
 have hsum : S.card = (S.filter (fun a => f a = b)).card +
     ∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card := by
   rw [Finset.card_eq_sum_card_image f S]
   exact (Finset.add_sum_erase R (fun c => (S.filter (fun a => f a = c)).card) hb).symm
 have hrest : (∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card) ≤ (R.erase b).card * d := by
   calc
     _ ≤ ∑ _c ∈ R.erase b, d := Finset.sum_le_sum (fun c hc => hf c (Finset.mem_of_mem_erase hc))
     _ = _ := by simp
 calc
   S.card + d ≤ (S.filter (fun a => f a = b)).card + ((R.erase b).card * d + d) := by omega
   _ = (S.filter (fun a => f a = b)).card + ((R.erase b).card + 1) * d := by ring
   _ = _ := by rw [Finset.card_erase_add_one hb]
theorem image_filter_preimage {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
   (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
   (S.filter (fun a => g (f a) = c)).image f = (S.image f).filter (fun b => g b = c) := by
 ext b
 simp only [Finset.mem_image, Finset.mem_filter]
 constructor
 · rintro ⟨a, ⟨ha, hga⟩, rfl⟩
   exact ⟨⟨a, ha, rfl⟩, hga⟩
 · rintro ⟨⟨a, ha, rfl⟩, hga⟩
   exact ⟨a, ⟨ha, hga⟩, rfl⟩
theorem fiber_card_le_preimage_card {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
   (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
   ((S.image f).filter (fun b => g b = c)).card ≤ (S.filter (fun a => g (f a) = c)).card := by
 rw [← image_filter_preimage]
 exact Finset.card_image_le
end E

section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
 fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
 rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
 obtain ⟨b, hb⟩ := hs
 exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
 refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
 rw [mem_mulStab ⟨a, ha⟩] at hb
 rw [← hb]
 exact smul_mem_smul_finset ha
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
 ext; simp [mem_mulStab hs]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
 rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
   mem_stabilizer_finset_iff_subset_smul_finset]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
 rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
   mem_stabilizer_finset_iff_smul_finset_subset]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
 rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
 simp [mulStab, singleton_one, filter_true_of_mem]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
 simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
 ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩
protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
 refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
 obtain ⟨a, ha⟩ := card_eq_one.1 h
 rw [ha]
 rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
 rw [← ha.2 _ ha.1, singleton_one]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
 nontrivial_iff_ne_singleton h.one_mem_mulStab
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
 rintro a h
 rw [← smul_mul_assoc, h]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · exact mul_empty _
 · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
 simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
   ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 · exact (mul_subset_right_iff ht).2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
 rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
     ← sup_eq_biUnion, sup_const hs.mulStab]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 intro x hx
 rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
   (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
   (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]
end Group
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
 refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
 rw [mem_mulStab ⟨a, ha⟩] at hb
 rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
 rw [mul_comm]; exact subset_mulStab_mul_left hs
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
   s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
 rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
 (smul_finset_subset_smul ha).trans s.mul_mulStab.subset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
 rw [mul_comm, mul_subset_right_iff hs]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
 simp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
   stabilizer_coe_finset, stabilizer_smul_eq_right]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
   (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
 simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
 rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
   QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
 rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]
omit [DecidableEq α] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
   QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
 classical
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
   (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
 simp only [onFun, id_eq]
 simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
 exact fun h ↦ isBlock_subgroup h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma disjoint_smul_finset_mulStab_mul_mulStab :
   ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
 simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
   Classical.not_forall]
 rintro ⟨b, hb, h⟩
 rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
 exact subset_biUnion_of_mem (· • mulStab s) hb
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
 card_dvd_card_smul_right <|
   t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
 simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · rfl
 · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
 elems := s.mulStab.attach.map
   ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
 complete a := mem_map.2
   ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
   #s.mulStab ∣ #t.mulStab := by
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
 let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
 let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
 convert Subgroup.card_dvd_of_le h using 1
 · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
   change _ = #(s.mulStab.attach.map
   ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
   simp
 · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
   change _ = #(t.mulStab.attach.map
     ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
   simp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
   [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
   #t.mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = #(s * t.mulStab) := by
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
 have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
   rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
 have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
 rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
 simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
   toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
   using Fintype.card_congr temp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
   #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t))) := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
   (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
 have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
   rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
 have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
 rw [preimage_image_quotientMk_mulStabilizer] at temp
 simpa [-coe_mul] using Fintype.card_congr temp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
   #(s * t).mulStab *
     #(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
       #(s * t) := by
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
   (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
 have image_coe_mul :
   ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
     ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
   simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
 rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
 have that :
   (stabilizer α (↑(s * t) : Set α) ×
     ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
     ((s * t).mulStab ×
       ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
   rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
 let temp := this.trans (Equiv.cast that)
 replace temp := Fintype.card_congr temp
 simp only [Fintype.card_prod, Fintype.card_coe] at temp
 have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
 have h2 : ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
   ↑(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
 have h3 :
   Fintype.card (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
     Fintype.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
       ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
   simp_rw [h2]
   congr
 simp only [h1, h3, Fintype.card_coe] at temp
 rw [temp]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
   (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #((Finset.image ((↑) : α → α ⧸ s) t)) = #t := by
 suffices h : (t : Set α) * s = t by
   simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
 apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
 · intro x
   rw [Set.mem_mul]
   aesop
 · rw [← coe_mul, mul_mulStab]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
   (hst : (s : Set α) ⊆ t.mulStab) : ((Finset.image ((↑) : α → α ⧸ s) t.mulStab)) = ((Finset.image ((↑) : α → α ⧸ s) t)).mulStab := by
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
 ext x;
 simp only [mem_image, mem_mulStab hti]
 constructor
 · rintro ⟨a, hax⟩
   rw [← hax.2]
   ext z
   simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
   constructor
   · rintro ⟨b, hbt, hbaz⟩
     use (b * a)
     rw [← mul_mulStab t]
     refine ⟨mul_mem_mul hbt hax.1, ?_⟩
     rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
   · rintro ⟨b, hbt, hbz⟩
     rw [← hbz, ← mul_mulStab t, mul_comm]
     use a⁻¹ * b
     refine ⟨mul_mem_mul ?_ hbt, by simp⟩
     rw [← mem_coe, coe_mulStab ht]
     aesop
 · intro hx
   have : s ≤ stabilizer α t := by aesop
   obtain ⟨y, hyx⟩ := Quotient.exists_rep x
   refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
   intros z hzt
   replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
     rw [← hx, ← hyx]
     exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
   have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
   simp only [mem_image] at hyz
   obtain ⟨a, ha, hayz⟩ := hyz
   obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
   subst a
   rw [QuotientGroup.eq, smul_eq_mul] at hayz
   replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
   obtain ⟨c, hct, hcbyz⟩ := this
   rw [inv_mul_eq_iff_eq_mul] at hcbyz
   rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
   exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)
end Finset
end

section
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
   (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
   (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
 have hCne : C.Nonempty := by
   contrapose! hab
   simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
 obtain ⟨x, hx⟩ := hs₁
 obtain ⟨y, hy⟩ := ht₁
 obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
 obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
 have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
   have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
   apply subset_trans (mulStab_subset_div_right hxymem)
   have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
     apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
     rw [smul_mul_smul_comm]
     rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
     apply smul_finset_subset_smul_finset
     rw [← smul_smul]
     rw [mul_subset_iff]
     intro x hx y hy
     rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
       (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
   apply subset_trans (div_subset_div_right this) _
   simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
 have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
   rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
     mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
     smul_assoc, smul_mulStab hc, smul_mulStab hd]
 have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
   apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
   simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
 have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
 rw [this] at hsub
 rw [this] at hab
 obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
 obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
 refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
 rw [mem_mulStab' ⟨x * y, hxy⟩]
 push Not
 refine ⟨a * c * (b * d), by simp_all, ?_⟩
 rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
 exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
   (hab : ¬(a * b) • C.mulStab ⊆ s * t)
   (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
   (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
     (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
 obtain rfl | hCne := C.eq_empty_or_nonempty
 · simp
 refine
   ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
         inter_mulStab_subset_mulStab_union).antisymm'
     fun x hx => ?_
 replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
 rw [smul_finset_union] at hx
 suffices hxC : x ∈ C.mulStab by
   rw [(mem_mulStab hCne).mp hxC] at hx
   rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
   exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
 rw [mem_mulStab_iff_smul_finset_subset hCne]
 obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
 · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
 have hUn :
   ((C.biUnion fun y => x • y • C.mulStab) ∩
       (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
   have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
     biUnion_image
   simpa [← this]
 simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
 obtain ⟨y, hy, hyne⟩ := hUn
 have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
   rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
   exact smul_finset_mulStab_subset hy
 have hxyC : Disjoint ((x * y) • C.mulStab) C := by
   convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
   · exact C.mul_mulStab.symm
   rw [mul_mulStab] at hxyC
   exact hyne.not_disjoint (hC.mono_left hxyC)
 have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
   hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
 suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
   have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
   cases this
   simp_rw [card_smul_finset]
 apply ssubset_of_subset_not_subset
 · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
   simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
 · contrapose hab
   exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_aux1
   (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
   (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
   (hnotconv :
     #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
   (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
   (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
     #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
 set H := C.mulStab
 set H' := (s' * t').mulStab
 set C' := C ∪ s' * t'
 zify at hconv hnotconv ih
 calc
   (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
     rw [← hCun]
     linarith [hconv, hnotconv]
   _ = #H - #(s' * t') - #H' := by
     rw [card_union_of_disjoint hdisj, Int.natCast_add]
     abel
   _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
   Disjoint s (a • s.mulStab) := by
 suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
   simpa [mul_comm, disjoint_comm, mulStab_mul]
 apply disjoint_smul_finset_mulStab_mul_mulStab
 rw [mul_comm, mulStab_mul]
 contrapose has
 exact subset_trans has hst
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
   (hsC : Disjoint t (a • C.mulStab))
   (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
   (#C.mulStab : ℤ) -
       #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
     #((s ∪ t) * C.mulStab) -
       #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
 obtain rfl | hC := C.eq_empty_or_nonempty
 · simp
 calc
   (#C.mulStab : ℤ) -
         #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
       #(a • C.mulStab \
           (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
     rw [card_sdiff_of_subset
         (subset_trans (mul_subset_mul_left hst)
           (subset_trans (mul_subset_mul_right inter_subset_right) _)),
       card_smul_finset, Int.ofNat_sub]
     · apply le_trans (card_le_card (mul_subset_mul_left hst))
       apply
         le_trans (card_le_card inter_mul_subset)
           (le_of_le_of_eq (card_le_card inter_subset_right) _)
       rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
     · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
   _ ≤ #((s ∪ t) * C.mulStab) -
         #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
     rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
       ← card_sdiff_of_subset (mul_subset_mul_left hst)]
     norm_cast
     gcongr #?_
     refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
     · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
     have hx' := (mem_sdiff.mp hx).2
     contrapose hx'
     obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
     obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
     rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
     have hyC : y ∈ a • C.mulStab := by
       rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
       apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
       exact Eq.symm ((mem_mulStab hC).mp (hst hd))
     replace hyst : y ∈ s := by
       apply or_iff_not_imp_right.mp (mem_union.mp hyst)
       contrapose hsC
       exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
     rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
     rw [← hxyd]
     exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
   (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
   (#C.mulStab : ℤ) -
         #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
       #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
     #((s ∪ t) * C.mulStab) -
       #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
 obtain rfl | hC := C.eq_empty_or_nonempty
 · simp
 calc
   (#C.mulStab : ℤ) -
           #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
         #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
       #(a • C.mulStab \
           ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
             (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
     rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
     · grw [union_mul, le_sub_iff_add_le, card_union_le]
       norm_num
     all_goals
       apply subset_trans (mul_subset_mul_left hst)
       rw [← union_inter_distrib_right]
       refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
       simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
   _ ≤ #((s ∪ t) * C.mulStab) -
         #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
     rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
       ← card_sdiff_of_subset (mul_subset_mul_left hst)]
     norm_cast
     apply card_le_card
     refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
     · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
     have hx' := (mem_sdiff.mp hx).2
     contrapose hx'
     rw [← union_inter_distrib_right]
     obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
     obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
     rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
     have hyC : y ∈ a • C.mulStab := by
       rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
       apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
       exact Eq.symm ((mem_mulStab hC).mp (hst hd))
     rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
     rw [← hxyd]
     exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
   (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
   #(s' * t') + #s' < #(s * t) + #s := add_lt_add_of_lt_of_le
     (by
       rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
       exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
   card_le_card hs
variable (s t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem mul_kneser :
   #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
     ≤ #(s * t) + #(s * t).mulStab := by
 set n : ℕ := #(s * t) + #s with hn
 clear_value n
 induction n using Nat.strong_induction_on generalizing α with | ind n ih =>
 subst hn
 obtain rfl | hs := s.eq_empty_or_nonempty
 · simp
 obtain rfl | ht := t.eq_empty_or_nonempty
 · simp
 classical
 obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
 · have image_coe_mul :
     ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
       s.image (↑) * t.image (↑) :=
     image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
   suffices hineq :
     #(s * t).mulStab *
         (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
             #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
       #(s * t) by
     rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
       card_mulStab_mul_card_image_coe'] at hineq
     convert! hineq using 1
     exact add_comm _ _
   refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
   have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
   · classical
     simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
       tsub_le_iff_right, card_one] using this
   rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
   exact add_lt_add_of_lt_of_le
       (lt_mul_left ((hs.mul ht).image _).card_pos <|
         Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
       card_image_le
 simp only [hstab, mul_one, card_one] at ih ⊢
 replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
 obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
 · rw [card_singleton, card_singleton_mul, add_comm]
 have : b / a ∉ t.mulStab := by
   refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
   replace h := subset_mulStab_mul_right hs h
   rw [hstab, mem_one] at h
   exact h
 simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
 obtain ⟨c, hc, hbac⟩ := this
 set t' := (a / c) • t with ht'
 clear_value t'
 rw [← inv_smul_eq_iff] at ht'
 subst ht'
 rename' t' => t
 rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
 rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
   div_self', one_mul] at hbac
 rw [smul_finset_nonempty] at ht
 simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
 have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
 have hsts : s ∩ t ⊂ s :=
   ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
 clear! a b
 set convergent : Set (Finset α) :=
   {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
 have convergent_nonempty : convergent.Nonempty := by
   refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
     subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
       ih (s ∩ t) (s ∪ t) ?_⟩
   exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
 let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
 set H := C.mulStab with hH
 obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
 have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
   (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
 clear_value C
 clear convergent_nonempty
 obtain rfl | hC := C.eq_empty_or_nonempty
 · simp [hst.ne_empty] at hCcard
 obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
 · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
   grw [hCcard, hCst]
 exfalso
 have : ¬s * t * H ⊆ s * t := by
   rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
   exact hCstab.coe.not_subset_singleton
 simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
 obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
 set s₁ := s ∩ a • H with hs₁
 set s₂ := s ∩ b • H with hs₂
 set t₁ := t ∩ b • H with ht₁
 set t₂ := t ∩ a • H with ht₂
 have hs₁s : s₁ ⊆ s := inter_subset_left
 have hs₂s : s₂ ⊆ s := inter_subset_left
 have ht₁t : t₁ ⊆ t := inter_subset_left
 have ht₂t : t₂ ⊆ t := inter_subset_left
 have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
 have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
 have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
 have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
 set C₁ := C ∪ s₁ * t₁
 set C₂ := C ∪ s₂ * t₂
 set H₁ := (s₁ * t₁).mulStab with hH₁
 set H₂ := (s₂ * t₂).mulStab
 have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
 have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
 have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
   rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
   apply mul_subset_mul inter_subset_right inter_subset_right
 have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
   rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
   apply mul_subset_mul inter_subset_right inter_subset_right
 have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
 have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
 have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
   card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
 have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
   card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
 have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
 have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
 have aux1₁ :=
   mul_aux1 (ih _ _ hst₁) hCcard
     (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
 obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
 · have aux₁_contr :=
     disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
   linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
 obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
 · have aux1₁_contr :
     (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
       #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
     simpa [union_comm, mul_comm s₁ t₁] using
       disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
         (by rw [mul_comm]; exact hH₁H.subset)
   linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
 have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
 have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
 have aux1₂ :=
   mul_aux1 (ih _ _ hst₂) hCcard
     (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
 obtain habH | habH := eq_or_ne (a • H) (b • H)
 · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
   refine aux1₁.not_ge ?_
   simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
 set S := a • H \ (s₁ ∪ t₂) with hS
 set T := b • H \ (s₂ ∪ t₁) with hT
 have hST : Disjoint S T :=
   (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
         habH).mono
     sdiff_le sdiff_le
 have hSst : S ⊆ a • H \ (s ∪ t) := by
   simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
 have hTst : T ⊆ b • H \ (s ∪ t) := by
   simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
 have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
 have hstconv : s * t ∉ convergent := by
   apply hCmin (s * t)
   rw [hstab]
   refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
   simp only [one_subset, one_mem_mulStab, hC]
 simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
   convergent] at hstconv
 zify at hstconv
 have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
   norm_cast
   conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
   refine card_le_card
     (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
   · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
   · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
 have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
 have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
 have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
   rw [← le_sub_iff_add_le']
   refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
     mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
       (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
         (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
       (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
   rw [sub_sub]
   gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
 have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
   rw [← le_sub_iff_add_le']
   refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
     mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
       (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
         (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
       (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
   rw [sub_sub]
   exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
     Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
 have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
   calc
     (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
       have ih₁ :=
         (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
           (ih _ _ hst₁)
       zify at ih₁
       linarith [hstconv, ih₁]
     _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
       suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
       · norm_cast
         simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
     _ ≤ #H := by
       simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C, add_comm _ #(s ∩ t)] using hCcard
 have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
   calc
     (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
      < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
       have ih₂ :=
         (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
           (ih _ _ hst₂)
       zify at hstconv ih₂
       linarith [ih₂]
     _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
       suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
       · norm_cast
         simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
     _ ≤ #H := by
       simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C, add_comm _ #(s ∩ t)] using hCcard
 have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
   grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
 have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
   grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
 linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
     #(s * t) + #(s * t).mulStab) :
   #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
 Nat.le_of_lt_add_of_dvd h
     ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
   card_mulStab_dvd_card _
end Finset
end

namespace Finset
section
open scoped Pointwise
variable {α : Type*} [AddGroup α] [DecidableEq α] {s t : Finset α} {a b : α}
local instance : Mul α := ⟨(· + ·)⟩
local instance : One α := ⟨0⟩
local instance : Semigroup α := { toMul := inferInstance, mul_assoc := add_assoc }
local instance : Monoid α := { toSemigroup := inferInstance, toOne := inferInstance, one_mul := zero_add, mul_one := add_zero }
local instance : Inv α := ⟨(- ·)⟩
local instance : Div α := ⟨(· - ·)⟩
local instance : DivInvMonoid α := { toMonoid := inferInstance, toInv := inferInstance, toDiv := inferInstance,
                                     div_eq_mul_inv := sub_eq_add_neg }
local instance : Group α := { toDivInvMonoid := inferInstance, inv_mul_cancel := neg_add_cancel }
def addStab (s : Finset α) : Finset α := {a ∈ s - s | a +ᵥ s = s}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem addStab_add_addStab (s : Finset α) : s.addStab + s.addStab = s.addStab := mulStab_mul_mulStab s
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem coe_addStab (hs : s.Nonempty) : (s.addStab : Set α) = ↑(AddAction.stabilizer α (s : Set α)) := coe_mulStab hs
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem subset_addStab_add_left (ht : t.Nonempty) : s.addStab ⊆ (s + t).addStab := subset_mulStab_mul_left ht
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem Nonempty.addStab (h : s.Nonempty) : s.addStab.Nonempty := h.mulStab
end
section
open scoped Pointwise
variable {α : Type*} [AddCommGroup α] [DecidableEq α] {s t : Finset α}
local instance : Mul α := ⟨(· + ·)⟩
local instance : One α := ⟨0⟩
local instance : Semigroup α := { toMul := inferInstance, mul_assoc := add_assoc }
local instance : CommSemigroup α := { toSemigroup := inferInstance, mul_comm := @add_comm α _ }
local instance : Monoid α := { toSemigroup := inferInstance, toOne := inferInstance, one_mul := zero_add, mul_one := add_zero }
local instance : CommMonoid α := { toMonoid := inferInstance, mul_comm := @add_comm α _ }
local instance : Inv α := ⟨(- ·)⟩
local instance : Div α := ⟨(· - ·)⟩
local instance : DivInvMonoid α := { toMonoid := inferInstance, toInv := inferInstance, toDiv := inferInstance,
                                     div_eq_mul_inv := sub_eq_add_neg }
local instance : Group α := { toDivInvMonoid := inferInstance, inv_mul_cancel := neg_add_cancel }
local instance : CommGroup α := { toGroup := inferInstance, mul_comm := @add_comm α _ }
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem add_addStab (s : Finset α) : s + s.addStab = s := mul_mulStab s
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem add_subset_left_iff (hs : s.Nonempty) : s + t ⊆ s ↔ t ⊆ s.addStab := mul_subset_left_iff hs
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem card_addStab_add_card_image_coe' (s t : Finset α)
    [hdec : DecidableEq (α ⧸ AddAction.stabilizer α (t : Set α))] :
    t.addStab.card * (Finset.image (QuotientAddGroup.mk : α → α ⧸ AddAction.stabilizer α (t : Set α)) s).card =
      (s + t.addStab).card := @card_mulStab_mul_card_image_coe' α _ _ s t hdec
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem add_kneser {α : Type*} [AddCommGroup α] [DecidableEq α] (s t : Finset α) :
    (s + (s + t).addStab).card + (t + (s + t).addStab).card ≤ (s + t).card + (s + t).addStab.card := mul_kneser s t
end
end Finset


namespace E
open scoped Pointwise
theorem group_sumset_nonempty {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset G) (hA : ∀ i ∈ I, (A i).Nonempty) :
   (∑ i ∈ I, A i).Nonempty := by
 induction I using Finset.induction_on with
 | empty => simp
 | @insert i I hi ih =>
   rw [Finset.sum_insert hi]
   exact (hA i (Finset.mem_insert_self _ _)).add
     (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))
theorem sumset_add_idempotent {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
   (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G) (hH : H + H = H) :
   (∑ i ∈ I, (A i + H)) = (∑ i ∈ I, A i) + H := by
 induction I using Finset.induction_on with
 | empty => simp at hI
 | @insert i I hi ih =>
   by_cases hempty : I = ∅
   · subst I
     simp
   · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
     rw [Finset.sum_insert hi, Finset.sum_insert hi, ih hI']
     calc
       A i + H + ((∑ j ∈ I, A j) + H) = (A i + ∑ j ∈ I, A j) + (H + H) := by ac_rfl
       _ = _ := by rw [hH]
theorem stabilizer_subset_group_sumset {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
   (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G)
   (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, H ⊆ (A i).addStab) :
   H ⊆ (∑ i ∈ I, A i).addStab := by
 obtain ⟨i, hi⟩ := hI
 rw [← Finset.add_sum_erase I A hi]
 exact (hH i hi).trans (Finset.subset_addStab_add_left
   (group_sumset_nonempty (I.erase i) A (fun j hj => hA j (Finset.mem_of_mem_erase hj))))
theorem multiple_kneser_fixed_stabilizer {ι G : Type*} [DecidableEq ι]
   [AddCommGroup G] [DecidableEq G] (I : Finset ι) (hI : I.Nonempty)
   (A : ι → Finset G) (H : Finset G)
   (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, A i + H = A i)
   (hstab : (∑ i ∈ I, A i).addStab = H) :
   (∑ i ∈ I, (A i).card) + H.card ≤
     (∑ i ∈ I, A i).card + I.card * H.card := by
 induction I using Finset.induction_on with
 | empty => simp at hI
 | @insert i I hi ih =>
   by_cases hempty : I = ∅
   · subst I
     simp
   · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
     have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
     have hAi := hA i (Finset.mem_insert_self _ _)
     have hprefix := group_sumset_nonempty I A hrest
     have hle : (∑ j ∈ I, A j).addStab ⊆ H := by
       rw [Finset.sum_insert hi] at hstab
       rw [← hstab, add_comm (A i)]
       exact Finset.subset_addStab_add_left hAi
     have hge : H ⊆ (∑ j ∈ I, A j).addStab := by
       apply stabilizer_subset_group_sumset I hI' A H hrest
       intro j hj
       apply (Finset.add_subset_left_iff (hrest j hj)).mp
       exact (hH j (Finset.mem_insert_of_mem hj)).le
     have hprefixstab : (∑ j ∈ I, A j).addStab = H := Finset.Subset.antisymm hle hge
     have hrec := ih hI' hrest (fun j hj => hH j (Finset.mem_insert_of_mem hj)) hprefixstab
     have hprefixH : (∑ j ∈ I, A j) + H = ∑ j ∈ I, A j := by
       rw [← hprefixstab, Finset.add_addStab]
     have hstep := Finset.add_kneser (A i) (∑ j ∈ I, A j)
     rw [Finset.sum_insert hi] at hstab
     rw [hstab, hH i (Finset.mem_insert_self _ _), hprefixH] at hstep
     rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
       Nat.add_mul, one_mul]
     omega
theorem multiple_kneser {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
   (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G)
   (hA : ∀ i ∈ I, (A i).Nonempty) :
   let H := (∑ i ∈ I, A i).addStab
   (∑ i ∈ I, (A i + H).card) ≤ (∑ i ∈ I, A i).card + (I.card - 1) * H.card := by
 classical
 dsimp only
 let S := ∑ i ∈ I, A i
 let H := S.addStab
 have hS : S.Nonempty := group_sumset_nonempty I A hA
 have hH : H.Nonempty := hS.addStab
 have hidem : H + H = H := Finset.addStab_add_addStab S
 have hsum : (∑ i ∈ I, (A i + H)) = S := by
   rw [sumset_add_idempotent I hI A H hidem]
   exact Finset.add_addStab S
 have hfixed (i : ι) (_hi : i ∈ I) : (A i + H) + H = A i + H := by
   rw [add_assoc, hidem]
 have hbound := multiple_kneser_fixed_stabilizer I hI (fun i => A i + H) H
   (fun i hi => (hA i hi).add hH) hfixed (by rw [hsum])
 rw [hsum] at hbound
 have hcard : 0 < I.card := Finset.card_pos.mpr hI
 have heq : I.card = (I.card - 1) + 1 := by omega
 rw [heq, Nat.add_mul, one_mul] at hbound
 change (∑ i ∈ I, (A i + H).card) ≤ S.card + (I.card - 1) * H.card
 omega
end E

namespace E
open scoped Classical Pointwise
theorem quotient_full_fiber_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H) :
   ((Finset.univ : Finset G).filter (fun a => QuotientAddGroup.mk a = c)).card = Nat.card H := by
 classical
 let _ : Fintype H := Fintype.ofFinite H
 rw [Nat.card_eq_fintype_card]
 have h := Fintype.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H ({c} : Set (G ⧸ H)))
 simpa only [Set.preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fintype.card_prod,
   Fintype.card_unique, mul_one, Fintype.card_subtype] using h
theorem quotient_fiber_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H) :
   (S.filter (fun a => QuotientAddGroup.mk a = c)).card ≤ Nat.card H := by
 classical
 rw [← quotient_full_fiber_card H c]
 apply Finset.card_le_card
 exact Finset.filter_subset_filter _ (Finset.subset_univ _)
theorem quotient_fiber_defect_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H)
   (hc : c ∈ S.image QuotientAddGroup.mk) :
   S.card + Nat.card H ≤ (S.filter (fun a => QuotientAddGroup.mk a = c)).card +
     (S.image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H :=
 fiber_card_defect_bound S (QuotientAddGroup.mk : G → G ⧸ H) c (Nat.card H)
   hc (fun b _ => quotient_fiber_card_le H S b)
end E

namespace E
open scoped Classical Pointwise
theorem stabilizer_natCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (R : Finset G) (hR : R.Nonempty) :
   Nat.card (AddAction.stabilizer G (R : Set G)) = R.addStab.card := by
 have heq := Finset.coe_addStab hR
 have hc := Nat.card_congr (Set.equivOfEq heq)
 calc
   Nat.card (AddAction.stabilizer G (R : Set G)) = Nat.card R.addStab := hc.symm
   _ = R.addStab.card := Nat.card_eq_finsetCard _
theorem stabilizer_quotient_saturation_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
   (hR : R.Nonempty) :
   (S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
     Nat.card (AddAction.stabilizer G (R : Set G)) = (S + R.addStab).card := by
 rw [stabilizer_natCard R hR, Nat.mul_comm]
 convert Finset.card_addStab_add_card_image_coe' S R using 1
theorem stabilizer_quotient_self_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (R : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
   (hR : R.Nonempty) :
   R.card = (R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
     Nat.card (AddAction.stabilizer G (R : Set G)) := by
 simpa only [Finset.add_addStab] using (stabilizer_quotient_saturation_card R R hR).symm
theorem stabilizer_quotient_mem_image {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
   (hR : R.Nonempty) (g : G) :
   QuotientAddGroup.mk g ∈
       S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) ↔
     g ∈ S + R.addStab := by
 classical
 constructor
 · intro hg
   obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hg
   change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
     (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) g at heq
   obtain ⟨z, hz, hsz⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp heq
   have hz' : z ∈ R.addStab := by
     change z ∈ (R.addStab : Set G)
     rw [Finset.coe_addStab hR]
     exact hz
   exact Finset.mem_add.mpr ⟨s, hs, z, hz', hsz⟩
 · intro hg
   obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_add.mp hg
   apply Finset.mem_image.mpr
   refine ⟨s, hs, ?_⟩
   change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
     (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) (s + z)
   apply (QuotientAddGroup.mk'_eq_mk' _).mpr
   refine ⟨z, ?_, rfl⟩
   change z ∈ (AddAction.stabilizer G (R : Set G) : Set G)
   rw [← Finset.coe_addStab hR]
   exact hz
end E

namespace E
theorem image_filter_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
   (S : Finset α) (f : α → β) (P : Finset β) :
   (S.filter (fun a => f a ∈ P)).image f = S.image f ∩ P := by
 ext b
 simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
 constructor
 · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
   exact ⟨⟨a, ha, rfl⟩, hp⟩
 · rintro ⟨⟨a, ha, rfl⟩, hp⟩
   exact ⟨a, ⟨ha, hp⟩, rfl⟩
theorem image_filter_mem_preimage {α β γ : Type*}
   [DecidableEq α] [DecidableEq β] [DecidableEq γ]
   (S : Finset α) (f : α → β) (g : β → γ) (P : Finset γ) :
   (S.filter (fun a => g (f a) ∈ P)).image f =
     (S.image f).filter (fun b => g b ∈ P) := by
 ext b
 simp only [Finset.mem_image, Finset.mem_filter]
 constructor
 · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
   exact ⟨⟨a, ha, rfl⟩, hp⟩
 · rintro ⟨⟨a, ha, rfl⟩, hp⟩
   exact ⟨a, ⟨ha, hp⟩, rfl⟩
theorem fiber_partition_card {α β : Type*} [DecidableEq α] [DecidableEq β]
   (S : Finset α) (f : α → β) (P : Finset β) :
   (S.filter (fun a => f a ∈ P)).card +
       (S.filter (fun a => f a ∈ S.image f \ P)).card = S.card := by
 have heq : S.filter (fun a => f a ∈ S.image f \ P) =
     S.filter (fun a => f a ∉ P) := by
   ext a
   simp only [Finset.mem_filter, Finset.mem_sdiff]
   constructor
   · exact fun h => ⟨h.1, h.2.2⟩
   · exact fun h => ⟨h.1, Finset.mem_image_of_mem f h.1, h.2⟩
 rw [heq]
 exact Finset.card_filter_add_card_filter_not ..
theorem fiber_region_card_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
   (S : Finset α) (f : α → β) (P : Finset β) :
   (S.filter (fun a => f a ∈ P)).card =
     ∑ b ∈ P, (S.filter (fun a => f a = b)).card := by
 exact (Finset.sum_card_fiberwise_eq_card_filter S P f).symm
end E

namespace E
open scoped Classical Pointwise
theorem quotient_region_residue_image (S T : Finset ℕ) (q : ℕ) [NeZero q]
   (hR : (naturalResidueImage S q).Nonempty)
   (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
     naturalResidueImage S q) :
   let R := naturalResidueImage S q
   let P := naturalResidueImage T q
   let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
   let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
     P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
   naturalResidueImage U q = P + R.addStab := by
 dsimp only
 rw [naturalResidueImage, image_filter_mem_preimage]
 ext r
 simp only [Finset.mem_filter]
 rw [stabilizer_quotient_mem_image _ _ hR]
 exact ⟨fun h => h.2, fun h => ⟨hsat h, h⟩⟩
theorem quotient_old_region_growth (S T : Finset ℕ) (q : ℕ) (hq : 0 < q) [NeZero q]
   (hR : (naturalResidueImage S q).Nonempty)
   (hT : T ⊆ S) (htrans : T.image (fun n => n + q) ⊆ S)
   (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
     naturalResidueImage S q) :
   let R := naturalResidueImage S q
   let P := naturalResidueImage T q
   let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
   T.card + (P + R.addStab).card ≤
     (S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
       P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))).card := by
 dsimp only
 let R := naturalResidueImage S q
 let P := naturalResidueImage T q
 let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
 let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
   P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
 have hTU : T ⊆ U := by
   intro n hn
   exact Finset.mem_filter.mpr ⟨hT hn,
     Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hn)⟩
 have htranslate : T.image (fun n => n + q) ⊆ U := by
   intro n hn
   obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
   apply Finset.mem_filter.mpr
   refine ⟨htrans (Finset.mem_image_of_mem _ hm), ?_⟩
   simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
   exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)
 have hb := endpoint_extension_card_growth T U q hq hTU htranslate
 rw [quotient_region_residue_image S T q hR hsat] at hb
 exact hb
end E

namespace E
open scoped Pointwise
theorem image_indexed_sumset {ι M N : Type*} [DecidableEq ι]
   [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
   (I : Finset ι) (A : ι → Finset M) (f : M →+ N) :
   (∑ i ∈ I, A i).image f = ∑ i ∈ I, (A i).image f := by
 induction I using Finset.induction_on with
 | empty =>
   change ({0} : Finset M).image f = ({0} : Finset N)
   simp
 | @insert i I hi ih =>
   rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.image_add, ih]
theorem indexed_sumset_card_add {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
   (∑ i ∈ I, (A i).card) + 1 ≤ (∑ i ∈ I, A i).card + I.card := by
 have h := indexed_sumset_card_lower I A hA
 have heq : (∑ i ∈ I, (A i).card) = (∑ i ∈ I, ((A i).card - 1)) + I.card := by
   calc
     _ = ∑ i ∈ I, ((A i).card - 1 + 1) := by
       apply Finset.sum_congr rfl
       intro i hi
       have hp := Finset.card_pos.mpr (hA i hi)
       omega
     _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
 omega
theorem sum_of_input_fibers_subset {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G) :
   (∑ i ∈ I, (A i).filter (fun n => f n = b i)) ⊆
     (∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i) := by
 classical
 intro n hn
 obtain ⟨a, ha, rfl⟩ := (mem_indexed_sumset I (fun i => (A i).filter (fun n => f n = b i)) n).mp hn
 apply Finset.mem_filter.mpr
 constructor
 · exact (mem_indexed_sumset I A _).mpr ⟨a, (fun i hi => (Finset.mem_filter.mp (ha i hi)).1), rfl⟩
 · rw [map_sum]
   exact Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (ha i hi)).2)
theorem sumset_fiber_card_bound {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G)
   (hb : ∀ i ∈ I, b i ∈ (A i).image f) :
   (∑ i ∈ I, ((A i).filter (fun n => f n = b i)).card) + 1 ≤
     ((∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i)).card + I.card := by
 classical
 have hnon : ∀ i ∈ I, ((A i).filter (fun n => f n = b i)).Nonempty := by
   intro i hi
   obtain ⟨n, hn, hnb⟩ := Finset.mem_image.mp (hb i hi)
   exact ⟨n, Finset.mem_filter.mpr ⟨hn, hnb⟩⟩
 have hcard := Finset.card_le_card (sum_of_input_fibers_subset I A f b)
 exact (indexed_sumset_card_add I (fun i => (A i).filter (fun n => f n = b i)) hnon).trans
   (Nat.add_le_add_right hcard _)
end E

namespace E
open scoped Classical Pointwise
theorem quotient_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
   [AddCommGroup G] [Fintype G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)]
   (b : ι → G ⧸ H)
   (hb : ∀ i ∈ I, b i ∈ ((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
   (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
     ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card +
       ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
 classical
 have heach (i : ι) (hi : i ∈ I) :
     ((A i).image f).card + Nat.card H ≤
       ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card +
         (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
   have hd := quotient_fiber_defect_bound H ((A i).image f) (b i) (hb i hi)
   have hl := fiber_card_le_preimage_card (A i) f (QuotientAddGroup.mk : G → G ⧸ H) (b i)
   exact hd.trans (Nat.add_le_add_right hl _)
 have hsum := Finset.sum_le_sum heach
 simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
 have hb' (i : ι) (hi : i ∈ I) :
     b i ∈ (A i).image ((QuotientAddGroup.mk' H).comp f) := by
   change b i ∈ (A i).image (fun n => QuotientAddGroup.mk (f n))
   have hh := hb i hi
   rw [Finset.image_image] at hh
   exact hh
 have hc := sumset_fiber_card_bound I A ((QuotientAddGroup.mk' H).comp f) b hb'
 change (∑ i ∈ I, ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card) + 1 ≤
   ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card at hc
 omega
theorem quotient_sumset_fiber_bound_of_mem {ι G : Type*} [DecidableEq ι]
   [AddCommGroup G] [Fintype G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H)
   (hc : c ∈ ((∑ i ∈ I, A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
   (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
     ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card + I.card +
       ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
 classical
 have hci : c ∈ ∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) := by
   rw [← image_indexed_sumset I (fun i => (A i).image f) (QuotientAddGroup.mk' H),
     ← image_indexed_sumset I A f]
   exact hc
 change c ∈ ((∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) : Finset (G ⧸ H)) : Set (G ⧸ H)) at hci
 rw [Finset.coe_sum, Set.mem_finsetSum] at hci
 obtain ⟨b, hb, hsum⟩ := hci
 have h := quotient_sumset_fiber_bound I A f H b (fun i hi => hb hi)
 rw [hsum] at h
 exact h
end E

namespace E
open scoped Classical Pointwise
theorem stabilized_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
   [AddCommGroup G] [Fintype G] [DecidableEq G]
   (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (R : Finset G)
   [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
   (hR : R.Nonempty) (himage : R = (∑ i ∈ I, A i).image f)
   (c : G ⧸ AddAction.stabilizer G (R : Set G))
   (hc : c ∈ R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))) :
   (∑ i ∈ I, ((A i).image f).card) +
       I.card * Nat.card (AddAction.stabilizer G (R : Set G)) + 1 ≤
     ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card +
       I.card + ∑ i ∈ I, ((A i).image f + R.addStab).card := by
 classical
 have hc' : c ∈ ((∑ i ∈ I, A i).image f).image
     (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) := by
   rw [← himage]
   exact hc
 have hb := quotient_sumset_fiber_bound_of_mem I A f (AddAction.stabilizer G (R : Set G)) c hc'
 have heq : (∑ i ∈ I, (((A i).image f).image
     (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
       Nat.card (AddAction.stabilizer G (R : Set G))) =
     ∑ i ∈ I, ((A i).image f + R.addStab).card := by
   apply Finset.sum_congr rfl
   intro i hi
   exact stabilizer_quotient_saturation_card R ((A i).image f) hR
 rw [heq] at hb
 exact hb
end E

namespace E
theorem periodic_lifting_arithmetic (h d x z p r t k a s : ℕ)
   (hh : 0 < h) (ht : 0 < t) (hpr : p + t = r)
   (hz : z ≤ r * d + (h - 1) * d)
   (hbad : r * d + h ≤ x)
   (hk : k + (h + z) = x + h * d + 1)
   (hlift : a + p * d + t * k ≤ s) :
   a + x + 1 ≤ s + h := by
 have hh' : h - 1 + 1 = h := by omega
 have hz' : z + d ≤ r * d + h * d := by nlinarith
 have hdk : d ≤ k := by omega
 have ht' : t - 1 + 1 = t := by omega
 have hmul := Nat.mul_le_mul_left (t - 1) hdk
 nlinarith
end E

namespace E
open scoped Classical Pointwise
set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem periodic_sumset_lifting {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset ℕ)
   (hA : ∀ i ∈ I, (A i).Nonempty) (T : Finset ℕ) (q : ℕ)
   (hq : 0 < q) [NeZero q]
   (hT : T ⊆ ∑ i ∈ I, A i)
   (htrans : T.image (fun n => n + q) ⊆ ∑ i ∈ I, A i)
   (hsat : naturalResidueImage T q + (naturalResidueImage (∑ i ∈ I, A i) q).addStab ⊆
     naturalResidueImage (∑ i ∈ I, A i) q)
   (hnew :
     let R := naturalResidueImage (∑ i ∈ I, A i) q
     let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
     (naturalResidueImage T q).image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
       R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H)) :
   T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤
     (∑ i ∈ I, A i).card + I.card := by
 classical
 let S := ∑ i ∈ I, A i
 let X := fun i => naturalResidueImage (A i) q
 let R := naturalResidueImage S q
 let P := naturalResidueImage T q
 let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
 let π := (QuotientAddGroup.mk' H)
 let Rq := R.image π
 let Pq := P.image π
 let C := Rq \ Pq
 let d := Nat.card H
 let h := I.card
 let x := ∑ i ∈ I, (X i).card
 let z := ∑ i ∈ I, (X i + R.addStab).card
 let f := Nat.castAddMonoidHom (ZMod q)
 let φ := π.comp f
 have hR : R.Nonempty := by
   exact Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
 have hRsum : R = ∑ i ∈ I, X i := image_indexed_sumset I A f
 have hRcard : R.card = Rq.card * d := stabilizer_quotient_self_card R hR
 have hPcard : (P + R.addStab).card = Pq.card * d :=
   (stabilizer_quotient_saturation_card R P hR).symm
 have hz : z ≤ Rq.card * d + (h - 1) * d := by
   have hb := multiple_kneser I hI X (fun i hi => Finset.image_nonempty.mpr (hA i hi))
   dsimp only at hb
   rw [← hRsum] at hb
   change z ≤ R.card + (h - 1) * R.addStab.card at hb
   rw [hRcard, ← stabilizer_natCard R hR] at hb
   exact hb
 have hglobal : T.card + R.card ≤ S.card := endpoint_extension_card_growth T S q hq hT htrans
 change T.card + x + 1 ≤ S.card + h
 by_cases hbad : R.card + h ≤ x
 · have hnew' : Pq ⊂ Rq := hnew
   have hC : C.Nonempty := Finset.sdiff_nonempty.mpr hnew'.not_superset
   have ht : 0 < C.card := Finset.card_pos.mpr hC
   have hpr : Pq.card + C.card = Rq.card := by
     have hb := Finset.card_sdiff_add_card_eq_card hnew'.subset
     change C.card + Pq.card = Rq.card at hb
     omega
   have hbad' : Rq.card * d + h ≤ x := by simpa only [hRcard] using hbad
   have hh : 0 < h := Finset.card_pos.mpr hI
   have hh' : h - 1 + 1 = h := by omega
   have hz' : z + d ≤ Rq.card * d + h * d := by nlinarith [hz]
   have hsz : h + z ≤ x + h * d + 1 := by omega
   let k := x + h * d + 1 - (h + z)
   have hk : k + (h + z) = x + h * d + 1 := Nat.sub_add_cancel hsz
   have hphi : S.image φ = Rq := by
     change S.image (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q)) =
       (S.image (fun n : ℕ => (n : ZMod q))).image π
     rw [Finset.image_image]
     rfl
   let O := S.filter (fun n => φ n ∈ Pq)
   let U := S.filter (fun n => φ n ∈ C)
   have hpart : O.card + U.card = S.card := by
     have hb := fiber_partition_card S φ Pq
     rw [hphi] at hb
     exact hb
   have hold : T.card + Pq.card * d ≤ O.card := by
     have hb := quotient_old_region_growth S T q hq hR hT htrans hsat
     change T.card + (P + R.addStab).card ≤ O.card at hb
     rw [hPcard] at hb
     exact hb
   have hfiber : ∀ c ∈ C, k ≤ (S.filter (fun n => φ n = c)).card := by
     intro c hc
     have hcr : c ∈ R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
       change c ∈ Rq
       exact (Finset.mem_sdiff.mp hc).1
     have hb := stabilized_sumset_fiber_bound I A f R hR rfl c hcr
     change x + h * d + 1 ≤ (S.filter (fun n => φ n = c)).card + h + z at hb
     omega
   have hU : C.card * k ≤ U.card := by
     rw [show U.card = ∑ c ∈ C, (S.filter (fun n => φ n = c)).card from
       fiber_region_card_eq_sum S φ C]
     calc
       C.card * k = ∑ _c ∈ C, k := by simp
       _ ≤ _ := Finset.sum_le_sum hfiber
   apply periodic_lifting_arithmetic h d x z Pq.card Rq.card C.card k T.card S.card
     hh ht hpr hz hbad' hk
   omega
 · omega
end E

namespace E
open scoped Classical Pointwise
theorem quotient_new_class_of_generating {G : Type*}
   [AddCommGroup G] [Fintype G] [DecidableEq G]
   (P B : Finset G) (hP : P.Nonempty) (hzero : 0 ∈ B)
   (hgen : AddSubgroup.closure (B : Set G) = ⊤)
   (hne : P + B ≠ Finset.univ) :
   let R := P + B
   let H := AddAction.stabilizer G (R : Set G)
   P.image (QuotientAddGroup.mk : G → G ⧸ H) ⊂
     R.image (QuotientAddGroup.mk : G → G ⧸ H) := by
 classical
 let R := P + B
 let H := AddAction.stabilizer G (R : Set G)
 let π := (QuotientAddGroup.mk' H)
 have hR : R.Nonempty := hP.add ⟨0, hzero⟩
 have hPR : P ⊆ R := by
   intro p hp
   exact Finset.mem_add.mpr ⟨p, hp, 0, hzero, add_zero p⟩
 have hsat : P + R.addStab ⊆ R := by
   calc
     P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
     _ = R := Finset.add_addStab R
 change P.image π ⊂ R.image π
 apply Finset.ssubset_iff_subset_ne.mpr
 refine ⟨Finset.image_subset_image hPR, ?_⟩
 intro heq
 have hRP : R = P + R.addStab := by
   apply Finset.Subset.antisymm
   · intro g hg
     apply (stabilizer_quotient_mem_image R P hR g).mp
     change π g ∈ P.image π
     rw [heq]
     exact Finset.mem_image_of_mem π hg
   · exact hsat
 have hfixed : R + B = R := by
   calc
     R + B = (P + R.addStab) + B := by rw [← hRP]
     _ = (P + B) + R.addStab := by ac_rfl
     _ = R := Finset.add_addStab R
 have hB : B ⊆ R.addStab := (Finset.add_subset_left_iff hR).mp hfixed.subset
 have hH : H = ⊤ := by
   apply top_unique
   rw [← hgen]
   apply (AddSubgroup.closure_le H).2
   intro g hg
   change g ∈ (AddAction.stabilizer G (R : Set G) : Set G)
   rw [← Finset.coe_addStab hR]
   exact hB hg
 apply hne
 change R = Finset.univ
 apply Finset.eq_univ_of_forall
 intro g
 have hRcopy := hR
 obtain ⟨r, hr⟩ := hRcopy
 have hd : g - r ∈ R.addStab := by
   change g - r ∈ (R.addStab : Set G)
   rw [Finset.coe_addStab hR]
   change g - r ∈ H
   rw [hH]
   trivial
 rw [← Finset.add_addStab R]
 exact Finset.mem_add.mpr ⟨r, hr, g - r, hd, by abel⟩
end E

namespace E
open scoped Classical Pointwise
theorem integer_sumset_growth_of_generating {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
   (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
   (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
   (hgen : AddSubgroup.closure (naturalResidueImage (A j) q : Set (ZMod q)) = ⊤) :
   (∑ i ∈ I.erase j, A i).card +
       min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤
     (∑ i ∈ I, A i).card := by
 classical
 let T := ∑ i ∈ I.erase j, A i
 let S := ∑ i ∈ I, A i
 let P := naturalResidueImage T q
 let R := naturalResidueImage S q
 let B := naturalResidueImage (A j) q
 have hsum : S = T + A j := by
   change (∑ i ∈ I, A i) = (∑ i ∈ I.erase j, A i) + A j
   rw [← Finset.add_sum_erase I A hj, add_comm]
 have hT : T ⊆ S := by
   rw [hsum]
   intro t ht
   exact Finset.mem_add.mpr ⟨t, ht, 0, hzero, add_zero t⟩
 have htrans : T.image (fun n => n + q) ⊆ S := by
   rw [hsum]
   intro n hn
   obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
   exact Finset.mem_add.mpr ⟨t, ht, q, hendpoint, rfl⟩
 have hres : R = P + B := by
   change S.image (Nat.castAddMonoidHom (ZMod q)) =
     T.image (Nat.castAddMonoidHom (ZMod q)) + (A j).image (Nat.castAddMonoidHom (ZMod q))
   rw [hsum, Finset.image_add]
 have hP : P.Nonempty := Finset.image_nonempty.mpr
   (indexed_sumset_nonempty (I.erase j) A (fun i hi => hA i (Finset.mem_of_mem_erase hi)))
 have hR : R.Nonempty := Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
 have hglobal := endpoint_extension_card_growth T S q hq hT htrans
 by_cases hfull : R = Finset.univ
 · have hcard : R.card = q := by rw [hfull, Finset.card_univ, ZMod.card]
   change T.card + R.card ≤ S.card at hglobal
   rw [hcard] at hglobal
   exact (Nat.add_le_add_left (Nat.min_le_left _ _) T.card).trans hglobal
 · have hsat : P + R.addStab ⊆ R := by
     have hPR : P ⊆ R := Finset.image_subset_image hT
     calc
       P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
       _ = R := Finset.add_addStab R
   have hnew :
       let R' := naturalResidueImage S q
       let H := AddAction.stabilizer (ZMod q) (R' : Set (ZMod q))
       P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
         R'.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
     dsimp only
     change P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q))) ⊂
       R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q)))
     rw [hres]
     apply quotient_new_class_of_generating P B hP
     · exact Finset.mem_image.mpr ⟨0, hzero, by simp⟩
     · exact hgen
     · rwa [← hres]
   have hb := periodic_sumset_lifting I ⟨j, hj⟩ A hA T q hq hT htrans hsat hnew
   change T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤ S.card + I.card at hb
   have htcard : T.card ≤ S.card := Finset.card_le_card hT
   have hmin := Nat.min_le_right q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card)
   change T.card + min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤ S.card
   omega
end E

namespace E
theorem natural_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
   (a b : ℕ) (ha : (a : ZMod q) ∈ H) (hb : (b : ZMod q) ∈ H) :
   (Nat.gcd a b : ZMod q) ∈ H := by
 have heq := congrArg (fun n : ℤ => (n : ZMod q)) (Nat.gcd_eq_gcd_ab a b)
 simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at heq
 rw [heq]
 have hs := H.add_mem (H.zsmul_mem ha (Nat.gcdA a b)) (H.zsmul_mem hb (Nat.gcdB a b))
 simpa only [zsmul_eq_mul, mul_comm] using hs
theorem natural_finset_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
   (A : Finset ℕ) (hA : ∀ a ∈ A, (a : ZMod q) ∈ H) :
   ((A.gcd id : ℕ) : ZMod q) ∈ H := by
 classical
 induction A using Finset.induction_on with
 | empty => simpa only [Finset.gcd_empty, Nat.cast_zero] using H.zero_mem
 | @insert a A ha ih =>
   rw [Finset.gcd_insert]
   exact natural_gcd_mem_addSubgroup q H a (A.gcd id)
     (hA a (Finset.mem_insert_self _ _))
     (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb)))
theorem natural_residue_generates_of_gcd_one (A : Finset ℕ) (q : ℕ) [NeZero q]
   (hgcd : A.gcd id = 1) :
   AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
 let H := AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q))
 have hA : ∀ a ∈ A, (a : ZMod q) ∈ H := by
   intro a ha
   apply AddSubgroup.subset_closure
   exact Finset.mem_image_of_mem _ ha
 have hone : (1 : ZMod q) ∈ H := by
   have h := natural_finset_gcd_mem_addSubgroup q H A hA
   simpa only [hgcd, Nat.cast_one] using h
 apply top_unique
 intro r _
 have hm := H.nsmul_mem hone r.val
 simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using hm
theorem natural_residue_generates_of_no_progression (A : Finset ℕ) (q : ℕ) [NeZero q]
   (hA : ∀ d a : ℕ, (∀ n ∈ A, n % d = a % d) → d = 1) :
   AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
 apply natural_residue_generates_of_gcd_one A q
 apply hA (A.gcd id) 0
 intro n hn
 have hd : (A.gcd id : ℕ) ∣ n := Finset.gcd_dvd (f := id) hn
 rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_mod]
end E

namespace E
theorem natCast_eq_on_closed_interval (q x y : ℕ) (hq : 0 < q)
   (hx : x ≤ q) (hy : y ≤ q) :
   (x : ZMod q) = (y : ZMod q) ↔
     x = y ∨ (x = 0 ∧ y = q) ∨ (x = q ∧ y = 0) := by
 constructor
 · intro h
   have hv : x % q = y % q := by
     simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod q => z.val) h
   by_cases hxq : x = q
   · subst x
     by_cases hyq : y = q
     · exact Or.inl hyq.symm
     · rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega : y < q)] at hv
       exact Or.inr (Or.inr ⟨rfl, hv.symm⟩)
   · by_cases hyq : y = q
     · subst y
       rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_self] at hv
       exact Or.inr (Or.inl ⟨hv, rfl⟩)
     · rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_eq_of_lt (by omega : y < q)] at hv
       exact Or.inl hv
 · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
   · exact congrArg (fun n : ℕ => (n : ZMod q)) h
   · simp
   · simp
theorem naturalResidueImage_card_of_not_both_endpoints (A : Finset ℕ) (q : ℕ)
   (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) (hends : ¬ (0 ∈ A ∧ q ∈ A)) :
   (naturalResidueImage A q).card = A.card := by
 classical
 apply Finset.card_image_of_injOn
 intro x hx y hy hxy
 have h := (natCast_eq_on_closed_interval q x y hq
   (Finset.mem_Icc.mp (hA hx)).2 (Finset.mem_Icc.mp (hA hy)).2).mp hxy
 rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 · exact h
 · exact False.elim (hends ⟨hx, hy⟩)
 · exact False.elim (hends ⟨hy, hx⟩)
theorem naturalResidueImage_card_closed_interval (A : Finset ℕ) (q : ℕ)
   (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) :
   (naturalResidueImage A q).card = if 0 ∈ A ∧ q ∈ A then A.card - 1 else A.card := by
 classical
 by_cases hends : 0 ∈ A ∧ q ∈ A
 · rw [ite_eq_left hends]
   have himage : naturalResidueImage A q = naturalResidueImage (A.erase q) q := by
     apply Finset.Subset.antisymm
     · intro r hr
       obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
       by_cases hxq : x = q
       · subst x
         exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by omega, hends.1⟩, by simp⟩
       · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
     · exact Finset.image_subset_image (Finset.erase_subset _ _)
   rw [himage, naturalResidueImage_card_of_not_both_endpoints (A.erase q) q hq
     ((Finset.erase_subset _ _).trans hA) (by simp), Finset.card_erase_of_mem hends.2]
 · rw [ite_eq_right hends]
   exact naturalResidueImage_card_of_not_both_endpoints A q hq hA hends
end E

namespace E
open scoped Classical Pointwise
theorem lev_integer_growth {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
   (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
   (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
   (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
   (hprimitive : ∀ d a : ℕ, (∀ n ∈ A j, n % d = a % d) → d = 1) :
   (∑ i ∈ I.erase j, A i).card +
       min q ((∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card) +
         1 - I.card) ≤ (∑ i ∈ I, A i).card := by
 have hg := natural_residue_generates_of_no_progression (A j) q hprimitive
 have hb := integer_sumset_growth_of_generating I A j hj hA q hq hzero hendpoint hg
 have heq : (∑ i ∈ I, (naturalResidueImage (A i) q).card) =
     ∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card := by
   apply Finset.sum_congr rfl
   intro i hi
   exact naturalResidueImage_card_closed_interval (A i) q hq (hbound i hi)
 rwa [heq] at hb
theorem lev_uniform_growth {ι : Type*} [DecidableEq ι]
   (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
   (q n : ℕ) (hq : 0 < q) [NeZero q] (hn : 2 ≤ n)
   (hcard : ∀ i ∈ I, n ≤ (A i).card)
   (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
   (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
   (hprimitive : ∀ d a : ℕ, (∀ v ∈ A j, v % d = a % d) → d = 1) :
   (∑ i ∈ I.erase j, A i).card + min q (I.card * (n - 2) + 1) ≤
     (∑ i ∈ I, A i).card := by
 have hA : ∀ i ∈ I, (A i).Nonempty := by
   intro i hi
   apply Finset.card_pos.mp
   have hc := hcard i hi
   omega
 have hb := lev_integer_growth I A j hj hA q hq hbound hzero hendpoint hprimitive
 let f := fun i => if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card
 have hsum : I.card * (n - 1) ≤ ∑ i ∈ I, f i := by
   calc
     I.card * (n - 1) = ∑ _i ∈ I, (n - 1) := by simp
     _ ≤ _ := by
       apply Finset.sum_le_sum
       intro i hi
       have hc := hcard i hi
       dsimp only [f]
       split_ifs <;> omega
 have heq : I.card * (n - 1) = I.card * (n - 2) + I.card := by
   have heq' : n - 1 = (n - 2) + 1 := by omega
   rw [heq', Nat.mul_add, mul_one]
 have hm : I.card * (n - 2) + 1 ≤ (∑ i ∈ I, f i) + 1 - I.card := by omega
 have hmin := min_le_min_left q hm
 exact (Nat.add_le_add_left hmin _).trans hb
end E

namespace E
open scoped Pointwise
def natSetSpan (A : Finset ℕ) : ℕ := A.sup id
theorem le_natSetSpan {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a ≤ natSetSpan A :=
 Finset.le_sup (f := id) ha
theorem natSetSpan_mem {A : Finset ℕ} (hA : A.Nonempty) : natSetSpan A ∈ A := by
 simpa only [natSetSpan, Set.image_id, Finset.mem_coe] using
   (Finset.sup_mem_of_nonempty (f := id) hA)
theorem natSetSpan_upper (A : Finset ℕ) : A ⊆ Finset.Icc 0 (natSetSpan A) := by
 intro a ha
 exact Finset.mem_Icc.mpr ⟨Nat.zero_le a, le_natSetSpan ha⟩
theorem natSetSpan_le_of_bound {A : Finset ℕ} {L : ℕ} (hA : A ⊆ Finset.Icc 0 L) :
   natSetSpan A ≤ L := by
 apply Finset.sup_le
 intro a ha
 exact (Finset.mem_Icc.mp (hA ha)).2
theorem indexed_sumset_span {ι : Type*} [DecidableEq ι] (I : Finset ι)
   (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
   natSetSpan (∑ i ∈ I, A i) = ∑ i ∈ I, natSetSpan (A i) := by
 apply le_antisymm
 · exact natSetSpan_le_of_bound (indexed_sumset_bound I A (fun i => natSetSpan (A i))
     (fun i _ => natSetSpan_upper (A i)))
 · apply le_natSetSpan
   exact (mem_indexed_sumset I A _).mpr
     ⟨fun i => natSetSpan (A i), (fun i hi => natSetSpan_mem (hA i hi)), rfl⟩
theorem indexed_sumset_zero {ι : Type*} [DecidableEq ι] (I : Finset ι)
   (A : ι → Finset ℕ) (hA : ∀ i ∈ I, 0 ∈ A i) : 0 ∈ ∑ i ∈ I, A i := by
 apply (mem_indexed_sumset I A 0).mpr
 exact ⟨fun _ => 0, hA, by simp⟩
theorem card_le_natSetSpan_add_one (A : Finset ℕ) : A.card ≤ natSetSpan A + 1 := by
 have h := Finset.card_le_card (natSetSpan_upper A)
 simpa using h
end E

namespace E
open scoped Classical Pointwise
theorem sorted_prefix_growth_step (A : ℕ → Finset ℕ) (k n j : ℕ)
   (hn : 2 ≤ n) (hj : j < k)
   (hcard : ∀ i < k, n ≤ (A i).card)
   (hzero : ∀ i < k, 0 ∈ A i)
   (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
   (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
   (∑ i ∈ Finset.range j, A i).card +
       min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1) ≤
     (∑ i ∈ Finset.range (j + 1), A i).card := by
 have hAj : (A j).Nonempty := ⟨0, hzero j hj⟩
 have hq : 0 < natSetSpan (A j) := by
   have hc := card_le_natSetSpan_add_one (A j)
   have hcn := hcard j hj
   omega
 let _ : NeZero (natSetSpan (A j)) := ⟨by omega⟩
 have hb := lev_uniform_growth (Finset.range (j + 1)) A j (by simp)
   (natSetSpan (A j)) n hq hn
   (fun i hi => hcard i (by have := Finset.mem_range.mp hi; omega))
   (fun i hi => by
     intro v hv
     exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
       (le_natSetSpan hv).trans (hmono i j (by have := Finset.mem_range.mp hi; omega) hj)⟩)
   (hzero j hj) (natSetSpan_mem hAj) (hprimitive j hj)
 have herase : (Finset.range (j + 1)).erase j = Finset.range j := by
   ext i
   simp only [Finset.mem_erase, Finset.mem_range]
   omega
 simpa only [Finset.card_range, herase] using hb
theorem sorted_prefix_card_lower (A : ℕ → Finset ℕ) (k n : ℕ)
   (hn : 2 ≤ n)
   (hcard : ∀ i < k, n ≤ (A i).card)
   (hzero : ∀ i < k, 0 ∈ A i)
   (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
   (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
   1 + (∑ j ∈ Finset.range k, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
     (∑ i ∈ Finset.range k, A i).card := by
 have hprefix : ∀ l ≤ k,
     1 + (∑ j ∈ Finset.range l, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
       (∑ i ∈ Finset.range l, A i).card := by
   intro l
   induction l with
   | zero => simp
   | succ l ih =>
     intro hl
     have hprev := ih (by omega)
     have hstep := sorted_prefix_growth_step A k n l hn (by omega) hcard hzero hprimitive hmono
     rw [Finset.sum_range_succ]
     omega
 exact hprefix k le_rfl
end E

namespace E
open scoped Classical Pointwise
theorem paired_span_min_bound (L : ℕ → ℕ) (h n : ℕ) (hn : 2 ≤ n)
   (hlower : ∀ i < 2 * h, n - 1 ≤ L i)
   (hupper : ∀ i < 2 * h, L i ≤ (h + 1) * (n - 2) + 1)
   (hpair : ∀ i < h, L i ≤ L (h + i)) :
   (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
     2 * ∑ i ∈ Finset.range (2 * h), min (L i) ((i + 1) * (n - 2) + 1) := by
 let M := fun i => min (L i) ((i + 1) * (n - 2) + 1)
 have hlow : h * (n - 1) ≤ ∑ i ∈ Finset.range h, M i := by
   calc
     h * (n - 1) = ∑ _i ∈ Finset.range h, (n - 1) := by simp
     _ ≤ _ := by
       apply Finset.sum_le_sum
       intro i hi
       have hi' := Finset.mem_range.mp hi
       have hLi := hlower i (by omega)
       have hm : n - 1 ≤ (i + 1) * (n - 2) + 1 := by
         have heq : n - 1 = (n - 2) + 1 := by omega
         nlinarith [Nat.zero_le (i * (n - 2))]
       exact le_min hLi hm
 have hsat : (∑ i ∈ Finset.range h, M (h + i)) = ∑ i ∈ Finset.range h, L (h + i) := by
   apply Finset.sum_congr rfl
   intro i hi
   have hi' := Finset.mem_range.mp hi
   have hLi := hupper (h + i) (by omega)
   have hm : (h + 1) * (n - 2) ≤ (h + i + 1) * (n - 2) := by
     nlinarith [Nat.zero_le (i * (n - 2))]
   exact min_eq_left (hLi.trans (Nat.add_le_add_right hm 1))
 have hpairs : (∑ i ∈ Finset.range h, L i) ≤ ∑ i ∈ Finset.range h, L (h + i) :=
   Finset.sum_le_sum (fun i hi => hpair i (Finset.mem_range.mp hi))
 change (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
   2 * ∑ i ∈ Finset.range (2 * h), M i
 rw [show 2 * h = h + h by omega, Finset.sum_range_add, Finset.sum_range_add, hsat]
 nlinarith
theorem sorted_prefix_density (A : ℕ → Finset ℕ) (h n : ℕ) (hn : 2 ≤ n)
   (hcard : ∀ i < 2 * h, n ≤ (A i).card)
   (hzero : ∀ i < 2 * h, 0 ∈ A i)
   (hprimitive : ∀ i < 2 * h, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
   (hmono : ∀ i l, i ≤ l → l < 2 * h → natSetSpan (A i) ≤ natSetSpan (A l))
   (hupper : ∀ i < 2 * h, natSetSpan (A i) ≤ (h + 1) * (n - 2) + 1) :
   natSetSpan (∑ i ∈ Finset.range (2 * h), A i) + 2 * h * (n - 1) + 2 ≤
     2 * (∑ i ∈ Finset.range (2 * h), A i).card := by
 have hnon : ∀ i ∈ Finset.range (2 * h), (A i).Nonempty :=
   fun i hi => ⟨0, hzero i (Finset.mem_range.mp hi)⟩
 have hg := sorted_prefix_card_lower A (2 * h) n hn hcard hzero hprimitive hmono
 have hp := paired_span_min_bound (fun i => natSetSpan (A i)) h n hn
   (fun i hi => by
     have hc := hcard i hi
     have hs := card_le_natSetSpan_add_one (A i)
     omega) hupper (fun i hi => hmono i (h + i) (by omega) (by omega))
 rw [indexed_sumset_span (Finset.range (2 * h)) A hnon]
 nlinarith
end E

namespace E
theorem sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
   (∑ i ∈ Finset.range (2 * k), f i) =
     (∑ i ∈ Finset.range k, f (2 * i)) + (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
     Finset.sum_range_succ, Finset.sum_range_succ, ih,
     Finset.sum_range_succ, Finset.sum_range_succ]
   ac_rfl
theorem alternating_span_balance (L : ℕ → ℕ) (k l : ℕ)
   (hmono : ∀ i j, i ≤ j → j < 2 * k → L i ≤ L j)
   (hbound : ∀ i < 2 * k, L i ≤ l) :
   (∑ i ∈ Finset.range k, L (2 * i)) ≤ (∑ i ∈ Finset.range k, L (2 * i + 1)) ∧
     (∑ i ∈ Finset.range k, L (2 * i + 1)) ≤ (∑ i ∈ Finset.range k, L (2 * i)) + l := by
 constructor
 · apply Finset.sum_le_sum
   intro i hi
   exact hmono _ _ (by omega) (by have := Finset.mem_range.mp hi; omega)
 · have htel : ∀ h ≤ k,
       (∑ i ∈ Finset.range h, L (2 * i + 1)) + L 0 ≤
         (∑ i ∈ Finset.range h, L (2 * i)) + L (2 * h - 1) := by
     intro h
     induction h with
     | zero => simp
     | succ h ih =>
       intro hh
       have hi := ih (by omega)
       have hnext : L (2 * h - 1) ≤ L (2 * h) := hmono _ _ (by omega) (by omega)
       rw [Finset.sum_range_succ, Finset.sum_range_succ,
         show 2 * (h + 1) - 1 = 2 * h + 1 by omega]
       omega
   by_cases hk : k = 0
   · subst k
     simp
   · have ht := htel k le_rfl
     have hb := hbound (2 * k - 1) (by omega)
     omega
end E

namespace E
theorem dense_int_sumset_interval (A B : Finset ℤ) (L₁ L₂ : ℕ)
   (hA : A ⊆ Finset.Icc 0 (L₁ : ℤ)) (hB : B ⊆ Finset.Icc 0 (L₂ : ℤ))
   (hL₁ : (L₁ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
   (hL₂ : (L₂ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
   (g : ℤ) (hlo : (L₁ : ℤ) + L₂ - ((A.card + B.card : ℕ) - 2) ≤ g)
   (hhi : g ≤ (A.card + B.card : ℕ) - 2) :
   ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
 classical
 let R := B.image (fun b => g - b)
 let U := Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)
 have hAU : A ⊆ U := by
   intro a ha
   have ha' := Finset.mem_Icc.mp (hA ha)
   apply Finset.mem_Icc.mpr
   omega
 have hRU : R ⊆ U := by
   intro r hr
   obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
   have hb' := Finset.mem_Icc.mp (hB hb)
   apply Finset.mem_Icc.mpr
   omega
 have hRcard : R.card = B.card := by
   change (B.image (fun b => g - b)).card = B.card
   apply Finset.card_image_of_injective
   intro a b hab
   change g - a = g - b at hab
   omega
 have hUcard : (U.card : ℤ) = max (L₁ : ℤ) g + 1 - min 0 (g - L₂) := by
   change ((Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)).card : ℤ) = _
   rw [Int.card_Icc]
   omega
 have hU : U.card < A.card + R.card := by
   rw [hRcard]
   have h : (U.card : ℤ) < (A.card + B.card : ℕ) := by omega
   exact_mod_cast h
 obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hAU hRU hU
 obtain ⟨haA, haR⟩ := Finset.mem_inter.mp ha
 obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haR
 exact ⟨a, haA, b, hb, by omega⟩
theorem dense_nat_sumset_interval (A B : Finset ℕ) (L₁ L₂ : ℕ)
   (hA : A ⊆ Finset.Icc 0 L₁) (hB : B ⊆ Finset.Icc 0 L₂)
   (hL₁ : L₁ + 2 ≤ A.card + B.card) (hL₂ : L₂ + 2 ≤ A.card + B.card)
   (g : ℕ) (hlo : L₁ + L₂ ≤ g + (A.card + B.card - 2))
   (hhi : g ≤ A.card + B.card - 2) :
   ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
 classical
 let A' := A.image (fun a : ℕ => (a : ℤ))
 let B' := B.image (fun b : ℕ => (b : ℤ))
 have hcast : Function.Injective (fun n : ℕ => (n : ℤ)) := by
   intro m n hmn
   change (m : ℤ) = (n : ℤ) at hmn
   exact Int.ofNat.inj hmn
 have hAi : A'.card = A.card := Finset.card_image_of_injective _ hcast
 have hBi : B'.card = B.card := Finset.card_image_of_injective _ hcast
 have hAs : A' ⊆ Finset.Icc 0 (L₁ : ℤ) := by
   intro a ha
   obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
   have hn' := Finset.mem_Icc.mp (hA hn)
   exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
 have hBs : B' ⊆ Finset.Icc 0 (L₂ : ℤ) := by
   intro b hb
   obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
   have hn' := Finset.mem_Icc.mp (hB hn)
   exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
 have h₁ : (L₁ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
   rw [hAi, hBi]
   omega
 have h₂ : (L₂ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
   rw [hAi, hBi]
   omega
 have hg₁ : (L₁ : ℤ) + L₂ - ((A'.card + B'.card : ℕ) - 2) ≤ g := by
   rw [hAi, hBi]
   omega
 have hg₂ : (g : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
   rw [hAi, hBi]
   omega
 obtain ⟨a, ha, b, hb, hab⟩ := dense_int_sumset_interval A' B' L₁ L₂ hAs hBs h₁ h₂ g hg₁ hg₂
 obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
 obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
 exact ⟨u, hu, v, hv, by exact_mod_cast hab⟩
end E

namespace E
open scoped Classical Pointwise
theorem interval_of_dense_balanced_sumsets (A B : Finset ℕ) (l m : ℕ)
   (hdA : natSetSpan A + m + 2 ≤ 2 * A.card)
   (hdB : natSetSpan B + m + 2 ≤ 2 * B.card)
   (hbalance : natSetSpan A ≤ natSetSpan B ∧ natSetSpan B ≤ natSetSpan A + l)
   (hl : l ≤ 2 * m) :
   ∃ a L : ℕ, 2 * m ≤ L ∧ ∀ g ∈ Finset.Icc a (a + L), g ∈ A + B := by
 let s := natSetSpan A + natSetSpan B
 let c := A.card + B.card - 2
 have hcardA := card_le_natSetSpan_add_one A
 have hcardB := card_le_natSetSpan_add_one B
 have hc : c ≤ s := by dsimp only [c, s]; omega
 have hd : s + 2 * m ≤ 2 * c := by dsimp only [c, s]; omega
 have hA : natSetSpan A + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
 have hB : natSetSpan B + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
 refine ⟨s - c, 2 * c - s, ?_, ?_⟩
 · omega
 · intro g hg
   have hgg := Finset.mem_Icc.mp hg
   obtain ⟨a, ha, b, hb, hab⟩ := dense_nat_sumset_interval A B (natSetSpan A) (natSetSpan B)
     (natSetSpan_upper A) (natSetSpan_upper B) hA hB g
     (by change s ≤ g + c; omega) (by change g ≤ c; omega)
   exact Finset.mem_add.mpr ⟨a, ha, b, hb, hab⟩
end E

namespace E
open scoped Classical Pointwise
theorem sorted_128_sumset_interval (A : ℕ → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
   (hcard : ∀ i < 128, n ≤ (A i).card)
   (hzero : ∀ i < 128, 0 ∈ A i)
   (hprimitive : ∀ i < 128, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
   (hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (A i) ≤ natSetSpan (A j))
   (hupper : ∀ i < 128, natSetSpan (A i) ≤ l)
   (hl : l ≤ 33 * (n - 2) + 1) :
   ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
     ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i ∈ Finset.range 128, A i := by
 let E := fun i => A (2 * i)
 let O := fun i => A (2 * i + 1)
 let S₀ := ∑ i ∈ Finset.range 64, E i
 let S₁ := ∑ i ∈ Finset.range 64, O i
 have he : natSetSpan S₀ + 64 * (n - 1) + 2 ≤ 2 * S₀.card := by
   apply sorted_prefix_density E 32 n hn
   · intro i hi
     exact hcard _ (by omega)
   · intro i hi
     exact hzero _ (by omega)
   · intro i hi
     exact hprimitive _ (by omega)
   · intro i j hij hj
     exact hmono _ _ (by omega) (by omega)
   · intro i hi
     exact (hupper _ (by omega)).trans hl
 have ho : natSetSpan S₁ + 64 * (n - 1) + 2 ≤ 2 * S₁.card := by
   apply sorted_prefix_density O 32 n hn
   · intro i hi
     exact hcard _ (by omega)
   · intro i hi
     exact hzero _ (by omega)
   · intro i hi
     exact hprimitive _ (by omega)
   · intro i j hij hj
     exact hmono _ _ (by omega) (by omega)
   · intro i hi
     exact (hupper _ (by omega)).trans hl
 have hbalance : natSetSpan S₀ ≤ natSetSpan S₁ ∧ natSetSpan S₁ ≤ natSetSpan S₀ + l := by
   have hnE : ∀ i ∈ Finset.range 64, (E i).Nonempty :=
     fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
   have hnO : ∀ i ∈ Finset.range 64, (O i).Nonempty :=
     fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
   rw [indexed_sumset_span (Finset.range 64) E hnE, indexed_sumset_span (Finset.range 64) O hnO]
   exact alternating_span_balance (fun i => natSetSpan (A i)) 64 l hmono hupper
 have hl' : l ≤ 2 * (64 * (n - 1)) := by omega
 obtain ⟨a, L, hL, hI⟩ := interval_of_dense_balanced_sumsets S₀ S₁ l (64 * (n - 1)) he ho hbalance hl'
 refine ⟨a, L, by omega, ?_⟩
 intro g hg
 rw [show 128 = 2 * 64 by norm_num, sum_range_even_odd]
 exact hI g hg
end E

namespace E
open scoped Classical Pointwise
theorem interval_for_128_sets (A : Fin 128 → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
   (hcard : ∀ i, n ≤ (A i).card) (hzero : ∀ i, 0 ∈ A i)
   (hprimitive : ∀ i, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
   (hbound : ∀ i, A i ⊆ Finset.Icc 0 l) (hl : l ≤ 33 * (n - 2) + 1) :
   ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
     ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i, A i := by
 classical
 let f := fun i : Fin 128 => natSetSpan (A i)
 let σ := Tuple.sort f
 let D := fun i : ℕ => A (σ (Fin.ofNat 128 i))
 have hsort : Monotone (f ∘ σ) := Tuple.monotone_sort f
 have hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (D i) ≤ natSetSpan (D j) := by
   intro i j hij hj
   have hi : i < 128 := by omega
   apply hsort
   change i % 128 ≤ j % 128
   rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
   exact hij
 have hupper : ∀ i < 128, natSetSpan (D i) ≤ l := by
   intro i _
   exact natSetSpan_le_of_bound (hbound _)
 obtain ⟨a, L, hL, hI⟩ := sorted_128_sumset_interval D n l hn
   (fun i _ => hcard _) (fun i _ => hzero _) (fun i _ => hprimitive _)
   hmono hupper hl
 have hsum : (∑ i ∈ Finset.range 128, D i) = ∑ i, A i := by
   calc
     _ = ∑ i : Fin 128, D i.val := (Fin.sum_univ_eq_sum_range D 128).symm
     _ = ∑ i : Fin 128, A (σ i) := by simp only [D, Fin.ofNat_val_eq_self]
     _ = _ := Equiv.sum_comp σ A
 refine ⟨a, L, hL, ?_⟩
 intro g hg
 rw [← hsum]
 exact hI g hg
end E

namespace E
def levMultiplicityCeil (l n : ℕ) : ℕ := (l - 1 + (n - 2) - 1) / (n - 2)
theorem lev_parameters_large (m : ℕ) (hm : 128 ≤ m) :
   3 ≤ m / 16 ∧ levMultiplicityCeil (2 * m) (m / 16) ≤ 48 ∧
     2 * levMultiplicityCeil (2 * m) (m / 16) < 128 := by
 have hq : 8 ≤ m / 16 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 have hmod := Nat.mod_lt m (show 0 < 16 by omega)
 have heq := Nat.mod_add_div m 16
 have hden : 0 < m / 16 - 2 := by omega
 have hnum : 2 * m - 1 + (m / 16 - 2) - 1 < 49 * (m / 16 - 2) := by omega
 have hbound : levMultiplicityCeil (2 * m) (m / 16) < 49 := by
   unfold levMultiplicityCeil
   exact (Nat.div_lt_iff_lt_mul hden).mpr hnum
 omega
theorem lev_interval_covers_next_power (N k s : ℕ) (hk : 0 < k)
   (hN : 128 ≤ N) (hkN : 2 * k ≤ N) (hs : 4 ≤ s) :
   (N + 1) ^ k ≤ 128 * (s * N ^ k / 16 - 1) := by
 have hp : N ≤ N ^ k := by
   simpa only [pow_one] using
     (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 1 ≤ k by omega))
 have hpower : 128 ≤ N ^ k := hN.trans hp
 have hmul : 4 * N ^ k ≤ s * N ^ k := Nat.mul_le_mul_right (N ^ k) hs
 have hmod := Nat.mod_lt (s * N ^ k) (show 0 < 16 by omega)
 have heq := Nat.mod_add_div (s * N ^ k) 16
 have hlarge : 2 * N ^ k ≤ 128 * (s * N ^ k / 16 - 1) := by omega
 exact (next_power_le_twice (by omega) hkN).trans hlarge
end E

namespace E
theorem sharp_interval_ratio (m : ℕ) (hm : 1536 ≤ m) :
   3 ≤ m / 16 ∧ 2 * m ≤ 33 * (m / 16 - 2) + 1 := by
 have hq : 96 ≤ m / 16 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 have hmod := Nat.mod_lt m (show 0 < 16 by omega)
 have heq := Nat.mod_add_div m 16
 omega
end E

namespace E
open scoped Classical Pointwise
theorem good_degrees_represented_interval
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k a L : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2 * k ≤ fourierN k + 1 ∧
     representedInterval k (fourierN k) a L ∧
     (fourierN k + 1) ^ k ≤ L ∧ a ≤ 256 * (fourierN k) ^ (k + 1) := by
 classical
 obtain ⟨K, hK⟩ := good_degrees_gcd_one_groups hinput
 refine ⟨K, ?_⟩
 intro Y hY
 obtain ⟨k, hkY, hk2Y, hk20, hlarge, J, hsub, hdisj, hcard, hspan, hprogression⟩ := hK Y hY
 let N := fourierN k
 let s := reserveGroupSize N k
 let m := s * N ^ k
 let A := fun j : Fin 128 => finitePowerSums (J j) k
 have hN : 40960 ≤ N := by dsimp only [N]; omega
 have hs : 4 ≤ s := by
   change 4 ≤ N / (512 * k)
   apply (Nat.le_div_iff_mul_le (show 0 < 512 * k by omega)).mpr
   dsimp only [N]
   omega
 have hp : N ≤ N ^ k := by
   simpa only [pow_one] using
     (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 1 ≤ k by omega))
 have hm : 1536 ≤ m := by
   have hh := Nat.mul_le_mul_right (N ^ k) (show 1 ≤ s by omega)
   dsimp only [m]
   omega
 obtain ⟨hn, hratio⟩ := sharp_interval_ratio m hm
 have hbound : ∀ j, A j ⊆ Finset.Icc 0 (2 * m) := by
   intro j
   apply finitePowerSums_subset_interval
   have hb : ((∑ b ∈ J j, b ^ k : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by
     simpa only [m, s, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
       Nat.cast_pow, mul_assoc] using hspan j
   exact_mod_cast hb.le
 have hcardA : ∀ j, m / 16 ≤ (A j).card := by
   intro j
   have hb : (m : ℝ) / 16 ≤ (A j).card := by
     simpa only [A, m, s, N, Nat.cast_mul, Nat.cast_pow] using hcard j
   have hfloor : ((m / 16 : ℕ) : ℝ) ≤ (m : ℝ) / 16 := Nat.cast_div_le
   exact_mod_cast hfloor.trans hb
 obtain ⟨a, L, hL, hI⟩ := interval_for_128_sets A (m / 16) (2 * m) (by omega)
   hcardA (fun j => zero_mem_finitePowerSums (J j) k) hprogression hbound hratio
 have hrep : representedInterval k N a L := by
   intro g hga hgL
   have hg := hI g (Finset.mem_Icc.mpr ⟨hga, hgL⟩)
   obtain ⟨f, hf, hsum⟩ := (mem_indexed_sumset Finset.univ A g).mp hg
   rw [← hsum]
   exact representedUpTo_of_group_sums J k N hsub hdisj f (fun j => hf j (Finset.mem_univ _))
 have hnext : (N + 1) ^ k ≤ L :=
   (lev_interval_covers_next_power N k s (by omega) (by omega)
     (by dsimp only [N]; omega) hs).trans hL
 have haS := hI a (by simp)
 have haBound := (Finset.mem_Icc.mp
   (indexed_sumset_bound Finset.univ A (fun _ => 2 * m) (fun j _ => hbound j) haS)).2
 have ha : a ≤ 256 * N ^ (k + 1) := by
   have ha' : a ≤ 128 * (2 * m) := by simpa using haBound
   have hsN : s ≤ N := Nat.div_le_self N (512 * k)
   calc
     a ≤ 128 * (2 * m) := ha'
     _ = 256 * (s * N ^ k) := by dsimp only [m]; ring
     _ ≤ 256 * (N * N ^ k) := Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right (N ^ k) hsN)
     _ = 256 * N ^ (k + 1) := by rw [pow_succ]; ring
 exact ⟨k, a, L, hkY, hk2Y, hk20, by dsimp only [N] at *; omega, hrep, hnext, ha⟩
end E

namespace E
theorem good_degrees_threshold_upper
   (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧
     leastPowerThreshold k ≤ 256 * (fourierN k) ^ (k + 1) := by
 obtain ⟨K, hK⟩ := good_degrees_represented_interval hinput
 refine ⟨K, ?_⟩
 intro Y hY
 obtain ⟨k, a, L, hkY, hk2Y, hk20, hkN, hI, hL, ha⟩ := hK Y hY
 have hthreshold := threshold_of_representedInterval (by omega : 0 < k) hI hL hkN
 have hleast := (leastPowerThreshold_spec k (by omega)).2 hthreshold
 exact ⟨k, hkY, hk2Y, hk20, hleast.trans ha⟩
end E

namespace E
theorem log_threshold_envelope_le (k : ℕ) (hk : 0 < k) :
   Real.log ((256 * (fourierN k) ^ (k + 1) : ℕ) : ℝ) ≤
     512 * (k : ℝ) * logScale k ^ 8 := by
 have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
 have hA : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk)
 have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
 have hA0 : 0 ≤ logScale k ^ 8 := by positivity
 have hN : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
 rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
   Real.log_mul (by norm_num) (by positivity), Real.log_pow]
 have hlog := log_fourierN_le k
 have hterm := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
 have h256 : Real.log (256 : ℝ) ≤ 255 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256)
   norm_num at h ⊢
   exact h
 have ha := mul_le_mul_of_nonneg_left hA hk0
 have hb := mul_le_mul_of_nonneg_right hk1 hA0
 push_cast at hterm ⊢
 nlinarith
theorem logScale_mono {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) : logScale j ≤ logScale k := by
 unfold logScale
 have hlog := Real.log_le_log
   (by positivity : (0 : ℝ) < ((2 * j : ℕ) : ℝ))
   (by exact_mod_cast (show 2 * j ≤ 2 * k by omega) : ((2 * j : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ))
 linarith
theorem log_threshold_envelope_le_at_larger {j k : ℕ} (hk : 0 < k) (hkj : k ≤ j) :
   Real.log ((256 * (fourierN k) ^ (k + 1) : ℕ) : ℝ) ≤
     512 * (j : ℝ) * logScale j ^ 8 := by
 apply (log_threshold_envelope_le k hk).trans
 have hlog := logScale_mono hk hkj
 have hp : logScale k ^ 8 ≤ logScale j ^ 8 :=
   pow_le_pow_left₀ (by have := logScale_ge_one k hk; linarith) hlog 8
 apply mul_le_mul _ hp (by positivity) (by positivity)
 have h : (k : ℝ) ≤ j := by exact_mod_cast hkj
 linarith
end E

namespace E
theorem many_shifted_primes_half_lower (t : ℕ)
   (hmany : 32768 * logScale (2 * (t + 1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ)) :
   4 ≤ (shiftedPrimes t).card ∧
     8192 * logScale (2 * (t + 1)) ^ 8 ≤ (((shiftedPrimes t).card / 2 : ℕ) : ℝ) := by
 have hK : 1 ≤ logScale (2 * (t + 1)) ^ 8 :=
   one_le_pow₀ (logScale_ge_one _ (by omega))
 have hr : ((shiftedPrimes t).card : ℝ) ≤
     2 * (((shiftedPrimes t).card / 2 : ℕ) : ℝ) + 1 := by
   have hm := Nat.mod_lt (shiftedPrimes t).card (show 0 < 2 by omega)
   have he := Nat.mod_add_div (shiftedPrimes t).card 2
   exact_mod_cast (show (shiftedPrimes t).card ≤ 2 * ((shiftedPrimes t).card / 2) + 1 by omega)
 constructor
 · have hc : (4 : ℝ) ≤ (shiftedPrimes t).card := by nlinarith
   exact_mod_cast hc
 · nlinarith
theorem upper_envelope_lt_threshold_of_many_primes (t k : ℕ) (ht : 2 ≤ t)
   (hk : t + 1 ≤ k) (hk2 : k ≤ 2 * (t + 1))
   (hmany : 32768 * logScale (2 * (t + 1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ)) :
   256 * (fourierN k) ^ (k + 1) < leastPowerThreshold (t + 1) := by
 obtain ⟨hc, hr⟩ := many_shifted_primes_half_lower t hmany
 have hlogLower := shifted_prime_log_threshold_lower t ht hc
 have hlogUpper := log_threshold_envelope_le_at_larger (by omega : 0 < k) hk2
 let Q := logScale (2 * (t + 1)) ^ 8
 let r := (((shiftedPrimes t).card / 2 : ℕ) : ℝ)
 have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
 have htR : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
 have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
 have hr0 : 0 ≤ r := Nat.cast_nonneg _
 have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
   have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
   norm_num at h ⊢
   exact h
 have hprod := mul_le_mul_of_nonneg_right hr ht0
 have hlogprod := mul_le_mul_of_nonneg_left hl2 (mul_nonneg hr0 ht0)
 have htQ := mul_le_mul_of_nonneg_right htR hQ
 have hcompare : 512 * ((2 * (t + 1) : ℕ) : ℝ) * Q ≤ r * (t : ℝ) * Real.log 2 := by
   change 8192 * Q * (t : ℝ) ≤ r * (t : ℝ) at hprod
   push_cast
   nlinarith only [hprod, hlogprod, htQ, hQ]
 have hlog : Real.log ((256 * (fourierN k) ^ (k + 1) : ℕ) : ℝ) <
     Real.log (leastPowerThreshold (t + 1) : ℝ) :=
   hlogUpper.trans_lt (hcompare.trans_lt hlogLower)
 have hupper0 : (0 : ℝ) < ((256 * (fourierN k) ^ (k + 1) : ℕ) : ℝ) := by
   have hp := fourierN_pos k
   positivity
 have hlower0 : (0 : ℝ) < (leastPowerThreshold (t + 1) : ℝ) := by
   have h := two_pow_prime_count_lt_threshold (shiftedPrimes t) t ht
     (fun _p hp => (Finset.mem_filter.mp hp).2.1)
     (fun _p hp => (Finset.mem_filter.mp hp).2.2) hc
   have hp : 0 < leastPowerThreshold (t + 1) := (by positivity : 0 < 2 ^ (((shiftedPrimes t).card / 2) * t)).trans h
   exact_mod_cast hp
 exact_mod_cast (Real.log_lt_log_iff hupper0 hlower0).mp hlog
end E

namespace E
theorem intended_of_cosine_and_shifted_prime_abundance
   (hcosine : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
     AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
     (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
       (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
     a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
   (hprimes : ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ 2 ≤ t ∧
     32768 * logScale (2 * (t + 1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ)) :
   IntendedStatement := by
 obtain ⟨K, hK⟩ := good_degrees_threshold_upper hcosine
 apply intended_of_late_powerThreshold_inversions
 intro B
 obtain ⟨t, hBt, ht, hmany⟩ := hprimes (max B K)
 obtain ⟨k, htk, hk2, _, hupper⟩ := hK (t + 1) (by omega)
 have hlt := upper_envelope_lt_threshold_of_many_primes t k ht htk hk2 hmany
 exact ⟨t + 1, k, by omega, htk, hupper.trans_lt hlt⟩
end E

namespace E
open Filter
open scoped Topology
theorem eventually_power_lt_exp_div_log (c D : ℝ) (n : ℕ) (hc : 0 < c) (hD : 0 < D) :
   ∀ᶠ x : ℝ in atTop, D * x ^ n < Real.exp (c * x / Real.log x) := by
 let C := max (Real.log D) 0 + (n : ℝ) + 1
 have hC : 0 < C := by dsimp only [C]; positivity
 have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)).const_mul C
 simp only [one_mul, add_zero, mul_zero] at ht
 have he := ht.eventually (gt_mem_nhds hc)
 filter_upwards [he, eventually_gt_atTop (Real.exp 1)] with x hx hxl
 have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
 have hx0 : 0 < x := hexp.trans hxl
 have hlog1 : 1 < Real.log x := by
   have hh := Real.log_lt_log hexp hxl
   simpa only [Real.log_exp] using hh
 have hlog0 : 0 < Real.log x := by linarith
 have hbound : C * Real.log x ^ 2 < c * x := by
   have hh : C * Real.log x ^ 2 / x < c := by
     convert hx using 1
     ring
   exact (div_lt_iff₀ hx0).mp hh
 have hDlog : Real.log D ≤ max (Real.log D) 0 := le_max_left _ _
 have hmax0 : 0 ≤ max (Real.log D) 0 := le_max_right _ _
 have hscaled : (Real.log D + (n : ℝ) * Real.log x) * Real.log x < c * x := by
   have hmul := mul_le_mul_of_nonneg_right hDlog hlog0.le
   have hstep := mul_nonneg hmax0 (show 0 ≤ Real.log x ^ 2 - Real.log x by nlinarith)
   dsimp only [C] at hbound
   nlinarith
 apply (Real.log_lt_iff_lt_exp (mul_pos hD (pow_pos hx0 n))).mp
 rw [Real.log_mul hD.ne' (pow_ne_zero n hx0.ne'), Real.log_pow]
 exact (lt_div_iff₀ hlog0).mpr hscaled
theorem doubled_logScale_le (t : ℕ) (ht : 8 ≤ t) :
   logScale (2 * (t + 1)) ≤ 4 * Real.log (t : ℝ) := by
 have htR : (8 : ℝ) ≤ t := by exact_mod_cast ht
 have ht0 : (0 : ℝ) < t := by linarith
 have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
   have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
   norm_num at hh ⊢
   exact hh
 have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
   rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
   norm_num
 have hlogt := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ t by linarith)
 have hlog1 : 1 ≤ Real.log (t : ℝ) := by linarith
 have hpoly : (4 : ℝ) * ((t : ℝ) + 1) ≤ (t : ℝ) ^ 2 := by
   nlinarith [mul_nonneg ht0.le (show 0 ≤ (t : ℝ) - 8 by linarith)]
 have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 4 * ((t : ℝ) + 1)) hpoly
 rw [Real.log_pow] at hlog
 unfold logScale
 push_cast
 rw [show (2 : ℝ) * (2 * ((t : ℝ) + 1)) = 4 * ((t : ℝ) + 1) by ring]
 norm_num at hlog
 linarith
theorem eventually_shifted_prime_requirement (c : ℝ) (hc : 0 < c) :
   ∀ᶠ t : ℕ in atTop,
     32768 * logScale (2 * (t + 1)) ^ 8 <
       Real.exp (c * Real.log (t : ℝ) / Real.log (Real.log (t : ℝ))) := by
 have htlog : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
   Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have he := htlog.eventually (eventually_power_lt_exp_div_log c (32768 * 4 ^ 8) 8 hc (by positivity))
 filter_upwards [he, eventually_ge_atTop 8] with t hbound ht
 have hs := doubled_logScale_le t ht
 have hs0 : 0 ≤ logScale (2 * (t + 1)) := by
   have hh := logScale_ge_one (2 * (t + 1)) (by omega)
   linarith
 have hp := pow_le_pow_left₀ hs0 hs 8
 calc
   32768 * logScale (2 * (t + 1)) ^ 8 ≤ 32768 * (4 * Real.log (t : ℝ)) ^ 8 :=
     mul_le_mul_of_nonneg_left hp (by norm_num)
   _ = (32768 * 4 ^ 8) * Real.log (t : ℝ) ^ 8 := by ring
   _ < _ := hbound
theorem shifted_prime_abundance_of_fan_input (c : ℝ) (hc : 0 < c)
   (hfan : ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
     Real.exp (c * Real.log (t : ℝ) / Real.log (Real.log (t : ℝ))) < ((shiftedPrimes t).card : ℝ)) :
   ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ 2 ≤ t ∧
     32768 * logScale (2 * (t + 1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ) := by
 obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_shifted_prime_requirement c hc)
 intro B
 obtain ⟨t, ht, hcard⟩ := hfan (max B (max 8 N))
 exact ⟨t, by omega, by omega, ((hN t (by omega)).trans hcard).le⟩
end E

namespace E
def BelovKonyaginInput : Prop :=
 ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
   AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
   (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
     (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
   a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5
def FanPollackInput : Prop :=
 ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
   Real.exp (((421 / 625 : ℝ) * Real.log 2) * Real.log (t : ℝ) /
     Real.log (Real.log (t : ℝ))) < ((shiftedPrimes t).card : ℝ)
theorem intended_of_published_analytic_inputs
   (hcosine : BelovKonyaginInput) (hfan : FanPollackInput) : IntendedStatement := by
 apply intended_of_cosine_and_shifted_prime_abundance hcosine
 apply shifted_prime_abundance_of_fan_input ((421 / 625 : ℝ) * Real.log 2)
 · exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
 · exact hfan
end E

namespace E
theorem belov_profile_cosine_of_global_sine (q : ℕ)
   (hglobal : ∀ x : ℝ, 0 ≤ x → 0 ≤ belovSineTotal q x) (m : ℕ) :
   ∀ θ : ℝ, 0 ≤ 2 * belovProfileMajorant q m + ∑ i ∈ Finset.range m,
     (countingProfileWeight (belovCountingProfile q) m i : ℝ) *
       Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
 apply cosine_nonneg_of_half_period
 intro θ hθ hπ
 have hs : 0 ≤ ∑' a : BelovFamilyIndex q,
     Real.sin (((m : ℝ) / belovDenominator q a) * θ) := by
   have heq : (∑' a : BelovFamilyIndex q,
       Real.sin (((m : ℝ) / belovDenominator q a) * θ)) =
       belovSineTotal q ((m : ℝ) * θ / Real.pi) := by
     simp_rw [belov_scaled_sine_identity]
     exact tsum_belovSineFamily q ((m : ℝ) * θ / Real.pi)
   rw [heq]
   apply hglobal
   exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) hθ) Real.pi_pos.le
 exact profile_cosine_nonneg_of_sine_nonneg q m θ hθ hπ hs
theorem belov_input_of_concrete_sine_profile (q : ℕ)
   (hglobal : ∀ x : ℝ, 0 ≤ x → 0 ≤ belovSineTotal q x)
   (hbudget : ∀ N : ℕ, 0 < N →
     belovProfileMajorant q N ≤ (2 : ℝ) ^ 29 * (1 + Real.log (N : ℝ)) ^ 5) :
   BelovKonyaginInput := by
 intro N hN
 obtain ⟨w, a, hw, hmass, hpos, ha⟩ := exact_mass_from_counting_profile N hN
   (belovCountingProfile q) (belovCountingProfile_monotone q)
   (fun _ hx => belovCountingProfile_zero_below_one q hx) (belovCountingProfile_one_pos q)
   (fun m => 2 * belovProfileMajorant q m) (2 * belovProfileMajorant q N)
   (fun m _ => belov_profile_cosine_of_global_sine q hglobal m)
   (fun m hm => mul_le_mul_of_nonneg_left (belovProfileMajorant_monotone q hm) (by norm_num))
 refine ⟨w, a, hw, hmass, hpos, ?_⟩
 have hc := belovCountingProfile_le_majorant q N
 have hb := hbudget N hN
 have hL : 0 ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
   have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
   positivity
 norm_num at hb ⊢
 nlinarith
theorem intended_of_concrete_sine_profile_and_fan (q : ℕ)
   (hglobal : ∀ x : ℝ, 0 ≤ x → 0 ≤ belovSineTotal q x)
   (hbudget : ∀ N : ℕ, 0 < N →
     belovProfileMajorant q N ≤ (2 : ℝ) ^ 29 * (1 + Real.log (N : ℝ)) ^ 5)
   (hfan : FanPollackInput) : IntendedStatement :=
 intended_of_published_analytic_inputs
   (belov_input_of_concrete_sine_profile q hglobal hbudget) hfan
end E

namespace E
def belovProfileCut (N : ℕ) : ℕ := Nat.log 2 N + 2
theorem belovProfileCut_ge_three (N : ℕ) (hN : 2 ≤ N) : 3 ≤ belovProfileCut N := by
 have h : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
 unfold belovProfileCut
 omega
theorem belovProfileCut_power_bound (N : ℕ) :
   (N : ℝ) / 2 ^ belovProfileCut N ≤ 1 / 2 := by
 have h : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
 have hR : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast h.le
 apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ belovProfileCut N)).mpr
 unfold belovProfileCut
 calc
   _ ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := hR
   _ = (1 / 2 : ℝ) * 2 ^ (Nat.log 2 N + 2) := by rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega, pow_succ]; ring
theorem belovProfileCut_log_bound (N : ℕ) (hN : 0 < N) :
   (belovProfileCut N : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
 have hpow := Nat.pow_log_le_self 2 hN.ne'
 have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
 have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 N) hpowR
 rw [Real.log_pow] at h
 have hh := mul_le_mul_of_nonneg_left log_two_profile_bounds.1
   (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ Nat.log 2 N)
 unfold belovProfileCut
 push_cast
 linarith
theorem belovProfile_cut_bound (q N : ℕ) (hq : 256 ≤ q) (hN : 2 ≤ N) :
   belovProfileMajorant q N ≤ 64 * (q : ℝ) ^ 2 * (belovProfileCut N : ℝ) ^ 5 := by
 let r := belovProfileCut N
 have hr : 3 ≤ r := belovProfileCut_ge_three N hN
 have hb := belovProfile_split_bound q N r hq hr
 have hc : (N : ℝ) / 2 ^ r ≤ 1 / 2 := belovProfileCut_power_bound N
 have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
 have hr5 : (1 : ℝ) ≤ (r : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
 have hp : (1 : ℝ) ≤ (q : ℝ) ^ 2 * (r : ℝ) ^ 5 := by
   nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sub_nonneg.mpr hr5)]
 have ht : ((5 / 3 : ℝ) * (q : ℝ) ^ 2 * (N : ℝ) / 2 ^ r) * (36 * (r : ℝ) ^ 5) ≤
     30 * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 := by
   have hh := mul_le_mul_of_nonneg_left hc
     (show 0 ≤ (60 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 by positivity)
   calc
     _ = (60 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 * ((N : ℝ) / 2 ^ r) := by ring
     _ ≤ (60 : ℝ) * (q : ℝ) ^ 2 * (r : ℝ) ^ 5 * (1 / 2) := hh
     _ = _ := by ring
 change belovProfileMajorant q N ≤ 64 * (q : ℝ) ^ 2 * (r : ℝ) ^ 5
 nlinarith
theorem belovProfileMajorant_log_bound (q N : ℕ) (hq : 256 ≤ q) (hN : 0 < N) :
   belovProfileMajorant q N ≤ 2048 * (q : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 5 := by
 by_cases hN1 : N = 1
 · subst N
   have hb := belovProfile_linear_bound q 1 hq
   have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
   norm_num at hb ⊢
   nlinarith
 · have hN2 : 2 ≤ N := by omega
   have hb := belovProfile_cut_bound q N hq hN2
   have hc := pow_le_pow_left₀ (Nat.cast_nonneg (belovProfileCut N)) (belovProfileCut_log_bound N hN) 5
   have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 64 * (q : ℝ) ^ 2 by positivity)
   calc
     _ ≤ 64 * (q : ℝ) ^ 2 * (belovProfileCut N : ℝ) ^ 5 := hb
     _ ≤ 64 * (q : ℝ) ^ 2 * (2 * (1 + Real.log (N : ℝ))) ^ 5 := hm
     _ = _ := by ring
theorem belovProfile_budget_512 (N : ℕ) (hN : 0 < N) :
   belovProfileMajorant 512 N ≤ (2 : ℝ) ^ 29 * (1 + Real.log (N : ℝ)) ^ 5 := by
 have h := belovProfileMajorant_log_bound 512 N (by decide) hN
 norm_num at h ⊢
 exact h
theorem belov_input_of_global_sine_512
   (hglobal : ∀ x : ℝ, 0 ≤ x → 0 ≤ belovSineTotal 512 x) : BelovKonyaginInput :=
 belov_input_of_concrete_sine_profile 512 hglobal belovProfile_budget_512
theorem intended_of_global_sine_512_and_fan
   (hglobal : ∀ x : ℝ, 0 ≤ x → 0 ≤ belovSineTotal 512 x)
   (hfan : FanPollackInput) : IntendedStatement :=
 intended_of_published_analytic_inputs (belov_input_of_global_sine_512 hglobal) hfan
end E

namespace E
noncomputable def primePhaseDistance (y : ℝ) (p : ℕ) : ℝ :=
 |y - (p : ℝ) * (round (y / p) : ℤ)|
noncomputable def primePhaseBin (y : ℝ) (p : ℕ) : ℕ := ⌊primePhaseDistance y p⌋₊
theorem primePhaseDistance_nonneg (y : ℝ) (p : ℕ) : 0 ≤ primePhaseDistance y p := abs_nonneg _
theorem primePhaseDistance_eq (y : ℝ) (p : ℕ) (hp : 0 < p) :
   primePhaseDistance y p = (p : ℝ) * |y / p - (round (y / p) : ℤ)| := by
 have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
 calc
   primePhaseDistance y p = |(p : ℝ) * (y / p - (round (y / p) : ℤ))| := by
     unfold primePhaseDistance
     congr 1
     field_simp
   _ = _ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
theorem primePhaseDistance_le_half (y : ℝ) (p : ℕ) (hp : 0 < p) :
   primePhaseDistance y p ≤ (p : ℝ) / 2 := by
 rw [primePhaseDistance_eq y p hp]
 have h := mul_le_mul_of_nonneg_left (abs_sub_round (y / p)) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
 nlinarith
theorem primePhaseBin_le_distance (y : ℝ) (p : ℕ) :
   (primePhaseBin y p : ℝ) ≤ primePhaseDistance y p := Nat.floor_le (primePhaseDistance_nonneg y p)
theorem primePhaseBin_dvd_alt (y : ℝ) (p : ℕ) :
   (p : ℤ) ∣ ⌊y⌋ - (primePhaseBin y p : ℤ) ∨
     (p : ℤ) ∣ ⌊-y⌋ - (primePhaseBin y p : ℤ) := by
 let k : ℤ := round (y / p)
 have hbin : (primePhaseBin y p : ℤ) = ⌊|y - (p : ℝ) * (k : ℝ)|⌋ :=
   Int.natCast_floor_eq_floor (primePhaseDistance_nonneg y p)
 by_cases hsign : 0 ≤ y - (p : ℝ) * (k : ℝ)
 · left
   rw [abs_of_nonneg hsign] at hbin
   have heq : y - (p : ℝ) * (k : ℝ) = y - ((p : ℤ) * k : ℤ) := by push_cast; rfl
   rw [heq, Int.floor_sub_intCast] at hbin
   exact ⟨k, by omega⟩
 · right
   rw [abs_of_nonpos (le_of_not_ge hsign)] at hbin
   have heq : -(y - (p : ℝ) * (k : ℝ)) = -y + ((p : ℤ) * k : ℤ) := by push_cast; ring
   rw [heq, Int.floor_add_intCast] at hbin
   refine ⟨-k, ?_⟩
   calc
     ⌊-y⌋ - (primePhaseBin y p : ℤ) = -((p : ℤ) * k) := by omega
     _ = _ := by ring
end E

namespace E
theorem abs_sine_round_shift (x : ℝ) :
   |Real.sin (Real.pi * (x - (round x : ℤ)))| = |Real.sin (Real.pi * x)| := by
 have heq : Real.pi * (x - (round x : ℤ)) =
     Real.pi * x - (round x : ℝ) * Real.pi := by ring
 rw [heq, Real.sin_sub_int_mul_pi, abs_mul]
 simp
theorem two_distance_le_abs_sine (x : ℝ) :
   2 * |x - (round x : ℤ)| ≤ |Real.sin (Real.pi * x)| := by
 have hd := abs_sub_round x
 have hp : |Real.pi * (x - (round x : ℤ))| ≤ Real.pi / 2 := by
   rw [abs_mul, abs_of_pos Real.pi_pos]
   nlinarith [Real.pi_pos]
 have hs := Real.mul_abs_le_abs_sin hp
 rw [abs_sine_round_shift] at hs
 calc
   2 * |x - (round x : ℤ)| =
       2 / Real.pi * |Real.pi * (x - (round x : ℤ))| := by
     rw [abs_mul, abs_of_pos Real.pi_pos]
     field_simp
   _ ≤ _ := hs
theorem scaledSineBlock_abs_le_phaseDistance (p v : ℕ) (hp : 0 < p) (t : ℝ)
   (hd : 0 < primePhaseDistance (t / 2) p) :
   |scaledSineBlock p v t| ≤ (p : ℝ) / (2 * primePhaseDistance (t / 2) p) := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hs := two_distance_le_abs_sine ((t / 2) / p)
 have heq : Real.pi * ((t / 2) / p) = Real.pi * t / (2 * (p : ℝ)) := by ring
 rw [heq] at hs
 have hdist := primePhaseDistance_eq (t / 2) p hp
 have hpos : 0 < |Real.sin (Real.pi * t / (2 * (p : ℝ)))| := by nlinarith
 have hbound := oddSineSum_abs_le_inv_sin (p * v) (Real.pi * t / (2 * (p : ℝ)))
   (abs_pos.mp hpos)
 change |scaledSineBlock p v t| ≤ _ at hbound
 have hden : 2 * primePhaseDistance (t / 2) p ≤
     (p : ℝ) * |Real.sin (Real.pi * t / (2 * (p : ℝ)))| := by nlinarith
 have hfrac : 1 / |Real.sin (Real.pi * t / (2 * (p : ℝ)))| ≤
     (p : ℝ) / (2 * primePhaseDistance (t / 2) p) := by
   apply (div_le_div_iff₀ hpos (by positivity)).mpr
   simpa using hden
 exact hbound.trans hfrac
theorem scaledSineBlock_abs_le_phaseBin (p v : ℕ) (hp : 0 < p) (t : ℝ)
   (hj : 0 < primePhaseBin (t / 2) p) :
   |scaledSineBlock p v t| ≤ (p : ℝ) / (2 * (primePhaseBin (t / 2) p : ℝ)) := by
 have hjR : (0 : ℝ) < primePhaseBin (t / 2) p := by exact_mod_cast hj
 have hjd := primePhaseBin_le_distance (t / 2) p
 have hd : 0 < primePhaseDistance (t / 2) p := hjR.trans_le hjd
 apply (scaledSineBlock_abs_le_phaseDistance p v hp t hd).trans
 apply div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by positivity)
 linarith
end E

namespace E
theorem phase_floor_bounds (y : ℝ) (j : ℕ) (hy : 2 < y) (hj : (j : ℝ) < y / 2) :
   (⌊y⌋ - (j : ℤ) ≠ 0) ∧ (⌊-y⌋ - (j : ℤ) ≠ 0) ∧
     |((⌊y⌋ - (j : ℤ) : ℤ) : ℝ)| ≤ 2 * y ∧
     |((⌊-y⌋ - (j : ℤ) : ℤ) : ℝ)| ≤ 2 * y := by
 have hyl := Int.lt_floor_add_one y
 have hyu := Int.floor_le y
 have hnl := Int.lt_floor_add_one (-y)
 have hnu := Int.floor_le (-y)
 have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
 have ha : 0 < (⌊y⌋ : ℝ) - j := by linarith
 have hb : (⌊-y⌋ : ℝ) - j < 0 := by linarith
 refine ⟨?_, ?_, ?_, ?_⟩
 · have h : (0 : ℤ) < ⌊y⌋ - (j : ℤ) := by exact_mod_cast ha
   exact ne_of_gt h
 · have h : ⌊-y⌋ - (j : ℤ) < (0 : ℤ) := by exact_mod_cast hb
   exact ne_of_lt h
 · push_cast
   rw [abs_of_pos ha]
   linarith
 · push_cast
   rw [abs_of_neg hb]
   linarith
theorem sum_prime_logs_of_phaseBin (P : Finset ℕ) (y : ℝ) (j : ℕ)
   (hy : 1 / 2 < y) (hprime : ∀ p ∈ P, p.Prime)
   (hpy : ∀ p ∈ P, (p : ℝ) < y)
   (hbin : ∀ p ∈ P, primePhaseBin y p = j) :
   (∑ p ∈ P, Real.log (p : ℝ)) ≤ 2 * Real.log (2 * y) := by
 classical
 by_cases hne : P.Nonempty
 · obtain ⟨p, hp⟩ := hne
   have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
   have hy2 : 2 < y := hp2.trans_lt (hpy p hp)
   have hj : (j : ℝ) < y / 2 := by
     have h := (primePhaseBin_le_distance y p).trans (primePhaseDistance_le_half y p (hprime p hp).pos)
     rw [hbin p hp] at h
     linarith [hpy p hp]
   obtain ⟨ha, hb, hA, hB⟩ := phase_floor_bounds y j hy2 hj
   let A : ℤ := ⌊y⌋ - (j : ℤ)
   let B : ℤ := ⌊-y⌋ - (j : ℤ)
   have hprodne : A * B ≠ 0 := mul_ne_zero ha hb
   have hN : 0 < (A * B).natAbs := Int.natAbs_pos.mpr hprodne
   have hdiv : ∀ r ∈ P, r ∣ (A * B).natAbs := by
     intro r hr
     apply Int.natCast_dvd.mp
     have hd := primePhaseBin_dvd_alt y r
     rw [hbin r hr] at hd
     exact hd.elim (fun h => dvd_mul_of_dvd_left h B) (fun h => dvd_mul_of_dvd_right h A)
   have hprod : ∏ r ∈ P, r ∣ (A * B).natAbs :=
     Finset.prod_primes_dvd _ (fun r hr => (hprime r hr).prime) hdiv
   have hle : ∏ r ∈ P, r ≤ (A * B).natAbs := Nat.le_of_dvd hN hprod
   have hpos : (0 : ℝ) < (∏ r ∈ P, r : ℕ) := by
     exact_mod_cast Finset.prod_pos (fun r hr => (hprime r hr).pos)
   have hbound : ((A * B).natAbs : ℝ) ≤ (2 * y) ^ 2 := by
     rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
     have hm := mul_le_mul hA hB (abs_nonneg (B : ℝ)) (by linarith : 0 ≤ 2 * y)
     simpa only [pow_two] using hm
   calc
     (∑ r ∈ P, Real.log (r : ℝ)) = Real.log ((∏ r ∈ P, r : ℕ) : ℝ) := by
       rw [Nat.cast_prod, Real.log_prod (fun r hr => by exact_mod_cast (hprime r hr).ne_zero)]
     _ ≤ Real.log ((A * B).natAbs : ℝ) := Real.log_le_log hpos (by exact_mod_cast hle)
     _ ≤ Real.log ((2 * y) ^ 2) := Real.log_le_log (by exact_mod_cast hN) hbound
     _ = 2 * Real.log (2 * y) := by rw [Real.log_pow]; norm_num
 · have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
   rw [he]
   simp only [Finset.sum_empty]
   have hlog : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
   linarith
end E

namespace E
theorem prime_log_ratio (p A : ℕ) (hp : 2 ≤ p) (hpA : p ≤ A) :
   (p : ℝ) * Real.log (A : ℝ) ≤ 2 * (A : ℝ) * Real.log (p : ℝ) := by
 have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
 have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
 have hpa : (p : ℝ) ≤ A := by exact_mod_cast hpA
 have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
   have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ p by exact_mod_cast hp)
   linarith [log_two_profile_bounds.1]
 have h := Real.log_le_sub_one_of_pos (div_pos hA0 hp0)
 rw [Real.log_div hA0.ne' hp0.ne'] at h
 have hm := mul_le_mul_of_nonneg_right h hp0.le
 have heq : ((A : ℝ) / p - 1) * p = (A : ℝ) - p := by field_simp
 rw [heq] at hm
 have hcross := mul_nonneg (sub_nonneg.mpr hpa)
   (show 0 ≤ 2 * Real.log (p : ℝ) - 1 by linarith)
 have hpLog : 0 ≤ (p : ℝ) * Real.log (p : ℝ) := mul_nonneg hp0.le (by linarith)
 nlinarith
theorem sum_prime_log_ratio (P : Finset ℕ) (A : ℕ)
   (hprime : ∀ p ∈ P, p.Prime) (hbound : ∀ p ∈ P, p ≤ A) :
   (∑ p ∈ P, (p : ℝ)) * Real.log (A : ℝ) ≤
     2 * (A : ℝ) * (∑ p ∈ P, Real.log (p : ℝ)) := by
 have h := Finset.sum_le_sum (fun p hp => prime_log_ratio p A (hprime p hp).two_le (hbound p hp))
 simpa only [Finset.sum_mul, Finset.mul_sum] using h
theorem sum_prime_weights_of_phaseBin (P : Finset ℕ) (A : ℕ) (y : ℝ) (j : ℕ)
   (hA : 2 ≤ A) (hy : 1 / 2 < y) (hprime : ∀ p ∈ P, p.Prime)
   (hbound : ∀ p ∈ P, p ≤ A) (hpy : ∀ p ∈ P, (p : ℝ) < y)
   (hbin : ∀ p ∈ P, primePhaseBin y p = j) :
   (∑ p ∈ P, (p : ℝ)) ≤ 4 * (A : ℝ) * Real.log (2 * y) / Real.log (A : ℝ) := by
 have hr := sum_prime_log_ratio P A hprime hbound
 have hb := mul_le_mul_of_nonneg_left (sum_prime_logs_of_phaseBin P y j hy hprime hpy hbin)
   (show 0 ≤ 2 * (A : ℝ) by positivity)
 have hlog : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
 apply (le_div_iff₀ hlog).mpr
 nlinarith
end E

namespace E
theorem sum_abs_sine_zero_bin (P : Finset ℕ) (A v : ℕ) (t : ℝ)
   (hA : 2 ≤ A) (ht : 1 < t) (hprime : ∀ p ∈ P, p.Prime)
   (hbound : ∀ p ∈ P, p ≤ A) (hsmall : ∀ p ∈ P, (p : ℝ) < t / 2)
   (hbin : ∀ p ∈ P, primePhaseBin (t / 2) p = 0) :
   (∑ p ∈ P, |scaledSineBlock p v t|) ≤
     (4 * (A : ℝ) * Real.log t / Real.log (A : ℝ)) * v := by
 have hp := sum_prime_weights_of_phaseBin P A (t / 2) 0 hA (by linarith)
   hprime hbound hsmall hbin
 rw [show 2 * (t / 2) = t by ring] at hp
 have hs : (∑ p ∈ P, |scaledSineBlock p v t|) ≤ (∑ p ∈ P, (p : ℝ)) * v := by
   calc
     _ ≤ ∑ p ∈ P, ((p * v : ℕ) : ℝ) := Finset.sum_le_sum (fun p _ => scaledSineBlock_abs_le p v t)
     _ = _ := by push_cast; rw [Finset.sum_mul]
 exact hs.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg v))
theorem sum_abs_sine_positive_bin (P : Finset ℕ) (A v j : ℕ) (t : ℝ)
   (hA : 2 ≤ A) (hj : 0 < j) (ht : 1 < t) (hprime : ∀ p ∈ P, p.Prime)
   (hbound : ∀ p ∈ P, p ≤ A) (hsmall : ∀ p ∈ P, (p : ℝ) < t / 2)
   (hbin : ∀ p ∈ P, primePhaseBin (t / 2) p = j) :
   (∑ p ∈ P, |scaledSineBlock p v t|) ≤
     (4 * (A : ℝ) * Real.log t / Real.log (A : ℝ)) / (2 * (j : ℝ)) := by
 have hp := sum_prime_weights_of_phaseBin P A (t / 2) j hA (by linarith)
   hprime hbound hsmall hbin
 rw [show 2 * (t / 2) = t by ring] at hp
 have hs : (∑ p ∈ P, |scaledSineBlock p v t|) ≤ (∑ p ∈ P, (p : ℝ)) / (2 * (j : ℝ)) := by
   calc
     _ ≤ ∑ p ∈ P, (p : ℝ) / (2 * (j : ℝ)) := by
       apply Finset.sum_le_sum
       intro p hP
       have hb := scaledSineBlock_abs_le_phaseBin p v (hprime p hP).pos t (by rw [hbin p hP]; exact hj)
       simpa only [hbin p hP] using hb
     _ = _ := by rw [Finset.sum_div]
 exact hs.trans (div_le_div_of_nonneg_right hp (by positivity))
end E

namespace E
theorem sum_abs_prime_sine_harmonic (P : Finset ℕ) (A v : ℕ) (t : ℝ)
   (hA : 2 ≤ A) (ht : 1 < t) (hprime : ∀ p ∈ P, p.Prime)
   (hbound : ∀ p ∈ P, p ≤ A) (hsmall : ∀ p ∈ P, (p : ℝ) < t / 2) :
   (∑ p ∈ P, |scaledSineBlock p v t|) ≤
     (4 * (A : ℝ) * Real.log t / Real.log (A : ℝ)) *
       ((v : ℝ) + (harmonic A : ℝ) / 2) := by
 classical
 let P0 := P.filter (fun p => primePhaseBin (t / 2) p = 0)
 let P1 := P.filter (fun p => primePhaseBin (t / 2) p ≠ 0)
 let K : ℝ := 4 * (A : ℝ) * Real.log t / Real.log (A : ℝ)
 have hzero : (∑ p ∈ P0, |scaledSineBlock p v t|) ≤ K * v := by
   apply sum_abs_sine_zero_bin P0 A v t hA ht
   · intro p hp; exact hprime p (Finset.mem_filter.mp hp).1
   · intro p hp; exact hbound p (Finset.mem_filter.mp hp).1
   · intro p hp; exact hsmall p (Finset.mem_filter.mp hp).1
   · intro p hp; exact (Finset.mem_filter.mp hp).2
 have hmap : ∀ p ∈ P1, primePhaseBin (t / 2) p ∈ Finset.Icc 1 A := by
   intro p hp
   obtain ⟨hpP, hpn⟩ := Finset.mem_filter.mp hp
   have hb := (primePhaseBin_le_distance (t / 2) p).trans
     (primePhaseDistance_le_half (t / 2) p (hprime p hpP).pos)
   have hpa : (p : ℝ) ≤ A := by exact_mod_cast hbound p hpP
   have hlast : (primePhaseBin (t / 2) p : ℝ) ≤ A := by nlinarith
   exact Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hlast⟩
 have hf : ∀ j ∈ Finset.Icc 1 A,
     (∑ p ∈ P1.filter (fun p => primePhaseBin (t / 2) p = j), |scaledSineBlock p v t|) ≤
       K / (2 * (j : ℝ)) := by
   intro j hj
   apply sum_abs_sine_positive_bin _ A v j t hA (Finset.mem_Icc.mp hj).1 ht
   · intro p hp; exact hprime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
   · intro p hp; exact hbound p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
   · intro p hp; exact hsmall p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
   · intro p hp; exact (Finset.mem_filter.mp hp).2
 have hpos : (∑ p ∈ P1, |scaledSineBlock p v t|) ≤ K / 2 * (harmonic A : ℝ) := by
   calc
     _ = ∑ j ∈ Finset.Icc 1 A,
         ∑ p ∈ P1.filter (fun p => primePhaseBin (t / 2) p = j), |scaledSineBlock p v t| :=
       (Finset.sum_fiberwise_of_maps_to hmap _).symm
     _ ≤ ∑ j ∈ Finset.Icc 1 A, K / (2 * (j : ℝ)) := Finset.sum_le_sum hf
     _ = K / 2 * (harmonic A : ℝ) := by
       rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro j _
       simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_inv_rev]
       ring
 have hsplit : (∑ p ∈ P, |scaledSineBlock p v t|) =
     (∑ p ∈ P0, |scaledSineBlock p v t|) + (∑ p ∈ P1, |scaledSineBlock p v t|) := by
   exact (Finset.sum_filter_add_sum_filter_not P (fun p => primePhaseBin (t / 2) p = 0) _).symm
 rw [hsplit]
 change _ ≤ K * ((v : ℝ) + (harmonic A : ℝ) / 2)
 nlinarith
theorem sum_abs_prime_sine_bound (P : Finset ℕ) (A v : ℕ) (t : ℝ)
   (hA : 4 ≤ A) (ht : 1 < t) (hprime : ∀ p ∈ P, p.Prime)
   (hbound : ∀ p ∈ P, p ≤ A) (hsmall : ∀ p ∈ P, (p : ℝ) < t / 2) :
   (∑ p ∈ P, |scaledSineBlock p v t|) ≤
     4 * (A : ℝ) * (1 + (v : ℝ) / Real.log (A : ℝ)) * Real.log t := by
 have hlogA : 1 ≤ Real.log (A : ℝ) := by
   have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ A by exact_mod_cast hA)
   have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
     rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
     norm_num
   rw [heq] at hl
   linarith [log_two_profile_bounds.1]
 have hK : 0 ≤ 4 * (A : ℝ) * Real.log t / Real.log (A : ℝ) := by
   have htlog : 0 < Real.log t := Real.log_pos ht
   positivity
 have hharm : (harmonic A : ℝ) / 2 ≤ Real.log (A : ℝ) := by
   have h := harmonic_le_one_add_log A
   linarith
 have hb := sum_abs_prime_sine_harmonic P A v t (by omega) ht hprime hbound hsmall
 have hs := mul_le_mul_of_nonneg_left (add_le_add_right hharm (v : ℝ)) hK
 apply hb.trans
 calc
   _ ≤ (4 * (A : ℝ) * Real.log t / Real.log (A : ℝ)) * ((v : ℝ) + Real.log (A : ℝ)) := by
     simpa only [add_comm] using hs
   _ = _ := by
     have hn : Real.log (A : ℝ) ≠ 0 := by linarith
     field_simp
     ring
end E

namespace E
theorem belovSineLevel_lower_log (q j : ℕ) (hq : 256 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
   -(6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log (x / 2 ^ j))) ≤
     belovSineLevel q j x := by
 classical
 let t : ℝ := x / 2 ^ j
 by_cases ht : 1 < t
 · let A := q * (j + 1) ^ 2
   let P : Finset ℕ := (belovLevelPrimes q j).filter (fun p : ℕ => (p : ℝ) < t / 2)
   have hA : 4 ≤ A := by
     dsimp only [A]
     nlinarith [Nat.one_le_pow 2 (j + 1) (by omega : 1 ≤ j + 1)]
   have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
   have hv : (belovMultiplicity j : ℝ) / Real.log (A : ℝ) ≤ 1 / 2 := by
     apply (div_le_iff₀ hlogA).mpr
     have h := belovMultiplicity_twice_le_log_scale q j hq
     change 2 * (belovMultiplicity j : ℝ) ≤ Real.log (A : ℝ) at h
     linarith
   have hsum := sum_abs_prime_sine_bound P A (belovMultiplicity j) t hA ht
     (fun p hp => belovLevelPrimes_prime (Finset.mem_filter.mp hp).1)
     (fun p hp => (Finset.mem_Icc.mp (belovLevelPrimes_subset q j (Finset.mem_filter.mp hp).1)).2)
     (fun _ hp => (Finset.mem_filter.mp hp).2)
   have hlogt : 0 < Real.log t := Real.log_pos ht
   have hcap : (∑ p ∈ P, |scaledSineBlock p (belovMultiplicity j) t|) ≤
       6 * (A : ℝ) * Real.log t := by
     have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4 * (A : ℝ) * Real.log t by positivity)
     nlinarith
   have hrest : 0 ≤ ∑ p ∈ (belovLevelPrimes q j).filter (fun p : ℕ => ¬(p : ℝ) < t / 2),
       scaledSineBlock p (belovMultiplicity j) t := by
     apply Finset.sum_nonneg
     intro p hp
     obtain ⟨hp, hnot⟩ := Finset.mem_filter.mp hp
     exact scaledSineBlock_nonneg p _ (belovLevelPrimes_prime hp).pos
       (by dsimp only [t]; positivity) (by linarith)
   have hneg : -(6 * (A : ℝ) * Real.log t) ≤ ∑ p ∈ P, scaledSineBlock p (belovMultiplicity j) t := by
     calc
       _ ≤ -(∑ p ∈ P, |scaledSineBlock p (belovMultiplicity j) t|) := neg_le_neg hcap
       _ = ∑ p ∈ P, -|scaledSineBlock p (belovMultiplicity j) t| :=
         (Finset.sum_neg_distrib (fun p => |scaledSineBlock p (belovMultiplicity j) t|)).symm
       _ ≤ _ := Finset.sum_le_sum (fun p _ => neg_abs_le _)
   have hsplit := Finset.sum_filter_add_sum_filter_not (belovLevelPrimes q j)
     (fun p : ℕ => (p : ℝ) < t / 2) (fun p => scaledSineBlock p (belovMultiplicity j) t)
   have htotal : -(6 * (A : ℝ) * Real.log t) ≤ belovSineLevel q j x := by
     change -(6 * (A : ℝ) * Real.log t) ≤ ∑ p ∈ belovLevelPrimes q j, scaledSineBlock p (belovMultiplicity j) t
     dsimp only [P] at hneg
     linarith
   have heq : -(6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log t)) =
       -(6 * (A : ℝ) * Real.log t) := by
     rw [max_eq_right hlogt.le]
     dsimp only [A]
     push_cast
     ring
   change -(6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log t)) ≤ _
   rw [heq]
   exact htotal
 · have hn := belovSineLevel_nonneg_of_phase_le_six q j hx (show x / 2 ^ j ≤ 6 by dsimp only [t] at ht; linarith)
   have hm : 0 ≤ 6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log (x / 2 ^ j)) := by positivity
   linarith
theorem dyadic_log_envelope (r j : ℕ) (hj : j ≤ r) {x : ℝ}
   (hx : 0 ≤ x) (hxr : x ≤ (2 : ℝ) ^ r) :
   max 0 (Real.log (x / 2 ^ j)) ≤ ((r : ℝ) - j) * Real.log 2 := by
 have hrj : 0 ≤ (r : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj)
 have hnon := mul_nonneg hrj (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
 by_cases hxpos : 0 < x
 · have hb := Real.log_le_log (show 0 < x / 2 ^ j by positivity)
     (div_le_div_of_nonneg_right hxr (by positivity : (0 : ℝ) ≤ 2 ^ j))
   have heq : Real.log ((2 : ℝ) ^ r / 2 ^ j) = (r : ℝ) * Real.log 2 - j * Real.log 2 := by
     rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
   rw [heq] at hb
   apply max_le hnon
   nlinarith
 · have hz : x = 0 := by linarith
   simp only [hz, zero_div, Real.log_zero, max_self]
   exact hnon
theorem weighted_square_prefix (r n : ℕ) :
   (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) =
     ((r : ℝ) + 1) * n * (n + 1) * (2 * n + 1) / 6 - ((n : ℝ) * (n + 1)) ^ 2 / 4 := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ, ih]
   push_cast
   ring
theorem weighted_square_triangle (r : ℕ) :
   (∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) =
     (r : ℝ) * (r + 1) ^ 2 * (r + 2) / 12 := by
 rw [weighted_square_prefix]
 ring
theorem belovSinePrefix_lower (q r : ℕ) (hq : 256 ≤ q) {x : ℝ}
   (hx : 0 ≤ x) (hxr : x ≤ (2 : ℝ) ^ r) :
   -((q : ℝ) / 2 * Real.log 2 * r * (r + 1) ^ 2 * (r + 2)) ≤
     ∑ j ∈ Finset.range r, belovSineLevel q j x := by
 have hpoint : ∀ j ∈ Finset.range r,
     -(6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j) * Real.log 2) ≤ belovSineLevel q j x := by
   intro j hj
   have hlog := dyadic_log_envelope r j (Nat.le_of_lt (Finset.mem_range.mp hj)) hx hxr
   have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 by positivity)
   have hl := belovSineLevel_lower_log q j hq hx
   nlinarith
 calc
   _ = -(6 * (q : ℝ) * Real.log 2 * ∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) := by
     rw [weighted_square_triangle]
     ring
   _ = ∑ j ∈ Finset.range r, -(6 * (q : ℝ) * ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j) * Real.log 2) := by
     rw [Finset.mul_sum, Finset.sum_neg_distrib]
     congr 1
     apply Finset.sum_congr rfl
     intro j _
     ring
   _ ≤ _ := Finset.sum_le_sum hpoint
theorem belovSineTotal_lower_with_level (q r : ℕ) (hq : 256 ≤ q) {x : ℝ}
   (hx : 0 ≤ x) (hxr : x ≤ (2 : ℝ) ^ r) :
   -1 - ((q : ℝ) / 2 * Real.log 2 * r * (r + 1) ^ 2 * (r + 2)) +
     belovSineLevel q r x ≤ belovSineTotal q x := by
 have hp : (2 : ℝ) ^ r ≤ 2 ^ ((r + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
 have ht := belovSineTotal_ge_prefix q (r + 1) hx (hxr.trans hp)
 rw [Finset.sum_range_succ] at ht
 have hl := belovSinePrefix_lower q r hq hx hxr
 have hs := Real.neg_one_le_sin (Real.pi * x)
 linarith
end E

namespace E
theorem belovMultiplicity_pos (r : ℕ) : 0 < belovMultiplicity r := by
 unfold belovMultiplicity
 omega
theorem belovMultiplicity_mono : Monotone belovMultiplicity := by
 intro a b hab
 have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
   (show ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) by exact_mod_cast (show a + 1 ≤ b + 1 by omega))
 have hf := Nat.floor_mono hl
 unfold belovMultiplicity
 omega
theorem exists_belov_safe_level {x : ℝ} (hx : 0 ≤ x) :
   ∃ r : ℕ, (belovMultiplicity r : ℝ) * x ≤ (2 : ℝ) ^ r := by
 have ht : Filter.Tendsto (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / 2 ^ r) Filter.atTop (nhds 0) := by
   simpa only [pow_one] using (summable_succ_pow_div_two 1).tendsto_atTop_zero
 have htx : Filter.Tendsto (fun r : ℕ => x * (((r + 1 : ℕ) : ℝ) / 2 ^ r)) Filter.atTop (nhds 0) := by
   simpa using ht.const_mul x
 have he := htx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
 obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp he
 refine ⟨r, ?_⟩
 have hb : (belovMultiplicity r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast belovMultiplicity_le r
 have hm := mul_le_mul_of_nonneg_right hb hx
 have hh := (div_lt_iff₀ (show (0 : ℝ) < 2 ^ r by positivity)).mp (show x * ((r + 1 : ℕ) : ℝ) / 2 ^ r < 1 by simpa only [mul_div_assoc] using hr r le_rfl)
 nlinarith
theorem belovMultiplicity_four_ge_two : 2 ≤ belovMultiplicity 4 := by
 have hlog : (1 : ℝ) ≤ Real.log 5 := by
   have h45 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
   have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
     rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
     norm_num
   rw [h4] at h45
   have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
   linarith
 have hf : 1 ≤ ⌊Real.log (5 : ℝ)⌋₊ := Nat.le_floor (by simpa using hlog)
 norm_num [belovMultiplicity]
 omega
theorem exists_belov_balanced_level {x : ℝ} (hx : 8 < x) :
   ∃ r : ℕ, 5 ≤ r ∧ x ≤ (2 : ℝ) ^ r ∧
     1 / 2 ≤ (belovMultiplicity r : ℝ) * (x / 2 ^ r) ∧
     (belovMultiplicity r : ℝ) * (x / 2 ^ r) ≤ 1 := by
 have hx0 : 0 ≤ x := by linarith
 obtain h := exists_belov_safe_level hx0
 let r := Nat.find h
 have hs : (belovMultiplicity r : ℝ) * x ≤ (2 : ℝ) ^ r := Nat.find_spec h
 have hr5 : 5 ≤ r := by
   by_contra hnot
   have hr4 : r ≤ 4 := by omega
   have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr4
   have hv1 : (1 : ℝ) ≤ belovMultiplicity r := by exact_mod_cast belovMultiplicity_pos r
   by_cases hr3 : r ≤ 3
   · have hp3 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr3
     norm_num at hp3
     nlinarith
   · have heq : r = 4 := by omega
     rw [heq] at hs
     have hv2 : (2 : ℝ) ≤ belovMultiplicity 4 := by exact_mod_cast belovMultiplicity_four_ge_two
     norm_num at hs
     nlinarith
 have hr0 : 0 < r := by omega
 have hprev : ¬ (belovMultiplicity (r - 1) : ℝ) * x ≤ (2 : ℝ) ^ (r - 1) :=
   Nat.find_min h (show r - 1 < Nat.find h by dsimp only [r]; omega)
 have hvmono : (belovMultiplicity (r - 1) : ℝ) ≤ belovMultiplicity r := by
   exact_mod_cast belovMultiplicity_mono (show r - 1 ≤ r by omega)
 have hpow : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
   calc
     _ = (2 : ℝ) ^ ((r - 1) + 1) := by congr 1; omega
     _ = _ := by rw [pow_succ]; ring
 have hv1 : (1 : ℝ) ≤ belovMultiplicity r := by exact_mod_cast belovMultiplicity_pos r
 refine ⟨r, hr5, ?_, ?_, ?_⟩
 · nlinarith
 · rw [← mul_div_assoc]
   apply (le_div_iff₀ (show (0 : ℝ) < 2 ^ r by positivity)).mpr
   have hm := mul_le_mul_of_nonneg_right hvmono hx0
   linarith
 · rw [← mul_div_assoc]
   exact (div_le_one (by positivity)).mpr hs
end E

namespace E
theorem log_le_sqrt_large {x : ℝ} (hx : 16384 ≤ x) :
   Real.log x ≤ (49 / 640 : ℝ) * Real.sqrt x := by
 have hx0 : 0 < x := by linarith
 have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
 have hs2 := Real.sq_sqrt hx0.le
 have hs : 128 ≤ Real.sqrt x := by nlinarith
 have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
   rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
   norm_num
 have hl := Real.log_le_sub_one_of_pos
   (show 0 < Real.sqrt x / 128 by positivity)
 rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' (by norm_num), Real.log_sqrt hx0.le, h128] at hl
 have hlog2 : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
 linarith
theorem log_succ_le_twice_sqrt {x : ℝ} (hx : 0 ≤ x) :
   Real.log (x + 1) ≤ 2 * Real.sqrt x := by
 have hs0 := Real.sqrt_nonneg x
 have hs1 := Real.sqrt_nonneg (x + 1)
 have hs2 := Real.sq_sqrt hx
 have hs3 := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
 have hs : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by nlinarith
 have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < x + 1 by linarith))
 rw [Real.log_sqrt (show 0 ≤ x + 1 by linarith)] at hl
 linarith
theorem prime_theta_half_large (n : ℕ) (hn : 16384 ≤ n) :
   (n : ℝ) / 2 ≤ Chebyshev.theta n := by
 have hnR : (16384 : ℝ) ≤ n := by exact_mod_cast hn
 have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
 have hs0 := Real.sqrt_nonneg (n : ℝ)
 have hs2 := Real.sq_sqrt hn0
 have hs : 128 ≤ Real.sqrt (n : ℝ) := by nlinarith
 have hlog := log_le_sqrt_large hnR
 have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * Real.sqrt (n : ℝ) by positivity)
 have hlogsucc := log_succ_le_twice_sqrt hn0
 have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
 have hmain := mul_le_mul_of_nonneg_left hl2 hn0
 have htheta := Chebyshev.theta_ge n
 nlinarith
end E

namespace E
theorem odd_prime_mass_lower (N : ℕ) (hN : 16384 ≤ N) :
   (N : ℝ) ^ 2 / (25 * Real.log N) ≤ ∑ p ∈ (Nat.primesLE N).erase 2, (p : ℝ) := by
 classical
 let P := Nat.primesLE N
 let S := P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) / 8)
 let L := P.filter (fun p : ℕ => ¬(p : ℝ) ≤ (N : ℝ) / 8)
 have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
 have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
 have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
 have hsmall : (∑ p ∈ S, Real.log (p : ℝ)) ≤ Chebyshev.theta ((N : ℝ) / 8) := by
   rw [Chebyshev.theta_eq_sum_primesLE]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   · intro p hp
     obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
     apply Nat.mem_primesLE.mpr
     exact ⟨Nat.le_floor hle, (Nat.mem_primesLE.mp hp).2⟩
   · intro p hp _
     exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
 have hlarge_subset : L ⊆ P.erase 2 := by
   intro p hp
   obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp hp
   apply Finset.mem_erase.mpr
   refine ⟨?_, hp⟩
   intro heq
   subst p
   have hNr : (16384 : ℝ) ≤ N := by exact_mod_cast hN
   norm_num at hgt
   linarith
 have hlarge : (∑ p ∈ L, Real.log (p : ℝ)) ≤
     (8 * Real.log N / N) * (∑ p ∈ P.erase 2, (p : ℝ)) := by
   calc
     _ ≤ ∑ p ∈ L, (8 * Real.log N / N) * (p : ℝ) := by
       apply Finset.sum_le_sum
       intro p hp
       obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp hp
       have hpdata := Nat.mem_primesLE.mp hp
       have hp0 : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
       have hpN : (p : ℝ) ≤ N := by exact_mod_cast hpdata.1
       have hplog := Real.log_le_log hp0 hpN
       have hweight : Real.log (N : ℝ) ≤ (8 * Real.log N / N) * (p : ℝ) := by
         rw [div_mul_eq_mul_div]
         apply (le_div_iff₀ hN0).mpr
         have hm := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 8 * p by linarith) hlog.le
         nlinarith
       exact hplog.trans hweight
     _ = (8 * Real.log N / N) * (∑ p ∈ L, (p : ℝ)) := (Finset.mul_sum _ _ _).symm
     _ ≤ _ := mul_le_mul_of_nonneg_left
       (Finset.sum_le_sum_of_subset_of_nonneg hlarge_subset (fun p _ _ => Nat.cast_nonneg p))
       (by positivity)
 have hsplit := Finset.sum_filter_add_sum_filter_not P
   (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) / 8) (fun p => Real.log (p : ℝ))
 have htheta : Chebyshev.theta N ≤ Chebyshev.theta ((N : ℝ) / 8) +
     (8 * Real.log N / N) * (∑ p ∈ P.erase 2, (p : ℝ)) := by
   rw [Chebyshev.theta_eq_sum_primesLE_log]
   dsimp only [S, L] at hsmall hlarge
   linarith
 have hupper := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (N : ℝ) / 8 by positivity)
 have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
   rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
   norm_num
 rw [hfour] at hupper
 have htwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
 have hm := mul_le_mul_of_nonneg_right htwo (show 0 ≤ (N : ℝ) / 4 by positivity)
 have hlower := prime_theta_half_large N hN
 have hmass : (13 / 40 : ℝ) * N ≤ (8 * Real.log N / N) * (∑ p ∈ P.erase 2, (p : ℝ)) := by
   nlinarith
 simp only [div_mul_eq_mul_div] at hmass
 have hmass' := (le_div_iff₀ hN0).mp hmass
 apply (div_le_iff₀ (show 0 < 25 * Real.log (N : ℝ) by positivity)).mpr
 change (N : ℝ) ^ 2 ≤ (∑ p ∈ P.erase 2, (p : ℝ)) * (25 * Real.log N)
 nlinarith [sq_nonneg (N : ℝ)]
theorem belov_prime_mass_lower (q j : ℕ) (hN : 16384 ≤ q * (j + 1) ^ 2) :
   ((q * (j + 1) ^ 2 : ℕ) : ℝ) ^ 2 / (25 * Real.log ((q * (j + 1) ^ 2 : ℕ) : ℝ)) ≤
     ∑ p ∈ belovLevelPrimes q j, (p : ℝ) :=
 odd_prime_mass_lower _ hN
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem belovSineLevel_small_lower (q r : ℕ) {x : ℝ} (hx : 0 < x)
   (hsafe : (belovMultiplicity r : ℝ) * (x / 2 ^ r) ≤ 1) :
   (2 / Real.pi * (belovMultiplicity r : ℝ) ^ 2 * (x / 2 ^ r)) *
     (∑ p ∈ belovLevelPrimes q r, (p : ℝ)) ≤ belovSineLevel q r x := by
 change _ ≤ ∑ p ∈ belovLevelPrimes q r, scaledSineBlock p (belovMultiplicity r) (x / 2 ^ r)
 rw [Finset.mul_sum]
 apply Finset.sum_le_sum
 intro p hp
 have h := scaledSineBlock_small_lower p (belovMultiplicity r) (belovLevelPrimes_prime hp).pos
   (belovMultiplicity_pos r) (show 0 < x / 2 ^ r by positivity) hsafe
 convert h using 1
 ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem belov_scale_512_le_multiplicity (r : ℕ) :
   Real.log ((512 * (r + 1) ^ 2 : ℕ) : ℝ) ≤ 14 * (belovMultiplicity r : ℝ) := by
 have hl : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 1 by omega))
 have hv1 : (1 : ℝ) ≤ belovMultiplicity r := by exact_mod_cast belovMultiplicity_pos r
 have hvlog : Real.log ((r + 1 : ℕ) : ℝ) < (belovMultiplicity r : ℝ) := by
   have h := Nat.lt_floor_add_one (Real.log ((r + 1 : ℕ) : ℝ))
   unfold belovMultiplicity
   push_cast at h ⊢
   linarith
 have h512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
   rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
   norm_num
 have heq : Real.log ((512 * (r + 1) ^ 2 : ℕ) : ℝ) =
     9 * Real.log 2 + 2 * Real.log ((r + 1 : ℕ) : ℝ) := by
   push_cast
   rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, h512]
   norm_num
 rw [heq]
 have htwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
 nlinarith
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem belovSineLevel_balanced_lower (r : ℕ) (hr : 5 ≤ r) {x : ℝ} (hx : 0 < x)
   (hhalf : 1 / 2 ≤ (belovMultiplicity r : ℝ) * (x / 2 ^ r))
   (hsafe : (belovMultiplicity r : ℝ) * (x / 2 ^ r) ≤ 1) :
   184 * ((r : ℝ) + 1) ^ 4 ≤ belovSineLevel 512 r x := by
 let N := 512 * (r + 1) ^ 2
 have hN : 16384 ≤ N := by dsimp only [N]; nlinarith
 have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
 have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
 have hm := belov_prime_mass_lower 512 r hN
 have hs := belovSineLevel_small_lower 512 r hx hsafe
 have hS0 : 0 ≤ ∑ p ∈ belovLevelPrimes 512 r, (p : ℝ) := Finset.sum_nonneg (fun p _ => Nat.cast_nonneg p)
 have hcoef : 0 ≤ 2 / Real.pi * (belovMultiplicity r : ℝ) *
     (∑ p ∈ belovLevelPrimes 512 r, (p : ℝ)) :=
   mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (Nat.cast_nonneg _)) hS0
 have hlevel : (belovMultiplicity r : ℝ) / Real.pi *
     (∑ p ∈ belovLevelPrimes 512 r, (p : ℝ)) ≤ belovSineLevel 512 r x := by
   calc
     _ = (2 / Real.pi * (belovMultiplicity r : ℝ) * (∑ p ∈ belovLevelPrimes 512 r, (p : ℝ))) * (1 / 2) := by ring
     _ ≤ (2 / Real.pi * (belovMultiplicity r : ℝ) * (∑ p ∈ belovLevelPrimes 512 r, (p : ℝ))) *
         ((belovMultiplicity r : ℝ) * (x / 2 ^ r)) := mul_le_mul_of_nonneg_left hhalf hcoef
     _ = _ := by ring
     _ ≤ _ := hs
 have hratio : (1 / 14 : ℝ) ≤ (belovMultiplicity r : ℝ) / Real.log (N : ℝ) := by
   apply (le_div_iff₀ hlog).mpr
   have hh := belov_scale_512_le_multiplicity r
   change Real.log (N : ℝ) ≤ 14 * (belovMultiplicity r : ℝ) at hh
   linarith
 have hbound : (N : ℝ) ^ 2 / (350 * Real.pi) ≤ belovSineLevel 512 r x := by
   calc
     _ = (1 / 14 : ℝ) * ((N : ℝ) ^ 2 / (25 * Real.pi)) := by ring
     _ ≤ ((belovMultiplicity r : ℝ) / Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / (25 * Real.pi)) :=
       mul_le_mul_of_nonneg_right hratio (by positivity)
     _ = ((belovMultiplicity r : ℝ) / Real.pi) * ((N : ℝ) ^ 2 / (25 * Real.log (N : ℝ))) := by ring
     _ ≤ ((belovMultiplicity r : ℝ) / Real.pi) * (∑ p ∈ belovLevelPrimes 512 r, (p : ℝ)) :=
       mul_le_mul_of_nonneg_left hm (div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
     _ ≤ _ := hlevel
 have hnum : 184 * ((r : ℝ) + 1) ^ 4 ≤ (N : ℝ) ^ 2 / (350 * Real.pi) := by
   apply (le_div_iff₀ (show 0 < 350 * Real.pi by positivity)).mpr
   have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
     (show 0 ≤ ((r : ℝ) + 1) ^ 4 by positivity)
   have hNcast : (N : ℝ) ^ 2 = 262144 * ((r : ℝ) + 1) ^ 4 := by
     dsimp only [N]
     push_cast
     ring
   rw [hNcast]
   nlinarith only [hpi, pow_nonneg (show 0 ≤ (r : ℝ) + 1 by positivity) 4]
 exact hnum.trans hbound
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem belovSineTotal_pos_large {x : ℝ} (hx : 8 < x) : 0 < belovSineTotal 512 x := by
 obtain ⟨r, hr, hxr, hhalf, hsafe⟩ := exists_belov_balanced_level hx
 have hx0 : 0 < x := by linarith
 have hlevel := belovSineLevel_balanced_lower r hr hx0 hhalf hsafe
 have htotal := belovSineTotal_lower_with_level 512 r (by norm_num) hx0.le hxr
 have htwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
 have hpoly : (r : ℝ) * (r + 1) ^ 2 * (r + 2) ≤ ((r : ℝ) + 1) ^ 4 := by
   nlinarith only [sq_nonneg ((r : ℝ) + 1)]
 have hp0 : 0 ≤ (r : ℝ) * (r + 1) ^ 2 * (r + 2) := by positivity
 have hmul := mul_le_mul_of_nonneg_right htwo hp0
 have hpow : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 :=
   one_le_pow₀ (by have hh := Nat.cast_nonneg (α := ℝ) r; linarith)
 norm_num at htotal
 nlinarith only [htotal, hlevel, hmul, hpoly, hpow]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem belovSineTotal_nonneg_512 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ belovSineTotal 512 x := by
 by_cases hzero : x = 0
 · subst x
   simp [belovSineTotal, belovSineLevel, dyadicSineLevel, scaledSineBlock, oddSineSum]
 have hxpos : 0 < x := by positivity
 by_cases hx8 : x ≤ 8
 · exact (belovSineTotal_pos_upto_eight 512 (by norm_num) hxpos hx8).le
 · exact (belovSineTotal_pos_large (lt_of_not_ge hx8)).le
end E

namespace E
theorem belov_konyagin_input_proved : BelovKonyaginInput :=
 belov_input_of_global_sine_512 belovSineTotal_nonneg_512
theorem good_degrees_threshold_upper_unconditional :
   ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
     Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧
     leastPowerThreshold k ≤ 256 * (fourierN k) ^ (k + 1) :=
 good_degrees_threshold_upper belov_konyagin_input_proved
theorem intended_of_fan_pollack (hfan : FanPollackInput) : IntendedStatement :=
 intended_of_published_analytic_inputs belov_konyagin_input_proved hfan
theorem intended_of_many_shifted_primes
   (hprimes : ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ 2 ≤ t ∧
     32768 * logScale (2 * (t + 1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ)) :
   IntendedStatement :=
 intended_of_cosine_and_shifted_prime_abundance belov_konyagin_input_proved hprimes
end E

namespace E
theorem shifted_product_fiber_card_le (P : Finset (ℕ × ℕ)) (n : ℕ) (hn : 0 < n)
   (hprime : ∀ z ∈ P, z.2.Prime) :
   (P.filter (fun z => z.1 * (z.2 - 1) = n)).card ≤ (shiftedPrimes n).card := by
 classical
 apply Finset.card_le_card_of_injOn Prod.snd
 · intro z hz
   obtain ⟨hzP, hprod⟩ := Finset.mem_filter.mp hz
   have hp := hprime z hzP
   have hd : z.2 - 1 ∣ n := ⟨z.1, by nlinarith [hprod]⟩
   have hle := Nat.le_of_dvd hn hd
   exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp.two_le; omega), hp, hd⟩
 · intro z hz w hw heq
   obtain ⟨hzP, hzprod⟩ := Finset.mem_filter.mp hz
   obtain ⟨hwP, hwprod⟩ := Finset.mem_filter.mp hw
   have hp := (hprime z hzP).two_le
   apply Prod.ext
   · have he := hzprod.trans hwprod.symm
     rw [← heq] at he
     exact Nat.eq_of_mul_eq_mul_right (by omega) he
   · exact heq
theorem shifted_prime_spike_of_pair_count (P : Finset (ℕ × ℕ)) (K X C : ℕ)
   (hK : 0 < K)
   (hP : ∀ z ∈ P, 0 < z.1 ∧ z.1 ≤ X ∧ z.2.Prime ∧ z.2 ≤ X ∧ K ∣ z.1 * (z.2 - 1))
   (hcount : (X * X / K) * C < P.card) :
   ∃ n : ℕ, K ≤ n ∧ n ≤ X * X ∧ K ∣ n ∧ C < (shiftedPrimes n).card := by
 classical
 let f : ℕ × ℕ → ℕ := fun z => z.1 * (z.2 - 1) / K
 have hmap : ∀ z ∈ P, f z ∈ Finset.Icc 1 (X * X / K) := by
   intro z hz
   obtain ⟨hm0, hmX, hp, hpX, hd⟩ := hP z hz
   have hp1 : 0 < z.2 - 1 := by have := hp.two_le; omega
   have hprod0 := Nat.mul_pos hm0 hp1
   have hprodX : z.1 * (z.2 - 1) ≤ X * X :=
     Nat.mul_le_mul hmX ((Nat.sub_le _ _).trans hpX)
   exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hprod0 hd) hK,
     Nat.div_le_div_right hprodX⟩
 have hcard : (Finset.Icc 1 (X * X / K)).card * C < P.card := by simpa using hcount
 obtain ⟨v, hv, hvcount⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f) hmap hcard
 let n := v * K
 have hKn : K ≤ n := by
   have hv1 := (Finset.mem_Icc.mp hv).1
   dsimp only [n]
   nlinarith
 have hnX : n ≤ X * X := by
   dsimp only [n]
   exact (Nat.mul_le_mul_right K (Finset.mem_Icc.mp hv).2).trans (Nat.div_mul_le_self _ _)
 have hn0 : 0 < n := hK.trans_le hKn
 have hfiber : P.filter (fun z => f z = v) ⊆ P.filter (fun z => z.1 * (z.2 - 1) = n) := by
   intro z hz
   obtain ⟨hzP, hfv⟩ := Finset.mem_filter.mp hz
   refine Finset.mem_filter.mpr ⟨hzP, ?_⟩
   have hd := Nat.div_mul_cancel (hP z hzP).2.2.2.2
   change f z * K = z.1 * (z.2 - 1) at hd
   rw [hfv] at hd
   exact hd.symm
 have hprime : ∀ z ∈ P, z.2.Prime := fun z hz => (hP z hz).2.2.1
 refine ⟨n, hKn, hnX, ⟨v, by dsimp only [n]; ring⟩, ?_⟩
 exact hvcount.trans_le ((Finset.card_le_card hfiber).trans (shifted_product_fiber_card_le P n hn0 hprime))
end E

namespace E
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def gcdClass (K X d : ℕ) : Finset ℕ :=
 (Finset.Icc 1 X).filter (fun m => Nat.gcd m K = K / d)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem gcd_class_embedding (K d j u : ℕ) (hK : 0 < K) (hd : d ∣ K)
   (hd2 : 2 ≤ d) (hu : u < d) (hcop : d.Coprime u) :
   j * K < j * K + (K / d) * u ∧
     j * K + (K / d) * u < (j + 1) * K ∧
     Nat.gcd (j * K + (K / d) * u) K = K / d := by
 have hd0 : 0 < d := by omega
 have ha : 0 < K / d := Nat.div_pos (Nat.le_of_dvd hK hd) hd0
 have hu0 : 0 < u := by
   by_contra hz
   have heq : u = 0 := by omega
   simp only [heq, Nat.coprime_zero_right] at hcop
   omega
 have hKd : (K / d) * d = K := Nat.div_mul_cancel hd
 have hres : (K / d) * u < K := by
   calc
     _ < (K / d) * d := Nat.mul_lt_mul_of_pos_left hu ha
     _ = _ := hKd
 refine ⟨by nlinarith [Nat.mul_pos ha hu0], by nlinarith, ?_⟩
 have hm : j * K + (K / d) * u = (K / d) * (u + j * d) := by nlinarith [hKd]
 calc
   _ = Nat.gcd ((K / d) * (u + j * d)) ((K / d) * d) := by rw [hm, hKd]
   _ = (K / d) * Nat.gcd (u + j * d) d := Nat.gcd_mul_left _ _ _
   _ = K / d := by rw [Nat.gcd_add_mul_right_left, hcop.symm.gcd_eq_one, Nat.mul_one]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem gcd_class_card_lower (K X d : ℕ) (hK : 0 < K) (hd : d ∣ K) (hd2 : 2 ≤ d) :
   (X / K) * d.totient ≤ (gcdClass K X d).card := by
 classical
 let R := (Finset.range d).filter (fun u => d.Coprime u)
 let T := (Finset.range (X / K)).product R
 let f : ℕ × ℕ → ℕ := fun z => z.1 * K + (K / d) * z.2
 have props : ∀ z ∈ T, z.1 * K < f z ∧ f z < (z.1 + 1) * K ∧ Nat.gcd (f z) K = K / d := by
   intro z hz
   have hu := (Finset.mem_product.mp hz).2
   exact gcd_class_embedding K d z.1 z.2 hK hd hd2
     (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2
 have maps : Set.MapsTo f T (gcdClass K X d) := by
   intro z hz
   obtain ⟨hlo, hhi, hg⟩ := props z hz
   have hj : z.1 < X / K := Finset.mem_range.mp (Finset.mem_product.mp hz).1
   have hx : (z.1 + 1) * K ≤ X :=
     (Nat.mul_le_mul_right K (show z.1 + 1 ≤ X / K by omega)).trans (Nat.div_mul_le_self _ _)
   exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hg⟩
 have inj : (T : Set (ℕ × ℕ)).InjOn f := by
   intro z hz w hw heq
   obtain ⟨hzlo, hzhi, _⟩ := props z hz
   obtain ⟨hwlo, hwhi, _⟩ := props w hw
   have hj : z.1 = w.1 := by
     by_contra hne
     rcases lt_or_gt_of_ne hne with hlt | hgt
     · have hs := Nat.mul_le_mul_right K (show z.1 + 1 ≤ w.1 by omega)
       omega
     · have hs := Nat.mul_le_mul_right K (show w.1 + 1 ≤ z.1 by omega)
       omega
   apply Prod.ext hj
   have ha : 0 < K / d := Nat.div_pos (Nat.le_of_dvd hK hd) (by omega)
   change z.1 * K + (K / d) * z.2 = w.1 * K + (K / d) * w.2 at heq
   rw [hj] at heq
   exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel heq)
 have hc := Finset.card_le_card_of_injOn f maps inj
 have hT : T.card = (X / K) * d.totient := by
   dsimp only [T]
   rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
   rfl
 rw [hT] at hc
 exact hc
end E

namespace E
def primesOneMod (X d : ℕ) : Finset ℕ :=
 (Nat.primesLE X).filter (fun p => d ∣ p - 1)
def divisorPrimePairs (K X d : ℕ) : Finset (ℕ × ℕ) :=
 (gcdClass K X d).product (primesOneMod X d)
def selectedDivisorPairs (K X : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
 D.biUnion (divisorPrimePairs K X)
theorem gcd_classes_disjoint (K X d e : ℕ) (hK : 0 < K) (hd : d ∣ K) (he : e ∣ K)
   (hne : d ≠ e) : Disjoint (gcdClass K X d) (gcdClass K X e) := by
 apply Finset.disjoint_left.mpr
 intro m hmd hme
 have hdEq := (Finset.mem_filter.mp hmd).2
 have heEq := (Finset.mem_filter.mp hme).2
 have hquot : K / d = K / e := hdEq.symm.trans heEq
 have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hK
 have ha : 0 < K / d := Nat.div_pos (Nat.le_of_dvd hK hd) hd0
 have hprod : (K / d) * d = (K / d) * e := by
   rw [Nat.div_mul_cancel hd, hquot, Nat.div_mul_cancel he]
 exact hne (Nat.eq_of_mul_eq_mul_left ha hprod)
theorem divisor_prime_pairs_disjoint (K X d e : ℕ) (hK : 0 < K) (hd : d ∣ K) (he : e ∣ K)
   (hne : d ≠ e) : Disjoint (divisorPrimePairs K X d) (divisorPrimePairs K X e) := by
 apply Finset.disjoint_left.mpr
 intro z hzd hze
 have hmD := (Finset.mem_product.mp hzd).1
 have hmE := (Finset.mem_product.mp hze).1
 exact Finset.disjoint_left.mp (gcd_classes_disjoint K X d e hK hd he hne) hmD hmE
theorem selected_divisor_pairs_card_lower (K X : ℕ) (D : Finset ℕ) (hK : 0 < K)
   (hD : ∀ d ∈ D, 2 ≤ d ∧ d ∣ K) :
   (∑ d ∈ D, (X / K) * d.totient * (primesOneMod X d).card) ≤
     (selectedDivisorPairs K X D).card := by
 classical
 have hdj : (D : Set ℕ).PairwiseDisjoint (divisorPrimePairs K X) := by
   intro d hd e he hne
   exact divisor_prime_pairs_disjoint K X d e hK (hD d hd).2 (hD e he).2 hne
 rw [selectedDivisorPairs, Finset.card_biUnion hdj]
 apply Finset.sum_le_sum
 intro d hd
 rw [divisorPrimePairs, Finset.product_eq_sprod, Finset.card_product]
 exact Nat.mul_le_mul_right _ (gcd_class_card_lower K X d hK (hD d hd).2 (hD d hd).1)
theorem selected_divisor_pairs_valid (K X : ℕ) (D : Finset ℕ)
   (hD : ∀ d ∈ D, d ∣ K) :
   ∀ z ∈ selectedDivisorPairs K X D,
     0 < z.1 ∧ z.1 ≤ X ∧ z.2.Prime ∧ z.2 ≤ X ∧ K ∣ z.1 * (z.2 - 1) := by
 classical
 intro z hz
 obtain ⟨d, hd, hz⟩ := Finset.mem_biUnion.mp hz
 obtain ⟨hm, hp⟩ := Finset.mem_product.mp hz
 obtain ⟨hmX, hmgcd⟩ := Finset.mem_filter.mp hm
 obtain ⟨hpX, hpdiv⟩ := Finset.mem_filter.mp hp
 have hmdiv : K / d ∣ z.1 := by
   rw [← hmgcd]
   exact Nat.gcd_dvd_left _ _
 have hprod := Nat.mul_dvd_mul hmdiv hpdiv
 rw [Nat.div_mul_cancel (hD d hd)] at hprod
 exact ⟨(Finset.mem_Icc.mp hmX).1, (Finset.mem_Icc.mp hmX).2,
   (Nat.mem_primesLE.mp hpX).2, (Nat.mem_primesLE.mp hpX).1, hprod⟩
theorem shifted_prime_spike_of_progression_counts (K X C : ℕ) (D : Finset ℕ) (hK : 0 < K)
   (hD : ∀ d ∈ D, 2 ≤ d ∧ d ∣ K)
   (hcount : (X * X / K) * C < ∑ d ∈ D, (X / K) * d.totient * (primesOneMod X d).card) :
   ∃ n : ℕ, K ≤ n ∧ n ≤ X * X ∧ K ∣ n ∧ C < (shiftedPrimes n).card := by
 apply shifted_prime_spike_of_pair_count (selectedDivisorPairs K X D) K X C hK
 · exact selected_divisor_pairs_valid K X D (fun d hd => (hD d hd).2)
 · exact hcount.trans_le (selected_divisor_pairs_card_lower K X D hK hD)
end E

namespace E
open OAI.LargePrimeGaps
theorem prime_mod_one_iff_shift_divides (p d : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
   p % d = 1 ↔ d ∣ p - 1 := by
 have h1 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
 constructor
 · intro h
   apply (Nat.modEq_iff_dvd' hp.one_lt.le).mp
   change 1 % d = p % d
   rw [h1, h]
 · intro h
   have hm := (Nat.modEq_iff_dvd' hp.one_lt.le).mpr h
   change 1 % d = p % d at hm
   rw [h1] at hm
   exact hm.symm
theorem prime_progression_theta_eq (X d : ℕ) (hd : 2 ≤ d) :
   residuePrefix theta X d 1 = ∑ p ∈ primesOneMod X d, Real.log p := by
 classical
 change (∑ p ∈ (Finset.Ioc 0 X).filter (fun p => p % d = 1),
   if p.Prime then Real.log p else 0) = _
 rw [← Finset.sum_filter]
 apply Finset.sum_congr
 · ext p
   simp only [Finset.mem_filter, Finset.mem_Ioc, primesOneMod, Nat.mem_primesLE]
   constructor
   · rintro ⟨⟨⟨_, hpX⟩, hmod⟩, hp⟩
     exact ⟨⟨hpX, hp⟩, (prime_mod_one_iff_shift_divides p d hp hd).mp hmod⟩
   · rintro ⟨⟨hpX, hp⟩, hdiv⟩
     exact ⟨⟨⟨hp.pos, hpX⟩, (prime_mod_one_iff_shift_divides p d hp hd).mpr hdiv⟩, hp⟩
 · intro p _
   rfl
theorem prime_progression_theta_le_card (X d : ℕ) (hd : 2 ≤ d) :
   residuePrefix theta X d 1 ≤ (primesOneMod X d).card * Real.log X := by
 rw [prime_progression_theta_eq X d hd]
 calc
   (∑ p ∈ primesOneMod X d, Real.log p) ≤ ∑ _p ∈ primesOneMod X d, Real.log X := by
     apply Finset.sum_le_sum
     intro p hp
     have hm := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
     exact Real.log_le_log (by exact_mod_cast hm.2.pos) (by exact_mod_cast hm.1)
   _ = _ := by simp
theorem prime_progression_card_lower (X d : ℕ) (hX : 2 ≤ X) (hd : 2 ≤ d)
   (herror : (endpointError X d : ℝ) ≤ (X : ℝ) / (4 * d.totient))
   (hpower : 2 * Real.sqrt X * Real.log X ≤ (X : ℝ) / (4 * d.totient)) :
   (X : ℝ) / (2 * d.totient * Real.log X) ≤ (primesOneMod X d).card := by
 have hphi : (0 : ℝ) < d.totient := by
   exact_mod_cast Nat.totient_pos.mpr (show 0 < d by omega)
 have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
 have he := endpointClassError_le X (q := d) (c := 1) (by omega) (by simp)
 have hp := residueSlice_primepower_error (U := X) (by omega) 0 d 1
 change |residuePrefix ArithmeticFunction.vonMangoldt X d 1 - residuePrefix theta X d 1|
   ≤ 2 * Real.sqrt X * Real.log X at hp
 have heLower := (abs_sub_le_iff.mp (he.trans herror)).2
 have hpLower := (abs_sub_le_iff.mp (hp.trans hpower)).1
 have ht := prime_progression_theta_le_card X d hd
 have hbound : (X : ℝ) / (2 * d.totient) ≤
     (primesOneMod X d).card * Real.log X := by
   have hid : (X : ℝ) / d.totient - X / (4 * d.totient) - X / (4 * d.totient) =
       X / (2 * d.totient) := by ring
   linarith only [heLower, hpLower, ht, hid]
 rw [← div_div]
 exact (div_le_iff₀ hlog).mpr hbound
end E

namespace E
open Filter OAI.LargePrimeGaps
open scoped Topology
theorem endpointError_le_sum (X Q d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
   (endpointError X d : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, (endpointError X q : ℝ) := by
 exact Finset.single_le_sum (fun q _ => (endpointError X q).coe_nonneg) hd
theorem prime_progression_uniform_of_bounds (X : ℕ) (b M : ℝ) (hX : 2 ≤ X)
   (hM : 0 < M) (hL : 8 ≤ Real.log (X : ℝ))
   (hcut : (Real.log (X : ℝ)) ^ (24 + b) ≤ (X : ℝ) ^ (1 / 2 : ℝ))
   (hMlog : 4 * M ≤ (Real.log (X : ℝ)) ^ 6)
   (hpower : (Real.log (X : ℝ)) ^ 26 ≤ Real.sqrt (X : ℝ))
   (hsum : (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) *
     (Real.log (X : ℝ)) ^ (-b)⌋₊, (endpointError X q : ℝ)) ≤
     M * X * (Real.log (X : ℝ)) ^ (-30 : ℝ)) :
   ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ (Real.log (X : ℝ)) ^ 24 →
     (X : ℝ) / (2 * d.totient * Real.log (X : ℝ)) ≤ (primesOneMod X d).card := by
 intro d hd hdL
 let L := Real.log (X : ℝ)
 have hL0 : 0 < L := by dsimp [L]; linarith
 have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
 have hphi : (0 : ℝ) < d.totient := by
   exact_mod_cast Nat.totient_pos.mpr (show 0 < d by omega)
 have hphiL : (d.totient : ℝ) ≤ L ^ 24 :=
   (show (d.totient : ℝ) ≤ d by exact_mod_cast Nat.totient_le d).trans hdL
 have hcut' : L ^ 24 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * L ^ (-b) := by
   calc
     L ^ 24 = L ^ (24 + b) * L ^ (-b) := by
       rw [← Real.rpow_add hL0]
       norm_num
     _ ≤ _ := mul_le_mul_of_nonneg_right hcut (by positivity)
 have hdQ : d ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * L ^ (-b)⌋₊ := by
   exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hdL.trans hcut')⟩
 have he := (endpointError_le_sum X _ d hdQ).trans hsum
 have hneg : L ^ (-30 : ℝ) = (L ^ 30)⁻¹ := by
   norm_num [Real.rpow_neg hL0.le]
 have heBound : (endpointError X d : ℝ) ≤ (X : ℝ) / (4 * d.totient) := by
   apply he.trans
   rw [hneg]
   apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d.totient)).mpr
   have hm := mul_le_mul_of_nonneg_right hMlog (pow_nonneg hL0.le 24)
   have hph := mul_le_mul_of_nonneg_left hphiL (by positivity : 0 ≤ 4 * M)
   have hmain : 4 * M * (d.totient : ℝ) ≤ L ^ 30 := by
     calc
       4 * M * (d.totient : ℝ) ≤ 4 * M * L ^ 24 := hph
       _ ≤ L ^ 6 * L ^ 24 := hm
       _ = L ^ 30 := by ring
   have hi : 4 * M * (d.totient : ℝ) * (L ^ 30)⁻¹ ≤ 1 :=
     (mul_inv_le_iff₀ (pow_pos hL0 30)).mpr (by simpa using hmain)
   have hx := mul_le_mul_of_nonneg_left hi hX0.le
   nlinarith only [hx]
 have hpBound : 2 * Real.sqrt (X : ℝ) * L ≤ (X : ℝ) / (4 * d.totient) := by
   apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d.totient)).mpr
   have h8 : 8 * L ^ 25 ≤ L ^ 26 := by
     have hm := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0.le 25)
     calc
       8 * L ^ 25 ≤ L * L ^ 25 := hm
       _ = L ^ 26 := by ring
   have hm : 8 * L * (d.totient : ℝ) ≤ Real.sqrt (X : ℝ) := by
     calc
       8 * L * (d.totient : ℝ) ≤ 8 * L * L ^ 24 :=
         mul_le_mul_of_nonneg_left hphiL (by positivity)
       _ = 8 * L ^ 25 := by ring
       _ ≤ L ^ 26 := h8
       _ ≤ Real.sqrt (X : ℝ) := hpower
   have hx := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg (X : ℝ))
   have hs := Real.sq_sqrt hX0.le
   nlinarith only [hx, hs]
 exact prime_progression_card_lower X d hX hd heBound hpBound
end E

namespace E
open Filter OAI.LargePrimeGaps
open scoped Topology
theorem eventually_log_rpow_le_positive_rpow (a s : ℝ) (hs : 0 < s) :
   ∀ᶠ x : ℝ in atTop, (Real.log x) ^ a ≤ x ^ s := by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0 : ℝ) < 1),
   eventually_ge_atTop (1 : ℝ)] with x h hx
 simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
   abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using h
theorem eventually_prime_progression_lower (hbv : BombieriVinogradov) :
   ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ (Real.log (X : ℝ)) ^ 24 →
     (X : ℝ) / (2 * d.totient * Real.log (X : ℝ)) ≤ (primesOneMod X d).card := by
 obtain ⟨b, _hb, M, hM, x₀, _hx₀, hbound⟩ := hbv 30 (by norm_num)
 have hf : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
 have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
   Real.tendsto_log_atTop.comp hf
 filter_upwards [eventually_ge_atTop (2 : ℕ), hf.eventually_ge_atTop x₀,
   hl.eventually_ge_atTop (max 8 (4 * M)),
   hf.eventually (eventually_log_rpow_le_positive_rpow (24 + b) (1 / 2) (by norm_num)),
   hf.eventually (eventually_log_rpow_le_positive_rpow 26 (1 / 2) (by norm_num))]
   with X hX hx₀ hL hcut hpower
 have hL8 : 8 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hL
 have hMlog : 4 * M ≤ (Real.log (X : ℝ)) ^ 6 := by
   exact ((le_max_right _ _).trans hL).trans (le_self_pow₀ (by linarith) (by decide))
 have hp : (Real.log (X : ℝ)) ^ 26 ≤ Real.sqrt (X : ℝ) := by
   norm_num [Real.sqrt_eq_rpow] at hpower ⊢
   exact hpower
 exact prime_progression_uniform_of_bounds X b M hX hM hL8 hcut hMlog hp (hbound X hx₀)
end E

namespace E
theorem nat_quotient_half_lower (X K : ℕ) (hK : 0 < K) (hX : 2 * K ≤ X) :
   (X : ℝ) / (2 * K) ≤ (X / K : ℕ) := by
 have hq : 1 ≤ X / K := Nat.div_pos (by omega) hK
 have hx := Nat.lt_mul_div_succ X hK
 have hb : X ≤ 2 * K * (X / K) := by nlinarith
 apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr
 have hb' : X ≤ (X / K) * (2 * K) := by simpa only [mul_comm] using hb
 exact_mod_cast hb'
theorem shifted_prime_spike_of_many_progressions (K X C : ℕ) (D : Finset ℕ)
   (hK : 0 < K) (hX : 2 * K ≤ X)
   (hD : ∀ d ∈ D, 2 ≤ d ∧ d ∣ K)
   (hAP : ∀ d ∈ D, (X : ℝ) / (2 * d.totient * Real.log X) ≤ (primesOneMod X d).card)
   (hlarge : 4 * (C : ℝ) * Real.log X < D.card) :
   ∃ n : ℕ, K ≤ n ∧ n ≤ X * X ∧ K ∣ n ∧ C < (shiftedPrimes n).card := by
 have hX2 : 2 ≤ X := by omega
 have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX2)
 have hKR : (0 : ℝ) < K := by exact_mod_cast hK
 have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
 have hq := nat_quotient_half_lower X K hK hX
 have hterm (d : ℕ) (hd : d ∈ D) :
     (X : ℝ) ^ 2 / (4 * K * Real.log X) ≤
       ((X / K : ℕ) : ℝ) * d.totient * (primesOneMod X d).card := by
   have hphi : (0 : ℝ) < d.totient := by
     exact_mod_cast Nat.totient_pos.mpr (show 0 < d by have := (hD d hd).1; omega)
   have hp := mul_le_mul_of_nonneg_left (hAP d hd)
     (show 0 ≤ ((X / K : ℕ) : ℝ) * d.totient by positivity)
   have hq' := mul_le_mul_of_nonneg_right hq
     (show 0 ≤ (X : ℝ) / (2 * Real.log X) by positivity)
   calc
     (X : ℝ) ^ 2 / (4 * K * Real.log X) =
         (X / (2 * K)) * (X / (2 * Real.log X)) := by ring
     _ ≤ ((X / K : ℕ) : ℝ) * (X / (2 * Real.log X)) := hq'
     _ = ((X / K : ℕ) : ℝ) * d.totient *
         (X / (2 * d.totient * Real.log X)) := by field_simp
     _ ≤ _ := hp
 have hsum := Finset.sum_le_sum (fun d hd => hterm d hd)
 simp only [Finset.sum_const, nsmul_eq_mul] at hsum
 have hfirst : ((X * X / K : ℕ) : ℝ) * C ≤ (X : ℝ) ^ 2 / K * C := by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg C)
   apply (le_div_iff₀ hKR).mpr
   have hn : (X * X / K) * K ≤ X * X := Nat.div_mul_le_self _ _
   have hn' : (X * X / K) * K ≤ X ^ 2 := by simpa only [pow_two] using hn
   exact_mod_cast hn'
 have hstrict : (X : ℝ) ^ 2 / K * C <
     (D.card : ℝ) * ((X : ℝ) ^ 2 / (4 * K * Real.log X)) := by
   have hh := mul_lt_mul_of_pos_right hlarge
     (show 0 < (X : ℝ) ^ 2 / (4 * K * Real.log X) by positivity)
   convert hh using 1
   field_simp
 have hcountR : ((X * X / K : ℕ) : ℝ) * C <
     ∑ d ∈ D, ((X / K : ℕ) : ℝ) * d.totient * (primesOneMod X d).card :=
   (hfirst.trans_lt hstrict).trans_le hsum
 apply shifted_prime_spike_of_progression_counts K X C D hK hD
 exact_mod_cast hcountR
end E

namespace E
def primeSubsetProducts (Y r : ℕ) : Finset ℕ :=
 ((Nat.primesLE Y).powersetCard r).image (fun s => ∏ p ∈ s, p)
theorem prime_product_injective (Y : ℕ) :
   Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ((Nat.primesLE Y).powerset : Set (Finset ℕ)) := by
 intro s hs t ht heq
 have hsP : ∀ p ∈ s, p.Prime := fun p hp =>
   Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp hs) hp)
 have htP : ∀ p ∈ t, p.Prime := fun p hp =>
   Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)
 have h := congrArg Nat.primeFactors heq
 simpa only [Nat.primeFactors_prod hsP, Nat.primeFactors_prod htP] using h
theorem prime_subset_products_card (Y r : ℕ) :
   (primeSubsetProducts Y r).card = (Nat.primesLE Y).card.choose r := by
 rw [primeSubsetProducts, Finset.card_image_of_injOn]
 · exact Finset.card_powersetCard r (Nat.primesLE Y)
 · intro s hs t ht heq
   exact prime_product_injective Y
     (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1)
     (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1) heq
theorem prime_subset_products_valid (Y r : ℕ) (hr : 0 < r) :
   ∀ d ∈ primeSubsetProducts Y r,
     2 ≤ d ∧ d ∣ primorial Y ∧ d ≤ Y ^ r := by
 intro d hd
 obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
 obtain ⟨hsY, hsr⟩ := Finset.mem_powersetCard.mp hs
 have hsP : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hsY hp)
 have hspos : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
 have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
 obtain ⟨p, hp⟩ := hsne
 have hpdiv : p ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q => q) hp
 refine ⟨(hsP p hp).two_le.trans (Nat.le_of_dvd hspos hpdiv), ?_, ?_⟩
 · rw [primorial_eq_prod_primesLE]
   exact Finset.prod_dvd_prod_of_subset s (Nat.primesLE Y) (fun p => p) hsY
 · calc
     (∏ p ∈ s, p) ≤ ∏ _p ∈ s, Y := Finset.prod_le_prod (fun p hp =>
       (Nat.mem_primesLE.mp (hsY hp)).1)
     _ = Y ^ r := by rw [Finset.prod_const, hsr]
theorem choose_lower_half (n r : ℕ) (h : 2 * r ≤ n) :
   (n : ℝ) ^ r / (2 ^ r * r.factorial) ≤ (n.choose r : ℝ) := by
 have hs : (n : ℝ) / 2 ≤ (n + 1 - r : ℕ) := by
   have he : n ≤ 2 * (n + 1 - r) := by omega
   have heR : (n : ℝ) ≤ 2 * (n + 1 - r : ℕ) := by exact_mod_cast he
   linarith
 calc
   (n : ℝ) ^ r / (2 ^ r * r.factorial) = ((n : ℝ) / 2) ^ r / r.factorial := by
     rw [div_pow]
     ring
   _ ≤ ((n + 1 - r : ℕ) : ℝ) ^ r / r.factorial :=
     div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs r) (by positivity)
   _ ≤ (n.choose r : ℝ) := Nat.pow_le_choose r n
theorem prime_count_sqrt_lower (Y : ℕ) (hY : 16384 ≤ Y) :
   Real.sqrt (Y : ℝ) ≤ (Nat.primesLE Y).card := by
 have hYR : (16384 : ℝ) ≤ Y := by exact_mod_cast hY
 have htheta := prime_theta_half_large Y hY
 have hpi := Chebyshev.theta_le_pi_mul_log Y
 have hlog := log_le_sqrt_large hYR
 have hs0 := Real.sqrt_nonneg (Y : ℝ)
 have hs2 := Real.sq_sqrt (Nat.cast_nonneg Y)
 have hc0 : (0 : ℝ) ≤ Nat.primeCounting Y := Nat.cast_nonneg _
 by_contra h
 have hcard : (Nat.primesLE Y).card = Nat.primeCounting Y := by
   exact Nat.primesLE_card_eq_primeCounting Y
 rw [hcard] at h
 have hc : (Nat.primeCounting Y : ℝ) ≤ Real.sqrt (Y : ℝ) := le_of_lt (lt_of_not_ge h)
 have h1 := mul_le_mul_of_nonneg_left hlog hc0
 have h2 := mul_le_mul_of_nonneg_right hc hs0
 nlinarith only [htheta, hpi, h1, h2, hs2, hYR]
end E

namespace E
def primeProgressionScale (Y : ℕ) : ℕ := 4 ^ (Y + 1)
theorem prime_progression_scale_twice_primorial (Y : ℕ) :
   2 * primorial Y ≤ primeProgressionScale Y := by
 have hp := primorial_le_four_pow Y
 unfold primeProgressionScale
 rw [pow_succ]
 omega
theorem prime_progression_scale_ge (Y : ℕ) : Y ≤ primeProgressionScale Y := by
 have hp : Y ≤ primorial Y := le_primorial_self
 have hx := prime_progression_scale_twice_primorial Y
 omega
theorem log_prime_progression_scale (Y : ℕ) :
   Real.log (primeProgressionScale Y : ℝ) = ((Y : ℝ) + 1) * Real.log 4 := by
 simp only [primeProgressionScale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add,
   Nat.cast_one]
theorem log_prime_progression_scale_bounds (Y : ℕ) (hY : 1 ≤ Y) :
   (Y : ℝ) ≤ Real.log (primeProgressionScale Y : ℝ) ∧
     Real.log (primeProgressionScale Y : ℝ) ≤ 4 * Y := by
 have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
 have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
   rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
   norm_num
 have hl2 := log_two_profile_bounds
 rw [log_prime_progression_scale, hl4]
 constructor <;> nlinarith
theorem prime_subset_products_twenty_four_lower (Y : ℕ) (hY : 16384 ≤ Y) :
   (Y : ℝ) ^ 12 / (2 ^ 24 * (Nat.factorial 24 : ℝ)) ≤
     (primeSubsetProducts Y 24).card := by
 have hpi := prime_count_sqrt_lower Y hY
 have hs2 := Real.sq_sqrt (Nat.cast_nonneg Y)
 have hs0 := Real.sqrt_nonneg (Y : ℝ)
 have hYR : (16384 : ℝ) ≤ Y := by exact_mod_cast hY
 have hs : 128 ≤ Real.sqrt (Y : ℝ) := by nlinarith
 have hpc : 48 ≤ (Nat.primesLE Y).card := by
   have hh : (48 : ℝ) ≤ (Nat.primesLE Y).card := by linarith
   exact_mod_cast hh
 have hpow := pow_le_pow_left₀ hs0 hpi 24
 have hsq : Real.sqrt (Y : ℝ) ^ 24 = (Y : ℝ) ^ 12 := by
   calc
     Real.sqrt (Y : ℝ) ^ 24 = (Real.sqrt (Y : ℝ) ^ 2) ^ 12 := by rw [← pow_mul]
     _ = (Y : ℝ) ^ 12 := by rw [hs2]
 rw [hsq] at hpow
 rw [prime_subset_products_card]
 exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
   (choose_lower_half (Nat.primesLE Y).card 24 (by omega))
end E

namespace E
open Filter OAI.LargePrimeGaps
open scoped Topology
def shiftedPrimeCountingConstant : ℕ := 16 * 32768 * 32 ^ 8 * (2 ^ 24 * Nat.factorial 24)
theorem prime_subset_products_dominate (Y : ℕ) (hY : 16384 ≤ Y)
   (hbig : shiftedPrimeCountingConstant < Y) :
   4 * ((32768 * (32 * Y) ^ 8 : ℕ) : ℝ) * Real.log (primeProgressionScale Y : ℝ) <
     (primeSubsetProducts Y 24).card := by
 let D : ℝ := 2 ^ 24 * (Nat.factorial 24 : ℝ)
 let A : ℝ := 16 * 32768 * 32 ^ 8
 have hD : 0 < D := by dsimp [D]; positivity
 have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
 have hY0 : (0 : ℝ) < Y := by linarith
 have hbigR : A * D < (Y : ℝ) := by
   dsimp only [A, D]
   unfold shiftedPrimeCountingConstant at hbig
   exact_mod_cast hbig
 have h3 : A * D < (Y : ℝ) ^ 3 := hbigR.trans_le (le_self_pow₀ hY1 (by decide))
 have hp := mul_lt_mul_of_pos_right h3 (pow_pos hY0 9)
 have h12 : A * (Y : ℝ) ^ 9 < (Y : ℝ) ^ 12 / D := by
   apply (lt_div_iff₀ hD).mpr
   convert hp using 1 <;> ring
 have hlog := (log_prime_progression_scale_bounds Y (by omega)).2
 calc
   4 * ((32768 * (32 * Y) ^ 8 : ℕ) : ℝ) * Real.log (primeProgressionScale Y : ℝ) ≤
       4 * ((32768 * (32 * Y) ^ 8 : ℕ) : ℝ) * (4 * Y) := by gcongr
   _ = A * (Y : ℝ) ^ 9 := by dsimp [A]; push_cast; ring
   _ < (Y : ℝ) ^ 12 / D := h12
   _ ≤ (primeSubsetProducts Y 24).card := prime_subset_products_twenty_four_lower Y hY
theorem shifted_prime_requirement_below_scale (Y n : ℕ) (hY : 8 ≤ Y)
   (hn : Y ≤ n) (hupper : n ≤ primeProgressionScale Y * primeProgressionScale Y) :
   32768 * logScale (2 * (n + 1)) ^ 8 ≤ ((32768 * (32 * Y) ^ 8 : ℕ) : ℝ) := by
 have hY1 : 1 ≤ Y := by omega
 have hXpos : 0 < primeProgressionScale Y := by unfold primeProgressionScale; positivity
 have hXR : (0 : ℝ) < primeProgressionScale Y := by exact_mod_cast hXpos
 have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
 have hnu : (n : ℝ) ≤ (primeProgressionScale Y : ℝ) * primeProgressionScale Y := by
   exact_mod_cast hupper
 have hl := Real.log_le_log hnR hnu
 rw [Real.log_mul hXR.ne' hXR.ne'] at hl
 have hlogX := (log_prime_progression_scale_bounds Y hY1).2
 have hscale := doubled_logScale_le n (by omega)
 have htotal : logScale (2 * (n + 1)) ≤ 32 * Y := by linarith
 have hs0 : 0 ≤ logScale (2 * (n + 1)) :=
   (show (0 : ℝ) ≤ 1 by norm_num).trans (logScale_ge_one _ (by omega))
 have hp := pow_le_pow_left₀ hs0 htotal 8
 have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 32768 by norm_num)
 exact_mod_cast hm
theorem shifted_prime_abundance_of_bombieri_vinogradov (hbv : BombieriVinogradov) :
   ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧
     32768 * logScale (2 * (n + 1)) ^ 8 ≤ (shiftedPrimes n).card := by
 obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_prime_progression_lower hbv)
 intro B
 let Y := max 16384 (max B (max N (shiftedPrimeCountingConstant + 1)))
 have hY : 16384 ≤ Y := le_max_left _ _
 have hYB : B ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
 have hYN : N ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
 have hbig : shiftedPrimeCountingConstant < Y := by dsimp [Y]; omega
 let X := primeProgressionScale Y
 let K := primorial Y
 let D := primeSubsetProducts Y 24
 let C := 32768 * (32 * Y) ^ 8
 have hK : 0 < K := primorial_pos Y
 have hYX : Y ≤ X := prime_progression_scale_ge Y
 have hX : 2 * K ≤ X := prime_progression_scale_twice_primorial Y
 have hD : ∀ d ∈ D, 2 ≤ d ∧ d ∣ K := by
   intro d hd
   have h := prime_subset_products_valid Y 24 (by decide) d hd
   exact ⟨h.1, h.2.1⟩
 have hAP : ∀ d ∈ D, (X : ℝ) / (2 * d.totient * Real.log X) ≤ (primesOneMod X d).card := by
   intro d hd
   apply hN X (hYN.trans hYX) d (hD d hd).1
   have hdY := (prime_subset_products_valid Y 24 (by decide) d hd).2.2
   have hlog := (log_prime_progression_scale_bounds Y (by omega)).1
   exact (show (d : ℝ) ≤ (Y : ℝ) ^ 24 by exact_mod_cast hdY).trans
     (pow_le_pow_left₀ (Nat.cast_nonneg Y) hlog 24)
 obtain ⟨n, hKn, hnX, _hdiv, hCn⟩ := shifted_prime_spike_of_many_progressions K X C D
   hK hX hD hAP (prime_subset_products_dominate Y hY hbig)
 have hYn : Y ≤ n := (show Y ≤ K from le_primorial_self).trans hKn
 refine ⟨n, hYB.trans hYn, by omega, ?_⟩
 have hc := shifted_prime_requirement_below_scale Y n (by omega) hYn hnX
 exact hc.trans (by exact_mod_cast hCn.le)
end E

namespace E
theorem intended_of_bombieri_vinogradov (hbv : OAI.LargePrimeGaps.BombieriVinogradov) :
   IntendedStatement :=
 intended_of_many_shifted_primes (shifted_prime_abundance_of_bombieri_vinogradov hbv)
end E

namespace E
theorem shifted_prime_abundance_proved :
   ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧
     32768 * logScale (2 * (n + 1)) ^ 8 ≤ (shiftedPrimes n).card :=
 shifted_prime_abundance_of_bombieri_vinogradov OAI.LargePrimeGaps.roughFifthBV
theorem erdos_345 : IntendedStatement :=
 intended_of_many_shifted_primes shifted_prime_abundance_proved
end E

namespace Conjectures.Erdos.P345_aux

def thr (k : ℕ) : Set ℕ :=
  {m : ℕ | ∀ x ≥ m, ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ x = ∑ b ∈ B, b^k}

theorem rep_iff (k : ℕ) (hk : 0 < k) (x : ℕ) :
    (∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ x = ∑ b ∈ B, b^k) ↔ x ∈ E.subsetSums (E.kthPowers k) := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.image (fun b => b ^ k), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact ⟨b, hB b hb, rfl⟩
    · have hinj : Set.InjOn (fun b : ℕ => b ^ k) (B : Set ℕ) := by
        intro b₁ _ b₂ _ h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hk)))
        · exact absurd h.symm (Nat.ne_of_lt (Nat.pow_lt_pow_left hgt (Nat.ne_of_gt hk)))
      exact (Finset.sum_image (f := fun y => y) hinj).symm
  · rintro ⟨B', hB', rfl⟩
    classical
    let g : ℕ → ℕ := fun y => if h : ∃ n : ℕ, 0 < n ∧ n ^ k = y then Classical.choose h else 0
    have hg : ∀ y ∈ B', 0 < g y ∧ (g y) ^ k = y := by
      intro y hy
      have hex : ∃ n : ℕ, 0 < n ∧ n ^ k = y := hB' hy
      have h1 : g y = Classical.choose hex := dif_pos hex
      have h2 := Classical.choose_spec hex
      exact ⟨by rw [h1]; exact h2.1, by rw [h1]; exact h2.2⟩
    refine ⟨B'.image g, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      exact (hg y hy).1
    · have hinj : Set.InjOn g (B' : Set ℕ) := by
        intro y₁ hy₁ y₂ hy₂ h
        rw [← (hg y₁ hy₁).2, ← (hg y₂ hy₂).2, h]
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun y hy => (hg y hy).2.symm)

theorem thr_eq (k : ℕ) (hk : 0 < k) : thr k = E.thresholds (E.kthPowers k) := by
  ext m
  simp only [thr, E.thresholds, Set.mem_setOf_eq]
  constructor <;> intro h x hx
  · exact (rep_iff k hk x).mp (h x hx)
  · exact (rep_iff k hk x).mpr (h x hx)

theorem main :
    (
    open scoped Classical in
    letI := Classical.propDecidable;
    open Filter in
    let thresholds (k : ℕ) := {m : ℕ | ∀ x ≥ m, ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ x = ∑ b ∈ B, b^k};
    {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds k) a ∧ IsLeast (thresholds (k+1)) b ∧ b < a}.Infinite
    ) := by
  have h := E.erdos_345
  have hset : {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thr k) a ∧ IsLeast (thr (k+1)) b ∧ b < a} =
      {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (E.thresholds (E.kthPowers k)) a ∧
        IsLeast (E.thresholds (E.kthPowers (k + 1))) b ∧ b < a} := by
    ext k
    simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨hk, a, b, ha, hb, hlt⟩
    · exact ⟨hk, a, b, by rw [← thr_eq k hk]; exact ha,
        by rw [← thr_eq (k+1) (Nat.succ_pos k)]; exact hb, hlt⟩
    · exact ⟨hk, a, b, by rw [thr_eq k hk]; exact ha,
        by rw [thr_eq (k+1) (Nat.succ_pos k)]; exact hb, hlt⟩
  change {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thr k) a ∧ IsLeast (thr (k+1)) b ∧ b < a}.Infinite
  rw [hset]
  exact h

end Conjectures.Erdos.P345_aux

theorem Conjectures.Erdos.P345 :
    (
    open scoped Classical in
    letI := Classical.propDecidable;
    open Filter in
    let thresholds (k : ℕ) := {m : ℕ | ∀ x ≥ m, ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ x = ∑ b ∈ B, b^k};
    {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds k) a ∧ IsLeast (thresholds (k+1)) b ∧ b < a}.Infinite
    ) := Conjectures.Erdos.P345_aux.main
