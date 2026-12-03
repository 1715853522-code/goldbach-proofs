import Mathlib
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-
Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer.

Exact algebraic minima for Erdős Problem 1131.
The exact-minimum construction, exposition, and formalization are attributed
equally to the four authors. AI assistance is acknowledged in AUTHORS.md.

The asymptotic modules and mathematical exposition derive from
https://github.com/seanm27lol/erdos-1131-lean
at commit 31574acf09ae50430c08da92288800fe7d26c7fd under Apache-2.0.
The original mathematical result and formalization retain upstream credit.

Modification statement: this assembled maintenance port changes module
boundaries, dependency-header handling, and target compatibility only as
needed. It is derived from
https://github.com/Ghuffy1/erdos-1131-exact-minimum
at revision 85bd4c4dc7c99de780b7fc7e4a657d0e2b60c473.

The repository NOTICE, LICENSE, THIRD_PARTY.md, AUTHORS.md, and provenance
records are copied or retained alongside this scratch artifact.
Proof-assistant and Mathlib dependencies retain their own notices and licenses.
-/

section Assembled_Erdos1131Full
                                                                                        
                                                              
                                                                          
                                                 
                                                                                            
  

















































                                        
section PrivateSource_QuadraticSurjection

                                                                             

open Module

noncomputable section

namespace Erdos1131

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
  [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N]

theorem sigPos_comp_le (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) :
    sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨V, hdim, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hinj : Function.Injective (f.domRestrict V) := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    have hp := hpos (x - y) hne
    have hz : f (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    simpa [QuadraticMap.restrict_apply, QuadraticMap.comp_apply, hz] using hp
  have htarget : (Q.restrict (LinearMap.range (f.domRestrict V))).PosDef := by
    rintro ⟨y, x, rfl⟩ hy
    have hx : x ≠ 0 := by
      intro hx
      subst x
      simp at hy
    simpa only [QuadraticMap.restrict_apply, QuadraticMap.comp_apply,
      LinearMap.domRestrict_apply] using hpos x hx
  calc
    sigPos (Q.comp f) = Module.finrank ℝ V := hdim.symm
    _ = Module.finrank ℝ (LinearMap.range (f.domRestrict V)) :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ sigPos Q := le_sigPos_of_posDef Q htarget

theorem sigPos_comp_surjective (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N)
    (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  apply le_antisymm (sigPos_comp_le Q f)
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hcomp : (Q.comp f).comp g = Q := by
    ext x
    simp only [QuadraticMap.comp_apply]
    exact congrArg Q (LinearMap.congr_fun hg x)
  have h := sigPos_comp_le (Q.comp f) g
  rwa [hcomp] at h

theorem sigNeg_comp_surjective (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N)
    (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  have hneg : (-Q).comp f = -(Q.comp f) := by
    ext x
    rfl
  simpa only [sigNeg, hneg] using sigPos_comp_surjective (-Q) f hf

end Erdos1131


end
end PrivateSource_QuadraticSurjection


                                        
section PrivateSource_QuadraticContinuity

                                                                              

open Filter
open scoped Topology

noncomputable section

namespace Erdos1131

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem posDef_eventually (Q : X → QuadraticForm ℝ E)
    (hQ : Continuous (fun z : X × E => Q z.fst z.snd)) {x₀ : X}
    (hpos : (Q x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (Q x).PosDef := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hunit : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < Q x v := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvne : v ≠ 0 := by
      intro hz
      simp [hz] at hv
    exact (isOpen_lt continuous_const hQ).mem_nhds (hpos v hvne)
  filter_upwards [hunit] with x hx
  intro v hv
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : E) 1 := by
    simp [u, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, hnorm]
  have hscale : ‖v‖ • u = v := by
    simp [u, smul_smul, hnorm]
  rw [← hscale, QuadraticMap.map_smul]
  exact smul_pos (mul_pos hnormpos hnormpos) (hx u hu)

theorem sigPos_eventually_ge (Q : X → QuadraticForm ℝ E)
    (hQ : Continuous (fun z : X × E => Q z.fst z.snd)) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, sigPos (Q x₀) ≤ sigPos (Q x) := by
  obtain ⟨V, hdim, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q x₀)
  have hrestrict : Continuous (fun z : X × V => (Q z.fst).restrict V z.snd) := by
    exact hQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hp := posDef_eventually (fun x => (Q x).restrict V) hrestrict hpos
  filter_upwards [hp] with x hx
  rw [← hdim]
  exact le_sigPos_of_posDef (Q x) hx

theorem sigNeg_eventually_ge (Q : X → QuadraticForm ℝ E)
    (hQ : Continuous (fun z : X × E => Q z.fst z.snd)) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, sigNeg (Q x₀) ≤ sigNeg (Q x) := by
  have hneg : Continuous (fun z : X × E => (-Q z.fst) z.snd) := hQ.neg
  exact sigPos_eventually_ge (fun x => -Q x) hneg x₀

end Erdos1131


end
end PrivateSource_QuadraticContinuity


                                     
section PrivateSource_BoundedMonomials

                                                                               

open scoped BigOperators

noncomputable section

namespace Erdos1131

abbrev BoundedIndex (k d : ℕ) := Fin k → Fin (d + 1)

def boundedExponent {k d : ℕ} (a : BoundedIndex k d) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem boundedExponent_apply {k d : ℕ} (a : BoundedIndex k d) (i : Fin k) :
    boundedExponent a i = (a i).val := by
  simp [boundedExponent]

theorem boundedExponent_injective (k d : ℕ) :
    Function.Injective (boundedExponent (k := k) (d := d)) := by
  intro a b hab
  funext i
  apply Fin.ext
  have h := congrArg (fun f : Fin k →₀ ℕ => f i) hab
  simpa only [boundedExponent_apply] using h

theorem boundedExponent_le {k d : ℕ} (a : BoundedIndex k d) (i : Fin k) :
    boundedExponent a i ≤ d := by
  rw [boundedExponent_apply]
  exact Nat.le_of_lt_succ (a i).isLt

theorem exists_boundedIndex {k d : ℕ} (a : Fin k →₀ ℕ) (ha : ∀ i, a i ≤ d) :
    ∃ b : BoundedIndex k d, boundedExponent b = a := by
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, ?_⟩
  ext i
  simp only [boundedExponent_apply]

theorem card_boundedIndex (k d : ℕ) : Fintype.card (BoundedIndex k d) = (d + 1) ^ k := by
  simp only [BoundedIndex, Fintype.card_fun, Fintype.card_fin]

def boundedMonomial {R : Type*} [CommRing R] {k d : ℕ} (a : BoundedIndex k d) :
    MvPolynomial (Fin k) R := MvPolynomial.monomial (boundedExponent a) 1

theorem boundedMonomials_linearIndependent (R : Type*) [CommRing R] (k d : ℕ) :
    LinearIndependent R (boundedMonomial (R := R) (k := k) (d := d)) := by
  change LinearIndependent R
    (fun a : BoundedIndex k d => (MvPolynomial.basisMonomials (Fin k) R) (boundedExponent a))
  exact (MvPolynomial.basisMonomials (Fin k) R).linearIndependent.comp
    boundedExponent (boundedExponent_injective k d)

theorem boundedMonomial_coeff {R : Type*} [CommRing R] {k d : ℕ}
    (a b : BoundedIndex k d) :
    (boundedMonomial (R := R) b).coeff (boundedExponent a) =
      if a = b then 1 else 0 := by
  classical
  simp only [boundedMonomial, MvPolynomial.coeff_monomial,
    (boundedExponent_injective k d).eq_iff, eq_comm]

end Erdos1131


end
end PrivateSource_BoundedMonomials


                                      
section PrivateSource_MonomialReduction

                                                                                   

open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

def LowerDegree {R : Type*} [CommRing R] {k : ℕ} (m : ℕ)
    (tails : Fin k → MvPolynomial (Fin k) R) : Prop :=
  ∀ i a, a ∈ (tails i).support → a.degree < m

theorem replacement_degree_lt {k m : ℕ} {a b : Fin k →₀ ℕ} {i : Fin k}
    (hi : m ≤ a i) (hb : b.degree < m) :
    (a - Finsupp.single i m + b).degree < a.degree := by
  have hsingle : Finsupp.single i m ≤ a := Finsupp.single_le_iff.mpr hi
  have hsum : (a - Finsupp.single i m).degree + m = a.degree := by
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
    simpa only [map_add, Finsupp.degree_single] using h
  rw [map_add]
  omega

noncomputable def normalMonomial {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) : MvPolynomial (Fin k) R := by
  classical
  exact if h : ∃ i, m ≤ a i then
    ∑ b : (tails h.choose).support,
      MvPolynomial.C ((tails h.choose).coeff b.val) *
        normalMonomial tails htails (a - Finsupp.single h.choose m + b.val)
  else MvPolynomial.monomial a 1
termination_by a.degree
decreasing_by
  exact replacement_degree_lt h.choose_spec (htails h.choose b.val b.property)

theorem normalMonomial_of_bounded {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (ha : ∀ i, a i < m) :
    normalMonomial tails htails a = MvPolynomial.monomial a 1 := by
  have hnot : ¬ ∃ i, m ≤ a i := by
    rintro ⟨i, hi⟩
    exact (not_le_of_gt (ha i)) hi
  rw [normalMonomial, dite_eq_right hnot]

def normalForm {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    MvPolynomial (Fin k) R →ₗ[R] MvPolynomial (Fin k) R :=
  (MvPolynomial.basisMonomials (Fin k) R).constr R (normalMonomial tails htails)

theorem normalForm_monomial_one {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) :
    normalForm tails htails (MvPolynomial.monomial a 1) = normalMonomial tails htails a := by
  exact (MvPolynomial.basisMonomials (Fin k) R).constr_basis R (normalMonomial tails htails) a

theorem normalForm_boundedMonomial {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Erdos1131.BoundedIndex k (m - 1)) :
    normalForm tails htails (Erdos1131.boundedMonomial a) = Erdos1131.boundedMonomial a := by
  rw [Erdos1131.boundedMonomial, normalForm_monomial_one]
  apply normalMonomial_of_bounded
  intro i
  have hi := Erdos1131.boundedExponent_le a i
  omega

theorem normalForm_monomial {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (coefficient : R) :
    normalForm tails htails (MvPolynomial.monomial a coefficient) =
      MvPolynomial.C coefficient * normalMonomial tails htails a := by
  have hmonomial : MvPolynomial.monomial a coefficient =
      coefficient • (MvPolynomial.monomial a 1 : MvPolynomial (Fin k) R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmonomial, map_smul, normalForm_monomial_one, MvPolynomial.C_mul']

def normalSpace (R : Type*) [CommRing R] (k m : ℕ) : Submodule R (MvPolynomial (Fin k) R) :=
  Submodule.span R (Set.range (Erdos1131.boundedMonomial (R := R) (k := k) (d := m - 1)))

theorem normalMonomial_mem {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) : normalMonomial tails htails a ∈ normalSpace R k m := by
  classical
  rw [normalMonomial]
  split_ifs with h
  · apply Submodule.sum_mem
    intro b hb
    rw [MvPolynomial.C_mul']
    apply Submodule.smul_mem
    exact normalMonomial_mem hm tails htails (a - Finsupp.single h.choose m + b.val)
  · have hbounded : ∀ i, a i ≤ m - 1 := by
      intro i
      have hi : ¬ m ≤ a i := fun hi => h ⟨i, hi⟩
      omega
    obtain ⟨b, hb⟩ := Erdos1131.exists_boundedIndex a hbounded
    apply Submodule.subset_span
    exact ⟨b, by simp only [Erdos1131.boundedMonomial, hb]⟩
termination_by a.degree
decreasing_by
  exact replacement_degree_lt h.choose_spec (htails h.choose b.val b.property)

theorem normalForm_mem {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) : normalForm tails htails p ∈ normalSpace R k m := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | monomial a coefficient =>
    rw [normalForm_monomial, MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (normalMonomial_mem hm tails htails a)

theorem normalForm_eq_self_of_mem {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    {p : MvPolynomial (Fin k) R} (hp : p ∈ normalSpace R k m) :
    normalForm tails htails p = p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact normalForm_boundedMonomial hm tails htails a
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq]
  | smul coefficient p hp ih => simp only [map_smul, ih]

theorem normalForm_idempotent {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) :
    normalForm tails htails (normalForm tails htails p) = normalForm tails htails p :=
  normalForm_eq_self_of_mem hm tails htails (normalForm_mem hm tails htails p)

theorem normalForm_monomial_mul {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    normalForm tails htails (MvPolynomial.monomial a 1 * p) =
      ∑ b ∈ p.support, MvPolynomial.C (p.coeff b) * normalMonomial tails htails (a + b) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [MvPolynomial.monomial_mul_monomial, one_mul, normalForm_monomial]

theorem normalMonomial_step {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (h : ∃ i, m ≤ a i) :
    normalMonomial tails htails a =
      normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single h.choose m) 1 * tails h.choose) := by
  rw [normalMonomial, dite_eq_left h, normalForm_monomial_mul]
  exact Finset.sum_coe_sort (tails h.choose).support
    (fun b : Fin k →₀ ℕ => MvPolynomial.C ((tails h.choose).coeff b) *
      normalMonomial tails htails (a - Finsupp.single h.choose m + b))

theorem removed_coordinate_ge {k m : ℕ} {a b : Fin k →₀ ℕ} {i j : Fin k}
    (hj : m ≤ a j) (hij : i ≠ j) : m ≤ (a - Finsupp.single i m + b) j := by
  simp [Finsupp.sub_apply, Finsupp.add_apply, hij, hij.symm]
  omega

theorem subtract_after_add {k m : ℕ} {a b : Fin k →₀ ℕ} {i j : Fin k}
    (hj : m ≤ a j) (hij : i ≠ j) :
    (a - Finsupp.single i m + b) - Finsupp.single j m =
      (a - Finsupp.single i m - Finsupp.single j m) + b := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finsupp.sub_apply, Finsupp.add_apply, hij, hij.symm]
  · by_cases hxj : x = j
    · subst x
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
      simp [hij, hij.symm]
      omega
    · simp [Finsupp.sub_apply, Finsupp.add_apply, hxi, hxj, Ne.symm hxi, Ne.symm hxj]

theorem subtract_comm {k m : ℕ} (a : Fin k →₀ ℕ) (i j : Fin k) :
    a - Finsupp.single i m - Finsupp.single j m =
      a - Finsupp.single j m - Finsupp.single i m := by
  ext x
  change a x - (Finsupp.single i m) x - (Finsupp.single j m) x =
    a x - (Finsupp.single j m) x - (Finsupp.single i m) x
  omega

end Erdos1131.MonomialReduction


end
end PrivateSource_MonomialReduction


                                       
section PrivateSource_MonomialConfluence

                                                             

open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem expand_two_reductions {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ)
    (ih : ∀ b, b.degree < a.degree → ∀ i, m ≤ b i →
      normalMonomial tails htails b =
        normalForm tails htails (MvPolynomial.monomial (b - Finsupp.single i m) 1 * tails i))
    (i j : Fin k) (hi : m ≤ a i) (hj : m ≤ a j) (hij : i ≠ j) :
    normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single i m) 1 * tails i) =
      ∑ b ∈ (tails i).support, ∑ c ∈ (tails j).support,
        MvPolynomial.C ((tails i).coeff b) * MvPolynomial.C ((tails j).coeff c) *
          normalMonomial tails htails (a - Finsupp.single i m - Finsupp.single j m + b + c) := by
  rw [normalForm_monomial_mul]
  apply Finset.sum_congr rfl
  intro b hb
  have hsmall := replacement_degree_lt hi (htails i b hb)
  have hlarge := removed_coordinate_ge (b := b) hj hij
  rw [ih (a - Finsupp.single i m + b) hsmall j hlarge,
    subtract_after_add hj hij, normalForm_monomial_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem normalMonomial_rule {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (i : Fin k) (hi : m ≤ a i) :
    normalMonomial tails htails a =
      normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single i m) 1 * tails i) := by
  classical
  have h : ∃ j, m ≤ a j := ⟨i, hi⟩
  let j := h.choose
  have hj : m ≤ a j := h.choose_spec
  have hstep := normalMonomial_step tails htails a h
  change normalMonomial tails htails a =
    normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single j m) 1 * tails j) at hstep
  by_cases hij : i = j
  · rw [hij]
    exact hstep
  · have ih (b : Fin k →₀ ℕ) (hb : b.degree < a.degree) (index : Fin k) (hindex : m ≤ b index) :
        normalMonomial tails htails b =
          normalForm tails htails (MvPolynomial.monomial (b - Finsupp.single index m) 1 * tails index) :=
      normalMonomial_rule tails htails b index hindex
    calc
      normalMonomial tails htails a =
          normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single j m) 1 * tails j) := hstep
      _ = ∑ b ∈ (tails j).support, ∑ c ∈ (tails i).support,
          MvPolynomial.C ((tails j).coeff b) * MvPolynomial.C ((tails i).coeff c) *
            normalMonomial tails htails (a - Finsupp.single j m - Finsupp.single i m + b + c) :=
        expand_two_reductions tails htails a ih j i hj hi (Ne.symm hij)
      _ = ∑ c ∈ (tails i).support, ∑ b ∈ (tails j).support,
          MvPolynomial.C ((tails i).coeff c) * MvPolynomial.C ((tails j).coeff b) *
            normalMonomial tails htails (a - Finsupp.single i m - Finsupp.single j m + c + b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c hc
        apply Finset.sum_congr rfl
        intro b hb
        rw [subtract_comm a j i]
        have hexponent : a - Finsupp.single i m - Finsupp.single j m + b + c =
            a - Finsupp.single i m - Finsupp.single j m + c + b :=
          (add_right_comm _ b c)
        rw [hexponent]
        ring
      _ = normalForm tails htails (MvPolynomial.monomial (a - Finsupp.single i m) 1 * tails i) :=
        (expand_two_reductions tails htails a ih i j hi hj hij).symm
termination_by a.degree
decreasing_by exact hb

end Erdos1131.MonomialReduction


end
end PrivateSource_MonomialConfluence


                                     
section PrivateSource_MonomialQuotient

                                                                        

open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

def relation {R : Type*} [CommRing R] {k : ℕ} (m : ℕ)
    (tails : Fin k → MvPolynomial (Fin k) R) (i : Fin k) : MvPolynomial (Fin k) R :=
  MvPolynomial.X i ^ m - tails i

def relationIdeal {R : Type*} [CommRing R] {k : ℕ} (m : ℕ)
    (tails : Fin k → MvPolynomial (Fin k) R) : Ideal (MvPolynomial (Fin k) R) :=
  Ideal.span (Set.range (relation m tails))

abbrev RelationQuotient {R : Type*} [CommRing R] {k : ℕ} (m : ℕ)
    (tails : Fin k → MvPolynomial (Fin k) R) :=
  (MvPolynomial (Fin k) R) ⧸ relationIdeal m tails

theorem normalForm_monomial_mul_relation {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) (i : Fin k) :
    normalForm tails htails (MvPolynomial.monomial a 1 * relation m tails i) = 0 := by
  unfold relation
  rw [mul_sub, map_sub, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, normalForm_monomial_one]
  apply sub_eq_zero.mpr
  have hi : m ≤ (a + Finsupp.single i m) i := by simp
  have h := normalMonomial_rule tails htails (a + Finsupp.single i m) i hi
  simpa only [add_tsub_cancel_right] using h

theorem normalForm_mul_relation {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) (i : Fin k) :
    normalForm tails htails (p * relation m tails i) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_zero]
  | monomial a coefficient =>
    have hmonomial : MvPolynomial.monomial a coefficient =
        coefficient • (MvPolynomial.monomial a 1 : MvPolynomial (Fin k) R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmonomial, smul_mul_assoc, map_smul, normalForm_monomial_mul_relation, smul_zero]

theorem normalForm_zero_of_mem_ideal {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    {p : MvPolynomial (Fin k) R} (hp : p ∈ relationIdeal m tails) :
    normalForm tails htails p = 0 := by
  change p ∈ Ideal.span (Set.range (relation m tails)) at hp
  obtain ⟨coefficients, hcoefficients⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [← hcoefficients, map_sum]
  exact Finset.sum_eq_zero (fun i hi => normalForm_mul_relation tails htails (coefficients i) i)

def quotientNormalForm {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    RelationQuotient m tails →ₗ[R] MvPolynomial (Fin k) R :=
  ((relationIdeal m tails).restrictScalars R).liftQ (normalForm tails htails)
    (fun p hp => normalForm_zero_of_mem_ideal tails htails hp) |>.comp
      (Submodule.Quotient.restrictScalarsEquiv R (relationIdeal m tails)).symm.toLinearMap

theorem quotientNormalForm_mk {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) :
    quotientNormalForm tails htails (Ideal.Quotient.mk (relationIdeal m tails) p) =
      normalForm tails htails p := by
  rfl

theorem monomial_mul_expand {R : Type*} [CommRing R] {k : ℕ}
    (a : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.monomial a 1 * p =
      ∑ b ∈ p.support, MvPolynomial.C (p.coeff b) * MvPolynomial.monomial (a + b) 1 := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]

end Erdos1131.MonomialReduction


end
end PrivateSource_MonomialQuotient


                                  
section PrivateSource_QuotientBasis

                                                                      

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem normalMonomial_quotient {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) :
    Ideal.Quotient.mk (relationIdeal m tails) (normalMonomial tails htails a) =
      Ideal.Quotient.mk (relationIdeal m tails) (MvPolynomial.monomial a 1) := by
  classical
  let projection := Ideal.Quotient.mk (relationIdeal m tails)
  change projection (normalMonomial tails htails a) = projection (MvPolynomial.monomial a 1)
  rw [normalMonomial]
  split_ifs with h
  · have hsum := Finset.sum_coe_sort (tails h.choose).support
      (fun b : Fin k →₀ ℕ => MvPolynomial.C ((tails h.choose).coeff b) *
        normalMonomial tails htails (a - Finsupp.single h.choose m + b))
    rw [hsum, map_sum]
    have hrelation : projection (MvPolynomial.X h.choose ^ m) = projection (tails h.choose) := by
      have hmem : relation m tails h.choose ∈ relationIdeal m tails :=
        Ideal.subset_span ⟨h.choose, rfl⟩
      have hz : projection (relation m tails h.choose) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa only [relation, map_sub, sub_eq_zero] using hz
    calc
      (∑ b ∈ (tails h.choose).support, projection
          (MvPolynomial.C ((tails h.choose).coeff b) *
            normalMonomial tails htails (a - Finsupp.single h.choose m + b))) =
          ∑ b ∈ (tails h.choose).support, projection
            (MvPolynomial.C ((tails h.choose).coeff b) *
              MvPolynomial.monomial (a - Finsupp.single h.choose m + b) 1) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [map_mul, map_mul, normalMonomial_quotient tails htails]
      _ = projection (MvPolynomial.monomial (a - Finsupp.single h.choose m) 1 * tails h.choose) := by
        rw [monomial_mul_expand, map_sum]
      _ = projection (MvPolynomial.monomial a 1) := by
        rw [map_mul, ← hrelation, ← map_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h.choose_spec)]
  · rfl
termination_by a.degree
decreasing_by exact replacement_degree_lt h.choose_spec (htails h.choose b hb)

theorem normalForm_quotient {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) :
    Ideal.Quotient.mk (relationIdeal m tails) (normalForm tails htails p) =
      Ideal.Quotient.mk (relationIdeal m tails) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial a coefficient =>
    rw [normalForm_monomial, map_mul, normalMonomial_quotient, ← map_mul,
      MvPolynomial.C_mul_monomial, mul_one]

def quotientMonomial {R : Type*} [CommRing R] {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) R) (a : Erdos1131.BoundedIndex k (m - 1)) :
    RelationQuotient m tails :=
  Ideal.Quotient.mk (relationIdeal m tails) (Erdos1131.boundedMonomial a)

theorem quotientMonomials_linearIndependent {R : Type*} [CommRing R] {k m : ℕ}
    (hm : 0 < m) (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    LinearIndependent R (quotientMonomial (m := m) tails) := by
  have hcomp : LinearIndependent R
      (fun a => quotientNormalForm tails htails (quotientMonomial (m := m) tails a)) := by
    simpa only [quotientMonomial, quotientNormalForm_mk, normalForm_boundedMonomial hm]
      using Erdos1131.boundedMonomials_linearIndependent R k (m - 1)
  exact LinearIndependent.of_comp (quotientNormalForm tails htails) hcomp

theorem quotientMonomials_span {R : Type*} [CommRing R] {k m : ℕ}
    (hm : 0 < m) (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    Submodule.span R (Set.range (quotientMonomial (m := m) tails)) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← normalForm_quotient tails htails p]
  let projection := (Ideal.Quotient.mkₐ R (relationIdeal m tails)).toLinearMap
  have hmem : projection (normalForm tails htails p) ∈
      Submodule.map projection (normalSpace R k m) :=
    ⟨normalForm tails htails p, normalForm_mem hm tails htails p, rfl⟩
  rw [normalSpace, Submodule.map_span] at hmem
  rw [← Set.range_comp] at hmem
  exact hmem

def quotientBasis {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    Basis (Erdos1131.BoundedIndex k (m - 1)) R (RelationQuotient m tails) :=
  Basis.mk (quotientMonomials_linearIndependent hm tails htails)
    (by rw [quotientMonomials_span hm tails htails])

theorem quotientBasis_apply {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a : Erdos1131.BoundedIndex k (m - 1)) :
    quotientBasis hm tails htails a = quotientMonomial tails a := by
  simp [quotientBasis]

end Erdos1131.MonomialReduction


end
end PrivateSource_QuotientBasis


                              
section PrivateSource_Erdos1131

   
                    

                                                                            
                                                     

                                                                         
                                                                     
  

open Polynomial MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

def Admissible {n : ℕ} (nodes : Fin n → ℝ) : Prop :=
  Function.Injective nodes ∧ ∀ i, nodes i ∈ Set.Icc (-1) 1

def cardinalPolynomial {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ nodes i

def cardinal {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (cardinalPolynomial nodes i).eval x

def squareSumPolynomial {n : ℕ} (nodes : Fin n → ℝ) : ℝ[X] :=
  ∑ i, cardinalPolynomial nodes i ^ 2

def squareSum {n : ℕ} (nodes : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, cardinal nodes i x ^ 2

def energy {n : ℕ} (nodes : Fin n → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, squareSum nodes x

def minimum (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ nodes : Fin n → ℝ, Admissible nodes ∧ energy nodes = v}

theorem cardinal_eq_product {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    cardinal nodes i x =
      ∏ j ∈ Finset.univ.erase i, (x - nodes j) / (nodes i - nodes j) := by
  simp only [cardinal, cardinalPolynomial, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  apply Finset.prod_congr rfl
  intro j hj
  ring

theorem cardinal_at_node {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i j : Fin n) :
    cardinal nodes i (nodes j) = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [cardinal, cardinalPolynomial]
    exact Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)
  · simp [cardinal, cardinalPolynomial, hij]

theorem sum_cardinal {n : ℕ} (hn : 0 < n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (x : ℝ) : ∑ i, cardinal nodes i x = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpoly := Lagrange.sum_basis hinj.injOn hne
  have heval := congrArg (Polynomial.eval x) hpoly
  simpa [cardinal, cardinalPolynomial, Polynomial.eval_finsetSum] using heval

theorem squareSum_eq_eval {n : ℕ} (nodes : Fin n → ℝ) (x : ℝ) :
    squareSum nodes x = (squareSumPolynomial nodes).eval x := by
  simp only [squareSum, squareSumPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, cardinal]

theorem continuous_squareSum {n : ℕ} (nodes : Fin n → ℝ) :
    Continuous (squareSum nodes) := by
  simpa only [← squareSum_eq_eval] using (squareSumPolynomial nodes).continuous

theorem intervalIntegrable_squareSum {n : ℕ} (nodes : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (squareSum nodes) volume a b :=
  (continuous_squareSum nodes).intervalIntegrable a b

theorem squareSum_nonneg {n : ℕ} (nodes : Fin n → ℝ) (x : ℝ) :
    0 ≤ squareSum nodes x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (cardinal nodes i x)

theorem energy_nonneg {n : ℕ} (nodes : Fin n → ℝ) : 0 ≤ energy nodes := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  exact squareSum_nonneg nodes x

theorem squareSum_lower_bound {n : ℕ} (hn : 0 < n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (x : ℝ) :
    1 / (n : ℝ) ≤ squareSum nodes x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => cardinal nodes i x)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_cardinal hn hinj, one_pow] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
  simpa [squareSum, mul_comm] using h

theorem energy_lower_bound {n : ℕ} (hn : 0 < n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) : 2 / (n : ℝ) ≤ energy nodes := by
  have h := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1)
    (f := fun _ => 1 / (n : ℝ)) (g := squareSum nodes) (by norm_num)
    (continuous_const.intervalIntegrable _ _) (intervalIntegrable_squareSum nodes _ _)
    (fun x _ => squareSum_lower_bound hn hinj x)
  norm_num [energy, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] at h ⊢
  exact h

theorem energy_one (nodes : Fin 1 → ℝ) : energy nodes = 2 := by
  have hb : ∀ i : Fin 1, cardinalPolynomial nodes i = 1 := by
    intro i
    fin_cases i
    simp [cardinalPolynomial, Lagrange.basis]
  norm_num [energy, squareSum, cardinal, hb, intervalIntegral.integral_const]

def referenceNodes (n : ℕ) (i : Fin n) : ℝ := (i.val : ℝ) / n

theorem referenceNodes_admissible {n : ℕ} (hn : 0 < n) :
    Admissible (referenceNodes n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro i j hij
    apply Fin.ext
    have hc : (i.val : ℝ) = j.val := by
      apply (div_left_inj' (ne_of_gt hnR)).mp
      exact hij
    exact_mod_cast hc
  · intro i
    constructor
    · have : (0 : ℝ) ≤ referenceNodes n i := div_nonneg (Nat.cast_nonneg _) hnR.le
      linarith
    · apply le_of_lt
      exact (div_lt_one hnR).2 (by exact_mod_cast i.isLt)

theorem attainableValues_nonempty {n : ℕ} (hn : 0 < n) :
    Set.Nonempty {v : ℝ | ∃ nodes : Fin n → ℝ, Admissible nodes ∧ energy nodes = v} :=
  ⟨energy (referenceNodes n), referenceNodes n, referenceNodes_admissible hn, rfl⟩

theorem attainableValues_bddBelow (n : ℕ) :
    BddBelow {v : ℝ | ∃ nodes : Fin n → ℝ, Admissible nodes ∧ energy nodes = v} := by
  refine ⟨0, ?_⟩
  rintro v ⟨nodes, _, rfl⟩
  exact energy_nonneg nodes

theorem minimum_le_energy {n : ℕ} {nodes : Fin n → ℝ}
    (h : Admissible nodes) : minimum n ≤ energy nodes := by
  exact csInf_le (attainableValues_bddBelow n) ⟨nodes, h, rfl⟩

theorem minimum_lower_bound {n : ℕ} (hn : 0 < n) : 2 / (n : ℝ) ≤ minimum n := by
  apply le_csInf (attainableValues_nonempty hn)
  rintro v ⟨nodes, h, rfl⟩
  exact energy_lower_bound hn h.1

theorem minimum_one : minimum 1 = 2 := by
  apply le_antisymm
  · simpa [energy_one] using minimum_le_energy (referenceNodes_admissible (by decide : 0 < 1))
  · simpa using minimum_lower_bound (by decide : 0 < 1)

                                     

def moment (k : ℕ) : ℚ :=
  (1 - (-1 : ℚ) ^ (k + 1)) / (k + 1)

def polynomialMoment (p : ℚ[X]) : ℚ :=
  p.sum fun k a => a * moment k

theorem polynomialMoment_add (p q : ℚ[X]) :
    polynomialMoment (p + q) = polynomialMoment p + polynomialMoment q := by
  exact Polynomial.sum_add_index p q (fun k a => a * moment k)
    (fun _ => by simp) (fun _ _ _ => add_mul _ _ _)

theorem polynomialMoment_monomial (k : ℕ) (a : ℚ) :
    polynomialMoment (Polynomial.monomial k a) = a * moment k := by
  exact Polynomial.sum_monomial_index a (fun j b => b * moment j) (by simp)

theorem integral_mapped_rational_polynomial (p : ℚ[X]) :
    (polynomialMoment p : ℝ) =
      ∫ x in (-1 : ℝ)..1, (p.map (algebraMap ℚ ℝ)).eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polynomialMoment_add, Rat.cast_add, hp, hq, Polynomial.map_add]
    simp only [Polynomial.eval_add]
    exact (intervalIntegral.integral_add
      ((p.map (algebraMap ℚ ℝ)).continuous.intervalIntegrable _ _)
      ((q.map (algebraMap ℚ ℝ)).continuous.intervalIntegrable _ _)).symm
  | monomial k a =>
    rw [polynomialMoment_monomial]
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Rat.cast_mul]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [moment]

def rationalCardinalSquareSum {n : ℕ} (nodes : Fin n → ℚ) : ℚ[X] :=
  ∑ i, Lagrange.basis Finset.univ nodes i ^ 2

def rationalEnergy {n : ℕ} (nodes : Fin n → ℚ) : ℚ :=
  polynomialMoment (rationalCardinalSquareSum nodes)

theorem map_rational_cardinal {n : ℕ} (nodes : Fin n → ℚ) (i : Fin n) :
    (Lagrange.basis Finset.univ nodes i).map (algebraMap ℚ ℝ) =
      cardinalPolynomial (fun j => (nodes j : ℝ)) i := by
  simp [cardinalPolynomial, Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod]

theorem map_rational_squareSum {n : ℕ} (nodes : Fin n → ℚ) :
    (rationalCardinalSquareSum nodes).map (algebraMap ℚ ℝ) =
      squareSumPolynomial (fun j => (nodes j : ℝ)) := by
  simp only [rationalCardinalSquareSum, Polynomial.map_sum, Polynomial.map_pow,
    map_rational_cardinal, squareSumPolynomial]

theorem rationalEnergy_eq_energy {n : ℕ} (nodes : Fin n → ℚ) :
    (rationalEnergy nodes : ℝ) = energy (fun j => (nodes j : ℝ)) := by
  rw [rationalEnergy, integral_mapped_rational_polynomial, map_rational_squareSum]
  simp_rw [energy, squareSum_eq_eval]

                                                     

def affineNodes {n : ℕ} (nodes : Fin n → ℝ) (a b : ℝ) : Fin n → ℝ :=
  fun i => a * nodes i + b

theorem cardinal_affine {n : ℕ} (nodes : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0)
    (b x : ℝ) (i : Fin n) :
    cardinal (affineNodes nodes a b) i (a * x + b) = cardinal nodes i x := by
  rw [cardinal_eq_product, cardinal_eq_product]
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [affineNodes]
  rw [show a * x + b - (a * nodes j + b) = a * (x - nodes j) by ring]
  rw [show a * nodes i + b - (a * nodes j + b) = a * (nodes i - nodes j) by ring]
  exact mul_div_mul_left _ _ ha

theorem squareSum_affine {n : ℕ} (nodes : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0)
    (b x : ℝ) :
    squareSum (affineNodes nodes a b) (a * x + b) = squareSum nodes x := by
  simp only [squareSum, cardinal_affine nodes ha]

theorem integral_squareSum_affine {n : ℕ} (nodes : Fin n → ℝ)
    {a : ℝ} (ha : a ≠ 0) (b left right : ℝ) :
    (∫ x in (a * left + b)..(a * right + b), squareSum (affineNodes nodes a b) x) =
      a * ∫ x in left..right, squareSum nodes x := by
  rw [← intervalIntegral.mul_integral_comp_mul_add
    (f := squareSum (affineNodes nodes a b)) (c := a) (d := b)]
  have h :
      (∫ x in left..right, squareSum (affineNodes nodes a b) (a * x + b)) =
        ∫ x in left..right, squareSum nodes x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact squareSum_affine nodes ha b x
  exact congrArg (fun z : ℝ => a * z) h

end Erdos1131


end
end PrivateSource_Erdos1131


                                   
section PrivateSource_NodeReindexing

                                                        

open Polynomial
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem cardinalPolynomial_degree_lt {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) :
    (cardinalPolynomial nodes i).degree < n := by
  rw [cardinalPolynomial, Lagrange.degree_basis hinj.injOn (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot, WithBot.coe_lt_coe]
  have hi := i.isLt
  omega

theorem cardinalPolynomial_reindex {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    cardinalPolynomial (nodes ∘ e) i = cardinalPolynomial nodes (e i) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (hinj.comp e.injective).injOn
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      cardinalPolynomial_degree_lt (hinj.comp e.injective) i
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      cardinalPolynomial_degree_lt hinj (e i)
  · intro j hj
    change cardinal (nodes ∘ e) i ((nodes ∘ e) j) = cardinal nodes (e i) (nodes (e j))
    rw [cardinal_at_node (hinj.comp e.injective), cardinal_at_node hinj]
    simp only [e.injective.eq_iff]

theorem squareSum_reindex {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (e : Equiv.Perm (Fin n)) (x : ℝ) :
    squareSum (nodes ∘ e) x = squareSum nodes x := by
  simp only [squareSum, cardinal, cardinalPolynomial_reindex hinj e]
  exact Equiv.sum_comp e (fun i => (cardinalPolynomial nodes i).eval x ^ 2)

theorem energy_reindex {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (e : Equiv.Perm (Fin n)) :
    energy (nodes ∘ e) = energy nodes := by
  unfold energy
  simp_rw [squareSum_reindex hinj e]

theorem admissible_reindex {n : ℕ} {nodes : Fin n → ℝ}
    (h : Admissible nodes) (e : Equiv.Perm (Fin n)) : Admissible (nodes ∘ e) :=
  ⟨h.1.comp e.injective, fun i => h.2 (e i)⟩

theorem exists_strictMono_reindex {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (nodes ∘ e) := by
  classical
  let s := Finset.univ.image nodes
  have hcard : s.card = n := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → s := fun i => ⟨nodes i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hinj (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hix⟩
  let original : Fin n ≃ s := Equiv.ofBijective f hf
  let sorted : Fin n ≃o s := s.orderIsoOfFin hcard
  let e : Equiv.Perm (Fin n) := sorted.toEquiv.trans original.symm
  have hvalues (i : Fin n) : nodes (e i) = (sorted i).val := by
    change nodes (original.symm (sorted i)) = (sorted i).val
    exact congrArg Subtype.val (original.apply_symm_apply (sorted i))
  refine ⟨e, ?_⟩
  intro i j hij
  change nodes (e i) < nodes (e j)
  rw [hvalues i, hvalues j]
  exact sorted.strictMono hij

end Erdos1131


end
end PrivateSource_NodeReindexing


                                      
section PrivateSource_VandermondeMoment

                                                                                          

open Polynomial MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem lagrange_reproduces_monomial {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (j : Fin n) (x : ℝ) :
    x ^ j.val = ∑ i, cardinal nodes i x * nodes i ^ j.val := by
  have hdegree : ((X : ℝ[X]) ^ j.val).degree <
      (Finset.univ : Finset (Fin n)).card := by
    simp only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
      WithBot.coe_lt_coe]
    exact j.isLt
  have h := Lagrange.eq_interpolate hinj.injOn hdegree
  have heval := congrArg (Polynomial.eval x) h
  simpa [Lagrange.interpolate_apply, cardinal, cardinalPolynomial,
    Polynomial.eval_finsetSum, mul_comm] using heval

def delta {n : ℕ} (nodes : Fin n → ℝ) : ℝ := (Matrix.vandermonde nodes).det

theorem delta_eq_product {n : ℕ} (nodes : Fin n → ℝ) :
    delta nodes = ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), (nodes j - nodes i) := by
  have hsets : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    intro i
    ext j
    simp
  simpa only [delta, hsets] using Matrix.det_vandermonde nodes

theorem delta_ne_zero_iff {n : ℕ} (nodes : Fin n → ℝ) :
    delta nodes ≠ 0 ↔ Function.Injective nodes := Matrix.det_vandermonde_ne_zero_iff

theorem delta_update {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (x : ℝ) :
    delta (Function.update nodes i x) = cardinal nodes i x * delta nodes := by
  have hrow : (fun j : Fin n => x ^ j.val) =
      ∑ k, cardinal nodes k x • Matrix.vandermonde nodes k := by
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply]
      using lagrange_reproduces_monomial hinj j x
  have hmatrix : Matrix.vandermonde (Function.update nodes i x) =
      (Matrix.vandermonde nodes).updateRow i (fun j => x ^ j.val) := by
    ext a b
    by_cases hai : a = i
    · subst a
      rw [Matrix.updateRow_self]
      simp only [Matrix.vandermonde_apply, Function.update_self]
    · rw [Matrix.updateRow_ne hai]
      simp only [Matrix.vandermonde_apply, Function.update_of_ne hai]
  unfold delta
  rw [hmatrix, hrow, Matrix.det_updateRow_sum, smul_eq_mul]

def denominator {n : ℕ} (nodes : Fin n → ℝ) : ℝ := delta nodes ^ 2

def integralNumerator {n : ℕ} (nodes : Fin n → ℝ) : ℝ :=
  ∑ i, ∫ x in (-1 : ℝ)..1, delta (Function.update nodes i x) ^ 2

theorem denominator_nonneg {n : ℕ} (nodes : Fin n → ℝ) :
    0 ≤ denominator nodes := sq_nonneg _

theorem denominator_pos_iff {n : ℕ} (nodes : Fin n → ℝ) :
    0 < denominator nodes ↔ Function.Injective nodes := by
  rw [denominator, sq_pos_iff, delta_ne_zero_iff]

theorem integralNumerator_nonneg {n : ℕ} (nodes : Fin n → ℝ) :
    0 ≤ integralNumerator nodes := by
  apply Finset.sum_nonneg
  intro i hi
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => sq_nonneg _)

theorem integralNumerator_eq_energy {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) :
    integralNumerator nodes = denominator nodes * energy nodes := by
  unfold integralNumerator
  simp_rw [delta_update hinj, mul_pow]
  have hint : ∀ i : Fin n, IntervalIntegrable
      (fun x => cardinal nodes i x ^ 2) volume (-1 : ℝ) 1 := by
    intro i
    exact ((cardinalPolynomial nodes i).continuous.pow 2).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_mul_const]
  rw [← Finset.sum_mul]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  exact mul_comm _ _

end Erdos1131


end
end PrivateSource_VandermondeMoment


                           
section PrivateSource_Fekete

                                                                                

open Polynomial
open scoped BigOperators Topology

noncomputable section

namespace Erdos1131

def nodeBox (n : ℕ) : Set (Fin n → ℝ) :=
  {nodes | ∀ i, nodes i ∈ Set.Icc (-1) 1}

theorem nodeBox_eq_Icc (n : ℕ) : nodeBox n = Set.Icc (-1) 1 := by
  ext nodes
  simp only [nodeBox, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def,
    Pi.neg_apply, Pi.one_apply]
  exact forall_and

theorem isCompact_nodeBox (n : ℕ) : IsCompact (nodeBox n) := by
  rw [nodeBox_eq_Icc]
  exact isCompact_Icc

theorem continuous_delta (n : ℕ) : Continuous (delta (n := n)) := by
  change Continuous (fun nodes : Fin n → ℝ => delta nodes)
  simp_rw [delta_eq_product]
  fun_prop

theorem continuous_denominator (n : ℕ) : Continuous (denominator (n := n)) :=
  (continuous_delta n).pow 2

def IsFekete {n : ℕ} (nodes : Fin n → ℝ) : Prop :=
  Admissible nodes ∧ ∀ other ∈ nodeBox n, denominator other ≤ denominator nodes

theorem exists_fekete {n : ℕ} (hn : 0 < n) : ∃ nodes : Fin n → ℝ, IsFekete nodes := by
  have href : referenceNodes n ∈ nodeBox n := (referenceNodes_admissible hn).2
  obtain ⟨nodes, hnodes, hmax⟩ := (isCompact_nodeBox n).exists_isMaxOn
    ⟨referenceNodes n, href⟩ (continuous_denominator n).continuousOn
  have hpositive : 0 < denominator nodes :=
    lt_of_lt_of_le ((denominator_pos_iff _).2 (referenceNodes_admissible hn).1) (hmax href)
  exact ⟨nodes, ⟨(denominator_pos_iff _).1 hpositive, hnodes⟩, hmax⟩

theorem fekete_cardinal_sq_le_one {n : ℕ} {nodes : Fin n → ℝ}
    (h : IsFekete nodes) (i : Fin n) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    cardinal nodes i x ^ 2 ≤ 1 := by
  have hreplace : Function.update nodes i x ∈ nodeBox n := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hx
    · simpa only [Function.update_of_ne hji] using h.1.2 j
  have hmax := h.2 (Function.update nodes i x) hreplace
  have hpos := (denominator_pos_iff nodes).2 h.1.1
  simp only [denominator, delta_update h.1.1, mul_pow] at hmax hpos
  nlinarith

theorem one_lt_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 < f i) (hs : s.Nonempty) : 1 < ∏ i ∈ s, f i := by
  simpa using Finset.prod_lt_prod_of_nonempty₀ (s := s) (f := fun _ => (1 : ℝ))
    (g := f) (fun _ _ => by norm_num) hf hs

theorem cardinal_left_of_hull {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmin : ∀ j, nodes i ≤ nodes j)
    {x : ℝ} (hx : x < nodes i) : 1 < cardinal nodes i x := by
  rw [cardinal_eq_product]
  apply one_lt_prod_real
  · intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hlt : nodes i < nodes j := lt_of_le_of_ne (hmin j) (by
      intro heq
      exact hji (hinj heq).symm)
    apply (one_lt_div_of_neg (sub_neg.mpr hlt)).2
    linarith
  · apply Finset.card_pos.mp
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] using (show 0 < n - 1 by omega)

theorem cardinal_right_of_hull {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmax : ∀ j, nodes j ≤ nodes i)
    {x : ℝ} (hx : nodes i < x) : 1 < cardinal nodes i x := by
  rw [cardinal_eq_product]
  apply one_lt_prod_real
  · intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hlt : nodes j < nodes i := lt_of_le_of_ne (hmax j) (by
      intro heq
      exact hji (hinj heq))
    apply (one_lt_div (sub_pos.mpr hlt)).2
    linarith
  · apply Finset.card_pos.mp
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] using (show 0 < n - 1 by omega)

theorem fekete_contains_endpoints {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) : (∃ i, nodes i = -1) ∧ (∃ i, nodes i = 1) := by
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  constructor
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ nodes hnonempty
    refine ⟨i, le_antisymm ?_ (h.1.2 i).1⟩
    by_contra hle
    have houtside := cardinal_left_of_hull hn h.1.1 i
      (fun j => hmin j (Finset.mem_univ j)) (lt_of_not_ge hle)
    have hbound := fekete_cardinal_sq_le_one h i (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    nlinarith
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ nodes hnonempty
    refine ⟨i, le_antisymm (h.1.2 i).2 ?_⟩
    by_contra hle
    have houtside := cardinal_right_of_hull hn h.1.1 i
      (fun j => hmax j (Finset.mem_univ j)) (lt_of_not_ge hle)
    have hbound := fekete_cardinal_sq_le_one h i (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    nlinarith

theorem fekete_cardinal_derivative_zero {n : ℕ} {nodes : Fin n → ℝ}
    (h : IsFekete nodes) (i : Fin n) (hi : nodes i ∈ Set.Ioo (-1) 1) :
    (cardinalPolynomial nodes i).derivative.eval (nodes i) = 0 := by
  have hself : cardinal nodes i (nodes i) = 1 := by
    simpa using cardinal_at_node h.1.1 i i
  have hlocal : IsLocalMax (fun x => cardinal nodes i x ^ 2) (nodes i) := by
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with x hx
    simpa only [hself, one_pow] using fekete_cardinal_sq_le_one h i hx
  have hlocal' : IsLocalMax
      (fun x => (cardinalPolynomial nodes i ^ 2).eval x) (nodes i) := by
    simpa only [Polynomial.eval_pow, cardinal] using hlocal
  have hzero := hlocal'.hasDerivAt_eq_zero
    ((cardinalPolynomial nodes i ^ 2).hasDerivAt (nodes i))
  have hself' : (cardinalPolynomial nodes i).eval (nodes i) = 1 := hself
  simpa [Polynomial.derivative_pow, hself'] using hzero

theorem squareSumPolynomial_derivative_at_node {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) :
    (squareSumPolynomial nodes).derivative.eval (nodes i) =
      2 * (cardinalPolynomial nodes i).derivative.eval (nodes i) := by
  classical
  simp only [squareSumPolynomial, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  trans ∑ j, 2 * cardinal nodes j (nodes i) *
      (cardinalPolynomial nodes j).derivative.eval (nodes i)
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Polynomial.derivative_pow, cardinal]
  · simp [cardinal_at_node hinj]

theorem fekete_squareSum_derivative_zero {n : ℕ} {nodes : Fin n → ℝ}
    (h : IsFekete nodes) (i : Fin n) (hi : nodes i ∈ Set.Ioo (-1) 1) :
    (squareSumPolynomial nodes).derivative.eval (nodes i) = 0 := by
  rw [squareSumPolynomial_derivative_at_node h.1.1,
    fekete_cardinal_derivative_zero h i hi, mul_zero]

end Erdos1131


end
end PrivateSource_Fekete


                                
section PrivateSource_FeketeUpper

                                                              

open Polynomial
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem nodal_dvd_of_eval_zero {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (s : Finset (Fin n)) {p : ℝ[X]}
    (hroot : ∀ i ∈ s, p.eval (nodes i) = 0) : Lagrange.nodal s nodes ∣ p := by
  unfold Lagrange.nodal
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact Polynomial.pairwise_coprime_X_sub_C hinj hij
  · intro i hi
    exact Polynomial.dvd_iff_isRoot.mpr (hroot i hi)

theorem nodal_derivative_eval_ne_zero {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ s) :
    (Lagrange.nodal s nodes).derivative.eval (nodes i) ≠ 0 := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi]
  simp only [Lagrange.nodal, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro hij
  exact (Finset.mem_erase.mp hj).1 (hinj hij).symm

theorem double_nodal_dvd_of_eval_zero {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (s t : Finset (Fin n)) (hts : t ⊆ s) {p : ℝ[X]}
    (hroot : ∀ i ∈ s, p.eval (nodes i) = 0)
    (hderiv : ∀ i ∈ t, p.derivative.eval (nodes i) = 0) :
    Lagrange.nodal s nodes * Lagrange.nodal t nodes ∣ p := by
  obtain ⟨q, hp⟩ := nodal_dvd_of_eval_zero hinj s hroot
  have hqroot : ∀ i ∈ t, q.eval (nodes i) = 0 := by
    intro i hi
    have hd := hderiv i hi
    simp only [hp, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Lagrange.eval_nodal_at_node (hts hi), zero_mul, add_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left (nodal_derivative_eval_ne_zero hinj s (hts hi))
  obtain ⟨r, hq⟩ := nodal_dvd_of_eval_zero hinj t hqroot
  refine ⟨r, ?_⟩
  rw [hp, hq, mul_assoc]

theorem squareSum_at_node {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) : squareSum nodes (nodes i) = 1 := by
  simp [squareSum, cardinal_at_node hinj]

theorem squareSumPolynomial_natDegree_le {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) :
    (squareSumPolynomial nodes).natDegree ≤ 2 * (n - 1) := by
  unfold squareSumPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  simp only [Polynomial.natDegree_pow, cardinalPolynomial,
    Lagrange.natDegree_basis hinj.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

theorem fekete_nodal_factorization {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) {left right : Fin n} (hleft : nodes left = -1)
    (hright : nodes right = 1) :
    squareSumPolynomial nodes - 1 =
      Polynomial.C (squareSumPolynomial nodes - 1).leadingCoeff *
        (Lagrange.nodal Finset.univ nodes *
          Lagrange.nodal ((Finset.univ.erase left).erase right) nodes) := by
  have hlr : left ≠ right := by
    intro heq
    have : (-1 : ℝ) = 1 := hleft.symm.trans (heq ▸ hright)
    norm_num at this
  let inside := (Finset.univ.erase left).erase right
  have hright_mem : right ∈ (Finset.univ : Finset (Fin n)).erase left := by
    simp [hlr.symm]
  have hdvd : Lagrange.nodal Finset.univ nodes * Lagrange.nodal inside nodes ∣
      squareSumPolynomial nodes - 1 := by
    apply double_nodal_dvd_of_eval_zero h.1.1 _ _ (by intro i hi; simp)
    · intro i hi
      simp only [Polynomial.eval_sub, Polynomial.eval_one, ← squareSum_eq_eval,
        squareSum_at_node h.1.1, sub_self]
    · intro i hi
      have hir : i ≠ right := (Finset.mem_erase.mp hi).1
      have hil : i ≠ left := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hvleft : nodes i ≠ -1 := by
        intro hv
        exact hil (h.1.1 (hv.trans hleft.symm))
      have hvright : nodes i ≠ 1 := by
        intro hv
        exact hir (h.1.1 (hv.trans hright.symm))
      have hinside : nodes i ∈ Set.Ioo (-1) 1 :=
        ⟨lt_of_le_of_ne (h.1.2 i).1 hvleft.symm, lt_of_le_of_ne (h.1.2 i).2 hvright⟩
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
      exact fekete_squareSum_derivative_zero h i hinside
  have hmonic := (Lagrange.nodal_monic (s := Finset.univ) (v := nodes)).mul
    (Lagrange.nodal_monic (s := inside) (v := nodes))
  apply Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmonic hdvd
  have hdeg : (Lagrange.nodal Finset.univ nodes * Lagrange.nodal inside nodes).natDegree =
      n + (n - 2) := by
    rw [Polynomial.natDegree_mul (Lagrange.nodal_monic.ne_zero) (Lagrange.nodal_monic.ne_zero),
      Lagrange.natDegree_nodal, Lagrange.natDegree_nodal]
    simp only [inside, Finset.card_erase_of_mem hright_mem,
      Finset.card_erase_of_mem (Finset.mem_univ left), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hdeg]
  have hs := squareSumPolynomial_natDegree_le h.1.1
  have hp := Polynomial.natDegree_sub_le (squareSumPolynomial nodes) (1 : ℝ[X])
  simp only [Polynomial.natDegree_one] at hp
  omega

theorem nodal_two_erase_factorization {n : ℕ} (nodes : Fin n → ℝ)
    (left right : Fin n) (hlr : left ≠ right) :
    Lagrange.nodal Finset.univ nodes =
      (Polynomial.X - Polynomial.C (nodes left)) *
      (Polynomial.X - Polynomial.C (nodes right)) *
      Lagrange.nodal ((Finset.univ.erase left).erase right) nodes := by
  have hleft := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i => Polynomial.X - Polynomial.C (nodes i)) (Finset.mem_univ left)
  have hright_mem : right ∈ (Finset.univ : Finset (Fin n)).erase left := by
    simp [hlr.symm]
  have hright := Finset.mul_prod_erase (Finset.univ.erase left)
    (fun i => Polynomial.X - Polynomial.C (nodes i)) hright_mem
  unfold Lagrange.nodal
  rw [← hleft, ← hright]
  ring

theorem fekete_squareSum_factorization {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) {left right : Fin n} (hleft : nodes left = -1)
    (hright : nodes right = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      squareSum nodes x - 1 = c * (x + 1) * (x - 1) *
        ((Lagrange.nodal ((Finset.univ.erase left).erase right) nodes).eval x) ^ 2 := by
  have hlr : left ≠ right := by
    intro heq
    have : (-1 : ℝ) = 1 := hleft.symm.trans (heq ▸ hright)
    norm_num at this
  let c := (squareSumPolynomial nodes - 1).leadingCoeff
  have hpoly := fekete_nodal_factorization hn h hleft hright
  rw [nodal_two_erase_factorization nodes left right hlr] at hpoly
  have hvalue (x : ℝ) : squareSum nodes x - 1 = c * (x + 1) * (x - 1) *
      ((Lagrange.nodal ((Finset.univ.erase left).erase right) nodes).eval x) ^ 2 := by
    have heval := congrArg (Polynomial.eval x) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hleft, hright, ← squareSum_eq_eval] at heval
    dsimp [c]
    nlinarith [heval]
  refine ⟨c, ?_, hvalue⟩
  have hcard : 1 < cardinal nodes left (-2) := by
    apply cardinal_left_of_hull hn h.1.1 left
    · intro j
      rw [hleft]
      exact (h.1.2 j).1
    · rw [hleft]
      norm_num
  have hsum : cardinal nodes left (-2) ^ 2 ≤ squareSum nodes (-2) :=
    Finset.single_le_sum (fun i hi => sq_nonneg (cardinal nodes i (-2))) (Finset.mem_univ left)
  have hpositive : 0 < squareSum nodes (-2) - 1 := by nlinarith
  have hv := hvalue (-2)
  by_contra hc
  have hc0 : c ≤ 0 := le_of_not_gt hc
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg hc0
    (sq_nonneg ((Lagrange.nodal ((Finset.univ.erase left).erase right) nodes).eval (-2)))
  nlinarith

theorem fekete_squareSum_le_one {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : squareSum nodes x ≤ 1 := by
  obtain ⟨left, hleft⟩ := (fekete_contains_endpoints hn h).1
  obtain ⟨right, hright⟩ := (fekete_contains_endpoints hn h).2
  obtain ⟨c, hc, hvalue⟩ := fekete_squareSum_factorization hn h hleft hright
  have hleft_nonneg : 0 ≤ x + 1 := by linarith [hx.1]
  have hright_nonpos : x - 1 ≤ 0 := by linarith [hx.2]
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hleft_nonneg) hright_nonpos)
    (sq_nonneg ((Lagrange.nodal ((Finset.univ.erase left).erase right) nodes).eval x))
  have hv := hvalue x
  linarith

theorem fekete_squareSum_lt_one_off_nodes {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1)
    (hnotnode : ∀ i, x ≠ nodes i) : squareSum nodes x < 1 := by
  obtain ⟨left, hleft⟩ := (fekete_contains_endpoints hn h).1
  obtain ⟨right, hright⟩ := (fekete_contains_endpoints hn h).2
  obtain ⟨c, hc, hvalue⟩ := fekete_squareSum_factorization hn h hleft hright
  have hnodal : (Lagrange.nodal ((Finset.univ.erase left).erase right) nodes).eval x ≠ 0 := by
    exact Lagrange.eval_nodal_not_at_node (fun i hi => hnotnode i)
  have hleft_pos : 0 < x + 1 := by linarith [hx.1]
  have hright_neg : x - 1 < 0 := by linarith [hx.2]
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hc hleft_pos) hright_neg)
    (sq_pos_of_ne_zero hnodal)
  have hv := hvalue x
  linarith

theorem fekete_energy_lt_two {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (h : IsFekete nodes) : energy nodes < 2 := by
  obtain ⟨x, hx, hnot⟩ := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finset
    (Finset.univ.image nodes)
  have hnotnode : ∀ i, x ≠ nodes i := by
    intro i heq
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 1) (continuous_squareSum nodes).continuousOn
    (continuous_const (y := (1 : ℝ))).continuousOn
    (fun y hy => fekete_squareSum_le_one hn h ⟨hy.1.le, hy.2⟩)
    ⟨x, ⟨hx.1.le, hx.2.le⟩, fekete_squareSum_lt_one_off_nodes hn h hx hnotnode⟩
  simpa only [energy, intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two,
    smul_eq_mul, mul_one] using hstrict

theorem minimum_lt_two {n : ℕ} (hn : 2 ≤ n) : minimum n < 2 := by
  obtain ⟨nodes, hnodes⟩ := exists_fekete (by omega : 0 < n)
  exact lt_of_le_of_lt (minimum_le_energy hnodes.1) (fekete_energy_lt_two hn hnodes)

end Erdos1131


end
end PrivateSource_FeketeUpper


                                      
section PrivateSource_EndpointReduction

                                                                                

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem squareSum_left_of_hull {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmin : ∀ j, nodes i ≤ nodes j)
    {x : ℝ} (hx : x ≤ nodes i) : 1 ≤ squareSum nodes x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have hcard := cardinal_left_of_hull hn hinj i hmin hlt
    have hsum : cardinal nodes i x ^ 2 ≤ squareSum nodes x :=
      Finset.single_le_sum (fun j hj => sq_nonneg (cardinal nodes j x)) (Finset.mem_univ i)
    nlinarith
  · rw [squareSum]
    simp [cardinal_at_node hinj]

theorem squareSum_right_of_hull {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmax : ∀ j, nodes j ≤ nodes i)
    {x : ℝ} (hx : nodes i ≤ x) : 1 ≤ squareSum nodes x := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · have hcard := cardinal_right_of_hull hn hinj i hmax hlt
    have hsum : cardinal nodes i x ^ 2 ≤ squareSum nodes x :=
      Finset.single_le_sum (fun j hj => sq_nonneg (cardinal nodes j x)) (Finset.mem_univ i)
    nlinarith
  · rw [← heq, squareSum]
    simp [cardinal_at_node hinj]

theorem outside_left_integral_lower {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmin : ∀ j, nodes i ≤ nodes j)
    (ha : -1 ≤ nodes i) :
    nodes i + 1 ≤ ∫ x in (-1 : ℝ)..nodes i, squareSum nodes x := by
  have hbound := intervalIntegral.integral_mono_on ha
    (continuous_const.intervalIntegrable (-1) (nodes i))
    (intervalIntegrable_squareSum nodes (-1) (nodes i))
    (fun x hx => squareSum_left_of_hull hn hinj i hmin hx.2)
  simpa only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one]
    using hbound

theorem outside_right_integral_lower {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (i : Fin n) (hmax : ∀ j, nodes j ≤ nodes i)
    (hb : nodes i ≤ 1) :
    1 - nodes i ≤ ∫ x in nodes i..(1 : ℝ), squareSum nodes x := by
  have hbound := intervalIntegral.integral_mono_on hb
    (continuous_const.intervalIntegrable (nodes i) 1)
    (intervalIntegrable_squareSum nodes (nodes i) 1)
    (fun x hx => squareSum_right_of_hull hn hinj i hmax hx.1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hbound

theorem hull_energy_decomposition {n : ℕ} (nodes : Fin n → ℝ) (a b : ℝ) :
    (∫ x in (-1 : ℝ)..a, squareSum nodes x) +
      (∫ x in a..b, squareSum nodes x) +
      (∫ x in b..(1 : ℝ), squareSum nodes x) = energy nodes := by
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_squareSum nodes (-1) a) (intervalIntegrable_squareSum nodes a b)]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_squareSum nodes (-1) b) (intervalIntegrable_squareSum nodes b 1)]
  rfl

def expandedNodes {n : ℕ} (nodes : Fin n → ℝ) (a b : ℝ) : Fin n → ℝ :=
  affineNodes nodes (2 / (b - a)) (-1 - (2 / (b - a)) * a)

theorem expandedNodes_energy {n : ℕ} (nodes : Fin n → ℝ) {a b : ℝ} (hab : a < b) :
    energy (expandedNodes nodes a b) =
      (2 / (b - a)) * ∫ x in a..b, squareSum nodes x := by
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hscale : 2 / (b - a) ≠ 0 := div_ne_zero (by norm_num) hne
  have hleft : (2 / (b - a)) * a + (-1 - (2 / (b - a)) * a) = -1 := by ring
  have hright : (2 / (b - a)) * b + (-1 - (2 / (b - a)) * a) = 1 := by
    field_simp
    ring
  have h := integral_squareSum_affine nodes hscale (-1 - (2 / (b - a)) * a) a b
  rw [hleft, hright] at h
  exact h

theorem expandedNodes_admissible {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) {a b : ℝ} (hab : a < b)
    (hbox : ∀ i, a ≤ nodes i ∧ nodes i ≤ b) : Admissible (expandedNodes nodes a b) := by
  have hscale : 0 < 2 / (b - a) := div_pos (by norm_num) (sub_pos.mpr hab)
  constructor
  · intro i j hij
    apply hinj
    dsimp [expandedNodes, affineNodes] at hij
    exact mul_left_cancel₀ hscale.ne' (add_right_cancel hij)
  · intro i
    have hlower := mul_le_mul_of_nonneg_left (hbox i).1 hscale.le
    have hupper := mul_le_mul_of_nonneg_left (hbox i).2 hscale.le
    have hlength : (2 / (b - a)) * (b - a) = 2 :=
      div_mul_cancel₀ 2 (ne_of_gt (sub_pos.mpr hab))
    dsimp [expandedNodes, affineNodes]
    constructor <;> nlinarith

theorem expandedNodes_improves_energy {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hadm : Admissible nodes) (left right : Fin n)
    (hmin : ∀ i, nodes left ≤ nodes i) (hmax : ∀ i, nodes i ≤ nodes right)
    (hspan : nodes left < nodes right) (hshort : nodes right - nodes left < 2)
    (henergy : energy nodes < 2) :
    energy (expandedNodes nodes (nodes left) (nodes right)) < energy nodes := by
  have hL : 0 < nodes right - nodes left := sub_pos.mpr hspan
  have hleft := outside_left_integral_lower hn hadm.1 left hmin (hadm.2 left).1
  have hright := outside_right_integral_lower hn hadm.1 right hmax (hadm.2 right).2
  have hsplit := hull_energy_decomposition nodes (nodes left) (nodes right)
  have hinside : (∫ x in nodes left..nodes right, squareSum nodes x) < nodes right - nodes left := by
    linarith
  have hproduct := mul_pos (sub_pos.mpr hshort) (sub_pos.mpr hinside)
  have houtside := mul_nonneg hL.le (show 0 ≤
    (∫ x in (-1 : ℝ)..nodes left, squareSum nodes x) +
    (∫ x in nodes right..(1 : ℝ), squareSum nodes x) -
    (2 - (nodes right - nodes left)) by linarith)
  rw [expandedNodes_energy nodes hspan, div_mul_eq_mul_div]
  apply (div_lt_iff₀ hL).2
  nlinarith

end Erdos1131


end
end PrivateSource_EndpointReduction


                                       
section PrivateSource_PolynomialEncoding

                                                                         

open Polynomial MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

def coefficientMoment {A : Type*} [CommRing A] [Algebra ℚ A] (p : A[X]) : A :=
  p.sum fun k a => a * algebraMap ℚ A (moment k)

theorem coefficientMoment_add {A : Type*} [CommRing A] [Algebra ℚ A] (p q : A[X]) :
    coefficientMoment (p + q) = coefficientMoment p + coefficientMoment q :=
  Polynomial.sum_add_index p q (fun k a => a * algebraMap ℚ A (moment k))
    (fun _ => by simp) (fun _ _ _ => add_mul _ _ _)

theorem coefficientMoment_monomial {A : Type*} [CommRing A] [Algebra ℚ A]
    (k : ℕ) (a : A) :
    coefficientMoment (Polynomial.monomial k a) = a * algebraMap ℚ A (moment k) :=
  Polynomial.sum_monomial_index a (fun k a => a * algebraMap ℚ A (moment k)) (by simp)

theorem coefficientMoment_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (p : A[X]) :
    coefficientMoment (p.map φ.toRingHom) = φ (coefficientMoment p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, coefficientMoment_add, coefficientMoment_add,
      map_add, hp, hq]
  | monomial k a =>
    simp only [Polynomial.map_monomial, coefficientMoment_monomial, map_mul, φ.commutes]
    rfl

theorem coefficientMoment_real (p : ℝ[X]) :
    coefficientMoment p = ∫ x in (-1 : ℝ)..1, p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientMoment_add, hp, hq]
    simp only [Polynomial.eval_add]
    exact (intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)).symm
  | monomial k a =>
    rw [coefficientMoment_monomial]
    simp only [Polynomial.eval_monomial]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [moment]

def algebraicDelta {A : Type*} [CommRing A] {n : ℕ} (nodes : Fin n → A) : A :=
  (Matrix.vandermonde nodes).det

theorem algebraicDelta_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {n : ℕ} (nodes : Fin n → A) :
    φ (algebraicDelta nodes) = algebraicDelta (fun i => φ (nodes i)) := by
  unfold algebraicDelta
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

def encodingDenominator {A : Type*} [CommRing A] {n : ℕ} (nodes : Fin n → A) : A :=
  algebraicDelta nodes ^ 2

def encodingNumerator {A : Type*} [CommRing A] [Algebra ℚ A]
    {n : ℕ} (nodes : Fin n → A) (scale : A) : A :=
  ∑ i, coefficientMoment (algebraicDelta
    (Function.update (fun j => Polynomial.C (nodes j)) i (Polynomial.C scale * Polynomial.X)) ^ 2)

theorem encodingDenominator_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {n : ℕ} (nodes : Fin n → A) :
    φ (encodingDenominator nodes) = encodingDenominator (fun i => φ (nodes i)) := by
  simp only [encodingDenominator, map_pow, algebraicDelta_map]

theorem polynomial_algebraicDelta_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {n : ℕ} (nodes : Fin n → A[X]) :
    (algebraicDelta nodes).map φ = algebraicDelta (fun i => (nodes i).map φ) :=
  algebraicDelta_map (Polynomial.mapRingHom φ) nodes

theorem encodingNumerator_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    {n : ℕ} (nodes : Fin n → A) (scale : A) :
    φ (encodingNumerator nodes scale) =
      encodingNumerator (fun i => φ (nodes i)) (φ scale) := by
  unfold encodingNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← coefficientMoment_map φ, Polynomial.map_pow, polynomial_algebraicDelta_map]
  apply congrArg coefficientMoment
  apply congrArg (fun p : B[X] => p ^ 2)
  apply congrArg algebraicDelta
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hji]

theorem polynomial_delta_eval {n : ℕ} (nodes : Fin n → ℝ)
    (i : Fin n) (scale x : ℝ) :
    (algebraicDelta (Function.update (fun j => Polynomial.C (nodes j)) i
      (Polynomial.C scale * Polynomial.X))).eval x =
      delta (Function.update nodes i (scale * x)) := by
  have h := algebraicDelta_map (Polynomial.evalRingHom x)
    (Function.update (fun j => Polynomial.C (nodes j)) i (Polynomial.C scale * Polynomial.X))
  change _ = algebraicDelta _
  refine h.trans ?_
  congr 1
  ext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hji]

theorem encodingNumerator_real {n : ℕ} (nodes : Fin n → ℝ) (scale : ℝ) :
    encodingNumerator nodes scale =
      ∑ i, ∫ x in (-1 : ℝ)..1, delta (Function.update nodes i (scale * x)) ^ 2 := by
  unfold encodingNumerator
  apply Finset.sum_congr rfl
  intro i hi
  rw [coefficientMoment_real]
  simp only [Polynomial.eval_pow, polynomial_delta_eval]

theorem encodingNumerator_nonneg {n : ℕ} (nodes : Fin n → ℝ) (scale : ℝ) :
    0 ≤ encodingNumerator nodes scale := by
  rw [encodingNumerator_real]
  exact Finset.sum_nonneg (fun i hi =>
    intervalIntegral.integral_nonneg (by norm_num) (fun x hx => sq_nonneg _))

theorem encodingNumerator_affine {n : ℕ} {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) {scale : ℝ} (hscale : scale ≠ 0) :
    encodingNumerator (affineNodes nodes scale 0) scale =
      encodingDenominator (affineNodes nodes scale 0) * energy nodes := by
  have haffine : Function.Injective (affineNodes nodes scale 0) := by
    intro i j hij
    apply hinj
    exact mul_left_cancel₀ hscale (by simpa only [affineNodes, add_zero] using hij)
  have hcard (i : Fin n) (x : ℝ) :
      cardinal (affineNodes nodes scale 0) i (scale * x) = cardinal nodes i x := by
    simpa only [add_zero] using cardinal_affine nodes hscale 0 x i
  rw [encodingNumerator_real]
  simp_rw [delta_update haffine, hcard, mul_pow, intervalIntegral.integral_mul_const]
  rw [← Finset.sum_mul]
  have hint : ∀ i : Fin n, IntervalIntegrable
      (fun x => cardinal nodes i x ^ 2) volume (-1 : ℝ) 1 := by
    intro i
    exact ((cardinalPolynomial nodes i).continuous.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  exact mul_comm _ _

end Erdos1131


end
end PrivateSource_PolynomialEncoding


                                
section PrivateSource_GapEncoding

                                                                      

open Polynomial
open scoped BigOperators

noncomputable section

namespace Erdos1131

def gapPrefix {A : Type*} [CommRing A] {k : ℕ}
    (gaps : Fin k → A) (i : Fin (k + 1)) : A :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), gaps j

def gapTotal {A : Type*} [CommRing A] {k : ℕ} (u : Fin k → A) : A :=
  ∑ j, u j ^ 2

def gapNodes {A : Type*} [CommRing A] {k : ℕ}
    (u : Fin k → A) (i : Fin (k + 1)) : A :=
  -gapTotal u + 2 * gapPrefix (fun j => u j ^ 2) i

theorem gapPrefix_zero {A : Type*} [CommRing A] {k : ℕ} (gaps : Fin k → A) :
    gapPrefix gaps 0 = 0 := by
  simp [gapPrefix]

theorem gapPrefix_last {A : Type*} [CommRing A] {k : ℕ} (gaps : Fin k → A) :
    gapPrefix gaps (Fin.last k) = ∑ j, gaps j := by
  have hfilter : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro j hj
    exact j.isLt
  simp only [gapPrefix, Fin.val_last, hfilter]

theorem gapPrefix_succ {A : Type*} [CommRing A] {k : ℕ}
    (gaps : Fin k → A) (i : Fin k) :
    gapPrefix gaps i.succ = gapPrefix gaps i.castSucc + gaps i := by
  have hfilter : Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hv : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
        omega
    · rintro (rfl | hj) <;> omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
  simp only [gapPrefix, Fin.val_succ, Fin.val_castSucc, hfilter,
    Finset.sum_insert hnot, add_comm]

theorem gapNodes_zero {A : Type*} [CommRing A] {k : ℕ} (u : Fin k → A) :
    gapNodes u 0 = -gapTotal u := by simp [gapNodes, gapPrefix_zero]

theorem gapNodes_last {A : Type*} [CommRing A] {k : ℕ} (u : Fin k → A) :
    gapNodes u (Fin.last k) = gapTotal u := by
  rw [gapNodes, gapPrefix_last]
  unfold gapTotal
  ring

theorem gapNodes_succ {A : Type*} [CommRing A] {k : ℕ}
    (u : Fin k → A) (i : Fin k) :
    gapNodes u i.succ = gapNodes u i.castSucc + 2 * u i ^ 2 := by
  simp only [gapNodes, gapPrefix_succ]
  ring

theorem gapTotal_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {k : ℕ} (u : Fin k → A) :
    φ (gapTotal u) = gapTotal (fun j => φ (u j)) := by
  simp [gapTotal]

theorem gapNodes_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {k : ℕ} (u : Fin k → A) (i : Fin (k + 1)) :
    φ (gapNodes u i) = gapNodes (fun j => φ (u j)) i := by
  have htwo : φ (2 : A) = (2 : B) := by
    rw [show (2 : A) = 1 + 1 by ring, map_add, map_one]
    ring
  simp [gapNodes, gapPrefix, gapTotal, htwo]

theorem gapTotal_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ gapTotal u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gapTotal_pos {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, u i ≠ 0) : 0 < gapTotal u := by
  apply Finset.sum_pos'
  · intro i hi
    exact sq_nonneg _
  · exact ⟨⟨0, hk⟩, Finset.mem_univ _, sq_pos_of_ne_zero (hu _)⟩

theorem gapNodes_strictMono {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, u i ≠ 0) :
    StrictMono (gapNodes u) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [gapNodes_succ]
  have hsq := sq_pos_of_ne_zero (hu i)
  linarith

theorem gapNodes_injective_iff {k : ℕ} (u : Fin k → ℝ) :
    Function.Injective (gapNodes u) ↔ ∀ i, u i ≠ 0 := by
  constructor
  · intro hinj i hi
    have heq : gapNodes u i.succ = gapNodes u i.castSucc := by
      simp only [gapNodes_succ, hi, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have hv := congrArg Fin.val (hinj heq)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  · intro hu
    exact (gapNodes_strictMono hu).injective

def numeratorPolynomial (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  encodingNumerator (gapNodes (fun i : Fin k => MvPolynomial.X i))
    (gapTotal (fun i : Fin k => MvPolynomial.X i))

def denominatorPolynomial (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  encodingDenominator (gapNodes (fun i : Fin k => MvPolynomial.X i))

theorem numeratorPolynomial_eval {k : ℕ} (u : Fin k → ℝ) :
    MvPolynomial.aeval u (numeratorPolynomial k) =
      encodingNumerator (gapNodes u) (gapTotal u) := by
  rw [numeratorPolynomial, encodingNumerator_map]
  congr 1
  · funext i
    change (MvPolynomial.aeval u).toRingHom _ = _
    rw [gapNodes_map]
    simp
  · change (MvPolynomial.aeval u).toRingHom _ = _
    rw [gapTotal_map]
    simp

theorem denominatorPolynomial_eval {k : ℕ} (u : Fin k → ℝ) :
    MvPolynomial.aeval u (denominatorPolynomial k) = encodingDenominator (gapNodes u) := by
  unfold denominatorPolynomial
  change (MvPolynomial.aeval u).toRingHom _ = _
  rw [encodingDenominator_map]
  congr 1
  funext i
  change (MvPolynomial.aeval u).toRingHom _ = _
  rw [gapNodes_map]
  simp

theorem numeratorPolynomial_eval_nonneg {k : ℕ} (u : Fin k → ℝ) :
    0 ≤ MvPolynomial.aeval u (numeratorPolynomial k) := by
  rw [numeratorPolynomial_eval]
  exact encodingNumerator_nonneg _ _

theorem denominatorPolynomial_eval_pos_iff {k : ℕ} (u : Fin k → ℝ) :
    0 < MvPolynomial.aeval u (denominatorPolynomial k) ↔ ∀ i, u i ≠ 0 := by
  rw [denominatorPolynomial_eval]
  change 0 < denominator (gapNodes u) ↔ ∀ i, u i ≠ 0
  rw [denominator_pos_iff, gapNodes_injective_iff]

theorem gapPrefix_nonneg {k : ℕ} (u : Fin k → ℝ) (i : Fin (k + 1)) :
    0 ≤ gapPrefix (fun j => u j ^ 2) i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gapPrefix_le_total {k : ℕ} (u : Fin k → ℝ) (i : Fin (k + 1)) :
    gapPrefix (fun j => u j ^ 2) i ≤ gapTotal u := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)

def normalizedGapNodes {k : ℕ} (u : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  gapNodes u i / gapTotal u

theorem normalizedGapNodes_admissible {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, u i ≠ 0) : Admissible (normalizedGapNodes u) := by
  have hT := gapTotal_pos hk hu
  constructor
  · intro i j hij
    apply (gapNodes_injective_iff u).2 hu
    exact (div_left_inj' (ne_of_gt hT)).1 hij
  · intro i
    constructor
    · apply (le_div_iff₀ hT).2
      have hprefix := gapPrefix_nonneg u i
      dsimp [gapNodes]
      linarith
    · apply (div_le_iff₀ hT).2
      have hprefix := gapPrefix_le_total u i
      dsimp [gapNodes]
      linarith

theorem normalizedGapNodes_endpoints {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, u i ≠ 0) :
    normalizedGapNodes u 0 = -1 ∧ normalizedGapNodes u (Fin.last k) = 1 := by
  have hT := ne_of_gt (gapTotal_pos hk hu)
  simp [normalizedGapNodes, gapNodes_zero, gapNodes_last, hT]

theorem gapNodes_eq_affine {k : ℕ} {u : Fin k → ℝ} (hT : gapTotal u ≠ 0) :
    gapNodes u = affineNodes (normalizedGapNodes u) (gapTotal u) 0 := by
  funext i
  dsimp [affineNodes, normalizedGapNodes]
  field_simp
  ring

theorem numerator_div_denominator_eq_energy {k : ℕ} (hk : 0 < k)
    {u : Fin k → ℝ} (hu : ∀ i, u i ≠ 0) :
    MvPolynomial.aeval u (numeratorPolynomial k) /
      MvPolynomial.aeval u (denominatorPolynomial k) = energy (normalizedGapNodes u) := by
  rw [numeratorPolynomial_eval, denominatorPolynomial_eval]
  have hD : encodingDenominator (gapNodes u) ≠ 0 := by
    exact ne_of_gt ((denominator_pos_iff _).2 ((gapNodes_injective_iff u).2 hu))
  apply (div_eq_iff hD).2
  have hN := encodingNumerator_affine (normalizedGapNodes_admissible hk hu).1
    (ne_of_gt (gapTotal_pos hk hu))
  rw [← gapNodes_eq_affine (ne_of_gt (gapTotal_pos hk hu))] at hN
  simpa only [mul_comm] using hN

theorem gapPrefix_differences {k : ℕ} (nodes : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    gapPrefix (fun j => nodes j.succ - nodes j.castSucc) i = nodes i - nodes 0 := by
  induction i using Fin.induction with
  | zero => simp [gapPrefix_zero]
  | succ i ih =>
    rw [gapPrefix_succ, ih]
    ring

theorem sum_gap_differences {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (nodes i.succ - nodes i.castSucc) = nodes (Fin.last k) - nodes 0 := by
  simpa only [gapPrefix_last] using gapPrefix_differences nodes (Fin.last k)

end Erdos1131


end
end PrivateSource_GapEncoding


                                       
section PrivateSource_GapParametrization

                                                                                    

open scoped BigOperators

noncomputable section

namespace Erdos1131

def sqrtGaps {k : ℕ} (nodes : Fin (k + 1) → ℝ) (i : Fin k) : ℝ :=
  Real.sqrt ((nodes i.succ - nodes i.castSucc) / 2)

theorem sqrtGaps_pos {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (i : Fin k) : 0 < sqrtGaps nodes i := by
  apply Real.sqrt_pos.mpr
  apply div_pos _ (by norm_num)
  exact sub_pos.mpr (hmono (by exact_mod_cast Nat.lt_succ_self i.val))

theorem sqrtGaps_sq {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (i : Fin k) :
    sqrtGaps nodes i ^ 2 = (nodes i.succ - nodes i.castSucc) / 2 := by
  apply Real.sq_sqrt
  apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (hmono.monotone (by exact_mod_cast Nat.le_succ i.val))

theorem gapTotal_sqrtGaps {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (hleft : nodes 0 = -1) (hright : nodes (Fin.last k) = 1) :
    gapTotal (sqrtGaps nodes) = 1 := by
  unfold gapTotal
  simp_rw [sqrtGaps_sq hmono]
  rw [← Finset.sum_div, sum_gap_differences, hleft, hright]
  norm_num

theorem gapPrefix_sqrtGaps {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (i : Fin (k + 1)) :
    gapPrefix (fun j => sqrtGaps nodes j ^ 2) i = (nodes i - nodes 0) / 2 := by
  unfold gapPrefix
  simp_rw [sqrtGaps_sq hmono]
  rw [← Finset.sum_div]
  change gapPrefix (fun j => nodes j.succ - nodes j.castSucc) i / 2 = _
  rw [gapPrefix_differences]

theorem gapNodes_sqrtGaps {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (hleft : nodes 0 = -1) (hright : nodes (Fin.last k) = 1) :
    gapNodes (sqrtGaps nodes) = nodes := by
  funext i
  unfold gapNodes
  rw [gapTotal_sqrtGaps hmono hleft hright, gapPrefix_sqrtGaps hmono, hleft]
  ring

theorem normalizedGapNodes_sqrtGaps {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hmono : StrictMono nodes) (hleft : nodes 0 = -1) (hright : nodes (Fin.last k) = 1) :
    normalizedGapNodes (sqrtGaps nodes) = nodes := by
  funext i
  unfold normalizedGapNodes
  rw [gapTotal_sqrtGaps hmono hleft hright, gapNodes_sqrtGaps hmono hleft hright, div_one]

theorem normalizedGapNodes_strictMono {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, u i ≠ 0) : StrictMono (normalizedGapNodes u) := by
  intro i j hij
  exact div_lt_div_of_pos_right (gapNodes_strictMono hu hij) (gapTotal_pos hk hu)

def OrderedEndpoints {k : ℕ} (nodes : Fin (k + 1) → ℝ) : Prop :=
  StrictMono nodes ∧ nodes 0 = -1 ∧ nodes (Fin.last k) = 1

theorem normalizedGapNodes_orderedEndpoints {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, u i ≠ 0) : OrderedEndpoints (normalizedGapNodes u) :=
  ⟨normalizedGapNodes_strictMono hk hu, normalizedGapNodes_endpoints hk hu⟩

theorem squared_gap_parametrization_surjective {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (h : OrderedEndpoints nodes) :
    ∃ u : Fin k → ℝ, (∀ i, u i ≠ 0) ∧ normalizedGapNodes u = nodes := by
  exact ⟨sqrtGaps nodes, fun i => ne_of_gt (sqrtGaps_pos h.1 i),
    normalizedGapNodes_sqrtGaps h.1 h.2.1 h.2.2⟩

def thresholdExpression (k : ℕ) (t : ℝ) (u : Fin k → ℝ) : ℝ :=
  MvPolynomial.aeval u (numeratorPolynomial k) -
    t * MvPolynomial.aeval u (denominatorPolynomial k)

theorem denominatorPolynomial_eval_nonneg {k : ℕ} (u : Fin k → ℝ) :
    0 ≤ MvPolynomial.aeval u (denominatorPolynomial k) := by
  rw [denominatorPolynomial_eval]
  exact sq_nonneg _

theorem thresholdExpression_nonneg_iff {k : ℕ} (hk : 0 < k) (t : ℝ)
    {u : Fin k → ℝ} (hu : ∀ i, u i ≠ 0) :
    0 ≤ thresholdExpression k t u ↔ t ≤ energy (normalizedGapNodes u) := by
  have hD := (denominatorPolynomial_eval_pos_iff u).2 hu
  have hratio := numerator_div_denominator_eq_energy hk hu
  apply Iff.trans (sub_nonneg : _)
  constructor
  · intro h
    rw [← hratio]
    exact (le_div_iff₀ hD).2 h
  · intro h
    rw [← hratio] at h
    exact (le_div_iff₀ hD).1 h

theorem thresholdExpression_collision_nonneg {k : ℕ} (t : ℝ) (u : Fin k → ℝ)
    (hcollision : ¬ ∀ i, u i ≠ 0) : 0 ≤ thresholdExpression k t u := by
  have hnotpos : ¬ 0 < MvPolynomial.aeval u (denominatorPolynomial k) := by
    simpa only [denominatorPolynomial_eval_pos_iff] using hcollision
  have hzero : MvPolynomial.aeval u (denominatorPolynomial k) = 0 :=
    le_antisymm (le_of_not_gt hnotpos) (denominatorPolynomial_eval_nonneg u)
  simpa only [thresholdExpression, hzero, mul_zero, sub_zero]
    using numeratorPolynomial_eval_nonneg u

theorem thresholdExpression_globally_nonnegative_iff {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (∀ u : Fin k → ℝ, 0 ≤ thresholdExpression k t u) ↔
      ∀ nodes : Fin (k + 1) → ℝ, OrderedEndpoints nodes → t ≤ energy nodes := by
  constructor
  · intro h nodes hnodes
    obtain ⟨u, hu, hparam⟩ := squared_gap_parametrization_surjective hnodes
    have hbound := (thresholdExpression_nonneg_iff hk t hu).1 (h u)
    simpa only [hparam] using hbound
  · intro h u
    by_cases hu : ∀ i, u i ≠ 0
    · exact (thresholdExpression_nonneg_iff hk t hu).2
        (h _ (normalizedGapNodes_orderedEndpoints hk hu))
    · exact thresholdExpression_collision_nonneg t u hu

end Erdos1131


end
end PrivateSource_GapParametrization


                                    
section PrivateSource_HomogeneousLift

                                                                           

open Filter
open scoped BigOperators Topology

noncomputable section

namespace Erdos1131.HomogeneousLift

def IsHomogeneous {k : ℕ} (degree : ℕ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ t x, f (t • x) = t ^ degree * f x

def penalty {k : ℕ} (r : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, x i ^ (2 * (r + 1))

def lift {k : ℕ} (r : ℕ) (p : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  p x + penalty r x

theorem penalty_nonneg {k : ℕ} (r : ℕ) (x : Fin k → ℝ) : 0 ≤ penalty r x := by
  apply Finset.sum_nonneg
  intro i hi
  exact (show Even (2 * (r + 1)) from ⟨r + 1, by omega⟩).pow_nonneg _

theorem penalty_pos {k : ℕ} (r : ℕ) {x : Fin k → ℝ} (hx : x ≠ 0) :
    0 < penalty r x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  apply Finset.sum_pos'
  · intro j hj
    exact (show Even (2 * (r + 1)) from ⟨r + 1, by omega⟩).pow_nonneg _
  · exact ⟨i, Finset.mem_univ _,
      (show Even (2 * (r + 1)) from ⟨r + 1, by omega⟩).pow_pos hi⟩

theorem penalty_zero {k : ℕ} (r : ℕ) : penalty (k := k) r 0 = 0 := by
  simp [penalty]

theorem penalty_homogeneous {k : ℕ} (r : ℕ) :
    IsHomogeneous (2 * (r + 1)) (penalty (k := k) r) := by
  intro t x
  simp [penalty, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem penalty_differentiable {k : ℕ} (r : ℕ) :
    Differentiable ℝ (penalty (k := k) r) := by
  unfold penalty
  fun_prop

theorem homogeneous_zero {k degree : ℕ} {p : (Fin k → ℝ) → ℝ}
    (hd : degree ≠ 0) (hp : IsHomogeneous degree p) : p 0 = 0 := by
  have h := hp 0 0
  simpa [hd] using h

theorem euler_identity {k degree : ℕ} {p : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hp : IsHomogeneous degree p) (hpd : DifferentiableAt ℝ p x) :
    (fderiv ℝ p x) x = (degree : ℝ) * p x := by
  simpa [nsmul_eq_mul] using
    hpd.hasFDerivAt.apply_self_eq_nsmul_of_homogeneous
      (fun t y => by simpa [smul_eq_mul] using hp t y)

theorem negative_of_nonzero_critical_point {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    {x : Fin k → ℝ} (hpd : DifferentiableAt ℝ p x)
    (hx : x ≠ 0) (hcritical : fderiv ℝ (lift r p) x = 0) : p x < 0 := by
  have hgd := (penalty_differentiable (k := k) r).differentiableAt (x := x)
  have hpe := euler_identity hp hpd
  have hge := euler_identity (penalty_homogeneous r) hgd
  change fderiv ℝ (p + penalty r) x = 0 at hcritical
  rw [fderiv_add hpd hgd] at hcritical
  have hbalance := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ => L x) hcritical
  simp only [add_apply, zero_apply, hpe, hge] at hbalance
  have hgpos := penalty_pos r hx
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  push_cast at hbalance
  nlinarith

theorem negative_lift_exists {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    {v : Fin k → ℝ} (hv : p v < 0) : ∃ x, lift r p x < 0 := by
  have hpzero : p 0 = 0 := homogeneous_zero (by omega) hp
  have hvzero : v ≠ 0 := by
    rintro rfl
    linarith
  have hgpos : 0 < penalty r v := penalty_pos r hvzero
  let s : ℝ := Real.sqrt (-p v / (2 * penalty r v))
  have hspos : 0 < s := Real.sqrt_pos.2 (div_pos (neg_pos.2 hv) (by positivity))
  have hsquare : s ^ 2 = -p v / (2 * penalty r v) := by
    exact Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hv.le) (by positivity))
  have hproduct : s ^ 2 * penalty r v = -p v / 2 := by
    have h := (eq_div_iff (by positivity : 2 * penalty r v ≠ 0)).mp hsquare
    nlinarith
  refine ⟨s • v, ?_⟩
  have hform : lift r p (s • v) = s ^ (2 * r) * (p v + s ^ 2 * penalty r v) := by
    rw [lift, hp, penalty_homogeneous r]
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    ring
  rw [hform]
  apply mul_neg_of_pos_of_neg (pow_pos hspos _)
  linarith

theorem exists_nonzero_critical_of_negative {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    (hmin : ∃ x, ∀ y, lift r p x ≤ lift r p y)
    {v : Fin k → ℝ} (hv : p v < 0) :
    ∃ x, x ≠ 0 ∧ fderiv ℝ (lift r p) x = 0 := by
  obtain ⟨w, hw⟩ := negative_lift_exists hr hp hv
  obtain ⟨x, hx⟩ := hmin
  have hxneg : lift r p x < 0 := lt_of_le_of_lt (hx w) hw
  have hxzero : x ≠ 0 := by
    rintro rfl
    have hpzero : p 0 = 0 := homogeneous_zero (by omega) hp
    simp [lift, hpzero, penalty_zero] at hxneg
  refine ⟨x, hxzero, ?_⟩
  have hlocal : IsLocalMin (lift r p) x := Filter.Eventually.of_forall hx
  exact hlocal.fderiv_eq_zero

theorem norm_pow_le_penalty {k : ℕ} (r : ℕ) (x : Fin k → ℝ) :
    ‖x‖ ^ (2 * (r + 1)) ≤ penalty r x := by
  classical
  by_cases hx : x = 0
  · simp [hx, penalty_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin k => ‖x i‖) ⟨i, Finset.mem_univ _⟩
  have hn : ‖x‖ = ‖x j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => hmax i (Finset.mem_univ _)))
    (norm_le_pi_norm x j)
  have heven : Even (2 * (r + 1)) := ⟨r + 1, by omega⟩
  calc
    ‖x‖ ^ (2 * (r + 1)) = x j ^ (2 * (r + 1)) := by
      rw [hn, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (heven.pow_nonneg _)]
    _ ≤ penalty r x := Finset.single_le_sum (fun i _ => heven.pow_nonneg (x i)) hj

theorem homogeneous_growth_bound {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p) (hpc : Continuous p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |p x| ≤ C * ‖x‖ ^ (2 * r) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin k → ℝ) 1).bddAbove_image
    hpc.abs.continuousOn
  have hb : ∀ y : Fin k → ℝ, ‖y‖ ≤ 1 → |p y| ≤ max C 0 := by
    intro y hy
    exact (hC ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy, rfl⟩).trans
      (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp only [hx, homogeneous_zero (by omega : 2 * r ≠ 0) hp, norm_zero, abs_zero]
    exact mul_nonneg (le_max_right _ _) (pow_nonneg (by norm_num) _)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let y : Fin k → ℝ := ‖x‖⁻¹ • x
  have hny : ‖y‖ ≤ 1 := by
    simp [y, norm_smul, norm_inv, hnx]
  have hscale : ‖x‖ • y = x := by
    simp [y, smul_smul, hnx]
  have hp_scale : p x = ‖x‖ ^ (2 * r) * p y := by
    rw [← hscale, hp]
    rw [hscale]
  rw [hp_scale, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb y hny)
    (pow_nonneg (norm_nonneg x) (2 * r))

theorem global_minimum_exists {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p) (hpc : Continuous p) :
    ∃ x, ∀ y, lift r p x ≤ lift r p y := by
  obtain ⟨C, hC, hbound⟩ := homogeneous_growth_bound hr hp hpc
  let R : ℝ := C + 2
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have houtside : ∀ y : Fin k → ℝ, R ≤ ‖y‖ → 0 ≤ lift r p y := by
    intro y hy
    have hp_bound := (abs_le.mp (hbound y)).1
    have hg_bound := norm_pow_le_penalty r y
    have hnormsq : 0 ≤ ‖y‖ ^ 2 - C := by dsimp [R] at hy; nlinarith
    have hprod := mul_nonneg (pow_nonneg (norm_nonneg y) (2 * r)) hnormsq
    have hpower : ‖y‖ ^ (2 * (r + 1)) = ‖y‖ ^ (2 * r) * ‖y‖ ^ 2 := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    rw [hpower] at hg_bound
    dsimp [lift]
    nlinarith
  have hcont : Continuous (lift r p) := hpc.add (penalty_differentiable r).continuous
  have hzero : (0 : Fin k → ℝ) ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall] using hR
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_isMinOn
    ⟨0, hzero⟩ hcont.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 R
  · exact hmin hy
  · have hxval : lift r p x ≤ 0 := by
      have h := hmin hzero
      simpa [lift, homogeneous_zero (by omega : 2 * r ≠ 0) hp, penalty_zero] using h
    have hyR : R ≤ ‖y‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hy.le
    exact hxval.trans (houtside y hyR)

theorem exists_nonzero_critical_iff {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    (hpd : Differentiable ℝ p) :
    (∃ x, x ≠ 0 ∧ fderiv ℝ (lift r p) x = 0) ↔ ∃ x, p x < 0 := by
  constructor
  · rintro ⟨x, hx, hc⟩
    exact ⟨x, negative_of_nonzero_critical_point hr hp (hpd x) hx hc⟩
  · rintro ⟨x, hx⟩
    exact exists_nonzero_critical_of_negative hr hp
      (global_minimum_exists hr hp hpd.continuous) hx

theorem homogeneous_fderiv_zero {k degree : ℕ} (hd : 1 < degree)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous degree p)
    (hpd : DifferentiableAt ℝ p 0) : fderiv ℝ p 0 = 0 := by
  ext v
  have hline := hpd.hasFDerivAt.hasLineDerivAt v
  change HasDerivAt (fun t : ℝ => p (0 + t • v)) ((fderiv ℝ p 0) v) 0 at hline
  simp only [zero_add] at hline
  have heq : (fun t : ℝ => p (t • v)) = (fun t : ℝ => t ^ degree * p v) :=
    funext (fun t => hp t v)
  rw [heq] at hline
  have hpower : HasDerivAt (fun t : ℝ => t ^ degree * p v) 0 0 := by
    convert (hasDerivAt_pow degree (0 : ℝ)).mul_const (p v) using 1
    simp [show degree - 1 ≠ 0 by omega]
  simpa only [zero_apply] using hline.unique hpower

theorem lift_fderiv_zero {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    (hpd : DifferentiableAt ℝ p 0) : fderiv ℝ (lift r p) 0 = 0 := by
  have hgd := (penalty_differentiable (k := k) r).differentiableAt (x := 0)
  change fderiv ℝ (p + penalty r) 0 = 0
  rw [fderiv_add hpd hgd, homogeneous_fderiv_zero (by omega) hp hpd,
    homogeneous_fderiv_zero (by omega) (penalty_homogeneous r) hgd, add_zero]

theorem critical_points_singleton_iff_nonnegative {k r : ℕ} (hr : 0 < r)
    {p : (Fin k → ℝ) → ℝ} (hp : IsHomogeneous (2 * r) p)
    (hpd : Differentiable ℝ p) :
    {x | fderiv ℝ (lift r p) x = 0} = {0} ↔ ∀ x, 0 ≤ p x := by
  constructor
  · intro hset x
    by_contra hnonneg
    have hneg : p x < 0 := lt_of_not_ge hnonneg
    obtain ⟨y, hy, hcritical⟩ := (exists_nonzero_critical_iff hr hp hpd).2 ⟨x, hneg⟩
    have hymem : y ∈ ({0} : Set (Fin k → ℝ)) := by
      rw [← hset]
      exact hcritical
    exact hy (Set.mem_singleton_iff.mp hymem)
  · intro hnonneg
    ext x
    change fderiv ℝ (lift r p) x = 0 ↔ x = 0
    constructor
    · intro hcritical
      by_contra hx
      exact (not_lt_of_ge (hnonneg x))
        (negative_of_nonzero_critical_point hr hp (hpd x) hx hcritical)
    · rintro rfl
      exact lift_fderiv_zero hr hp (hpd 0)

end Erdos1131.HomogeneousLift


end
end PrivateSource_HomogeneousLift


                                        
section PrivateSource_EncodingHomogeneity

                                                                                          

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem twice_sum_fin_val (n : ℕ) :
    2 * (∑ i : Fin n, i.val) = n * (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n]
  have h := Finset.sum_range_id_mul_two n
  simpa only [mul_comm] using h

theorem algebraicDelta_mul {A : Type*} [CommRing A] {n : ℕ}
    (s : A) (nodes : Fin n → A) :
    algebraicDelta (fun i => s * nodes i) =
      s ^ (∑ i : Fin n, i.val) * algebraicDelta nodes := by
  have hmatrix : Matrix.vandermonde (fun i => s * nodes i) =
      Matrix.of (fun i j => s ^ j.val * Matrix.vandermonde nodes i j) := by
    ext i j
    simp only [Matrix.vandermonde_apply, mul_pow, Matrix.of_apply]
  unfold algebraicDelta
  rw [hmatrix, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]

theorem gapTotal_mul {A : Type*} [CommRing A] {k : ℕ} (s : A) (u : Fin k → A) :
    gapTotal (fun i => s * u i) = s ^ 2 * gapTotal u := by
  simp only [gapTotal, mul_pow, Finset.mul_sum]

theorem gapNodes_mul {A : Type*} [CommRing A] {k : ℕ}
    (s : A) (u : Fin k → A) (i : Fin (k + 1)) :
    gapNodes (fun j => s * u j) i = s ^ 2 * gapNodes u i := by
  have hprefix : gapPrefix (fun j => (s * u j) ^ 2) i =
      s ^ 2 * gapPrefix (fun j => u j ^ 2) i := by
    simp only [gapPrefix, mul_pow, Finset.mul_sum]
  change -gapTotal (fun j => s * u j) + 2 * gapPrefix (fun j => (s * u j) ^ 2) i =
    s ^ 2 * (-gapTotal u + 2 * gapPrefix (fun j => u j ^ 2) i)
  rw [gapTotal_mul, hprefix]
  ring

theorem scaled_updated_gapNodes {A : Type*} [CommRing A] {k : ℕ}
    (s : A) (u : Fin k → A) (i : Fin (k + 1)) (x : A) :
    Function.update (gapNodes (fun j => s * u j)) i (gapTotal (fun j => s * u j) * x) =
      fun j => s ^ 2 * Function.update (gapNodes u) i (gapTotal u * x) j := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self, gapTotal_mul]
    ring
  · simp only [Function.update_of_ne hji, gapNodes_mul]

theorem gap_degree_identity (k : ℕ) :
    2 * ((∑ i : Fin (k + 1), i.val) * 2) = 2 * ((k + 1) * k) := by
  rw [← mul_assoc, twice_sum_fin_val]
  simp only [Nat.add_sub_cancel]
  omega

theorem updated_delta_homogeneous {k : ℕ} (s : ℝ) (u : Fin k → ℝ)
    (i : Fin (k + 1)) (x : ℝ) :
    delta (Function.update (gapNodes (s • u)) i (gapTotal (s • u) * x)) ^ 2 =
      s ^ (2 * ((k + 1) * k)) *
        delta (Function.update (gapNodes u) i (gapTotal u * x)) ^ 2 := by
  change delta (Function.update (gapNodes (fun j => s * u j)) i
    (gapTotal (fun j => s * u j) * x)) ^ 2 = _
  rw [scaled_updated_gapNodes]
  change algebraicDelta (fun j => s ^ 2 *
    Function.update (gapNodes u) i (gapTotal u * x) j) ^ 2 = _
  rw [algebraicDelta_mul, mul_pow, ← pow_mul, ← pow_mul, gap_degree_identity]
  rfl

theorem numerator_homogeneous (k : ℕ) :
    HomogeneousLift.IsHomogeneous (2 * ((k + 1) * k))
      (fun u : Fin k → ℝ => MvPolynomial.aeval u (numeratorPolynomial k)) := by
  intro s u
  dsimp only
  rw [numeratorPolynomial_eval, numeratorPolynomial_eval,
    encodingNumerator_real, encodingNumerator_real]
  simp_rw [updated_delta_homogeneous, intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum]

theorem denominator_homogeneous (k : ℕ) :
    HomogeneousLift.IsHomogeneous (2 * ((k + 1) * k))
      (fun u : Fin k → ℝ => MvPolynomial.aeval u (denominatorPolynomial k)) := by
  intro s u
  dsimp only
  rw [denominatorPolynomial_eval, denominatorPolynomial_eval]
  change algebraicDelta (gapNodes (fun j => s * u j)) ^ 2 =
    s ^ (2 * ((k + 1) * k)) * algebraicDelta (gapNodes u) ^ 2
  have hnodes : gapNodes (fun j => s * u j) = fun j => s ^ 2 * gapNodes u j :=
    funext (gapNodes_mul s u)
  rw [hnodes, algebraicDelta_mul, mul_pow, ← pow_mul, ← pow_mul, gap_degree_identity]

theorem threshold_homogeneous (k : ℕ) (t : ℝ) :
    HomogeneousLift.IsHomogeneous (2 * ((k + 1) * k)) (thresholdExpression k t) := by
  intro s u
  dsimp [thresholdExpression]
  have hn := numerator_homogeneous k s u
  have hd := denominator_homogeneous k s u
  dsimp only at hn hd
  rw [hn, hd]
  ring

theorem differentiable_aeval (k : ℕ) (p : MvPolynomial (Fin k) ℚ) :
    Differentiable ℝ (fun u : Fin k → ℝ => MvPolynomial.aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    fun_prop
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (by fun_prop)

theorem threshold_differentiable (k : ℕ) (t : ℝ) :
    Differentiable ℝ (thresholdExpression k t) := by
  exact (differentiable_aeval k (numeratorPolynomial k)).sub
    ((differentiable_aeval k (denominatorPolynomial k)).const_mul t)

theorem critical_points_singleton_iff_endpoint_bound {k : ℕ} (hk : 0 < k) (t : ℝ) :
    {u | fderiv ℝ (HomogeneousLift.lift ((k + 1) * k) (thresholdExpression k t)) u = 0} = {0} ↔
      ∀ nodes : Fin (k + 1) → ℝ, OrderedEndpoints nodes → t ≤ energy nodes := by
  rw [HomogeneousLift.critical_points_singleton_iff_nonnegative
    (Nat.mul_pos (Nat.succ_pos k) hk) (threshold_homogeneous k t)
    (threshold_differentiable k t)]
  exact thresholdExpression_globally_nonnegative_iff hk t

end Erdos1131


end
end PrivateSource_EncodingHomogeneity


                                      
section PrivateSource_OriginalThreshold

                                                                                          

noncomputable section

namespace Erdos1131

theorem orderedEndpoints_admissible {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (h : OrderedEndpoints nodes) : Admissible nodes := by
  refine ⟨h.1.injective, fun i => ?_⟩
  constructor
  · have hi := h.1.monotone (Fin.zero_le i)
    simpa only [h.2.1] using hi
  · have hi := h.1.monotone (Fin.le_last i)
    simpa only [h.2.2] using hi

theorem expandedNodes_orderedEndpoints {k : ℕ} (hk : 0 < k)
    {nodes : Fin (k + 1) → ℝ} (hmono : StrictMono nodes) :
    OrderedEndpoints (expandedNodes nodes (nodes 0) (nodes (Fin.last k))) := by
  have hspan : nodes 0 < nodes (Fin.last k) := hmono (by exact_mod_cast hk)
  have hden : nodes (Fin.last k) - nodes 0 ≠ 0 := ne_of_gt (sub_pos.mpr hspan)
  have hscale : 0 < 2 / (nodes (Fin.last k) - nodes 0) :=
    div_pos (by norm_num) (sub_pos.mpr hspan)
  constructor
  · intro i j hij
    dsimp [expandedNodes, affineNodes]
    have hmul := mul_lt_mul_of_pos_left (hmono hij) hscale
    linarith
  constructor
  · dsimp [expandedNodes, affineNodes]
    ring
  · dsimp [expandedNodes, affineNodes]
    field_simp
    ring

set_option maxHeartbeats 2000000 in
theorem exists_orderedEndpoints_le_energy {k : ℕ} (hk : 0 < k)
    {nodes : Fin (k + 1) → ℝ} (hadm : Admissible nodes) (henergy : energy nodes < 2) :
    ∃ other : Fin (k + 1) → ℝ, OrderedEndpoints other ∧ energy other ≤ energy nodes := by
  obtain ⟨e, hmono⟩ := exists_strictMono_reindex hadm.1
  let ordered := nodes ∘ e
  have hordered : Admissible ordered := admissible_reindex hadm e
  have heq : energy ordered = energy nodes := energy_reindex hadm.1 e
  have hspan : ordered 0 < ordered (Fin.last k) := hmono (by exact_mod_cast hk)
  by_cases hshort : ordered (Fin.last k) - ordered 0 < 2
  · refine ⟨expandedNodes ordered (ordered 0) (ordered (Fin.last k)),
      expandedNodes_orderedEndpoints hk hmono, ?_⟩
    have hbetter := expandedNodes_improves_energy (by omega : 2 ≤ k + 1) hordered
      0 (Fin.last k) (fun i => hmono.monotone (Fin.zero_le i))
      (fun i => hmono.monotone (Fin.le_last i)) hspan hshort (heq ▸ henergy)
    exact hbetter.le.trans heq.le
  · have hleft : ordered 0 = -1 := by
      obtain ⟨h0lo, h0hi⟩ := hordered.2 0
      obtain ⟨h1lo, h1hi⟩ := hordered.2 (Fin.last k)
      linarith
    have hright : ordered (Fin.last k) = 1 := by
      obtain ⟨h0lo, h0hi⟩ := hordered.2 0
      obtain ⟨h1lo, h1hi⟩ := hordered.2 (Fin.last k)
      linarith
    exact ⟨ordered, ⟨hmono, hleft, hright⟩, heq.le⟩

def endpointValues (k : ℕ) : Set ℝ :=
  {v | ∃ nodes : Fin (k + 1) → ℝ, OrderedEndpoints nodes ∧ energy nodes = v}

def endpointMinimum (k : ℕ) : ℝ := sInf (endpointValues k)

theorem exists_orderedEndpoints_energy_lt_two {k : ℕ} (hk : 0 < k) :
    ∃ nodes : Fin (k + 1) → ℝ, OrderedEndpoints nodes ∧ energy nodes < 2 := by
  obtain ⟨nodes, hnodes⟩ := exists_fekete (Nat.succ_pos k)
  have henergy := fekete_energy_lt_two (by omega : 2 ≤ k + 1) hnodes
  obtain ⟨other, hother, hle⟩ := exists_orderedEndpoints_le_energy hk hnodes.1 henergy
  exact ⟨other, hother, lt_of_le_of_lt hle henergy⟩

theorem endpointValues_nonempty {k : ℕ} (hk : 0 < k) : (endpointValues k).Nonempty := by
  obtain ⟨nodes, hnodes, henergy⟩ := exists_orderedEndpoints_energy_lt_two hk
  exact ⟨energy nodes, nodes, hnodes, rfl⟩

theorem endpointValues_bddBelow (k : ℕ) : BddBelow (endpointValues k) := by
  refine ⟨0, ?_⟩
  rintro v ⟨nodes, hnodes, rfl⟩
  exact energy_nonneg nodes

theorem endpointMinimum_le_energy {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (h : OrderedEndpoints nodes) : endpointMinimum k ≤ energy nodes :=
  csInf_le (endpointValues_bddBelow k) ⟨nodes, h, rfl⟩

theorem endpointMinimum_lt_two {k : ℕ} (hk : 0 < k) : endpointMinimum k < 2 := by
  obtain ⟨nodes, hnodes, henergy⟩ := exists_orderedEndpoints_energy_lt_two hk
  exact lt_of_le_of_lt (endpointMinimum_le_energy hnodes) henergy

theorem endpointMinimum_eq_minimum {k : ℕ} (hk : 0 < k) :
    endpointMinimum k = minimum (k + 1) := by
  apply le_antisymm
  · apply le_csInf (attainableValues_nonempty (Nat.succ_pos k))
    rintro value ⟨nodes, hnodes, rfl⟩
    by_cases hsmall : energy nodes < 2
    · obtain ⟨other, hother, hle⟩ := exists_orderedEndpoints_le_energy hk hnodes hsmall
      exact (endpointMinimum_le_energy hother).trans hle
    · exact (endpointMinimum_lt_two hk).le.trans (le_of_not_gt hsmall)
  · apply le_csInf (endpointValues_nonempty hk)
    rintro value ⟨nodes, hnodes, rfl⟩
    exact minimum_le_energy (orderedEndpoints_admissible hnodes)

theorem bound_all_orderedEndpoints_iff {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (∀ nodes : Fin (k + 1) → ℝ, OrderedEndpoints nodes → t ≤ energy nodes) ↔
      t ≤ endpointMinimum k := by
  constructor
  · intro h
    apply le_csInf (endpointValues_nonempty hk)
    rintro value ⟨nodes, hnodes, rfl⟩
    exact h nodes hnodes
  · intro h nodes hnodes
    exact h.trans (endpointMinimum_le_energy hnodes)

theorem original_polynomial_threshold {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (∀ u : Fin k → ℝ, 0 ≤ thresholdExpression k t u) ↔ t ≤ minimum (k + 1) := by
  rw [thresholdExpression_globally_nonnegative_iff hk t,
    bound_all_orderedEndpoints_iff hk t, endpointMinimum_eq_minimum hk]

theorem original_critical_point_threshold {k : ℕ} (hk : 0 < k) (t : ℝ) :
    {u | fderiv ℝ (HomogeneousLift.lift ((k + 1) * k) (thresholdExpression k t)) u = 0} = {0} ↔
      t ≤ minimum (k + 1) := by
  rw [critical_points_singleton_iff_endpoint_bound hk t, bound_all_orderedEndpoints_iff hk t,
    endpointMinimum_eq_minimum hk]

end Erdos1131


end
end PrivateSource_OriginalThreshold


                                     
section PrivateSource_ParametricSystem

                                                                            

open Polynomial

noncomputable section

namespace Erdos1131

abbrev ParameterRing := Polynomial ℚ

def clearedDegree (k : ℕ) : ℕ := 2 * ((k + 1) * k)

def liftRationalCoefficients {k : ℕ} :
    MvPolynomial (Fin k) ℚ →+* MvPolynomial (Fin k) ParameterRing :=
  MvPolynomial.map Polynomial.C

def parametricThreshold (k : ℕ) : MvPolynomial (Fin k) ParameterRing :=
  liftRationalCoefficients (numeratorPolynomial k) -
    MvPolynomial.C Polynomial.X * liftRationalCoefficients (denominatorPolynomial k)

def specializeParameter (t : ℝ) : ParameterRing →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℚ ℝ) t

def evaluateParametricSystem {k : ℕ} (t : ℝ) (u : Fin k → ℝ) :
    MvPolynomial (Fin k) ParameterRing →+* ℝ :=
  MvPolynomial.eval₂Hom (specializeParameter t) u

theorem evaluate_liftRationalCoefficients {k : ℕ} (t : ℝ) (u : Fin k → ℝ)
    (p : MvPolynomial (Fin k) ℚ) :
    evaluateParametricSystem t u (liftRationalCoefficients p) = MvPolynomial.aeval u p := by
  have hhom : (evaluateParametricSystem t u).comp liftRationalCoefficients =
      (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluateParametricSystem, specializeParameter, liftRationalCoefficients]
    · intro i
      simp [evaluateParametricSystem, specializeParameter, liftRationalCoefficients]
  exact RingHom.congr_fun hhom p

theorem evaluate_parametricThreshold {k : ℕ} (t : ℝ) (u : Fin k → ℝ) :
    evaluateParametricSystem t u (parametricThreshold k) = thresholdExpression k t u := by
  unfold parametricThreshold
  rw [map_sub, map_mul, evaluate_liftRationalCoefficients, evaluate_liftRationalCoefficients]
  simp [evaluateParametricSystem, specializeParameter, thresholdExpression]

def normalizedGradient (k : ℕ) (i : Fin k) : MvPolynomial (Fin k) ParameterRing :=
  MvPolynomial.X i ^ (clearedDegree k + 1) +
    MvPolynomial.C (Polynomial.C (((clearedDegree k + 2 : ℕ) : ℚ)⁻¹)) *
      MvPolynomial.pderiv i (parametricThreshold k)

def gradientIdeal (k : ℕ) : Ideal (MvPolynomial (Fin k) ParameterRing) :=
  Ideal.span (Set.range (normalizedGradient k))

abbrev GradientQuotient (k : ℕ) :=
  (MvPolynomial (Fin k) ParameterRing) ⧸ gradientIdeal k

end Erdos1131


end
end PrivateSource_ParametricSystem


                                             
section PrivateSource_GradedPolynomialEncoding

                                                                                  

open Polynomial
open scoped BigOperators

noncomputable section

namespace Erdos1131

def HasHomogeneousCoefficients {σ R : Type*} [CommRing R]
    (p : Polynomial (MvPolynomial σ R)) (degree : ℕ) : Prop :=
  ∀ j, (p.coeff j).IsHomogeneous degree

namespace HasHomogeneousCoefficients

variable {σ R : Type*} [CommRing R]

theorem zero (degree : ℕ) :
    HasHomogeneousCoefficients (0 : Polynomial (MvPolynomial σ R)) degree := by
  intro j
  simpa using (MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) degree)

theorem constant {p : MvPolynomial σ R} {degree : ℕ} (hp : p.IsHomogeneous degree) :
    HasHomogeneousCoefficients (Polynomial.C p) degree := by
  intro j
  by_cases hj : j = 0
  · subst j
    simpa using hp
  · simpa [Polynomial.coeff_C, hj, Ne.symm hj] using
      (MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) degree)

theorem one : HasHomogeneousCoefficients (1 : Polynomial (MvPolynomial σ R)) 0 := by
  simpa using constant (MvPolynomial.isHomogeneous_one (σ := σ) (R := R))

theorem indeterminate : HasHomogeneousCoefficients (Polynomial.X : Polynomial (MvPolynomial σ R)) 0 := by
  intro j
  by_cases hj : j = 1
  · subst j
    simpa using (MvPolynomial.isHomogeneous_one (σ := σ) (R := R))
  · simpa [Polynomial.coeff_X, hj, Ne.symm hj] using
      (MvPolynomial.isHomogeneous_zero (σ := σ) (R := R) 0)

theorem add {p q : Polynomial (MvPolynomial σ R)} {degree : ℕ}
    (hp : HasHomogeneousCoefficients p degree) (hq : HasHomogeneousCoefficients q degree) :
    HasHomogeneousCoefficients (p + q) degree := by
  intro j
  rw [Polynomial.coeff_add]
  exact (hp j).add (hq j)

theorem neg {p : Polynomial (MvPolynomial σ R)} {degree : ℕ}
    (hp : HasHomogeneousCoefficients p degree) : HasHomogeneousCoefficients (-p) degree := by
  intro j
  rw [Polynomial.coeff_neg]
  exact (hp j).neg

theorem sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial (MvPolynomial σ R)) (degree : ℕ)
    (hp : ∀ i ∈ s, HasHomogeneousCoefficients (p i) degree) :
    HasHomogeneousCoefficients (∑ i ∈ s, p i) degree := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i hi => hp i hi j)

theorem mul {p q : Polynomial (MvPolynomial σ R)} {degreeP degreeQ : ℕ}
    (hp : HasHomogeneousCoefficients p degreeP) (hq : HasHomogeneousCoefficients q degreeQ) :
    HasHomogeneousCoefficients (p * q) (degreeP + degreeQ) := by
  intro j
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun pair _ => (hp pair.1).mul (hq pair.2))

theorem pow {p : Polynomial (MvPolynomial σ R)} {degree : ℕ}
    (hp : HasHomogeneousCoefficients p degree) (n : ℕ) :
    HasHomogeneousCoefficients (p ^ n) (degree * n) := by
  induction n with
  | zero => simpa using (one (σ := σ) (R := R))
  | succ n ih =>
    simpa only [pow_succ, Nat.mul_succ] using ih.mul hp

theorem prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial (MvPolynomial σ R))
    (degree : ι → ℕ) (hp : ∀ i ∈ s, HasHomogeneousCoefficients (p i) (degree i)) :
    HasHomogeneousCoefficients (∏ i ∈ s, p i) (∑ i ∈ s, degree i) := by
  classical
  revert hp
  induction s using Finset.induction_on with
  | empty => intro hp; simpa using (one (σ := σ) (R := R))
  | @insert i s his ih =>
    intro hp
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (hp i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial (MvPolynomial σ R))) (degree : ι → ℕ)
    (hM : ∀ i j, HasHomogeneousCoefficients (M i j) (degree j)) :
    HasHomogeneousCoefficients M.det (∑ j, degree j) := by
  classical
  rw [Matrix.det_apply]
  apply sum
  intro permutation hpermutation
  have hprod := prod Finset.univ (fun j => M (permutation j) j) degree
    (fun j _ => hM (permutation j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign permutation) with hsign | hsign
  · simpa [hsign] using hprod
  · simpa [hsign] using hprod.neg

end HasHomogeneousCoefficients

theorem coefficientMoment_homogeneous {σ : Type*}
    {p : Polynomial (MvPolynomial σ ℚ)} {degree : ℕ}
    (hp : HasHomogeneousCoefficients p degree) : (coefficientMoment p).IsHomogeneous degree := by
  change (∑ j ∈ p.support, p.coeff j * algebraMap ℚ (MvPolynomial σ ℚ) (moment j)).IsHomogeneous degree
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  change (p.coeff j * MvPolynomial.C (moment j)).IsHomogeneous degree
  simpa only [mul_comm] using (hp j).C_mul (moment j)

end Erdos1131


end
end PrivateSource_GradedPolynomialEncoding


                                    
section PrivateSource_EncodingDegrees

                                                                               

open Polynomial
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem gapTotal_polynomial_homogeneous (k : ℕ) :
    (gapTotal (fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ))).IsHomogeneous 2 := by
  unfold gapTotal
  exact MvPolynomial.IsHomogeneous.sum _ _ _
    (fun i _ => MvPolynomial.isHomogeneous_X_pow i 2)

theorem gapNodes_polynomial_homogeneous (k : ℕ) (i : Fin (k + 1)) :
    (gapNodes (fun j : Fin k => (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) i).IsHomogeneous 2 := by
  have hprefix : (gapPrefix (fun j : Fin k =>
      (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ 2) i).IsHomogeneous 2 := by
    unfold gapPrefix
    exact MvPolynomial.IsHomogeneous.sum _ _ _
      (fun j _ => MvPolynomial.isHomogeneous_X_pow j 2)
  unfold gapNodes
  convert! (gapTotal_polynomial_homogeneous k).neg.add (hprefix.C_mul 2) using 1

theorem vandermonde_homogeneousCoefficients {σ : Type*} {n : ℕ}
    (nodes : Fin n → Polynomial (MvPolynomial σ ℚ))
    (hnodes : ∀ i, HasHomogeneousCoefficients (nodes i) 2) :
    HasHomogeneousCoefficients (algebraicDelta nodes) (n * (n - 1)) := by
  have hdet := HasHomogeneousCoefficients.det (Matrix.vandermonde nodes)
    (fun j : Fin n => 2 * j.val) (fun i j => (hnodes i).pow j.val)
  change HasHomogeneousCoefficients (Matrix.vandermonde nodes).det (n * (n - 1))
  have hdegree : (∑ j : Fin n, 2 * j.val) = n * (n - 1) := by
    rw [← Finset.mul_sum, twice_sum_fin_val]
  rwa [hdegree] at hdet

theorem denominatorPolynomial_homogeneous (k : ℕ) :
    (denominatorPolynomial k).IsHomogeneous (clearedDegree k) := by
  let nodes := gapNodes (fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ))
  have hdet : HasHomogeneousCoefficients
      (algebraicDelta (fun i => Polynomial.C (nodes i))) ((k + 1) * k) := by
    simpa only [Nat.add_sub_cancel] using vandermonde_homogeneousCoefficients
      (fun i => Polynomial.C (nodes i))
      (fun i => HasHomogeneousCoefficients.constant (gapNodes_polynomial_homogeneous k i))
  have hpow := hdet.pow 2 0
  have hmap := algebraicDelta_map Polynomial.C nodes
  rw [← hmap, ← Polynomial.C_pow, Polynomial.coeff_C_zero] at hpow
  change (algebraicDelta nodes ^ 2).IsHomogeneous (clearedDegree k)
  simpa only [clearedDegree, Nat.mul_comm] using hpow

theorem numeratorPolynomial_homogeneous (k : ℕ) :
    (numeratorPolynomial k).IsHomogeneous (clearedDegree k) := by
  unfold numeratorPolynomial encodingNumerator
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  apply coefficientMoment_homogeneous
  have hnodes : ∀ j : Fin (k + 1), HasHomogeneousCoefficients
      (Function.update
        (fun j => Polynomial.C (gapNodes (fun a : Fin k => (MvPolynomial.X a : MvPolynomial (Fin k) ℚ)) j))
        i (Polynomial.C (gapTotal (fun a : Fin k => MvPolynomial.X a)) * Polynomial.X) j) 2 := by
    intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      simpa only [Nat.add_zero] using
        (HasHomogeneousCoefficients.constant (gapTotal_polynomial_homogeneous k)).mul
          HasHomogeneousCoefficients.indeterminate
    · rw [Function.update_of_ne hji]
      exact HasHomogeneousCoefficients.constant (gapNodes_polynomial_homogeneous k j)
  have hdet := vandermonde_homogeneousCoefficients _ hnodes
  simpa only [clearedDegree, Nat.add_sub_cancel, Nat.mul_comm] using hdet.pow 2

theorem parametricThreshold_homogeneous (k : ℕ) :
    (parametricThreshold k).IsHomogeneous (clearedDegree k) := by
  unfold parametricThreshold liftRationalCoefficients
  exact ((numeratorPolynomial_homogeneous k).map Polynomial.C).sub
    (((denominatorPolynomial_homogeneous k).map Polynomial.C).C_mul Polynomial.X)

theorem normalizedGradient_tail_homogeneous (k : ℕ) (i : Fin k) :
    (MvPolynomial.C (Polynomial.C (((clearedDegree k + 2 : ℕ) : ℚ)⁻¹)) *
      MvPolynomial.pderiv i (parametricThreshold k)).IsHomogeneous (clearedDegree k - 1) :=
  (parametricThreshold_homogeneous k).pderiv.C_mul _

theorem normalizedGradient_tail_totalDegree_le (k : ℕ) (i : Fin k) :
    (MvPolynomial.C (Polynomial.C (((clearedDegree k + 2 : ℕ) : ℚ)⁻¹)) *
      MvPolynomial.pderiv i (parametricThreshold k)).totalDegree ≤ clearedDegree k - 1 :=
  (normalizedGradient_tail_homogeneous k i).totalDegree_le

end Erdos1131


end
end PrivateSource_EncodingDegrees


                                    
section PrivateSource_NormalizedBasis

                                                                                 

open Module

noncomputable section

namespace Erdos1131

def reductionTails (k : ℕ) (i : Fin k) : MvPolynomial (Fin k) ParameterRing :=
  -(MvPolynomial.C (Polynomial.C (((clearedDegree k + 2 : ℕ) : ℚ)⁻¹)) *
    MvPolynomial.pderiv i (parametricThreshold k))

theorem reductionTails_lower (k : ℕ) :
    MonomialReduction.LowerDegree (clearedDegree k + 1) (reductionTails k) := by
  intro i a ha
  have hdegree := MvPolynomial.le_totalDegree ha
  change a.degree ≤ (-(_ : MvPolynomial (Fin k) ParameterRing)).totalDegree at hdegree
  rw [MvPolynomial.totalDegree_neg] at hdegree
  have htail := normalizedGradient_tail_totalDegree_le k i
  omega

theorem reduction_relation_eq_gradient (k : ℕ) :
    MonomialReduction.relation (clearedDegree k + 1) (reductionTails k) = normalizedGradient k := by
  funext i
  simp only [MonomialReduction.relation, reductionTails, normalizedGradient, sub_neg_eq_add]

theorem reductionIdeal_eq_gradientIdeal (k : ℕ) :
    MonomialReduction.relationIdeal (clearedDegree k + 1) (reductionTails k) = gradientIdeal k := by
  rw [MonomialReduction.relationIdeal, reduction_relation_eq_gradient, gradientIdeal]

def normalizedGradientBasis (k : ℕ) :
    Basis (BoundedIndex k (clearedDegree k)) ParameterRing (GradientQuotient k) :=
  (MonomialReduction.quotientBasis (Nat.zero_lt_succ (clearedDegree k))
    (reductionTails k) (reductionTails_lower k)).map
      (Ideal.quotientEquivAlgOfEq ParameterRing (reductionIdeal_eq_gradientIdeal k)).toLinearEquiv

theorem normalizedGradientBasis_apply (k : ℕ) (a : BoundedIndex k (clearedDegree k)) :
    normalizedGradientBasis k a = Ideal.Quotient.mk (gradientIdeal k) (boundedMonomial a) := by
  simp [normalizedGradientBasis, MonomialReduction.quotientBasis_apply,
    MonomialReduction.quotientMonomial]

instance normalizedGradient_free (k : ℕ) : Module.Free ParameterRing (GradientQuotient k) :=
  Module.Free.of_basis (normalizedGradientBasis k)

instance normalizedGradient_finite (k : ℕ) : Module.Finite ParameterRing (GradientQuotient k) :=
  Module.Finite.of_basis (normalizedGradientBasis k)

theorem lowerDegree_map {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) {tails : Fin k → MvPolynomial (Fin k) R}
    (htails : MonomialReduction.LowerDegree m tails) :
    MonomialReduction.LowerDegree m (fun i => (tails i).map φ) := by
  intro i a ha
  have hcoefficient : ((tails i).map φ).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  have horiginal : (tails i).coeff a ≠ 0 := by
    intro hz
    apply hcoefficient
    simp [MvPolynomial.coeff_map, hz]
  exact htails i a (MvPolynomial.mem_support_iff.mpr horiginal)

def specializedTails {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S)
    (i : Fin k) : MvPolynomial (Fin k) S :=
  (reductionTails k i).map φ

theorem specializedTails_lower {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :
    MonomialReduction.LowerDegree (clearedDegree k + 1) (specializedTails k φ) :=
  lowerDegree_map φ (reductionTails_lower k)

abbrev SpecializedQuotient {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :=
  MonomialReduction.RelationQuotient (clearedDegree k + 1) (specializedTails k φ)

def specializedGradientBasis {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :
    Basis (BoundedIndex k (clearedDegree k)) S (SpecializedQuotient k φ) :=
  MonomialReduction.quotientBasis (Nat.zero_lt_succ (clearedDegree k))
    (specializedTails k φ) (specializedTails_lower k φ)

instance specializedGradient_free {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :
    Module.Free S (SpecializedQuotient k φ) :=
  Module.Free.of_basis (specializedGradientBasis k φ)

instance specializedGradient_finite {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :
    Module.Finite S (SpecializedQuotient k φ) :=
  Module.Finite.of_basis (specializedGradientBasis k φ)

theorem specializedGradient_finrank {S : Type*} [Field S] (k : ℕ) (φ : ParameterRing →+* S) :
    Module.finrank S (SpecializedQuotient k φ) = (clearedDegree k + 1) ^ k := by
  rw [Module.finrank_eq_card_basis (specializedGradientBasis k φ), card_boundedIndex]

end Erdos1131


end
end PrivateSource_NormalizedBasis


                                       
section PrivateSource_QuotientBaseChange

                                                                             

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem relation_map {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R) (i : Fin k) :
    (relation m tails i).map φ = relation m (fun j => (tails j).map φ) i := by
  simp [relation]

theorem relationIdeal_le_comap {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R) :
    relationIdeal m tails ≤
      (relationIdeal m (fun i => (tails i).map φ)).comap (MvPolynomial.map φ) := by
  rw [relationIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change (relation m tails i).map φ ∈ relationIdeal m (fun j => (tails j).map φ)
  rw [relation_map]
  exact Ideal.subset_span ⟨i, rfl⟩

def quotientBaseChange {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R) :
    RelationQuotient m tails →+* RelationQuotient m (fun i => (tails i).map φ) :=
  Ideal.quotientMap _ (MvPolynomial.map φ) (relationIdeal_le_comap φ tails)

theorem quotientBaseChange_mk {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (p : MvPolynomial (Fin k) R) :
    quotientBaseChange (m := m) φ tails (Ideal.Quotient.mk (relationIdeal m tails) p) =
      Ideal.Quotient.mk (relationIdeal m (fun i => (tails i).map φ)) (p.map φ) := by
  rfl

theorem quotientBaseChange_algebraMap {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R) (r : R) :
    quotientBaseChange (m := m) φ tails (algebraMap R (RelationQuotient m tails) r) =
      algebraMap S (RelationQuotient m (fun i => (tails i).map φ)) (φ r) := by
  change Ideal.Quotient.mk _ ((MvPolynomial.C r).map φ) =
    Ideal.Quotient.mk _ (MvPolynomial.C (φ r))
  rw [MvPolynomial.map_C]

theorem quotientBaseChange_smul {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (r : R) (q : RelationQuotient m tails) :
    quotientBaseChange φ tails (r • q) = φ r • quotientBaseChange φ tails q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hsource := (Ideal.Quotient.mkₐ R (relationIdeal m tails)).toLinearMap.map_smul r p
  have htarget := (Ideal.Quotient.mkₐ S
    (relationIdeal m (fun i => (tails i).map φ))).toLinearMap.map_smul (φ r) (p.map φ)
  erw [← hsource, quotientBaseChange_mk, ← htarget]
  have hp : (r • p).map φ = φ r • p.map φ := by
    rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, MvPolynomial.C_mul']
  exact congrArg (Ideal.Quotient.mk _) hp

theorem quotientBaseChange_basis {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (hm : 0 < m) (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (htails : LowerDegree m tails) (a : BoundedIndex k (m - 1)) :
    quotientBaseChange φ tails (quotientBasis hm tails htails a) =
      quotientBasis hm (fun i => (tails i).map φ) (lowerDegree_map φ htails) a := by
  simp only [quotientBasis_apply, quotientMonomial, quotientBaseChange_mk,
    boundedMonomial, MvPolynomial.map_monomial, map_one]

theorem quotientBaseChange_repr {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (hm : 0 < m) (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (htails : LowerDegree m tails) (q : RelationQuotient m tails)
    (a : BoundedIndex k (m - 1)) :
    (quotientBasis hm (fun i => (tails i).map φ) (lowerDegree_map φ htails)).repr
        (quotientBaseChange φ tails q) a =
      φ ((quotientBasis hm tails htails).repr q a) := by
  classical
  have hrep : quotientBaseChange φ tails q =
      ∑ b, φ ((quotientBasis hm tails htails).repr q b) •
        quotientBasis hm (fun i => (tails i).map φ) (lowerDegree_map φ htails) b := by
    conv_lhs => rw [← (quotientBasis hm tails htails).sum_repr q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [quotientBaseChange_smul, quotientBaseChange_basis]
  rw [hrep]
  exact congrFun ((quotientBasis hm (fun i => (tails i).map φ)
    (lowerDegree_map φ htails)).repr_sum_self
      (fun b => φ ((quotientBasis hm tails htails).repr q b))) a

end Erdos1131.MonomialReduction


end
end PrivateSource_QuotientBaseChange


                                      
section PrivateSource_TraceConstruction

                                                                             

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem leftMulMatrix_baseChange {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (hm : 0 < m) (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (htails : LowerDegree m tails) (q : RelationQuotient m tails) :
    Algebra.leftMulMatrix
        (quotientBasis hm (fun i => (tails i).map φ) (lowerDegree_map φ htails))
        (quotientBaseChange φ tails q) =
      (Algebra.leftMulMatrix (quotientBasis hm tails htails) q).map φ := by
  classical
  ext a b
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply]
  rw [← quotientBaseChange_basis hm φ tails htails b, ← map_mul,
    quotientBaseChange_repr]

theorem trace_baseChange {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (hm : 0 < m) (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (htails : LowerDegree m tails) (q : RelationQuotient m tails) :
    Algebra.trace S (RelationQuotient m (fun i => (tails i).map φ))
        (quotientBaseChange φ tails q) =
      φ (Algebra.trace R (RelationQuotient m tails) q) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (quotientBasis hm tails htails),
    Algebra.trace_eq_matrix_trace
      (quotientBasis hm (fun i => (tails i).map φ) (lowerDegree_map φ htails)),
    leftMulMatrix_baseChange, AddMonoidHom.map_trace]

def hermiteMatrix {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    Matrix (BoundedIndex k (m - 1)) (BoundedIndex k (m - 1)) R :=
  (Algebra.traceForm R (RelationQuotient m tails)).toMatrix (quotientBasis hm tails htails)

theorem hermiteMatrix_apply {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (a b : BoundedIndex k (m - 1)) :
    hermiteMatrix hm tails htails a b = Algebra.trace R (RelationQuotient m tails)
      (Ideal.Quotient.mk (relationIdeal m tails)
        (MvPolynomial.monomial (boundedExponent a + boundedExponent b) 1)) := by
  classical
  rw [hermiteMatrix, Algebra.traceForm_toMatrix]
  simp only [quotientBasis_apply, quotientMonomial, boundedMonomial, ← map_mul,
    MvPolynomial.monomial_mul_monomial, one_mul]

theorem hermiteMatrix_isSymm {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails) :
    (hermiteMatrix hm tails htails).IsSymm := by
  classical
  ext a b
  simp only [Matrix.transpose_apply, hermiteMatrix_apply, add_comm]

theorem hermiteMatrix_baseChange {R S : Type*} [CommRing R] [CommRing S] {k m : ℕ}
    (hm : 0 < m) (φ : R →+* S) (tails : Fin k → MvPolynomial (Fin k) R)
    (htails : LowerDegree m tails) :
    hermiteMatrix hm (fun i => (tails i).map φ) (lowerDegree_map φ htails) =
      (hermiteMatrix hm tails htails).map φ := by
  classical
  ext a b
  simp only [hermiteMatrix_apply, Matrix.map_apply]
  rw [← trace_baseChange hm φ tails htails, quotientBaseChange_mk,
    MvPolynomial.map_monomial]
  simp only [map_one]

end Erdos1131.MonomialReduction

namespace Erdos1131

def parametricHermiteMatrix (k : ℕ) :
    Matrix (BoundedIndex k (clearedDegree k)) (BoundedIndex k (clearedDegree k)) ParameterRing :=
  MonomialReduction.hermiteMatrix (Nat.zero_lt_succ (clearedDegree k))
    (reductionTails k) (reductionTails_lower k)

def specializedHermiteMatrix {S : Type*} [CommRing S] (k : ℕ) (φ : ParameterRing →+* S) :
    Matrix (BoundedIndex k (clearedDegree k)) (BoundedIndex k (clearedDegree k)) S :=
  MonomialReduction.hermiteMatrix (Nat.zero_lt_succ (clearedDegree k))
    (specializedTails k φ) (specializedTails_lower k φ)

theorem specializedHermiteMatrix_eq_map {S : Type*} [CommRing S]
    (k : ℕ) (φ : ParameterRing →+* S) :
    specializedHermiteMatrix k φ = (parametricHermiteMatrix k).map φ :=
  MonomialReduction.hermiteMatrix_baseChange _ φ _ _

theorem parametricHermiteMatrix_isSymm (k : ℕ) : (parametricHermiteMatrix k).IsSymm :=
  MonomialReduction.hermiteMatrix_isSymm _ _ _

theorem specializedHermiteMatrix_isSymm {S : Type*} [CommRing S]
    (k : ℕ) (φ : ParameterRing →+* S) : (specializedHermiteMatrix k φ).IsSymm :=
  MonomialReduction.hermiteMatrix_isSymm _ _ _

def hermiteCharacteristicPolynomial (k : ℕ) : Polynomial ParameterRing :=
  (parametricHermiteMatrix k).charpoly

theorem specializedHermiteMatrix_charpoly {S : Type*} [CommRing S]
    (k : ℕ) (φ : ParameterRing →+* S) :
    (specializedHermiteMatrix k φ).charpoly = (hermiteCharacteristicPolynomial k).map φ := by
  rw [specializedHermiteMatrix_eq_map, Matrix.charpoly_map]
  rfl

theorem hermiteCharacteristicPolynomial_monic (k : ℕ) :
    (hermiteCharacteristicPolynomial k).Monic := Matrix.charpoly_monic _

theorem hermiteCharacteristicPolynomial_natDegree (k : ℕ) :
    (hermiteCharacteristicPolynomial k).natDegree = (clearedDegree k + 1) ^ k := by
  rw [hermiteCharacteristicPolynomial, Matrix.charpoly_natDegree_eq_dim, card_boundedIndex]

end Erdos1131


end
end PrivateSource_TraceConstruction


                                    
section PrivateSource_TraceNilpotents

                                                                     

open Module

noncomputable section

namespace Erdos1131

theorem algebraTrace_nilpotent {R A : Type*} [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] {x : A} (hx : IsNilpotent x) :
    Algebra.trace R A x = 0 := by
  apply isNilpotent_iff_eq_zero.mp
  exact LinearMap.isNilpotent_trace_of_isNilpotent (hx.map (Algebra.lmul R A))

theorem algebraTraceForm_nilpotent {R A : Type*} [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] {x : A} (hx : IsNilpotent x) (y : A) :
    Algebra.traceForm R A x y = 0 := by
  rw [Algebra.traceForm_apply]
  apply algebraTrace_nilpotent
  exact (Commute.all x y).isNilpotent_mul_right hx

theorem algebraTrace_eq_of_sub_nilpotent {R A : Type*} [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] {x y : A} (h : IsNilpotent (x - y)) :
    Algebra.trace R A x = Algebra.trace R A y := by
  have hzero := algebraTrace_nilpotent (R := R) h
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem nilradical_annihilates_traceForm {R A : Type*} [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] {x : A} (hx : x ∈ nilradical A) (y : A) :
    Algebra.traceForm R A x y = 0 :=
  algebraTraceForm_nilpotent (mem_nilradical.mp hx) y

def quotientNilradicalTrace (R A : Type*) [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] : A ⧸ nilradical A →ₗ[R] R :=
  ((nilradical A).restrictScalars R).liftQ (Algebra.trace R A)
    (fun x hx => algebraTrace_nilpotent (mem_nilradical.mp hx)) |>.comp
      (Submodule.Quotient.restrictScalarsEquiv R (nilradical A)).symm.toLinearMap

theorem quotientNilradicalTrace_mk {R A : Type*} [CommRing R] [IsReduced R]
    [CommRing A] [Algebra R A] (x : A) :
    quotientNilradicalTrace R A (Ideal.Quotient.mk (nilradical A) x) =
      Algebra.trace R A x := by
  rfl

theorem algebraTrace_idempotent_nonneg {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] {e : A} (he : IsIdempotentElem e) :
    0 ≤ Algebra.trace ℝ A e := by
  have hf : IsIdempotentElem (Algebra.lmul ℝ A e) := he.map (Algebra.lmul ℝ A)
  rw [Algebra.trace_apply, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  positivity

theorem algebraTrace_idempotent_pos {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] {e : A} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    0 < Algebra.trace ℝ A e := by
  have hf : IsIdempotentElem (Algebra.lmul ℝ A e) := he.map (Algebra.lmul ℝ A)
  have htrace : Algebra.trace ℝ A e ≠ 0 := by
    intro hz
    have hzero := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf hz
    have hvalue := congrArg (fun f : Module.End ℝ A => f 1) hzero
    apply hne
    simpa using hvalue
  exact lt_of_le_of_ne (algebraTrace_idempotent_nonneg he) (Ne.symm htrace)

theorem quotientNilradicalTrace_idempotent_pos {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] {e : A ⧸ nilradical A}
    (he : IsIdempotentElem e) (hne : e ≠ 0) :
    0 < quotientNilradicalTrace ℝ A e := by
  let π := Ideal.Quotient.mk (nilradical A)
  have hker : ∀ x ∈ RingHom.ker π, IsNilpotent x := by
    intro x hx
    exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨e', he', hmap⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hker e
    (Ideal.Quotient.mk_surjective e) he
  rw [← hmap, quotientNilradicalTrace_mk]
  apply algebraTrace_idempotent_pos he'
  intro hz
  apply hne
  rw [← hmap, hz, map_zero]

end Erdos1131


end
end PrivateSource_TraceNilpotents


                                   
section PrivateSource_ReducedAlgebra

                                                                               

open Module
open scoped BigOperators Classical

noncomputable section

namespace Erdos1131

section RealAlgebra

variable (A : Type*) [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]

local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A

abbrev ResidueProduct := ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal

def reducedProductEquiv : (A ⧸ nilradical A) ≃ₐ[ℝ] ResidueProduct A :=
  (IsArtinianRing.quotNilradicalEquivPi A).restrictScalars ℝ

def reducedProductTrace : ResidueProduct A →ₗ[ℝ] ℝ :=
  (quotientNilradicalTrace ℝ A).comp (reducedProductEquiv A).symm.toLinearMap

theorem reducedProductTrace_equiv (x : A ⧸ nilradical A) :
    reducedProductTrace A (reducedProductEquiv A x) = quotientNilradicalTrace ℝ A x := by
  simp [reducedProductTrace]

theorem residue_real_or_complex (m : MaximalSpectrum A) :
    Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ) ∨ Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℂ) := by
  letI : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  exact Real.nonempty_algEquiv_or (A ⧸ m.asIdeal)

theorem reducedProductTrace_coordinate_pos (m : MaximalSpectrum A) :
    0 < reducedProductTrace A (Pi.single m 1) := by
  classical
  have he : IsIdempotentElem (Pi.single m (1 : A ⧸ m.asIdeal) : ResidueProduct A) := by
    simp [IsIdempotentElem, ← Pi.single_mul]
  have hne : (Pi.single m (1 : A ⧸ m.asIdeal) : ResidueProduct A) ≠ 0 := by
    intro h
    have hvalue := congrFun h m
    simpa using hvalue
  apply quotientNilradicalTrace_idempotent_pos
    (he.map (reducedProductEquiv A).symm.toRingHom)
  intro h
  apply hne
  exact (reducedProductEquiv A).symm.injective (by simpa using h)

end RealAlgebra

end Erdos1131


end
end PrivateSource_ReducedAlgebra


                                     
section PrivateSource_ComplexTraceForm

                                                                               

open Module

noncomputable section

namespace Erdos1131

def multiplicativeQuadratic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : A →ₗ[R] R) : QuadraticForm R A :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.compr₂ (Algebra.lmul R A).toLinearMap L)

theorem multiplicativeQuadratic_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : A →ₗ[R] R) (x : A) : multiplicativeQuadratic L x = L (x * x) := rfl

theorem realLinear_complex_apply (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = L 1 * z.re + L Complex.I * z.im := by
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring

theorem complex_multiplicativeQuadratic_apply (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    multiplicativeQuadratic L z = L 1 * (z.re ^ 2 - z.im ^ 2) +
      2 * L Complex.I * z.re * z.im := by
  rw [multiplicativeQuadratic_apply, realLinear_complex_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

def complexDiagonalEquiv (a b : ℝ) : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z.re + b / a * z.im, z.im]
  invFun u := ((u 0 - b / a * u 1 : ℝ) : ℂ) + (u 1 : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv u := by
    ext i
    fin_cases i <;> simp
  map_add' z w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r z := by
    ext i
    fin_cases i <;> simp <;> ring

def complexDiagonalWeights (a b : ℝ) : Fin 2 → ℝ := ![a, -(a + b ^ 2 / a)]

theorem complex_multiplicativeQuadratic_equivalent (L : ℂ →ₗ[ℝ] ℝ) (ha : L 1 ≠ 0) :
    QuadraticMap.Equivalent (multiplicativeQuadratic L)
      (QuadraticMap.weightedSumSquares ℝ (complexDiagonalWeights (L 1) (L Complex.I))) := by
  refine ⟨{ complexDiagonalEquiv (L 1) (L Complex.I) with map_app' := ?_ }⟩
  intro z
  rw [QuadraticMap.weightedSumSquares_apply, complex_multiplicativeQuadratic_apply]
  simp only [Fin.sum_univ_two, complexDiagonalWeights, complexDiagonalEquiv,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  field_simp
  ring

theorem complex_multiplicativeQuadratic_sigPos (L : ℂ →ₗ[ℝ] ℝ) (ha : 0 < L 1) :
    sigPos (multiplicativeQuadratic L) = 1 := by
  classical
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (complex_multiplicativeQuadratic_equivalent L ha.ne')]
  have hnegative : -(L 1 + (L Complex.I) ^ 2 / L 1) < 0 := by
    have := div_nonneg (sq_nonneg (L Complex.I)) ha.le
    linarith
  have hset : {i : Fin 2 | 0 < complexDiagonalWeights (L 1) (L Complex.I) i} = {0} := by
    ext i
    fin_cases i <;> simp [complexDiagonalWeights, ha] <;> linarith
  rw [hset, Set.ncard_singleton]

theorem complex_multiplicativeQuadratic_sigNeg (L : ℂ →ₗ[ℝ] ℝ) (ha : 0 < L 1) :
    sigNeg (multiplicativeQuadratic L) = 1 := by
  classical
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (complex_multiplicativeQuadratic_equivalent L ha.ne')]
  have hnegative : -(L 1 + (L Complex.I) ^ 2 / L 1) < 0 := by
    have := div_nonneg (sq_nonneg (L Complex.I)) ha.le
    linarith
  have hset : {i : Fin 2 | complexDiagonalWeights (L 1) (L Complex.I) i < 0} = {1} := by
    ext i
    fin_cases i <;> simp [complexDiagonalWeights, ha, not_lt_of_ge ha.le] <;> linarith
  rw [hset, Set.ncard_singleton]

end Erdos1131


end
end PrivateSource_ComplexTraceForm


                                     
section PrivateSource_QuadraticProduct

                                                                     

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131

theorem ncard_sigma_predicate {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : Sigma α → Prop) :
    {a | p a}.ncard = ∑ i, {a : α i | p ⟨i, a⟩}.ncard := by
  classical
  let e : {a : Sigma α // p a} ≃ (Σ i, {a : α i // p ⟨i, a⟩}) :=
    { toFun := fun a => ⟨a.val.fst, a.val.snd, a.property⟩
      invFun := fun a => ⟨⟨a.fst, a.snd.val⟩, a.snd.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    {a | p a}.ncard = Fintype.card {a : Sigma α // p a} :=
      (Set.fintypeCard_eq_ncard _).symm
    _ = Fintype.card (Σ i, {a : α i // p ⟨i, a⟩}) := Fintype.card_congr e
    _ = ∑ i, Fintype.card {a : α i // p ⟨i, a⟩} := Fintype.card_sigma
    _ = ∑ i, {a : α i | p ⟨i, a⟩}.ncard := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Set.fintypeCard_eq_ncard {a : α i | p ⟨i, a⟩}

def weightedPiIsometry {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) :
    (QuadraticMap.pi fun i => QuadraticMap.weightedSumSquares ℝ (w i)).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ (fun a : Sigma α => w a.fst a.snd)) where
  toLinearEquiv := (LinearEquiv.piCurry ℝ (fun i (_ : α i) => ℝ)).symm
  map_app' x := by
    simp only [QuadraticMap.weightedSumSquares_apply, QuadraticMap.pi_apply,
      LinearEquiv.piCurry_symm_apply]
    rw [Fintype.sum_sigma]
    rfl

theorem sigPos_pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, Module.Finite ℝ (M i)]
    (Q : ∀ i, QuadraticForm ℝ (M i)) :
    sigPos (QuadraticMap.pi Q) = ∑ i, sigPos (Q i) := by
  classical
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  choose w hw using fun i => (Q i).equivalent_weightedSumSquares
  have h := (QuadraticMap.Equivalent.pi hw).trans ⟨weightedPiIsometry w⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h, ncard_sigma_predicate]
  apply Finset.sum_congr rfl
  intro i hi
  exact (QuadraticForm.sigPos_of_equiv_weightedSumSquares (hw i)).symm

theorem sigNeg_pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, Module.Finite ℝ (M i)]
    (Q : ∀ i, QuadraticForm ℝ (M i)) :
    sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i) := by
  have hneg : QuadraticMap.pi (fun i => -Q i) = -QuadraticMap.pi Q := by
    ext x
    simp [QuadraticMap.pi_apply]
  simpa only [sigNeg, hneg] using sigPos_pi (fun i => -Q i)

end Erdos1131


end
end PrivateSource_QuadraticProduct


                                 
section PrivateSource_TraceProduct

                                                                         

open Module
open scoped BigOperators Classical

noncomputable section

namespace Erdos1131

def productCoordinateFunctional {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℝ (A i)]
    (L : (∀ i, A i) →ₗ[ℝ] ℝ) (i : ι) : A i →ₗ[ℝ] ℝ :=
  L.comp (LinearMap.single ℝ A i)

theorem multiplicativeQuadratic_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra ℝ (A i)]
    (L : (∀ i, A i) →ₗ[ℝ] ℝ) :
    multiplicativeQuadratic L =
      QuadraticMap.pi (fun i => multiplicativeQuadratic (productCoordinateFunctional L i)) := by
  ext x
  simp only [multiplicativeQuadratic_apply, QuadraticMap.pi_apply,
    productCoordinateFunctional, LinearMap.comp_apply, LinearMap.single_apply]
  rw [← map_sum]
  exact congrArg L (Finset.univ_sum_single (x * x)).symm

section RealAlgebra

variable (A : Type*) [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]

local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
local instance : Fintype (MaximalSpectrum A) := Fintype.ofFinite _

def nilradicalProjectionLinear : A →ₗ[ℝ] A ⧸ nilradical A :=
  (Ideal.Quotient.mkₐ ℝ (nilradical A)).toLinearMap

theorem traceQuadratic_eq_pullback :
    multiplicativeQuadratic (Algebra.trace ℝ A) =
      (multiplicativeQuadratic (quotientNilradicalTrace ℝ A)).comp
        (nilradicalProjectionLinear A) := by
  ext x
  change Algebra.trace ℝ A (x * x) = quotientNilradicalTrace ℝ A
    (Ideal.Quotient.mk (nilradical A) x * Ideal.Quotient.mk (nilradical A) x)
  rw [← map_mul, quotientNilradicalTrace_mk]

theorem reducedTraceQuadratic_product_equivalent :
    QuadraticMap.Equivalent (multiplicativeQuadratic (quotientNilradicalTrace ℝ A))
      (multiplicativeQuadratic (reducedProductTrace A)) := by
  refine ⟨{ (reducedProductEquiv A).toLinearEquiv with map_app' := ?_ }⟩
  intro x
  change quotientNilradicalTrace ℝ A
    ((reducedProductEquiv A).symm (reducedProductEquiv A x * reducedProductEquiv A x)) =
      quotientNilradicalTrace ℝ A (x * x)
  rw [← map_mul, AlgEquiv.symm_apply_apply]

theorem traceQuadratic_sigPos_product :
    sigPos (multiplicativeQuadratic (Algebra.trace ℝ A)) =
      ∑ m : MaximalSpectrum A,
        sigPos (multiplicativeQuadratic (productCoordinateFunctional (reducedProductTrace A) m)) := by
  rw [traceQuadratic_eq_pullback,
    sigPos_comp_surjective _ _ (Ideal.Quotient.mk_surjective :
      Function.Surjective (nilradicalProjectionLinear A)),
    (reducedTraceQuadratic_product_equivalent A).sigPos_eq,
    multiplicativeQuadratic_product, sigPos_pi]

theorem traceQuadratic_sigNeg_product :
    sigNeg (multiplicativeQuadratic (Algebra.trace ℝ A)) =
      ∑ m : MaximalSpectrum A,
        sigNeg (multiplicativeQuadratic (productCoordinateFunctional (reducedProductTrace A) m)) := by
  rw [traceQuadratic_eq_pullback,
    sigNeg_comp_surjective _ _ (Ideal.Quotient.mk_surjective :
      Function.Surjective (nilradicalProjectionLinear A)),
    (reducedTraceQuadratic_product_equivalent A).sigNeg_eq,
    multiplicativeQuadratic_product, sigNeg_pi]

theorem traceCoordinateFunctional_one_pos (m : MaximalSpectrum A) :
    0 < productCoordinateFunctional (reducedProductTrace A) m 1 :=
  reducedProductTrace_coordinate_pos A m

end RealAlgebra

end Erdos1131


end
end PrivateSource_TraceProduct


                                  
section PrivateSource_RealTraceForm

                                                                                      

noncomputable section

namespace Erdos1131

theorem realLinear_real_apply (L : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : L x = L 1 * x := by
  have h := L.map_smul x 1
  simpa only [smul_eq_mul, mul_one, mul_comm] using h

theorem real_multiplicativeQuadratic_equivalent (L : ℝ →ₗ[ℝ] ℝ) :
    QuadraticMap.Equivalent (multiplicativeQuadratic L)
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Unit => L 1)) := by
  refine ⟨{ (LinearEquiv.funUnique Unit ℝ ℝ).symm with map_app' := ?_ }⟩
  intro x
  rw [multiplicativeQuadratic_apply, realLinear_real_apply L (x * x)]
  simp [QuadraticMap.weightedSumSquares_apply, LinearEquiv.funUnique,
    mul_assoc]

theorem real_multiplicativeQuadratic_sigPos (L : ℝ →ₗ[ℝ] ℝ) (ha : 0 < L 1) :
    sigPos (multiplicativeQuadratic L) = 1 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (real_multiplicativeQuadratic_equivalent L)]
  simp [ha]

theorem real_multiplicativeQuadratic_sigNeg (L : ℝ →ₗ[ℝ] ℝ) (ha : 0 < L 1) :
    sigNeg (multiplicativeQuadratic L) = 0 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (real_multiplicativeQuadratic_equivalent L)]
  simp [not_lt_of_ge ha.le]

end Erdos1131


end
end PrivateSource_RealTraceForm


                                   
section PrivateSource_TraceSignature

                                                                                          

open Module
open scoped BigOperators Classical

noncomputable section

namespace Erdos1131

theorem multiplicativeQuadratic_transport {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (L : A →ₗ[ℝ] ℝ) (e : A ≃ₐ[ℝ] B) :
    QuadraticMap.Equivalent (multiplicativeQuadratic L)
      (multiplicativeQuadratic (L.comp e.symm.toLinearMap)) := by
  refine ⟨{ e.toLinearEquiv with map_app' := ?_ }⟩
  intro x
  change L (e.symm (e x * e x)) = L (x * x)
  rw [← map_mul, AlgEquiv.symm_apply_apply]

def HasRealResidue {A : Type*} [CommRing A] [Algebra ℝ A] (m : MaximalSpectrum A) : Prop :=
  Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ)

def realResidueCardinality (A : Type*) [CommRing A] [Algebra ℝ A] : ℕ :=
  Nat.card {m : MaximalSpectrum A // HasRealResidue m}

section RealAlgebra

variable (A : Type*) [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]

local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
local instance : Fintype (MaximalSpectrum A) := Fintype.ofFinite _

theorem traceCoordinateFunctional_sigPos (m : MaximalSpectrum A) :
    sigPos (multiplicativeQuadratic
      (productCoordinateFunctional (reducedProductTrace A) m)) = 1 := by
  let L := productCoordinateFunctional (reducedProductTrace A) m
  have hpos := traceCoordinateFunctional_one_pos A m
  rcases residue_real_or_complex A m with hr | hc
  · obtain ⟨e⟩ := hr
    rw [(multiplicativeQuadratic_transport L e).sigPos_eq]
    apply real_multiplicativeQuadratic_sigPos
    simpa using hpos
  · obtain ⟨e⟩ := hc
    rw [(multiplicativeQuadratic_transport L e).sigPos_eq]
    apply complex_multiplicativeQuadratic_sigPos
    simpa using hpos

theorem traceCoordinateFunctional_sigNeg (m : MaximalSpectrum A) :
    sigNeg (multiplicativeQuadratic
      (productCoordinateFunctional (reducedProductTrace A) m)) =
        if HasRealResidue m then 0 else 1 := by
  let L := productCoordinateFunctional (reducedProductTrace A) m
  have hpos := traceCoordinateFunctional_one_pos A m
  by_cases hr : HasRealResidue m
  · rw [ite_eq_left hr]
    obtain ⟨e⟩ := hr
    rw [(multiplicativeQuadratic_transport L e).sigNeg_eq]
    apply real_multiplicativeQuadratic_sigNeg
    simpa using hpos
  · obtain ⟨e⟩ := (residue_real_or_complex A m).resolve_left hr
    rw [ite_eq_right hr, (multiplicativeQuadratic_transport L e).sigNeg_eq]
    apply complex_multiplicativeQuadratic_sigNeg
    simpa using hpos

theorem traceQuadratic_sigPos (A : Type*) [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A] :
    sigPos (multiplicativeQuadratic (Algebra.trace ℝ A)) = Nat.card (MaximalSpectrum A) := by
  rw [traceQuadratic_sigPos_product]
  simp_rw [traceCoordinateFunctional_sigPos]
  simp [Nat.card_eq_fintype_card]

theorem traceQuadratic_sigNeg :
    sigNeg (multiplicativeQuadratic (Algebra.trace ℝ A)) =
      Nat.card {m : MaximalSpectrum A // ¬HasRealResidue m} := by
  rw [traceQuadratic_sigNeg_product]
  simp_rw [traceCoordinateFunctional_sigNeg]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hr : HasRealResidue m <;> simp [hr]

theorem traceQuadratic_signature :
    (sigPos (multiplicativeQuadratic (Algebra.trace ℝ A)) : ℤ) -
      (sigNeg (multiplicativeQuadratic (Algebra.trace ℝ A)) : ℤ) =
        (realResidueCardinality A : ℤ) := by
  rw [traceQuadratic_sigPos, traceQuadratic_sigNeg, realResidueCardinality]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hle := Fintype.card_subtype_le (HasRealResidue (A := A))
  omega

end RealAlgebra

end Erdos1131


end
end PrivateSource_TraceSignature


                                   
section PrivateSource_RealCharacters

                                                                     

noncomputable section

namespace Erdos1131

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem realCharacter_surjective (f : A →ₐ[ℝ] ℝ) : Function.Surjective f := by
  intro r
  refine ⟨algebraMap ℝ A r, ?_⟩
  simpa using f.commutes r

def realCharacterMaximal (f : A →ₐ[ℝ] ℝ) : MaximalSpectrum A :=
  ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f (realCharacter_surjective f)⟩

theorem realCharacter_hasRealResidue (f : A →ₐ[ℝ] ℝ) :
    HasRealResidue (realCharacterMaximal f) :=
  ⟨Ideal.quotientKerAlgEquivOfSurjective (realCharacter_surjective f)⟩

def characterToRealResidue (f : A →ₐ[ℝ] ℝ) :
    {m : MaximalSpectrum A // HasRealResidue m} :=
  ⟨realCharacterMaximal f, realCharacter_hasRealResidue f⟩

theorem realCharacters_eq_of_ker_eq (f g : A →ₐ[ℝ] ℝ) (h : RingHom.ker f = RingHom.ker g) :
    f = g := by
  ext x
  have hx : x - algebraMap ℝ A (f x) ∈ RingHom.ker f := by
    simp [RingHom.mem_ker, map_sub, f.commutes]
  rw [h] at hx
  have hz : g x - f x = 0 := by
    simpa [RingHom.mem_ker, map_sub, g.commutes] using hx
  exact (sub_eq_zero.mp hz).symm

theorem characterToRealResidue_injective :
    Function.Injective (characterToRealResidue (A := A)) := by
  intro f g h
  apply realCharacters_eq_of_ker_eq f g
  exact congrArg (fun m : {m : MaximalSpectrum A // HasRealResidue m} => m.val.asIdeal) h

theorem characterToRealResidue_surjective :
    Function.Surjective (characterToRealResidue (A := A)) := by
  rintro ⟨m, ⟨e⟩⟩
  let f : A →ₐ[ℝ] ℝ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℝ m.asIdeal)
  refine ⟨f, ?_⟩
  apply Subtype.ext
  apply MaximalSpectrum.ext
  ext x
  change f x = 0 ↔ x ∈ m.asIdeal
  change e (Ideal.Quotient.mk m.asIdeal x) = 0 ↔ x ∈ m.asIdeal
  constructor
  · intro hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    simpa using hx
  · intro hx
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

def realCharactersEquiv :
    (A →ₐ[ℝ] ℝ) ≃ {m : MaximalSpectrum A // HasRealResidue m} :=
  Equiv.ofBijective characterToRealResidue
    ⟨characterToRealResidue_injective, characterToRealResidue_surjective⟩

theorem card_realCharacters (A : Type*) [CommRing A] [Algebra ℝ A] :
    Nat.card (A →ₐ[ℝ] ℝ) = realResidueCardinality A :=
  Nat.card_congr realCharactersEquiv

theorem traceQuadratic_signature_characters (A : Type*) [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] :
    (sigPos (multiplicativeQuadratic (Algebra.trace ℝ A)) : ℤ) -
      (sigNeg (multiplicativeQuadratic (Algebra.trace ℝ A)) : ℤ) =
        (Nat.card (A →ₐ[ℝ] ℝ) : ℤ) := by
  rw [card_realCharacters, traceQuadratic_signature]

end Erdos1131


end
end PrivateSource_RealCharacters


                                  
section PrivateSource_QuotientZeros

                                                                                   

noncomputable section

namespace Erdos1131.MonomialReduction

def RelationZeroSet {k : ℕ} (m : ℕ) (tails : Fin k → MvPolynomial (Fin k) ℝ) :=
  {u : Fin k → ℝ // ∀ i, MvPolynomial.aeval u (relation m tails i) = 0}

theorem relationIdeal_le_evalKer {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (u : RelationZeroSet m tails) :
    relationIdeal m tails ≤ RingHom.ker (MvPolynomial.aeval u.val) := by
  rw [relationIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact u.property i

def zeroCharacter {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (u : RelationZeroSet m tails) : RelationQuotient m tails →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ (relationIdeal m tails) (MvPolynomial.aeval u.val)
    (fun _ hp => relationIdeal_le_evalKer tails u hp)

def characterCoordinates {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (f : RelationQuotient m tails →ₐ[ℝ] ℝ) (i : Fin k) : ℝ :=
  f (Ideal.Quotient.mk (relationIdeal m tails) (MvPolynomial.X i))

theorem character_eval_polynomial {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (f : RelationQuotient m tails →ₐ[ℝ] ℝ) (p : MvPolynomial (Fin k) ℝ) :
    f (Ideal.Quotient.mk (relationIdeal m tails) p) =
      MvPolynomial.aeval (characterCoordinates tails f) p := by
  have h : f.comp (Ideal.Quotient.mkₐ ℝ (relationIdeal m tails)) =
      MvPolynomial.aeval (characterCoordinates tails f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [characterCoordinates]
  exact congrArg (fun g : MvPolynomial (Fin k) ℝ →ₐ[ℝ] ℝ => g p) h

theorem characterCoordinates_zero {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (f : RelationQuotient m tails →ₐ[ℝ] ℝ) (i : Fin k) :
    MvPolynomial.aeval (characterCoordinates tails f) (relation m tails i) = 0 := by
  rw [← character_eval_polynomial]
  have hz : Ideal.Quotient.mk (relationIdeal m tails) (relation m tails i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [hz, map_zero]

def characterZero {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (f : RelationQuotient m tails →ₐ[ℝ] ℝ) : RelationZeroSet m tails :=
  ⟨characterCoordinates tails f, characterCoordinates_zero tails f⟩

theorem characterZero_zeroCharacter {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (u : RelationZeroSet m tails) : characterZero tails (zeroCharacter tails u) = u := by
  apply Subtype.ext
  funext i
  simp [characterZero, characterCoordinates, zeroCharacter, Ideal.Quotient.liftₐ,
    Ideal.Quotient.lift_mk]

theorem zeroCharacter_characterZero {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (f : RelationQuotient m tails →ₐ[ℝ] ℝ) : zeroCharacter tails (characterZero tails f) = f := by
  ext q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change MvPolynomial.aeval (characterCoordinates tails f) p =
    f (Ideal.Quotient.mk (relationIdeal m tails) p)
  exact (character_eval_polynomial tails f p).symm

def zerosEquivCharacters {k m : ℕ} (tails : Fin k → MvPolynomial (Fin k) ℝ) :
    RelationZeroSet m tails ≃ (RelationQuotient m tails →ₐ[ℝ] ℝ) where
  toFun := zeroCharacter tails
  invFun := characterZero tails
  left_inv := characterZero_zeroCharacter tails
  right_inv := zeroCharacter_characterZero tails

theorem finite_relationZeroSet {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) ℝ) (htails : LowerDegree m tails) :
    Finite (RelationZeroSet m tails) := by
  letI : Module.Finite ℝ (RelationQuotient m tails) :=
    Module.Finite.of_basis (quotientBasis hm tails htails)
  letI : IsArtinianRing (RelationQuotient m tails) := IsArtinianRing.of_finite ℝ _
  exact Finite.of_equiv {p : MaximalSpectrum (RelationQuotient m tails) // HasRealResidue p}
    (realCharactersEquiv.symm.trans (zerosEquivCharacters tails).symm)

end Erdos1131.MonomialReduction


end
end PrivateSource_QuotientZeros


                                     
section PrivateSource_HermiteSignature

                                                                                   

open Module

noncomputable section

namespace Erdos1131

def matrixSignature {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℤ :=
  (sigPos M.toQuadraticForm' : ℤ) - (sigNeg M.toQuadraticForm' : ℤ)

theorem traceMatrix_equivalent {A : Type*} [CommRing A] [Algebra ℝ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ A) :
    QuadraticMap.Equivalent (multiplicativeQuadratic (Algebra.trace ℝ A))
      ((Algebra.traceForm ℝ A).toMatrix b).toQuadraticForm' := by
  refine ⟨{ b.equivFun with map_app' := ?_ }⟩
  intro x
  change (Matrix.toLinearMap₂' ℝ ((Algebra.traceForm ℝ A).toMatrix b))
      (b.equivFun x) (b.equivFun x) = Algebra.trace ℝ A (x * x)
  rw [Matrix.toLinearMap₂'_apply', LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  simp

theorem traceMatrix_signature {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ A) :
    matrixSignature ((Algebra.traceForm ℝ A).toMatrix b) = (Nat.card (A →ₐ[ℝ] ℝ) : ℤ) := by
  rw [matrixSignature, ← (traceMatrix_equivalent b).sigPos_eq,
    ← (traceMatrix_equivalent b).sigNeg_eq]
  exact traceQuadratic_signature_characters A

end Erdos1131

namespace Erdos1131.MonomialReduction

theorem hermiteMatrix_signature {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) ℝ) (htails : LowerDegree m tails) :
    matrixSignature (hermiteMatrix hm tails htails) = (Nat.card (RelationZeroSet m tails) : ℤ) := by
  classical
  letI : Module.Finite ℝ (RelationQuotient m tails) :=
    Module.Finite.of_basis (quotientBasis hm tails htails)
  rw [hermiteMatrix, traceMatrix_signature]
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (zerosEquivCharacters tails)).symm

end Erdos1131.MonomialReduction


end
end PrivateSource_HermiteSignature


                                     
section PrivateSource_SymmetricNullity

                                                                                          

open Module
open scoped BigOperators Matrix

noncomputable section

namespace Erdos1131

theorem matrixQuadratic_radical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    M.toQuadraticForm'.radical = LinearMap.ker M.toLin' := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hs : ∀ x y : ι → ℝ, M.toBilin' x y = M.toBilin' y x := by
    intro x y
    simp only [Matrix.toBilin'_apply']
    simpa only [hM.eq] using Matrix.dotProduct_transpose_mulVec M x y
  have hAssoc : QuadraticMap.associated M.toQuadraticForm' = M.toBilin' :=
    QuadraticMap.associated_left_inverse (S := ℝ) hs
  rw [QuadraticMap.radical_eq_ker_associated, hAssoc]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Matrix.toBilin'_apply', Matrix.toLin'_apply]
  simp only [Matrix.dotProduct_mulVec]
  rw [dotProduct_eq_zero_iff]
  have hv : x ᵥ* M = M *ᵥ x := by
    simpa only [hM.eq] using Matrix.vecMul_transpose M x
  rw [hv]

theorem matrix_inertia_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    sigPos M.toQuadraticForm' + sigNeg M.toQuadraticForm' = M.rank := by
  have hsig := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := M.toQuadraticForm')
  rw [matrixQuadratic_radical M hM] at hsig
  have hrank := LinearMap.finrank_range_add_finrank_ker M.toLin'
  have hlin : M.toLin' = M.mulVecLin := by
    ext x
    rfl
  rw [hlin] at hsig hrank
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℝ (ι → ℝ) at hrank
  omega

theorem trailingDegree_X_sub_C (a : ℝ) :
    (Polynomial.X - Polynomial.C a).natTrailingDegree = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · simp [ha, Polynomial.natTrailingDegree_X]
  · rw [ite_eq_right ha]
    apply Polynomial.natTrailingDegree_eq_zero.mpr
    right
    simpa using neg_ne_zero.mpr ha

theorem trailingDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).natTrailingDegree =
      ∑ i ∈ s, if a i = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.natTrailingDegree_mul
      (Polynomial.X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _)),
      trailingDegree_X_sub_C, ih, Finset.sum_insert hi]

theorem symmetric_charpoly_trailingDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    M.charpoly.natTrailingDegree =
      Fintype.card {i // (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = 0} := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hH.charpoly_eq, trailingDegree_prod_X_sub_C]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem symmetric_rank_add_trailingDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    M.rank + M.charpoly.natTrailingDegree = Fintype.card ι := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hH.rank_eq_card_non_zero_eigs, symmetric_charpoly_trailingDegree M hM]
  rw [Fintype.card_subtype_compl (fun i => hH.eigenvalues i = 0)]
  have hle := Fintype.card_subtype_le (fun i => hH.eigenvalues i = 0)
  omega

theorem matrix_inertia_add_trailingDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    sigPos M.toQuadraticForm' + sigNeg M.toQuadraticForm' + M.charpoly.natTrailingDegree =
      Fintype.card ι := by
  rw [matrix_inertia_rank M hM]
  exact symmetric_rank_add_trailingDegree M hM

end Erdos1131


end
end PrivateSource_SymmetricNullity


                                        
section PrivateSource_SignatureContinuity

                                                                                         

open Filter
open scoped Topology Matrix

noncomputable section

namespace Erdos1131

theorem continuous_matrix_quadratic {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] (M : X → Matrix ι ι ℝ)
    (hM : ∀ i j, Continuous (fun x => M x i j)) :
    Continuous (fun z : X × (ι → ℝ) => (M z.fst).toQuadraticForm' z.snd) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  fun_prop

theorem matrixSignature_eventually_constant {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] (M : X → Matrix ι ι ℝ)
    (hM : ∀ i j, Continuous (fun x => M x i j))
    (hsym : ∀ x, (M x).IsSymm) (x₀ : X)
    (hnull : ∀ᶠ x in 𝓝 x₀, (M x).charpoly.natTrailingDegree =
      (M x₀).charpoly.natTrailingDegree) :
    ∀ᶠ x in 𝓝 x₀, matrixSignature (M x) = matrixSignature (M x₀) := by
  have hcontinuous := continuous_matrix_quadratic M hM
  have hpos := sigPos_eventually_ge (fun x => (M x).toQuadraticForm') hcontinuous x₀
  have hneg := sigNeg_eventually_ge (fun x => (M x).toQuadraticForm') hcontinuous x₀
  filter_upwards [hpos, hneg, hnull] with x hpx hnx hnullx
  have hx := matrix_inertia_add_trailingDegree (M x) (hsym x)
  have hx₀ := matrix_inertia_add_trailingDegree (M x₀) (hsym x₀)
  have hp : sigPos (M x).toQuadraticForm' = sigPos (M x₀).toQuadraticForm' := by omega
  have hn : sigNeg (M x).toQuadraticForm' = sigNeg (M x₀).toQuadraticForm' := by omega
  simp only [matrixSignature, hp, hn]

end Erdos1131


end
end PrivateSource_SignatureContinuity


                                              
section PrivateSource_PolynomialDifferentiation

                                                                        

open scoped BigOperators

noncomputable section

namespace Erdos1131

def coordinateLine {k : ℕ} (u : Fin k → ℝ) (i : Fin k) (t : ℝ) : Fin k → ℝ :=
  u + t • Pi.single i 1

theorem coordinateLine_zero {k : ℕ} (u : Fin k → ℝ) (i : Fin k) :
    coordinateLine u i 0 = u := by simp [coordinateLine]

theorem coordinateLine_hasDerivAt {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) :
    HasDerivAt (fun t => coordinateLine u i t j) (if j = i then 1 else 0) 0 := by
  by_cases hji : j = i
  · subst j
    convert! (hasDerivAt_const (0 : ℝ) (u i)).add (hasDerivAt_id (0 : ℝ)) using 1 <;>
      simp [coordinateLine] <;> rfl
  · simpa [coordinateLine, Pi.single_apply, hji] using hasDerivAt_const (0 : ℝ) (u j)

theorem differentiable_eval₂ {A : Type*} [CommRing A] {k : ℕ}
    (φ : A →+* ℝ) (p : MvPolynomial (Fin k) A) :
    Differentiable ℝ (fun u : Fin k → ℝ => p.eval₂ φ u) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    fun_prop
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (by fun_prop)

theorem hasDerivAt_eval₂_coordinateLine {A : Type*} [CommRing A] {k : ℕ}
    (φ : A →+* ℝ) (p : MvPolynomial (Fin k) A) (u : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (fun t => p.eval₂ φ (coordinateLine u i t))
      ((MvPolynomial.pderiv i p).eval₂ φ u) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero, MvPolynomial.eval₂_C]
      using hasDerivAt_const (0 : ℝ) (φ a)
  | add p q hp hq =>
    convert! hp.add hq using 1 <;>
      simp only [map_add, MvPolynomial.eval₂_add] <;> rfl
  | mul_X p j hp =>
    have hproduct := hp.mul (coordinateLine_hasDerivAt u i j)
    convert! hproduct using 1
    · ext t
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.mul_apply]
    · by_cases hji : j = i
      · subst j
        simp [coordinateLine, mul_comm, add_comm]
      · simp [MvPolynomial.pderiv_X_of_ne hji, coordinateLine, hji, mul_comm]

theorem fderiv_eval₂_coordinate {A : Type*} [CommRing A] {k : ℕ}
    (φ : A →+* ℝ) (p : MvPolynomial (Fin k) A) (u : Fin k → ℝ) (i : Fin k) :
    (fderiv ℝ (fun v : Fin k → ℝ => p.eval₂ φ v) u) (Pi.single i 1) =
      (MvPolynomial.pderiv i p).eval₂ φ u := by
  have hline := (differentiable_eval₂ φ p u).hasFDerivAt.hasLineDerivAt (Pi.single i 1)
  change HasDerivAt (fun t : ℝ => p.eval₂ φ (coordinateLine u i t))
    ((fderiv ℝ (fun v : Fin k → ℝ => p.eval₂ φ v) u) (Pi.single i 1)) 0 at hline
  exact hline.unique (hasDerivAt_eval₂_coordinateLine φ p u i)

theorem fderiv_eval₂_eq_zero_iff {A : Type*} [CommRing A] {k : ℕ}
    (φ : A →+* ℝ) (p : MvPolynomial (Fin k) A) (u : Fin k → ℝ) :
    fderiv ℝ (fun v : Fin k → ℝ => p.eval₂ φ v) u = 0 ↔
      ∀ i, (MvPolynomial.pderiv i p).eval₂ φ u = 0 := by
  constructor
  · intro h i
    rw [← fderiv_eval₂_coordinate φ p u i, h]
    simp
  · intro h
    ext v
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, smul_eq_mul]
    rw [hv, map_sum]
    simp [fderiv_eval₂_coordinate, h]

def augmentedPolynomial (k : ℕ) : MvPolynomial (Fin k) ParameterRing :=
  parametricThreshold k + ∑ i : Fin k, MvPolynomial.X i ^ (clearedDegree k + 2)

theorem evaluate_augmentedPolynomial {k : ℕ} (t : ℝ) (u : Fin k → ℝ) :
    evaluateParametricSystem t u (augmentedPolynomial k) =
      HomogeneousLift.lift ((k + 1) * k) (thresholdExpression k t) u := by
  unfold augmentedPolynomial
  rw [map_add, evaluate_parametricThreshold, map_sum]
  have hdegree : clearedDegree k + 2 = 2 * ((k + 1) * k + 1) := by
    unfold clearedDegree
    omega
  simp only [map_pow, evaluateParametricSystem, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X, HomogeneousLift.lift, HomogeneousLift.penalty, hdegree]

theorem pderiv_augmentedPolynomial {k : ℕ} (i : Fin k) :
    MvPolynomial.pderiv i (augmentedPolynomial k) =
      MvPolynomial.pderiv i (parametricThreshold k) +
        ((clearedDegree k + 2 : ℕ) : MvPolynomial (Fin k) ParameterRing) *
          MvPolynomial.X i ^ (clearedDegree k + 1) := by
  classical
  unfold augmentedPolynomial
  rw [map_add, map_sum]
  congr 1
  simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem evaluate_pderiv_augmentedPolynomial {k : ℕ} (t : ℝ) (u : Fin k → ℝ) (i : Fin k) :
    evaluateParametricSystem t u (MvPolynomial.pderiv i (augmentedPolynomial k)) =
      ((clearedDegree k + 2 : ℕ) : ℝ) * evaluateParametricSystem t u (normalizedGradient k i) := by
  have hcoefficient : evaluateParametricSystem t u
      (MvPolynomial.C (Polynomial.C (((clearedDegree k + 2 : ℕ) : ℚ)⁻¹))) =
      (((clearedDegree k + 2 : ℕ) : ℝ)⁻¹) := by
    simp only [evaluateParametricSystem, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      specializeParameter, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [map_inv₀, map_natCast]
  have hcoordinate : evaluateParametricSystem t u (MvPolynomial.X i) = u i := by
    simp [evaluateParametricSystem]
  rw [pderiv_augmentedPolynomial]
  unfold normalizedGradient
  simp only [map_add, map_mul, map_pow, map_natCast, hcoefficient, hcoordinate]
  have hdegree : ((clearedDegree k + 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show clearedDegree k + 2 ≠ 0 by omega)
  field_simp
  ring

theorem normalizedGradient_zero_iff_critical {k : ℕ} (t : ℝ) (u : Fin k → ℝ) :
    (∀ i, evaluateParametricSystem t u (normalizedGradient k i) = 0) ↔
      fderiv ℝ (HomogeneousLift.lift ((k + 1) * k) (thresholdExpression k t)) u = 0 := by
  have hfunctions : (fun v : Fin k → ℝ => (augmentedPolynomial k).eval₂ (specializeParameter t) v) =
      HomogeneousLift.lift ((k + 1) * k) (thresholdExpression k t) := by
    funext v
    exact evaluate_augmentedPolynomial t v
  rw [← hfunctions, fderiv_eval₂_eq_zero_iff]
  have hdegree : (((clearedDegree k + 2 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show clearedDegree k + 2 ≠ 0 by omega)
  change (∀ i, evaluateParametricSystem t u (normalizedGradient k i) = 0) ↔
    ∀ i, evaluateParametricSystem t u (MvPolynomial.pderiv i (augmentedPolynomial k)) = 0
  simp only [evaluate_pderiv_augmentedPolynomial, mul_eq_zero, hdegree, false_or]

theorem normalizedGradient_original_threshold {k : ℕ} (hk : 0 < k) (t : ℝ) :
    {u | ∀ i, evaluateParametricSystem t u (normalizedGradient k i) = 0} = {0} ↔
      t ≤ minimum (k + 1) := by
  simp only [normalizedGradient_zero_iff_critical]
  exact original_critical_point_threshold hk t

end Erdos1131


end
end PrivateSource_PolynomialDifferentiation


                                    
section PrivateSource_NormalizedTrace

                                                                                   

noncomputable section

namespace Erdos1131

theorem aeval_specialize {k : ℕ} (t : ℝ) (u : Fin k → ℝ)
    (p : MvPolynomial (Fin k) ParameterRing) :
    MvPolynomial.aeval u (p.map (specializeParameter t)) = evaluateParametricSystem t u p := by
  change MvPolynomial.eval₂ (RingHom.id ℝ) u (p.map (specializeParameter t)) =
    MvPolynomial.eval₂ (specializeParameter t) u p
  rw [MvPolynomial.eval₂_map]
  rfl

theorem specialized_relation_eval {k : ℕ} (t : ℝ) (u : Fin k → ℝ) (i : Fin k) :
    MvPolynomial.aeval u
        (MonomialReduction.relation (clearedDegree k + 1)
          (specializedTails k (specializeParameter t)) i) =
      evaluateParametricSystem t u (normalizedGradient k i) := by
  have h := congrFun (reduction_relation_eq_gradient k) i
  rw [← h, ← aeval_specialize, MonomialReduction.relation_map]
  rfl

abbrev NormalizedZeroSet (k : ℕ) (t : ℝ) :=
  MonomialReduction.RelationZeroSet (clearedDegree k + 1)
    (specializedTails k (specializeParameter t))

theorem specializedHermite_signature (k : ℕ) (t : ℝ) :
    matrixSignature (specializedHermiteMatrix k (specializeParameter t)) =
      (Nat.card (NormalizedZeroSet k t) : ℤ) :=
  MonomialReduction.hermiteMatrix_signature _ _ _

theorem normalized_origin_zero {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ∀ i, evaluateParametricSystem t 0 (normalizedGradient k i) = 0 := by
  apply (normalizedGradient_zero_iff_critical t 0).mpr
  exact HomogeneousLift.lift_fderiv_zero
    (Nat.mul_pos (Nat.succ_pos k) hk) (threshold_homogeneous k t)
    (threshold_differentiable k t 0)

theorem nat_card_set_eq_one_iff {α : Type*} (s : Set α) (x : α) (hx : x ∈ s) :
    Nat.card s = 1 ↔ s = {x} := by
  constructor
  · intro h
    have hsub := (Nat.card_eq_one_iff_unique.mp h).1
    ext y
    constructor
    · intro hy
      have heq := congrArg Subtype.val (hsub.elim (⟨y, hy⟩ : s) (⟨x, hx⟩ : s))
      exact Set.mem_singleton_iff.mpr heq
    · intro hy
      simpa only [Set.mem_singleton_iff.mp hy] using hx
  · intro h
    rw [h]
    simp

theorem specializedHermite_signature_threshold {k : ℕ} (hk : 0 < k) (t : ℝ) :
    matrixSignature (specializedHermiteMatrix k (specializeParameter t)) = 1 ↔
      t ≤ minimum (k + 1) := by
  rw [specializedHermite_signature]
  have hcast : (Nat.card (NormalizedZeroSet k t) : ℤ) = 1 ↔
      Nat.card (NormalizedZeroSet k t) = 1 := by omega
  rw [hcast]
  let s : Set (Fin k → ℝ) := {u | ∀ i, MvPolynomial.aeval u
    (MonomialReduction.relation (clearedDegree k + 1)
      (specializedTails k (specializeParameter t)) i) = 0}
  have hz : (0 : Fin k → ℝ) ∈ s := by
    simpa only [s, Set.mem_setOf_eq, specialized_relation_eval] using normalized_origin_zero hk t
  change Nat.card s = 1 ↔ _
  rw [nat_card_set_eq_one_iff s 0 hz]
  simpa only [s, specialized_relation_eval] using normalizedGradient_original_threshold hk t

end Erdos1131


end
end PrivateSource_NormalizedTrace


                                       
section PrivateSource_BoundaryPolynomial

                                                                             

noncomputable section

namespace Erdos1131

def boundaryIndex (k : ℕ) : ℕ := (hermiteCharacteristicPolynomial k).natTrailingDegree

def boundaryPolynomial (k : ℕ) : Polynomial ℚ :=
  (hermiteCharacteristicPolynomial k).coeff (boundaryIndex k)

theorem boundaryPolynomial_ne_zero (k : ℕ) : boundaryPolynomial k ≠ 0 :=
  Polynomial.coeff_natTrailingDegree_ne_zero.mpr (hermiteCharacteristicPolynomial_monic k).ne_zero

theorem hermiteCharacteristicPolynomial_coeff_below (k j : ℕ) (hj : j < boundaryIndex k) :
    (hermiteCharacteristicPolynomial k).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj

theorem specialized_charpoly_coeff_boundary {S : Type*} [CommRing S]
    (k : ℕ) (φ : ParameterRing →+* S) :
    (specializedHermiteMatrix k φ).charpoly.coeff (boundaryIndex k) = φ (boundaryPolynomial k) := by
  rw [specializedHermiteMatrix_charpoly, Polynomial.coeff_map]
  rfl

theorem specialized_charpoly_coeff_below {S : Type*} [CommRing S]
    (k : ℕ) (φ : ParameterRing →+* S) (j : ℕ) (hj : j < boundaryIndex k) :
    (specializedHermiteMatrix k φ).charpoly.coeff j = 0 := by
  rw [specializedHermiteMatrix_charpoly, Polynomial.coeff_map,
    hermiteCharacteristicPolynomial_coeff_below k j hj, map_zero]

theorem specialized_charpoly_trailingDegree {S : Type*} [CommRing S] [Nontrivial S]
    (k : ℕ) (φ : ParameterRing →+* S) (hφ : φ (boundaryPolynomial k) ≠ 0) :
    (specializedHermiteMatrix k φ).charpoly.natTrailingDegree = boundaryIndex k := by
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rwa [specialized_charpoly_coeff_boundary]
  · apply Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero
    intro j hj
    exact specialized_charpoly_coeff_below k φ j hj

def boundaryRoots (k : ℕ) : Set ℝ := (boundaryPolynomial k).rootSet ℝ

theorem boundaryRoots_finite (k : ℕ) : (boundaryRoots k).Finite :=
  Polynomial.rootSet_finite _ _

theorem mem_boundaryRoots (k : ℕ) (t : ℝ) :
    t ∈ boundaryRoots k ↔ specializeParameter t (boundaryPolynomial k) = 0 := by
  rw [boundaryRoots, Polynomial.mem_rootSet_of_ne (boundaryPolynomial_ne_zero k)]
  rfl

theorem charpoly_trailingDegree_off_boundary (k : ℕ) (t : ℝ) (ht : t ∉ boundaryRoots k) :
    (specializedHermiteMatrix k (specializeParameter t)).charpoly.natTrailingDegree =
      boundaryIndex k := by
  apply specialized_charpoly_trailingDegree
  exact (mem_boundaryRoots k t).not.mp ht

end Erdos1131


end
end PrivateSource_BoundaryPolynomial


                                    
section PrivateSource_MinimumBoundary

                                                                               

open Filter
open scoped Topology

noncomputable section

namespace Erdos1131

theorem continuous_specializeParameter (p : ParameterRing) :
    Continuous (fun t : ℝ => specializeParameter t p) := by
  convert (p.map (algebraMap ℚ ℝ)).continuous using 1
  ext t
  simp [specializeParameter, Polynomial.eval_map]

theorem continuous_specializedHermite_entry (k : ℕ)
    (a b : BoundedIndex k (clearedDegree k)) :
    Continuous (fun t : ℝ => specializedHermiteMatrix k (specializeParameter t) a b) := by
  simp only [specializedHermiteMatrix_eq_map, Matrix.map_apply]
  exact continuous_specializeParameter (parametricHermiteMatrix k a b)

theorem hermiteSignature_eventually_constant (k : ℕ) (t : ℝ) (ht : t ∉ boundaryRoots k) :
    ∀ᶠ s in 𝓝 t, matrixSignature (specializedHermiteMatrix k (specializeParameter s)) =
      matrixSignature (specializedHermiteMatrix k (specializeParameter t)) := by
  have hvalue : specializeParameter t (boundaryPolynomial k) ≠ 0 :=
    (mem_boundaryRoots k t).not.mp ht
  have hnonzero : ∀ᶠ s in 𝓝 t, specializeParameter s (boundaryPolynomial k) ≠ 0 :=
    (isOpen_ne.preimage (continuous_specializeParameter (boundaryPolynomial k))).mem_nhds hvalue
  apply matrixSignature_eventually_constant
    (fun s => specializedHermiteMatrix k (specializeParameter s))
    (continuous_specializedHermite_entry k)
    (fun s => specializedHermiteMatrix_isSymm k (specializeParameter s)) t
  filter_upwards [hnonzero] with s hs
  rw [specialized_charpoly_trailingDegree k (specializeParameter s) hs,
    specialized_charpoly_trailingDegree k (specializeParameter t) hvalue]

theorem minimum_mem_boundaryRoots {k : ℕ} (hk : 0 < k) :
    minimum (k + 1) ∈ boundaryRoots k := by
  by_contra hroot
  have hloc := hermiteSignature_eventually_constant k (minimum (k + 1)) hroot
  have hsig : matrixSignature
      (specializedHermiteMatrix k (specializeParameter (minimum (k + 1)))) = 1 :=
    (specializedHermite_signature_threshold hk _).mpr le_rfl
  have hle : ∀ᶠ s in 𝓝 (minimum (k + 1)), s ≤ minimum (k + 1) := by
    filter_upwards [hloc] with s hs
    exact (specializedHermite_signature_threshold hk s).mp (hs.trans hsig)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hle
  have hp : minimum (k + 1) + ε / 2 ∈ Metric.ball (minimum (k + 1)) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    rw [abs_of_pos (by positivity)]
    linarith
  have hbad := hball hp
  change minimum (k + 1) + ε / 2 ≤ minimum (k + 1) at hbad
  linarith

theorem minimum_in_open_interval {k : ℕ} (hk : 0 < k) :
    minimum (k + 1) ∈ Set.Ioo (0 : ℝ) 2 := by
  constructor
  · have hn : 0 < k + 1 := Nat.succ_pos _
    exact lt_of_lt_of_le (by positivity) (minimum_lower_bound hn)
  · exact minimum_lt_two (by omega)

end Erdos1131


end
end PrivateSource_MinimumBoundary


                                      
section PrivateSource_WeightedReduction

                                                                                   

open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

def WeightBound {k : ℕ} (bound : ℕ) (p : MvPolynomial (Fin k) ParameterRing) : Prop :=
  ∀ a, p.coeff a ≠ 0 → a.degree + 2 * (p.coeff a).natDegree ≤ bound

theorem weightBound_mono {k a b : ℕ} {p : MvPolynomial (Fin k) ParameterRing}
    (hab : a ≤ b) (hp : WeightBound a p) : WeightBound b p :=
  fun c hc => (hp c hc).trans hab

theorem weightBound_monomial {k : ℕ} (a : Fin k →₀ ℕ) :
    WeightBound a.degree (MvPolynomial.monomial a (1 : ParameterRing)) := by
  classical
  intro b hb
  by_cases h : b = a
  · subst b
    simp
  · simp [MvPolynomial.coeff_monomial] at hb
    exact (h hb.symm).elim

theorem weightBound_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin k) ParameterRing) (bound : ℕ)
    (hp : ∀ i ∈ s, WeightBound bound (p i)) : WeightBound bound (∑ i ∈ s, p i) := by
  classical
  intro a ha
  have hsum : ∑ i ∈ s, (p i).coeff a ≠ 0 := by
    simpa only [MvPolynomial.coeff_sum] using ha
  obtain ⟨i, hi, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hdegree : a.degree ≤ bound := by
    have := hp i hi a hcoeff
    omega
  have hpieces : ∀ j ∈ s, ((p j).coeff a).natDegree ≤ (bound - a.degree) / 2 := by
    intro j hj
    by_cases hz : (p j).coeff a = 0
    · simp [hz]
    · have := hp j hj a hz
      omega
  have hbound := Polynomial.natDegree_sum_le_of_forall_le s
    (fun j => (p j).coeff a) hpieces
  rw [MvPolynomial.coeff_sum]
  omega

theorem weightBound_C_mul {k bound : ℕ} (q : ParameterRing)
    {p : MvPolynomial (Fin k) ParameterRing} (hp : WeightBound bound p) :
    WeightBound (bound + 2 * q.natDegree) (MvPolynomial.C q * p) := by
  intro a ha
  rw [MvPolynomial.coeff_C_mul] at ha ⊢
  have hnonzero : p.coeff a ≠ 0 := by
    intro hz
    exact ha (by rw [hz, mul_zero])
  have hweight := hp a hnonzero
  have hdegree := Polynomial.natDegree_mul_le (p := q) (q := p.coeff a)
  omega

theorem normalMonomial_weightBound {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) ParameterRing) (htails : LowerDegree m tails)
    (hweight : ∀ i, WeightBound m (tails i)) (a : Fin k →₀ ℕ) :
    WeightBound a.degree (normalMonomial tails htails a) := by
  classical
  rw [normalMonomial]
  split_ifs with h
  · apply weightBound_sum
    intro b hb
    have hrec := normalMonomial_weightBound tails htails hweight
      (a - Finsupp.single h.choose m + b.val)
    have hcoefficient : (tails h.choose).coeff b.val ≠ 0 :=
      MvPolynomial.mem_support_iff.mp b.property
    have htail := hweight h.choose b.val hcoefficient
    have hsingle : Finsupp.single h.choose m ≤ a :=
      Finsupp.single_le_iff.mpr h.choose_spec
    have hdegree : (a - Finsupp.single h.choose m).degree + m = a.degree := by
      have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
      simpa only [map_add, Finsupp.degree_single] using hd
    apply weightBound_mono _ (weightBound_C_mul ((tails h.choose).coeff b.val) hrec)
    rw [map_add]
    omega
  · exact weightBound_monomial a
termination_by a.degree
decreasing_by exact replacement_degree_lt h.choose_spec (htails h.choose b.val b.property)

end Erdos1131.MonomialReduction


end
end PrivateSource_WeightedReduction


                                      
section PrivateSource_ParametricWeights

                                                                               

noncomputable section

namespace Erdos1131

theorem parametricThreshold_coefficient_degree (k : ℕ) (a : Fin k →₀ ℕ) :
    ((parametricThreshold k).coeff a).natDegree ≤ 1 := by
  unfold parametricThreshold liftRationalCoefficients
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem reductionTails_coefficient_degree (k : ℕ) (i : Fin k) (a : Fin k →₀ ℕ) :
    ((reductionTails k i).coeff a).natDegree ≤ 1 := by
  unfold reductionTails
  rw [MvPolynomial.coeff_neg, Polynomial.natDegree_neg, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_pderiv]
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C, zero_add]
  apply Polynomial.natDegree_mul_le.trans
  have hp := parametricThreshold_coefficient_degree k (a + Finsupp.single i 1)
  simpa using hp

theorem reductionTails_weightBound (k : ℕ) (i : Fin k) :
    MonomialReduction.WeightBound (clearedDegree k + 1) (reductionTails k i) := by
  intro a ha
  have hdegree : a.degree ≤ (reductionTails k i).totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)
  have htail : (reductionTails k i).totalDegree ≤ clearedDegree k - 1 := by
    simpa only [reductionTails, MvPolynomial.totalDegree_neg]
      using normalizedGradient_tail_totalDegree_le k i
  have hparameter := reductionTails_coefficient_degree k i a
  have hk : 0 < k := by
    have hi := i.isLt
    omega
  have hd : 0 < clearedDegree k := by
    unfold clearedDegree
    positivity
  omega

theorem normalized_normalMonomial_weightBound (k : ℕ) (a : Fin k →₀ ℕ) :
    MonomialReduction.WeightBound a.degree
      (MonomialReduction.normalMonomial (reductionTails k) (reductionTails_lower k) a) :=
  MonomialReduction.normalMonomial_weightBound _ _ (reductionTails_weightBound k) _

end Erdos1131


end
end PrivateSource_ParametricWeights


                                        
section PrivateSource_QuotientCoordinates

                                                                                      

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem quotientBasis_repr_mk {R : Type*} [CommRing R] {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) R) (htails : LowerDegree m tails)
    (p : MvPolynomial (Fin k) R) (b : BoundedIndex k (m - 1)) :
    (quotientBasis hm tails htails).repr (Ideal.Quotient.mk (relationIdeal m tails) p) b =
      (normalForm tails htails p).coeff (boundedExponent b) := by
  classical
  have hlinear : (quotientBasis hm tails htails).coord b =
      (MvPolynomial.lcoeff R (boundedExponent b)).comp (quotientNormalForm tails htails) := by
    apply (quotientBasis hm tails htails).ext
    intro a
    rw [Basis.coord_apply, Basis.repr_self_apply]
    simp only [LinearMap.comp_apply,
      quotientBasis_apply, quotientMonomial, quotientNormalForm_mk,
      normalForm_boundedMonomial hm, MvPolynomial.lcoeff_apply, boundedMonomial_coeff]
    simp only [eq_comm]
  exact LinearMap.congr_fun hlinear (Ideal.Quotient.mk (relationIdeal m tails) p)

end Erdos1131.MonomialReduction


end
end PrivateSource_QuotientCoordinates


                                 
section PrivateSource_TraceDegrees

                                                                                

open Module
open scoped BigOperators

noncomputable section

namespace Erdos1131.MonomialReduction

theorem trace_monomial_eq_sum {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) ParameterRing) (htails : LowerDegree m tails)
    (a : Fin k →₀ ℕ) :
    Algebra.trace ParameterRing (RelationQuotient m tails)
        (Ideal.Quotient.mk (relationIdeal m tails) (MvPolynomial.monomial a 1)) =
      ∑ b : BoundedIndex k (m - 1),
        (normalMonomial tails htails (a + boundedExponent b)).coeff (boundedExponent b) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (quotientBasis hm tails htails), Matrix.trace]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, quotientBasis_apply,
    quotientMonomial, boundedMonomial, ← map_mul, MvPolynomial.monomial_mul_monomial,
    one_mul, quotientBasis_repr_mk, normalForm_monomial_one]

theorem trace_monomial_degree_le {k m : ℕ} (hm : 0 < m)
    (tails : Fin k → MvPolynomial (Fin k) ParameterRing) (htails : LowerDegree m tails)
    (hweight : ∀ i, WeightBound m (tails i)) (a : Fin k →₀ ℕ) :
    (Algebra.trace ParameterRing (RelationQuotient m tails)
      (Ideal.Quotient.mk (relationIdeal m tails) (MvPolynomial.monomial a 1))).natDegree ≤
        a.degree / 2 := by
  classical
  rw [trace_monomial_eq_sum hm tails htails]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro b hb
  by_cases hz : (normalMonomial tails htails (a + boundedExponent b)).coeff (boundedExponent b) = 0
  · simp [hz]
  · have h := normalMonomial_weightBound tails htails hweight (a + boundedExponent b)
      (boundedExponent b) hz
    rw [map_add] at h
    omega

end Erdos1131.MonomialReduction

namespace Erdos1131

theorem boundedExponent_degree_le {k d : ℕ} (a : BoundedIndex k d) :
    (boundedExponent a).degree ≤ k * d := by
  rw [Finsupp.degree_eq_sum]
  calc
    ∑ i, boundedExponent a i ≤ ∑ _ : Fin k, d :=
      Finset.sum_le_sum (fun i _ => boundedExponent_le a i)
    _ = k * d := by simp

theorem parametricHermiteMatrix_entry_degree (k : ℕ)
    (a b : BoundedIndex k (clearedDegree k)) :
    (parametricHermiteMatrix k a b).natDegree ≤ k * clearedDegree k := by
  rw [parametricHermiteMatrix, MonomialReduction.hermiteMatrix_apply]
  have h := MonomialReduction.trace_monomial_degree_le
    (Nat.zero_lt_succ (clearedDegree k)) (reductionTails k) (reductionTails_lower k)
    (reductionTails_weightBound k) (boundedExponent a + boundedExponent b)
  have ha := boundedExponent_degree_le a
  have hb := boundedExponent_degree_le b
  rw [map_add] at h
  omega

end Erdos1131


end
end PrivateSource_TraceDegrees


                                       
section PrivateSource_CoefficientDegrees

                                                                     

open scoped BigOperators

noncomputable section

namespace Erdos1131

def CoefficientDegreeBound (bound : ℕ) (p : Polynomial ParameterRing) : Prop :=
  ∀ j, (p.coeff j).natDegree ≤ bound

theorem coefficientDegreeBound_mono {a b : ℕ} {p : Polynomial ParameterRing}
    (hab : a ≤ b) (hp : CoefficientDegreeBound a p) : CoefficientDegreeBound b p :=
  fun j => (hp j).trans hab

theorem coefficientDegreeBound_zero (bound : ℕ) : CoefficientDegreeBound bound 0 := by
  intro j
  simp

theorem coefficientDegreeBound_C {bound : ℕ} (p : ParameterRing) (hp : p.natDegree ≤ bound) :
    CoefficientDegreeBound bound (Polynomial.C p) := by
  intro j
  by_cases hj : j = 0
  · subst j
    simpa using hp
  · simp [Polynomial.coeff_C, hj]

theorem coefficientDegreeBound_X : CoefficientDegreeBound 0 Polynomial.X := by
  intro j
  simp only [Polynomial.coeff_X]
  split_ifs <;> simp

theorem coefficientDegreeBound_neg {bound : ℕ} {p : Polynomial ParameterRing}
    (hp : CoefficientDegreeBound bound p) : CoefficientDegreeBound bound (-p) := by
  intro j
  simpa only [Polynomial.coeff_neg, Polynomial.natDegree_neg] using hp j

theorem coefficientDegreeBound_sub {bound : ℕ} {p q : Polynomial ParameterRing}
    (hp : CoefficientDegreeBound bound p) (hq : CoefficientDegreeBound bound q) :
    CoefficientDegreeBound bound (p - q) := by
  intro j
  rw [Polynomial.coeff_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp j) (hq j))

theorem coefficientDegreeBound_sum {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ParameterRing) (bound : ℕ)
    (hp : ∀ i ∈ s, CoefficientDegreeBound bound (p i)) :
    CoefficientDegreeBound bound (∑ i ∈ s, p i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le s (fun i => (p i).coeff j)
    (fun i hi => hp i hi j)

theorem coefficientDegreeBound_mul {a b : ℕ} {p q : Polynomial ParameterRing}
    (hp : CoefficientDegreeBound a p) (hq : CoefficientDegreeBound b q) :
    CoefficientDegreeBound (a + b) (p * q) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c hc
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp c.fst) (hq c.snd))

theorem coefficientDegreeBound_prod {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ParameterRing) (bound : ℕ) :
    (∀ i ∈ s, CoefficientDegreeBound bound (p i)) →
      CoefficientDegreeBound (s.card * bound) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro hp
    simpa only [Finset.prod_empty, Finset.card_empty, zero_mul, Polynomial.C_1]
      using coefficientDegreeBound_C (1 : ParameterRing) (by simp)
  | @insert i s hi ih =>
    intro hp
    rw [Finset.prod_insert hi]
    have hprod := coefficientDegreeBound_mul (hp i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm] using hprod

theorem coefficientDegreeBound_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ParameterRing)) (bound : ℕ)
    (hM : ∀ i j, CoefficientDegreeBound bound (M i j)) :
    CoefficientDegreeBound (Fintype.card ι * bound) M.det := by
  classical
  rw [Matrix.det_apply]
  apply coefficientDegreeBound_sum
  intro σ hσ
  have hp := coefficientDegreeBound_prod Finset.univ (fun i => M (σ i) i) bound
    (fun i _ => hM (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hs, one_smul, Finset.card_univ] using hp
  · simpa only [hs, Units.neg_smul, one_smul, Finset.card_univ]
      using coefficientDegreeBound_neg hp

theorem characteristic_coefficient_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ParameterRing) (bound : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ bound) (j : ℕ) :
    (M.charpoly.coeff j).natDegree ≤ Fintype.card ι * bound := by
  apply coefficientDegreeBound_det M.charmatrix bound _ j
  intro a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.charmatrix_apply_eq]
    exact coefficientDegreeBound_sub
      (coefficientDegreeBound_mono (Nat.zero_le bound) coefficientDegreeBound_X)
      (coefficientDegreeBound_C _ (hM a a))
  · rw [Matrix.charmatrix_apply_ne M a b hab]
    exact coefficientDegreeBound_neg (coefficientDegreeBound_C _ (hM a b))

theorem boundaryPolynomial_degree (k : ℕ) :
    (boundaryPolynomial k).natDegree ≤
      k * clearedDegree k * (clearedDegree k + 1) ^ k := by
  have h := characteristic_coefficient_degree (parametricHermiteMatrix k)
    (k * clearedDegree k) (parametricHermiteMatrix_entry_degree k) (boundaryIndex k)
  simpa only [boundaryPolynomial, hermiteCharacteristicPolynomial, card_boundedIndex,
    Nat.mul_comm] using h

end Erdos1131


end
end PrivateSource_CoefficientDegrees


                                  
section PrivateSource_RootSelection

                                                                                  

open scoped BigOperators Classical

noncomputable section

namespace Erdos1131

def interiorBoundaryRoots (k : ℕ) : Finset ℝ :=
  ((boundaryRoots_finite k).inter_of_left (Set.Ioo (0 : ℝ) 2)).toFinset

theorem mem_interiorBoundaryRoots (k : ℕ) (x : ℝ) :
    x ∈ interiorBoundaryRoots k ↔ x ∈ boundaryRoots k ∧ x ∈ Set.Ioo (0 : ℝ) 2 := by
  simp [interiorBoundaryRoots]

def boundaryRoot (k : ℕ) : Fin (interiorBoundaryRoots k).card → ℝ :=
  (interiorBoundaryRoots k).orderEmbOfFin rfl

theorem boundaryRoot_strictMono (k : ℕ) : StrictMono (boundaryRoot k) :=
  ((interiorBoundaryRoots k).orderEmbOfFin rfl).strictMono

theorem boundaryRoot_mem (k : ℕ) (i : Fin (interiorBoundaryRoots k).card) :
    boundaryRoot k i ∈ interiorBoundaryRoots k :=
  Finset.orderEmbOfFin_mem _ _ i

def nextBoundaryRoot (k : ℕ) (i : Fin (interiorBoundaryRoots k).card) : ℝ :=
  if h : i.val + 1 < (interiorBoundaryRoots k).card then boundaryRoot k ⟨i.val + 1, h⟩ else 2

theorem boundaryRoot_lt_next (k : ℕ) (i : Fin (interiorBoundaryRoots k).card) :
    boundaryRoot k i < nextBoundaryRoot k i := by
  unfold nextBoundaryRoot
  split_ifs with h
  · apply boundaryRoot_strictMono k
    change i.val < i.val + 1
    omega
  · exact ((mem_interiorBoundaryRoots k _).mp (boundaryRoot_mem k i)).2.2

def boundarySample (k : ℕ) (i : Fin (interiorBoundaryRoots k).card) : ℚ :=
  (exists_rat_btwn (boundaryRoot_lt_next k i)).choose

theorem boundarySample_bounds (k : ℕ) (i : Fin (interiorBoundaryRoots k).card) :
    boundaryRoot k i < (boundarySample k i : ℝ) ∧
      (boundarySample k i : ℝ) < nextBoundaryRoot k i :=
  (exists_rat_btwn (boundaryRoot_lt_next k i)).choose_spec

def minimumRootIndex (k : ℕ) (hk : 0 < k) : Fin (interiorBoundaryRoots k).card :=
  ((interiorBoundaryRoots k).orderIsoOfFin rfl).symm
    ⟨minimum (k + 1), (mem_interiorBoundaryRoots k _).mpr
      ⟨minimum_mem_boundaryRoots hk, minimum_in_open_interval hk⟩⟩

theorem boundaryRoot_minimumRootIndex (k : ℕ) (hk : 0 < k) :
    boundaryRoot k (minimumRootIndex k hk) = minimum (k + 1) := by
  exact congrArg Subtype.val
    (((interiorBoundaryRoots k).orderIsoOfFin rfl).apply_symm_apply _)

theorem boundarySample_le_minimum_iff (k : ℕ) (hk : 0 < k)
    (j : Fin (interiorBoundaryRoots k).card) :
    (boundarySample k j : ℝ) ≤ minimum (k + 1) ↔ j < minimumRootIndex k hk := by
  constructor
  · intro hsample
    by_contra hnot
    have hindex : minimumRootIndex k hk ≤ j := le_of_not_gt hnot
    have hroot := (boundaryRoot_strictMono k).monotone hindex
    rw [boundaryRoot_minimumRootIndex] at hroot
    have hleft := (boundarySample_bounds k j).1
    linarith
  · intro hindex
    have hsucc : j.val + 1 < (interiorBoundaryRoots k).card := by
      have hi := (minimumRootIndex k hk).isLt
      change j.val < (minimumRootIndex k hk).val at hindex
      omega
    have hle : (⟨j.val + 1, hsucc⟩ : Fin (interiorBoundaryRoots k).card) ≤
        minimumRootIndex k hk := by
      change j.val + 1 ≤ (minimumRootIndex k hk).val
      change j.val < (minimumRootIndex k hk).val at hindex
      omega
    have hroot := (boundaryRoot_strictMono k).monotone hle
    rw [boundaryRoot_minimumRootIndex] at hroot
    have hright := (boundarySample_bounds k j).2
    rw [nextBoundaryRoot, dif_pos hsucc] at hright
    exact hright.le.trans hroot

def signatureSampleCount (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (interiorBoundaryRoots k).card =>
    matrixSignature (specializedHermiteMatrix k (specializeParameter (boundarySample k j))) = 1)).card

theorem signatureSampleCount_eq_index (k : ℕ) (hk : 0 < k) :
    signatureSampleCount k = (minimumRootIndex k hk).val := by
  have hsample (j : Fin (interiorBoundaryRoots k).card) :
      matrixSignature (specializedHermiteMatrix k (specializeParameter (boundarySample k j))) = 1 ↔
        j < minimumRootIndex k hk :=
    (specializedHermite_signature_threshold hk _).trans (boundarySample_le_minimum_iff k hk j)
  have hfilter : (Finset.univ.filter (fun j : Fin (interiorBoundaryRoots k).card =>
      matrixSignature (specializedHermiteMatrix k (specializeParameter (boundarySample k j))) = 1)) =
        Finset.Iio (minimumRootIndex k hk) := by
    ext j
    simp [hsample]
  rw [signatureSampleCount, hfilter, Fin.card_Iio]

theorem signatureSampleCount_lt (k : ℕ) (hk : 0 < k) :
    signatureSampleCount k < (interiorBoundaryRoots k).card := by
  rw [signatureSampleCount_eq_index k hk]
  exact (minimumRootIndex k hk).isLt

def algebraicMinimum (n : ℕ) (hn : 0 < n) : ℝ :=
  if h : n = 1 then 2 else
    boundaryRoot (n - 1)
      ⟨signatureSampleCount (n - 1), signatureSampleCount_lt (n - 1) (by omega)⟩

theorem algebraicMinimum_eq_minimum (n : ℕ) (hn : 0 < n) :
    algebraicMinimum n hn = minimum n := by
  by_cases h : n = 1
  · subst n
    simp [algebraicMinimum, minimum_one]
  · have hk : 0 < n - 1 := by omega
    have hfin : (⟨signatureSampleCount (n - 1), signatureSampleCount_lt (n - 1) hk⟩ :
        Fin (interiorBoundaryRoots (n - 1)).card) = minimumRootIndex (n - 1) hk := by
      apply Fin.ext
      exact signatureSampleCount_eq_index (n - 1) hk
    rw [algebraicMinimum, dif_neg h, hfin, boundaryRoot_minimumRootIndex]
    congr 1
    omega

end Erdos1131


end
end PrivateSource_RootSelection


                                     
section PrivateSource_PolynomialEnergy

                                                                   

open Polynomial MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

def coefficientPolynomial {n : ℕ} (c : Fin n → ℝ) : ℝ[X] :=
  ∑ j, Polynomial.monomial j.val (c j)

theorem coefficientPolynomial_eval {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    (coefficientPolynomial c).eval x = ∑ j, c j * x ^ j.val := by
  simp [coefficientPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem coefficientPolynomial_coeff {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (coefficientPolynomial c).coeff j.val = c j := by
  classical
  calc
    (coefficientPolynomial c).coeff j.val
      = ∑ b : Fin n, if b.val = j.val then c b else 0 := by
          simp only [coefficientPolynomial, Polynomial.finsetSum_coeff,
            Polynomial.coeff_monomial, Finsupp.single_apply]
    _ = if j.val = j.val then c j else 0 := by
          refine Finset.sum_eq_single j ?_ ?_
          · intro b _ hbj
            have hne : b.val ≠ j.val := fun h => hbj (Fin.ext_iff.mpr h)
            simp [hne]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
    _ = c j := by simp

theorem coefficientPolynomial_degree_lt {n : ℕ} (c : Fin n → ℝ) :
    (coefficientPolynomial c).degree < n := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ n).mpr
  intro j hj
  classical
  simp only [coefficientPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : i.val ≠ j := by
    have := i.isLt
    omega
  simp [Polynomial.coeff_monomial, hne]

theorem coefficientPolynomial_of_polynomial {n : ℕ} (p : ℝ[X]) (hp : p.degree < n) :
    coefficientPolynomial (fun j : Fin n => p.coeff j.val) = p := by
  ext j
  by_cases hj : j < n
  · exact coefficientPolynomial_coeff _ ⟨j, hj⟩
  · have hjn : n ≤ j := by omega
    rw [(Polynomial.degree_lt_iff_coeff_zero _ n).mp
      (coefficientPolynomial_degree_lt _) j hjn,
      (Polynomial.degree_lt_iff_coeff_zero _ n).mp hp j hjn]

theorem coefficientPolynomial_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    coefficientPolynomial c ≠ 0 := by
  intro hp
  apply hc
  funext j
  have h := congrArg (fun p : ℝ[X] => p.coeff j.val) hp
  simpa only [coefficientPolynomial_coeff, Polynomial.coeff_zero, Pi.zero_apply] using h

theorem continuous_coefficientPolynomial_eval (n : ℕ) :
    Continuous (fun z : (Fin n → ℝ) × ℝ => (coefficientPolynomial z.fst).eval z.snd) := by
  simp only [coefficientPolynomial_eval]
  fun_prop

def rowEnergy {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (coefficientPolynomial c).eval x ^ 2

theorem rowEnergy_nonneg {n : ℕ} (c : Fin n → ℝ) : 0 ≤ rowEnergy c := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  positivity

theorem rowEnergy_pos {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < rowEnergy c := by
  have href := referenceNodes_admissible hn
  have hnonzero := coefficientPolynomial_ne_zero hc
  have hex : ∃ j : Fin n, (coefficientPolynomial c).eval (referenceNodes n j) ≠ 0 := by
    by_contra! h
    apply hnonzero
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ href.1.injOn
    · simpa only [Finset.card_univ, Fintype.card_fin] using coefficientPolynomial_degree_lt c
    · simp
    · intro j hj
      simp [h j]
  obtain ⟨j, hj⟩ := hex
  change 0 < ∫ x in (-1 : ℝ)..1, (coefficientPolynomial c).eval x ^ 2
  apply intervalIntegral.integral_pos (by norm_num)
    ((coefficientPolynomial c).continuous.pow 2).continuousOn
  · intro x hx
    exact sq_nonneg _
  · exact ⟨referenceNodes n j, href.2 j, sq_pos_of_ne_zero hj⟩

theorem rowEnergy_eq_moments {n : ℕ} (c : Fin n → ℝ) :
    rowEnergy c = ∑ j, ∑ l, c j * c l *
      (∫ x in (-1 : ℝ)..1, x ^ (j.val + l.val)) := by
  classical
  have hterm (j l : Fin n) (x : ℝ) :
      (c j * x ^ j.val) * (c l * x ^ l.val) = c j * c l * x ^ (j.val + l.val) := by
    rw [pow_add]
    ring
  have hint (j l : Fin n) : IntervalIntegrable
      (fun x : ℝ => c j * c l * x ^ (j.val + l.val)) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintSum (j : Fin n) : IntervalIntegrable
      (fun x : ℝ => ∑ l, c j * c l * x ^ (j.val + l.val)) volume (-1) 1 := by
    have hfun : (∑ l : Fin n, fun x : ℝ => c j * c l * x ^ (j.val + l.val)) =
        (fun x : ℝ => ∑ l, c j * c l * x ^ (j.val + l.val)) := by
      funext x
      simp only [Finset.sum_apply]
    rw [← hfun]
    exact IntervalIntegrable.sum Finset.univ (fun l _ => hint j l)
  unfold rowEnergy
  simp_rw [coefficientPolynomial_eval, pow_two, Finset.sum_mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j x => ∑ l, c j * c l * x ^ (j.val + l.val)) (fun j _ => hintSum j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_finsetSum
    (f := fun l x => c j * c l * x ^ (j.val + l.val)) (fun l _ => hint j l)]
  simp only [intervalIntegral.integral_const_mul]

def coefficientEnergy {n : ℕ} (c : Fin n → Fin n → ℝ) : ℝ := ∑ i, rowEnergy (c i)

theorem coefficientEnergy_nonneg {n : ℕ} (c : Fin n → Fin n → ℝ) :
    0 ≤ coefficientEnergy c := Finset.sum_nonneg (fun i _ => rowEnergy_nonneg (c i))

theorem coefficientEnergy_pos {n : ℕ} (hn : 0 < n) {c : Fin n → Fin n → ℝ} (hc : c ≠ 0) :
    0 < coefficientEnergy c := by
  have hi : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  obtain ⟨i, hi⟩ := hi
  exact Finset.sum_pos' (fun j _ => rowEnergy_nonneg (c j))
    ⟨i, Finset.mem_univ i, rowEnergy_pos hn hi⟩

theorem continuous_coefficientEnergy (n : ℕ) :
    Continuous (coefficientEnergy (n := n)) := by
  unfold coefficientEnergy
  simp_rw [rowEnergy_eq_moments]
  fun_prop

theorem coefficientEnergy_smul {n : ℕ} (r : ℝ) (c : Fin n → Fin n → ℝ) :
    coefficientEnergy (r • c) = r ^ 2 * coefficientEnergy c := by
  unfold coefficientEnergy
  simp_rw [rowEnergy_eq_moments, Pi.smul_apply, smul_eq_mul]
  have hterm (i j l : Fin n) (a : ℝ) :
      r * c i j * (r * c i l) * a = r ^ 2 * (c i j * c i l * a) := by ring
  simp_rw [hterm, ← Finset.mul_sum]

end Erdos1131


end
end PrivateSource_PolynomialEnergy


                                        
section PrivateSource_InterpolationStates

                                                                             

open Polynomial MeasureTheory
open scoped BigOperators

noncomputable section

namespace Erdos1131

abbrev InterpolationState (n : ℕ) := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

def ValidInterpolationState {n : ℕ} (z : InterpolationState n) : Prop :=
  z.fst ∈ nodeBox n ∧ ∀ i j,
    (coefficientPolynomial (z.snd i)).eval (z.fst j) = if i = j then 1 else 0

set_option maxHeartbeats 2000000 in
theorem continuous_state_evaluation (n : ℕ) (i j : Fin n) :
    Continuous (fun z : InterpolationState n =>
      (coefficientPolynomial (z.snd i)).eval (z.fst j)) := by
  have hpair : Continuous (fun z : InterpolationState n => (z.snd i, z.fst j)) :=
    (((continuous_apply i).comp continuous_snd).prodMk
      ((continuous_apply j).comp continuous_fst))
  exact (continuous_coefficientPolynomial_eval n).comp hpair

theorem validInterpolationState_closed (n : ℕ) :
    IsClosed {z : InterpolationState n | ValidInterpolationState z} := by
  have hset : {z : InterpolationState n | ValidInterpolationState z} =
      (Prod.fst ⁻¹' nodeBox n) ∩ ⋂ i : Fin n, ⋂ j : Fin n, {z : InterpolationState n |
        (coefficientPolynomial (z.snd i)).eval (z.fst j) = if i = j then 1 else 0} := by
    ext z
    simp [ValidInterpolationState]
  rw [hset]
  apply IsClosed.inter ((isCompact_nodeBox n).isClosed.preimage continuous_fst)
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq (continuous_state_evaluation n i j) continuous_const

theorem validState_admissible {n : ℕ} {z : InterpolationState n}
    (hz : ValidInterpolationState z) : Admissible z.fst := by
  constructor
  · intro i j hij
    by_contra hne
    have hself := hz.2 i i
    have hother := hz.2 i j
    rw [hij] at hself
    simp only [ite_eq_left, ite_eq_right hne] at hself hother
    linarith
  · intro i
    exact hz.1 i

theorem validState_polynomial {n : ℕ} {z : InterpolationState n}
    (hz : ValidInterpolationState z) (i : Fin n) :
    coefficientPolynomial (z.snd i) = cardinalPolynomial z.fst i := by
  have hinj := (validState_admissible hz).1
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj.injOn
  · simpa only [Finset.card_univ, Fintype.card_fin] using coefficientPolynomial_degree_lt (z.snd i)
  · simpa only [Finset.card_univ, Fintype.card_fin] using cardinalPolynomial_degree_lt hinj i
  · intro j hj
    exact (hz.2 i j).trans (cardinal_at_node hinj i j).symm

theorem validState_energy {n : ℕ} {z : InterpolationState n}
    (hz : ValidInterpolationState z) : coefficientEnergy z.snd = energy z.fst := by
  unfold coefficientEnergy rowEnergy energy squareSum
  simp_rw [validState_polynomial hz]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x => cardinal z.fst i x ^ 2) (fun i _ =>
      ((cardinalPolynomial z.fst i).continuous.pow 2).intervalIntegrable _ _)]
  rfl

def stateOfNodes {n : ℕ} (nodes : Fin n → ℝ) : InterpolationState n :=
  (nodes, fun i j => (cardinalPolynomial nodes i).coeff j.val)

theorem stateOfNodes_valid {n : ℕ} {nodes : Fin n → ℝ} (h : Admissible nodes) :
    ValidInterpolationState (stateOfNodes nodes) := by
  constructor
  · intro i
    exact h.2 i
  · intro i j
    change (coefficientPolynomial (fun a : Fin n => (cardinalPolynomial nodes i).coeff a.val)).eval
      (nodes j) = if i = j then 1 else 0
    rw [coefficientPolynomial_of_polynomial _ (cardinalPolynomial_degree_lt h.1 i)]
    exact cardinal_at_node h.1 i j

theorem validStates_nonempty {n : ℕ} (hn : 0 < n) :
    Set.Nonempty {z : InterpolationState n | ValidInterpolationState z} :=
  ⟨stateOfNodes (referenceNodes n), stateOfNodes_valid (referenceNodes_admissible hn)⟩

end Erdos1131


end
end PrivateSource_InterpolationStates


                                          
section PrivateSource_HomogeneousLowerBound

                                                                               

noncomputable section

namespace Erdos1131

theorem positive_homogeneous_lower_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : E → ℝ) (hcontinuous : Continuous p)
    (hhom : ∀ r : ℝ, ∀ x, p (r • x) = r ^ 2 * p x)
    (hpos : ∀ x, x ≠ 0 → 0 < p x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ p x := by
  have hzero : p 0 = 0 := by
    simpa using hhom 0 (0 : E)
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
    refine ⟨1, by norm_num, ?_⟩
    intro x
    rw [Subsingleton.elim x 0, norm_zero, hzero]
    norm_num
  | inr hnontrivial =>
    letI : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨z, hz⟩ := exists_ne (0 : E)
    have hnormz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hzunit : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, norm_inv, hnormz]
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨_, hzunit⟩ hcontinuous.continuousOn
    have hyne : y ≠ 0 := by
      intro h
      simp [h] at hy
    refine ⟨p y, hpos y hyne, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx, hzero]
    · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      let u : E := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, norm_inv, hnorm]
      have hscale : ‖x‖ • u = x := by
        simp [u, smul_smul, hnorm]
      have hpx : p x = ‖x‖ ^ 2 * p u := by
        rw [← hscale, hhom]
        rw [hscale]
      rw [hpx, mul_comm (p y)]
      exact mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg ‖x‖)

end Erdos1131


end
end PrivateSource_HomogeneousLowerBound


                                      
section PrivateSource_MinimumAttainment

                                                                        

noncomputable section

namespace Erdos1131

theorem coefficientEnergy_lower_bound {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → Fin n → ℝ, c * ‖v‖ ^ 2 ≤ coefficientEnergy v :=
  positive_homogeneous_lower_bound coefficientEnergy (continuous_coefficientEnergy n)
    coefficientEnergy_smul (fun v hv => coefficientEnergy_pos hn hv)

theorem minimum_validState_exists {n : ℕ} (hn : 0 < n) :
    ∃ z : InterpolationState n, ValidInterpolationState z ∧
      ∀ w : InterpolationState n, ValidInterpolationState w →
        coefficientEnergy z.snd ≤ coefficientEnergy w.snd := by
  obtain ⟨z₀, hz₀⟩ := validStates_nonempty hn
  obtain ⟨c, hc, hlower⟩ := coefficientEnergy_lower_bound hn
  let E₀ := coefficientEnergy z₀.snd
  let B := max ‖z₀.snd‖ (E₀ / c + 1)
  have hE₀ : 0 ≤ E₀ := coefficientEnergy_nonneg z₀.snd
  have hB : 0 ≤ B := (norm_nonneg z₀.snd).trans (le_max_left _ _)
  have hB₁ : 1 ≤ B := by
    have hratio : 0 ≤ E₀ / c := div_nonneg hE₀ hc.le
    have hmax := le_max_right ‖z₀.snd‖ (E₀ / c + 1)
    dsimp only [B]
    linarith
  have hstrict : E₀ < c * B ^ 2 := by
    have hratio : c * (E₀ / c) = E₀ := by field_simp [ne_of_gt hc]
    have hmax : E₀ / c + 1 ≤ B := le_max_right _ _
    have hCB := mul_le_mul_of_nonneg_left hmax hc.le
    have hsq : B ≤ B ^ 2 := by nlinarith
    have hCBsq := mul_le_mul_of_nonneg_left hsq hc.le
    nlinarith
  let K : Set (InterpolationState n) :=
    (nodeBox n ×ˢ Metric.closedBall 0 B) ∩ {z | ValidInterpolationState z}
  have hcompact : IsCompact K :=
    ((isCompact_nodeBox n).prod (isCompact_closedBall (0 : Fin n → Fin n → ℝ) B)).inter_right
      (validInterpolationState_closed n)
  have hz₀K : z₀ ∈ K := by
    refine ⟨⟨hz₀.1, ?_⟩, hz₀⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_left ‖z₀.snd‖ (E₀ / c + 1)
  obtain ⟨z, hzK, hzmin⟩ := hcompact.exists_isMinOn ⟨z₀, hz₀K⟩
    ((continuous_coefficientEnergy n).comp continuous_snd).continuousOn
  refine ⟨z, hzK.2, ?_⟩
  intro w hw
  by_cases hwK : w ∈ K
  · exact hzmin hwK
  · have hwBall : w.snd ∉ Metric.closedBall 0 B := by
      intro hball
      exact hwK ⟨⟨hw.1, hball⟩, hw⟩
    have hwNorm : B < ‖w.snd‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hwBall
    have hsq : B ^ 2 ≤ ‖w.snd‖ ^ 2 := by nlinarith [norm_nonneg w.snd]
    have hout : E₀ < coefficientEnergy w.snd :=
      hstrict.trans_le ((mul_le_mul_of_nonneg_left hsq hc.le).trans (hlower w.snd))
    exact (hzmin hz₀K).trans hout.le

theorem minimum_attained (n : ℕ) (hn : 0 < n) :
    ∃ nodes : Fin n → ℝ, Admissible nodes ∧ energy nodes = minimum n := by
  obtain ⟨z, hz, hmin⟩ := minimum_validState_exists hn
  refine ⟨z.fst, validState_admissible hz, le_antisymm ?_ (minimum_le_energy (validState_admissible hz))⟩
  unfold minimum
  apply le_csInf (attainableValues_nonempty hn)
  rintro v ⟨nodes, hnodes, henergy⟩
  have h := hmin (stateOfNodes nodes) (stateOfNodes_valid hnodes)
  rw [validState_energy hz, validState_energy (stateOfNodes_valid hnodes)] at h
  simpa only [stateOfNodes, henergy] using h

end Erdos1131


end
end PrivateSource_MinimumAttainment


                                     
section PrivateSource_CompleteSolution

                                                                            

noncomputable section

namespace Erdos1131

                                                                                        
theorem erdos1131_solution (n : ℕ) (hn : 0 < n) :
    ∃ nodes : Fin n → ℝ,
      Admissible nodes ∧
      energy nodes = algebraicMinimum n hn ∧
      ∀ other : Fin n → ℝ, Admissible other → algebraicMinimum n hn ≤ energy other := by
  obtain ⟨nodes, hnodes, henergy⟩ := minimum_attained n hn
  refine ⟨nodes, hnodes, henergy.trans (algebraicMinimum_eq_minimum n hn).symm, ?_⟩
  intro other hother
  rw [algebraicMinimum_eq_minimum n hn]
  exact minimum_le_energy hother

end Erdos1131


end
end PrivateSource_CompleteSolution










end Assembled_Erdos1131Full

section Assembled_Erdos1131Asymptotic_Definitions
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  





   
                                                         

                                                                     
                                                                             
                         
  

open scoped BigOperators Interval
open Filter Set

namespace Erdos1131Asymptotic

def Admissible {n : ℕ} (x : Fin n ↪ ℝ) : Prop :=
  ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1

noncomputable def functional {n : ℕ} (x : Fin n ↪ ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1,
    ∑ k : Fin n,
      ((Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval t) ^ 2

def values (n : ℕ) : Set ℝ :=
  {y | ∃ x : Fin n ↪ ℝ, Admissible x ∧ functional x = y}

noncomputable def M (n : ℕ) : ℝ :=
  sInf (values n)

noncomputable def scaledDefect (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (2 - M (n + 1))

                                                                            
noncomputable def canonicalNodes (n : ℕ) : Fin n ↪ ℝ where
  toFun k := (k : ℝ) / (n + 1 : ℕ)
  inj' := by
    intro i j hij
    apply Fin.ext
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_left_inj' hn).mp hij

theorem canonicalNodes_admissible (n : ℕ) : Admissible (canonicalNodes n) := by
  intro k
  constructor
  · change (-1 : ℝ) ≤ (k : ℝ) / (n + 1 : ℕ)
    have : 0 ≤ (k : ℝ) / (n + 1 : ℕ) := by positivity
    linarith
  · change (k : ℝ) / (n + 1 : ℕ) ≤ 1
    apply div_le_one_of_le₀
    · exact_mod_cast (Nat.le_of_lt (k.isLt.trans (Nat.lt_succ_self n)))
    · positivity

theorem values_nonempty (n : ℕ) : (values n).Nonempty :=
  ⟨functional (canonicalNodes n), canonicalNodes n, canonicalNodes_admissible n, rfl⟩

theorem functional_nonneg {n : ℕ} (x : Fin n ↪ ℝ) : 0 ≤ functional x := by
  apply intervalIntegral.integral_nonneg_of_forall
  · norm_num
  · intro t
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem values_bddBelow (n : ℕ) : BddBelow (values n) :=
  ⟨0, by
    rintro y ⟨x, -, rfl⟩
    exact functional_nonneg x⟩

theorem M_nonneg (n : ℕ) : 0 ≤ M n :=
  le_csInf (values_nonempty n) fun _ hy ↦
    let ⟨x, _, hxy⟩ := hy
    hxy ▸ functional_nonneg x

theorem M_le_functional {n : ℕ} (x : Fin n ↪ ℝ) (hx : Admissible x) :
    M n ≤ functional x :=
  csInf_le (values_bddBelow n) ⟨x, hx, rfl⟩

theorem basis_intervalIntegrable {n : ℕ} (x : Fin n ↪ ℝ) (k : Fin n) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval t)
      MeasureTheory.volume (-1) 1 :=
  (Polynomial.continuous _).intervalIntegrable _ _

theorem sum_sq_intervalIntegrable {n : ℕ} (x : Fin n ↪ ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦
        ∑ k : Fin n,
          ((Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval t) ^ 2)
      MeasureTheory.volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem basis_eval_self {n : ℕ} (x : Fin n ↪ ℝ) (k : Fin n) :
    (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval (x k) = 1 := by
  simpa using Lagrange.eval_basis_self x.injective.injOn (Finset.mem_univ k)

theorem basis_eval_of_ne {n : ℕ} (x : Fin n ↪ ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval (x j) = 0 := by
  exact Lagrange.eval_basis_of_ne (Ne.symm hjk) (Finset.mem_univ j)

theorem basis_eq_product {n : ℕ} (x : Fin n ↪ ℝ) (k : Fin n) :
    Lagrange.basis Finset.univ (x : Fin n → ℝ) k =
      ∏ i ∈ (Finset.univ.erase k),
        Polynomial.C ((x k - x i)⁻¹) * (Polynomial.X - Polynomial.C (x i)) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor]

theorem basis_eval_eq_product {n : ℕ} (x : Fin n ↪ ℝ) (k : Fin n) (t : ℝ) :
    (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval t =
      ∏ i ∈ (Finset.univ.erase k), (t - x i) / (x k - x i) := by
  rw [basis_eq_product]
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]

theorem node_sub_ne_zero {n : ℕ} (x : Fin n ↪ ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    x i - x j ≠ 0 :=
  sub_ne_zero.mpr (x.injective.ne hij)

theorem lagrange_denominator_ne_zero {n : ℕ} (x : Fin n ↪ ℝ) (k : Fin n) :
    ∏ i ∈ Finset.univ.erase k, (x k - x i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact node_sub_ne_zero x (Finset.ne_of_mem_erase hi).symm

theorem sq_eq_abs_sq (a : ℝ) : a ^ 2 = |a| ^ 2 := by
  rw [sq_abs]

def permuteNodes {n : ℕ} (x : Fin n ↪ ℝ) (e : Fin n ≃ Fin n) : Fin n ↪ ℝ :=
  e.toEmbedding.trans x

@[simp]
theorem permuteNodes_apply {n : ℕ} (x : Fin n ↪ ℝ) (e : Fin n ≃ Fin n) (k : Fin n) :
    permuteNodes x e k = x (e k) :=
  rfl

theorem admissible_permuteNodes {n : ℕ} {x : Fin n ↪ ℝ} (e : Fin n ≃ Fin n)
    (hx : Admissible x) : Admissible (permuteNodes x e) :=
  fun k ↦ hx (e k)

theorem basis_permuteNodes {n : ℕ} (x : Fin n ↪ ℝ) (e : Fin n ≃ Fin n)
    (k : Fin n) :
    Lagrange.basis Finset.univ (permuteNodes x e : Fin n → ℝ) k =
      Lagrange.basis Finset.univ (x : Fin n → ℝ) (e k) := by
  simp only [Lagrange.basis, permuteNodes_apply]
  apply Finset.prod_equiv e
  · intro i
    simp
  · intro i hi
    rfl

theorem functional_permuteNodes {n : ℕ} (x : Fin n ↪ ℝ) (e : Fin n ≃ Fin n) :
    functional (permuteNodes x e) = functional x := by
  unfold functional
  congr 1
  funext t
  simp_rw [basis_permuteNodes]
  exact e.sum_comp (fun k : Fin n ↦
    ((Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval t) ^ 2)

theorem M_one : M 1 = 2 := by
  have hvalues : values 1 = {2} := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      simp [functional]
      norm_num
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact ⟨canonicalNodes 1, canonicalNodes_admissible 1, by
        simp [functional]
        norm_num⟩
  rw [M, hvalues, csInf_singleton]

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_Definitions

section Assembled_Erdos1131Asymptotic_DisproofBridge
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  



   
                                                    

                                                                              
                                                                              
                                                                
  

open Filter Set

namespace Erdos1131Asymptotic

theorem scaledDefect_ge_of_comparison
    {N : ℕ} (x : Fin (N + 1) ↪ ℝ) (hx : Admissible x)
    (hcomparison :
      (106 : ℝ) / 105 ≤
        ((N + 1 : ℕ) : ℝ) * (2 - functional x)) :
    (106 : ℝ) / 105 ≤ scaledDefect N := by
  rw [scaledDefect]
  calc
    (106 : ℝ) / 105
        ≤ ((N + 1 : ℕ) : ℝ) * (2 - functional x) := hcomparison
    _ ≤ ((N + 1 : ℕ) : ℝ) * (2 - M (N + 1)) := by
      gcongr
      exact M_le_functional x hx

theorem not_erdos_1131_of_eventual_comparison
    (hcomparison :
      ∀ᶠ N : ℕ in atTop,
        ∃ x : Fin (N + 1) ↪ ℝ,
          Admissible x ∧
            (106 : ℝ) / 105 ≤
              ((N + 1 : ℕ) : ℝ) * (2 - functional x)) :
    ¬ Tendsto scaledDefect atTop (nhds 1) := by
  intro hlimit
  have hupper : ∀ᶠ N : ℕ in atTop, scaledDefect N < (211 : ℝ) / 210 :=
    (tendsto_order.1 hlimit).2 _ (by norm_num)
  rw [eventually_atTop] at hcomparison hupper
  obtain ⟨N₁, hcomparison⟩ := hcomparison
  obtain ⟨N₂, hupper⟩ := hupper
  let N := max N₁ N₂
  have hN := hcomparison N (le_max_left _ _)
  have hNupper := hupper N (le_max_right _ _)
  obtain ⟨x, hx, hscaled⟩ := hN
  have hlower := scaledDefect_ge_of_comparison x hx hscaled
  norm_num at hlower hNupper
  linarith

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_DisproofBridge

section Assembled_Erdos1131Asymptotic_AsymptoticConclusion
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  



   
                                                                   

                                                                             
                                                                       
                                              
  

namespace Erdos1131Asymptotic

theorem scaled_comparison_of_functional_le
    {N : ℕ} (hN : 24780 ≤ N) (x : Fin (N + 1) ↪ ℝ)
    (hfunctional :
      functional x ≤
        2 - 107 / (105 * (N : ℝ)) + 118 / (N : ℝ) ^ 2) :
    (106 : ℝ) / 105 ≤
      ((N + 1 : ℕ) : ℝ) * (2 - functional x) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNrLarge : (24780 : ℝ) ≤ N := by exact_mod_cast hN
  have hdefect :
      107 / (105 * (N : ℝ)) - 118 / (N : ℝ) ^ 2 ≤
        2 - functional x := by
    linarith
  have harithmetic :
      (106 : ℝ) / 105 ≤
        ((N + 1 : ℕ) : ℝ) *
          (107 / (105 * (N : ℝ)) - 118 / (N : ℝ) ^ 2) := by
    rw [show (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 by norm_num]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hNrLarge) (le_of_lt hNr)]
  calc
    (106 : ℝ) / 105
        ≤ ((N + 1 : ℕ) : ℝ) *
            (107 / (105 * (N : ℝ)) - 118 / (N : ℝ) ^ 2) :=
      harithmetic
    _ ≤ ((N + 1 : ℕ) : ℝ) * (2 - functional x) := by
      gcongr

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_AsymptoticConclusion

section Assembled_Erdos1131Asymptotic_ChebyshevBound
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  






   
                                          

                                                                          
                                                                              
                                                                       

                                                                            
                                                                        
                                                                            
                  
  

open scoped BigOperators

namespace Erdos1131Asymptotic.ChebyshevBound

noncomputable section

                                                           
def chebMoment (r : ℕ) : ℝ :=
  1 / (1 - 4 * (r : ℝ) ^ 2)

                                                
def SameParity (j k : ℕ) : Prop :=
  j % 2 = k % 2

instance (j k : ℕ) : Decidable (SameParity j k) :=
  inferInstanceAs (Decidable (j % 2 = k % 2))

                                                                           
def chebH (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun j k =>
    if SameParity j.val k.val then
      chebMoment ((j.val + k.val) / 2) + chebMoment (j.val.dist k.val / 2)
    else 0

                                                      
                             
def chebK (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun j k =>
    if SameParity j.val k.val then
      (((1 / 6 : ℝ) ^ ((j.val + k.val) / 2) +
        (1 / 6 : ℝ) ^ (j.val.dist k.val / 2)) / 2)
    else 0

                                                        
                                                                      
                                                    
def chebDInvEntry (N i : ℕ) : ℝ :=
  if i = 0 then 1 / 2 else if i = N then 6 / 7 else 1

def chebDInv (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i => chebDInvEntry N i

                                              
                               
def chebY (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (2 / (N : ℝ)) • (chebDInv N * chebK N)

                                   
def chebZ (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 + chebY N)⁻¹

                                                                             
def chebInverseRemainder (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  chebY N * chebY N * chebZ N * ((2 / (N : ℝ)) • chebDInv N)

                                                                          
                                       
def absRowSum {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) : ℝ :=
  ∑ j, |A i j|

                                                    
def RowBound {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (c : ℝ) : Prop :=
  ∀ i, absRowSum A i ≤ c

                                                                     
def maxAbsRowSum {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (absRowSum A)

theorem le_maxAbsRowSum {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    absRowSum A i ≤ maxAbsRowSum A :=
  Finset.le_sup' (absRowSum A) (Finset.mem_univ i)

theorem rowBound_maxAbsRowSum
    {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    (A : Matrix m n ℝ) :
    RowBound A (maxAbsRowSum A) :=
  le_maxAbsRowSum A

theorem maxAbsRowSum_le_iff
    {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    (A : Matrix m n ℝ) (c : ℝ) :
    maxAbsRowSum A ≤ c ↔ RowBound A c := by
  rw [maxAbsRowSum, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const, RowBound]

theorem abs_chebMoment_le_one (r : ℕ) :
    |chebMoment r| ≤ 1 := by
  by_cases hr : r = 0
  · subst r
    norm_num [chebMoment]
  · have hr_nat : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hr_real : (1 : ℝ) ≤ r := by exact_mod_cast hr_nat
    have hneg : 1 - 4 * (r : ℝ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have habs : 1 ≤ |1 - 4 * (r : ℝ) ^ 2| := by
      rw [abs_of_nonpos hneg]
      nlinarith [sq_nonneg ((r : ℝ) - 1)]
    rw [chebMoment, one_div, abs_inv]
    exact inv_le_one_of_one_le₀ habs

@[simp]
theorem chebMoment_zero : chebMoment 0 = 1 := by
  norm_num [chebMoment]

theorem chebMoment_succ (m : ℕ) :
    chebMoment (m + 1) =
      -(1 : ℝ) / ((2 * m + 1) * (2 * m + 3)) := by
  unfold chebMoment
  push_cast
  rw [show 1 - 4 * ((m : ℝ) + 1) ^ 2 =
      -((2 * m + 1) * (2 * m + 3)) by ring]
  simp only [one_div, inv_neg, neg_div]

                                       
                                       
theorem sum_chebMoment_succ (m : ℕ) :
    Finset.sum (Finset.range m) (fun r => chebMoment (r + 1)) =
      -(m : ℝ) / (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rw [chebMoment_succ]
      push_cast
      have h₁ : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h₂ : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      field_simp
      ring

theorem abs_chebH_entry_le_two (N : ℕ) (i j : Fin (N + 1)) :
    |chebH N i j| ≤ 2 := by
  rw [chebH]
  split_ifs
  · calc
      |chebMoment ((i.val + j.val) / 2) +
          chebMoment (i.val.dist j.val / 2)| ≤
          |chebMoment ((i.val + j.val) / 2)| +
            |chebMoment (i.val.dist j.val / 2)| := abs_add_le _ _
      _ ≤ 1 + 1 :=
        (add_le_add (abs_chebMoment_le_one _) (abs_chebMoment_le_one _))
      _ = 2 := by norm_num
  · norm_num

theorem chebH_diag (N : ℕ) (i : Fin (N + 1)) :
    chebH N i i = 1 + chebMoment i.val := by
  have hii : (i.val + i.val) / 2 = i.val := by
    rw [← Nat.two_mul i.val, Nat.mul_div_cancel_left]
    norm_num
  rw [chebH, if_pos (show SameParity i.val i.val from rfl)]
  rw [hii, Nat.dist_self, Nat.zero_div, chebMoment_zero, add_comm]

theorem trace_chebH_mul_chebDInv_eq_sum (N : ℕ) :
    Matrix.trace (chebH N * chebDInv N) =
      ∑ i : Fin (N + 1),
        (1 + chebMoment i.val) * chebDInvEntry N i.val := by
  classical
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change (chebH N * chebDInv N) i i =
    (1 + chebMoment i.val) * chebDInvEntry N i.val
  rw [Matrix.mul_apply, chebDInv]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [chebH_diag]

theorem chebDInvEntry_fin_eq
    {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    chebDInvEntry N i.val =
      1 - (if i = 0 then 1 / 2 else 0) -
        (if i = Fin.last N then 1 / 7 else 0) := by
  by_cases hi0 : i = 0
  · subst i
    simp [chebDInvEntry, hN.ne']
    norm_num
  · by_cases hiN : i = Fin.last N
    · subst i
      simp [chebDInvEntry, hN.ne']
      norm_num
    · have hival0 : i.val ≠ 0 := by
        intro h
        apply hi0
        exact Fin.ext h
      have hivalN : i.val ≠ N := by
        intro h
        apply hiN
        exact Fin.ext h
      simp [chebDInvEntry, hi0, hiN, hival0, hivalN]

theorem sum_mul_chebDInvEntry
    {N : ℕ} (hN : 0 < N) (f : Fin (N + 1) → ℝ) :
    (∑ i, f i * chebDInvEntry N i.val) =
      (∑ i, f i) - f 0 / 2 - f (Fin.last N) / 7 := by
  classical
  simp_rw [chebDInvEntry_fin_eq hN]
  calc
    (∑ i, f i *
        (1 - (if i = 0 then 1 / 2 else 0) -
          (if i = Fin.last N then 1 / 7 else 0))) =
        ∑ i, (f i - (if i = 0 then f i / 2 else 0) -
          (if i = Fin.last N then f i / 7 else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> ring
    _ = (∑ i, f i) - f 0 / 2 - f (Fin.last N) / 7 := by
      simp only [Finset.sum_sub_distrib]
      simp

theorem sum_chebMoment_fin (N : ℕ) :
    (∑ i : Fin (N + 1), chebMoment i.val) =
      1 - (N : ℝ) / (2 * N + 1) := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ',
    sum_chebMoment_succ, chebMoment_zero]
  ring

theorem trace_chebH_mul_chebDInv_exact
    {N : ℕ} (hN : 0 < N) :
    Matrix.trace (chebH N * chebDInv N) =
      (N : ℝ) + 5 / 14 + 1 / (2 * (2 * N + 1)) -
        chebMoment N / 7 := by
  rw [trace_chebH_mul_chebDInv_eq_sum,
    sum_mul_chebDInvEntry hN, Fin.last]
  rw [show (∑ i : Fin (N + 1), (1 + chebMoment i.val)) =
      (N + 1 : ℝ) + ∑ i : Fin (N + 1), chebMoment i.val by
        simp only [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring,
    sum_chebMoment_fin]
  simp only [Fin.val_zero, chebMoment_zero]
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem trace_chebH_mul_chebDInv_le
    {N : ℕ} (hN : 0 < N) :
    Matrix.trace (chebH N * chebDInv N) ≤
      (N : ℝ) + 5 / 14 + 1 / N := by
  rw [trace_chebH_mul_chebDInv_exact hN]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hden : (0 : ℝ) < 4 * (N : ℝ) ^ 2 - 1 := by
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have ha :
      (1 : ℝ) / (2 * (2 * N + 1)) ≤ 1 / (4 * N) := by
    apply (div_le_div_iff₀
      (by positivity : (0 : ℝ) < 2 * (2 * N + 1))
      (by positivity : (0 : ℝ) < 4 * N)).2
    nlinarith
  have hb :
      (1 : ℝ) / (4 * (N : ℝ) ^ 2 - 1) / 7 ≤ 1 / (7 * N) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) hNpos)
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hinv : 0 ≤ (1 : ℝ) / N := by positivity
  unfold chebMoment
  rw [show (1 : ℝ) - 4 * (N : ℝ) ^ 2 =
    -(4 * (N : ℝ) ^ 2 - 1) by ring, div_neg, neg_div,
    sub_neg_eq_add]
  have herr :
      (1 : ℝ) / (2 * (2 * N + 1)) +
          1 / (4 * (N : ℝ) ^ 2 - 1) / 7 ≤ 1 / N := by
    calc
      (1 : ℝ) / (2 * (2 * N + 1)) +
          1 / (4 * (N : ℝ) ^ 2 - 1) / 7 ≤
          1 / (4 * N) + 1 / (7 * N) := add_le_add ha hb
      _ ≤ 1 / N := by
        ring_nf at *
        nlinarith
  linarith

                                                                   
theorem sum_one_sixth_pow_le
    {α : Type*} (s : Finset α) (e : α → ℕ)
    (he : Set.InjOn e s) :
    (∑ x ∈ s, (1 / 6 : ℝ) ^ e x) ≤ 6 / 5 := by
  classical
  rw [← Finset.sum_image he]
  calc
    (∑ r ∈ s.image e, (1 / 6 : ℝ) ^ r) ≤
        ∑' r : ℕ, (1 / 6 : ℝ) ^ r := by
      exact (summable_geometric_of_norm_lt_one
        (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)).sum_le_tsum _
          (fun _ _ => by positivity)
    _ = 6 / 5 := by
      rw [tsum_geometric_of_norm_lt_one
        (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)]
      norm_num

def sameParityIndices (N : ℕ) (i : Fin (N + 1)) :
    Finset (Fin (N + 1)) :=
  Finset.univ.filter fun j => SameParity i.val j.val

def sameParityLeftIndices (N : ℕ) (i : Fin (N + 1)) :
    Finset (Fin (N + 1)) :=
  Finset.univ.filter fun j =>
    SameParity i.val j.val ∧ j.val ≤ i.val

def sameParityRightIndices (N : ℕ) (i : Fin (N + 1)) :
    Finset (Fin (N + 1)) :=
  Finset.univ.filter fun j =>
    SameParity i.val j.val ∧ i.val < j.val

theorem injOn_dist_div_two_left
    {N : ℕ} (i : Fin (N + 1)) :
    Set.InjOn (fun j : Fin (N + 1) => i.val.dist j.val / 2)
      (sameParityLeftIndices N i) := by
  intro a ha c hc heq
  rw [Finset.mem_coe] at ha hc
  simp only [sameParityLeftIndices, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hc
  apply Fin.ext
  unfold SameParity at ha hc
  dsimp at heq
  rw [Nat.dist_comm i.val a.val, Nat.dist_eq_sub_of_le ha.2,
    Nat.dist_comm i.val c.val, Nat.dist_eq_sub_of_le hc.2] at heq
  omega

theorem injOn_dist_div_two_sub_one_right
    {N : ℕ} (i : Fin (N + 1)) :
    Set.InjOn (fun j : Fin (N + 1) => i.val.dist j.val / 2 - 1)
      (sameParityRightIndices N i) := by
  intro a ha c hc heq
  rw [Finset.mem_coe] at ha hc
  simp only [sameParityRightIndices, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hc
  apply Fin.ext
  unfold SameParity at ha hc
  dsimp at heq
  rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt ha.2),
    Nat.dist_eq_sub_of_le (Nat.le_of_lt hc.2)] at heq
  omega

theorem injOn_add_div_two
    {N : ℕ} (i : Fin (N + 1)) :
    Set.InjOn (fun j : Fin (N + 1) => (i.val + j.val) / 2)
      (sameParityIndices N i) := by
  intro a ha c hc heq
  rw [Finset.mem_coe] at ha hc
  simp only [sameParityIndices, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hc
  apply Fin.ext
  unfold SameParity at ha hc
  dsimp at heq
  have hea : (i.val + a.val) % 2 = 0 := by omega
  have hec : (i.val + c.val) % 2 = 0 := by omega
  have hda : ((i.val + a.val) / 2) * 2 = i.val + a.val := by omega
  have hdc : ((i.val + c.val) / 2) * 2 = i.val + c.val := by omega
  omega

theorem sum_dist_div_two_left_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityLeftIndices N i,
      (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)) ≤ 6 / 5 :=
  sum_one_sixth_pow_le _ _ (injOn_dist_div_two_left i)

theorem sum_add_div_two_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityIndices N i,
      (1 / 6 : ℝ) ^ ((i.val + j.val) / 2)) ≤ 6 / 5 :=
  sum_one_sixth_pow_le _ _ (injOn_add_div_two i)

theorem sum_dist_div_two_right_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityRightIndices N i,
      (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)) ≤ 1 / 5 := by
  have hshift :
      (∑ j ∈ sameParityRightIndices N i,
        (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)) =
      (1 / 6 : ℝ) *
        ∑ j ∈ sameParityRightIndices N i,
          (1 / 6 : ℝ) ^ (i.val.dist j.val / 2 - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := hj
    simp only [sameParityRightIndices, Finset.mem_filter,
      Finset.mem_univ, true_and] at hj'
    have hdist : 1 ≤ i.val.dist j.val / 2 := by
      rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt hj'.2)]
      unfold SameParity at hj'
      omega
    have hexp :
        i.val.dist j.val / 2 =
          (i.val.dist j.val / 2 - 1) + 1 := by omega
    calc
      (1 / 6 : ℝ) ^ (i.val.dist j.val / 2) =
          (1 / 6 : ℝ) ^ ((i.val.dist j.val / 2 - 1) + 1) := by
            exact congrArg (fun e : ℕ => (1 / 6 : ℝ) ^ e) hexp
      _ = (1 / 6 : ℝ) *
          (1 / 6 : ℝ) ^ (i.val.dist j.val / 2 - 1) := by
            rw [pow_succ]
            ring
  rw [hshift]
  have hgeom := sum_one_sixth_pow_le
    (sameParityRightIndices N i)
    (fun j : Fin (N + 1) => i.val.dist j.val / 2 - 1)
    (injOn_dist_div_two_sub_one_right i)
  calc
    (1 / 6 : ℝ) *
        ∑ j ∈ sameParityRightIndices N i,
          (1 / 6 : ℝ) ^ (i.val.dist j.val / 2 - 1) ≤
        (1 / 6 : ℝ) * (6 / 5) := by gcongr
    _ = 1 / 5 := by norm_num

theorem sum_dist_div_two_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityIndices N i,
      (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)) ≤ 7 / 5 := by
  have hleft :
      (sameParityIndices N i).filter (fun j => j.val ≤ i.val) =
        sameParityLeftIndices N i := by
    ext j
    simp only [sameParityIndices, sameParityLeftIndices,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hright :
      (sameParityIndices N i).filter (fun j => ¬j.val ≤ i.val) =
        sameParityRightIndices N i := by
    ext j
    simp only [sameParityIndices, sameParityRightIndices,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hj⟩
      exact ⟨hp, Nat.lt_of_not_ge hj⟩
    · rintro ⟨hp, hj⟩
      exact ⟨hp, Nat.not_le_of_lt hj⟩
  rw [← Finset.sum_filter_add_sum_filter_not
      (sameParityIndices N i) (fun j => j.val ≤ i.val)
      (fun j => (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)),
    hleft, hright]
  linarith [sum_dist_div_two_left_le i, sum_dist_div_two_right_le i]

theorem chebK_nonneg (N : ℕ) (i j : Fin (N + 1)) :
    0 ≤ chebK N i j := by
  rw [chebK]
  split_ifs
  · positivity
  · norm_num

theorem rowBound_chebK (N : ℕ) :
    RowBound (chebK N) (13 / 10) := by
  intro i
  have hsum :
      absRowSum (chebK N) i =
        ∑ j ∈ sameParityIndices N i,
          (((1 / 6 : ℝ) ^ ((i.val + j.val) / 2) +
            (1 / 6 : ℝ) ^ (i.val.dist j.val / 2)) / 2) := by
    rw [absRowSum]
    simp_rw [abs_of_nonneg (chebK_nonneg N i _)]
    simp only [sameParityIndices, Finset.sum_filter, chebK]
  rw [hsum]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  calc
    ((∑ x ∈ sameParityIndices N i,
        (1 / 6 : ℝ) ^ ((i.val + x.val) / 2)) +
      ∑ x ∈ sameParityIndices N i,
        (1 / 6 : ℝ) ^ (i.val.dist x.val / 2)) / 2 ≤
        ((6 / 5 : ℝ) + 7 / 5) / 2 := by
          exact div_le_div_of_nonneg_right
            (add_le_add (sum_add_div_two_le i) (sum_dist_div_two_le i))
            (by norm_num)
    _ = 13 / 10 := by norm_num

theorem absRowSum_nonneg {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    0 ≤ absRowSum A i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem absRowSum_smul {m n : Type*} [Fintype n]
    (a : ℝ) (A : Matrix m n ℝ) (i : m) :
    absRowSum (a • A) i = |a| * absRowSum A i := by
  classical
  simp only [absRowSum, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem rowBound_smul {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {c : ℝ} (hA : RowBound A c) (a : ℝ) :
    RowBound (a • A) (|a| * c) := by
  intro i
  rw [absRowSum_smul]
  exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg a)

theorem absRowSum_add_le {m n : Type*} [Fintype n]
    (A B : Matrix m n ℝ) (i : m) :
    absRowSum (A + B) i ≤ absRowSum A i + absRowSum B i := by
  classical
  simp only [absRowSum, Matrix.add_apply]
  calc
    ∑ j, |A i j + B i j| ≤ ∑ j, (|A i j| + |B i j|) :=
      Finset.sum_le_sum fun _ _ => abs_add_le _ _
    _ = _ := Finset.sum_add_distrib

theorem rowBound_add {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} {c d : ℝ}
    (hA : RowBound A c) (hB : RowBound B d) :
    RowBound (A + B) (c + d) := by
  intro i
  exact (absRowSum_add_le A B i).trans (add_le_add (hA i) (hB i))

theorem absRowSum_mul_le {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (i : m) :
    absRowSum (A * B) i ≤
      ∑ k, |A i k| * absRowSum B k := by
  classical
  simp only [absRowSum, Matrix.mul_apply]
  calc
    ∑ j, |∑ k, A i k * B k j| ≤
        ∑ j, ∑ k, |A i k * B k j| := by
      gcongr with j
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, ∑ j, |A i k * B k j| := Finset.sum_comm
    _ = ∑ k, |A i k| * ∑ j, |B k j| := by
      congr 1
      funext k
      simp only [abs_mul, Finset.mul_sum]

theorem rowBound_mul {m n p : Type*} [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} {c d : ℝ}
    (hA : RowBound A c) (hB : RowBound B d) (hd : 0 ≤ d) :
    RowBound (A * B) (c * d) := by
  intro i
  refine (absRowSum_mul_le A B i).trans ?_
  calc
    ∑ k, |A i k| * absRowSum B k ≤ ∑ k, |A i k| * d := by
      gcongr with k
      exact hB k
    _ = absRowSum A i * d := by
      simp only [absRowSum, Finset.sum_mul]
    _ ≤ c * d := mul_le_mul_of_nonneg_right (hA i) hd

theorem rowBound_one {n : Type*} [Fintype n] [DecidableEq n] :
    RowBound (1 : Matrix n n ℝ) 1 := by
  intro i
  rw [absRowSum]
  simp only [Matrix.one_apply, abs_ite, abs_one, abs_zero]
  exact le_of_eq <| by
    simp

theorem absRowSum_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → ℝ) (i : n) :
    absRowSum (Matrix.diagonal f) i = |f i| := by
  rw [absRowSum]
  simp only [Matrix.diagonal_apply, abs_ite, abs_zero]
  simp

theorem abs_chebDInvEntry_le_one {N i : ℕ} :
    |chebDInvEntry N i| ≤ 1 := by
  rw [chebDInvEntry]
  split_ifs <;> norm_num

theorem rowBound_chebDInv (N : ℕ) :
    RowBound (chebDInv N) 1 := by
  intro i
  rw [chebDInv, absRowSum_diagonal]
  exact abs_chebDInvEntry_le_one

theorem rowBound_chebY_of_rowBound_chebK
    {N : ℕ} (hN : 0 < N)
    (hK : RowBound (chebK N) (13 / 10)) :
    RowBound (chebY N) (13 / (5 * N)) := by
  have hprod : RowBound (chebDInv N * chebK N) (1 * (13 / 10)) :=
    rowBound_mul (rowBound_chebDInv N) hK (by norm_num)
  have hsmul := rowBound_smul hprod (2 / (N : ℝ))
  rw [chebY]
  convert hsmul using 1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_pos (div_pos (by norm_num) hNr)]
  field_simp
  ring

                                                                    
                                                                           
theorem rowBound_of_eq_one_sub_mul
    {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Y Z : Matrix n n ℝ) {q : ℝ}
    (hY : RowBound Y q) (hq1 : q < 1)
    (hZ : Z = 1 - Y * Z) :
    RowBound Z (1 / (1 - q)) := by
  let M := maxAbsRowSum Z
  have hM0 : 0 ≤ M := (absRowSum_nonneg Z (Classical.choice inferInstance)).trans
    (le_maxAbsRowSum Z (Classical.choice inferInstance))
  have hZM : RowBound Z M := rowBound_maxAbsRowSum Z
  have hYZ : RowBound (Y * Z) (q * M) :=
    rowBound_mul hY hZM hM0
  have hnegYZ : RowBound (-(Y * Z)) (q * M) := by
    intro i
    simpa only [absRowSum, Matrix.neg_apply, abs_neg] using hYZ i
  have hRhs : RowBound (1 - Y * Z) (1 + q * M) := by
    simpa only [sub_eq_add_neg] using rowBound_add rowBound_one hnegYZ
  have hMle : M ≤ 1 + q * M := by
    rw [maxAbsRowSum_le_iff]
    simpa only [← hZ] using hRhs
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hMdiv : M ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ hden).2
    nlinarith
  exact fun i => (hZM i).trans hMdiv

theorem chebZ_eq_one_sub_mul
    {N : ℕ} (hunit : IsUnit (1 + chebY N).det) :
    chebZ N = 1 - chebY N * chebZ N := by
  have hmul : (1 + chebY N) * chebZ N = 1 := by
    rw [chebZ]
    exact (1 + chebY N).mul_nonsing_inv hunit
  have hadd : chebZ N + chebY N * chebZ N = 1 := by
    simpa only [Matrix.add_mul, Matrix.one_mul] using hmul
  exact eq_sub_of_add_eq hadd

theorem rowBound_chebZ_two
    {N : ℕ} (hN : 6 ≤ N)
    (hK : RowBound (chebK N) (13 / 10))
    (hunit : IsUnit (1 + chebY N).det) :
    RowBound (chebZ N) 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hY := rowBound_chebY_of_rowBound_chebK hNpos hK
  have hq : (13 : ℝ) / (5 * N) < 1 := by
    have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN
    have hden : (0 : ℝ) < 5 * N := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  have hZ := rowBound_of_eq_one_sub_mul
    (chebY N) (chebZ N) hY hq (chebZ_eq_one_sub_mul hunit)
  intro i
  refine (hZ i).trans ?_
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : 0 < 1 - (13 : ℝ) / (5 * N) := sub_pos.mpr hq
  rw [div_le_iff₀ hden]
  field_simp
  nlinarith

theorem rowBound_chebInverseRemainder
    {N : ℕ} (hN : 6 ≤ N)
    (hK : RowBound (chebK N) (13 / 10))
    (hunit : IsUnit (1 + chebY N).det) :
    RowBound (chebInverseRemainder N) (676 / (25 * (N : ℝ) ^ 3)) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hY := rowBound_chebY_of_rowBound_chebK hNpos hK
  have hZ := rowBound_chebZ_two hN hK hunit
  have hYY : RowBound (chebY N * chebY N)
      ((13 / (5 * N : ℝ)) * (13 / (5 * N : ℝ))) :=
    rowBound_mul hY hY (by positivity)
  have hYYZ : RowBound (chebY N * chebY N * chebZ N)
      (((13 / (5 * N : ℝ)) * (13 / (5 * N : ℝ))) * 2) :=
    rowBound_mul hYY hZ (by norm_num)
  have hscaledD :
      RowBound ((2 / (N : ℝ)) • chebDInv N) (2 / (N : ℝ)) := by
    have h := rowBound_smul (rowBound_chebDInv N) (2 / (N : ℝ))
    have hdiv : (0 : ℝ) < 2 / N := div_pos (by norm_num) hNr
    simpa only [abs_of_pos hdiv, mul_one] using h
  rw [chebInverseRemainder]
  convert rowBound_mul hYYZ hscaledD (le_of_lt (div_pos (by norm_num) hNr)) using 1
  field_simp
  ring

                                                                        
                                          
theorem abs_trace_mul_le_of_entry_le_rowBound
    {n : Type*} [Fintype n]
    (H E : Matrix n n ℝ) {h e : ℝ}
    (hH : ∀ i j, |H i j| ≤ h) (hE : RowBound E e)
    (hh : 0 ≤ h) :
    |Matrix.trace (H * E)| ≤ (Fintype.card n : ℝ) * h * e := by
  classical
  rw [Matrix.trace_mul_comm H E]
  rw [Matrix.trace]
  calc
    |∑ i, (E * H) i i| ≤ ∑ i, |(E * H) i i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : n, h * e := by
      gcongr with i
      rw [Matrix.mul_apply]
      calc
        |∑ j, E i j * H j i| ≤ ∑ j, |E i j * H j i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |E i j| * |H j i| := by simp only [abs_mul]
        _ ≤ ∑ j, |E i j| * h := by
          gcongr with j
          exact hH j i
        _ = absRowSum E i * h := by
          simp only [absRowSum, Finset.sum_mul]
        _ ≤ e * h := mul_le_mul_of_nonneg_right (hE i) hh
        _ = h * e := mul_comm _ _
    _ = (Fintype.card n : ℝ) * h * e := by
      simp [mul_assoc]

theorem abs_trace_chebH_inverseRemainder_le
    {N : ℕ} (hN : 6 ≤ N)
    (hK : RowBound (chebK N) (13 / 10))
    (hunit : IsUnit (1 + chebY N).det) :
    |Matrix.trace (chebH N * chebInverseRemainder N)| ≤
      64 / (N : ℝ) ^ 2 := by
  have hrow := rowBound_chebInverseRemainder hN hK hunit
  have htrace := abs_trace_mul_le_of_entry_le_rowBound
    (chebH N) (chebInverseRemainder N)
    (abs_chebH_entry_le_two N) hrow (by norm_num)
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [Fintype.card_fin] at htrace
  refine htrace.trans ?_
  push_cast
  field_simp
  have hNr6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

end

end Erdos1131Asymptotic.ChebyshevBound

end Assembled_Erdos1131Asymptotic_ChebyshevBound

section Assembled_Erdos1131Asymptotic_ChebyshevFirstOrder
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  



   
                                                   

                                                                             
                                                                             
                                                                             
  

open scoped BigOperators Matrix

namespace Erdos1131Asymptotic.ChebyshevFirstOrder

open ChebyshevBound

noncomputable section

private abbrev q : ℝ := 1 / 6

def sameParityOffDiag (N : ℕ) (i : Fin (N + 1)) :
    Finset (Fin (N + 1)) :=
  (sameParityIndices N i).erase i

lemma mem_sameParityOffDiag_iff
    {N : ℕ} {i j : Fin (N + 1)} :
    j ∈ sameParityOffDiag N i ↔
      SameParity i.val j.val ∧ j ≠ i := by
  simp [sameParityOffDiag, sameParityIndices, and_comm]

lemma dist_half_pos_of_mem_sameParityOffDiag
    {N : ℕ} {i j : Fin (N + 1)}
    (hj : j ∈ sameParityOffDiag N i) :
    0 < i.val.dist j.val / 2 := by
  rw [mem_sameParityOffDiag_iff] at hj
  unfold SameParity at hj
  rcases le_total i.val j.val with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]
    have hne : i.val ≠ j.val := by
      intro h
      apply hj.2
      exact Fin.ext h.symm
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
    have hne : i.val ≠ j.val := by
      intro h
      apply hj.2
      exact Fin.ext h.symm
    omega

lemma dist_half_le_add_half_of_sameParity
    {a b : ℕ} (h : SameParity a b) :
    a.dist b / 2 ≤ (a + b) / 2 := by
  unfold SameParity at h
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    omega

lemma chebMoment_nonpos {r : ℕ} (hr : 1 ≤ r) :
    chebMoment r ≤ 0 := by
  unfold chebMoment
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 1 - 4 * (r : ℝ) ^ 2 < 0 := by nlinarith
  exact div_nonpos_of_nonneg_of_nonpos (by norm_num) hden.le

lemma neg_chebMoment_le_third {r : ℕ} (hr : 1 ≤ r) :
    -chebMoment r ≤ (1 : ℝ) / 3 := by
  unfold chebMoment
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < 4 * (r : ℝ) ^ 2 - 1 := by nlinarith
  rw [show -(1 / (1 - 4 * (r : ℝ) ^ 2)) =
      1 / (4 * (r : ℝ) ^ 2 - 1) by
        rw [show 1 - 4 * (r : ℝ) ^ 2 =
          -(4 * (r : ℝ) ^ 2 - 1) by ring]
        simp only [one_div, inv_neg, neg_neg]]
  apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)).2
  nlinarith

lemma neg_chebMoment_le_fifteenth {r : ℕ} (hr : 2 ≤ r) :
    -chebMoment r ≤ (1 : ℝ) / 15 := by
  unfold chebMoment
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < 4 * (r : ℝ) ^ 2 - 1 := by nlinarith
  rw [show -(1 / (1 - 4 * (r : ℝ) ^ 2)) =
      1 / (4 * (r : ℝ) ^ 2 - 1) by
        rw [show 1 - 4 * (r : ℝ) ^ 2 =
          -(4 * (r : ℝ) ^ 2 - 1) by ring]
        simp only [one_div, inv_neg, neg_neg]]
  apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 15)).2
  nlinarith

lemma neg_chebMoment_le_thirtyFive {r : ℕ} (hr : 3 ≤ r) :
    -chebMoment r ≤ (1 : ℝ) / 35 := by
  unfold chebMoment
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < 4 * (r : ℝ) ^ 2 - 1 := by nlinarith
  rw [show -(1 / (1 - 4 * (r : ℝ) ^ 2)) =
      1 / (4 * (r : ℝ) ^ 2 - 1) by
        rw [show 1 - 4 * (r : ℝ) ^ 2 =
          -(4 * (r : ℝ) ^ 2 - 1) by ring]
        simp only [one_div, inv_neg, neg_neg]]
  apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 35)).2
  nlinarith

lemma chebH_offDiag_nonpos
    {N : ℕ} {i j : Fin (N + 1)}
    (hj : j ∈ sameParityOffDiag N i) :
    chebH N i j ≤ 0 := by
  rw [chebH, if_pos (mem_sameParityOffDiag_iff.mp hj).1]
  apply add_nonpos
  · apply chebMoment_nonpos
    have hr := dist_half_pos_of_mem_sameParityOffDiag hj
    have hs := dist_half_le_add_half_of_sameParity
      (mem_sameParityOffDiag_iff.mp hj).1
    omega
  · exact chebMoment_nonpos
      (dist_half_pos_of_mem_sameParityOffDiag hj)

lemma neg_chebH_offDiag_le_twoThirds
    {N : ℕ} {i j : Fin (N + 1)}
    (hj : j ∈ sameParityOffDiag N i) :
    -chebH N i j ≤ (2 : ℝ) / 3 := by
  rw [chebH, if_pos (mem_sameParityOffDiag_iff.mp hj).1]
  have hr := dist_half_pos_of_mem_sameParityOffDiag hj
  have hsle := dist_half_le_add_half_of_sameParity
    (mem_sameParityOffDiag_iff.mp hj).1
  have hs : 1 ≤ (i.val + j.val) / 2 := by omega
  linarith [neg_chebMoment_le_third hs,
    neg_chebMoment_le_third (show 1 ≤ i.val.dist j.val / 2 by omega)]

                                                                     
                                                 
lemma sum_neg_chebMoment_mul_pow_le
    {α : Type*}
    (s : Finset α) (e : α → ℕ)
    (hinj : Set.InjOn e s)
    (hpos : ∀ x ∈ s, 1 ≤ e x) :
    (∑ x ∈ s, (-chebMoment (e x)) * q ^ (e x)) ≤
      (13 : ℝ) / 225 := by
  classical
  have hcard :
      (s.filter fun x ↦ e x = 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hone :
      (∑ x ∈ s.filter (fun x ↦ e x = 1),
          (-chebMoment (e x)) * q ^ (e x)) ≤
        (1 : ℝ) / 18 := by
    calc
      (∑ x ∈ s.filter (fun x ↦ e x = 1),
          (-chebMoment (e x)) * q ^ (e x)) =
          ∑ _x ∈ s.filter (fun x ↦ e x = 1), (1 : ℝ) / 18 := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [Finset.mem_filter] at hx
            rw [hx.2]
            norm_num [chebMoment]
      _ = ((s.filter fun x ↦ e x = 1).card : ℝ) * (1 / 18) := by
        simp
      _ ≤ 1 / 18 := by
        have hcard_real :
            ((s.filter fun x ↦ e x = 1).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        nlinarith
  let t := s.filter fun x ↦ e x ≠ 1
  have ht_two : ∀ x ∈ t, 2 ≤ e x := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx)
    exact (show 1 ≤ e x from hpos x hx'.1).lt_of_ne hx'.2.symm
  have htinj : Set.InjOn (fun x ↦ e x - 2) t := by
    intro a ha b hb hab
    apply hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    have ha2 := ht_two a ha
    have hb2 := ht_two b hb
    change e a - 2 = e b - 2 at hab
    calc
      e a = e a - 2 + 2 := (Nat.sub_add_cancel ha2).symm
      _ = e b - 2 + 2 := by rw [hab]
      _ = e b := Nat.sub_add_cancel hb2
  have htailPow :
      (∑ x ∈ t, q ^ (e x)) ≤ (1 : ℝ) / 30 := by
    have hgeom :=
      sum_one_sixth_pow_le t (fun x ↦ e x - 2) htinj
    calc
      (∑ x ∈ t, q ^ (e x)) =
          q ^ 2 * ∑ x ∈ t, q ^ (e x - 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            rw [← pow_add]
            congr 2
            exact (Nat.add_sub_of_le (ht_two x hx)).symm
      _ ≤ q ^ 2 * (6 / 5) := by
        gcongr
      _ = (1 : ℝ) / 30 := by norm_num
  have htail :
      (∑ x ∈ t, (-chebMoment (e x)) * q ^ (e x)) ≤
        (1 : ℝ) / 450 := by
    calc
      (∑ x ∈ t, (-chebMoment (e x)) * q ^ (e x)) ≤
          ∑ x ∈ t, ((1 : ℝ) / 15) * q ^ (e x) := by
            gcongr with x hx
            exact neg_chebMoment_le_fifteenth (ht_two x hx)
      _ = (1 / 15) * ∑ x ∈ t, q ^ (e x) := by
        rw [Finset.mul_sum]
      _ ≤ (1 / 15) * (1 / 30) := by
        gcongr
      _ = (1 : ℝ) / 450 := by norm_num
  rw [← Finset.sum_filter_add_sum_filter_not
    s (fun x ↦ e x = 1)
    (fun x ↦ (-chebMoment (e x)) * q ^ (e x))]
  change
    (∑ x ∈ s.filter (fun x ↦ e x = 1),
        (-chebMoment (e x)) * q ^ (e x)) +
      ∑ x ∈ t, (-chebMoment (e x)) * q ^ (e x) ≤ _
  linarith

lemma sum_dist_pow_offDiag_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityOffDiag N i,
      q ^ (i.val.dist j.val / 2)) ≤ (2 : ℝ) / 5 := by
  have hi : i ∈ sameParityIndices N i := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hsplit := Finset.sum_erase_add
    (sameParityIndices N i)
    (fun j ↦ q ^ (i.val.dist j.val / 2)) hi
  have hfull := sum_dist_div_two_le i
  have hsplit' :
      (∑ j ∈ sameParityOffDiag N i,
        q ^ (i.val.dist j.val / 2)) + 1 =
        ∑ j ∈ sameParityIndices N i,
          q ^ (i.val.dist j.val / 2) := by
    simpa [sameParityOffDiag] using hsplit
  linarith

                                                                       
                                                   
lemma sum_distance_moment_offDiag_le
    {N : ℕ} (i : Fin (N + 1)) :
    (∑ j ∈ sameParityOffDiag N i,
      (-chebMoment (i.val.dist j.val / 2)) *
        q ^ (i.val.dist j.val / 2)) ≤
      (26 : ℝ) / 225 := by
  let left :=
    (sameParityOffDiag N i).filter fun j ↦ j.val ≤ i.val
  let right :=
    (sameParityOffDiag N i).filter fun j ↦ ¬j.val ≤ i.val
  have hleft_inj :
      Set.InjOn (fun j : Fin (N + 1) ↦ i.val.dist j.val / 2) left := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [left, Finset.mem_filter] at ha hb
    apply Fin.ext
    change i.val.dist a.val / 2 = i.val.dist b.val / 2 at hab
    rw [Nat.dist_comm i.val a.val, Nat.dist_eq_sub_of_le ha.2,
      Nat.dist_comm i.val b.val, Nat.dist_eq_sub_of_le hb.2] at hab
    have hpa := (mem_sameParityOffDiag_iff.mp ha.1).1
    have hpb := (mem_sameParityOffDiag_iff.mp hb.1).1
    unfold SameParity at hpa hpb
    omega
  have hright_inj :
      Set.InjOn (fun j : Fin (N + 1) ↦ i.val.dist j.val / 2) right := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [right, Finset.mem_filter] at ha hb
    apply Fin.ext
    have hia : i.val ≤ a.val := Nat.le_of_not_ge ha.2
    have hib : i.val ≤ b.val := Nat.le_of_not_ge hb.2
    change i.val.dist a.val / 2 = i.val.dist b.val / 2 at hab
    rw [Nat.dist_eq_sub_of_le hia, Nat.dist_eq_sub_of_le hib] at hab
    have hpa := (mem_sameParityOffDiag_iff.mp ha.1).1
    have hpb := (mem_sameParityOffDiag_iff.mp hb.1).1
    unfold SameParity at hpa hpb
    omega
  have hleft :=
    sum_neg_chebMoment_mul_pow_le left
      (fun j ↦ i.val.dist j.val / 2) hleft_inj
      (fun j hj ↦ dist_half_pos_of_mem_sameParityOffDiag
        (Finset.mem_filter.mp hj).1)
  have hright :=
    sum_neg_chebMoment_mul_pow_le right
      (fun j ↦ i.val.dist j.val / 2) hright_inj
      (fun j hj ↦ dist_half_pos_of_mem_sameParityOffDiag
        (Finset.mem_filter.mp hj).1)
  rw [← Finset.sum_filter_add_sum_filter_not
    (sameParityOffDiag N i) (fun j ↦ j.val ≤ i.val)
    (fun j ↦ (-chebMoment (i.val.dist j.val / 2)) *
      q ^ (i.val.dist j.val / 2))]
  change
    (∑ j ∈ left,
      (-chebMoment (i.val.dist j.val / 2)) *
        q ^ (i.val.dist j.val / 2)) +
      ∑ j ∈ right,
        (-chebMoment (i.val.dist j.val / 2)) *
          q ^ (i.val.dist j.val / 2) ≤ _
  linarith

lemma sum_halfIndex_pow_le (N : ℕ) :
    (∑ i : Fin (N + 1), q ^ (i.val / 2)) ≤ (12 : ℝ) / 5 := by
  let evens :=
    (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ Even i.val
  let odds :=
    (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ ¬Even i.val
  have heven_inj :
      Set.InjOn (fun i : Fin (N + 1) ↦ i.val / 2) evens := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply Fin.ext
    simp only [Nat.even_iff] at ha hb
    change a.val / 2 = b.val / 2 at hab
    omega
  have hodd_inj :
      Set.InjOn (fun i : Fin (N + 1) ↦ i.val / 2) odds := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply Fin.ext
    have ha' : a.val % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ha)
    have hb' : b.val % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hb)
    change a.val / 2 = b.val / 2 at hab
    omega
  have heven := sum_one_sixth_pow_le evens
    (fun i : Fin (N + 1) ↦ i.val / 2) heven_inj
  have hodd := sum_one_sixth_pow_le odds
    (fun i : Fin (N + 1) ↦ i.val / 2) hodd_inj
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (N + 1))) (fun i ↦ Even i.val)
    (fun i ↦ q ^ (i.val / 2))]
  change
    (∑ i ∈ evens, q ^ (i.val / 2)) +
      ∑ i ∈ odds, q ^ (i.val / 2) ≤ _
  linarith

                                                                    
lemma sum_hankel_pow_offDiag_le (N : ℕ) :
    (∑ i : Fin (N + 1), ∑ j ∈ sameParityOffDiag N i,
      q ^ ((i.val + j.val) / 2)) ≤ (144 : ℝ) / 25 := by
  have hhalf := sum_halfIndex_pow_le N
  have hhalf_nonneg :
      0 ≤ ∑ i : Fin (N + 1), q ^ (i.val / 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    (∑ i : Fin (N + 1), ∑ j ∈ sameParityOffDiag N i,
        q ^ ((i.val + j.val) / 2)) ≤
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          q ^ (i.val / 2) * q ^ (j.val / 2) := by
      gcongr with i
      calc
        (∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2)) ≤
            ∑ j ∈ sameParityOffDiag N i,
              q ^ (i.val / 2) * q ^ (j.val / 2) := by
          gcongr with j hj
          rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ ∑ j : Fin (N + 1),
              q ^ (i.val / 2) * q ^ (j.val / 2) := by
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
    _ = (∑ i : Fin (N + 1), q ^ (i.val / 2)) *
          ∑ j : Fin (N + 1), q ^ (j.val / 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ (144 : ℝ) / 25 := by nlinarith

lemma chebDInvEntry_nonneg (N i : ℕ) :
    0 ≤ chebDInvEntry N i := by
  unfold chebDInvEntry
  split_ifs <;> norm_num

lemma chebDInvEntry_le_one (N i : ℕ) :
    chebDInvEntry N i ≤ 1 := by
  unfold chebDInvEntry
  split_ifs <;> norm_num

lemma chebK_symmetric (N : ℕ) (i j : Fin (N + 1)) :
    chebK N i j = chebK N j i := by
  unfold chebK
  by_cases h : SameParity i.val j.val
  · rw [if_pos h, if_pos (show SameParity j.val i.val from h.symm),
      Nat.add_comm, Nat.dist_comm]
  · rw [if_neg h, if_neg (show ¬SameParity j.val i.val by
      exact fun h' ↦ h h'.symm)]

def traceTerm (N : ℕ) (i j : Fin (N + 1)) : ℝ :=
  chebH N i j * chebDInvEntry N j.val *
    chebK N j i * chebDInvEntry N i.val

lemma traceTerm_offDiag_ge_unweighted
    {N : ℕ} {i j : Fin (N + 1)}
    (hj : j ∈ sameParityOffDiag N i) :
    chebH N i j * chebK N i j ≤ traceTerm N i j := by
  have hH := chebH_offDiag_nonpos hj
  have hK := chebK_nonneg N i j
  have hdj0 := chebDInvEntry_nonneg N j.val
  have hdi0 := chebDInvEntry_nonneg N i.val
  have hdj1 := chebDInvEntry_le_one N j.val
  have hdi1 := chebDInvEntry_le_one N i.val
  have hw0 :
      0 ≤ chebDInvEntry N j.val * chebDInvEntry N i.val :=
    mul_nonneg hdj0 hdi0
  have hw1 :
      chebDInvEntry N j.val * chebDInvEntry N i.val ≤ 1 := by
    calc
      chebDInvEntry N j.val * chebDInvEntry N i.val ≤
          1 * chebDInvEntry N i.val :=
        mul_le_mul_of_nonneg_right hdj1 hdi0
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hdi1 (by norm_num)
      _ = 1 := one_mul 1
  have hHK : chebH N i j * chebK N i j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hH hK
  rw [traceTerm, chebK_symmetric N j i]
  calc
    chebH N i j * chebK N i j =
        (chebH N i j * chebK N i j) * 1 := by ring
    _ ≤ (chebH N i j * chebK N i j) *
          (chebDInvEntry N j.val * chebDInvEntry N i.val) :=
      mul_le_mul_of_nonpos_left hw1 hHK
    _ = chebH N i j * chebDInvEntry N j.val *
          chebK N i j * chebDInvEntry N i.val := by ring

lemma neg_chebH_mul_chebK_tail_row_le
    {N : ℕ} (i : Fin (N + 1)) (hi : 6 ≤ i.val) :
    (∑ j ∈ sameParityOffDiag N i,
      -(chebH N i j * chebK N i j)) ≤
      (1 : ℝ) / 15 +
        (1 / 3) *
          ∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2) := by
  have hdist := sum_distance_moment_offDiag_le i
  have hqdist := sum_dist_pow_offDiag_le i
  calc
    (∑ j ∈ sameParityOffDiag N i,
      -(chebH N i j * chebK N i j)) ≤
        ∑ j ∈ sameParityOffDiag N i,
          (1 / 2 : ℝ) *
            ((-chebMoment (i.val.dist j.val / 2)) *
                q ^ (i.val.dist j.val / 2) +
              (1 / 35) * q ^ (i.val.dist j.val / 2) +
              (2 / 3) * q ^ ((i.val + j.val) / 2)) := by
      gcongr with j hj
      have hp := (mem_sameParityOffDiag_iff.mp hj).1
      have hr := dist_half_pos_of_mem_sameParityOffDiag hj
      have hrs := dist_half_le_add_half_of_sameParity hp
      have hs : 3 ≤ (i.val + j.val) / 2 := by
        have : 3 ≤ i.val / 2 := by omega
        omega
      have has := neg_chebMoment_le_thirtyFive hs
      have har := neg_chebMoment_le_third (show 1 ≤ i.val.dist j.val / 2 by omega)
      have hqs : 0 ≤ q ^ ((i.val + j.val) / 2) := by positivity
      have hqr : 0 ≤ q ^ (i.val.dist j.val / 2) := by positivity
      rw [chebH, if_pos hp, chebK, if_pos hp]
      have h₁ :
          (-chebMoment ((i.val + j.val) / 2)) *
              q ^ (i.val.dist j.val / 2) ≤
            (1 / 35) * q ^ (i.val.dist j.val / 2) :=
        mul_le_mul_of_nonneg_right has hqr
      have h₂ :
          ((-chebMoment (i.val.dist j.val / 2)) +
              (-chebMoment ((i.val + j.val) / 2))) *
              q ^ ((i.val + j.val) / 2) ≤
            (2 / 3) * q ^ ((i.val + j.val) / 2) := by
        apply mul_le_mul_of_nonneg_right _ hqs
        linarith
      norm_num only [q]
      nlinarith
    _ = (1 / 2 : ℝ) *
          ((∑ j ∈ sameParityOffDiag N i,
              (-chebMoment (i.val.dist j.val / 2)) *
                q ^ (i.val.dist j.val / 2)) +
            (1 / 35) *
              ∑ j ∈ sameParityOffDiag N i,
                q ^ (i.val.dist j.val / 2) +
            (2 / 3) *
              ∑ j ∈ sameParityOffDiag N i,
                q ^ ((i.val + j.val) / 2)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) *
          ((26 / 225 : ℝ) + (1 / 35) * (2 / 5) +
            (2 / 3) *
              ∑ j ∈ sameParityOffDiag N i,
                q ^ ((i.val + j.val) / 2)) := by
      gcongr
    _ ≤ (1 : ℝ) / 15 +
        (1 / 3) *
          ∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2) := by
      have hq :
          0 ≤ ∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith

lemma offDiagRow_ge_of_six_le
    {N : ℕ} (i : Fin (N + 1)) (hi : 6 ≤ i.val) :
    (∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
      -(1 : ℝ) / 15 -
        (1 / 3) *
          ∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2) := by
  have hterm :
      ∑ j ∈ sameParityOffDiag N i,
          chebH N i j * chebK N i j ≤
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j := by
    gcongr with j hj
    exact traceTerm_offDiag_ge_unweighted hj
  have hneg := neg_chebH_mul_chebK_tail_row_le i hi
  have hneg' :
      -(∑ j ∈ sameParityOffDiag N i,
          chebH N i j * chebK N i j) ≤
        (1 : ℝ) / 15 +
          (1 / 3) *
            ∑ j ∈ sameParityOffDiag N i,
              q ^ ((i.val + j.val) / 2) := by
    simpa only [Finset.sum_neg_distrib] using hneg
  linarith

lemma offDiagRow_ge_of_lt_six
    {N : ℕ} (i : Fin (N + 1)) (_hi : i.val < 6) :
    (∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
      -(13 : ℝ) / 15 := by
  have hKsum :
      (∑ j ∈ sameParityOffDiag N i, chebK N i j) ≤
        (13 : ℝ) / 10 := by
    calc
      (∑ j ∈ sameParityOffDiag N i, chebK N i j) ≤
          ∑ j : Fin (N + 1), chebK N i j :=
        Finset.sum_le_univ_sum_of_nonneg (chebK_nonneg N i)
      _ = absRowSum (chebK N) i := by
        rw [absRowSum]
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_of_nonneg (chebK_nonneg N i j)]
      _ ≤ (13 : ℝ) / 10 := rowBound_chebK N i
  calc
    (∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
        ∑ j ∈ sameParityOffDiag N i,
          (-(2 : ℝ) / 3) * chebK N i j := by
      gcongr with j hj
      calc
        (-(2 : ℝ) / 3) * chebK N i j ≤
            chebH N i j * chebK N i j := by
          apply mul_le_mul_of_nonneg_right _ (chebK_nonneg N i j)
          linarith [neg_chebH_offDiag_le_twoThirds hj]
        _ ≤ traceTerm N i j := traceTerm_offDiag_ge_unweighted hj
    _ = (-(2 : ℝ) / 3) *
          ∑ j ∈ sameParityOffDiag N i, chebK N i j := by
      rw [Finset.mul_sum]
    _ ≥ -(13 : ℝ) / 15 := by nlinarith

lemma total_offDiag_ge (N : ℕ) :
    (∑ i : Fin (N + 1),
      ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
      -((N + 1 : ℕ) : ℝ) / 15 - 26 / 5 - 48 / 25 := by
  let early :=
    (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ i.val < 6
  let late :=
    (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ ¬i.val < 6
  have hearly_card : early.card ≤ 6 := by
    have hcard := Finset.card_le_card_of_injOn
      (s := early) (t := Finset.range 6) (fun i : Fin (N + 1) ↦ i.val)
      (by
        intro i hi
        simp only [early, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi)
      (by
        intro a _ b _ hab
        exact Fin.ext hab)
    simpa using hcard
  have hearly :
      (∑ i ∈ early,
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
        -(26 : ℝ) / 5 := by
    calc
      (∑ i ∈ early,
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
          ∑ _i ∈ early, (-(13 : ℝ) / 15) := by
        gcongr with i hi
        exact offDiagRow_ge_of_lt_six i
          (Finset.mem_filter.mp hi).2
      _ = (early.card : ℝ) * (-(13 : ℝ) / 15) := by simp
      _ ≥ -(26 : ℝ) / 5 := by
        have hc : (early.card : ℝ) ≤ 6 := by exact_mod_cast hearly_card
        nlinarith
  have hlate_card : late.card ≤ N + 1 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hlate_q :
      (∑ i ∈ late, ∑ j ∈ sameParityOffDiag N i,
        q ^ ((i.val + j.val) / 2)) ≤ (144 : ℝ) / 25 := by
    calc
      (∑ i ∈ late, ∑ j ∈ sameParityOffDiag N i,
        q ^ ((i.val + j.val) / 2)) ≤
          ∑ i : Fin (N + 1), ∑ j ∈ sameParityOffDiag N i,
            q ^ ((i.val + j.val) / 2) :=
        Finset.sum_le_univ_sum_of_nonneg
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ ≤ (144 : ℝ) / 25 := sum_hankel_pow_offDiag_le N
  have hlate :
      (∑ i ∈ late,
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
        -((N + 1 : ℕ) : ℝ) / 15 - 48 / 25 := by
    calc
      (∑ i ∈ late,
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥
          ∑ i ∈ late,
            (-(1 : ℝ) / 15 -
              (1 / 3) *
                ∑ j ∈ sameParityOffDiag N i,
                  q ^ ((i.val + j.val) / 2)) := by
        gcongr with i hi
        apply offDiagRow_ge_of_six_le
        have := (Finset.mem_filter.mp hi).2
        omega
      _ = (late.card : ℝ) * (-(1 : ℝ) / 15) -
          (1 / 3) *
            ∑ i ∈ late, ∑ j ∈ sameParityOffDiag N i,
              q ^ ((i.val + j.val) / 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      _ ≥ -((N + 1 : ℕ) : ℝ) / 15 - 48 / 25 := by
        have hc : (late.card : ℝ) ≤ (N + 1 : ℕ) := by
          exact_mod_cast hlate_card
        nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (N + 1))) (fun i ↦ i.val < 6)
    (fun i ↦ ∑ j ∈ sameParityOffDiag N i, traceTerm N i j)]
  change
    (∑ i ∈ early,
      ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) +
      (∑ i ∈ late,
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j) ≥ _
  linarith

def interiorIndices (N : ℕ) : Finset (Fin (N + 1)) :=
  ((Finset.univ : Finset (Fin (N + 1))).erase 0).erase (Fin.last N)

lemma interiorIndices_card
    {N : ℕ} (hN : 0 < N) :
    (interiorIndices N).card = N - 1 := by
  have hlast :
      Fin.last N ∈
        (Finset.univ : Finset (Fin (N + 1))).erase 0 := by
    simp [Fin.last, hN.ne']
  rw [interiorIndices, Finset.card_erase_of_mem hlast,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (N + 1)))]
  simp

lemma mem_interiorIndices
    {N : ℕ} {i : Fin (N + 1)}
    (hi : i ∈ interiorIndices N) :
    0 < i.val ∧ i.val < N := by
  simp only [interiorIndices, Finset.mem_erase, Finset.mem_univ,
    and_true] at hi
  have hi0 : i.val ≠ 0 := by
    intro h
    apply hi.2
    exact Fin.ext h
  have hiN : i.val ≠ N := by
    intro h
    apply hi.1
    exact Fin.ext h
  omega

lemma sum_chebMoment_interior_ge
    {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ interiorIndices N, chebMoment i.val) ≥
      -(1 : ℝ) / 2 := by
  have hlast :
      Fin.last N ∈
        (Finset.univ : Finset (Fin (N + 1))).erase 0 := by
    simp [Fin.last, hN.ne']
  have hzero := Finset.sum_erase_add
    (Finset.univ : Finset (Fin (N + 1)))
    (fun i ↦ chebMoment i.val)
    (Finset.mem_univ (0 : Fin (N + 1)))
  have hlastSum := Finset.sum_erase_add
    ((Finset.univ : Finset (Fin (N + 1))).erase 0)
    (fun i ↦ chebMoment i.val) hlast
  have hfull := sum_chebMoment_fin N
  have hsum :
      (∑ i ∈ interiorIndices N, chebMoment i.val) =
        -(N : ℝ) / (2 * N + 1) - chebMoment N := by
    change
      (∑ i ∈
        ((Finset.univ : Finset (Fin (N + 1))).erase 0).erase
          (Fin.last N), chebMoment i.val) =
        -(N : ℝ) / (2 * N + 1) - chebMoment N
    simp only [Fin.val_zero, Fin.val_last] at hzero hlastSum
    rw [chebMoment_zero] at hzero
    have hzero' :
        (∑ x ∈ (Finset.univ : Finset (Fin (N + 1))).erase 0,
          chebMoment x.val) =
          (∑ x : Fin (N + 1), chebMoment x.val) - 1 :=
      eq_sub_of_add_eq hzero
    have hlast' :
        (∑ x ∈
          ((Finset.univ : Finset (Fin (N + 1))).erase 0).erase
            (Fin.last N), chebMoment x.val) =
          (∑ x ∈ (Finset.univ : Finset (Fin (N + 1))).erase 0,
            chebMoment x.val) - chebMoment N :=
      eq_sub_of_add_eq hlastSum
    rw [hlast', hzero', hfull]
    ring
  rw [hsum]
  have hmN : chebMoment N ≤ 0 := chebMoment_nonpos hN
  have hden : (0 : ℝ) < 2 * N + 1 := by positivity
  have hfrac : (N : ℝ) / (2 * N + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hnegfrac :
      -(1 : ℝ) / 2 ≤ -(N : ℝ) / (2 * N + 1) := by
    simpa only [neg_div] using neg_le_neg hfrac
  linarith

lemma chebK_diag (N : ℕ) (i : Fin (N + 1)) :
    chebK N i i = (q ^ i.val + 1) / 2 := by
  rw [chebK, if_pos (show SameParity i.val i.val from rfl),
    Nat.dist_self, Nat.zero_div]
  have hii : (i.val + i.val) / 2 = i.val := by omega
  rw [hii, pow_zero]

lemma traceTerm_diag_nonneg (N : ℕ) (i : Fin (N + 1)) :
    0 ≤ traceTerm N i i := by
  have hH : 0 ≤ chebH N i i := by
    rw [chebH_diag]
    by_cases hi : i.val = 0
    · rw [hi, chebMoment_zero]
      norm_num
    · have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
      linarith [neg_chebMoment_le_third hi1]
  have hK := chebK_nonneg N i i
  have hd := chebDInvEntry_nonneg N i.val
  rw [traceTerm]
  positivity

lemma traceTerm_diag_ge
    {N : ℕ} {i : Fin (N + 1)}
    (hi : i ∈ interiorIndices N) :
    traceTerm N i i ≥ (1 + chebMoment i.val) / 2 := by
  have hi' := mem_interiorIndices hi
  have hi0 : i.val ≠ 0 := Nat.ne_of_gt hi'.1
  have hiN : i.val ≠ N := ne_of_lt hi'.2
  have hd : chebDInvEntry N i.val = 1 := by
    simp [chebDInvEntry, hi0, hiN]
  have hH : 0 ≤ 1 + chebMoment i.val := by
    linarith [neg_chebMoment_le_third hi'.1]
  have hK : (1 : ℝ) / 2 ≤ chebK N i i := by
    rw [chebK_diag]
    have : 0 ≤ q ^ i.val := by positivity
    linarith
  rw [traceTerm, hd, chebH_diag]
  simp only [mul_one]
  have hmul := mul_le_mul_of_nonneg_left hK hH
  nlinarith

lemma total_diag_ge
    {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin (N + 1), traceTerm N i i) ≥
      (N : ℝ) / 2 - 3 / 4 := by
  have hcard := interiorIndices_card hN
  have hmom := sum_chebMoment_interior_ge hN
  calc
    (∑ i : Fin (N + 1), traceTerm N i i) ≥
        ∑ i ∈ interiorIndices N, traceTerm N i i :=
      Finset.sum_le_univ_sum_of_nonneg (traceTerm_diag_nonneg N)
    _ ≥ ∑ i ∈ interiorIndices N,
        (1 + chebMoment i.val) / 2 := by
      gcongr with i hi
      exact traceTerm_diag_ge hi
    _ = ((interiorIndices N).card : ℝ) / 2 +
          (∑ i ∈ interiorIndices N, chebMoment i.val) / 2 := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_div,
        Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≥ (N : ℝ) / 2 - 3 / 4 := by
      have hc : ((interiorIndices N).card : ℝ) = (N - 1 : ℕ) := by
        exact_mod_cast hcard
      rw [hc]
      have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN]
        norm_num
      rw [hNcast]
      linarith

lemma chebDInv_mul_chebK_apply
    (N : ℕ) (j i : Fin (N + 1)) :
    (chebDInv N * chebK N) j i =
      chebDInvEntry N j.val * chebK N j i := by
  classical
  rw [chebDInv, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

lemma chebDInv_mul_chebK_mul_chebDInv_apply
    (N : ℕ) (j i : Fin (N + 1)) :
    (chebDInv N * chebK N * chebDInv N) j i =
      chebDInvEntry N j.val * chebK N j i *
        chebDInvEntry N i.val := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [chebDInv_mul_chebK_apply]
    simp [chebDInv]
  · intro b _ hb
    simp [chebDInv, hb]
  · simp

lemma trace_eq_sum_traceTerm (N : ℕ) :
    Matrix.trace
      (chebH N * (chebDInv N * chebK N * chebDInv N)) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), traceTerm N i j := by
  classical
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change
    (chebH N * (chebDInv N * chebK N * chebDInv N)) i i =
      ∑ j : Fin (N + 1), traceTerm N i j
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [traceTerm, chebDInv_mul_chebK_mul_chebDInv_apply]
  ring

lemma traceTerm_zero_of_not_sameParity
    {N : ℕ} {i j : Fin (N + 1)}
    (h : ¬SameParity i.val j.val) :
    traceTerm N i j = 0 := by
  rw [traceTerm, chebH, if_neg h]
  ring

lemma sum_traceTerm_row_eq_diag_add_offDiag
    (N : ℕ) (i : Fin (N + 1)) :
    (∑ j : Fin (N + 1), traceTerm N i j) =
      traceTerm N i i +
        ∑ j ∈ sameParityOffDiag N i, traceTerm N i j := by
  have hi : i ∈ sameParityIndices N i := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hrestrict :
      (∑ j ∈ sameParityIndices N i, traceTerm N i j) =
        ∑ j : Fin (N + 1), traceTerm N i j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    apply traceTerm_zero_of_not_sameParity
    simpa [sameParityIndices] using hj
  have herase := Finset.sum_erase_add
    (sameParityIndices N i) (fun j ↦ traceTerm N i j) hi
  change
    (∑ j ∈ sameParityOffDiag N i, traceTerm N i j) +
      traceTerm N i i =
        ∑ j ∈ sameParityIndices N i, traceTerm N i j at herase
  rw [← hrestrict] at *
  linarith

lemma trace_eq_diag_add_offDiag (N : ℕ) :
    Matrix.trace
      (chebH N * (chebDInv N * chebK N * chebDInv N)) =
        (∑ i : Fin (N + 1), traceTerm N i i) +
          ∑ i : Fin (N + 1),
            ∑ j ∈ sameParityOffDiag N i, traceTerm N i j := by
  rw [trace_eq_sum_traceTerm]
  simp_rw [sum_traceTerm_row_eq_diag_add_offDiag]
  exact Finset.sum_add_distrib

                                                                             
theorem trace_firstOrder_lower_bound
    {N : ℕ} (hN : 6 ≤ N) :
    (13 : ℝ) * (N : ℝ) / 30 - 13 ≤
      Matrix.trace
        (chebH N * (chebDInv N * chebK N * chebDInv N)) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hdiag := total_diag_ge hNpos
  have hoff := total_offDiag_ge N
  rw [trace_eq_diag_add_offDiag]
  push_cast at hoff
  linarith

end

end Erdos1131Asymptotic.ChebyshevFirstOrder

end Assembled_Erdos1131Asymptotic_ChebyshevFirstOrder

section Assembled_Erdos1131Asymptotic_ChebyshevFamily
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  






   
                                         

                                                                         

                   

                                                                      
                                                                      
                                      
  

open scoped BigOperators Interval
open Set

namespace Erdos1131Asymptotic

open Polynomial Polynomial.Chebyshev Real

noncomputable def chebQ (n : ℕ) : ℝ[X] :=
  T ℝ (n : ℤ) -
    Polynomial.C ((1 : ℝ) / 6) * T ℝ ((n - 2 : ℕ) : ℤ)

theorem chebQ_eval (n : ℕ) (x : ℝ) :
    (chebQ n).eval x =
      (T ℝ (n : ℤ)).eval x -
        (1 : ℝ) / 6 * (T ℝ ((n - 2 : ℕ) : ℤ)).eval x := by
  simp [chebQ]

theorem degree_chebQ {n : ℕ} (hn : 2 ≤ n) : (chebQ n).degree = n := by
  rw [chebQ, degree_sub_eq_left_of_degree_lt]
  · exact degree_T ℝ n
  · calc
      (Polynomial.C ((1 : ℝ) / 6) * T ℝ ((n - 2 : ℕ) : ℤ)).degree
          = (T ℝ ((n - 2 : ℕ) : ℤ)).degree := by
              rw [degree_C_mul (by norm_num)]
      _ = (n - 2 : ℕ) := by
        simp only [degree_T, Int.natAbs_natCast]
      _ < (n : WithBot ℕ) := by
        exact_mod_cast Nat.sub_lt (by omega) (by omega)
      _ = (T ℝ n).degree := (degree_T ℝ n).symm

theorem chebQ_ne_zero {n : ℕ} (hn : 2 ≤ n) : chebQ n ≠ 0 := by
  rw [← degree_ne_bot, degree_chebQ hn]
  exact WithBot.coe_ne_bot

private theorem grid_angle_sub {n k : ℕ} (hn : 2 ≤ n) :
    ((n - 2 : ℕ) : ℝ) * ((k : ℝ) * π / n) =
      (k : ℝ) * π - 2 * ((k : ℝ) * π / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast [Nat.cast_sub hn]
  field_simp

theorem chebQ_eval_grid {n k : ℕ} (hn : 2 ≤ n) :
    (chebQ n).eval (cos ((k : ℝ) * π / n)) =
      (-1 : ℝ) ^ k *
        (1 - (1 : ℝ) / 6 * cos (2 * ((k : ℝ) * π / n))) := by
  rw [chebQ_eval, T_real_cos, T_real_cos]
  norm_num only [Int.cast_natCast]
  rw [show (n : ℝ) * ((k : ℝ) * π / n) = (k : ℝ) * π by
    field_simp]
  rw [grid_angle_sub hn, cos_nat_mul_pi, cos_nat_mul_pi_sub]
  ring

theorem chebQ_grid_factor_pos {n k : ℕ} :
    0 < 1 - (1 : ℝ) / 6 * cos (2 * ((k : ℝ) * π / n)) := by
  have hcos := neg_one_le_cos (2 * ((k : ℝ) * π / n))
  have hcos' := cos_le_one (2 * ((k : ℝ) * π / n))
  nlinarith

theorem chebQ_eval_grid_ne_zero {n k : ℕ} (hn : 2 ≤ n) :
    (chebQ n).eval (cos ((k : ℝ) * π / n)) ≠ 0 := by
  rw [chebQ_eval_grid hn]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (ne_of_gt chebQ_grid_factor_pos)

theorem chebQ_eval_grid_mul_next_neg {n k : ℕ} (hn : 2 ≤ n) :
    (chebQ n).eval (cos (((k + 1 : ℕ) : ℝ) * π / n)) *
        (chebQ n).eval (cos ((k : ℝ) * π / n)) < 0 := by
  rw [chebQ_eval_grid hn, chebQ_eval_grid hn, pow_succ]
  have hk := chebQ_grid_factor_pos (n := n) (k := k)
  have hk1 := chebQ_grid_factor_pos (n := n) (k := k + 1)
  have hs : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hsquare : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ k * -1 *
          (1 - 1 / 6 * cos (2 * (↑(k + 1) * π / ↑n))) *
          ((-1 : ℝ) ^ k *
            (1 - 1 / 6 * cos (2 * (↑k * π / ↑n))))
        = -(((-1 : ℝ) ^ k) ^ 2 *
            ((1 - 1 / 6 * cos (2 * (↑(k + 1) * π / ↑n))) *
              (1 - 1 / 6 * cos (2 * (↑k * π / ↑n))))) := by ring
    _ < 0 := by
      rw [hsquare]
      nlinarith [mul_pos hk1 hk]

private theorem grid_angle_mem {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    (k : ℝ) * π / n ∈ Set.Icc (0 : ℝ) π := by
  constructor
  · positivity
  · calc
      (k : ℝ) * π / n ≤ (n : ℝ) * π / n := by
        gcongr
      _ = π := by field_simp

theorem grid_cos_strictAnti {n i j : ℕ} (hn : 2 ≤ n) (hij : i < j) (hj : j ≤ n) :
    cos ((j : ℝ) * π / n) < cos ((i : ℝ) * π / n) := by
  apply cos_lt_cos_of_nonneg_of_le_pi
  · exact (grid_angle_mem hn (Nat.le_trans (Nat.le_of_lt hij) hj)).1
  · exact (grid_angle_mem hn hj).2
  · have hn0 : (0 : ℝ) < n := by positivity
    have hpi : (0 : ℝ) < π := pi_pos
    gcongr

theorem exists_chebQ_root_between {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    ∃ x : ℝ,
      x ∈ Set.Ioo
        (cos (((k.1 + 1 : ℕ) : ℝ) * π / n))
        (cos ((k.1 : ℝ) * π / n)) ∧
      (chebQ n).eval x = 0 := by
  let a := cos (((k.1 + 1 : ℕ) : ℝ) * π / n)
  let c := cos ((k.1 : ℝ) * π / n)
  have hac : a < c := by
    exact grid_cos_strictAnti hn (Nat.lt_succ_self k.1) (Nat.succ_le_of_lt k.2)
  have hsign :
      (chebQ n).eval a * (chebQ n).eval c < 0 := by
    simpa [a, c] using chebQ_eval_grid_mul_next_neg (n := n) (k := k.1) hn
  have hzero :
      (0 : ℝ) ∈ [[(chebQ n).eval a, (chebQ n).eval c]] := by
    rw [mem_uIcc]
    rcases (mul_neg_iff.mp hsign) with h | h
    · exact Or.inr ⟨h.2.le, h.1.le⟩
    · exact Or.inl ⟨h.1.le, h.2.le⟩
  have hiv :=
    intermediate_value_uIcc
      ((Polynomial.continuous (chebQ n)).continuousOn) hzero
  obtain ⟨x, hx, hqx⟩ := hiv
  refine ⟨x, ?_, hqx⟩
  rw [uIcc_of_le hac.le] at hx
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro hxa
    subst x
    exact (chebQ_eval_grid_ne_zero (n := n) (k := k.1 + 1) hn) hqx
  · intro hxc
    subst x
    exact (chebQ_eval_grid_ne_zero (n := n) (k := k.1) hn) hqx

noncomputable def chebNode {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : ℝ :=
  Classical.choose (exists_chebQ_root_between hn k)

theorem chebNode_mem_interval {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    chebNode hn k ∈ Set.Ioo
      (cos (((k.1 + 1 : ℕ) : ℝ) * π / n))
      (cos ((k.1 : ℝ) * π / n)) :=
  (Classical.choose_spec (exists_chebQ_root_between hn k)).1

theorem chebNode_isRoot {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (chebQ n).eval (chebNode hn k) = 0 :=
  (Classical.choose_spec (exists_chebQ_root_between hn k)).2

theorem chebNode_strictAnti {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i < j) :
    chebNode hn j < chebNode hn i := by
  have hi := chebNode_mem_interval hn i
  have hj := chebNode_mem_interval hn j
  have hij' : i.1 + 1 ≤ j.1 := Nat.succ_le_iff.mpr hij
  have hcos :
      cos ((j.1 : ℝ) * π / n) ≤
        cos (((i.1 + 1 : ℕ) : ℝ) * π / n) := by
    rcases hij'.eq_or_lt with h | h
    · simp [h]
    · exact (grid_cos_strictAnti hn h (Nat.le_of_lt j.2)).le
  exact (hj.2.trans_le hcos).trans hi.1

noncomputable def chebNodes (n : ℕ) (hn : 2 ≤ n) : Fin n ↪ ℝ where
  toFun := chebNode hn
  inj' := by
    intro i j h
    apply Fin.ext
    by_contra hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · have := chebNode_strictAnti hn hij
      linarith
    · have := chebNode_strictAnti hn hji
      linarith

@[simp]
theorem chebNodes_apply {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    chebNodes n hn k = chebNode hn k :=
  rfl

theorem chebNodes_admissible {n : ℕ} (hn : 2 ≤ n) :
    Admissible (chebNodes n hn) := by
  intro k
  have hk := chebNode_mem_interval hn k
  constructor
  · exact (neg_one_le_cos _).trans hk.1.le
  · exact hk.2.le.trans (cos_le_one _)

theorem chebNodes_isRoot {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (chebQ n).eval (chebNodes n hn k) = 0 :=
  chebNode_isRoot hn k

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_ChebyshevFamily

section Assembled_Erdos1131Asymptotic_ChebyshevRootSums
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  




   
                                                       

                                                                        
                                              
  

open scoped BigOperators

namespace Erdos1131Asymptotic

open Polynomial Polynomial.Chebyshev

private noncomputable def chebNodeMultiset {n : ℕ} (hn : 2 ≤ n) : Multiset ℝ :=
  Finset.univ.1.map (chebNodes n hn)

private theorem chebNodeMultiset_nodup {n : ℕ} (hn : 2 ≤ n) :
    (chebNodeMultiset hn).Nodup := by
  exact Finset.univ.2.map (chebNodes n hn).injective

private theorem chebNodeMultiset_le_roots {n : ℕ} (hn : 2 ≤ n) :
    chebNodeMultiset hn ≤ (chebQ n).roots := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ chebNodeMultiset hn
  · have hcount_left : (chebNodeMultiset hn).count x = 1 :=
      Multiset.count_eq_one_of_mem (chebNodeMultiset_nodup hn) hx
    rw [hcount_left]
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Multiset.one_le_count_iff_mem.mpr
      ((Polynomial.mem_roots (chebQ_ne_zero hn)).mpr (chebNodes_isRoot hn k)))
  · simp [Multiset.count_eq_zero.mpr hx]

                                                                         
                           
theorem chebQ_roots_eq_nodes {n : ℕ} (hn : 2 ≤ n) :
    (chebQ n).roots = chebNodeMultiset hn := by
  symm
  apply Multiset.eq_of_le_of_card_le (chebNodeMultiset_le_roots hn)
  calc
    (chebQ n).roots.card ≤ (chebQ n).natDegree :=
      Polynomial.card_roots' (chebQ n)
    _ = n := by
      exact (Polynomial.degree_eq_iff_natDegree_eq (chebQ_ne_zero hn)).mp
        (degree_chebQ hn)
    _ = (chebNodeMultiset hn).card := by
      simp [chebNodeMultiset]

private theorem chebQ_splits {n : ℕ} (hn : 2 ≤ n) :
    (chebQ n).Splits := by
  rw [Polynomial.splits_iff_card_roots, chebQ_roots_eq_nodes hn]
  simp [chebNodeMultiset,
    (Polynomial.degree_eq_iff_natDegree_eq (chebQ_ne_zero hn)).mp (degree_chebQ hn)]

private theorem chebQ_leadingCoeff {n : ℕ} (hn : 2 ≤ n) :
    (chebQ n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  rw [chebQ, Polynomial.leadingCoeff_sub_of_degree_lt]
  · simp
  · calc
      (Polynomial.C ((1 : ℝ) / 6) * T ℝ ((n - 2 : ℕ) : ℤ)).degree
          = (T ℝ ((n - 2 : ℕ) : ℤ)).degree := by
              rw [Polynomial.degree_C_mul (by norm_num)]
      _ = (n - 2 : ℕ) := by simp
      _ < (n : WithBot ℕ) := by
        exact_mod_cast Nat.sub_lt (by omega) (by omega)
      _ = (T ℝ (n : ℤ)).degree := (degree_T ℝ n).symm

                                                                        
                   
private noncomputable def liftedChebQ (n : ℕ) : ℝ[X] :=
  Polynomial.X ^ (2 * n) -
    Polynomial.C ((1 : ℝ) / 6) * Polynomial.X ^ (2 * n - 2) -
      Polynomial.C ((1 : ℝ) / 6) * Polynomial.X ^ 2 + 1

                                                                             
private noncomputable def chebQuadraticProduct {n : ℕ} (hn : 2 ≤ n) : ℝ[X] :=
  ∏ i : Fin n,
    (Polynomial.X ^ 2 -
      Polynomial.C (2 * chebNodes n hn i) * Polynomial.X + 1)

private theorem T_eval_half_add_inv (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (T ℝ (m : ℤ)).eval ((t + t⁻¹) / 2) =
      (t ^ m + t⁻¹ ^ m) / 2 := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [T_one]
  | more m hm hm1 =>
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, T_add_two,
        Polynomial.eval_sub, Polynomial.eval_mul]
      rw [← Polynomial.C_ofNat, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      change
        (2 * ((t + t⁻¹) / 2)) *
              (T ℝ ((m : ℤ) + 1)).eval ((t + t⁻¹) / 2) -
            (T ℝ (m : ℤ)).eval ((t + t⁻¹) / 2) =
          (t ^ (m + 2) + t⁻¹ ^ (m + 2)) / 2
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, hm1, hm]
      simp only [inv_pow]
      field_simp [ht, pow_succ]
      ring

private theorem chebQuadraticProduct_eval_zero {n : ℕ} (hn : 2 ≤ n) :
    (chebQuadraticProduct hn).eval 0 = 1 := by
  simp [chebQuadraticProduct, Polynomial.eval_prod]

private theorem liftedChebQ_eval_zero {n : ℕ} (hn : 2 ≤ n) :
    (liftedChebQ n).eval 0 = 1 := by
  have htop : 2 * n ≠ 0 := by omega
  have hnext : 2 * n - 2 ≠ 0 := by omega
  simp [liftedChebQ, htop, hnext]

private theorem chebQ_eval_eq_prod_nodes {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    (chebQ n).eval y =
      (2 : ℝ) ^ (n - 1) * ∏ i : Fin n, (y - chebNodes n hn i) := by
  rw [(chebQ_splits hn).eval_eq_prod_roots, chebQ_leadingCoeff hn,
    chebQ_roots_eq_nodes hn]
  simp [chebNodeMultiset, Function.comp_def,
    Finset.prod_eq_multiset_prod]

private theorem chebQuadraticProduct_eval_eq_chebQ
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    (chebQuadraticProduct hn).eval t =
      2 * t ^ n * (chebQ n).eval ((t + t⁻¹) / 2) := by
  let y : ℝ := (t + t⁻¹) / 2
  have hfactor (i : Fin n) :
      t ^ 2 - (2 * chebNodes n hn i) * t + 1 =
        (2 * t) * (y - chebNodes n hn i) := by
    dsimp [y]
    field_simp [ht]
    ring
  rw [chebQ_eval_eq_prod_nodes hn]
  simp only [chebQuadraticProduct, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow]
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_add]
    ring
  rw [hpow]
  ring

private theorem pow_mul_inv_pow_eq_one {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    t ^ m * t⁻¹ ^ m = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]

private theorem pow_mul_inv_pow_sub_two {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : t ≠ 0) :
    t ^ n * t⁻¹ ^ (n - 2) = t ^ 2 := by
  nth_rw 1 [← Nat.sub_add_cancel hn]
  rw [pow_add]
  calc
    t ^ (n - 2) * t ^ 2 * t⁻¹ ^ (n - 2) =
        (t ^ (n - 2) * t⁻¹ ^ (n - 2)) * t ^ 2 := by ring
    _ = t ^ 2 := by rw [pow_mul_inv_pow_eq_one ht, one_mul]

private theorem pow_mul_pow_sub_two {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    t ^ n * t ^ (n - 2) = t ^ (2 * n - 2) := by
  rw [← pow_add]
  congr 1
  omega

private theorem chebQuadraticProduct_eval_ne_zero
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    (chebQuadraticProduct hn).eval t = (liftedChebQ n).eval t := by
  rw [chebQuadraticProduct_eval_eq_chebQ hn ht, chebQ_eval,
    T_eval_half_add_inv n ht, T_eval_half_add_inv (n - 2) ht]
  simp only [liftedChebQ, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  have hsquare : t ^ n * t ^ n = t ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    2 * t ^ n * ((t ^ n + t⁻¹ ^ n) / 2 -
          1 / 6 * ((t ^ (n - 2) + t⁻¹ ^ (n - 2)) / 2)) =
        t ^ n * t ^ n + t ^ n * t⁻¹ ^ n -
          (1 / 6) * (t ^ n * t ^ (n - 2)) -
            (1 / 6) * (t ^ n * t⁻¹ ^ (n - 2)) := by ring
    _ = t ^ (2 * n) + 1 -
          (1 / 6) * t ^ (2 * n - 2) - (1 / 6) * t ^ 2 := by
      rw [hsquare, pow_mul_inv_pow_eq_one ht,
        pow_mul_pow_sub_two hn, pow_mul_inv_pow_sub_two hn ht]
    _ = t ^ (2 * n) - 1 / 6 * t ^ (2 * n - 2) -
          1 / 6 * t ^ 2 + 1 := by ring

                                                                        
                         
private theorem chebQuadraticProduct_eq_liftedChebQ
    {n : ℕ} (hn : 2 ≤ n) :
    chebQuadraticProduct hn = liftedChebQ n := by
  apply Polynomial.funext
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [chebQuadraticProduct_eval_zero hn, liftedChebQ_eval_zero hn]
  · exact chebQuadraticProduct_eval_ne_zero hn ht

private noncomputable def complexQuadratic (x : ℝ) : ℂ[X] :=
  Polynomial.X ^ 2 -
    Polynomial.C (2 * (x : ℂ)) * Polynomial.X + Polynomial.C 1

private theorem complexQuadratic_eq_quadratic (x : ℝ) :
    complexQuadratic x =
      Polynomial.C (1 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (-2 * (x : ℂ)) * Polynomial.X +
          Polynomial.C 1 := by
  simp [complexQuadratic]
  ring

private theorem complexQuadratic_natDegree (x : ℝ) :
    (complexQuadratic x).natDegree = 2 := by
  rw [complexQuadratic_eq_quadratic]
  exact Polynomial.natDegree_quadratic one_ne_zero

private theorem complexQuadratic_ne_zero (x : ℝ) :
    complexQuadratic x ≠ 0 := by
  intro h
  have := complexQuadratic_natDegree x
  simp [h] at this

private theorem complexQuadratic_leadingCoeff (x : ℝ) :
    (complexQuadratic x).leadingCoeff = 1 := by
  rw [complexQuadratic_eq_quadratic]
  exact Polynomial.leadingCoeff_quadratic one_ne_zero

private theorem complexQuadratic_roots_card (x : ℝ) :
    (complexQuadratic x).roots.card = 2 := by
  rw [← (IsAlgClosed.splits (complexQuadratic x)).natDegree_eq_card_roots,
    complexQuadratic_natDegree]

private noncomputable def quadraticRootPowerSum (x : ℝ) (m : ℕ) : ℂ :=
  ((complexQuadratic x).roots.map fun z ↦ z ^ m).sum

private theorem quadraticRootPowerSum_zero (x : ℝ) :
    quadraticRootPowerSum x 0 = 2 := by
  simp [quadraticRootPowerSum, complexQuadratic_roots_card]
  norm_num

private theorem complexQuadratic_nextCoeff (x : ℝ) :
    (complexQuadratic x).nextCoeff = -2 * (x : ℂ) := by
  rw [Polynomial.nextCoeff, complexQuadratic_natDegree,
    complexQuadratic_eq_quadratic]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private theorem quadraticRootPowerSum_one (x : ℝ) :
    quadraticRootPowerSum x 1 = 2 * (x : ℂ) := by
  have h := (IsAlgClosed.splits (complexQuadratic x)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [complexQuadratic_nextCoeff, complexQuadratic_leadingCoeff] at h
  simpa [quadraticRootPowerSum] using (congrArg Neg.neg h).symm

private theorem complexQuadratic_root_recurrence (x : ℝ)
    {z : ℂ} (hz : z ∈ (complexQuadratic x).roots) (m : ℕ) :
    z ^ (m + 2) = 2 * (x : ℂ) * z ^ (m + 1) - z ^ m := by
  have hroot :=
    (Polynomial.mem_roots (complexQuadratic_ne_zero x)).mp hz
  simp only [Polynomial.IsRoot, complexQuadratic, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  calc
    z ^ (m + 2) = z ^ m * z ^ 2 := by
      rw [show m + 2 = m + 2 by rfl, pow_add]
    _ = z ^ m * (2 * (x : ℂ) * z - 1) := by
      congr 1
      linear_combination hroot
    _ = 2 * (x : ℂ) * z ^ (m + 1) - z ^ m := by
      rw [pow_succ]
      ring

private theorem quadraticRootPowerSum_add_two (x : ℝ) (m : ℕ) :
    quadraticRootPowerSum x (m + 2) =
      2 * (x : ℂ) * quadraticRootPowerSum x (m + 1) -
        quadraticRootPowerSum x m := by
  change
    ((complexQuadratic x).roots.map fun z ↦ z ^ (m + 2)).sum =
      2 * (x : ℂ) *
          ((complexQuadratic x).roots.map fun z ↦ z ^ (m + 1)).sum -
        ((complexQuadratic x).roots.map fun z ↦ z ^ m).sum
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
  congr 1
  exact Multiset.map_congr rfl fun z hz ↦
    complexQuadratic_root_recurrence x hz m

private theorem quadraticRootPowerSum_eq_two_mul_T (x : ℝ) (m : ℕ) :
    quadraticRootPowerSum x m =
      ((2 * (T ℝ (m : ℤ)).eval x : ℝ) : ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [quadraticRootPowerSum_zero, T_zero]
  | one => simp [quadraticRootPowerSum_one, T_one]
  | more m hm hm1 =>
      rw [quadraticRootPowerSum_add_two, hm, hm1,
        show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, T_add_two,
        Polynomial.eval_sub, Polynomial.eval_mul]
      rw [← Polynomial.C_ofNat, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      push_cast
      ring

private noncomputable def complexLiftedChebQ (n : ℕ) : ℂ[X] :=
  (liftedChebQ n).map Complex.ofRealHom

private theorem complexLiftedChebQ_eq_prod_quadratic
    {n : ℕ} (hn : 2 ≤ n) :
    complexLiftedChebQ n =
      ∏ i : Fin n, complexQuadratic (chebNodes n hn i) := by
  rw [complexLiftedChebQ, ← chebQuadraticProduct_eq_liftedChebQ hn,
    chebQuadraticProduct, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [complexQuadratic]

private theorem complexLiftedChebQ_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    complexLiftedChebQ n ≠ 0 := by
  rw [complexLiftedChebQ_eq_prod_quadratic hn]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ complexQuadratic_ne_zero _

private noncomputable def complexLiftedPowerSum (n m : ℕ) : ℂ :=
  ((complexLiftedChebQ n).roots.map fun z ↦ z ^ m).sum

private theorem complexLiftedPowerSum_eq_sum_quadratic
    {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    complexLiftedPowerSum n m =
      ∑ i : Fin n, quadraticRootPowerSum (chebNodes n hn i) m := by
  rw [complexLiftedPowerSum, complexLiftedChebQ_eq_prod_quadratic hn,
    Polynomial.roots_prod]
  · simp [quadraticRootPowerSum, Multiset.map_bind, List.sum_ofFn]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ complexQuadratic_ne_zero _

private theorem complexLiftedPowerSum_eq_two_mul_nodeSum
    {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    complexLiftedPowerSum n m =
      ((2 * ∑ i : Fin n, (T ℝ (m : ℤ)).eval (chebNodes n hn i) : ℝ) : ℂ) := by
  rw [complexLiftedPowerSum_eq_sum_quadratic hn]
  simp_rw [quadraticRootPowerSum_eq_two_mul_T]
  push_cast
  rw [Finset.mul_sum]

private noncomputable def rootPowerSum (p : ℂ[X]) (m : ℕ) : ℂ :=
  (p.roots.map fun z ↦ z ^ m).sum

private theorem rootPowerSum_newton_raw (p : ℂ[X]) {k : ℕ} (hk : 0 < k) :
    rootPowerSum p k =
      (-1 : ℂ) ^ (k + 1) * k * p.roots.esymm k -
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : ℂ) ^ a.1 * p.roots.esymm a.1 *
            rootPowerSum p a.2 := by
  let s := p.roots
  have h :=
    congrArg (MvPolynomial.aeval fun z : s ↦ (z : ℂ))
      (MvPolynomial.psum_eq_mul_esymm_sub_sum s ℂ k hk)
  have he (j : ℕ) :
      MvPolynomial.eval (fun z : s ↦ (z : ℂ))
          (MvPolynomial.esymm s ℂ j) = p.roots.esymm j := by
    rw [← MvPolynomial.aeval_eq_eval]
    simpa [s] using
      (MvPolynomial.aeval_esymm_eq_multiset_esymm
        (σ := s) (R := ℂ) (S := ℂ) j (fun z : s ↦ (z : ℂ)))
  have hp (j : ℕ) :
      (∑ z : s, (z : ℂ) ^ j) = rootPowerSum p j := by
    rw [Finset.sum_eq_multiset_sum]
    change
      ((Finset.univ : Finset s).val.map fun z : s ↦ (z : ℂ) ^ j).sum =
        (p.roots.map fun z ↦ z ^ j).sum
    exact congrArg Multiset.sum (by simpa [s] using
      (Multiset.map_univ s fun z : ℂ ↦ z ^ j))
  simpa [MvPolynomial.psum, he, hp] using h

private theorem complexQuadratic_monic (x : ℝ) :
    (complexQuadratic x).Monic :=
  Polynomial.Monic.def.mpr (complexQuadratic_leadingCoeff x)

private theorem complexLiftedChebQ_monic {n : ℕ} (hn : 2 ≤ n) :
    (complexLiftedChebQ n).Monic := by
  rw [complexLiftedChebQ_eq_prod_quadratic hn]
  exact Polynomial.monic_prod_of_monic Finset.univ
    (fun i : Fin n ↦ complexQuadratic (chebNodes n hn i))
    (fun i _ ↦ complexQuadratic_monic _)

private theorem complexLiftedChebQ_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (complexLiftedChebQ n).natDegree = 2 * n := by
  rw [complexLiftedChebQ_eq_prod_quadratic hn]
  calc
    (∏ i : Fin n,
        complexQuadratic (chebNodes n hn i)).natDegree =
        ∑ i ∈ Finset.univ,
          (complexQuadratic (chebNodes n hn i)).natDegree := by
      exact Polynomial.natDegree_prod_of_monic
        Finset.univ (fun i : Fin n ↦ complexQuadratic (chebNodes n hn i))
        (fun i (_ : i ∈ Finset.univ) ↦ complexQuadratic_monic
          (chebNodes n hn i))
    _ = 2 * n := by
      simp [complexQuadratic_natDegree, Nat.mul_comm]

private theorem complexLiftedChebQ_coeff (n k : ℕ) :
    (complexLiftedChebQ n).coeff k =
      (if k = 2 * n then 1 else 0) -
        (1 / 6 : ℂ) * (if k = 2 * n - 2 then 1 else 0) -
          (1 / 6 : ℂ) * (if k = 2 then 1 else 0) +
            (if k = 0 then 1 else 0) := by
  simp [complexLiftedChebQ, liftedChebQ,
    Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]

private theorem rootPowerSum_newton (p : ℂ[X]) (hp : p.Monic)
    {k : ℕ} (hk : 0 < k) (hkdeg : k ≤ p.natDegree) :
    rootPowerSum p k =
      -(k : ℂ) * p.coeff (p.natDegree - k) -
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          p.coeff (p.natDegree - a.1) * rootPowerSum p a.2 := by
  have hv (j : ℕ) (hj : j ≤ p.natDegree) :
      (-1 : ℂ) ^ j * p.roots.esymm j =
        p.coeff (p.natDegree - j) := by
    have h := p.coeff_eq_esymm_roots_of_splits
      (IsAlgClosed.splits p) (k := p.natDegree - j)
        (Nat.sub_le _ _)
    rw [hp.leadingCoeff, Nat.sub_sub_self hj, one_mul] at h
    exact h.symm
  rw [rootPowerSum_newton_raw p hk]
  calc
    (-1 : ℂ) ^ (k + 1) * k * p.roots.esymm k -
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
            (-1 : ℂ) ^ a.1 * p.roots.esymm a.1 *
              rootPowerSum p a.2 =
        -(k : ℂ) * ((-1 : ℂ) ^ k * p.roots.esymm k) -
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
            ((-1 : ℂ) ^ a.1 * p.roots.esymm a.1) *
              rootPowerSum p a.2 := by
      rw [pow_succ]
      ring
    _ = -(k : ℂ) * p.coeff (p.natDegree - k) -
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
            p.coeff (p.natDegree - a.1) *
              rootPowerSum p a.2 := by
      rw [hv k hkdeg]
      apply congrArg fun z ↦
        -(k : ℂ) * p.coeff (p.natDegree - k) - z
      apply Finset.sum_congr rfl
      intro a ha
      rw [hv a.1]
      have hai : a.1 ∈ Set.Ioo 0 k := (Finset.mem_filter.mp ha).2
      exact (le_trans (le_of_lt hai.2) hkdeg)

private theorem complexLiftedChebQ_coeff_from_top {n k : ℕ}
    (hk : 0 < k) (hkmax : k ≤ 2 * n - 2) :
    (complexLiftedChebQ n).coeff (2 * n - k) =
      -(1 / 6 : ℂ) * (if k = 2 then 1 else 0) -
        (1 / 6 : ℂ) * (if k = 2 * n - 2 then 1 else 0) := by
  have htop : 2 * n - k ≠ 2 * n := by omega
  have hnext : (2 * n - k = 2 * n - 2) ↔ k = 2 := by omega
  have htwo : (2 * n - k = 2) ↔ k = 2 * n - 2 := by omega
  have hzero : 2 * n - k ≠ 0 := by omega
  rw [complexLiftedChebQ_coeff]
  simp only [htop, hnext, htwo, hzero, if_false]
  split_ifs <;> ring

private theorem complexLiftedChebQ_coeff_inner {n j k : ℕ}
    (hj : 0 < j) (hjk : j < k) (hkmax : k ≤ 2 * n - 2) :
    (complexLiftedChebQ n).coeff (2 * n - j) =
      if j = 2 then -(1 / 6 : ℂ) else 0 := by
  have htop : 2 * n - j ≠ 2 * n := by omega
  have hnext : (2 * n - j = 2 * n - 2) ↔ j = 2 := by omega
  have htwo : 2 * n - j ≠ 2 := by omega
  have hzero : 2 * n - j ≠ 0 := by omega
  rw [complexLiftedChebQ_coeff]
  simp only [htop, hnext, htwo, hzero, if_false]
  split_ifs <;> ring

private theorem complexLiftedChebQ_newton_inner_sum {n k : ℕ}
    (hk : 3 ≤ k) (hkmax : k ≤ 2 * n - 2) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (complexLiftedChebQ n).coeff (2 * n - a.1) *
          rootPowerSum (complexLiftedChebQ n) a.2) =
      -(1 / 6 : ℂ) * complexLiftedPowerSum n (k - 2) := by
  have hpair :
      (2, k - 2) ∈
        (Finset.HasAntidiagonal.antidiagonal k).filter (fun a ↦ a.1 ∈ Set.Ioo 0 k) := by
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
    omega
  rw [Finset.sum_eq_single_of_mem (2, k - 2) hpair]
  · rw [complexLiftedChebQ_coeff_inner (j := 2) (k := k)
      (by omega) (by omega) hkmax]
    simp [complexLiftedPowerSum, rootPowerSum]
  · intro a ha hne
    have ha' := Finset.mem_filter.mp ha
    have hjpos : 0 < a.1 := ha'.2.1
    have hjlt : a.1 < k := ha'.2.2
    rw [complexLiftedChebQ_coeff_inner hjpos hjlt hkmax]
    have hjne : a.1 ≠ 2 := by
      intro hj
      apply hne
      apply Prod.ext
      · exact hj
      · have hadi : a.1 + a.2 = k :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp ha'.1
        omega
    simp [hjne]

private theorem complexLiftedPowerSum_recurrence {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ≤ k) (hkmax : k ≤ 2 * n - 2) :
    complexLiftedPowerSum n k =
      (1 / 6 : ℂ) * complexLiftedPowerSum n (k - 2) +
        if k = 2 * n - 2 then (k : ℂ) * (1 / 6 : ℂ) else 0 := by
  have hkdeg : k ≤ (complexLiftedChebQ n).natDegree := by
    rw [complexLiftedChebQ_natDegree hn]
    omega
  change rootPowerSum (complexLiftedChebQ n) k = _
  rw [rootPowerSum_newton (complexLiftedChebQ n)
      (complexLiftedChebQ_monic hn) (by omega) hkdeg,
    complexLiftedChebQ_natDegree hn,
    complexLiftedChebQ_coeff_from_top (by omega) hkmax,
    complexLiftedChebQ_newton_inner_sum hk hkmax]
  have hk2 : k ≠ 2 := by omega
  have htop2 : 2 * n - 2 ≠ 2 := by omega
  by_cases htop : k = 2 * n - 2
  · simp [htop, htop2]
    ring
  · simp [hk2, htop]

private theorem complexLiftedChebQ_newton_inner_sum_small {n k : ℕ}
    (hk : 0 < k) (hksmall : k ≤ 2) (hkmax : k ≤ 2 * n - 2) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (complexLiftedChebQ n).coeff (2 * n - a.1) *
          rootPowerSum (complexLiftedChebQ n) a.2) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  have hjpos : 0 < a.1 := ha'.2.1
  have hjlt : a.1 < k := ha'.2.2
  rw [complexLiftedChebQ_coeff_inner hjpos hjlt hkmax]
  have hjne : a.1 ≠ 2 := by omega
  simp [hjne]

private theorem complexLiftedPowerSum_one {n : ℕ} (hn : 2 ≤ n) :
    complexLiftedPowerSum n 1 = 0 := by
  have hkmax : 1 ≤ 2 * n - 2 := by omega
  have hkdeg : 1 ≤ (complexLiftedChebQ n).natDegree := by
    rw [complexLiftedChebQ_natDegree hn]
    omega
  change rootPowerSum (complexLiftedChebQ n) 1 = 0
  rw [rootPowerSum_newton (complexLiftedChebQ n)
      (complexLiftedChebQ_monic hn) (by omega) hkdeg,
    complexLiftedChebQ_natDegree hn,
    complexLiftedChebQ_coeff_from_top (by omega) hkmax,
    complexLiftedChebQ_newton_inner_sum_small (by omega) (by omega) hkmax]
  norm_num
  omega

private theorem complexLiftedPowerSum_two {n : ℕ} (hn : 3 ≤ n) :
    complexLiftedPowerSum n 2 = 2 * (1 / 6 : ℂ) := by
  have hn2 : 2 ≤ n := by omega
  have hkmax : 2 ≤ 2 * n - 2 := by omega
  have hkdeg : 2 ≤ (complexLiftedChebQ n).natDegree := by
    rw [complexLiftedChebQ_natDegree hn2]
    omega
  change rootPowerSum (complexLiftedChebQ n) 2 = _
  rw [rootPowerSum_newton (complexLiftedChebQ n)
      (complexLiftedChebQ_monic hn2) (by omega) hkdeg,
    complexLiftedChebQ_natDegree hn2,
    complexLiftedChebQ_coeff_from_top (by omega) hkmax,
    complexLiftedChebQ_newton_inner_sum_small (by omega) (by omega) hkmax]
  have htop : 2 ≠ 2 * n - 2 := by omega
  simp [htop]

private theorem complexLiftedPowerSum_two_at_two :
    complexLiftedPowerSum 2 2 = 4 * (1 / 6 : ℂ) := by
  have hkdeg : 2 ≤ (complexLiftedChebQ 2).natDegree := by
    rw [complexLiftedChebQ_natDegree (by omega)]
    omega
  change rootPowerSum (complexLiftedChebQ 2) 2 = _
  rw [rootPowerSum_newton (complexLiftedChebQ 2)
      (complexLiftedChebQ_monic (by omega)) (by omega) hkdeg,
    complexLiftedChebQ_natDegree (by omega),
    complexLiftedChebQ_coeff_from_top (n := 2) (k := 2) (by omega) (by omega),
    complexLiftedChebQ_newton_inner_sum_small
      (n := 2) (k := 2) (by omega) (by omega) (by omega)]
  norm_num

private theorem complexLiftedPowerSum_of_odd {n m : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ 2 * n - 2) (hodd : Odd m) :
    complexLiftedPowerSum n m = 0 := by
  rcases hodd with ⟨r, rfl⟩
  induction r generalizing n with
  | zero =>
      simpa using complexLiftedPowerSum_one hn
  | succ r ih =>
      rw [complexLiftedPowerSum_recurrence hn (k := 2 * (r + 1) + 1)
        (by omega) hm]
      have htop : 2 * (r + 1) + 1 ≠ 2 * n - 2 := by omega
      rw [if_neg htop]
      rw [show 2 * (r + 1) + 1 - 2 = 2 * r + 1 by omega,
        ih hn (by omega)]
      ring

private theorem complexLiftedPowerSum_even_lt_top {n r : ℕ}
    (hn : 2 ≤ n) (hrpos : 0 < r) (hrmax : r ≤ n - 2) :
    complexLiftedPowerSum n (2 * r) = 2 * (1 / 6 : ℂ) ^ r := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
      by_cases hrzero : r = 0
      · subst r
        have hn3 : 3 ≤ n := by omega
        simpa using complexLiftedPowerSum_two hn3
      · rw [complexLiftedPowerSum_recurrence hn (k := 2 * (r + 1))
          (by omega) (by omega)]
        have htop : 2 * (r + 1) ≠ 2 * n - 2 := by omega
        rw [if_neg htop]
        rw [show 2 * (r + 1) - 2 = 2 * r by omega,
          ih hn (by omega) (by omega)]
        rw [pow_succ]
        ring

private theorem complexLiftedPowerSum_top {n : ℕ} (hn : 2 ≤ n) :
    complexLiftedPowerSum n (2 * n - 2) =
      2 * (1 / 6 : ℂ) ^ (n - 1) +
        (2 * n - 2 : ℕ) * (1 / 6 : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [complexLiftedPowerSum_two_at_two]
    ring
  · rw [complexLiftedPowerSum_recurrence (by omega)
      (k := 2 * n - 2) (by omega) le_rfl, if_pos rfl]
    rw [show 2 * n - 2 - 2 = 2 * (n - 2) by omega,
      complexLiftedPowerSum_even_lt_top (by omega) (by omega) le_rfl]
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring

                                                                        
                                                                  
theorem sum_chebNodes_T_of_odd {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ 2 * n - 2) (hodd : Odd m) :
    ∑ i : Fin n, (T ℝ (m : ℤ)).eval (chebNodes n hn i) = 0 := by
  have h := complexLiftedPowerSum_eq_two_mul_nodeSum hn m
  rw [complexLiftedPowerSum_of_odd hn hm hodd] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

                                                                            
theorem sum_chebNodes_T_even {n r : ℕ} (hn : 2 ≤ n)
    (hr : r ≤ n - 2) :
    ∑ i : Fin n, (T ℝ ((2 * r : ℕ) : ℤ)).eval (chebNodes n hn i) =
      if r = 0 then (n : ℝ) else ((1 : ℝ) / 6) ^ r := by
  by_cases hrzero : r = 0
  · subst r
    simp [T_zero]
  · rw [if_neg hrzero]
    have h := complexLiftedPowerSum_eq_two_mul_nodeSum hn (2 * r)
    rw [complexLiftedPowerSum_even_lt_top hn (Nat.pos_of_ne_zero hrzero) hr] at h
    apply Complex.ofReal_injective
    push_cast at h ⊢
    apply mul_left_cancel₀ (a := (2 : ℂ)) (by norm_num)
    exact h.symm

                                                                          
theorem sum_chebNodes_T_top {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n,
        (T ℝ ((2 * (n - 1) : ℕ) : ℤ)).eval (chebNodes n hn i) =
      ((1 : ℝ) / 6) ^ (n - 1) + ((n - 1 : ℕ) : ℝ) / 6 := by
  rw [show 2 * (n - 1) = 2 * n - 2 by omega]
  have h := complexLiftedPowerSum_eq_two_mul_nodeSum hn (2 * n - 2)
  rw [complexLiftedPowerSum_top hn] at h
  have hnat :
      ((2 * n - 2 : ℕ) : ℂ) = 2 * ((n - 1 : ℕ) : ℂ) := by
    norm_cast
    omega
  apply Complex.ofReal_injective
  push_cast at h ⊢
  rw [hnat] at h
  apply mul_left_cancel₀ (a := (2 : ℂ)) (by norm_num)
  calc
    2 * ∑ x,
          (T ℂ ((2 * n - 2 : ℕ) : ℤ)).eval
            (chebNodes n hn x : ℂ) =
        2 * (1 / 6 : ℂ) ^ (n - 1) +
          (2 * ((n - 1 : ℕ) : ℂ)) * (1 / 6 : ℂ) := h.symm
    _ = 2 * ((1 / 6 : ℂ) ^ (n - 1) +
          ((n - 1 : ℕ) : ℂ) / 6) := by ring

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_ChebyshevRootSums

section Assembled_Erdos1131Asymptotic_ChebyshevMoment
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  






   
                                             

                                                                        
                                                                           
                   
  

open scoped Interval
open Polynomial

namespace Erdos1131Asymptotic

namespace ChebyshevMoment

open Polynomial.Chebyshev

lemma U_sub_two_eq_two_mul_T (m : ℤ) :
    U ℝ m - U ℝ (m - 2) = 2 * T ℝ m := by
  have hT := T_eq_U_sub_X_mul_U (R := ℝ) m
  have hU := U_sub_two ℝ m
  linear_combination -2 * hT - hU

noncomputable def primitive (m : ℤ) : ℝ[X] :=
  (2 * ((m + 1 : ℤ) : ℝ))⁻¹ • T ℝ (m + 1) -
    (2 * ((m - 1 : ℤ) : ℝ))⁻¹ • T ℝ (m - 1)

lemma derivative_primitive (m : ℤ) (hm1 : m ≠ 1) (hmneg1 : m ≠ -1) :
    (primitive m).derivative = T ℝ m := by
  have hp : ((m + 1 : ℤ) : ℝ) ≠ 0 := by
    have : m + 1 ≠ 0 := by omega
    exact_mod_cast this
  have hm : ((m - 1 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hm1
  rw [primitive, derivative_sub, derivative_smul, derivative_smul,
    T_derivative_eq_U, T_derivative_eq_U]
  have hfirst :
      (2 * ((m + 1 : ℤ) : ℝ))⁻¹ •
          ((m + 1 : ℤ) * U ℝ (m + 1 - 1)) =
        (2 : ℝ)⁻¹ • U ℝ m := by
    simp only [Int.add_sub_cancel]
    rw [← Polynomial.C_eq_intCast, ← Polynomial.smul_eq_C_mul, smul_smul]
    congr 1
    field_simp
  have hsecond :
      (2 * ((m - 1 : ℤ) : ℝ))⁻¹ •
          ((m - 1 : ℤ) * U ℝ (m - 1 - 1)) =
        (2 : ℝ)⁻¹ • U ℝ (m - 2) := by
    simp only [sub_sub]
    rw [← Polynomial.C_eq_intCast, ← Polynomial.smul_eq_C_mul, smul_smul]
    congr 1
    field_simp
  rw [hfirst, hsecond, ← smul_sub, U_sub_two_eq_two_mul_T]
  rw [← Polynomial.C_ofNat, ← Polynomial.smul_eq_C_mul, smul_smul]
  norm_num

lemma integral_eval_T_eq_primitive_sub
    (m : ℤ) (hm1 : m ≠ 1) (hmneg1 : m ≠ -1) :
    (∫ x in (-1 : ℝ)..1, (T ℝ m).eval x) =
      (primitive m).eval 1 - (primitive m).eval (-1) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ (primitive m).eval x)
    (f' := fun x ↦ (T ℝ m).eval x)
    (fun x _ ↦ by
      simpa only [derivative_primitive m hm1 hmneg1] using
        (primitive m).hasDerivAt x)
    ((by fun_prop : Continuous fun x : ℝ ↦ (T ℝ m).eval x).intervalIntegrable _ _)

lemma eval_primitive_one_sub_neg_one (m : ℤ) :
    (primitive m).eval 1 - (primitive m).eval (-1) =
      (2 * ((m + 1 : ℤ) : ℝ))⁻¹ *
          (1 - ((m + 1).negOnePow : ℝ)) -
        (2 * ((m - 1 : ℤ) : ℝ))⁻¹ *
          (1 - ((m - 1).negOnePow : ℝ)) := by
  simp only [primitive, eval_sub, eval_smul, T_eval_one, T_eval_neg_one,
    smul_eq_mul]
  ring

theorem integral_eval_T_nat_of_even (n : ℕ) (hn : Even n) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x) =
      2 / (1 - (n : ℝ) ^ 2) := by
  have hn_int : Even (n : ℤ) := (Int.even_coe_nat n).mpr hn
  have hn1 : (n : ℤ) ≠ 1 := by
    rintro h
    have : n = 1 := by exact_mod_cast h
    subst n
    norm_num at hn
  have hnneg1 : (n : ℤ) ≠ -1 := by omega
  have hn1_real : (n : ℝ) ≠ 1 := by exact_mod_cast hn1
  have hminus : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hn1_real
  have hsquare : 1 - (n : ℝ) ^ 2 ≠ 0 := by
    rw [show 1 - (n : ℝ) ^ 2 = (1 - n) * (1 + n) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (ne_comm.mpr hn1_real))
      (by positivity)
  rw [integral_eval_T_eq_primitive_sub (n : ℤ) hn1 hnneg1,
    eval_primitive_one_sub_neg_one,
    Int.negOnePow_odd _ (hn_int.add_odd odd_one),
    Int.negOnePow_odd _ (hn_int.sub_odd odd_one)]
  push_cast
  field_simp [hminus, hsquare]
  ring

theorem integral_eval_T_nat_of_odd (n : ℕ) (hn : Odd n) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x) = 0 := by
  by_cases hn1 : n = 1
  · subst n
    simp [T_one]
  have hn_int : Odd (n : ℤ) := (Int.odd_coe_nat n).mpr hn
  have hn1_int : (n : ℤ) ≠ 1 := by exact_mod_cast hn1
  have hnneg1 : (n : ℤ) ≠ -1 := by omega
  rw [integral_eval_T_eq_primitive_sub (n : ℤ) hn1_int hnneg1,
    eval_primitive_one_sub_neg_one,
    Int.negOnePow_even _ (hn_int.add_odd odd_one),
    Int.negOnePow_even _ (hn_int.sub_odd odd_one)]
  norm_num

                                                         
theorem integral_eval_T_nat (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x) =
      if Even n then 2 / (1 - (n : ℝ) ^ 2) else 0 := by
  by_cases hn : Even n
  · rw [if_pos hn, integral_eval_T_nat_of_even n hn]
  · have hn' : Odd n := (Nat.not_even_iff_odd).mp hn
    rw [if_neg hn, integral_eval_T_nat_of_odd n hn']

private lemma eval_T_mul_T (j k : ℕ) (x : ℝ) :
    (T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x =
      (2 : ℝ)⁻¹ *
        ((T ℝ ((j : ℤ) + (k : ℤ))).eval x +
          (T ℝ ((j : ℤ) - (k : ℤ))).eval x) := by
  have h := congrArg (Polynomial.eval x)
    (T_mul_T ℝ (j : ℤ) (k : ℤ))
  simp only [eval_mul, eval_ofNat, eval_add] at h
  linarith

                                                                         
theorem integral_eval_T_mul_T_nat_raw (j k : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        (T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x) =
      (2 : ℝ)⁻¹ *
        ((if Even (j + k) then
            2 / (1 - ((j + k : ℕ) : ℝ) ^ 2) else 0) +
          (if Even ((j : ℤ) - (k : ℤ)).natAbs then
            2 / (1 - (((j : ℤ) - (k : ℤ)).natAbs : ℝ) ^ 2) else 0)) := by
  have hsum :
      (∫ x in (-1 : ℝ)..1,
        (T ℝ ((j : ℤ) + (k : ℤ))).eval x) =
          if Even (j + k) then
            2 / (1 - ((j + k : ℕ) : ℝ) ^ 2) else 0 := by
    simpa only [Int.ofNat_eq_natCast, Nat.cast_add] using
      integral_eval_T_nat (j + k)
  have hdiff :
      (∫ x in (-1 : ℝ)..1,
        (T ℝ ((j : ℤ) - (k : ℤ))).eval x) =
          if Even ((j : ℤ) - (k : ℤ)).natAbs then
            2 / (1 - (((j : ℤ) - (k : ℤ)).natAbs : ℝ) ^ 2) else 0 := by
    rw [← T_natAbs ℝ ((j : ℤ) - (k : ℤ))]
    exact integral_eval_T_nat ((j : ℤ) - (k : ℤ)).natAbs
  rw [intervalIntegral.integral_congr (fun x _ ↦ eval_T_mul_T j k x)]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
    ((by fun_prop :
      Continuous fun x : ℝ ↦
        (T ℝ ((j : ℤ) + (k : ℤ))).eval x).intervalIntegrable _ _)
    ((by fun_prop :
      Continuous fun x : ℝ ↦
        (T ℝ ((j : ℤ) - (k : ℤ))).eval x).intervalIntegrable _ _)]
  rw [hsum, hdiff]

                                                                           
                                                                       
                                        
theorem integral_eval_T_mul_T_nat (j k : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        (T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x) =
      if Even (j + k) then
        1 / (1 - ((j : ℝ) - (k : ℝ)) ^ 2) +
          1 / (1 - ((j : ℝ) + (k : ℝ)) ^ 2)
      else 0 := by
  have hparity :
      Even ((j : ℤ) - (k : ℤ)).natAbs ↔ Even (j + k) := by
    simp only [Int.natAbs_even, Int.even_sub, Int.even_coe_nat,
      Nat.even_add]
  have habs :
      (((j : ℤ) - (k : ℤ)).natAbs : ℝ) =
        |(j : ℝ) - (k : ℝ)| := by
    calc
      (((j : ℤ) - (k : ℤ)).natAbs : ℝ) =
          ((((j : ℤ) - (k : ℤ)).natAbs : ℤ) : ℝ) := by norm_num
      _ = ((|((j : ℤ) - (k : ℤ))| : ℤ) : ℝ) := by
        rw [Int.natCast_natAbs]
      _ = |((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)| := Int.cast_abs
      _ = |(j : ℝ) - (k : ℝ)| := by push_cast; rfl
  rw [integral_eval_T_mul_T_nat_raw]
  by_cases h : Even (j + k)
  · simp only [if_pos h, if_pos (hparity.mpr h)]
    rw [habs, sq_abs]
    push_cast
    ring
  · simp only [if_neg h, if_neg (mt hparity.mp h)]
    norm_num

end ChebyshevMoment

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_ChebyshevMoment

section Assembled_Erdos1131Asymptotic_InterpolationTrace
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  





   
                                      

                                                                            
                                                                       
  

open scoped BigOperators Interval Matrix
open Polynomial

namespace Erdos1131Asymptotic

namespace InterpolationTrace

open Polynomial.Chebyshev

noncomputable section

                                                         
def chebEvalMatrix {n : ℕ} (x : Fin n ↪ ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (T ℝ (j.val : ℤ)).eval (x i)

                                                                          
def integralGram (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    ∫ t in (-1 : ℝ)..1,
      (T ℝ (i.val : ℤ)).eval t * (T ℝ (j.val : ℤ)).eval t

                                                               
def chebExpansion {n : ℕ} (c : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, C (c j) * T ℝ (j.val : ℤ)

theorem chebEvalMatrix_det_ne_zero {n : ℕ} (x : Fin n ↪ ℝ) :
    (chebEvalMatrix x).det ≠ 0 := by
  let p : Fin n → ℝ[X] := fun j ↦ T ℝ (j.val : ℤ)
  have hdeg : ∀ j, (p j).natDegree ≤ j.val := by
    intro j
    simp [p]
  have hfactor :=
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials
      (x : Fin n → ℝ) p hdeg
  have hvander :
      (Matrix.vandermonde (x : Fin n → ℝ)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr x.injective
  have hcoeff :
      (Matrix.of (fun (i j : Fin n) ↦ (p j).coeff i.val)).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular
      (Matrix.matrixOfPolynomials_blockTriangular p hdeg)]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [Matrix.of_apply]
    have hjdeg : (p j).natDegree = j.val := by simp [p]
    rw [← hjdeg, coeff_natDegree]
    simp only [p, leadingCoeff_T]
    positivity
  have hdet := congrArg Matrix.det hfactor
  change (chebEvalMatrix x).det =
    (Matrix.vandermonde (x : Fin n → ℝ) *
      Matrix.of (fun (i j : Fin n) ↦ (p j).coeff i.val)).det at hdet
  rw [Matrix.det_mul] at hdet
  rw [hdet]
  exact mul_ne_zero hvander hcoeff

                                                                      
theorem chebEvalMatrix_isUnit_det {n : ℕ} (x : Fin n ↪ ℝ) :
    IsUnit (chebEvalMatrix x).det :=
  isUnit_iff_ne_zero.mpr (chebEvalMatrix_det_ne_zero x)

                                                                            
theorem degree_chebExpansion_lt {n : ℕ} (c : Fin n → ℝ) :
    (chebExpansion c).degree < (n : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 ?_
  intro j _
  calc
    (C (c j) * T ℝ (j.val : ℤ)).degree
        ≤ (C (c j)).degree + (T ℝ (j.val : ℤ)).degree :=
      degree_mul_le _ _
    _ ≤ 0 + (j.val : WithBot ℕ) := by
      gcongr
      · exact degree_C_le
      · simp
    _ < (n : WithBot ℕ) := by
      rw [zero_add]
      exact_mod_cast j.isLt

                                                                       
                                                 
theorem lagrange_basis_eq_chebExpansion {n : ℕ}
    (x : Fin n ↪ ℝ) (k : Fin n) :
    Lagrange.basis Finset.univ (x : Fin n → ℝ) k =
      chebExpansion (fun j ↦ (chebEvalMatrix x)⁻¹ j k) := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr ⟨k⟩
  have hbdeg :
      (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).degree <
        (n : WithBot ℕ) := by
    rw [Lagrange.degree_basis x.injective.injOn (Finset.mem_univ k)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
      WithBot.coe_lt_coe]
    exact Nat.sub_lt hn zero_lt_one
  have hedeg :
      (chebExpansion (fun j ↦ (chebEvalMatrix x)⁻¹ j k)).degree <
        (n : WithBot ℕ) :=
    degree_chebExpansion_lt (fun j ↦ (chebEvalMatrix x)⁻¹ j k)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    x.injective.injOn (by simpa using hbdeg) (by simpa using hedeg) ?_
  intro i _
  have hmul := Matrix.mul_nonsing_inv (chebEvalMatrix x)
    (chebEvalMatrix_isUnit_det x)
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i k) hmul
  change (chebEvalMatrix x * (chebEvalMatrix x)⁻¹) i k =
    (1 : Matrix (Fin n) (Fin n) ℝ) i k at hentry
  have hbasis :
      (Lagrange.basis Finset.univ (x : Fin n → ℝ) k).eval (x i) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
    simp only [Matrix.one_apply]
    by_cases hik : i = k
    · subst i
      rw [if_pos rfl, basis_eval_self]
    · rw [if_neg hik, basis_eval_of_ne x hik]
  rw [hbasis, ← hentry]
  simp only [Matrix.mul_apply, chebEvalMatrix, chebExpansion,
    eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro j _
  ring

                                                      
lemma natCast_dist_sq (a b : ℕ) :
    ((a.dist b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab]
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba, Nat.cast_sub hba]

lemma even_add_iff_sameParity (a b : ℕ) :
    Even (a + b) ↔ ChebyshevBound.SameParity a b := by
  simp [ChebyshevBound.SameParity, Nat.even_iff]
  omega

lemma two_mul_half_add_of_sameParity {a b : ℕ}
    (h : ChebyshevBound.SameParity a b) :
    2 * ((a + b) / 2) = a + b := by
  apply Nat.two_mul_div_two_of_even
  exact (even_add_iff_sameParity a b).mpr h

lemma two_mul_half_dist_of_sameParity {a b : ℕ}
    (h : ChebyshevBound.SameParity a b) :
    2 * (a.dist b / 2) = a.dist b := by
  apply Nat.two_mul_div_two_of_even
  have heab : Even a ↔ Even b := by
    simp [ChebyshevBound.SameParity, Nat.even_iff] at h ⊢
    omega
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (Nat.even_sub hab).2 heab.symm
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    exact (Nat.even_sub hba).2 heab

                                                                          
                            
theorem integralGram_eq_chebH (N : ℕ) :
    integralGram (N + 1) = ChebyshevBound.chebH N := by
  ext i j
  rw [integralGram, ChebyshevMoment.integral_eval_T_mul_T_nat,
    ChebyshevBound.chebH]
  have hparity :=
    even_add_iff_sameParity i.val j.val
  by_cases hsame : ChebyshevBound.SameParity i.val j.val
  · simp only [if_pos hsame, if_pos (hparity.mpr hsame)]
    have hsum := two_mul_half_add_of_sameParity hsame
    have hdist := two_mul_half_dist_of_sameParity hsame
    have hsum_real :
        (2 : ℝ) * (((i.val + j.val) / 2 : ℕ) : ℝ) =
          (i.val : ℝ) + (j.val : ℝ) := by
      exact_mod_cast hsum
    have hdist_real :
        (2 : ℝ) * ((i.val.dist j.val / 2 : ℕ) : ℝ) =
          (i.val.dist j.val : ℕ) := by
      exact_mod_cast hdist
    unfold ChebyshevBound.chebMoment
    rw [show
      4 * (((i.val + j.val) / 2 : ℕ) : ℝ) ^ 2 =
        ((i.val : ℝ) + (j.val : ℝ)) ^ 2 by nlinarith,
      show
      4 * ((i.val.dist j.val / 2 : ℕ) : ℝ) ^ 2 =
        ((i.val : ℝ) - (j.val : ℝ)) ^ 2 by
          calc
            4 * ((i.val.dist j.val / 2 : ℕ) : ℝ) ^ 2 =
                ((i.val.dist j.val : ℕ) : ℝ) ^ 2 := by nlinarith
            _ = ((i.val : ℝ) - (j.val : ℝ)) ^ 2 :=
              natCast_dist_sq i.val j.val]
    ring
  · simp only [if_neg hsame, if_neg (mt hparity.mp hsame)]

                                                                   
                  
theorem integral_sq_chebExpansion {n : ℕ} (c : Fin n → ℝ) :
    (∫ t in (-1 : ℝ)..1, (chebExpansion c).eval t ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * integralGram n i j * c j := by
  have hpoint (t : ℝ) :
      (chebExpansion c).eval t ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          c i *
            ((T ℝ (i.val : ℤ)).eval t *
              (T ℝ (j.val : ℤ)).eval t) *
            c j := by
    simp only [chebExpansion, eval_finsetSum, eval_mul, eval_C, pow_two]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (∫ t in (-1 : ℝ)..1, (chebExpansion c).eval t ^ 2) =
        ∫ t in (-1 : ℝ)..1,
          ∑ i : Fin n, ∑ j : Fin n,
            c i *
              ((T ℝ (i.val : ℤ)).eval t *
                (T ℝ (j.val : ℤ)).eval t) *
              c j :=
      intervalIntegral.integral_congr (fun t _ ↦ hpoint t)
    _ = ∑ i : Fin n,
          ∫ t in (-1 : ℝ)..1,
            ∑ j : Fin n,
              c i *
                ((T ℝ (i.val : ℤ)).eval t *
                  (T ℝ (j.val : ℤ)).eval t) *
                c j := by
      rw [intervalIntegral.integral_finsetSum]
      intro i _
      apply Continuous.intervalIntegrable
      fun_prop
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ∫ t in (-1 : ℝ)..1,
            c i *
              ((T ℝ (i.val : ℤ)).eval t *
                (T ℝ (j.val : ℤ)).eval t) *
              c j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      intro j _
      apply Continuous.intervalIntegrable
      fun_prop
    _ = ∑ i : Fin n, ∑ j : Fin n,
        c i * integralGram n i j * c j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
      rfl

                                                                          
                                    
theorem functional_eq_trace {n : ℕ} (x : Fin n ↪ ℝ) :
    functional x =
      Matrix.trace
        (integralGram n *
          (((chebEvalMatrix x)ᵀ * chebEvalMatrix x)⁻¹)) := by
  let A := chebEvalMatrix x
  let B := A⁻¹
  let H := integralGram n
  have hfunctional :
      functional x =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          B i k * H i j * B j k := by
    unfold functional
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [lagrange_basis_eq_chebExpansion]
      simp_rw [integral_sq_chebExpansion]
      rfl
    · intro k _
      apply Continuous.intervalIntegrable
      fun_prop
  have htrace :
      Matrix.trace (Bᵀ * H * B) =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          B i k * H i j * B j k := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro k _
    change (Bᵀ * H * B) k k =
      ∑ i : Fin n, ∑ j : Fin n, B i k * H i j * B j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  calc
    functional x =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          B i k * H i j * B j k := hfunctional
    _ = Matrix.trace (Bᵀ * H * B) := htrace.symm
    _ = Matrix.trace (B * Bᵀ * H) :=
      Matrix.trace_mul_cycle Bᵀ H B
    _ = Matrix.trace (H * (B * Bᵀ)) := by
      rw [Matrix.trace_mul_comm (B * Bᵀ) H]
    _ = Matrix.trace
        (integralGram n *
          (((chebEvalMatrix x)ᵀ * chebEvalMatrix x)⁻¹)) := by
      dsimp only [H, B, A]
      rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]

end

end InterpolationTrace

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_InterpolationTrace

section Assembled_Erdos1131Asymptotic_ChebyshevResolvent
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  



   
                                                             

                                                                           
                                                                  

                          

                                                                              
                                                                              
                                                                     
  

open scoped BigOperators

namespace Erdos1131Asymptotic.ChebyshevResolvent

open ChebyshevBound

noncomputable section

def chebDEntry (N i : ℕ) : ℝ :=
  if i = 0 then 2 else if i = N then 7 / 6 else 1

def chebD (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i => chebDEntry N i

def modelGram (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ((N : ℝ) / 2) • chebD N + chebK N

theorem chebDEntry_mul_chebDInvEntry
    {N : ℕ} (hN : 0 < N) (i : ℕ) :
    chebDEntry N i * chebDInvEntry N i = 1 := by
  by_cases hi0 : i = 0
  · simp [chebDEntry, chebDInvEntry, hi0]
  · by_cases hiN : i = N
    · subst i
      simp [chebDEntry, chebDInvEntry, hN.ne']
    · simp [chebDEntry, chebDInvEntry, hi0, hiN]

theorem chebD_mul_chebDInv
    {N : ℕ} (hN : 0 < N) :
    chebD N * chebDInv N = 1 := by
  rw [chebD, chebDInv, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [chebDEntry_mul_chebDInvEntry hN]
  · simp [hij]

theorem chebDInv_mul_chebD
    {N : ℕ} (hN : 0 < N) :
    chebDInv N * chebD N = 1 := by
  rw [chebD, chebDInv, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [mul_comm]
    exact chebDEntry_mul_chebDInvEntry hN i
  · simp [hij]

theorem modelGram_factor
    {N : ℕ} (hN : 0 < N) :
    modelGram N =
      (((N : ℝ) / 2) • chebD N) * (1 + chebY N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [modelGram, chebY, Matrix.mul_add, Matrix.mul_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    chebD_mul_chebDInv hN, Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

theorem scaledChebD_mul_scaledChebDInv
    {N : ℕ} (hN : 0 < N) :
    (((N : ℝ) / 2) • chebD N) *
        ((2 / (N : ℝ)) • chebDInv N) = 1 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Matrix.smul_mul, Matrix.mul_smul, chebD_mul_chebDInv hN]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> field_simp

theorem inv_scaledChebD
    {N : ℕ} (hN : 0 < N) :
    (((N : ℝ) / 2) • chebD N)⁻¹ =
      (2 / (N : ℝ)) • chebDInv N :=
  Matrix.inv_eq_right_inv (scaledChebD_mul_scaledChebDInv hN)

theorem isUnit_one_add_chebY_of_modelGram
    {N : ℕ} (hN : 0 < N)
    (hunit : IsUnit (modelGram N).det) :
    IsUnit (1 + chebY N).det := by
  have hne : (modelGram N).det ≠ 0 := by
    simpa only [isUnit_iff_ne_zero] using hunit
  rw [modelGram_factor hN, Matrix.det_mul] at hne
  have hright : (1 + chebY N).det ≠ 0 := fun h =>
    hne (by simp [h])
  simpa only [isUnit_iff_ne_zero] using hright

theorem chebZ_second_order
    {N : ℕ} (hunit : IsUnit (1 + chebY N).det) :
    chebZ N = 1 - chebY N +
      chebY N * chebY N * chebZ N := by
  have hfirst := chebZ_eq_one_sub_mul hunit
  calc
    chebZ N = 1 - chebY N * chebZ N := hfirst
    _ = 1 - chebY N * (1 - chebY N * chebZ N) := by
      exact congrArg (fun Z => 1 - chebY N * Z) hfirst
    _ = 1 - chebY N + chebY N * chebY N * chebZ N := by
      noncomm_ring

theorem inv_modelGram
    {N : ℕ} (hN : 0 < N) :
    (modelGram N)⁻¹ =
      chebZ N * ((2 / (N : ℝ)) • chebDInv N) := by
  rw [modelGram_factor hN, Matrix.mul_inv_rev, inv_scaledChebD hN, chebZ]

theorem chebY_mul_scaledChebDInv
    {N : ℕ} (hN : 0 < N) :
    chebY N * ((2 / (N : ℝ)) • chebDInv N) =
      (4 / (N : ℝ) ^ 2) •
        (chebDInv N * chebK N * chebDInv N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [chebY, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem inv_modelGram_second_order
    {N : ℕ} (hN : 0 < N)
    (hunit : IsUnit (modelGram N).det) :
    (modelGram N)⁻¹ =
      (2 / (N : ℝ)) • chebDInv N -
        (4 / (N : ℝ) ^ 2) •
          (chebDInv N * chebK N * chebDInv N) +
        chebInverseRemainder N := by
  have hunitY := isUnit_one_add_chebY_of_modelGram hN hunit
  rw [inv_modelGram hN, chebZ_second_order hunitY]
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    chebY_mul_scaledChebDInv hN]
  simp only [chebInverseRemainder, Matrix.mul_assoc]

end

end Erdos1131Asymptotic.ChebyshevResolvent

end Assembled_Erdos1131Asymptotic_ChebyshevResolvent

section Assembled_Erdos1131Asymptotic_ChebyshevGram
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  





   
                                                            

                                                                        
                                                                  
                   
  

open scoped BigOperators Matrix

namespace Erdos1131Asymptotic.ChebyshevGram

open Polynomial Polynomial.Chebyshev
open ChebyshevBound ChebyshevResolvent InterpolationTrace

noncomputable section

                                                                          
                                                
theorem two_mul_eval_T_mul_eval_T_nat
    (a b : ℕ) (x : ℝ) :
    2 * (T ℝ (a : ℤ)).eval x * (T ℝ (b : ℤ)).eval x =
      (T ℝ ((a + b : ℕ) : ℤ)).eval x +
        (T ℝ ((a.dist b : ℕ) : ℤ)).eval x := by
  rcases le_total b a with hba | hab
  · have h := congrArg (fun p : ℝ[X] => p.eval x)
      (T_mul_T ℝ (a : ℤ) (b : ℤ))
    have hsub : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by
      exact (Nat.cast_sub hba).symm
    rw [hsub] at h
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    simpa only [eval_add, eval_mul, eval_ofNat, Nat.cast_add,
      mul_assoc] using h
  · have h := congrArg (fun p : ℝ[X] => p.eval x)
      (T_mul_T ℝ (b : ℤ) (a : ℤ))
    have hsub : (b : ℤ) - (a : ℤ) = ((b - a : ℕ) : ℤ) := by
      exact (Nat.cast_sub hab).symm
    rw [hsub] at h
    rw [Nat.dist_eq_sub_of_le hab]
    simpa only [eval_add, eval_mul, eval_ofNat, Nat.cast_add,
      mul_assoc, add_comm, mul_comm, add_left_comm, mul_left_comm] using h

                                                                         
                                                                       
theorem two_mul_chebEvalGram_apply
    {n : ℕ} (x : Fin n ↪ ℝ) (j k : Fin n) :
    2 * ((chebEvalMatrix x)ᵀ * chebEvalMatrix x) j k =
      (∑ i : Fin n,
          (T ℝ ((j.val + k.val : ℕ) : ℤ)).eval (x i)) +
        ∑ i : Fin n,
          (T ℝ ((j.val.dist k.val : ℕ) : ℤ)).eval (x i) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, chebEvalMatrix]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_assoc] using
    two_mul_eval_T_mul_eval_T_nat j.val k.val (x i)

                                                               
private theorem odd_add_of_not_sameParity
    {a b : ℕ} (h : ¬SameParity a b) :
    Odd (a + b) := by
  rw [Nat.odd_iff]
  unfold SameParity at h
  omega

private theorem odd_dist_of_not_sameParity
    {a b : ℕ} (h : ¬SameParity a b) :
    Odd (a.dist b) := by
  rw [Nat.odd_iff]
  unfold SameParity at h
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    omega

                                                                           
                                                                            
                       
theorem evalGram_eq_modelGram_of_rootSums
    {N : ℕ} (hN : 6 ≤ N) (x : Fin (N + 1) ↪ ℝ)
    (hzero :
      (∑ i : Fin (N + 1), (T ℝ (0 : ℤ)).eval (x i)) =
        (N + 1 : ℕ))
    (hodd :
      ∀ m : ℕ, m ≤ 2 * N → Odd m →
        (∑ i : Fin (N + 1), (T ℝ (m : ℤ)).eval (x i)) = 0)
    (heven :
      ∀ r : ℕ, 1 ≤ r → r ≤ N - 1 →
        (∑ i : Fin (N + 1), (T ℝ ((2 * r : ℕ) : ℤ)).eval (x i)) =
          (1 / 6 : ℝ) ^ r)
    (htop :
      (∑ i : Fin (N + 1),
          (T ℝ ((2 * N : ℕ) : ℤ)).eval (x i)) =
        (1 / 6 : ℝ) ^ N + (N : ℝ) / 6) :
    (chebEvalMatrix x)ᵀ * chebEvalMatrix x = modelGram N := by
  ext j k
  have htwo := two_mul_chebEvalGram_apply x j k
  have hjN : j.val ≤ N := by omega
  have hkN : k.val ≤ N := by omega
  by_cases hpar : SameParity j.val k.val
  · have hsum_even : Even (j.val + k.val) :=
      (even_add_iff_sameParity j.val k.val).mpr hpar
    have hdist_even : Even (j.val.dist k.val) := by
      refine ⟨j.val.dist k.val / 2, ?_⟩
      have hhalf := two_mul_half_dist_of_sameParity hpar
      omega
    by_cases hjk : j = k
    · subst k
      by_cases hj0 : j.val = 0
      · have hsum0 : j.val + j.val = 0 := by omega
        have hdist0 : j.val.dist j.val = 0 := Nat.dist_self _
        rw [hsum0, hdist0] at htwo
        norm_num only [Nat.cast_zero] at htwo
        rw [hzero] at htwo
        simp only [modelGram, chebD, chebK, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
          if_pos hpar]
        simp [chebDEntry, hj0]
        norm_num at htwo ⊢
        linarith
      · by_cases hjNtop : j.val = N
        · have hsumtop : j.val + j.val = 2 * N := by omega
          have hhalfN : (N + N) / 2 = N := by omega
          have hN0 : N ≠ 0 := by omega
          have hdist0 : j.val.dist j.val = 0 := Nat.dist_self _
          rw [hsumtop, hdist0, htop] at htwo
          norm_num only [Nat.cast_zero] at htwo
          rw [hzero] at htwo
          simp only [modelGram, chebD, chebK, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            if_pos hpar]
          simp [chebDEntry, hjNtop, hN0, hhalfN]
          rw [one_div_pow] at htwo
          norm_num at htwo ⊢
          linarith
        · have hjpos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
          have hjbelow : j.val ≤ N - 1 := by omega
          have hhalf : (j.val + j.val) / 2 = j.val := by omega
          have hsum :
              j.val + j.val = 2 * j.val := by omega
          have hdist0 : j.val.dist j.val = 0 := Nat.dist_self _
          rw [hsum, hdist0, heven j.val hjpos hjbelow] at htwo
          norm_num only [Nat.cast_zero] at htwo
          rw [hzero] at htwo
          simp only [modelGram, chebD, chebK, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            if_pos hpar]
          simp [chebDEntry, hj0, hjNtop, hhalf]
          rw [one_div_pow] at htwo
          norm_num at htwo ⊢
          linarith
    · have hsum_pos : 1 ≤ (j.val + k.val) / 2 := by
        have hneval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        have hhalf :=
          two_mul_half_add_of_sameParity hpar
        omega
      have hsum_below : (j.val + k.val) / 2 ≤ N - 1 := by
        have hhalf := two_mul_half_add_of_sameParity hpar
        have hnotTop : ¬(j.val = N ∧ k.val = N) := by
          rintro ⟨hj, hk⟩
          apply hjk
          exact Fin.ext (hj.trans hk.symm)
        omega
      have hdist_pos : 1 ≤ j.val.dist k.val / 2 := by
        have hhalf := two_mul_half_dist_of_sameParity hpar
        have hneval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        have hdistne : j.val.dist k.val ≠ 0 := by
          intro hd
          rcases le_total j.val k.val with hjk' | hkj'
          · rw [Nat.dist_eq_sub_of_le hjk'] at hd
            omega
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hkj'] at hd
            omega
        omega
      have hdist_below : j.val.dist k.val / 2 ≤ N - 1 := by
        have hhalf := two_mul_half_dist_of_sameParity hpar
        have hdist_le : j.val.dist k.val ≤ N := by
          rcases le_total j.val k.val with hjk' | hkj'
          · rw [Nat.dist_eq_sub_of_le hjk']
            omega
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hkj']
            omega
        omega
      have hsum :
          j.val + k.val = 2 * ((j.val + k.val) / 2) :=
        (two_mul_half_add_of_sameParity hpar).symm
      have hdist :
          j.val.dist k.val = 2 * (j.val.dist k.val / 2) :=
        (two_mul_half_dist_of_sameParity hpar).symm
      rw [hsum, hdist,
        heven _ hsum_pos hsum_below,
        heven _ hdist_pos hdist_below] at htwo
      simp only [modelGram, chebD, chebK, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, if_neg hjk, if_pos hpar]
      norm_num at htwo ⊢
      linarith
  · have hjk : j ≠ k := by
      intro h
      subst k
      exact hpar rfl
    have hsum_le : j.val + k.val ≤ 2 * N := by omega
    have hdist_le : j.val.dist k.val ≤ 2 * N := by
      rcases le_total j.val k.val with hjk' | hkj'
      · rw [Nat.dist_eq_sub_of_le hjk']
        omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hkj']
        omega
    rw [hodd _ hsum_le (odd_add_of_not_sameParity hpar),
      hodd _ hdist_le (odd_dist_of_not_sameParity hpar)] at htwo
    simp only [modelGram, chebD, chebK, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, if_neg hjk, if_neg hpar]
    linarith

                                                                          
                                                          
theorem chebEvalGram_eq_modelGram
    {N : ℕ} (hN : 6 ≤ N) :
    let hn : 2 ≤ N + 1 := by omega
    (chebEvalMatrix (chebNodes (N + 1) hn))ᵀ *
        chebEvalMatrix (chebNodes (N + 1) hn) = modelGram N := by
  let hn : 2 ≤ N + 1 := by omega
  apply evalGram_eq_modelGram_of_rootSums hN
    (chebNodes (N + 1) hn)
  · simp [T_zero]
  · intro m hm hodd
    exact sum_chebNodes_T_of_odd hn (by omega) hodd
  · intro r hrpos hrmax
    have h := sum_chebNodes_T_even (n := N + 1) (r := r) hn (by omega)
    rw [if_neg (Nat.ne_of_gt hrpos)] at h
    exact h
  · have h := sum_chebNodes_T_top (n := N + 1) hn
    simpa [show N + 1 - 1 = N by omega] using h

                                                                       
                                              
theorem modelGram_det_isUnit_of_evalGram_eq
    {N : ℕ} (x : Fin (N + 1) ↪ ℝ)
    (hgram :
      (chebEvalMatrix x)ᵀ * chebEvalMatrix x = modelGram N) :
    IsUnit (modelGram N).det := by
  rw [← hgram, Matrix.det_mul, Matrix.det_transpose]
  exact (chebEvalMatrix_isUnit_det x).mul
    (chebEvalMatrix_isUnit_det x)

                                                                   
theorem modelGram_det_isUnit
    {N : ℕ} (hN : 6 ≤ N) :
    IsUnit (modelGram N).det := by
  let hn : 2 ≤ N + 1 := by omega
  apply modelGram_det_isUnit_of_evalGram_eq
    (chebNodes (N + 1) hn)
  exact chebEvalGram_eq_modelGram hN

                                                                          
                     
theorem functional_eq_modelTrace_of_evalGram_eq
    {N : ℕ} (x : Fin (N + 1) ↪ ℝ)
    (hgram :
      (chebEvalMatrix x)ᵀ * chebEvalMatrix x = modelGram N) :
    functional x =
      Matrix.trace (chebH N * (modelGram N)⁻¹) := by
  rw [functional_eq_trace, integralGram_eq_chebH, hgram]

                                                                            
         
theorem functional_chebNodes_eq_modelTrace
    {N : ℕ} (hN : 6 ≤ N) :
    let hn : 2 ≤ N + 1 := by omega
    functional (chebNodes (N + 1) hn) =
      Matrix.trace (chebH N * (modelGram N)⁻¹) := by
  let hn : 2 ≤ N + 1 := by omega
  apply functional_eq_modelTrace_of_evalGram_eq
    (chebNodes (N + 1) hn)
  exact chebEvalGram_eq_modelGram hN

end

end Erdos1131Asymptotic.ChebyshevGram

end Assembled_Erdos1131Asymptotic_ChebyshevGram

section Assembled_Erdos1131Asymptotic_FiniteComparison
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  



   
                                  

                                                                             
                                                                            
                                                                    
  

namespace Erdos1131Asymptotic.FiniteComparison

open ChebyshevBound ChebyshevResolvent

noncomputable section

theorem trace_modelGram_inv_decomposition
    {N : ℕ} (hN : 0 < N)
    (hunit : IsUnit (modelGram N).det) :
    Matrix.trace (chebH N * (modelGram N)⁻¹) =
      (2 / (N : ℝ)) *
          Matrix.trace (chebH N * chebDInv N) -
        (4 / (N : ℝ) ^ 2) *
          Matrix.trace
            (chebH N * (chebDInv N * chebK N * chebDInv N)) +
        Matrix.trace (chebH N * chebInverseRemainder N) := by
  rw [inv_modelGram_second_order hN hunit]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

                                                                          
                                                                     
theorem trace_modelGram_inv_le
    {N : ℕ} (hN : 6 ≤ N)
    (hK : RowBound (chebK N) (13 / 10))
    (hunit : IsUnit (modelGram N).det)
    (hfirstOrder :
      (13 : ℝ) * N / 30 - 13 ≤
        Matrix.trace
          (chebH N * (chebDInv N * chebK N * chebDInv N))) :
    Matrix.trace (chebH N * (modelGram N)⁻¹) ≤
      2 - 107 / (105 * (N : ℝ)) + 118 / (N : ℝ) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hA := trace_chebH_mul_chebDInv_le hNpos
  have hunitY := isUnit_one_add_chebY_of_modelGram hNpos hunit
  have hE := abs_trace_chebH_inverseRemainder_le hN hK hunitY
  have hE' :
      Matrix.trace (chebH N * chebInverseRemainder N) ≤
        64 / (N : ℝ) ^ 2 :=
    (le_abs_self _).trans hE
  rw [trace_modelGram_inv_decomposition hNpos hunit]
  calc
    (2 / (N : ℝ)) *
          Matrix.trace (chebH N * chebDInv N) -
        (4 / (N : ℝ) ^ 2) *
          Matrix.trace
            (chebH N * (chebDInv N * chebK N * chebDInv N)) +
        Matrix.trace (chebH N * chebInverseRemainder N)
        ≤ (2 / (N : ℝ)) *
              ((N : ℝ) + 5 / 14 + 1 / N) -
            (4 / (N : ℝ) ^ 2) *
              ((13 : ℝ) * N / 30 - 13) +
            64 / (N : ℝ) ^ 2 := by
      have htwo : 0 ≤ (2 : ℝ) / N := by positivity
      have hfour : 0 ≤ (4 : ℝ) / N ^ 2 := by positivity
      gcongr
    _ = 2 - 107 / (105 * (N : ℝ)) + 118 / (N : ℝ) ^ 2 := by
      field_simp
      ring

end

end Erdos1131Asymptotic.FiniteComparison

end Assembled_Erdos1131Asymptotic_FiniteComparison

section Assembled_Erdos1131Asymptotic_Main
  
                                               
                                                           
                                                                             
                                                                            
                                                                                
  






   
                    

                                                                  
                  

                               

                                                                        
                       
  

namespace Erdos1131Asymptotic

open ChebyshevBound ChebyshevFirstOrder ChebyshevGram FiniteComparison
open Filter

noncomputable section

                                                                      
                     
theorem functional_chebNodes_le
    {N : ℕ} (hN : 6 ≤ N) :
    let hn : 2 ≤ N + 1 := by omega
    functional (chebNodes (N + 1) hn) ≤
      2 - 107 / (105 * (N : ℝ)) + 118 / (N : ℝ) ^ 2 := by
  let hn : 2 ≤ N + 1 := by omega
  dsimp only
  rw [functional_chebNodes_eq_modelTrace hN]
  exact trace_modelGram_inv_le hN
    (rowBound_chebK N)
    (modelGram_det_isUnit hN)
    (trace_firstOrder_lower_bound hN)

                                                                      
                                                  
theorem eventual_cheb_comparison :
    ∀ᶠ N : ℕ in atTop,
      ∃ x : Fin (N + 1) ↪ ℝ,
        Admissible x ∧
          (106 : ℝ) / 105 ≤
            ((N + 1 : ℕ) : ℝ) * (2 - functional x) := by
  filter_upwards [eventually_ge_atTop 24780] with N hN
  let hn : 2 ≤ N + 1 := by omega
  refine ⟨chebNodes (N + 1) hn, chebNodes_admissible hn, ?_⟩
  apply scaled_comparison_of_functional_le hN
  exact functional_chebNodes_le (by omega)

                                                                     
theorem eventually_scaledDefect_ge :
    ∀ᶠ N : ℕ in atTop, (106 : ℝ) / 105 ≤ scaledDefect N := by
  filter_upwards [eventual_cheb_comparison] with N hN
  obtain ⟨x, hx, hcomparison⟩ := hN
  exact scaledDefect_ge_of_comparison x hx hcomparison

                                               
theorem not_erdos_1131 :
    ¬ Tendsto scaledDefect atTop (nhds 1) :=
  not_erdos_1131_of_eventual_comparison eventual_cheb_comparison

end

end Erdos1131Asymptotic

end Assembled_Erdos1131Asymptotic_Main

section Assembled_Submission



   
                                           

                                                                      
                                                                              
                                                                       
  

open Filter
open scoped Topology

namespace Erdos1131Submission

theorem energy_eq_reference_functional {n : ℕ} (nodes : Fin n ↪ ℝ) :
    Erdos1131.energy (nodes : Fin n → ℝ) =
      Erdos1131Asymptotic.functional nodes := rfl

theorem attainable_values_eq_reference (n : ℕ) :
    {v : ℝ | ∃ nodes : Fin n → ℝ,
      Erdos1131.Admissible nodes ∧ Erdos1131.energy nodes = v} =
      Erdos1131Asymptotic.values n := by
  ext v
  change (∃ nodes : Fin n → ℝ,
    Erdos1131.Admissible nodes ∧ Erdos1131.energy nodes = v) ↔
    ∃ nodes : Fin n ↪ ℝ,
      Erdos1131Asymptotic.Admissible nodes ∧ Erdos1131Asymptotic.functional nodes = v
  constructor
  · rintro ⟨nodes, hnodes, hvalue⟩
    exact ⟨⟨nodes, hnodes.1⟩, hnodes.2, hvalue⟩
  · rintro ⟨nodes, hnodes, hvalue⟩
    exact ⟨nodes, ⟨nodes.injective, hnodes⟩, hvalue⟩

theorem minimum_eq_reference (n : ℕ) :
    Erdos1131.minimum n = Erdos1131Asymptotic.M n := by
  unfold Erdos1131.minimum Erdos1131Asymptotic.M
  rw [attainable_values_eq_reference]

noncomputable def scaledDefect (n : ℕ) : ℝ :=
  (n : ℝ) * (2 - Erdos1131.minimum n)

theorem shifted_scaledDefect_eq_reference :
    (fun n : ℕ => scaledDefect (n + 1)) = Erdos1131Asymptotic.scaledDefect := by
  funext n
  simp only [scaledDefect, Erdos1131Asymptotic.scaledDefect, minimum_eq_reference]

theorem asymptotic_coefficient_one_false :
    ¬ Tendsto scaledDefect atTop (nhds 1) := by
  intro hlimit
  have hshift : Tendsto (fun n : ℕ => scaledDefect (n + 1)) atTop (nhds 1) :=
    hlimit.comp (tendsto_add_atTop_nat 1)
  rw [shifted_scaledDefect_eq_reference] at hshift
  exact Erdos1131Asymptotic.not_erdos_1131 hshift

theorem complete_problem :
    (∀ (n : ℕ) (hn : 0 < n),
      ∃ nodes : Fin n → ℝ,
        Erdos1131.Admissible nodes ∧
        Erdos1131.energy nodes = Erdos1131.algebraicMinimum n hn ∧
        ∀ other : Fin n → ℝ, Erdos1131.Admissible other →
          Erdos1131.algebraicMinimum n hn ≤ Erdos1131.energy other) ∧
      ¬ Tendsto scaledDefect atTop (nhds 1) :=
  ⟨Erdos1131.erdos1131_solution, asymptotic_coefficient_one_false⟩

end Erdos1131Submission





end Assembled_Submission

section Assembled_Challenge


   
                                      

                                                                              
                                                                         
                                                       
  

open Filter
open scoped BigOperators Topology

namespace OriginalProblem1131

def admissible {n : ℕ} (nodes : Fin n → ℝ) : Prop :=
  Function.Injective nodes ∧ ∀ i, -1 ≤ nodes i ∧ nodes i ≤ 1

noncomputable def cardinal {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (t - nodes j) / (nodes i - nodes j)

noncomputable def integral {n : ℕ} (nodes : Fin n → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ∑ i : Fin n, cardinal nodes i t ^ 2

noncomputable def infimum (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ nodes : Fin n → ℝ, admissible nodes ∧ integral nodes = v}

theorem admissible_eq {n : ℕ} (nodes : Fin n → ℝ) :
    admissible nodes = Erdos1131.Admissible nodes := rfl

theorem integral_eq {n : ℕ} (nodes : Fin n → ℝ) :
    integral nodes = Erdos1131.energy nodes := by
  simp only [integral, Erdos1131.energy, Erdos1131.squareSum,
    Erdos1131.cardinal_eq_product, cardinal]

theorem infimum_eq (n : ℕ) : infimum n = Erdos1131.minimum n := by
  simp only [infimum, Erdos1131.minimum, admissible_eq, integral_eq]

theorem exact_original (n : ℕ) (hn : 0 < n) :
    ∃ nodes : Fin n → ℝ,
      admissible nodes ∧ integral nodes = Erdos1131.algebraicMinimum n hn ∧
      ∀ other : Fin n → ℝ, admissible other →
        Erdos1131.algebraicMinimum n hn ≤ integral other := by
  simpa only [admissible_eq, integral_eq] using Erdos1131.erdos1131_solution n hn

theorem asymptotic_original :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - infimum n)) atTop (nhds 1) := by
  simp only [infimum_eq]
  exact Erdos1131Submission.asymptotic_coefficient_one_false

theorem full_original_problem :
    (∀ (n : ℕ) (hn : 0 < n),
      ∃ nodes : Fin n → ℝ,
        admissible nodes ∧ integral nodes = Erdos1131.algebraicMinimum n hn ∧
        ∀ other : Fin n → ℝ, admissible other →
          Erdos1131.algebraicMinimum n hn ≤ integral other) ∧
      ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - infimum n)) atTop (nhds 1) :=
  ⟨exact_original, asymptotic_original⟩

end OriginalProblem1131





end Assembled_Challenge

section AssemblyFrozenEnergyCandidate

namespace Frozen1131

open scoped BigOperators
open Erdos1131Asymptotic
open Erdos1131Asymptotic.ChebyshevBound
open Erdos1131Asymptotic.ChebyshevFirstOrder
open Erdos1131Asymptotic.ChebyshevGram
open Erdos1131Asymptotic.FiniteComparison


def energySet (n : ℕ) : Set ℝ :=
  {v | ∃ x : Fin n → ℝ,
    Function.Injective x ∧
    (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
    v = ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
      ((∏ j ∈ Finset.univ.erase i, (z - x j)) /
        ∏ j ∈ Finset.univ.erase i, (x i - x j)) ^ 2}

theorem admissible_iff {n : ℕ} (x : Fin n → ℝ) :
    Erdos1131.Admissible x ↔
      Function.Injective x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

theorem energy_eq_raw {n : ℕ} (x : Fin n → ℝ) :
    Erdos1131.energy x =
      ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
        ((∏ j ∈ Finset.univ.erase i, (z - x j)) /
          ∏ j ∈ Finset.univ.erase i, (x i - x j)) ^ 2 := by
  rw [← OriginalProblem1131.integral_eq]
  simp only [OriginalProblem1131.integral, OriginalProblem1131.cardinal,
    Finset.prod_div_distrib]


theorem energySet_eq_attainable (n : ℕ) :
    energySet n =
      {v | ∃ x : Fin n → ℝ,
        Erdos1131.Admissible x ∧ Erdos1131.energy x = v} := by
  ext v
  constructor
  · rintro ⟨x, hinj, hbounds, hv⟩
    exact ⟨x, (admissible_iff x).2 ⟨hinj, hbounds⟩,
      (energy_eq_raw x).trans hv.symm⟩
  · rintro ⟨x, hx, hv⟩
    rcases (admissible_iff x).1 hx with ⟨hinj, hbounds⟩
    exact ⟨x, hinj, hbounds, hv.symm.trans (energy_eq_raw x)⟩

theorem minimum_eq_sInf_energySet (n : ℕ) :
    Erdos1131.minimum n = sInf (energySet n) := by
  unfold Erdos1131.minimum
  rw [energySet_eq_attainable]

theorem minimum_le_energy {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : Erdos1131.Admissible x) :
    Erdos1131.minimum n ≤ Erdos1131.energy x := by
  rcases Erdos1131.erdos1131_solution n hn with
    ⟨witness, hwitness, hvalue, hlower⟩
  rw [Erdos1131.algebraicMinimum_eq_minimum n hn] at hlower
  exact hlower x hx

theorem minimum_mem_energySet (n : ℕ) (hn : 0 < n) :
    Erdos1131.minimum n ∈ energySet n := by
  rcases Erdos1131.erdos1131_solution n hn with
    ⟨x, hx, hvalue, hlower⟩
  refine ⟨x, hx.1, hx.2, ?_⟩
  calc
    Erdos1131.minimum n = Erdos1131.algebraicMinimum n hn :=
      (Erdos1131.algebraicMinimum_eq_minimum n hn).symm
    _ = Erdos1131.energy x := hvalue.symm
    _ = _ := energy_eq_raw x


theorem isLeast_minimum (n : ℕ) (hn : 0 < n) :
    IsLeast (energySet n) (Erdos1131.minimum n) := by
  refine ⟨minimum_mem_energySet n hn, ?_⟩
  intro v hv
  rw [energySet_eq_attainable] at hv
  rcases hv with ⟨x, hx, hvalue⟩
  calc
    Erdos1131.minimum n ≤ Erdos1131.energy x := minimum_le_energy hn hx
    _ = v := hvalue

theorem minimum_attained (n : ℕ) (hn : 0 < n) :
    ∃ x : Fin n → ℝ,
      Erdos1131.Admissible x ∧
      Erdos1131.energy x = Erdos1131.minimum n := by
  rcases Erdos1131.erdos1131_solution n hn with
    ⟨x, hx, hvalue, hlower⟩
  refine ⟨x, hx, ?_⟩
  calc
    Erdos1131.energy x = Erdos1131.algebraicMinimum n hn := hvalue
    _ = Erdos1131.minimum n := Erdos1131.algebraicMinimum_eq_minimum n hn

theorem minimum_one : Erdos1131.minimum 1 = 2 := by
  exact Erdos1131.minimum_one

theorem admissible_of_asymptotic {n : ℕ} (x : Fin n ↪ ℝ)
    (hx : Erdos1131Asymptotic.Admissible x) :
    Erdos1131.Admissible (x : Fin n → ℝ) :=
  ⟨x.injective, hx⟩

theorem energy_coe_eq_functional {n : ℕ} (x : Fin n ↪ ℝ) :
    Erdos1131.energy (x : Fin n → ℝ) =
      Erdos1131Asymptotic.functional x :=
  rfl

theorem scaledDefect_succ_ge_24780 {N : ℕ} (hN : 24780 ≤ N) :
    (106 : ℝ) / 105 ≤
      ((N + 1 : ℕ) : ℝ) * (2 - Erdos1131.minimum (N + 1)) := by
  let hn : 2 ≤ N + 1 := by omega
  let x : Fin (N + 1) ↪ ℝ := chebNodes (N + 1) hn
  have hx : Erdos1131Asymptotic.Admissible x :=
    chebNodes_admissible hn
  have hxE : Erdos1131.Admissible (x : Fin (N + 1) → ℝ) :=
    admissible_of_asymptotic x hx
  have hminE :
      Erdos1131.minimum (N + 1) ≤
        Erdos1131.energy (x : Fin (N + 1) → ℝ) :=
    minimum_le_energy (n := N + 1)
      (x := (x : Fin (N + 1) → ℝ)) (by omega) hxE
  have hmin :
      Erdos1131.minimum (N + 1) ≤
        Erdos1131Asymptotic.functional x := by
    simpa only [energy_coe_eq_functional] using hminE
  have hfun :
      Erdos1131Asymptotic.functional x ≤
        2 - 107 / (105 * (N : ℝ)) + 118 / (N : ℝ) ^ 2 :=
    Erdos1131Asymptotic.functional_chebNodes_le (by omega)
  have hpoint :
      (106 : ℝ) / 105 ≤
        ((N + 1 : ℕ) : ℝ) * (2 - Erdos1131Asymptotic.functional x) := by
    apply scaled_comparison_of_functional_le hN
    exact hfun
  have hfactor : 0 ≤ ((N + 1 : ℕ) : ℝ) := by positivity
  have hsub :
      2 - Erdos1131Asymptotic.functional x ≤
        2 - Erdos1131.minimum (N + 1) := by
    linarith
  have hdefect :
      ((N + 1 : ℕ) : ℝ) * (2 - Erdos1131Asymptotic.functional x) ≤
        ((N + 1 : ℕ) : ℝ) * (2 - Erdos1131.minimum (N + 1)) :=
    mul_le_mul_of_nonneg_left hsub hfactor
  exact hpoint.trans hdefect


theorem scaledDefect_ge_24781 {n : ℕ} (hn : 24781 ≤ n) :
    (106 : ℝ) / 105 ≤
      (n : ℝ) * (2 - Erdos1131.minimum n) := by
  obtain ⟨N, hEq⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  subst n
  exact scaledDefect_succ_ge_24780 (by omega)

theorem submission_scaledDefect_ge_24781 {n : ℕ} (hn : 24781 ≤ n) :
    (106 : ℝ) / 105 ≤ Erdos1131Submission.scaledDefect n := by
  simpa only [Erdos1131Submission.scaledDefect] using
    scaledDefect_ge_24781 hn

end Frozen1131

end AssemblyFrozenEnergyCandidate

section AssemblyFrozenMatrixCandidate

namespace Frozen1131

open scoped BigOperators Polynomial

noncomputable section


abbrev FR (k : ℕ) : Type :=
  MvPolynomial (Fin k) ℝ


def frozenDegree (k : ℕ) : ℕ :=
  2 * (k + 1) * k

def frozenU (k : ℕ) (i : Fin k) : FR k :=
  MvPolynomial.X i

def frozenT (k : ℕ) : FR k :=
  ∑ i : Fin k, frozenU k i ^ 2

def frozenY (k : ℕ) (j : Fin (k + 1)) : FR k :=
  -frozenT k +
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val),
      frozenU k i ^ 2

def frozenPairs (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def frozenD (k : ℕ) : FR k :=
  (∏ p ∈ frozenPairs k, (frozenY k p.2 - frozenY k p.1)) ^ 2

def frozenReplaceNode (k : ℕ) (i j : Fin (k + 1)) :
    Polynomial (FR k) :=
  if j = i then
    Polynomial.C (frozenT k) * Polynomial.X
  else
    Polynomial.C (frozenY k j)

def frozenMoment (k : ℕ) (p : Polynomial (FR k)) : FR k :=
  ∑ j ∈ p.support,
    p.coeff j *
      MvPolynomial.C
        (if Even j then (2 : ℝ) / (j + 1) else 0)

def frozenN (k : ℕ) : FR k :=
  ∑ i : Fin (k + 1),
    frozenMoment k
      ((∏ p ∈ frozenPairs k,
        (frozenReplaceNode k i p.2 -
          frozenReplaceNode k i p.1)) ^ 2)

def frozenQ (k : ℕ) (t : ℝ) : FR k :=
  frozenN k - MvPolynomial.C t * frozenD k +
    ∑ i : Fin k, frozenU k i ^ (frozenDegree k + 2)

def frozenJ (k : ℕ) (t : ℝ) : Ideal (FR k) :=
  Ideal.span
    (Set.range fun i : Fin k => MvPolynomial.pderiv i (frozenQ k t))

abbrev FrozenIdx (k : ℕ) : Type :=
  Fin k → Fin (frozenDegree k + 1)

def frozenMon (k : ℕ) (a : FrozenIdx k) : FR k :=
  ∏ i : Fin k, frozenU k i ^ (a i).val

def frozenH (k : ℕ) (t : ℝ) :
    Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
  fun a b =>
    Algebra.trace ℝ (FR k ⧸ frozenJ k t)
      (Ideal.Quotient.mk (frozenJ k t)
        (frozenMon k a * frozenMon k b))

def trOf (I : Ideal (FR k)) (f : FR k) : ℝ :=
  Algebra.trace ℝ (FR k ⧸ I) (Ideal.Quotient.mk I f)

theorem span_range_mul_unit
    {ι R : Type*} [CommRing R]
    (s : R) (hs : IsUnit s) (f : ι → R) :
    Ideal.span (Set.range fun i => s * f i) =
      Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hf :
        f i ∈ Ideal.span (Set.range f) :=
      Ideal.subset_span ⟨i, rfl⟩
    simpa [smul_eq_mul] using
      Submodule.smul_mem (Ideal.span (Set.range f)) s hf
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hs with ⟨u, rfl⟩
    have hfi :
        f i = (↑u⁻¹ : R) * ((↑u : R) * f i) := by
      calc
        f i = 1 * f i := (one_mul _).symm
        _ = ((↑u⁻¹ : R) * (↑u : R)) * f i := by
          rw [Units.inv_mul]
        _ = (↑u⁻¹ : R) * ((↑u : R) * f i) := by
          rw [mul_assoc]
    rw [hfi]
    have hg :
        (↑u : R) * f i ∈
          Ideal.span (Set.range fun j => (↑u : R) * f j) :=
      Ideal.subset_span ⟨i, rfl⟩
    simpa [smul_eq_mul] using
      Submodule.smul_mem
        (Ideal.span (Set.range fun j => (↑u : R) * f j))
        (↑u⁻¹ : R) hg


theorem isUnit_natCast_mvPolynomial
    (k n : ℕ) (hn : 0 < n) :
    IsUnit ((n : FR k)) := by
  have hnreal : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hreal : IsUnit ((n : ℝ)) :=
    isUnit_iff_ne_zero.mpr hnreal
  simpa only [map_natCast] using
    IsUnit.map (algebraMap ℝ (FR k)) hreal

def MomentMapGoal (k : ℕ) : Prop :=
  ∀ j : ℕ,
    algebraMap ℚ (FR k) (Erdos1131.moment j) =
      MvPolynomial.C
        (if Even j then (2 : ℝ) / (j + 1) else 0)


theorem frozenMoment_eq_coefficientMoment_of_map
    {k : ℕ}
    (hm : MomentMapGoal k)
    (p : Polynomial (FR k)) :
    frozenMoment k p = Erdos1131.coefficientMoment p := by
  simp only [frozenMoment, Erdos1131.coefficientMoment]
  refine Finset.sum_congr rfl ?_
  intro j _
  change
    p.coeff j *
        MvPolynomial.C
          (if Even j then (2 : ℝ) / (j + 1) else 0) =
      p.coeff j * algebraMap ℚ (FR k) (Erdos1131.moment j)
  rw [hm j]

theorem frozenDegree_eq_clearedDegree (k : ℕ) :
    frozenDegree k = Erdos1131.clearedDegree k := by
  simp [frozenDegree, Erdos1131.clearedDegree, Nat.mul_assoc]

def frozenIdxEquiv (k : ℕ) :
    FrozenIdx k ≃
      Erdos1131.BoundedIndex k (Erdos1131.clearedDegree k) :=
  Equiv.arrowCongr
    (Equiv.refl (Fin k))
    (finCongr
      (congrArg (fun b : ℕ => b + 1)
        (frozenDegree_eq_clearedDegree k)))

abbrev sourceTails (k : ℕ) (t : ℝ) :
    Fin k → FR k :=
  Erdos1131.specializedTails k (Erdos1131.specializeParameter t)

def GradientScaleGoal (k : ℕ) (t : ℝ) : Prop :=
  ∀ i : Fin k,
    MvPolynomial.pderiv i (frozenQ k t) =
      ((Erdos1131.clearedDegree k + 2 : ℕ) : FR k) *
        Erdos1131.MonomialReduction.relation
          (Erdos1131.clearedDegree k + 1)
          (sourceTails k t) i

theorem frozenJ_eq_relationIdeal_of_gradient
    {k : ℕ} {t : ℝ}
    (hscale : GradientScaleGoal k t) :
    frozenJ k t =
      Erdos1131.MonomialReduction.relationIdeal
        (Erdos1131.clearedDegree k + 1)
        (sourceTails k t) := by
  let s : FR k := ((Erdos1131.clearedDegree k + 2 : ℕ) : FR k)
  have hs : IsUnit s :=
    isUnit_natCast_mvPolynomial k
      (Erdos1131.clearedDegree k + 2)
      (by omega)
  have hfun :
      (fun i : Fin k => MvPolynomial.pderiv i (frozenQ k t)) =
      (fun i : Fin k =>
        s * Erdos1131.MonomialReduction.relation
          (Erdos1131.clearedDegree k + 1)
          (sourceTails k t) i) :=
    funext hscale
  calc
    frozenJ k t =
        Ideal.span
          (Set.range fun i : Fin k =>
            s * Erdos1131.MonomialReduction.relation
              (Erdos1131.clearedDegree k + 1)
              (sourceTails k t) i) := by
      simp only [frozenJ]
      rw [hfun]
    _ =
        Ideal.span
          (Set.range fun i : Fin k =>
            Erdos1131.MonomialReduction.relation
              (Erdos1131.clearedDegree k + 1)
              (sourceTails k t) i) :=
      span_range_mul_unit s hs _
    _ =
        Erdos1131.MonomialReduction.relationIdeal
          (Erdos1131.clearedDegree k + 1)
          (sourceTails k t) := by
      rfl

def MonomialGoal (k : ℕ) : Prop :=
  ∀ a b : FrozenIdx k,
    frozenMon k a * frozenMon k b =
      MvPolynomial.monomial
        (Erdos1131.boundedExponent (frozenIdxEquiv k a) +
          Erdos1131.boundedExponent (frozenIdxEquiv k b))
        1

theorem monomialGoal_of_frozenMon_eq_boundedMonomial
    {k : ℕ}
    (h :
      ∀ a : FrozenIdx k,
        frozenMon k a =
          Erdos1131.boundedMonomial (frozenIdxEquiv k a)) :
    MonomialGoal k := by
  intro a b
  rw [h a, h b]
  simp [Erdos1131.boundedMonomial, MvPolynomial.monomial_mul_monomial]

def reindexedSpecializedHermiteMatrix (k : ℕ) (t : ℝ) :
    Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
  fun a b =>
    Erdos1131.specializedHermiteMatrix k
      (Erdos1131.specializeParameter t)
      (frozenIdxEquiv k a)
      (frozenIdxEquiv k b)

theorem frozenH_eq_reindexedSpecializedHermiteMatrix
    {k : ℕ} {t : ℝ}
    (hJ :
      frozenJ k t =
        Erdos1131.MonomialReduction.relationIdeal
          (Erdos1131.clearedDegree k + 1)
          (sourceTails k t))
    (hmon : MonomialGoal k) :
    frozenH k t = reindexedSpecializedHermiteMatrix k t := by
  ext a b
  simp only [frozenH, reindexedSpecializedHermiteMatrix]
  change
    trOf (frozenJ k t) (frozenMon k a * frozenMon k b) =
      Erdos1131.specializedHermiteMatrix k
        (Erdos1131.specializeParameter t)
        (frozenIdxEquiv k a)
        (frozenIdxEquiv k b)
  calc
    trOf (frozenJ k t) (frozenMon k a * frozenMon k b) =
        trOf
          (Erdos1131.MonomialReduction.relationIdeal
            (Erdos1131.clearedDegree k + 1)
            (sourceTails k t))
          (frozenMon k a * frozenMon k b) :=
      congrArg
        (fun I : Ideal (FR k) =>
          trOf I (frozenMon k a * frozenMon k b))
        hJ
    _ =
        Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)
          (frozenIdxEquiv k a)
          (frozenIdxEquiv k b) := by
      rw [hmon a b]
      have hsrc :=
        Erdos1131.MonomialReduction.hermiteMatrix_apply
          (m := Erdos1131.clearedDegree k + 1)
          (hm := Nat.succ_pos _)
          (tails := sourceTails k t)
          (htails :=
            Erdos1131.specializedTails_lower k
              (Erdos1131.specializeParameter t))
          (a := frozenIdxEquiv k a)
          (b := frozenIdxEquiv k b)
      simpa [trOf, sourceTails, Erdos1131.specializedHermiteMatrix] using hsrc.symm

theorem trace_mk_normalForm
    {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (htails : Erdos1131.MonomialReduction.LowerDegree m tails)
    (p : MvPolynomial (Fin k) ℝ) :
    Algebra.trace ℝ
        (Erdos1131.MonomialReduction.RelationQuotient m tails)
        (Ideal.Quotient.mk
          (Erdos1131.MonomialReduction.relationIdeal m tails)
          (Erdos1131.MonomialReduction.normalForm tails htails p)) =
      Algebra.trace ℝ
        (Erdos1131.MonomialReduction.RelationQuotient m tails)
        (Ideal.Quotient.mk
          (Erdos1131.MonomialReduction.relationIdeal m tails)
          p) := by
  rw [Erdos1131.MonomialReduction.normalForm_quotient]

theorem trace_mk_normalMonomial
    {k m : ℕ}
    (tails : Fin k → MvPolynomial (Fin k) ℝ)
    (htails : Erdos1131.MonomialReduction.LowerDegree m tails)
    (a : Fin k →₀ ℕ) :
    Algebra.trace ℝ
        (Erdos1131.MonomialReduction.RelationQuotient m tails)
        (Ideal.Quotient.mk
          (Erdos1131.MonomialReduction.relationIdeal m tails)
          (Erdos1131.MonomialReduction.normalMonomial tails htails a)) =
      Algebra.trace ℝ
        (Erdos1131.MonomialReduction.RelationQuotient m tails)
        (Ideal.Quotient.mk
          (Erdos1131.MonomialReduction.relationIdeal m tails)
          (MvPolynomial.monomial a 1)) := by
  rw [Erdos1131.MonomialReduction.normalMonomial_quotient]

end

end Frozen1131

end AssemblyFrozenMatrixCandidate

section AssemblyFrozenPolynomialCandidate

open scoped BigOperators

namespace Frozen1131

noncomputable section


abbrev R (k : ℕ) : Type := MvPolynomial (Fin k) ℝ


def u (k : ℕ) (i : Fin k) : R k :=
  MvPolynomial.X i


def T (k : ℕ) : R k :=
  ∑ i : Fin k, u k i ^ 2


def Y (k : ℕ) (j : Fin (k + 1)) : R k :=
  -T k +
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), u k i ^ 2


def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2


def D (k : ℕ) : R k :=
  (∏ p ∈ pairs (k + 1), (Y k p.2 - Y k p.1)) ^ 2


def replaceNode (k : ℕ) (i j : Fin (k + 1)) : Polynomial (R k) :=
  if j = i then
    Polynomial.C (T k) * Polynomial.X
  else
    Polynomial.C (Y k j)


def moment {k : ℕ} (f : Polynomial (R k)) : R k :=
  ∑ j ∈ f.support,
    f.coeff j * MvPolynomial.C
      (if Even j then (2 : ℝ) / (j + 1) else 0)


def N (k : ℕ) : R k :=
  ∑ i : Fin (k + 1),
    moment
      ((∏ p ∈ pairs (k + 1),
        (replaceNode k i p.2 - replaceNode k i p.1)) ^ 2)


def d (k : ℕ) : ℕ :=
  2 * (k + 1) * k


def Q (k : ℕ) (t : ℝ) : R k :=
  N k - MvPolynomial.C t * D k +
    ∑ i : Fin k, u k i ^ (d k + 2)

theorem prod_orderedPairs {A : Type*} [CommRing A] {n : ℕ}
    (f : Fin n × Fin n → A) :
    (∏ p ∈ pairs n, f p) =
      ∏ i : Fin n,
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i), f (j, i) := by
  calc
    (∏ p ∈ pairs n, f p)
      = ∏ i : Fin n, ∏ j : Fin n,
          if i < j then f (i, j) else 1 := by
        rw [pairs, Finset.prod_filter, Fintype.prod_prod_type]
    _ = ∏ i : Fin n, ∏ j : Fin n,
          if j < i then f (j, i) else 1 := by
        rw [Finset.prod_comm]
    _ = ∏ i : Fin n,
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i), f (j, i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter]

theorem prod_orderedPairs_upper {A : Type*} [CommRing A] {n : ℕ}
    (f : Fin n × Fin n → A) :
    (∏ p ∈ pairs n, f p) =
      ∏ i : Fin n,
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (i, j) := by
  rw [pairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

theorem explicitVandermonde_eq_algebraicDelta
    {A : Type*} [CommRing A] {n : ℕ} (nodes : Fin n → A) :
    (∏ p ∈ pairs n, (nodes p.2 - nodes p.1)) =
      Erdos1131.algebraicDelta nodes := by
  rw [prod_orderedPairs_upper]
  have hi (i : Fin n) :
      Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    ext j
    simp
  simp_rw [hi]
  exact (Matrix.det_vandermonde nodes).symm

theorem T_eq_gapTotal (k : ℕ) :
    T k = Erdos1131.gapTotal (fun i : Fin k => MvPolynomial.X i) := by
  simp [T, u, Erdos1131.gapTotal]

theorem Y_eq_gapNodes (k : ℕ) :
    Y k =
      Erdos1131.gapNodes (fun i : Fin k => MvPolynomial.X i) := by
  funext j
  simp [Y, T, u, Erdos1131.gapNodes, Erdos1131.gapPrefix,
    Erdos1131.gapTotal]

theorem replaceNode_eq_update (k : ℕ) (i : Fin (k + 1)) :
    replaceNode k i =
      Function.update
        (fun j : Fin (k + 1) =>
          Polynomial.C
            (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q) j))
        i
        (Polynomial.C
            (Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q)) *
          Polynomial.X) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [replaceNode, ↓reduceIte, Function.update_self]
    rw [T_eq_gapTotal]
  · simp only [replaceNode, hji, ↓reduceIte, Function.update_of_ne hji]
    exact congrArg Polynomial.C (congrFun (Y_eq_gapNodes k) j)

theorem algebraMap_moment_eq (k : ℕ) (j : ℕ) :
    algebraMap ℚ (R k) (Erdos1131.moment j) =
      MvPolynomial.C
        (if Even j then (2 : ℝ) / (j + 1) else 0) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℝ (R k) (Erdos1131.moment j)]
  have halg : algebraMap ℝ (R k) = MvPolynomial.C := rfl
  rw [halg]
  change MvPolynomial.C ((Erdos1131.moment j : ℝ)) =
    MvPolynomial.C
      (if Even j then (2 : ℝ) / (j + 1) else 0)
  apply congrArg MvPolynomial.C
  by_cases h : Even j
  · simp only [h, ↓reduceIte]
    norm_cast
    simp [h, Erdos1131.moment]
    norm_num
  · simp only [h, ↓reduceIte]
    norm_cast
    simp [Erdos1131.moment]
    left
    have hodd : Odd j := Nat.not_even_iff_odd.mp h
    rw [pow_succ, hodd.neg_one_pow]
    norm_num

theorem coefficientMoment_eq_frozenMoment {k : ℕ}
    (p : Polynomial (R k)) :
    Erdos1131.coefficientMoment p = moment p := by
  change
    (∑ j ∈ p.support,
      p.coeff j * algebraMap ℚ (R k) (Erdos1131.moment j)) =
    ∑ j ∈ p.support,
      p.coeff j * MvPolynomial.C
        (if Even j then (2 : ℝ) / (j + 1) else 0)
  simp only [algebraMap_moment_eq]

theorem N_eq_encodingNumerator (k : ℕ) :
    N k =
      Erdos1131.encodingNumerator
        (Erdos1131.gapNodes (fun i : Fin k => MvPolynomial.X i))
        (Erdos1131.gapTotal (fun i : Fin k => MvPolynomial.X i)) := by
  unfold N Erdos1131.encodingNumerator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficientMoment_eq_frozenMoment]
  have hdelta :
      (∏ p ∈ pairs (k + 1),
        (replaceNode k i p.2 - replaceNode k i p.1)) =
      Erdos1131.algebraicDelta (A := Polynomial (R k))
        (Function.update
          (fun j : Fin (k + 1) =>
            (Polynomial.C
              (Erdos1131.gapNodes
                (fun q : Fin k => MvPolynomial.X q) j) :
              Polynomial (R k)))
          i
          (Polynomial.C
              (Erdos1131.gapTotal
                (fun q : Fin k => MvPolynomial.X q)) *
            Polynomial.X : Polynomial (R k))) := by
    rw [replaceNode_eq_update k i]
    exact explicitVandermonde_eq_algebraicDelta _
  rw [hdelta]

theorem numeratorPolynomial_aeval_variables (k : ℕ) :
    MvPolynomial.aeval
        (fun i : Fin k => (MvPolynomial.X i : R k))
        (Erdos1131.numeratorPolynomial k) =
      Erdos1131.encodingNumerator
        (Erdos1131.gapNodes
          (fun i : Fin k => (MvPolynomial.X i : R k)))
        (Erdos1131.gapTotal
          (fun i : Fin k => (MvPolynomial.X i : R k))) := by
  let φ : MvPolynomial (Fin k) ℚ →ₐ[ℚ] R k :=
    MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i)
  have hnodes :
      (fun j : Fin (k + 1) =>
        φ (Erdos1131.gapNodes
          (fun q : Fin k => MvPolynomial.X q) j)) =
      Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q) := by
    funext j
    change
      (MvPolynomial.aeval (fun q : Fin k => MvPolynomial.X q)).toRingHom
        (Erdos1131.gapNodes
          (fun q : Fin k => MvPolynomial.X q) j) =
      Erdos1131.gapNodes
        (fun q : Fin k => MvPolynomial.X q) j
    rw [Erdos1131.gapNodes_map]
    simp
  have hscale :
      φ (Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q)) =
      Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q) := by
    change
      (MvPolynomial.aeval (fun q : Fin k => MvPolynomial.X q)).toRingHom
        (Erdos1131.gapTotal
          (fun q : Fin k => MvPolynomial.X q)) =
      Erdos1131.gapTotal
        (fun q : Fin k => MvPolynomial.X q)
    rw [Erdos1131.gapTotal_map]
    simp
  change φ
      (Erdos1131.encodingNumerator
        (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))
        (Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q))) =
    Erdos1131.encodingNumerator
      (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))
      (Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q))
  have hmap :=
    Erdos1131.encodingNumerator_map φ
      (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))
      (Erdos1131.gapTotal (fun q : Fin k => MvPolynomial.X q))
  rw [hmap, hnodes, hscale]

theorem N_eq_numeratorPolynomial (k : ℕ) :
    N k =
      MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i)
        (Erdos1131.numeratorPolynomial k) := by
  rw [N_eq_encodingNumerator, numeratorPolynomial_aeval_variables]

theorem D_eq_encodingDenominator (k : ℕ) :
    D k =
      Erdos1131.encodingDenominator
        (Erdos1131.gapNodes (fun i : Fin k => MvPolynomial.X i)) := by
  unfold D Erdos1131.encodingDenominator
  rw [explicitVandermonde_eq_algebraicDelta, Y_eq_gapNodes]

theorem denominatorPolynomial_aeval_variables (k : ℕ) :
    MvPolynomial.aeval
        (fun i : Fin k => (MvPolynomial.X i : R k))
        (Erdos1131.denominatorPolynomial k) =
      Erdos1131.encodingDenominator
        (Erdos1131.gapNodes
          (fun i : Fin k => (MvPolynomial.X i : R k))) := by
  let φ : MvPolynomial (Fin k) ℚ →ₐ[ℚ] R k :=
    MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i)
  have hnodes :
      (fun j : Fin (k + 1) =>
        φ.toRingHom
          (Erdos1131.gapNodes
            (fun q : Fin k => MvPolynomial.X q) j)) =
      Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q) := by
    funext j
    change
      (MvPolynomial.aeval (fun q : Fin k => MvPolynomial.X q)).toRingHom
        (Erdos1131.gapNodes
          (fun q : Fin k => MvPolynomial.X q) j) =
      Erdos1131.gapNodes
        (fun q : Fin k => MvPolynomial.X q) j
    rw [Erdos1131.gapNodes_map]
    simp
  change φ.toRingHom
      (Erdos1131.encodingDenominator
        (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))) =
    Erdos1131.encodingDenominator
      (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))
  have hmap :=
    Erdos1131.encodingDenominator_map φ.toRingHom
      (Erdos1131.gapNodes (fun q : Fin k => MvPolynomial.X q))
  rw [hmap, hnodes]

theorem D_eq_denominatorPolynomial (k : ℕ) :
    D k =
      MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i)
        (Erdos1131.denominatorPolynomial k) := by
  rw [D_eq_encodingDenominator, denominatorPolynomial_aeval_variables]

theorem map_liftRationalCoefficients {k : ℕ} (t : ℝ)
    (p : MvPolynomial (Fin k) ℚ) :
    MvPolynomial.map (Erdos1131.specializeParameter t)
        (Erdos1131.liftRationalCoefficients p) =
      MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i) p := by
  have hhom :
      (MvPolynomial.map (Erdos1131.specializeParameter t)).comp
          Erdos1131.liftRationalCoefficients =
        (MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Erdos1131.liftRationalCoefficients, Erdos1131.specializeParameter]
    · intro i
      simp [Erdos1131.liftRationalCoefficients, Erdos1131.specializeParameter]
  exact RingHom.congr_fun hhom p

theorem specialize_parametricThreshold_eq (k : ℕ) (t : ℝ) :
    MvPolynomial.map (Erdos1131.specializeParameter t)
        (Erdos1131.parametricThreshold k) =
      N k - MvPolynomial.C t * D k := by
  unfold Erdos1131.parametricThreshold
  rw [map_sub, map_mul, MvPolynomial.map_C,
    map_liftRationalCoefficients, map_liftRationalCoefficients]
  have hX : Erdos1131.specializeParameter t Polynomial.X = t := by
    change Polynomial.eval₂ (algebraMap ℚ ℝ) t Polynomial.X = t
    simp
  rw [hX, N_eq_numeratorPolynomial, D_eq_denominatorPolynomial]

theorem d_eq_clearedDegree (k : ℕ) :
    d k = Erdos1131.clearedDegree k := by
  norm_num [d, Erdos1131.clearedDegree, Nat.mul_assoc]

theorem Q_eq_specialized_parametricThreshold (k : ℕ) (t : ℝ) :
    Q k t =
      MvPolynomial.map (Erdos1131.specializeParameter t)
        (Erdos1131.parametricThreshold k) +
      ∑ i : Fin k,
        u k i ^ (Erdos1131.clearedDegree k + 2) := by
  rw [Q, specialize_parametricThreshold_eq, d_eq_clearedDegree]

theorem aeval_map_specialize {k : ℕ} (t : ℝ) (v : Fin k → ℝ)
    (p : MvPolynomial (Fin k) Erdos1131.ParameterRing) :
    (MvPolynomial.aeval v).toRingHom
        (MvPolynomial.map (Erdos1131.specializeParameter t) p) =
      Erdos1131.evaluateParametricSystem t v p := by
  have hhom :
      (MvPolynomial.aeval v).toRingHom.comp
          (MvPolynomial.map (Erdos1131.specializeParameter t)) =
        Erdos1131.evaluateParametricSystem t v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Erdos1131.evaluateParametricSystem, Erdos1131.specializeParameter]
    · intro i
      simp [Erdos1131.evaluateParametricSystem, Erdos1131.specializeParameter]
  exact RingHom.congr_fun hhom p

theorem Q_aeval_eq_evaluateParametricSystem {k : ℕ}
    (t : ℝ) (v : Fin k → ℝ) :
    (MvPolynomial.aeval v).toRingHom (Q k t) =
      Erdos1131.evaluateParametricSystem t v (Erdos1131.parametricThreshold k) +
        ∑ i : Fin k, (v i) ^ (Erdos1131.clearedDegree k + 2) := by
  rw [Q_eq_specialized_parametricThreshold, map_add, map_sum,
    aeval_map_specialize]
  refine congrArg
    (fun z : ℝ =>
      Erdos1131.evaluateParametricSystem t v (Erdos1131.parametricThreshold k) + z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow]
  change (MvPolynomial.aeval v) (MvPolynomial.X i) ^
      (Erdos1131.clearedDegree k + 2) =
    (v i) ^ (Erdos1131.clearedDegree k + 2)
  rw [MvPolynomial.aeval_X]


theorem Q_aeval_eq_thresholdExpression {k : ℕ}
    (t : ℝ) (v : Fin k → ℝ) :
    (MvPolynomial.aeval v).toRingHom (Q k t) =
      Erdos1131.thresholdExpression k t v +
        ∑ i : Fin k, (v i) ^ (Erdos1131.clearedDegree k + 2) := by
  rw [Q_aeval_eq_evaluateParametricSystem, Erdos1131.evaluate_parametricThreshold]

end

end Frozen1131

end AssemblyFrozenPolynomialCandidate

section AssemblyFrozenMonomialCandidate

namespace Frozen1131

open scoped BigOperators

theorem frozenMon_eq_boundedMonomial
    (k : ℕ) (a : FrozenIdx k) :
    frozenMon k a =
      Erdos1131.boundedMonomial (frozenIdxEquiv k a) := by
  let s : Fin k →₀ ℕ :=
    Erdos1131.boundedExponent (frozenIdxEquiv k a)
  have hs (i : Fin k) : s i = (a i).val := by
    dsimp [s]
    rw [Erdos1131.boundedExponent_apply]
    rfl
  have hprod :
      (∏ i ∈ s.support, (MvPolynomial.X i : FR k) ^ s i) =
        ∏ i : Fin k, (MvPolynomial.X i : FR k) ^ s i := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hsi : s i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hsi, pow_zero]
  have hpow (i : Fin k) :
      (MvPolynomial.X i : FR k) ^ (a i).val =
        (MvPolynomial.X i : FR k) ^ s i :=
    congrArg
      (fun n : ℕ => (MvPolynomial.X i : FR k) ^ n)
      (hs i).symm
  rw [frozenMon, Erdos1131.boundedMonomial, MvPolynomial.monomial_eq]
  rw [map_one, one_mul]
  change
    (∏ i : Fin k, (MvPolynomial.X i : FR k) ^ (a i).val) =
      ∏ i ∈ s.support, (MvPolynomial.X i : FR k) ^ s i
  rw [hprod]
  exact Finset.prod_congr rfl fun i _ => hpow i


theorem monomialGoal_unconditional (k : ℕ) : MonomialGoal k :=
  monomialGoal_of_frozenMon_eq_boundedMonomial
    (frozenMon_eq_boundedMonomial k)

end Frozen1131

end AssemblyFrozenMonomialCandidate

section AssemblyFrozenTrailingCandidate

noncomputable section

namespace Frozen1131

abbrev H (k : ℕ) (t : ℝ) :=
  Erdos1131.specializedHermiteMatrix k (Erdos1131.specializeParameter t)


def coefficientSupport (k : ℕ) : Set ℕ :=
  {j : ℕ | ∃ t : ℝ, (H k t).charpoly.coeff j ≠ 0}


theorem exists_real_not_mem_boundaryRoots (k : ℕ) :
    ∃ t : ℝ, t ∉ Erdos1131.boundaryRoots k := by
  have hfinite : (Erdos1131.boundaryRoots k).Finite :=
    Erdos1131.boundaryRoots_finite k
  have hne : Erdos1131.boundaryRoots k ≠ Set.univ := by
    intro h
    rw [h] at hfinite
    exact Set.infinite_univ hfinite
  by_contra h
  apply hne
  ext t
  simp only [Set.mem_univ, iff_true]
  by_contra ht
  exact h ⟨t, ht⟩

theorem sInf_coefficientSupport_eq_boundaryIndex (k : ℕ) :
    sInf (coefficientSupport k) = Erdos1131.boundaryIndex k := by
  rcases exists_real_not_mem_boundaryRoots k with ⟨t, ht⟩
  have hboundary :
      Erdos1131.specializeParameter t (Erdos1131.boundaryPolynomial k) ≠ 0 :=
    (Erdos1131.mem_boundaryRoots k t).not.mp ht
  have hmem : Erdos1131.boundaryIndex k ∈ coefficientSupport k := by
    change ∃ s : ℝ,
      (H k s).charpoly.coeff (Erdos1131.boundaryIndex k) ≠ 0
    refine ⟨t, ?_⟩
    dsimp only [H]
    rw [Erdos1131.specialized_charpoly_coeff_boundary]
    exact hboundary
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro j hj
    change ∃ s : ℝ, (H k s).charpoly.coeff j ≠ 0 at hj
    rcases hj with ⟨s, hs⟩
    by_contra hnot
    have hlt : j < Erdos1131.boundaryIndex k := by omega
    have hzero : (H k s).charpoly.coeff j = 0 := by
      dsimp only [H]
      exact Erdos1131.specialized_charpoly_coeff_below k
        (Erdos1131.specializeParameter s) j hlt
    exact hs hzero

def explicitInteriorRoots (k : ℕ) : Set ℝ :=
  {t : ℝ |
    t ∈ Set.Ioo (0 : ℝ) 2 ∧
      (H k t).charpoly.coeff (sInf (coefficientSupport k)) = 0}

theorem explicitInteriorRoots_eq_interiorBoundaryRoots (k : ℕ) :
    explicitInteriorRoots k = (Erdos1131.interiorBoundaryRoots k : Set ℝ) := by
  ext t
  rw [Finset.mem_coe]
  change
    (t ∈ Set.Ioo (0 : ℝ) 2 ∧
      (H k t).charpoly.coeff (sInf (coefficientSupport k)) = 0) ↔
      t ∈ Erdos1131.interiorBoundaryRoots k
  rw [Erdos1131.mem_interiorBoundaryRoots,
    Erdos1131.mem_boundaryRoots]
  dsimp only [H]
  rw [sInf_coefficientSupport_eq_boundaryIndex,
    Erdos1131.specialized_charpoly_coeff_boundary]
  constructor
  · rintro ⟨ht, hzero⟩
    exact ⟨hzero, ht⟩
  · rintro ⟨hzero, ht⟩
    exact ⟨ht, hzero⟩

theorem explicitInteriorRoots_finite (k : ℕ) :
    (explicitInteriorRoots k).Finite := by
  rw [explicitInteriorRoots_eq_interiorBoundaryRoots]
  exact (Erdos1131.interiorBoundaryRoots k).finite_toSet

end Frozen1131

end

end AssemblyFrozenTrailingCandidate

section AssemblyFrozenSampleCandidate

namespace Frozen1131Easy

theorem sampled_eq_below
    (R : Set ℝ) (m : ℝ) (sig : ℝ → ℤ)
    (hR : R.Finite) (hm : m ∈ R)
    (hR2 : ∀ r ∈ R, r < 2)
    (hsig : ∀ q : ℝ, sig q = 1 ↔ q ≤ m) :
    {r ∈ R | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
      (∀ v ∈ R, r < v → (q : ℝ) < v) ∧ sig (q : ℝ) = 1} =
    {r ∈ R | r < m} := by
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, q, hrq, _, _, hq⟩
    exact ⟨hr, lt_of_lt_of_le hrq ((hsig (q : ℝ)).mp hq)⟩
  · rintro ⟨hr, hrm⟩
    classical
    let S : Finset ℝ := hR.toFinset.filter (fun v => r < v)
    have hmS : m ∈ S :=
      Finset.mem_filter.mpr ⟨hR.mem_toFinset.mpr hm, hrm⟩
    have hne : S.Nonempty := ⟨m, hmS⟩
    let b := S.min' hne
    have hbS : b ∈ S := Finset.min'_mem S hne
    have hbR : b ∈ R := hR.mem_toFinset.mp (Finset.mem_filter.mp hbS).1
    have hrb : r < b := (Finset.mem_filter.mp hbS).2
    have hbm : b ≤ m := Finset.min'_le S m hmS
    obtain ⟨q, hrq, hqb⟩ := exists_rat_btwn hrb
    refine ⟨hr, q, hrq, lt_trans hqb (hR2 b hbR), ?_, ?_⟩
    · intro v hv hrv
      have hvS : v ∈ S :=
        Finset.mem_filter.mpr ⟨hR.mem_toFinset.mpr hv, hrv⟩
      exact lt_of_lt_of_le hqb (Finset.min'_le S v hvS)
    · exact (hsig (q : ℝ)).mpr (le_trans (le_of_lt hqb) hbm)

end Frozen1131Easy

end AssemblyFrozenSampleCandidate

section AssemblyFrozenGradientCandidate

open scoped BigOperators

namespace Frozen1131

private theorem pderiv_sum_X_pow
    (k : ℕ) (i : Fin k) (n : ℕ) :
    MvPolynomial.pderiv i
        (∑ j : Fin k, (MvPolynomial.X j : FR k) ^ n) =
      (n : FR k) * MvPolynomial.X i ^ (n - 1) := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    simp
  · intro j _ hji
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji]
    simp
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem gradientScaleGoal_of_frozenQ_eq
    {k : ℕ} {t : ℝ}
    (hQ :
      frozenQ k t =
        MvPolynomial.map (Erdos1131.specializeParameter t)
          (Erdos1131.parametricThreshold k) +
        ∑ j : Fin k,
          (MvPolynomial.X j : FR k) ^ (frozenDegree k + 2)) :
    GradientScaleGoal k t := by
  unfold GradientScaleGoal
  intro i
  let d : ℕ := Erdos1131.clearedDegree k
  let φ : Erdos1131.ParameterRing →+* ℝ :=
    Erdos1131.specializeParameter t
  have hd : frozenDegree k = d :=
    frozenDegree_eq_clearedDegree k
  rw [hd] at hQ

  have hred :
      Erdos1131.MonomialReduction.relation (d + 1)
          (Erdos1131.reductionTails k) i =
        Erdos1131.normalizedGradient k i :=
    congrFun (Erdos1131.reduction_relation_eq_gradient k) i

  have hrel₀ :
      Erdos1131.MonomialReduction.relation (d + 1)
          (sourceTails k t) i =
        MvPolynomial.map φ (Erdos1131.normalizedGradient k i) := by
    calc
      Erdos1131.MonomialReduction.relation (d + 1)
          (sourceTails k t) i
        = MvPolynomial.map φ
            (Erdos1131.MonomialReduction.relation (d + 1)
              (Erdos1131.reductionTails k) i) := by
          simp only [Erdos1131.MonomialReduction.relation, sourceTails,
            Erdos1131.specializedTails, φ, map_sub, map_pow,
            MvPolynomial.map_X]
      _ = MvPolynomial.map φ (Erdos1131.normalizedGradient k i) := by
          rw [hred]

  have hgrad :
      MvPolynomial.map φ (Erdos1131.normalizedGradient k i) =
        (MvPolynomial.X i : FR k) ^ (d + 1) +
          MvPolynomial.C (((d + 2 : ℕ) : ℝ)⁻¹) *
            MvPolynomial.map φ
              (MvPolynomial.pderiv i
                (Erdos1131.parametricThreshold k)) := by
    simp only [Erdos1131.normalizedGradient, map_add, map_pow,
      MvPolynomial.map_X, map_mul, MvPolynomial.map_C]
    dsimp [φ, d, Erdos1131.specializeParameter]
    simp [Polynomial.eval₂_C, map_inv₀, Rat.cast_natCast]

  have hrel :
      Erdos1131.MonomialReduction.relation (d + 1)
          (sourceTails k t) i =
        (MvPolynomial.X i : FR k) ^ (d + 1) +
          MvPolynomial.C (((d + 2 : ℕ) : ℝ)⁻¹) *
            MvPolynomial.map φ
              (MvPolynomial.pderiv i
                (Erdos1131.parametricThreshold k)) :=
    hrel₀.trans hgrad

  have hp :
      MvPolynomial.pderiv i (frozenQ k t) =
        MvPolynomial.map φ
          (MvPolynomial.pderiv i
            (Erdos1131.parametricThreshold k)) +
        ((d + 2 : ℕ) : FR k) *
          (MvPolynomial.X i : FR k) ^ (d + 1) := by
    simp only [hQ, map_add, MvPolynomial.pderiv_map, pderiv_sum_X_pow]
    rw [show d + 2 - 1 = d + 1 by omega]

  have hn : ((d + 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)

  have hC :
      ((d + 2 : ℕ) : FR k) =
        MvPolynomial.C ((d + 2 : ℕ) : ℝ) := by
    exact
      (map_natCast (MvPolynomial.C : ℝ →+* FR k) (d + 2)).symm

  have hcancel :
      ((d + 2 : ℕ) : FR k) *
          MvPolynomial.C (((d + 2 : ℕ) : ℝ)⁻¹) = 1 := by
    rw [hC, ← map_mul, mul_inv_cancel₀ hn, map_one]

  rw [hp, hrel, mul_add, ← mul_assoc, hcancel, one_mul]
  ring

end Frozen1131

end AssemblyFrozenGradientCandidate

section AssemblyFrozenAllGradientCandidate

namespace Frozen1131


theorem frozenQ_eq_Q (k : ℕ) (t : ℝ) :
    frozenQ k t = Q k t := by
  rfl


theorem gradientScaleGoal_unconditional (k : ℕ) (t : ℝ) :
    GradientScaleGoal k t := by
  apply gradientScaleGoal_of_frozenQ_eq
  refine (frozenQ_eq_Q k t).trans ?_
  refine (Q_eq_specialized_parametricThreshold k t).trans ?_
  simp only [frozenDegree_eq_clearedDegree, u]

end Frozen1131

end AssemblyFrozenAllGradientCandidate

section AssemblyFrozenReindexCandidate

namespace Frozen1131

noncomputable section

theorem reindexedSpecializedHermiteMatrix_eq_reindex
    (k : ℕ) (t : ℝ) :
    reindexedSpecializedHermiteMatrix k t =
      Matrix.reindex
        (frozenIdxEquiv k).symm
        (frozenIdxEquiv k).symm
        (Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)) := by
  ext a b
  simp [reindexedSpecializedHermiteMatrix, Matrix.reindex]

theorem frozenH_charpoly_eq_specializedHermiteMatrix_charpoly
    {k : ℕ} {t : ℝ}
    (hscale : GradientScaleGoal k t) :
    (frozenH k t).charpoly =
      (Erdos1131.specializedHermiteMatrix k
        (Erdos1131.specializeParameter t)).charpoly := by
  have hmatrix :
      frozenH k t = reindexedSpecializedHermiteMatrix k t :=
    frozenH_eq_reindexedSpecializedHermiteMatrix
      (frozenJ_eq_relationIdeal_of_gradient hscale)
      (monomialGoal_unconditional k)
  calc
    (frozenH k t).charpoly =
        (reindexedSpecializedHermiteMatrix k t).charpoly := by
      rw [hmatrix]
    _ =
        (Matrix.reindex
          (frozenIdxEquiv k).symm
          (frozenIdxEquiv k).symm
          (Erdos1131.specializedHermiteMatrix k
            (Erdos1131.specializeParameter t))).charpoly := by
      rw [reindexedSpecializedHermiteMatrix_eq_reindex]
    _ =
        (Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)).charpoly :=
      Matrix.charpoly_reindex (frozenIdxEquiv k).symm _


theorem frozenH_charpoly_coeff_eq
    {k : ℕ} {t : ℝ}
    (hscale : GradientScaleGoal k t)
    (j : ℕ) :
    (frozenH k t).charpoly.coeff j =
      (Erdos1131.specializedHermiteMatrix k
        (Erdos1131.specializeParameter t)).charpoly.coeff j := by
  rw [frozenH_charpoly_eq_specializedHermiteMatrix_charpoly hscale]

def frozenCoefficientSupport (k : ℕ) : Set ℕ :=
  {j : ℕ | ∃ t : ℝ, (frozenH k t).charpoly.coeff j ≠ 0}

theorem frozenCoefficientSupport_eq_coefficientSupport
    (k : ℕ)
    (hscale : ∀ t : ℝ, GradientScaleGoal k t) :
    frozenCoefficientSupport k = coefficientSupport k := by
  ext j
  change
    (∃ t : ℝ, (frozenH k t).charpoly.coeff j ≠ 0) ↔
      (∃ t : ℝ,
        (Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)).charpoly.coeff j ≠ 0)
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← frozenH_charpoly_coeff_eq (hscale t) j]
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [frozenH_charpoly_coeff_eq (hscale t) j]
    exact ht


def frozenExplicitInteriorRoots (k : ℕ) : Set ℝ :=
  {t : ℝ |
    t ∈ Set.Ioo (0 : ℝ) 2 ∧
      (frozenH k t).charpoly.coeff
        (sInf (frozenCoefficientSupport k)) = 0}


theorem frozenExplicitInteriorRoots_eq_explicitInteriorRoots
    (k : ℕ)
    (hscale : ∀ t : ℝ, GradientScaleGoal k t) :
    frozenExplicitInteriorRoots k = explicitInteriorRoots k := by
  ext t
  change
    (t ∈ Set.Ioo (0 : ℝ) 2 ∧
      (frozenH k t).charpoly.coeff
        (sInf (frozenCoefficientSupport k)) = 0) ↔
      (t ∈ Set.Ioo (0 : ℝ) 2 ∧
        (Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)).charpoly.coeff
          (sInf (coefficientSupport k)) = 0)
  rw [frozenCoefficientSupport_eq_coefficientSupport k hscale]
  rw [frozenH_charpoly_coeff_eq (hscale t)]


theorem frozenExplicitInteriorRoots_eq_interiorBoundaryRoots
    (k : ℕ)
    (hscale : ∀ t : ℝ, GradientScaleGoal k t) :
    frozenExplicitInteriorRoots k =
      (Erdos1131.interiorBoundaryRoots k : Set ℝ) := by
  rw [frozenExplicitInteriorRoots_eq_explicitInteriorRoots k hscale]
  exact explicitInteriorRoots_eq_interiorBoundaryRoots k

theorem frozenH_charpoly_roots_eq
    {k : ℕ} {t : ℝ}
    (hscale : GradientScaleGoal k t) :
    (frozenH k t).charpoly.roots =
      (Erdos1131.specializedHermiteMatrix k
        (Erdos1131.specializeParameter t)).charpoly.roots := by
  rw [frozenH_charpoly_eq_specializedHermiteMatrix_charpoly hscale]

def charpolyRootSignCounts (p : Polynomial ℝ) : ℕ × ℕ × ℕ :=
  ((p.roots.filter (fun x : ℝ => x < 0)).card,
    (p.roots.filter (fun x : ℝ => x = 0)).card,
    (p.roots.filter (fun x : ℝ => 0 < x)).card)


theorem frozenH_charpolyRootSignCounts_eq
    {k : ℕ} {t : ℝ}
    (hscale : GradientScaleGoal k t) :
    charpolyRootSignCounts (frozenH k t).charpoly =
      charpolyRootSignCounts
        (Erdos1131.specializedHermiteMatrix k
          (Erdos1131.specializeParameter t)).charpoly := by
  simp only [charpolyRootSignCounts]
  rw [frozenH_charpoly_roots_eq hscale]

end

end Frozen1131

end AssemblyFrozenReindexCandidate

section AssemblyFrozenDiagonalCandidate

open scoped Matrix

namespace Erdos1131

section RealSpectralInertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_toQuadraticForm'_conj_equivalent
    (U D : Matrix ι ι ℝ)
    (hU₁ : star U * U = 1) (hU₂ : U * star U = 1) :
    QuadraticMap.Equivalent
      (U * D * star U).toQuadraticForm' D.toQuadraticForm' := by
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { Matrix.mulVecLin (star U) with
      invFun := fun x => U *ᵥ x
      left_inv := fun x => by
        change U *ᵥ (star U *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hU₂, Matrix.one_mulVec]
      right_inv := fun x => by
        change star U *ᵥ (U *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec] }
  refine ⟨e, ?_⟩
  intro x
  change Matrix.toLinearMap₂' ℝ D (star U *ᵥ x) (star U *ᵥ x) =
    Matrix.toLinearMap₂' ℝ (U * D * star U) x x
  simp only [Matrix.toLinearMap₂'_apply']
  have hmul :
      (U * D * star U) *ᵥ x =
        U *ᵥ (D *ᵥ (star U *ᵥ x)) := by
    simp only [← Matrix.mulVec_mulVec]
  have hstar : star U = Uᵀ := by
    ext i j
    simp
  have hvec : x ᵥ* U = star U *ᵥ x := by
    have hv := Matrix.vecMul_transpose Uᵀ x
    simpa only [Matrix.transpose_transpose, hstar] using hv
  rw [hmul]
  symm
  rw [Matrix.dotProduct_mulVec, hvec]

theorem real_isHermitian_toQuadraticForm'_equivalent_weightedSumSquares
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    QuadraticMap.Equivalent M.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ hM.eigenvalues) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hU₁ : star U * U = 1 := by
    simp [U]
  have hU₂ : U * star U = 1 := by
    simp [U]
  have hspec :
      M = U * Matrix.diagonal hM.eigenvalues * star U := by
    calc
      M = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) :=
        hM.spectral_theorem
      _ = U * Matrix.diagonal hM.eigenvalues * star U := by
        simp [U, Unitary.conjStarAlgAut_apply]
  have hdiag :
      (Matrix.diagonal hM.eigenvalues).toQuadraticForm' =
        QuadraticMap.weightedSumSquares ℝ hM.eigenvalues := by
    ext x
    change Matrix.toLinearMap₂' ℝ (Matrix.diagonal hM.eigenvalues) x x =
      QuadraticMap.weightedSumSquares ℝ hM.eigenvalues x
    rw [Matrix.toLinearMap₂'_apply',
      QuadraticMap.weightedSumSquares_apply]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  have hEq :=
    real_toQuadraticForm'_conj_equivalent
      U (Matrix.diagonal hM.eigenvalues) hU₁ hU₂
  rw [← hspec, hdiag] at hEq
  exact hEq


theorem real_matrix_sigPos_eq_eigenvalues_ncard
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    sigPos M.toQuadraticForm' =
      {i | 0 < hM.eigenvalues i}.ncard :=
  QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (real_isHermitian_toQuadraticForm'_equivalent_weightedSumSquares M hM)


theorem real_matrix_sigNeg_eq_eigenvalues_ncard
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    sigNeg M.toQuadraticForm' =
      {i | hM.eigenvalues i < 0}.ncard :=
  QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (real_isHermitian_toQuadraticForm'_equivalent_weightedSumSquares M hM)

theorem real_matrixSignature_eq_eigenvalues_ncard
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    matrixSignature M =
      ({i | 0 < hM.eigenvalues i}.ncard : ℤ) -
        ({i | hM.eigenvalues i < 0}.ncard : ℤ) := by
  rw [matrixSignature,
    real_matrix_sigPos_eq_eigenvalues_ncard M hM,
    real_matrix_sigNeg_eq_eigenvalues_ncard M hM]

theorem real_isHermitian_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) : M.IsHermitian := by
  change Mᴴ = M
  ext i j
  have hij : M i j = M j i := by
    simpa using congr_fun (congr_fun hM.eq j) i
  simpa using hij.symm

theorem real_matrix_sigPos_eq_eigenvalues_ncard_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    sigPos M.toQuadraticForm' =
      {i | 0 < (real_isHermitian_of_isSymm M hM).eigenvalues i}.ncard :=
  real_matrix_sigPos_eq_eigenvalues_ncard M
    (real_isHermitian_of_isSymm M hM)

theorem real_matrix_sigNeg_eq_eigenvalues_ncard_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    sigNeg M.toQuadraticForm' =
      {i | (real_isHermitian_of_isSymm M hM).eigenvalues i < 0}.ncard :=
  real_matrix_sigNeg_eq_eigenvalues_ncard M
    (real_isHermitian_of_isSymm M hM)

theorem real_matrixSignature_eq_eigenvalues_ncard_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    matrixSignature M =
      ({i | 0 < (real_isHermitian_of_isSymm M hM).eigenvalues i}.ncard : ℤ) -
        ({i | (real_isHermitian_of_isSymm M hM).eigenvalues i < 0}.ncard : ℤ) :=
  real_matrixSignature_eq_eigenvalues_ncard M
    (real_isHermitian_of_isSymm M hM)

end RealSpectralInertia

end Erdos1131

end AssemblyFrozenDiagonalCandidate

section AssemblyFrozenCountCandidate

open scoped Classical

namespace FiniteMultisetCounting

theorem card_filter_map_eq_ncard
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (p : ℝ → Prop) :
    ((Finset.univ.val.map e).filter p).card =
      {i | p (e i)}.ncard := by
  have hcoe :
      ((Finset.univ.filter (fun i : ι => p (e i)) : Finset ι) : Set ι) =
        {i | p (e i)} := by
    rw [Finset.coe_filter]
    ext i
    simp
  have hncard :
      {i | p (e i)}.ncard =
        ∑ i ∈ Finset.univ, if p (e i) then 1 else 0 := by
    calc
      {i | p (e i)}.ncard
        = ((Finset.univ.filter (fun i : ι => p (e i)) : Finset ι) :
            Set ι).ncard := by
            rw [hcoe]
      _ = (Finset.univ.filter (fun i : ι => p (e i))).card := by
            rw [Set.ncard_coe_finset]
      _ = ∑ i ∈ Finset.univ, if p (e i) then 1 else 0 := by
            rw [Finset.card_filter]
  calc
    ((Finset.univ.val.map e).filter p).card
      = ((Finset.univ.val.filter (fun i : ι => p (e i))).map e).card := by
          rw [Multiset.filter_map]
          simp only [Function.comp_def]
    _ = (Finset.univ.val.filter (fun i : ι => p (e i))).card := by
          rw [Multiset.card_map]
    _ = (Finset.univ.filter (fun i : ι => p (e i))).card := rfl
    _ = ∑ i ∈ Finset.univ, if p (e i) then 1 else 0 := by
          rw [Finset.card_filter]
    _ = {i | p (e i)}.ncard := hncard.symm

theorem card_filter_map_univ_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) :
    ((Finset.univ.val.map e).filter (fun x : ℝ => 0 < x)).card =
      {i | 0 < e i}.ncard :=
  card_filter_map_eq_ncard e (fun x : ℝ => 0 < x)

theorem card_filter_map_univ_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) :
    ((Finset.univ.val.map e).filter (fun x : ℝ => x < 0)).card =
      {i | e i < 0}.ncard :=
  card_filter_map_eq_ncard e (fun x : ℝ => x < 0)

theorem card_filter_map_univ_pos_sub_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) :
    (((Finset.univ.val.map e).filter (fun x : ℝ => 0 < x)).card : ℤ) -
      (((Finset.univ.val.map e).filter (fun x : ℝ => x < 0)).card : ℤ) =
    ({i | 0 < e i}.ncard : ℤ) - ({i | e i < 0}.ncard : ℤ) := by
  rw [card_filter_map_univ_pos e, card_filter_map_univ_neg e]

end FiniteMultisetCounting

end AssemblyFrozenCountCandidate

section AssemblyFrozenEigenCandidate

open scoped Classical

namespace Erdos1131

section RealCharpolyInertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_matrixSignature_eq_charpoly_roots_count
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (((M.charpoly.roots.filter (fun x : ℝ => 0 < x)).card : ℤ) -
      ((M.charpoly.roots.filter (fun x : ℝ => x < 0)).card : ℤ)) =
      matrixSignature M := by
  have hroots :
      M.charpoly.roots = Finset.univ.val.map hM.eigenvalues := by
    rw [hM.roots_charpoly_eq_eigenvalues]
    simp
  rw [hroots]
  rw [FiniteMultisetCounting.card_filter_map_univ_pos,
    FiniteMultisetCounting.card_filter_map_univ_neg]
  exact (real_matrixSignature_eq_eigenvalues_ncard M hM).symm

theorem real_matrixSignature_eq_charpoly_roots_count_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    (((M.charpoly.roots.filter (fun x : ℝ => 0 < x)).card : ℤ) -
      ((M.charpoly.roots.filter (fun x : ℝ => x < 0)).card : ℤ)) =
      matrixSignature M :=
  real_matrixSignature_eq_charpoly_roots_count M
    (real_isHermitian_of_isSymm M hM)

end RealCharpolyInertia

theorem specializedHermiteMatrix_signature_eq_charpoly_roots_count
    (k : ℕ) (φ : ParameterRing →+* ℝ) :
    (((specializedHermiteMatrix k φ).charpoly.roots.filter
        (fun x : ℝ => 0 < x)).card : ℤ) -
      (((specializedHermiteMatrix k φ).charpoly.roots.filter
        (fun x : ℝ => x < 0)).card : ℤ) =
      matrixSignature (specializedHermiteMatrix k φ) :=
  real_matrixSignature_eq_charpoly_roots_count_of_isSymm
    (specializedHermiteMatrix k φ)
    (specializedHermiteMatrix_isSymm k φ)

end Erdos1131

end AssemblyFrozenEigenCandidate

section AssemblyFrozenMainRootCandidate

namespace Frozen1131

noncomputable section

def frozenSignature (k : ℕ) (t : ℝ) : ℤ :=
  let eigen := (frozenH k t).charpoly.roots
  ((eigen.filter (fun z : ℝ => 0 < z)).card : ℤ) -
    ((eigen.filter (fun z : ℝ => z < 0)).card : ℤ)

def FrozenRootConsequence (k : ℕ) (m : ℝ) : Prop :=
  let roots : Set ℝ := frozenExplicitInteriorRoots k
  let sig : ℝ → ℤ := frozenSignature k
  let sampled : Set ℝ :=
    {r ∈ roots | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
      (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig (q : ℝ) = 1}
  roots.Finite ∧ m ∈ roots ∧
    {r ∈ roots | r < m}.ncard = sampled.ncard

theorem frozen1131_rootConsequence
    {k : ℕ} (hk : 0 < k)
    (hall : ∀ t : ℝ, GradientScaleGoal k t)
    (heig : ∀ t : ℝ,
      frozenSignature k t =
        Erdos1131.matrixSignature
          (Erdos1131.specializedHermiteMatrix k
            (Erdos1131.specializeParameter t))) :
    FrozenRootConsequence k (Erdos1131.minimum (k + 1)) := by
  have hroots :
      frozenExplicitInteriorRoots k =
        (Erdos1131.interiorBoundaryRoots k : Set ℝ) :=
    frozenExplicitInteriorRoots_eq_interiorBoundaryRoots k hall
  have hfinite : (frozenExplicitInteriorRoots k).Finite := by
    rw [hroots]
    exact (Erdos1131.interiorBoundaryRoots k).finite_toSet
  have hminimum :
      Erdos1131.minimum (k + 1) ∈ frozenExplicitInteriorRoots k := by
    rw [hroots]
    rw [Finset.mem_coe, Erdos1131.mem_interiorBoundaryRoots]
    exact ⟨Erdos1131.minimum_mem_boundaryRoots hk,
      Erdos1131.minimum_in_open_interval hk⟩
  have hbelow_two :
      ∀ r ∈ frozenExplicitInteriorRoots k, r < 2 := by
    intro r hr
    rw [hroots] at hr
    rw [Finset.mem_coe, Erdos1131.mem_interiorBoundaryRoots] at hr
    exact hr.2.2
  have hsignature :
      ∀ q : ℝ, frozenSignature k q = 1 ↔
        q ≤ Erdos1131.minimum (k + 1) := by
    intro q
    rw [heig q]
    exact Erdos1131.specializedHermite_signature_threshold hk q
  have hsampled :
      {r ∈ frozenExplicitInteriorRoots k |
        ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
          (∀ v ∈ frozenExplicitInteriorRoots k,
            r < v → (q : ℝ) < v) ∧
          frozenSignature k (q : ℝ) = 1} =
      {r ∈ frozenExplicitInteriorRoots k |
        r < Erdos1131.minimum (k + 1)} :=
    Frozen1131Easy.sampled_eq_below
      (frozenExplicitInteriorRoots k)
      (Erdos1131.minimum (k + 1))
      (frozenSignature k)
      hfinite hminimum hbelow_two hsignature
  change
    (frozenExplicitInteriorRoots k).Finite ∧
      Erdos1131.minimum (k + 1) ∈ frozenExplicitInteriorRoots k ∧
      {r ∈ frozenExplicitInteriorRoots k |
        r < Erdos1131.minimum (k + 1)}.ncard =
      {r ∈ frozenExplicitInteriorRoots k |
        ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
          (∀ v ∈ frozenExplicitInteriorRoots k,
            r < v → (q : ℝ) < v) ∧
          frozenSignature k (q : ℝ) = 1}.ncard
  refine ⟨hfinite, hminimum, ?_⟩
  exact congrArg Set.ncard hsampled.symm

end

end Frozen1131

end AssemblyFrozenMainRootCandidate

section AssemblyFrozenOuterCandidate

namespace Frozen1131

open scoped BigOperators Polynomial

private theorem classical_energySet_eq_energySet (n : ℕ) :
    (open scoped Classical in
      letI := Classical.propDecidable;
      {v | ∃ x : Fin n → ℝ, Function.Injective x ∧
        (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
        v = ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
          ((∏ j ∈ Finset.univ.erase i, (z - x j)) /
            ∏ j ∈ Finset.univ.erase i, (x i - x j)) ^ 2}) =
      energySet n := by
  let dRaw : DecidableEq (Fin n) :=
    fun a b => Classical.propDecidable (a = b)
  let dStd : DecidableEq (Fin n) := instDecidableEqFin n
  let F (de : DecidableEq (Fin n)) : Set ℝ :=
    {v | ∃ x : Fin n → ℝ, Function.Injective x ∧
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
      v = ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
        ((∏ j ∈ @Finset.erase (Fin n) de Finset.univ i, (z - x j)) /
          ∏ j ∈ @Finset.erase (Fin n) de Finset.univ i, (x i - x j)) ^ 2}
  have hDec : dRaw = dStd := Subsingleton.elim dRaw dStd
  have hSet : F dRaw = F dStd := congrArg F hDec
  have hStd : F dStd = energySet n := rfl
  change F dRaw = energySet n
  exact hSet.trans hStd

open scoped Classical in
noncomputable def rawY (k : ℕ) (j : Fin (k + 1)) : FR k :=
  letI := Classical.propDecidable;
  -frozenT k +
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val),
      frozenU k i ^ 2

open scoped Classical in
noncomputable def rawPairs (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  letI := Classical.propDecidable;
  Finset.univ.filter (fun p => p.1 < p.2)

noncomputable def rawD (k : ℕ) : FR k :=
  (∏ p ∈ rawPairs k, (rawY k p.2 - rawY k p.1)) ^ 2

open scoped Classical in
noncomputable def rawReplaceNode (k : ℕ) (i j : Fin (k + 1)) :
    Polynomial (FR k) :=
  letI := Classical.propDecidable;
  if j = i then
    Polynomial.C (frozenT k) * Polynomial.X
  else
    Polynomial.C (rawY k j)

open scoped Classical in
noncomputable def rawMoment (k : ℕ) (p : Polynomial (FR k)) : FR k :=
  letI := Classical.propDecidable;
  ∑ j ∈ p.support,
    p.coeff j *
      MvPolynomial.C
        (if Even j then (2 : ℝ) / (j + 1) else 0)

noncomputable def rawN (k : ℕ) : FR k :=
  ∑ i : Fin (k + 1),
    rawMoment k
      ((∏ p ∈ rawPairs k,
        (rawReplaceNode k i p.2 -
          rawReplaceNode k i p.1)) ^ 2)

noncomputable def rawQ (k : ℕ) (t : ℝ) : FR k :=
  rawN k - MvPolynomial.C t * rawD k +
    ∑ i : Fin k, frozenU k i ^ (frozenDegree k + 2)

noncomputable def rawJ (k : ℕ) (t : ℝ) : Ideal (FR k) :=
  Ideal.span
    (Set.range fun i : Fin k => MvPolynomial.pderiv i (rawQ k t))

noncomputable def rawH (k : ℕ) (t : ℝ) :
    Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
  fun a b =>
    Algebra.trace ℝ (FR k ⧸ rawJ k t)
      (Ideal.Quotient.mk (rawJ k t)
        (frozenMon k a * frozenMon k b))

private theorem rawY_eq_frozenY (k : ℕ) (j : Fin (k + 1)) :
    rawY k j = frozenY k j := by
  dsimp only [rawY, frozenY]
  trans (-frozenT k +
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val),
      frozenU k i ^ 2)
  · have hfilter :
        (letI := Classical.propDecidable;
          (Finset.univ : Finset (Fin k)).filter
            (fun i : Fin k => i.val < j.val)) =
        (Finset.univ : Finset (Fin k)).filter
          (fun i : Fin k => i.val < j.val) := by
      ext h
      simp [Finset.mem_filter]
    exact congrArg
      (fun s : Finset (Fin k) =>
        -frozenT k + 2 * ∑ i ∈ s, frozenU k i ^ 2) hfilter
  · rfl

private theorem rawPairs_eq_frozenPairs (k : ℕ) :
    rawPairs k = frozenPairs k := by
  ext p
  simp [rawPairs, frozenPairs]

private theorem rawD_eq_frozenD (k : ℕ) :
    rawD k = frozenD k := by
  simp only [rawD, frozenD, rawPairs_eq_frozenPairs, rawY_eq_frozenY]

private theorem rawReplaceNode_eq_frozenReplaceNode (k : ℕ) :
    rawReplaceNode k = frozenReplaceNode k := by
  funext i j
  by_cases h : j = i <;>
    simp [rawReplaceNode, frozenReplaceNode, h, rawY_eq_frozenY]

private theorem rawMoment_eq_frozenMoment
    (k : ℕ) (p : Polynomial (FR k)) :
    rawMoment k p = frozenMoment k p := by
  unfold rawMoment frozenMoment
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : Even j <;> simp [he]

private theorem rawN_eq_frozenN (k : ℕ) :
    rawN k = frozenN k := by
  simp only [rawN, frozenN, rawPairs_eq_frozenPairs,
    rawReplaceNode_eq_frozenReplaceNode, rawMoment_eq_frozenMoment]

private theorem rawQ_eq_frozenQ (k : ℕ) (t : ℝ) :
    rawQ k t = frozenQ k t := by
  simp only [rawQ, frozenQ, rawN_eq_frozenN, rawD_eq_frozenD]

private theorem rawJ_eq_frozenJ (k : ℕ) (t : ℝ) :
    rawJ k t = frozenJ k t := by
  simp only [rawJ, frozenJ, rawQ_eq_frozenQ]

private theorem rawH_eq_frozenH (k : ℕ) (t : ℝ) :
    rawH k t = frozenH k t := by
  ext a b
  change
    trOf (rawJ k t) (frozenMon k a * frozenMon k b) =
      trOf (frozenJ k t) (frozenMon k a * frozenMon k b)
  rw [rawJ_eq_frozenJ]

set_option maxHeartbeats 4000000 in
open scoped Classical in

def RootConclusion (k : ℕ) : Prop :=
  letI := Classical.propDecidable;
  let n : ℕ := k + 1
  let m : ℝ := Erdos1131.minimum n
  let frozenH : ℝ → Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
    Frozen1131.frozenH k
  let coeff (j : ℕ) (t : ℝ) : ℝ :=
    (frozenH t).charpoly.coeff j
  let e : ℕ := sInf {j : ℕ | ∃ t : ℝ, coeff j t ≠ 0}
  let roots : Set ℝ :=
    {r ∈ Set.Ioo (0 : ℝ) 2 | coeff e r = 0}
  let sig (t : ℝ) : ℤ :=
    let eigen := (frozenH t).charpoly.roots
    ((eigen.filter (fun z => 0 < z)).card : ℤ) -
      ((eigen.filter (fun z => z < 0)).card : ℤ)
  let sampled : Set ℝ :=
    {r ∈ roots | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
      (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig q = 1}
  roots.Finite ∧ m ∈ roots ∧
    {r ∈ roots | r < m}.ncard = sampled.ncard

set_option maxHeartbeats 4000000 in
open scoped Classical in

def RawRootConclusion (k : ℕ) : Prop :=
  letI := Classical.propDecidable;
  let n : ℕ := k + 1
  let m : ℝ := Erdos1131.minimum n
  let H : ℝ → Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
    rawH k
  let coeff (j : ℕ) (t : ℝ) : ℝ :=
    (H t).charpoly.coeff j
  let e : ℕ := sInf {j : ℕ | ∃ t : ℝ, coeff j t ≠ 0}
  let roots : Set ℝ :=
    {r ∈ Set.Ioo (0 : ℝ) 2 | coeff e r = 0}
  let sig (t : ℝ) : ℤ :=
    let eigen := (H t).charpoly.roots
    ((eigen.filter (fun z => 0 < z)).card : ℤ) -
      ((eigen.filter (fun z => z < 0)).card : ℤ)
  let sampled : Set ℝ :=
    {r ∈ roots | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
      (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig q = 1}
  roots.Finite ∧ m ∈ roots ∧
    {r ∈ roots | r < m}.ncard = sampled.ncard

private theorem rawRootConclusion_iff_rootConclusion (k : ℕ) :
    RawRootConclusion k ↔ RootConclusion k := by
  simp only [RawRootConclusion, RootConclusion, rawH_eq_frozenH]

set_option maxHeartbeats 4000000 in
theorem full_original_of_rootConclusion
    (hroot : ∀ k : ℕ, 0 < k → RootConclusion k) :
    (open scoped Classical in
    letI := Classical.propDecidable;
    open Filter in
    ∀ n : ℕ, 0 < n →
      let energies : Set ℝ := {v | ∃ x : Fin n → ℝ, Function.Injective x ∧
        (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
        v = ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
          ((∏ j ∈ Finset.univ.erase i, (z-x j)) /
            ∏ j ∈ Finset.univ.erase i, (x i-x j))^2};
      ∃ m : ℝ, IsLeast energies m ∧ (n=1 → m=2) ∧
        (24781 ≤ n → (106/105 : ℝ) ≤ n*(2-m)) ∧ (2 ≤ n →
          let k := n-1;
          let d := 2*n*k;
          let R := MvPolynomial (Fin k) ℝ;
          let idx := Fin k → Fin (d+1);
          let u (i : Fin k) : R := MvPolynomial.X i;
          let T : R := ∑ i, u i ^ 2;
          let Y (j : Fin n) : R := -T + 2 * ∑ i ∈
            Finset.univ.filter (fun i : Fin k => i.val < j.val), u i ^ 2;
          let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => p.1 < p.2);
          let D : R := (∏ p ∈ pairs, (Y p.2 - Y p.1))^2;
          let replaceNode (i j : Fin n) : Polynomial R :=
            if j=i then Polynomial.C T * Polynomial.X else Polynomial.C (Y j);
          let moment (f : Polynomial R) : R :=
            ∑ j ∈ f.support, f.coeff j * MvPolynomial.C
              (if Even j then (2 : ℝ)/(j+1) else 0);
          let N : R := ∑ i : Fin n, moment
            ((∏ p ∈ pairs, (replaceNode i p.2 - replaceNode i p.1))^2);
          let Q (t : ℝ) : R := N - MvPolynomial.C t * D +
            ∑ i : Fin k, u i ^ (d+2);
          let J (t : ℝ) : Ideal R := Ideal.span
            (Set.range (fun i : Fin k => MvPolynomial.pderiv i (Q t)));
          let mon (a : idx) : R := ∏ i : Fin k, u i ^ (a i).val;
          let H (t : ℝ) : Matrix idx idx ℝ := fun a b =>
            Algebra.trace ℝ (R ⧸ J t)
              (Ideal.Quotient.mk (J t) (mon a * mon b));
          let coeff (j : ℕ) (t : ℝ) := (H t).charpoly.coeff j;
          let e := sInf {j : ℕ | ∃ t : ℝ, coeff j t ≠ 0};
          let roots : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 2 | coeff e r = 0};
          let sig (t : ℝ) : ℤ :=
            let eigen := (H t).charpoly.roots;
            ((eigen.filter (fun z => 0 < z)).card : ℤ) -
              ((eigen.filter (fun z => z < 0)).card : ℤ);
          let sampled : Set ℝ := {r ∈ roots | ∃ q : ℚ,
            r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
            (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig q = 1};
          roots.Finite ∧ m ∈ roots ∧
            {r ∈ roots | r < m}.ncard = sampled.ncard)) := by
  intro n hn
  refine ⟨Erdos1131.minimum n, ?_, ?_, ?_, ?_⟩
  · simpa only [classical_energySet_eq_energySet] using
      isLeast_minimum n hn
  · intro hn1
    subst n
    exact minimum_one
  · intro hn24781
    exact scaledDefect_ge_24781 hn24781
  · intro hn2
    rcases n with _ | k
    · omega
    · by_cases hk0 : k = 0
      · subst k
        omega
      · have hkpos : 0 < k := by omega
        have hkroot : RootConclusion k := hroot k hkpos
        dsimp only
        change RawRootConclusion k
        exact (rawRootConclusion_iff_rootConclusion k).2 hkroot

end Frozen1131

end AssemblyFrozenOuterCandidate

section AssemblyFrozenCanonicalAlignment

namespace Frozen1131

set_option maxHeartbeats 4000000 in
theorem rootConclusion_of_consequence
    (k : ℕ)
    (h : FrozenRootConsequence k (Erdos1131.minimum (k + 1))) :
    RootConclusion k := by
  let diRaw : DecidableEq (FrozenIdx k) :=
    fun a b => Classical.propDecidable (a = b)
  let diStd : DecidableEq (FrozenIdx k) :=
    fun a b =>
      @Fintype.decidablePiFintype.{0, 0} (Fin k)
        (fun _ : Fin k => Fin (frozenDegree k + 1))
        (fun _ : Fin k => instDecidableEqFin (frozenDegree k + 1))
        (Fin.fintype k) a b
  let fiRaw : Fintype (FrozenIdx k) :=
    @Pi.instFintype.{0, 0} (Fin k)
      (fun _ : Fin k => Fin (frozenDegree k + 1))
      (fun a b : Fin k => Classical.propDecidable (a = b))
      (Fin.fintype k)
      (fun _ : Fin k => Fin.fintype (frozenDegree k + 1))
  let fiStd : Fintype (FrozenIdx k) :=
    @Pi.instFintype.{0, 0} (Fin k)
      (fun _ : Fin k => Fin (frozenDegree k + 1))
      (instDecidableEqFin k)
      (Fin.fintype k)
      (fun _ : Fin k => Fin.fintype (frozenDegree k + 1))
  let dpRaw : DecidablePred (fun z : ℝ => 0 < z) :=
    fun a => Classical.propDecidable (0 < a)
  let dpStd : DecidablePred (fun z : ℝ => 0 < z) :=
    Real.decidableLT (0 : ℝ)
  let dnRaw : DecidablePred (fun z : ℝ => z < 0) :=
    fun a => Classical.propDecidable (a < 0)
  let dnStd : DecidablePred (fun z : ℝ => z < 0) :=
    fun a => Real.decidableLT a (0 : ℝ)
  let boxed
      (di : DecidableEq (FrozenIdx k))
      (fi : Fintype (FrozenIdx k))
      (dp : DecidablePred (fun z : ℝ => 0 < z))
      (dn : DecidablePred (fun z : ℝ => z < 0)) : Prop :=
    let n : ℕ := k + 1
    let m : ℝ := Erdos1131.minimum n
    let frozenH : ℝ → Matrix (FrozenIdx k) (FrozenIdx k) ℝ :=
      Frozen1131.frozenH k
    let coeff : ℕ → ℝ → ℝ := fun j t =>
      (@Matrix.charpoly.{0, 0} ℝ Real.commRing (FrozenIdx k)
        di fi (frozenH t)).coeff j
    let e : ℕ := sInf {j : ℕ | ∃ t : ℝ, coeff j t ≠ 0}
    let roots : Set ℝ :=
      {r ∈ Set.Ioo (0 : ℝ) 2 | coeff e r = 0}
    let sig : ℝ → ℤ := fun t =>
      let eigen : Multiset ℝ :=
        (@Matrix.charpoly.{0, 0} ℝ Real.commRing (FrozenIdx k)
          di fi (frozenH t)).roots
      ((@Multiset.filter ℝ (fun z : ℝ => 0 < z) dp eigen).card : ℤ) -
        ((@Multiset.filter ℝ (fun z : ℝ => z < 0) dn eigen).card : ℤ)
    let sampled : Set ℝ :=
      {r ∈ roots | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
        (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig (q : ℝ) = 1}
    roots.Finite ∧ m ∈ roots ∧
      {r ∈ roots | r < m}.ncard = sampled.ncard
  have hdi : diRaw = diStd := Subsingleton.elim diRaw diStd
  have hfi : fiRaw = fiStd := Subsingleton.elim fiRaw fiStd
  have hdp : dpRaw = dpStd := Subsingleton.elim dpRaw dpStd
  have hdn : dnRaw = dnStd := Subsingleton.elim dnRaw dnStd
  have hbox :
      boxed diRaw fiRaw dpRaw dnRaw =
        boxed diStd fiStd dpStd dnStd := by
    rw [hdi, hfi, hdp, hdn]
  change boxed diStd fiStd dpStd dnStd at h
  change boxed diRaw fiRaw dpRaw dnRaw
  rw [hbox]
  exact h

end Frozen1131

end AssemblyFrozenCanonicalAlignment

set_option maxHeartbeats 5000000 in
theorem Conjectures.Erdos.P1131 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ n : ℕ, 0 < n →
  let energies : Set ℝ := {v | ∃ x : Fin n → ℝ, Function.Injective x ∧
    (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
    v = ∫ z in (-1 : ℝ)..1, ∑ i : Fin n,
      ((∏ j ∈ Finset.univ.erase i, (z-x j)) / ∏ j ∈ Finset.univ.erase i, (x i-x j))^2};
  ∃ m : ℝ, IsLeast energies m ∧ (n=1 → m=2) ∧
    (24781 ≤ n → (106/105 : ℝ) ≤ n*(2-m)) ∧ (2 ≤ n →
      let k := n-1;
      let d := 2*n*k;
      let R := MvPolynomial (Fin k) ℝ;
      let idx := Fin k → Fin (d+1);
      let u (i : Fin k) : R := MvPolynomial.X i;
      let T : R := ∑ i, u i ^ 2;
      let Y (j : Fin n) : R := -T + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), u i ^ 2;
      let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2);
      let D : R := (∏ p ∈ pairs, (Y p.2 - Y p.1))^2;
      let replaceNode (i j : Fin n) : Polynomial R :=
        if j=i then Polynomial.C T * Polynomial.X else Polynomial.C (Y j);
      let moment (f : Polynomial R) : R :=
        ∑ j ∈ f.support, f.coeff j * MvPolynomial.C (if Even j then (2 : ℝ)/(j+1) else 0);
      let N : R := ∑ i : Fin n, moment ((∏ p ∈ pairs, (replaceNode i p.2 - replaceNode i p.1))^2);
      let Q (t : ℝ) : R := N - MvPolynomial.C t * D + ∑ i : Fin k, u i ^ (d+2);
      let J (t : ℝ) : Ideal R := Ideal.span (Set.range (fun i : Fin k => MvPolynomial.pderiv i (Q t)));
      let mon (a : idx) : R := ∏ i : Fin k, u i ^ (a i).val;
      let H (t : ℝ) : Matrix idx idx ℝ := fun a b =>
        Algebra.trace ℝ (R ⧸ J t) (Ideal.Quotient.mk (J t) (mon a * mon b));
      let coeff (j : ℕ) (t : ℝ) := (H t).charpoly.coeff j;
      let e := sInf {j : ℕ | ∃ t : ℝ, coeff j t ≠ 0};
      let roots : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 2 | coeff e r = 0};
      let sig (t : ℝ) : ℤ :=
        let eigen := (H t).charpoly.roots;
        ((eigen.filter (fun z => 0 < z)).card : ℤ) - ((eigen.filter (fun z => z < 0)).card : ℤ);
      let sampled : Set ℝ := {r ∈ roots | ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < 2 ∧
        (∀ v ∈ roots, r < v → (q : ℝ) < v) ∧ sig q = 1};
      roots.Finite ∧ m ∈ roots ∧ {r ∈ roots | r < m}.ncard = sampled.ncard)
) := by
  exact Frozen1131.full_original_of_rootConclusion
    (fun k hk => by
      apply Frozen1131.rootConclusion_of_consequence k
      exact Frozen1131.frozen1131_rootConsequence hk
        (Frozen1131.gradientScaleGoal_unconditional k)
        (fun t => by
          unfold Frozen1131.frozenSignature
          rw [Frozen1131.frozenH_charpoly_roots_eq
            (Frozen1131.gradientScaleGoal_unconditional k t)]
          exact Erdos1131.specializedHermiteMatrix_signature_eq_charpoly_roots_count
            k (Erdos1131.specializeParameter t)))


/-
Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. Equal attribution for the exact-minimum construction, exposition and formalization, with AI assistance. Upstream https://github.com/Ghuffy1/erdos-1131-exact-minimum at revision 85bd4c4dc7c99de780b7fc7e4a657d0e2b60c473. The asymptotic result and its formalization derive from https://github.com/seanm27lol/erdos-1131-lean at revision 31574acf09ae50430c08da92288800fe7d26c7fd. Apache License 2.0 applies. See LICENSE in the repository root. Local work adapts these sources to the pinned toolchain and identifies their conclusions with the frozen statement.
-/
