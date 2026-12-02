import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.CosetLograngeAp

/-!
SPDX-License-Identifier: Apache-2.0. License text is in the repository LICENSE.
This adaptation of Eric Li's Sylow divisor condition proof uses the public
formalization edited by Aristotle (Harmonic), ericlisg/erdos768-lean at
e46ab245f1e5eb2d1f0b184874c4e32e02ad16c9. The sources used are Defs,
Elementary, SubsetProduct, SubsetProductCount, Canonical, Compression,
LowerBound, LowerBoundCount, UpperBound and Main in RequestProject.
Changes include the square-divisor tail, the finite-distribution construction,
the use of the verified multiplicative large sieve and Siegel–Walfisz
estimates, and conversion to natural-number density. The principal-character
specialization follows Goldbach task 7ef2dc5d236348c8f61df70b (Apache-2.0).
-/

section
open Filter Asymptotics
open scoped Topology
private theorem density_of_limit (A S : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / A n) / S n) atTop (𝓝 c))
    (hA : ∀ᶠ n in atTop, 0 < A n) (hS : ∀ᶠ n in atTop, 0 < S n) :
    ∃ e : ℕ → ℝ, e =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ᶠ n in atTop, A n / n = Real.exp (-(c + e n) * S n) := by
  refine ⟨fun n => Real.log ((n : ℝ) / A n) / S n - c, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).mpr
    simpa using h.sub_const c
  · filter_upwards [hA, hS, eventually_gt_atTop 0] with n ha hs hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show c + (Real.log ((n : ℝ) / A n) / S n - c) = Real.log ((n : ℝ) / A n) / S n by ring, neg_mul, div_mul_cancel₀ _ hs.ne', Real.exp_neg,
      Real.exp_log (div_pos hn' ha), inv_div]

-- Definitions and finite-group estimates adapted to version 4.36.0 from
-- https://github.com/ericlisg/erdos768-lean/tree/e46ab245f1e5eb2d1f0b184874c4e32e02ad16c9
-- Sources RequestProject/Defs.lean and RequestProject/SubsetProduct.lean, Apache-2.0.
-- The density conversion and the reduction to the Goldbach large sieve are local.
namespace Erdos768
open scoped Classical
def SylowDivisor (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d % p = 1

/-- The set `𝒜` of integers satisfying the Sylow divisor condition. -/
def Acal : Set ℕ := {n | SylowDivisor n}

/-- `A(x) = #{ n ≤ x : n ∈ 𝒜 }`, the counting function of the Sylow divisor
condition on the interval `[1, x]`. -/
noncomputable def Acount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter SylowDivisor).card

/-- The constant `c₀ = 1 / (2√(log 2))` appearing in the answer to Problem 768. -/
noncomputable def c₀ : ℝ := 1 / (2 * Real.sqrt (Real.log 2))

/-- The scale `S(x) = √(log x) · log log x`. -/
noncomputable def Sscale (x : ℝ) : ℝ := Real.sqrt (Real.log x) * Real.log (Real.log x)


private theorem natural_density_of_limit
    (h : Tendsto (fun x : ℝ => Real.log (x / Acount x) / Sscale x) atTop (𝓝 c₀)) :
    (open Filter Asymptotics in
let HasErdos768Property (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ d, d ∣ n ∧ 1 < d ∧ d % p = 1;
let erdos768Count (N : ℕ) : ℕ := (by
  classical
  exact ((Finset.Icc 1 N).filter HasErdos768Property).card);
let erdos768Density (N : ℕ) : ℝ :=
  (erdos768Count N : ℝ) / (N : ℝ);
let erdos768Scale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ));
∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      erdos768Density N = Real.exp (-(c + error N) * erdos768Scale N)) := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < (Acount n : ℝ) := by
    norm_cast
    unfold Acount
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Nat.floor_natCast, Finset.mem_Icc, le_refl, true_and]; omega
    · intro p hp hpd
      exact (hp.not_dvd_one hpd).elim
  have hs : ∀ᶠ n : ℕ in atTop, 0 < Sscale n := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1] with n hn
    exact mul_pos (Real.sqrt_pos.2 (by simpa only [Function.comp_apply] using (lt_trans zero_lt_one hn))) (Real.log_pos hn)
  have hnat := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨e, he, hd⟩ := density_of_limit (fun n => Acount n) (fun n => Sscale n) c₀ hnat
    ((eventually_gt_atTop 0).mono hpos) hs
  refine ⟨c₀, by unfold c₀; positivity, e, he, ?_⟩
  filter_upwards [hd] with n hn
  unfold Sscale at hn
  rw [← hn]
  congr 2
  unfold Acount
  rw [Nat.floor_natCast]
  congr 1
end Erdos768

namespace Erdos768
open scoped Classical
theorem multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (a : ℕ → ℂ),
      ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / (Nat.totient q) *
          ∑ χ : DirichletCharacter ℂ q,
            (if DirichletCharacter.IsPrimitive χ then
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 else 0)
        ≤ C * ((N : ℝ) + Q ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
by
  refine ⟨Real.pi, Real.pi_pos, fun N Q a => ?_⟩
  have hh := Conjectures.Goldbach.MultiplicativeLargeSieve 1 N Q a
  have hi : Finset.Ico 1 (1 + N) = Finset.Icc 1 N := by ext k; simp; omega
  rw [hi] at hh
  let F (q : ℕ) := (q : ℝ) / q.totient *
    ∑ χ : DirichletCharacter ℂ q, if χ.IsPrimitive then
      ‖∑ k ∈ Finset.Icc 1 N, a k * χ k‖ ^ 2 else 0
  have shift (q : ℕ) : ∑ i ∈ Finset.Icc 1 q, F i = ∑ j ∈ Finset.range q, F (j+1) := by
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  change ∑ i ∈ Finset.Icc 1 Q, F i ≤ _
  rw [shift]
  simp only [F, Nat.cast_add, Nat.cast_one] 
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith [Real.pi_gt_three, sq_nonneg (Q : ℝ), mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg (Q : ℝ))]
end Erdos768

-- Subset product estimates adapted from Eric Li, Apache-2.0.

/-!
# Erdős Problem 768 — the subset-product second moment (Lemma 3.1)

This file gives a fully explicit, self-contained proof of the paper's
subset-product lemma (`Erdos768.subset_product_hits_identity`, stated in
`RequestProject.Analytic`).  The argument is the second-moment / Fourier
computation of the paper, carried out with concrete constants.

Fix a finite abelian group `G` and independent `G`-valued variables with laws
`μ_j`.  Let `Z₀(ω)` be the number of subsets `J ⊆ {1,…,m}` (including the empty
one) with `∑_{j∈J} ω_j = 0`.  Character orthogonality gives
`|G|·Z₀(ω) = ∑_χ ∏_j (1 + χ(ω_j))`, and averaging over `ω` with weights
`P(ω) = ∏_j μ_j(ω_j)` yields
`|G|·E[Z₀] = ∑_χ ∏_j (1 + ĉ_j(χ))`, `|G|²·E[Z₀²] = ∑_{χ,ψ} ∏_j (1 + ĉ_j(χ) + ĉ_j(ψ) + ĉ_j(χψ))`.
The mean is `Λ + O(1)` and the variance is `O(Λ + 1)`; Chebyshev finishes.
-/

open scoped Classical BigOperators
open Finset

namespace Erdos768

section SubsetProduct

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The Fourier coefficient `ĉ_j(χ) = ∑_g μ_j(g) χ(g)`. -/
noncomputable def fourierCoeff {m : ℕ} (μ : Fin m → PMF G) (χ : AddChar G ℂ) (j : Fin m) : ℂ :=
  ∑ g : G, ((μ j g).toReal : ℂ) * χ g

/-- `Z₀(ω)`: number of subsets (including the empty subset) of the coordinates
whose sum is `0`. -/
noncomputable def Z0 {m : ℕ} (ω : Fin m → G) : ℕ :=
  ((Finset.univ : Finset (Fin m)).powerset.filter (fun J => ∑ j ∈ J, ω j = 0)).card

/-- The weight `P(ω) = ∏_j μ_j(ω_j)`. -/
noncomputable def wgt {m : ℕ} (μ : Fin m → PMF G) (ω : Fin m → G) : ℝ :=
  ∏ j, (μ j (ω j)).toReal

/-- First-moment character sum `M₁ = ∑_χ ∏_j (1 + ĉ_j(χ))`. -/
noncomputable def M1 {m : ℕ} (μ : Fin m → PMF G) : ℂ :=
  ∑ χ : AddChar G ℂ, ∏ j, (1 + fourierCoeff μ χ j)

/-- Second-moment character sum `M₂ = ∑_{χ,ψ} ∏_j (1 + ĉ_j(χ) + ĉ_j(ψ) + ĉ_j(χψ))`. -/
noncomputable def M2 {m : ℕ} (μ : Fin m → PMF G) : ℂ :=
  ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
    ∏ j, (1 + fourierCoeff μ χ j + fourierCoeff μ ψ j + fourierCoeff μ (χ * ψ) j)

/-- The mean `E[Z₀] = ∑_ω P(ω) Z₀(ω)`. -/
noncomputable def meanZ {m : ℕ} (μ : Fin m → PMF G) : ℝ :=
  ∑ ω : (Fin m → G), wgt μ ω * (Z0 ω : ℝ)

/-- The second moment `E[Z₀²] = ∑_ω P(ω) Z₀(ω)²`. -/
noncomputable def secmomZ {m : ℕ} (μ : Fin m → PMF G) : ℝ :=
  ∑ ω : (Fin m → G), wgt μ ω * (Z0 ω : ℝ) ^ 2

/-
The weights are nonnegative.
-/
omit [AddCommGroup G] [Fintype G] in
lemma wgt_nonneg {m : ℕ} (μ : Fin m → PMF G) (ω : Fin m → G) : 0 ≤ wgt μ ω := by
  exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

/-
The weights sum to `1`.
-/
omit [AddCommGroup G] in
lemma sum_wgt {m : ℕ} (μ : Fin m → PMF G) : ∑ ω : (Fin m → G), wgt μ ω = 1 := by
  -- By definition of $PMF$, we know that $\sum_{g \in G} \mu_j(g) = 1$ for each $j$.
  have h_pmf_sum : ∀ j, ∑ g : G, (μ j g).toReal = 1 := by
    intro j;
    convert PMF.tsum_coe ( μ j );
    rw [ tsum_fintype ] ; norm_num [ ← ENNReal.toReal_eq_one_iff ] ;
    rw [ ENNReal.toReal_sum ];
    exact fun x _ => PMF.apply_ne_top _ _;
  convert Finset.prod_congr rfl fun j _ => h_pmf_sum j using 1;
  any_goals rw [ Finset.prod_const_one ];
  rw [ Finset.prod_sum ];
  convert rfl;
  refine' Finset.sum_bij ( fun ω _ => fun j => ω j ( Finset.mem_univ j ) ) _ _ _ _ <;> simp +decide [ wgt ];
  · simp +decide [ funext_iff ];
  · exact fun b => ⟨ fun j _ => b j, rfl ⟩

/-
The principal character has Fourier coefficient `1`.
-/
lemma fourierCoeff_one {m : ℕ} (μ : Fin m → PMF G) (j : Fin m) :
    fourierCoeff μ (1 : AddChar G ℂ) j = 1 := by
  -- By definition of PMF, we know that the sum of the probabilities over all elements in G is 1.
  have h_sum : ∑ g : G, (μ j g).toReal = 1 := by
    convert PMF.tsum_coe ( μ j );
    rw [ tsum_fintype ] ; norm_num [ ← ENNReal.toReal_eq_one_iff ] ;
    rw [ ENNReal.toReal_sum ];
    exact fun x _ => PMF.apply_ne_top _ _;
  -- By definition of `fourierCoeff`, we have:
  simp [fourierCoeff];
  exact_mod_cast h_sum

/-
Every Fourier coefficient has norm at most `1`.
-/
lemma norm_fourierCoeff_le_one {m : ℕ} (μ : Fin m → PMF G) (χ : AddChar G ℂ) (j : Fin m) :
    ‖fourierCoeff μ χ j‖ ≤ 1 := by
  refine' le_trans ( norm_sum_le _ _ ) _;
  simp +zetaDelta at *;
  convert ENNReal.toReal_mono _ ( show ∑' x, ( μ j x : ENNReal ) ≤ 1 from _ ) using 1;
  · rw [ tsum_fintype, ENNReal.toReal_sum ];
    exact fun x _ => PMF.apply_ne_top _ _;
  · simp [(μ j).tsum_coe]
  · simp
  · exact (μ j).tsum_coe.le

/-
Character orthogonality applied to `Z₀`:
`|G|·Z₀(ω) = ∑_χ ∏_j (1 + χ(ω_j))`.
-/
lemma card_mul_Z0 {m : ℕ} (ω : Fin m → G) :
    (Fintype.card G : ℂ) * (Z0 ω : ℂ)
      = ∑ χ : AddChar G ℂ, ∏ j, (1 + χ (ω j)) := by
  -- By character orthogonality, we have $\sum_{\chi \in \hat{G}} \chi(a) = |G| \cdot \mathbf{1}_{a=0}$.
  have h_char_ortho (a : G) : ∑ χ : AddChar G ℂ, χ a = (Fintype.card G : ℂ) * if a = 0 then 1 else 0 := by
    split_ifs with ha <;> simp_all +decide [ AddChar.sum_apply_eq_ite ]
  generalize_proofs at *; (
  -- By character orthogonality, we have $\sum_{\chi \in \hat{G}} \prod_{j \in J} \chi(\omega_j) = |G| \cdot \mathbf{1}_{\sum_{j \in J} \omega_j = 0}$.
  have h_char_ortho_prod (J : Finset (Fin m)) : ∑ χ : AddChar G ℂ, ∏ j ∈ J, χ (ω j) = (Fintype.card G : ℂ) * if ∑ j ∈ J, ω j = 0 then 1 else 0 := by
    convert h_char_ortho ( ∑ j ∈ J, ω j ) using 1
    generalize_proofs at *; (
    refine' Finset.sum_congr rfl fun χ _ => _ ; induction J using Finset.induction <;> simp_all +decide [ Finset.prod_insert, Finset.sum_insert ] ;
    exact (AddChar.map_add_eq_mul _ _ _).symm)
  generalize_proofs at *; (
  -- By character orthogonality, we have $\sum_{\chi \in \hat{G}} \prod_{j \in J} \chi(\omega_j) = |G| \cdot \mathbf{1}_{\sum_{j \in J} \omega_j = 0}$, so we can rewrite the sum.
  have h_sum_char_ortho : ∑ χ : AddChar G ℂ, ∏ j, (1 + χ (ω j)) = ∑ χ : AddChar G ℂ, ∑ J ∈ Finset.powerset (Finset.univ : Finset (Fin m)), ∏ j ∈ J, χ (ω j) := by
    simp +decide [ add_comm ( 1 : ℂ ), Finset.prod_add ]
  generalize_proofs at *; (
  rw [ h_sum_char_ortho, Finset.sum_comm ];
  simp_all +decide [ Z0 ];
  simp +decide [ Finset.sum_ite, mul_comm ])))

/-
Squared version: `|G|²·Z₀(ω)² = ∑_{χ,ψ} ∏_j (1 + χ(ω_j) + ψ(ω_j) + (χψ)(ω_j))`.
-/
lemma cardsq_mul_Z0sq {m : ℕ} (ω : Fin m → G) :
    (Fintype.card G : ℂ) ^ 2 * (Z0 ω : ℂ) ^ 2
      = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          ∏ j, (1 + χ (ω j) + ψ (ω j) + (χ * ψ) (ω j)) := by
  -- Apply the result from card_mul_Z0 to rewrite the left-hand side.
  have h_lhs : (Fintype.card G : ℂ) ^ 2 * (Z0 ω : ℂ) ^ 2 = (∑ χ : AddChar G ℂ, ∏ j, (1 + χ (ω j))) * (∑ ψ : AddChar G ℂ, ∏ j, (1 + ψ (ω j))) := by
    rw [← mul_pow, card_mul_Z0]; ring;
  convert h_lhs using 1;
  simp +decide only [mul_sum, sum_mul];
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [ ← Finset.prod_mul_distrib ] ; congr ; ext ; rw [ AddChar.mul_apply ] ; ring;

/-
First moment identity: `|G|·E[Z₀] = M₁`.
-/
lemma identity1 {m : ℕ} (μ : Fin m → PMF G) :
    (Fintype.card G : ℂ) * (meanZ μ : ℂ) = M1 μ := by
  unfold meanZ M1;
  -- By definition of $wgt$, we can rewrite the left-hand side as a sum over all characters.
  have h_sum_char : ∑ ω : (Fin m → G), (∏ j, (μ j (ω j)).toReal) * (∑ χ : AddChar G ℂ, ∏ j, (1 + χ (ω j))) = ∑ χ : AddChar G ℂ, ∏ j, (∑ g : G, (μ j g).toReal * (1 + χ g)) := by
    simp +decide only [Finset.mul_sum _ _ _, prod_sum];
    refine' Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => _ );
    refine' Finset.sum_bij ( fun x _ => fun i _ => x i ) _ _ _ _ <;> simp +decide [ Finset.prod_mul_distrib ];
    · simp +decide [ funext_iff ];
    · exact fun b => ⟨ fun i => b i ( Finset.mem_univ i ), rfl ⟩;
  convert h_sum_char using 1;
  · push_cast [ ← mul_assoc, ← card_mul_Z0 ];
    simp +decide [ mul_comm, mul_left_comm, Finset.mul_sum _ _ _, wgt ];
  · simp +decide [ mul_add, Finset.sum_add_distrib, fourierCoeff ];
    convert rfl;
    convert PMF.tsum_coe ( μ ‹_› );
    rw [ tsum_fintype ] ; norm_cast;
    rw [ ← ENNReal.toReal_eq_one_iff ];
    rw [ ENNReal.toReal_sum ];
    exact fun _ _ => PMF.apply_ne_top _ _

/-
Second moment identity: `|G|²·E[Z₀²] = M₂`.
-/
lemma identity2 {m : ℕ} (μ : Fin m → PMF G) :
    (Fintype.card G : ℂ) ^ 2 * (secmomZ μ : ℂ) = M2 μ := by
  have h_sum : ∑ ω : (Fin m → G), (∏ j, (μ j (ω j)).toReal) * (∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, ∏ j, (1 + χ (ω j) + ψ (ω j) + (χ * ψ) (ω j))) = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (∏ j, (∑ g, ((μ j g).toReal : ℂ) * (1 + χ g + ψ g + (χ * ψ) g))) := by
    simp +decide only [Finset.mul_sum _ _ _];
    simp +decide only [prod_sum];
    refine' Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => _ ) );
    refine' Finset.sum_bij ( fun x _ => fun i _ => x i ) _ _ _ _ <;> simp +decide [ Finset.prod_mul_distrib ];
    · simp +decide [ funext_iff ];
    · exact fun b => ⟨ fun i => b i ( Finset.mem_univ i ), rfl ⟩;
  convert h_sum using 1;
  · norm_num [ cardsq_mul_Z0sq, secmomZ ];
    rw [ Finset.mul_sum _ _ _ ] ; congr ; ext ; norm_cast ; simp +decide [ wgt, Z0 ] ;
    convert congr_arg ( fun x : ℂ => ( ∏ j : Fin m, ( μ j ( ‹Fin m → G› j ) |> ENNReal.toReal : ℂ ) ) * x ) ( cardsq_mul_Z0sq ‹_› ) using 1 <;> try simp only [mul_apply, Z0] <;> ring!;
  · refine' Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => Finset.prod_congr rfl fun j _ => _;
    simp +decide [ fourierCoeff, mul_add, Finset.sum_add_distrib ];
    norm_cast;
    rw [ ← ENNReal.toReal_sum ];
    · rw [ ← ENNReal.toReal_one, ← PMF.tsum_coe ( μ j ) ];
      rw [ tsum_fintype ];
    · exact fun _ _ => ne_of_lt ( PMF.apply_lt_top _ _ )

/-
`M₁ - 2^m` is the sum over nonprincipal characters.
-/
lemma M1_sub {m : ℕ} (μ : Fin m → PMF G) :
    M1 μ - (2 : ℂ) ^ m
      = ∑ χ ∈ (Finset.univ.erase (1 : AddChar G ℂ)), ∏ j, (1 + fourierCoeff μ χ j) := by
  unfold M1; simp +decide [ sub_eq_iff_eq_add ] ;
  norm_num [ fourierCoeff_one ]

/-
Variance in terms of a difference of products over character pairs.
-/
lemma M2_sub_M1sq {m : ℕ} (μ : Fin m → PMF G) :
    M2 μ - (M1 μ) ^ 2
      = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          ((∏ j, (1 + fourierCoeff μ χ j + fourierCoeff μ ψ j + fourierCoeff μ (χ * ψ) j))
            - (∏ j, ((1 + fourierCoeff μ χ j) * (1 + fourierCoeff μ ψ j)))) := by
  simp +decide [ M1, M2, pow_two, Finset.sum_sub_distrib ];
  simp +decide only [Finset.sum_mul _ _ _, mul_sum, prod_mul_distrib]

/-
Mean lower bound: `E[Z₀] ≥ Λ - e`.
-/
lemma meanZ_ge {m : ℕ} (μ : Fin m → PMF G) (ρ : ℝ)
    (hchar : ∀ j : Fin m, ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖fourierCoeff μ χ j‖ ≤ ρ)
    (hmρ : (m : ℝ) * ρ ≤ 1) :
    (2 : ℝ) ^ m / (Fintype.card G : ℝ) - Real.exp 1 ≤ meanZ μ := by
  -- Using the inequality |(meanZ μ) * card - 2^m| ≤ card * exp 1 and the fact that card ≥ 1, we get
  have h_ineq : |(meanZ μ) * (Fintype.card G : ℝ) - 2 ^ m| ≤ (Fintype.card G : ℝ) * Real.exp 1 := by
    have h_ineq : ‖(meanZ μ) * (Fintype.card G : ℂ) - 2 ^ m‖ ≤ (Fintype.card G : ℝ) * Real.exp 1 := by
      have h_sum_bound : ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖∏ j, (1 + fourierCoeff μ χ j)‖ ≤ Real.exp 1 := by
        intro χ hχ
        have h_prod_bound : ∀ j, ‖1 + fourierCoeff μ χ j‖ ≤ 1 + ρ := by
          exact fun j => le_trans ( norm_add_le _ _ ) ( by simpa using hchar j χ hχ );
        rcases m with ( _ | m ) <;> norm_num at *;
        refine' le_trans ( Finset.prod_le_prod₀ ( fun _ _ => norm_nonneg _ ) fun _ _ => h_prod_bound _ ) _;
        norm_num [ ← Real.exp_nat_mul ];
        exact le_trans ( pow_le_pow_left₀ ( by linarith [ show 0 ≤ ρ by exact le_trans ( norm_nonneg _ ) ( hchar 0 χ hχ ) ] ) ( show 1 + ρ ≤ Real.exp ( ρ ) by linarith [ Real.add_one_le_exp ρ ] ) _ ) ( by rw [ ← Real.exp_nat_mul ] ; norm_num; nlinarith [ show 0 ≤ ρ by exact le_trans ( norm_nonneg _ ) ( hchar 0 χ hχ ) ] );
      have h_sum_bound : ‖(meanZ μ : ℂ) * (Fintype.card G : ℂ) - 2 ^ m‖ ≤ ∑ χ ∈ (Finset.univ.erase (1 : AddChar G ℂ)), ‖∏ j, (1 + fourierCoeff μ χ j)‖ := by
        have h_sum_bound : (meanZ μ : ℂ) * (Fintype.card G : ℂ) - 2 ^ m = ∑ χ ∈ (Finset.univ.erase (1 : AddChar G ℂ)), ∏ j, (1 + fourierCoeff μ χ j) := by
          rw [mul_comm, identity1, M1_sub];
        exact h_sum_bound ▸ norm_sum_le _ _;
      refine le_trans h_sum_bound <| le_trans ( Finset.sum_le_sum fun x hx => ‹∀ χ : AddChar G ℂ, χ ≠ 1 → ‖∏ j, ( 1 + fourierCoeff μ χ j )‖ ≤ Real.exp 1› x <| Finset.ne_of_mem_erase hx ) ?_ ; norm_num [ AddChar.card_eq ];
      exact mul_le_mul_of_nonneg_right ( mod_cast Nat.pred_le _ ) ( Real.exp_nonneg _ );
    norm_cast at *;
  rw [ div_sub', div_le_iff₀ ] <;> nlinarith [ abs_le.mp h_ineq, show ( Fintype.card G : ℝ ) ≥ 1 from mod_cast Fintype.card_pos ]

/-- Elementary: `(1 + t)^k ≤ exp (k·t)` for `t ≥ 0`. -/
lemma one_add_pow_le_exp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k ≤ Real.exp ((k : ℝ) * t) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) k

/-- Elementary: a product of complex numbers of norm at most `B` has norm at most `B^{card}`. -/
lemma norm_prod_le_pow {ι : Type*} [Fintype ι] (f : ι → ℂ) (B : ℝ)
    (hB : ∀ i, ‖f i‖ ≤ B) : ‖∏ i, f i‖ ≤ B ^ (Fintype.card ι) := by
  refine le_trans (norm_prod_le _ _) ?_
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hB i)) ?_
  rw [Finset.prod_const, Finset.card_univ]

/-- `(1+ρ)^m ≤ e`. -/
lemma pow_bound_e {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hmρ : (m:ℝ)*ρ ≤ 1) :
    (1 + ρ)^m ≤ Real.exp 1 :=
  le_trans (one_add_pow_le_exp hρ m) (Real.exp_le_exp.mpr hmρ)

/-- `((1+ρ)(1+ρ))^m ≤ e²`. -/
lemma pow_bound_e2 {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hmρ : (m:ℝ)*ρ ≤ 1) :
    ((1+ρ)*(1+ρ))^m ≤ Real.exp 2 := by
  rw [mul_pow]
  calc (1+ρ)^m * (1+ρ)^m ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul (pow_bound_e hρ hmρ) (pow_bound_e hρ hmρ) (by positivity) (Real.exp_nonneg _)
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num

/-- `(2(1+ρ))^m ≤ 2^m·e`. -/
lemma pow_bound_2e {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hmρ : (m:ℝ)*ρ ≤ 1) :
    (2*(1+ρ))^m ≤ 2^m * Real.exp 1 := by
  rw [mul_pow]; gcongr; exact pow_bound_e hρ hmρ

/-- `(1+3ρ)^m ≤ e³`. -/
lemma pow_bound_e3 {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hmρ : (m:ℝ)*ρ ≤ 1) :
    (1 + 3*ρ)^m ≤ Real.exp 3 := by
  refine le_trans (one_add_pow_le_exp (by linarith) m) (Real.exp_le_exp.mpr ?_)
  have : (m:ℝ) * (3*ρ) = 3 * ((m:ℝ)*ρ) := by ring
  rw [this]; linarith

/-
Norm bound on the per-pair difference term.
-/
lemma norm_Dterm_le {m : ℕ} (μ : Fin m → PMF G) (ρ : ℝ)
    (hchar : ∀ j : Fin m, ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖fourierCoeff μ χ j‖ ≤ ρ)
    (hmρ : (m : ℝ) * ρ ≤ 1) (χ ψ : AddChar G ℂ) :
    ‖(∏ j, (1 + fourierCoeff μ χ j + fourierCoeff μ ψ j + fourierCoeff μ (χ * ψ) j))
        - (∏ j, ((1 + fourierCoeff μ χ j) * (1 + fourierCoeff μ ψ j)))‖
      ≤ (if χ * ψ = 1 then (2 : ℝ) ^ m * Real.exp 1 + Real.exp 2 else Real.exp 3 + Real.exp 2) := by
  by_cases hχ : χ = 1 <;> by_cases hψ : ψ = 1;
  · simp_all +decide [ fourierCoeff_one ];
    norm_num;
    positivity;
  · simp_all +decide [ add_mul, mul_add ];
    simp_all +decide [ ← add_assoc, fourierCoeff_one ];
    positivity;
  · simp_all +decide [ Finset.prod_mul_distrib ];
    simp_all +decide [ fourierCoeff_one ];
    rw [ show ( ∏ x : Fin m, ( 1 + fourierCoeff μ χ x + 1 + fourierCoeff μ χ x ) ) = ( ∏ x : Fin m, ( 1 + fourierCoeff μ χ x ) ) * ( 2 : ℂ ) ^ m by
          rw [ Finset.prod_congr rfl fun _ _ => show ( 1 + fourierCoeff μ χ _ + 1 + fourierCoeff μ χ _ ) = ( 1 + fourierCoeff μ χ _ ) * 2 by ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin ] ] ; ring_nf ;
    norm_num ; positivity;
  · by_cases hm : m = 0;
    · subst hm; norm_num; split_ifs <;> positivity;
    · refine' le_trans ( norm_sub_le _ _ ) _;
      split_ifs;
      · refine' add_le_add _ _;
        · refine' le_trans ( norm_prod_le_pow _ _ _ ) _;
          exact 2 * ( 1 + ρ );
          · intro j; rw [ ‹χ * ψ = 1› ] ; norm_num [ fourierCoeff_one ] ;
            have := hchar j χ hχ; have := hchar j ψ hψ; norm_num at *;
            exact le_trans ( norm_add_le _ _ ) ( by linarith [ norm_add_le ( 1 + fourierCoeff μ χ j ) ( fourierCoeff μ ψ j ), norm_add_le ( 1 : ℂ ) ( fourierCoeff μ χ j ), norm_add_le ( 1 : ℂ ) ( fourierCoeff μ ψ j ), show ‖ ( 1 : ℂ )‖ = 1 by norm_num ] );
          · convert pow_bound_2e _ _ using 1;
            · norm_num;
            · exact le_trans ( norm_nonneg _ ) ( hchar ⟨ 0, Nat.pos_of_ne_zero hm ⟩ χ hχ );
            · aesop;
        · refine' le_trans ( norm_prod_le_pow _ _ _ ) _;
          exact ( 1 + ρ ) * ( 1 + ρ );
          · intro i; rw [ norm_mul ] ; gcongr;
            · exact add_nonneg zero_le_one ( le_trans ( norm_nonneg _ ) ( hchar i χ hχ ) );
            · exact le_trans ( norm_add_le _ _ ) ( by norm_num; linarith [ hchar i χ hχ ] );
            · exact le_trans ( norm_add_le _ _ ) ( by norm_num; linarith [ hchar i ψ hψ ] );
          · convert pow_bound_e2 _ _ using 1;
            · exact le_trans ( norm_nonneg _ ) ( hchar ⟨ 0, Nat.pos_of_ne_zero hm ⟩ χ hχ );
            · simpa using hmρ;
      · refine' add_le_add _ _;
        · refine' le_trans ( norm_prod_le_pow _ _ _ ) _;
          exact 1 + 3 * ρ;
          · intro i;
            refine' le_trans ( norm_add_le _ _ ) _;
            refine' le_trans ( add_le_add ( norm_add_le _ _ ) le_rfl ) _;
            refine' le_trans ( add_le_add_three ( norm_add_le _ _ ) ( hchar i ψ hψ ) ( hchar i ( χ * ψ ) ‹_› ) ) _ ; norm_num ; linarith [ hchar i χ hχ ];
          · convert pow_bound_e3 _ _ using 1;
            · exact le_trans ( norm_nonneg _ ) ( hchar ⟨ 0, Nat.pos_of_ne_zero hm ⟩ χ hχ );
            · aesop;
        · refine' le_trans ( norm_prod_le_pow _ _ _ ) _;
          exact ( 1 + ρ ) * ( 1 + ρ );
          · intro i; rw [ norm_mul ] ; gcongr;
            · exact add_nonneg zero_le_one ( le_trans ( norm_nonneg _ ) ( hchar i χ hχ ) );
            · exact le_trans ( norm_add_le _ _ ) ( by norm_num; linarith [ hchar i χ hχ ] );
            · exact le_trans ( norm_add_le _ _ ) ( by norm_num; linarith [ hchar i ψ hψ ] );
          · convert pow_bound_e2 _ _ using 1;
            · exact le_trans ( norm_nonneg _ ) ( hchar ⟨ 0, Nat.pos_of_ne_zero hm ⟩ χ hχ );
            · simpa using hmρ

/-- The character-pair sum `∑_{χ,ψ} (A if χψ=1 else B) ≤ A·|G| + B·|G|²`. -/
lemma sum_ite_pairs_le (A B : ℝ) (hB : 0 ≤ B) :
    ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (if χ * ψ = 1 then A else B)
      ≤ A * (Fintype.card G) + B * (Fintype.card G) ^ 2 := by
  have hcard : Fintype.card (AddChar G ℂ) = Fintype.card G := AddChar.card_eq
  have hinner : ∀ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (if χ * ψ = 1 then A else B)
      ≤ A + B * (Fintype.card G) := by
    intro χ
    calc ∑ ψ : AddChar G ℂ, (if χ * ψ = 1 then A else B)
        ≤ ∑ ψ : AddChar G ℂ, ((if ψ = χ⁻¹ then A else 0) + B) := by
          apply Finset.sum_le_sum
          intro ψ _
          by_cases h : χ * ψ = 1
          · have hψ : ψ = χ⁻¹ := (mul_eq_one_iff_inv_eq.mp h).symm
            simp [hψ, hB]
          · have hψ : ψ ≠ χ⁻¹ := by rintro rfl; exact h (mul_inv_cancel χ)
            simp [h, hψ]
      _ = A + B * (Fintype.card G) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ χ⁻¹ (fun _ => A)]
          simp [Finset.sum_const, Finset.card_univ, hcard, mul_comm]
  calc ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (if χ * ψ = 1 then A else B)
      ≤ ∑ χ : AddChar G ℂ, (A + B * (Fintype.card G)) := Finset.sum_le_sum (fun χ _ => hinner χ)
    _ = A * (Fintype.card G) + B * (Fintype.card G) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, hcard]; ring

/-
Variance upper bound: `Var(Z₀) ≤ e·Λ + (e³ + 2e²)`.
-/
lemma varZ_le {m : ℕ} (μ : Fin m → PMF G) (ρ : ℝ)
    (hchar : ∀ j : Fin m, ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖fourierCoeff μ χ j‖ ≤ ρ)
    (hmρ : (m : ℝ) * ρ ≤ 1) :
    secmomZ μ - (meanZ μ) ^ 2
      ≤ Real.exp 1 * ((2 : ℝ) ^ m / (Fintype.card G : ℝ)) + (Real.exp 3 + 2 * Real.exp 2) := by
  -- In Steps 1-2, we develop the variance bound n^2 V ≤ |M2 - M1^2|.
  have h_var_le : (Fintype.card G : ℝ) ^ 2 * (secmomZ μ - (meanZ μ) ^ 2) ≤ ‖M2 μ - (M1 μ) ^ 2‖ := by
    convert Complex.re_le_norm _ using 1;
    convert congr_arg Complex.re ( congrArg₂ ( · - · ) ( identity2 μ ) ( congr_arg ( · ^ 2 ) ( identity1 μ ) ) ) using 1 ; norm_cast ; norm_num ; ring_nf!;
  -- In Steps 3-4, we bound the norm by a sum.
  have h_norm_le_sum : ‖M2 μ - (M1 μ) ^ 2‖ ≤ (2^m * Real.exp 1 + Real.exp 2) * (Fintype.card G) + (Real.exp 3 + Real.exp 2) * (Fintype.card G) ^ 2 := by
    convert sum_ite_pairs_le ( 2^m * Real.exp 1 + Real.exp 2 ) ( Real.exp 3 + Real.exp 2 ) ( by positivity ) |> le_trans ( ?_ ) using 1;
    rw [ M2_sub_M1sq ];
    refine' le_trans ( norm_sum_le _ _ ) ( Finset.sum_le_sum fun χ _ => le_trans ( norm_sum_le _ _ ) ( Finset.sum_le_sum fun ψ _ => _ ) );
    convert norm_Dterm_le μ ρ hchar hmρ χ ψ using 1;
  rw [ mul_div, mul_comm ];
  rw [ div_add', le_div_iff₀ ] <;> nlinarith [ show ( Fintype.card G : ℝ ) ≥ 1 by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ 0 ⟩, Real.exp_pos 1, Real.exp_pos 2, Real.exp_pos 3, mul_le_mul_of_nonneg_left ( show ( Fintype.card G : ℝ ) ≥ 1 by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ 0 ⟩ ) ( Real.exp_nonneg 1 ), mul_le_mul_of_nonneg_left ( show ( Fintype.card G : ℝ ) ≥ 1 by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ 0 ⟩ ) ( Real.exp_nonneg 2 ), mul_le_mul_of_nonneg_left ( show ( Fintype.card G : ℝ ) ≥ 1 by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ 0 ⟩ ) ( Real.exp_nonneg 3 ) ]

/-
`Z₀(ω) = 1` exactly when no nonempty subset of coordinates sums to `0`.
-/
omit [Fintype G] in
lemma Z0_eq_one_iff {m : ℕ} (ω : Fin m → G) :
    Z0 ω = 1 ↔ ∀ J : Finset (Fin m), J.Nonempty → ∑ j ∈ J, ω j ≠ 0 := by
  constructor;
  · intro h J hJ hsum;
    contrapose! h;
    refine' ne_of_gt ( Finset.one_lt_card.mpr ⟨ ∅, _, J, _, _ ⟩ ) <;> aesop;
  · intro h;
    refine' Finset.card_eq_one.mpr ⟨ ∅, _ ⟩;
    grind

/-
Chebyshev core: the weighted probability that `Z₀ = 1` is at most
`Var / (E[Z₀] - 1)²`.
-/
lemma cheb_core {m : ℕ} (μ : Fin m → PMF G) (hM : meanZ μ ≠ 1) :
    ∑ ω : (Fin m → G), wgt μ ω * (if Z0 ω = 1 then (1 : ℝ) else 0)
      ≤ (secmomZ μ - (meanZ μ) ^ 2) / (meanZ μ - 1) ^ 2 := by
  rw [ le_div_iff₀ ( sq_pos_of_ne_zero ( sub_ne_zero_of_ne hM ) ) ];
  -- By definition of variance, we know that
  have h_var : ∑ ω, wgt μ ω * ((Z0 ω : ℝ) - meanZ μ) ^ 2 = secmomZ μ - (meanZ μ) ^ 2 := by
    unfold secmomZ meanZ;
    simp +decide only [sub_sq, mul_comm, mul_assoc, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib];
    simp +decide [ ← mul_assoc, ← Finset.sum_mul _ _ _, sum_wgt ] ; ring;
  rw [ ← h_var, Finset.sum_mul _ _ _ ];
  refine Finset.sum_le_sum fun ω _ => ?_;
  split_ifs <;> simp_all +decide;
  · exact le_of_eq ( by ring );
  · exact mul_nonneg ( wgt_nonneg μ ω ) ( sq_nonneg _ )

/-- Pure real-analysis step behind the final Chebyshev bound. -/
lemma final_arith (Λ mean secmom K e : ℝ)
    (hΛ1 : 1 ≤ Λ) (hmean : Λ - e ≤ mean)
    (hvar : secmom - mean ^ 2 ≤ e * Λ + K)
    (hbig : 2 * (e + 1) ≤ Λ) (hK : 0 ≤ K) (he : 0 ≤ e) :
    (secmom - mean ^ 2) / (mean - 1) ^ 2 ≤ (4 * e + 4 * K) / Λ := by
  have hΛpos : 0 < Λ := by linarith
  have hm1 : Λ / 2 ≤ mean - 1 := by nlinarith
  have hdpos : 0 < (Λ / 2) ^ 2 := by positivity
  have hden : (Λ / 2) ^ 2 ≤ (mean - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
  have hcnn : 0 ≤ e * Λ + K := by positivity
  have step1 : (secmom - mean ^ 2) / (mean - 1) ^ 2 ≤ (e * Λ + K) / (Λ / 2) ^ 2 :=
    div_le_div₀ hcnn hvar hdpos hden
  refine step1.trans ?_
  rw [div_le_div_iff₀ hdpos hΛpos]
  nlinarith [mul_nonneg hK (by linarith : (0:ℝ) ≤ Λ - 1), sq_nonneg Λ]

/-
The packaged statement of Lemma 3.1, matching
`Erdos768.subset_product_hits_identity`.
-/
theorem subset_product_core :
    ∃ (Λ₀ C₁ : ℝ), 0 < Λ₀ ∧ 0 < C₁ ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (m : ℕ)
        (μ : Fin m → PMF G) (ρ : ℝ),
        (∀ j : Fin m, ∀ χ : AddChar G ℂ, χ ≠ 1 →
            ‖∑ g : G, (μ j g).toReal * χ g‖ ≤ ρ) →
        (m : ℝ) * ρ ≤ 1 →
        Λ₀ ≤ (2 : ℝ) ^ m / (Fintype.card G : ℝ) →
        (∑ ω : (Fin m → G),
            (∏ j, (μ j (ω j)).toReal) *
              (if ∀ J : Finset (Fin m), J.Nonempty → ∑ j ∈ J, ω j ≠ 0 then (1 : ℝ)
               else 0))
          ≤ C₁ * (Fintype.card G : ℝ) / (2 : ℝ) ^ m := by
  refine' ⟨ 2 * (Real.exp 1 + 1), 4 * Real.exp 1 + 4 * ( Real.exp 3 + 2 * Real.exp 2 ), by positivity, by positivity, _ ⟩;
  intros G _ _ m μ ρ h_char h_mρ h_bound
  set n := (Fintype.card G : ℝ)
  set Λ := (2 : ℝ) ^ m / n
  set e := Real.exp 1
  set K := Real.exp 3 + 2 * Real.exp 2;
  -- Apply the Chebyshev bound and final_arith lemma.
  have h_cheb : (∑ ω : (Fin m → G), (∏ j, ((μ j) (ω j)).toReal) * (if Z0 ω = 1 then (1 : ℝ) else 0)) ≤ (secmomZ μ - (meanZ μ) ^ 2) / (meanZ μ - 1) ^ 2 := by
    apply (show _ from cheb_core μ ?_) ;
    have := meanZ_ge μ ρ h_char h_mρ;
    linarith [ Real.add_one_le_exp 1 ];
  convert h_cheb.trans _ using 1;
  · simp +decide only [Z0_eq_one_iff];
  · convert final_arith Λ ( meanZ μ ) ( secmomZ μ ) K e _ _ _ _ _ _ using 1;
    any_goals positivity;
    · rw [ div_div_eq_mul_div ];
    · linarith [ Real.add_one_le_exp 1 ];
    · convert meanZ_ge μ ρ _ h_mρ using 1;
      exact h_char;
    · convert varZ_le μ ρ h_char h_mρ using 1;
    · exact h_bound

end SubsetProduct

end Erdos768

-- Compression and canonical fiber estimates adapted from the same licensed source.
open scoped Classical BigOperators
namespace Erdos768
/-- The ordered `k`-fold divisor function
`d_k(n) = #{ (n₁,…,n_k) : n₁⋯n_k = n }`.  For `n ≥ 1` each factor divides `n`,
so we may search inside `(divisors n)^k`. -/
noncomputable def dk (k n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => n.divisors)).filter
    (fun f => ∏ i, f i = n)).card

/-- The number of distinct prime factors, `ω(n) = #{ p prime : p ∣ n }`. -/
abbrev omegaCount (n : ℕ) : ℕ := n.primeFactors.card

/-- The number of divisors, `τ(n) = #{ d : d ∣ n }`. -/
abbrev tauCount (n : ℕ) : ℕ := n.divisors.card

/-- The radical `rad(n) = ∏_{p ∣ n} p`. -/
abbrev rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- `s_r = 1 + ⌊log₂ r⌋`, the length of the canonical homogeneous subsequence. -/
def sr (r : ℕ) : ℕ := 1 + Nat.log 2 r

/-- `h_r = ⌊s_r / 2⌋`, the number of initial rows used in the compression. -/
def hr (r : ℕ) : ℕ := sr r / 2

/-- `H_t = ⌈log(t+2)/(2 log 2)⌉ + 3`, a uniform bound for `h_r` over `r ≤ t`.
The additive constant `3` is a safety margin ensuring `h_r ≤ H_t` uniformly for
every `r ≤ t` and absorbing the one-prime branch and small values of `t`. -/
noncomputable def Ht (t : ℕ) : ℕ := ⌈Real.log (t + 2) / (2 * Real.log 2)⌉₊ + 3

end Erdos768

/-!
# Erdős Problem 768 — canonical compression scaffold (Sections 7–9)

This file develops the canonical-witness / deterministic homogeneous-sequence
construction underlying `Erdos768.canonical_compression_exists`.  Together with
`RequestProject/Canonical.lean` (which assembles the canonical fiber bound and is
imported by `RequestProject/UpperBound.lean`), it now fully discharges
`canonical_compression_exists`.
-/

open scoped Classical BigOperators
open Finset

namespace Erdos768Comp

open Erdos768

/-- Canonical Sylow witness: least divisor `d > 1` of `n` with `d ≡ 1 (mod p)`. -/
noncomputable def Dwit (n p : ℕ) : ℕ :=
  (n.divisors.filter (fun d => 1 < d ∧ d % p = 1)).min.getD 0

/-- One deterministic majority-halving step on a finset of primes of `n`. -/
noncomputable def step (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    let q := S.max' h
    let rest := S.erase q
    let Splus := rest.filter (fun r => r ∣ Dwit n q)
    let Szero := rest.filter (fun r => ¬ r ∣ Dwit n q)
    if Szero.card < Splus.card then Splus else Szero
  else S

/-- Iterated selection sets `S_i`. -/
noncomputable def Siter (n : ℕ) (S0 : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S0
  | (i+1) => step n (Siter n S0 i)

/-- The `i`-th selected prime (0-indexed): the maximum of `S_i`. -/
noncomputable def qsel (n : ℕ) (S0 : Finset ℕ) (i : ℕ) : ℕ :=
  (Siter n S0 i).max.getD 0

/-
**Row-homogeneity (core of Lemma 7.1).**  Every element remaining after the
`(i+1)`-st selection stands in the same divisibility relation to the witness of
the `i`-th selected prime: they all divide `D_{q_i}`, or none of them does.
-/
theorem homog (n : ℕ) (S0 : Finset ℕ) (i : ℕ) (a b : ℕ)
    (ha : a ∈ Siter n S0 (i+1)) (hb : b ∈ Siter n S0 (i+1)) :
    (a ∣ Dwit n (qsel n S0 i)) ↔ (b ∣ Dwit n (qsel n S0 i)) := by
  by_cases h_nonempty : (Siter n S0 i).Nonempty;
  · unfold Siter at ha hb;
    unfold step at ha hb;
    unfold qsel;
    rw [ show ( Siter n S0 i ).max = some ( Siter n S0 i |> Finset.max' <| h_nonempty ) from ?_ ];
    · grind;
    · exact le_antisymm ( Finset.sup_le fun x hx => WithBot.coe_le_coe.mpr <| Finset.le_max' _ _ hx ) ( Finset.le_sup ( f := WithBot.some ) <| Finset.max'_mem _ h_nonempty );
  · simp_all +decide [ Siter ];
    unfold step at ha hb; aesop;

/-
The defining set of the canonical witness is nonempty for `n ∈ Acal` and a
prime `p ∣ n`.
-/
theorem Dwit_spec (n p : ℕ) (hn : n ∈ Acal) (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    Dwit n p ∣ n ∧ 1 < Dwit n p ∧ Dwit n p % p = 1 := by
  unfold Dwit;
  unfold Acal at hn; simp_all +decide [ SylowDivisor ] ;
  obtain ⟨ d, hd₁, hd₂, hd₃ ⟩ := hn p hp hpn; have := Finset.min_of_mem ( show d ∈ { d ∈ n.divisors | 1 < d ∧ d % p = 1 } from by aesop ) ; simp_all +decide [ Finset.min ] ;
  rcases this with ⟨ b, hb ⟩ ; rw [ hb ] ; simp +decide [ Option.getD ] ;
  have := Finset.mem_of_min hb; aesop;

/-
`p` never divides its canonical witness.
-/
theorem Dwit_not_dvd (n p : ℕ) (hn : n ∈ Acal) (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    ¬ p ∣ Dwit n p := by
  convert Nat.dvd_iff_mod_eq_zero.not.mpr _;
  rw [ Dwit_spec _ _ hn hp hpn hn0 |>.2.2 ] ; aesop

/-
**Lemma 8.1 (one-bit valuation completion).**  Let `Q` be squarefree, `n = m*Q`
and `D ∣ n`.  With `a = gcd(D,m)`, for each prime `q ∣ Q` the excess
`v_q(D) - v_q(a)` is `0` or `1`, and `D = a * ∏_{q ∣ Q} q^{v_q(D)-v_q(a)}`.
-/
theorem valuation_bit (Q m D : ℕ) (hQ : Squarefree Q) (hm : m ≠ 0)
    (hD : D ∣ m * Q) (hD0 : D ≠ 0) :
    (∀ q ∈ Q.primeFactors, D.factorization q - (Nat.gcd D m).factorization q ≤ 1) ∧
      D = Nat.gcd D m * ∏ q ∈ Q.primeFactors,
        q ^ (D.factorization q - (Nat.gcd D m).factorization q) := by
  let r := D / D.gcd m
  have hprod : D.gcd m * r = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D m)
  have hr : r ≠ 0 := by intro h; exact hD0 (by simpa [h] using hprod.symm)
  have hexp (q : ℕ) : r.factorization q =
      D.factorization q - (D.gcd m).factorization q := by
    simp only [r, Nat.factorization_div (Nat.gcd_dvd_left D m), Finsupp.tsub_apply]
  have hle (q : ℕ) : r.factorization q ≤ Q.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hD0 (mul_ne_zero hm hQ.ne_zero)).2 hD q
    rw [Nat.factorization_mul hm hQ.ne_zero] at h
    rw [hexp, Nat.factorization_gcd hD0 hm]
    simp only [Finsupp.add_apply, Finsupp.inf_apply] at *
    omega
  refine ⟨fun q _ => (hexp q ▸ hle q).trans (hQ.natFactorization_le_one q), ?_⟩
  calc
    D = D.gcd m * r := hprod.symm
    _ = _ := by
      congr 1
      simp_rw [← hexp]
      refine (Nat.prod_primeFactors_pow_factorization hr).trans (Finset.prod_subset ?_ ?_)
      · exact Nat.primeFactors_mono ((Nat.factorization_le_iff_dvd hr hQ.ne_zero).1 hle) hQ.ne_zero
      · intro p _ hp
        have hz : r.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          exact hp
        simp [hz]

/-! ### The per-`r` selection structure -/

/-- Top-`r` distinct prime factors of `n` (the starting set `S_0`). -/
noncomputable def topR (n r : ℕ) : Finset ℕ :=
  ((n.primeFactors.sort (· ≥ ·)).take r).toFinset

/-- The `i`-th selected prime for the run started at `topR n r`. -/
noncomputable def qi (n r i : ℕ) : ℕ := qsel n (topR n r) i

/-- Whether row `i` is a positive row (majority divides the witness). -/
noncomputable def rowPos (n r i : ℕ) : Prop :=
  (((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => ¬ z ∣ Dwit n (qi n r i))).card
    < (((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => z ∣ Dwit n (qi n r i))).card

/-- Positive-row index set among the first `h_r` rows. -/
noncomputable def Iplus (n r : ℕ) : Finset ℕ := (Finset.range (hr r)).filter (fun i => rowPos n r i)

/-- Zero-row index set among the first `h_r` rows. -/
noncomputable def Izero (n r : ℕ) : Finset ℕ := (Finset.range (hr r)).filter (fun i => ¬ rowPos n r i)

/-- Number of positive rows. -/
noncomputable def hplus (n r : ℕ) : ℕ := (Iplus n r).card

/-- Deleted-slot index set `E = I₀ ∪ {h,…,h+h₊-1}`. -/
noncomputable def Esel (n r : ℕ) : Finset ℕ := Izero n r ∪ Finset.Ico (hr r) (hr r + hplus n r)

/-- The deleted squarefree divisor `Q_r(n) = ∏_{j∈E} q_j`. -/
noncomputable def Qr (n r : ℕ) : ℕ := ∏ j ∈ Esel n r, qi n r j

/-
Selection sets are contained in the starting set `topR n r`.
-/
theorem Siter_subset (n r i : ℕ) : Siter n (topR n r) i ⊆ topR n r := by
  induction' i with i ih;
  · rfl;
  · simp_all +decide [ Siter, step ];
    grind

/-
`topR n r ⊆ n.primeFactors`.
-/
theorem topR_subset (n r : ℕ) : topR n r ⊆ n.primeFactors := by
  intro z hz
  simp [topR] at hz;
  exact Finset.mem_sort ( α := ℕ ) ( fun x1 x2 => x2 ≤ x1 ) |>.1 ( List.mem_of_mem_take hz )

/-
When `r ≤ ω(n)`, `topR n r` has exactly `r` elements.
-/
theorem topR_card (n r : ℕ) (hrn : r ≤ omegaCount n) : (topR n r).card = r := by
  -- The list `L := n.primeFactors.sort (· ≥ ·)` is `Nodup` (`Finset.sort_nodup`) and has length `n.primeFactors.card = omegaCount n` (`Finset.length_sort`).
  set L := n.primeFactors.sort (· ≥ ·)
  have hL_nodup : L.Nodup := by
    exact Finset.sort_nodup _ _
  have hL_length : L.length = omegaCount n := by
    aesop;
  change (L.take r).toFinset.card = r
  rw [List.toFinset_card_of_nodup (hL_nodup.sublist (List.take_sublist ..)), List.length_take, hL_length, min_eq_left hrn]

/-
Halving bound: one step keeps at least `⌈(|S|-1)/2⌉` elements.
-/
theorem step_card_ge (n : ℕ) (S : Finset ℕ) :
    S.card / 2 ≤ (step n S).card := by
  by_cases hS : S.Nonempty;
  · unfold step;
    split_ifs;
    have h_card : (Finset.filter (fun r => r ∣ Dwit n (S.max' hS)) (S.erase (S.max' hS))).card + (Finset.filter (fun r => ¬r ∣ Dwit n (S.max' hS)) (S.erase (S.max' hS))).card = S.card - 1 := by
      rw [ Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem ( Finset.max'_mem _ hS ) ];
    grind;
  · aesop

/-
The selection sets stay large: for `i ≤ ⌊log₂ r⌋`, `2^(⌊log₂ r⌋ - i) ≤ |S_i|`
provided `r ≤ ω(n)`.
-/
theorem Siter_card_ge (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i ≤ Nat.log 2 r) :
    2 ^ (Nat.log 2 r - i) ≤ (Siter n (topR n r) i).card := by
  induction' i with i ih <;> norm_num at *;
  · rw [ show Siter n ( topR n r ) 0 = topR n r from rfl, topR_card n r hrn ] ; exact Nat.pow_log_le_self 2 ( by linarith );
  · rw [ show Nat.log 2 r - i = ( Nat.log 2 r - ( i + 1 ) ) + 1 by omega, pow_succ' ] at *;
    exact le_trans ( by omega ) ( step_card_ge _ _ )

/-
For `i < s_r` (and `r ≤ ω(n)`), `S_i` is nonempty, so `q_i` is a genuine prime
factor of `n`.
-/
theorem qi_mem_primeFactors (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    qi n r i ∈ n.primeFactors := by
  refine' Finset.mem_of_subset ( Siter_subset n r i ) _ |> Finset.mem_of_subset ( topR_subset n r );
  have hq_in_Siter : qi n r i = (Siter n (topR n r) i).max.getD 0 := by
    rfl;
  have h_nonempty : (Siter n (topR n r) i).Nonempty := by
    have h_card : 2 ^ (Nat.log 2 r - i) ≤ (Siter n (topR n r) i).card := by
      apply Siter_card_ge n r i hr1 hrn (by
      exact Nat.le_of_lt_succ ( by rw [ show sr r = 1 + Nat.log 2 r from rfl ] at hi; linarith ));
    exact Finset.card_pos.mp ( lt_of_lt_of_le ( by positivity ) h_card );
  have := Finset.max_of_nonempty h_nonempty;
  obtain ⟨ a, ha ⟩ := this; simp_all +decide [ Finset.max_eq_sup_coe ] ;
  have := Finset.mem_of_max ha; aesop;

/-
The selected primes strictly decrease: `q_{i+1} < q_i` while selections last.
-/
theorem qi_strictAnti (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i + 1 < sr r) :
    qi n r (i+1) < qi n r i := by
  -- By definition of `Siter`, we know that `Siter n (topR n r) (i + 1)` is a subset of `Siter n (topR n r) i` with at least one element removed.
  have h_subset : Siter n (topR n r) (i + 1) ⊆ (Siter n (topR n r) i).erase (qi n r i) := by
    unfold qi;
    unfold qsel;
    rw [ show Siter n ( topR n r ) ( i + 1 ) = step n ( Siter n ( topR n r ) i ) from rfl ] ; unfold step; split_ifs <;> simp_all +decide [ Finset.subset_iff ] ;
    split_ifs <;> simp_all +decide [ Option.getD ];
    · cases h : Finset.max ( Siter n ( topR n r ) i ) <;> simp_all +decide [ Finset.max' ];
      · simp_all +decide [ Finset.max ];
      · intro x hx₁ hx₂ hx₃; contrapose! hx₁; simp_all +decide [ Finset.max_eq_sup_coe ] ;
        exact le_antisymm ( Finset.le_sup' ( fun x => x ) hx₂ ) ( Finset.sup'_le _ _ fun x hx => WithBot.coe_le_coe.mp <| h ▸ Finset.le_sup ( f := WithBot.some ) hx );
    · cases h : ( Siter n ( topR n r ) i ).max <;> simp_all +decide [ Finset.max' ];
      · simp_all +decide [ Finset.max ];
      · intro x hx₁ hx₂ hx₃; contrapose! hx₁; simp_all +decide [ Finset.max_eq_sup_coe ] ;
        exact le_antisymm ( Finset.le_sup' ( fun x => x ) hx₂ ) ( Finset.sup'_le _ _ fun x hx => WithBot.coe_le_coe.mp <| h ▸ Finset.le_sup ( f := WithBot.some ) hx );
  -- Since `Siter n (topR n r) (i + 1)` is a subset of `Siter n (topR n r) i` with at least one element removed, its maximum element must be strictly less than the maximum element of `Siter n (topR n r) i`.
  have h_max_lt : ∀ {S T : Finset ℕ}, S ⊆ T.erase (T.max.getD 0) → S.Nonempty → S.max.getD 0 < T.max.getD 0 := by
    intro S T hST hS_nonempty
    have h_max_lt : ∀ x ∈ S, x < T.max.getD 0 := by
      intro x hx; have := hST hx; simp_all +decide [ Finset.subset_iff ] ;
      have := Finset.le_max ( hST hx |>.2 ) ; cases h : T.max <;> simp_all +decide ;
      exact lt_of_le_of_ne this ( hST hx |>.1 );
    obtain ⟨ x, hx ⟩ := Finset.max_of_nonempty hS_nonempty;
    exact hx.symm ▸ h_max_lt x ( Finset.mem_of_max hx );
  apply h_max_lt h_subset;
  have := Siter_card_ge n r ( i + 1 ) hr1 hrn ( by linarith [ show sr r = 1 + Nat.log 2 r from rfl ] ) ; contrapose! this; aesop;

/-! ### Basic arithmetic of the index bounds -/

/-
`2 * h_r ≤ s_r`.
-/
theorem two_hr_le_sr (r : ℕ) : 2 * hr r ≤ sr r := by
  exact Nat.mul_div_le _ _

/-
`h₊ ≤ h_r`.
-/
theorem hplus_le_hr (n r : ℕ) : hplus n r ≤ hr r := by
  exact Finset.card_filter_le _ _ |> le_trans <| by simp +decide [ hr ] ;

/-
Every deleted slot index is `< s_r`.
-/
theorem Esel_lt_sr (n r j : ℕ) (hj : j ∈ Esel n r) : j < sr r := by
  cases Finset.mem_union.mp hj;
  · exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp ‹_› |>.1 ) ) ( by linarith [ two_hr_le_sr r ] );
  · linarith [ Finset.mem_Ico.mp ‹_›, hplus_le_hr n r, two_hr_le_sr r ]

/-
The selected primes are strictly decreasing in the index, over `[0, s_r)`.
-/
theorem qi_lt_of_lt (n r j k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hjk : j < k) (hk : k < sr r) : qi n r k < qi n r j := by
  induction' hjk with k hk ih;
  · exact qi_strictAnti n r j hr1 hrn hk;
  · exact lt_trans ( qi_strictAnti n r k hr1 hrn hk ) ( ih ( Nat.lt_of_succ_lt hk ) )

/-
Each selected prime `q_i` (`i < s_r`) is prime.
-/
theorem qi_prime (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    (qi n r i).Prime := by
  exact Nat.prime_of_mem_primeFactors ( qi_mem_primeFactors n r i hr1 hrn hi )

/-
Each selected prime `q_i` (`i < s_r`) divides `n`.
-/
theorem qi_dvd (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    qi n r i ∣ n := by
  exact Nat.dvd_of_mem_primeFactors ( qi_mem_primeFactors n r i hr1 hrn hi )

/-
The map `j ↦ q_j` is injective on the deleted-slot set `E`.
-/
theorem qi_injOn_Esel (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    Set.InjOn (qi n r) (Esel n r) := by
  intros j hj k hk h_eq;
  by_contra h_neq;
  cases lt_or_gt_of_ne h_neq <;> have := Esel_lt_sr n r j hj <;> have := Esel_lt_sr n r k hk <;> simp_all +decide;
  · exact absurd h_eq ( ne_of_gt ( qi_lt_of_lt n r j k hr1 hrn ‹_› ‹_› ) );
  · exact absurd h_eq ( ne_of_lt ( qi_lt_of_lt n r k j hr1 hrn ‹_› ‹_› ) )

/-
`|E| = h_r`.
-/
theorem Esel_card (n r : ℕ) : (Esel n r).card = hr r := by
  -- The cardinality of the union of $I_{\text{zero}}$ and $[h_r, h_r+h_+)$ is $h_r - h_+ + h_+ = h_r$.
  have h_union_card : (Izero n r).card + (Finset.Ico (hr r) (hr r + hplus n r)).card = hr r := by
    simp +arith +decide [ Izero, Iplus, hplus ];
    rw [ add_comm, Finset.card_filter_add_card_filter_not ] ; aesop;
  rw [ ← h_union_card, show Esel n r = Izero n r ∪ Finset.Ico ( hr r ) ( hr r + hplus n r ) from rfl, Finset.card_union_of_disjoint ];
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by linarith [ Finset.mem_Ico.mp hx₂, Finset.mem_range.mp ( Finset.mem_filter.mp hx₁ |>.1 ) ] ;

/-
`Q_r(n)` is squarefree.
-/
theorem Qr_squarefree (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    Squarefree (Qr n r) := by
  -- The product of a finset of distinct primes is squarefree.
  have h_prod_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
    induction s using Finset.induction <;> simp_all +decide [ Nat.squarefree_mul_iff ];
    exact ⟨ Nat.Coprime.prod_right fun p hp => hs.1.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hs.1 ( hs.2 p hp ) ; aesop, hs.1.squarefree ⟩;
  convert h_prod_squarefree ( ( Esel n r ).image ( qi n r ) ) _ using 1;
  · rw [ Finset.prod_image ];
    · rfl;
    · exact qi_injOn_Esel n r hr1 hrn;
  · rintro p hp; obtain ⟨ j, hj, rfl ⟩ := Finset.mem_image.mp hp; exact qi_prime n r j hr1 hrn ( Esel_lt_sr n r j hj ) ;

/-
`ω(Q_r(n)) = h_r`.
-/
theorem Qr_omega (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    omegaCount (Qr n r) = hr r := by
  -- By definition of `qi`, we know that each `qi n r j` is a prime factor of `n`.
  have h_prime_factors : (Qr n r).primeFactors = (Esel n r).image (qi n r) := by
    convert Nat.primeFactors_prod _;
    · rw [ Finset.prod_image ];
      · rfl;
      · exact qi_injOn_Esel n r hr1 hrn;
    · simp +zetaDelta at *;
      exact fun x hx => qi_prime n r x hr1 hrn ( Esel_lt_sr n r x hx );
  convert congr_arg Finset.card h_prime_factors using 1;
  rw [ Finset.card_image_of_injOn ( qi_injOn_Esel n r hr1 hrn ), Esel_card ]

/-
`Q_r(n) ∣ n`.
-/
theorem Qr_dvd (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (_hn0 : n ≠ 0) :
    Qr n r ∣ n := by
  refine' Nat.dvd_trans _ ( Nat.prod_primeFactors_dvd n );
  have h_prod_dvd : ∏ p ∈ (Finset.image (fun j => qi n r j) (Esel n r)), p ∣ ∏ p ∈ n.primeFactors, p := by
    apply_rules [ Finset.prod_dvd_prod_of_subset ];
    exact Finset.image_subset_iff.mpr fun j hj => qi_mem_primeFactors n r j hr1 hrn ( Esel_lt_sr n r j hj );
  rwa [ Finset.prod_image ( by exact fun x hx y hy hxy => by have := qi_injOn_Esel n r hr1 hrn; aesop ) ] at h_prod_dvd

/-! ### Homogeneity consequences (row structure vs. witnesses) -/

/-
`step n S ⊆ S`.
-/
theorem step_subset (n : ℕ) (S : Finset ℕ) : step n S ⊆ S := by
  unfold step;
  grind

/-
The selection sets are antitone in the step index.
-/
theorem Siter_antitone (n r k l : ℕ) (hkl : k ≤ l) :
    Siter n (topR n r) l ⊆ Siter n (topR n r) k := by
  induction hkl <;> simp_all +decide [ Siter ];
  exact Finset.Subset.trans ( step_subset _ _ ) ‹_›

/-
`q_j ∈ S_j` for `j < s_r`.
-/
theorem qi_mem_Siter (n r j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hj : j < sr r) :
    qi n r j ∈ Siter n (topR n r) j := by
  obtain ⟨q, hq⟩ : ∃ q, q ∈ Siter n (topR n r) j ∧ ∀ p ∈ Siter n (topR n r) j, p ≤ q := by
    refine' ⟨ Finset.max' _ _, Finset.max'_mem _ _, fun p hp => Finset.le_max' _ _ hp ⟩;
    have := Siter_card_ge n r j hr1 hrn ( by linarith [ show j ≤ Nat.log 2 r from Nat.le_of_lt_succ ( by linarith [ show sr r = 1 + Nat.log 2 r from rfl ] ) ] ) ; exact Finset.card_pos.mp ( lt_of_lt_of_le ( by positivity ) this ) ;
  unfold qi;
  unfold qsel;
  rw [ Finset.max_eq_sup_coe ];
  rw [ show ( Siter n ( topR n r ) j ).sup WithBot.some = ↑q from ?_ ];
  · exact hq.1;
  · exact le_antisymm ( Finset.sup_le fun x hx => WithBot.coe_le_coe.mpr ( hq.2 x hx ) ) ( Finset.le_sup ( f := WithBot.some ) hq.1 )

/-
In a zero row `i`, no later selected prime divides the witness `D_{q_i}`.
-/
theorem zero_row_later_not_dvd (n r i j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hij : i < j) (hj : j < sr r) (hzero : ¬ rowPos n r i) :
    ¬ qi n r j ∣ Dwit n (qi n r i) := by
  -- Since `i < sr r`, we have `i < sr r`, so `Siter n (topR n r) i` is nonempty.
  have hi_ne : (Siter n (topR n r) i).Nonempty := by
    exact Set.nonempty_of_mem ( qi_mem_Siter n r i hr1 hrn ( by linarith ) );
  unfold rowPos at hzero; simp_all +decide ;
  -- Since `Siter n (topR n r) j ⊆ Siter n (topR n r) (i+1)`, we have `qi n r j ∈ Siter n (topR n r) (i+1)`.
  have h_mem : qi n r j ∈ Siter n (topR n r) (i + 1) := by
    exact Siter_antitone _ _ _ _ ( by linarith ) ( qi_mem_Siter _ _ _ hr1 hrn hj );
  have h_mem : qi n r j ∈ step n (Siter n (topR n r) i) := by
    exact h_mem;
  unfold step at h_mem; simp_all +decide ;
  have h_mem : qi n r i = (Siter n (topR n r) i).max' hi_ne := by
    unfold qi qsel;
    rw [ Finset.max_eq_sup_coe ];
    rw [ show ( Siter n ( topR n r ) i ).sup WithBot.some = WithBot.some ( Finset.max' _ hi_ne ) from ?_ ];
    · rfl;
    · exact le_antisymm ( Finset.sup_le fun x hx => WithBot.coe_le_coe.mpr <| Finset.le_max' _ _ hx ) ( Finset.le_sup ( f := WithBot.some ) <| Finset.max'_mem _ hi_ne );
  split_ifs at * <;> simp_all +decide [ Finset.mem_erase, Finset.mem_filter ];
  linarith

/-
In a positive row `i`, every later selected prime divides the witness `D_{q_i}`.
-/
theorem pos_row_later_dvd (n r i j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hij : i < j) (hj : j < sr r) (hpos : rowPos n r i) :
    qi n r j ∣ Dwit n (qi n r i) := by
  unfold rowPos at hpos;
  have h_step : step n (Siter n (topR n r) i) = ((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => z ∣ Dwit n (qi n r i)) := by
    unfold step;
    have h_max : (Siter n (topR n r) i).Nonempty := by
      contrapose! hpos; aesop;
    have h_max_eq : (Siter n (topR n r) i).max' h_max = qi n r i := by
      have h_max_eq : (Siter n (topR n r) i).max' h_max = (Siter n (topR n r) i).max.getD 0 := by
        rw [ Finset.max_eq_sup_coe ];
        rw [ show ( Siter n ( topR n r ) i ).sup WithBot.some = ↑ ( Finset.max' ( Siter n ( topR n r ) i ) h_max ) from ?_ ];
        · rfl;
        · exact le_antisymm ( Finset.sup_le fun x hx => WithBot.coe_le_coe.mpr <| Finset.le_max' _ _ hx ) ( Finset.le_sup ( f := WithBot.some ) <| Finset.max'_mem _ h_max );
      exact h_max_eq;
    aesop;
  have h_mem_step : qi n r j ∈ step n (Siter n (topR n r) i) := by
    apply Siter_antitone n r (i + 1) j (by linarith) (qi_mem_Siter n r j hr1 hrn hj);
  aesop

/-! ### Record data and the zero-row recovery formula -/

/-- Visibility record: `b_j = q_j` if `q_j ∣ m`, else `0`. -/
noncomputable def bvec (n r m j : ℕ) : ℕ := if qi n r j ∣ m then qi n r j else 0

/-- The `m`-part of the witness: `a_i = gcd(D_{q_i}, m)`. -/
noncomputable def avec (n r m i : ℕ) : ℕ := Nat.gcd (Dwit n (qi n r i)) m

/-- Valuation-excess bits: `ε_{i,k} = v_{q_k}(D_{q_i}) - v_{q_k}(a_i)`. -/
noncomputable def epsv (n r m i k : ℕ) : ℕ :=
  (Dwit n (qi n r i)).factorization (qi n r k) - (avec n r m i).factorization (qi n r k)

/-
The prime factors of `Q_r(n)` are exactly `{q_j : j ∈ E}`.
-/
theorem Qr_primeFactors (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    (Qr n r).primeFactors = (Esel n r).image (qi n r) := by
  have h_image : Qr n r = ∏ j ∈ Esel n r, qi n r j := by
    rfl;
  have h_prime_factors : ∀ {S : Finset ℕ}, (∀ j ∈ S, (qi n r j).Prime) → (∏ j ∈ S, qi n r j).primeFactors = S.image (fun j => qi n r j) := by
    intros S hS; induction S using Finset.induction <;> simp_all +decide ;
    rw [ Nat.primeFactors_mul, ‹ ( ∏ j ∈ _, qi n r j |> Nat.primeFactors ) = _ › ] <;> simp_all +decide [ Nat.Prime.ne_zero, Finset.prod_eq_zero_iff ];
  exact h_image.symm ▸ h_prime_factors fun j hj => qi_prime n r j hr1 hrn ( Esel_lt_sr n r j hj )

/-
`n = m * Q_r(n)` when `m = n / Q_r(n)`.
-/
theorem n_eq_m_mul_Qr (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) : n = m * Qr n r := by
  rw [ hm, Nat.div_mul_cancel ( Qr_dvd n r hr1 hrn hn0 ) ]

/-
For a zero row `i`, the valuation-excess bit vanishes at every deleted slot
`k ≥ i`.
-/
theorem epsv_zero_of_ge (n r m i k : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < hr r) (hzero : ¬ rowPos n r i)
    (hk : k ∈ Esel n r) (hik : i ≤ k) : epsv n r m i k = 0 := by
  refine' Nat.sub_eq_zero_of_le _;
  by_cases h : qi n r k ∣ Dwit n ( qi n r i ) <;> simp_all +decide [ Nat.factorization_eq_zero_of_not_dvd ];
  by_cases hik' : i < k;
  · exact absurd h ( zero_row_later_not_dvd n r i k ( by linarith ) hrn hik' ( by linarith [ Esel_lt_sr n r k hk ] ) hzero );
  · cases eq_or_lt_of_le hik <;> simp_all +decide;
    exact absurd h ( Dwit_not_dvd n ( qi n r k ) hn ( qi_prime n r k ( by linarith ) hrn ( by linarith [ two_hr_le_sr r ] ) ) ( qi_dvd n r k ( by linarith ) hrn ( by linarith [ two_hr_le_sr r ] ) ) hn0 )

/-
**Zero-row recovery formula (Lemma 8.3).**  For a zero row `i` (`i < h_r`,
`¬ rowPos`), the witness of `q_i` is determined by its `m`-part and the
earlier deleted primes.
-/
theorem zero_row_recovery (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < hr r) (hzero : ¬ rowPos n r i) :
    Dwit n (qi n r i)
      = avec n r m i * ∏ k ∈ (Esel n r).filter (· < i), (qi n r k) ^ (epsv n r m i k) := by
  have h_val : Nat.gcd (Dwit n (qi n r i)) m * ∏ k ∈ Esel n r, qi n r k ^ epsv n r m i k = Dwit n (qi n r i) := by
    have := valuation_bit (Qr n r) m (Dwit n (qi n r i)) (Qr_squarefree n r (by linarith) (by linarith)) (by
    linarith [ Nat.div_pos ( show n ≥ Qr n r from Nat.le_of_dvd ( Nat.pos_of_ne_zero hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) ( by aesop ) ) ) ( Nat.pos_of_ne_zero ( show Qr n r ≠ 0 from Nat.ne_of_gt <| Nat.pos_of_ne_zero <| by intros h; have := Qr_squarefree n r ( by linarith ) ( by linarith ) ; aesop ) ) ]) (by
    rw [ hm, Nat.div_mul_cancel ];
    · exact Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) hrn ( by linarith [ hr2, hrn, hi, hr r, sr r, two_hr_le_sr r ] ) ) ( qi_dvd n r i ( by linarith ) hrn ( by linarith [ hr2, hrn, hi, hr r, sr r, two_hr_le_sr r ] ) ) hn0 |>.1;
    · exact Qr_dvd n r ( by linarith ) ( by linarith ) hn0) (by
    exact Nat.ne_of_gt ( Nat.pos_of_dvd_of_pos ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by linarith [ show hr r ≤ sr r from Nat.div_le_self _ _ ] ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by linarith [ show hr r ≤ sr r from Nat.div_le_self _ _ ] ) ) hn0 |>.1 ) ( Nat.pos_of_ne_zero hn0 ) ));
    rw [ Qr_primeFactors n r ( by linarith ) ( by linarith ), Finset.prod_image ] at this;
    · exact this.2.symm;
    · exact qi_injOn_Esel n r ( by linarith ) ( by linarith );
  rw [← h_val]
  apply congrArg (fun z => avec n r m i * z)
  symm
  apply Finset.prod_subset (Finset.filter_subset ..)
  intro k hk hki
  have hik : i ≤ k := by simpa [hk] using hki
  simp [epsv_zero_of_ge n r m i k hn hr2 hrn hn0 hi hzero hk hik]

/-! ### Positive rows and the common suffix product `P` -/

/-- Hidden exact suffix slots. -/
noncomputable def Fsel (n r m : ℕ) : Finset ℕ :=
  (Finset.Ico (hr r) (hr r + hplus n r)).filter (fun f => ¬ qi n r f ∣ m)

/-- The common suffix product `P = ∏_{f∈F} q_f`. -/
noncomputable def Pval (n r m : ℕ) : ℕ := ∏ f ∈ Fsel n r m, qi n r f

/-- The per-row cofactor `C_i = a_i · ∏_{k∈E\F} q_k^{ε_{i,k}}`. -/
noncomputable def Cval (n r m i : ℕ) : ℕ :=
  avec n r m i * ∏ k ∈ (Esel n r) \ (Fsel n r m), (qi n r k) ^ (epsv n r m i k)

/-- `R = ∏_{i∈I₊} q_i`. -/
noncomputable def Rval (n r : ℕ) : ℕ := ∏ i ∈ Iplus n r, qi n r i

/-
The factorization of `Q_r(n)` at a selected prime `q_k` (`k∈E`) is `1`.
-/
theorem vQr_eq_one (n r k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hk : k ∈ Esel n r) :
    (Qr n r).factorization (qi n r k) = 1 := by
  convert Nat.factorization_eq_one_of_squarefree _ _ _;
  · exact Qr_squarefree n r hr1 hrn;
  · exact qi_prime n r k hr1 hrn ( Esel_lt_sr n r k hk );
  · exact Finset.dvd_prod_of_mem _ hk

/-
Valuation transfer: `v_{q_k}(n) = v_{q_k}(m) + 1` for `k∈E`.
-/
theorem vn_eq (n r m k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) (hk : k ∈ Esel n r) :
    n.factorization (qi n r k) = m.factorization (qi n r k) + 1 := by
  convert congr_arg ( fun x : ℕ => x.factorization ( qi n r k ) ) ( n_eq_m_mul_Qr n r m hr1 hrn hn0 hm ) using 1;
  rw [ Nat.factorization_mul ] <;> norm_num [ hn0, hm, Qr_squarefree ];
  · rw [ vQr_eq_one n r k hr1 hrn hk ];
  · exact ⟨ Nat.ne_of_gt ( Nat.pos_of_dvd_of_pos ( Qr_dvd n r hr1 hrn hn0 ) ( Nat.pos_of_ne_zero hn0 ) ), Nat.le_of_dvd ( Nat.pos_of_ne_zero hn0 ) ( Qr_dvd n r hr1 hrn hn0 ) ⟩;
  · exact Finset.prod_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors <| qi_mem_primeFactors n r x hr1 hrn <| Esel_lt_sr n r x hx

/-
The general witness factorization: `D_{q_i} = a_i · ∏_{k∈E} q_k^{ε_{i,k}}`.
-/
theorem Dwit_prod_eq (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < sr r) :
    Dwit n (qi n r i) = avec n r m i * ∏ k ∈ Esel n r, (qi n r k) ^ (epsv n r m i k) := by
  convert valuation_bit _ _ _ _ _ _ _ |> And.right using 1;
  rotate_left;
  exact Qr n r;
  exact m;
  · exact Qr_squarefree n r ( by linarith ) ( by linarith );
  · exact hm.symm ▸ Nat.ne_of_gt ( Nat.div_pos ( Nat.le_of_dvd ( Nat.pos_of_ne_zero hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ) ( Nat.pos_of_ne_zero ( by
      exact Finset.prod_ne_zero_iff.mpr fun x hx => Nat.Prime.ne_zero ( qi_prime n r x ( by linarith ) ( by linarith ) ( by linarith [ Esel_lt_sr n r x hx ] ) ) ) ) );
  · convert Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |> And.left using 1;
    rw [ hm, Nat.div_mul_cancel ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ];
  · exact Nat.ne_of_gt ( Nat.pos_of_dvd_of_pos ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |>.1 ) ( Nat.pos_of_ne_zero hn0 ) );
  · rw [ Qr_primeFactors ];
    · rw [ Finset.prod_image ];
      · rfl;
      · exact qi_injOn_Esel n r ( by linarith ) ( by linarith );
    · linarith;
    · linarith

/-
For a positive row `i` and a hidden exact suffix slot `f`, the excess bit is `1`.
-/
theorem epsv_one_of_F (n r m i f : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) (hf : f ∈ Fsel n r m) :
    epsv n r m i f = 1 := by
  refine' tsub_eq_of_eq_add _;
  have h_factorization_D : (Dwit n (qi n r i)).factorization (qi n r f) = 1 := by
    have h_factorization_Dwit : qi n r f ∣ Dwit n (qi n r i) := by
      apply pos_row_later_dvd n r i f (by linarith) (by linarith) (by
      simp_all +decide [ Fsel, Iplus ];
      linarith) (by
      exact Esel_lt_sr n r f ( Finset.mem_union_right _ ( Finset.mem_Ico.mpr ⟨ Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ) |>.1, Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ) |>.2 ⟩ ) )) (by
      exact Finset.mem_filter.mp hi |>.2);
    have h_factorization_Dwit_le : (Dwit n (qi n r i)).factorization (qi n r f) ≤ 1 := by
      have h_factorization_Dwit_le : (Dwit n (qi n r i)).factorization (qi n r f) ≤ (n.factorization (qi n r f)) := by
        have h_factorization_Dwit_le : Dwit n (qi n r i) ∣ n := by
          apply (Dwit_spec n (qi n r i) hn (qi_prime n r i (by linarith) (by linarith) (by
          exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ))) (qi_dvd n r i (by linarith) (by linarith) (by
          exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ))) hn0).left;
        exact Nat.factorization_le_iff_dvd ( by aesop ) ( by aesop ) |>.2 h_factorization_Dwit_le _;
      have h_factorization_m : m.factorization (qi n r f) = 0 := by
        exact Nat.factorization_eq_zero_of_not_dvd fun h => Finset.mem_filter.mp hf |>.2 h;
      linarith [ vn_eq n r m f ( by linarith ) ( by linarith ) hn0 hm ( by
        exact Finset.mem_union_right _ ( Finset.mem_Ico.mpr ⟨ by linarith [ Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ) ], by linarith [ Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ) ] ⟩ ) ) ];
    refine' le_antisymm h_factorization_Dwit_le ( Nat.pos_of_ne_zero _ );
    simp_all +decide [ Nat.factorization_eq_zero_iff ];
    exact ⟨ qi_prime n r f ( by linarith ) ( by linarith ) ( by
      exact Esel_lt_sr n r f ( Finset.mem_union_right _ ( Finset.mem_Ico.mpr ⟨ by linarith [ Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ) ], by linarith [ Finset.mem_Ico.mp ( Finset.mem_filter.mp hf |>.1 ), hplus_le_hr n r ] ⟩ ) ) ), by
      exact Nat.ne_of_gt ( Nat.pos_of_dvd_of_pos ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) ) ) hn0 |>.1 ) ( Nat.pos_of_ne_zero hn0 ) ) ⟩;
  simp_all +decide [ Fsel ];
  exact Nat.factorization_eq_zero_of_not_dvd ( fun h => hf.2 <| Nat.dvd_trans h <| Nat.gcd_dvd_right _ _ )

/-
**Positive-row common product (Lemma 8.4).**  For a positive row `i`,
`D_{q_i} = P · C_i`.
-/
theorem positive_common_product (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r)
    (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) :
    Dwit n (qi n r i) = Pval n r m * Cval n r m i := by
  convert Dwit_prod_eq n r m i hn hr2 hrn hn0 hm _ using 1;
  · rw [ ← Finset.prod_sdiff <| show Fsel n r m ⊆ Esel n r from ?_ ];
    · simp +decide [ Pval, Cval, mul_comm, mul_left_comm ];
      exact Or.inl <| Or.inl <| Finset.prod_congr rfl fun x hx => by rw [ epsv_one_of_F n r m i x hn hr2 hrn hn0 hm hi hx ] ; norm_num;
    · exact fun x hx => Finset.mem_union_right _ <| Finset.mem_Ico.mpr ⟨ Finset.mem_Ico.mp ( Finset.mem_filter.mp hx |>.1 ) |>.1, Finset.mem_Ico.mp ( Finset.mem_filter.mp hx |>.1 ) |>.2 ⟩;
  · exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ )

/-
`q_i` is coprime to its cofactor `C_i` for positive rows.
-/
theorem Cval_coprime (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) :
    Nat.Coprime (Cval n r m i) (qi n r i) := by
  refine' Nat.Coprime.symm ( Nat.Prime.coprime_iff_not_dvd ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
    exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) |> lt_of_lt_of_le <| Nat.le_refl _ ) ) |>.2 _ );
  refine' Nat.Prime.not_dvd_mul ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
    exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) |> lt_of_lt_of_le <| Nat.le_refl _ ) ) _ _;
  · refine' fun h => _;
    exact Dwit_not_dvd n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
      exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by
      exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) ) ) hn0 ( Nat.dvd_trans h ( Nat.gcd_dvd_left _ _ ) );
  · rw [ Nat.Prime.dvd_iff_not_coprime ] <;> norm_num;
    · refine' Nat.Coprime.prod_right fun k hk => _;
      by_cases hik : i = k;
      · simp_all +decide [ Iplus, Izero, Esel ];
        linarith;
      · refine' Nat.Coprime.pow_right _ _;
        have h_distinct : ∀ j k, j < sr r → k < sr r → j ≠ k → qi n r j ≠ qi n r k := by
          intros j k hj hk hneq;
          cases lt_or_gt_of_ne hneq <;> [ exact ne_of_gt ( qi_lt_of_lt n r j k ( by linarith ) ( by linarith ) ‹_› ‹_› ) ; exact ne_of_lt ( qi_lt_of_lt n r k j ( by linarith ) ( by linarith ) ‹_› ‹_› ) ];
        exact Nat.coprime_iff_gcd_eq_one.mpr ( by have := h_distinct i k ( by linarith [ Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ), two_hr_le_sr r ] ) ( by linarith [ Esel_lt_sr n r k ( Finset.mem_sdiff.mp hk |>.1 ), two_hr_le_sr r ] ) hik; have := Nat.coprime_primes ( qi_prime n r i ( by linarith ) ( by linarith ) ( by linarith [ Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ), two_hr_le_sr r ] ) ) ( qi_prime n r k ( by linarith ) ( by linarith ) ( by linarith [ Esel_lt_sr n r k ( Finset.mem_sdiff.mp hk |>.1 ), two_hr_le_sr r ] ) ) ; tauto );
    · exact qi_prime n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) |> lt_of_lt_of_le <| Nat.le_refl _ )

/-! ### Branch index `κ` and size bounds -/

/-- Branch index: position of `q_i` among the sorted prime divisors of `D_{q_i}-1`. -/
noncomputable def kappav (n r i : ℕ) : ℕ :=
  ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)).idxOf (qi n r i)

/-
`q_i` divides `D_{q_i} - 1`.
-/
theorem qi_dvd_Dwit_sub_one (n r i : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) : qi n r i ∣ Dwit n (qi n r i) - 1 := by
  obtain ⟨d, hd⟩ := Dwit_spec n (qi n r i) hn (qi_prime n r i hr1 hrn hi) (qi_dvd n r i hr1 hrn hi) hn0;
  exact ⟨ Dwit n ( qi n r i ) / qi n r i, Nat.sub_eq_of_eq_add <| by linarith [ Nat.mod_add_div ( Dwit n ( qi n r i ) ) ( qi n r i ) ] ⟩

/-
`q_i` is recovered from `D_{q_i}` and the branch index.
-/
theorem kappa_recovery (n r i : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) :
    qi n r i = ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)).getD (kappav n r i) 0 := by
  let l := (Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)
  have hmem : qi n r i ∈ l := (Finset.mem_sort _).2 <| Nat.mem_primeFactors.mpr
    ⟨qi_prime n r i hr1 hrn hi, qi_dvd_Dwit_sub_one n r i hn hr1 hrn hn0 hi,
     Nat.sub_ne_zero_of_lt (Dwit_spec n _ hn (qi_prime n r i hr1 hrn hi)
       (qi_dvd n r i hr1 hrn hi) hn0).2.1⟩
  have hlt := List.idxOf_lt_length_iff.mpr hmem
  change _ = l.getD (l.idxOf _) 0
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

/-
`P ≥ 1`.
-/
theorem one_le_Pval (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) : 1 ≤ Pval n r m := by
  refine' Finset.one_le_prod' _;
  intro i hi; exact Nat.Prime.pos ( qi_prime n r i hr1 hrn ( by
    exact Esel_lt_sr n r i ( Finset.mem_union_right _ ( Finset.mem_filter.mp hi |>.1 ) ) ) ) ;

/-
`P < R` whenever there is at least one positive row.
-/
theorem Pval_lt_Rval (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hne : (Iplus n r).Nonempty) : Pval n r m < Rval n r := by
  -- Let `a = qi n r iM` where `iM = (Iplus n r).max' hne` (the smallest positive-row prime).
  obtain ⟨iM, hiM⟩ : ∃ iM, iM ∈ Iplus n r ∧ ∀ i ∈ Iplus n r, i ≤ iM := by
    exact ⟨ Finset.max' _ hne, Finset.max'_mem _ hne, fun i hi => Finset.le_max' _ _ hi ⟩
  set a := qi n r iM
  have ha_prime : Nat.Prime a := by
    apply qi_prime n r iM hr1 hrn (by
    exact Finset.mem_range.mp ( Finset.mem_filter.mp hiM.1 |>.1 ) |> lt_of_lt_of_le <| by linarith [ show hr r ≤ sr r from by linarith [ two_hr_le_sr r ] ] ;)
  have ha_ge_two : 2 ≤ a := by
    exact ha_prime.two_le;
  -- Now chain: `Pval n r m ≤ (a-1)^(Fsel).card ≤ (a-1)^(Iplus).card < a^(Iplus).card ≤ Rval n r`.
  have h_chain : Pval n r m ≤ (a - 1) ^ (Fsel n r m).card ∧ (a - 1) ^ (Fsel n r m).card ≤ (a - 1) ^ (Iplus n r).card ∧ (a - 1) ^ (Iplus n r).card < a ^ (Iplus n r).card ∧ a ^ (Iplus n r).card ≤ Rval n r := by
    refine' ⟨ _, _, _, _ ⟩;
    · have hP_le : ∀ f ∈ Fsel n r m, qi n r f ≤ a - 1 := by
        intros f hf
        have h_f_lt_a : qi n r f < a := by
          apply qi_lt_of_lt n r iM f hr1 hrn;
          · grind +locals;
          · exact Esel_lt_sr n r f ( Finset.mem_union_right _ ( Finset.mem_filter.mp hf |>.1 ) )
        exact Nat.le_sub_one_of_lt h_f_lt_a;
      exact le_trans ( Finset.prod_le_prod' hP_le ) ( by norm_num );
    · exact Nat.pow_le_pow_right ( Nat.sub_pos_of_lt ha_ge_two ) ( by simpa using Finset.card_le_card ( show Fsel n r m ⊆ Finset.Ico ( hr r ) ( hr r + hplus n r ) from Finset.filter_subset _ _ ) |> le_trans <| by simp +decide [ hplus ] );
    · gcongr ; omega;
    · have h_prod_ge_a_pow : ∀ i ∈ Iplus n r, qi n r i ≥ a := by
        intros i hi
        have h_le : i ≤ iM := hiM.right i hi
        have h_lt : i < sr r := by
          exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ )
        have h_lt_iM : iM < sr r := by
          exact Finset.mem_range.mp ( Finset.mem_filter.mp hiM.1 |>.1 ) |> lt_of_lt_of_le <| by linarith [ show hr r ≤ sr r from by exact Nat.div_le_self _ _ ] ;
        exact (by
        exact if h : i = iM then h.symm ▸ le_rfl else le_of_lt ( qi_lt_of_lt n r i iM hr1 hrn ( lt_of_le_of_ne h_le h ) h_lt_iM ));
      exact le_trans ( by norm_num ) ( Finset.prod_le_prod' h_prod_ge_a_pow );
  linarith

/-! ### Injectivity of the record map -/

/-
`I₀ = range h \ I₊`.
-/
theorem Izero_eq_sdiff (n r : ℕ) : Izero n r = Finset.range (hr r) \ Iplus n r := by
  unfold Izero Iplus; ext; aesop;

/-
`E` depends only on `I₊`.
-/
theorem Esel_congr (n n' r : ℕ) (hIp : Iplus n r = Iplus n' r) : Esel n r = Esel n' r := by
  unfold Esel;
  simp_all +decide [ Izero, hplus ];
  unfold Iplus at hIp;
  simp_all +decide [ Finset.ext_iff ];
  grind

/-
`F` depends only on `I₊` and the visibility record `b`.
-/
theorem Fsel_congr (n n' r m : ℕ) (hr2 : 2 ≤ r) (_hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j) :
    Fsel n r m = Fsel n' r m := by
  unfold Fsel;
  simp_all +decide [ Finset.ext_iff ];
  intro a; specialize hb a; simp_all +decide [ bvec ] ;
  by_cases ha : a < sr r <;> simp_all +decide [ hplus ];
  · split_ifs at hb <;> simp_all +decide;
    · exact absurd hb.symm ( Nat.Prime.ne_zero ( qi_prime n' r a ( by linarith ) ( by linarith ) ( by linarith ) ) );
    · exact fun h => by rw [ show Iplus n r = Iplus n' r from Finset.ext hIp ] ;
  · have h_card : (Iplus n r).card ≤ hr r ∧ (Iplus n' r).card ≤ hr r := by
      exact ⟨ hplus_le_hr n r, hplus_le_hr n' r ⟩;
    have h_eq : a ≥ hr r + hr r := by
      exact le_trans ( by linarith [ two_hr_le_sr r ] ) ha;
    grind

/-
**Reconstruction of the non-suffix primes.**  Under equality of all record
coordinates, every deleted non-suffix prime is determined.
-/
theorem qi_recon_eq (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hkap : ∀ i, i < hr r → kappav n r i = kappav n' r i) :
    ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k := by
  intro k hk_mem hk_not_in_Fsel; induction' k using Nat.strong_induction_on with k ih; rcases lt_or_ge k ( hr r ) with hk_lt | hk_ge;
  · -- Apply the induction hypothesis to the product.
    have h_prod_eq : ∏ j ∈ (Esel n r).filter (· < k), (qi n r j) ^ (epsv n r m k j) = ∏ j ∈ (Esel n r).filter (· < k), (qi n' r j) ^ (epsv n' r m k j) := by
      refine' Finset.prod_congr rfl fun j hj => _;
      by_cases hj_in_Fsel : j ∈ Fsel n r m <;> simp_all +decide [ Fsel ];
      lia;
    -- Apply the induction hypothesis to the product and simplify.
    have h_simp : Dwit n (qi n r k) = Dwit n' (qi n' r k) := by
      convert zero_row_recovery n r m k hn hr2 ( by linarith ) hn0 hmn hk_lt ( by
        grind +locals ) using 1;
      convert zero_row_recovery n' r m k hn' hr2 ( by linarith ) hn0' hmn' hk_lt ( by
        unfold Esel at hk_mem; simp_all +decide [ Izero_eq_sdiff ] ;
        contrapose! hk_mem; simp_all +decide [ Iplus ] ; ) using 1;
      rw [ ha k hk_lt, h_prod_eq, Esel_congr n n' r hIp ];
    rw [ kappa_recovery n r k hn ( by linarith ) ( by linarith ) hn0 ( by linarith [ Esel_lt_sr n r k hk_mem ] ), kappa_recovery n' r k hn' ( by linarith ) ( by linarith ) hn0' ( by linarith [ Esel_lt_sr n r k hk_mem ] ) ] ; aesop ( simp_config := { singlePass := true } ) ;
  · -- Since $k \notin Fsel n r m$, we have $qi n r k \mid m$.
    have hk_div_m : qi n r k ∣ m := by
      grind +locals;
    have hks := Esel_lt_sr n r k hk_mem
    have hval := hb k hks
    simp only [bvec, if_pos hk_div_m] at hval
    split_ifs at hval with hh
    · exact hval
    · exact ((qi_prime n r k (by omega) (by omega) hks).ne_zero hval).elim

theorem qi_dvd_m_of_notMem (n r m i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) (hi : i < sr r) (hni : i ∉ Esel n r) : qi n r i ∣ m := by
  have h_div_m : qi n r i ∣ n ∧ ¬ qi n r i ∣ Qr n r := by
    refine' ⟨ _, _ ⟩;
    · exact qi_dvd n r i hr1 hrn hi;
    · rw [ Nat.Prime.dvd_iff_not_coprime ];
      · rw [ Classical.not_not, Nat.coprime_comm ];
        refine' Nat.Coprime.prod_left _;
        intro j hj
        apply (qi_prime n r j hr1 hrn (Esel_lt_sr n r j hj)).coprime_iff_not_dvd.mpr
        intro h
        have heq := (Nat.prime_dvd_prime_iff_eq (qi_prime n r j hr1 hrn (Esel_lt_sr n r j hj)) (qi_prime n r i hr1 hrn hi)).mp h
        have hij : i ≠ j := fun he => hni (he ▸ hj)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (qi_lt_of_lt n r i j hr1 hrn hlt (Esel_lt_sr n r j hj)).ne heq
        · exact (qi_lt_of_lt n r j i hr1 hrn hgt hi).ne heq.symm
      · exact qi_prime n r i hr1 hrn hi;
  rw [ hm, Nat.dvd_div_iff_mul_dvd ];
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ( Nat.Coprime.symm <| Nat.Prime.coprime_iff_not_dvd ( qi_prime n r i hr1 hrn hi ) |>.2 h_div_m.2 ) ( Qr_dvd n r hr1 hrn hn0 ) h_div_m.1;
  · exact Qr_dvd n r hr1 hrn hn0

/-
On positive rows, the kept prime is determined by `b`.
-/
theorem qi_eq_Iplus (n n' r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hn0 : n ≠ 0) (hn0' : n' ≠ 0) (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (i : ℕ) (hi : i ∈ Iplus n r) : qi n r i = qi n' r i := by
  by_cases hi' : i < sr r
  · have h_not_mem_Esel : i ∉ Esel n r ∧ i ∉ Esel n' r := by
      simp_all +decide [ Esel, Izero ];
      simp_all +decide [ Finset.ext_iff, Iplus ];
    specialize hb i hi'
    unfold bvec at hb
    rw [if_pos (qi_dvd_m_of_notMem n r m i hr1 hrn hn0 hmn hi' h_not_mem_Esel.1),
      if_pos (qi_dvd_m_of_notMem n' r m i hr1 hrn' hn0' hmn' hi' h_not_mem_Esel.2)] at hb
    exact hb
  · contrapose! hi';
    exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ )

theorem Cval_eq_Iplus (n n' r m : ℕ) (hr1 : 1 ≤ r) (_hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i) (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (_hr2 : 2 ≤ r) (i : ℕ) (hi : i ∈ Iplus n r) : Cval n r m i = Cval n' r m i := by
  apply congr_arg₂ _ (ha i (by
  exact Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ))) (Finset.prod_bij (fun k hk => k) (by
  simp_all +decide;
  intro k hk hk'; rw [ Esel_congr n n' r hIp ] at *; simp_all +decide [ Fsel ] ;
  intro hk'' hk'''; specialize hqi k hk hk'; simp_all +decide [ bvec ] ;
  exact hk' ( by linarith [ show hplus n r = hplus n' r from by rw [ show hplus n r = ( Iplus n r ).card from rfl, show hplus n' r = ( Iplus n' r ).card from rfl, hIp ] ] )) (by
  grind) (by
  simp +zetaDelta at *;
  intro k hk hk'; rw [ Esel_congr n n' r hIp ] at *; simp_all +decide [ Fsel ] ;
  contrapose! hb;
  use k; simp_all +decide [ bvec ] ;
  exact ⟨ by linarith [ show hr r + hplus n r ≤ sr r from by linarith [ two_hr_le_sr r, hplus_le_hr n r ] ], hk' ( by linarith [ show hr r + hplus n r = hr r + hplus n' r from by rw [ show hplus n r = hplus n' r from by { unfold hplus; aesop } ] ] ), Ne.symm <| Nat.ne_of_gt <| Nat.Prime.pos <| qi_prime n' r k hr1 hrn' <| by linarith [ show hr r + hplus n r ≤ sr r from by linarith [ two_hr_le_sr r, hplus_le_hr n r ] ] ⟩) (by
  grind +locals))

theorem Pval_congr_mod (n n' r m : ℕ) (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r)
    (hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n') (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i) (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (i : ℕ) (hi : i ∈ Iplus n r) :
    Nat.ModEq (qi n r i) (Pval n r m) (Pval n' r m) := by
  have hPcong_step : (Pval n r m * Cval n r m i) ≡ (Pval n' r m * Cval n' r m i) [MOD qi n r i] := by
    rw [ ← positive_common_product, ← positive_common_product ];
    any_goals assumption;
    · have hDwit_mod : Dwit n (qi n r i) ≡ 1 [MOD qi n r i] ∧ Dwit n' (qi n' r i) ≡ 1 [MOD qi n' r i] := by
        have hPcong_step : ∀ n r i, n ∈ Acal → 1 ≤ r → r ≤ omegaCount n → i < sr r → Dwit n (qi n r i) ≡ 1 [MOD qi n r i] := by
          intros n r i hn hr1 hrn hi
          have hDwit : Dwit n (qi n r i) ∣ n ∧ 1 < Dwit n (qi n r i) ∧ Dwit n (qi n r i) % (qi n r i) = 1 := by
            apply Dwit_spec n (qi n r i) hn (qi_prime n r i hr1 hrn hi) (qi_dvd n r i hr1 hrn hi) (by
            rintro rfl; simp_all +decide [ omegaCount ] ;)
          generalize_proofs at *; (
          rw [ ← hDwit.2.2, Nat.ModEq, Nat.mod_mod ])
        generalize_proofs at *; (
        apply And.intro (hPcong_step n r i hn (by linarith) hrn (by
        exact Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) |> lt_of_lt_of_le <| Nat.div_le_self _ _)) (hPcong_step n' r i hn' (by linarith) hrn' (by
        exact Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) |> lt_of_lt_of_le <| Nat.div_le_self _ _)));
      rw [ ← qi_eq_Iplus n n' r m ( by linarith ) hrn hrn' hn0 hn0' hmn hmn' hIp hb i hi ] at * ; simp_all +decide [ Nat.ModEq ];
    · exact hIp ▸ hi;
  have hCval_coprime : Nat.Coprime (Cval n r m i) (qi n r i) := by
    apply Cval_coprime n r m i hn hr2 hrn hn0 hmn hi;
  have hCval_eq : Cval n r m i = Cval n' r m i := by
    apply Cval_eq_Iplus n n' r m (by linarith) hrn hrn' hIp hb ha he hqi hr2 i hi;
  rw [ Nat.modEq_iff_dvd ] at *;
  simp_all +decide [ ← sub_mul ];
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hPcong_step hCval_coprime.symm

theorem Pval_eq (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k) :
    Pval n r m = Pval n' r m := by
  by_cases hIplus : (Iplus n r).Nonempty;
  · have hPval_congr : Pval n r m ≡ Pval n' r m [MOD Rval n r] := by
      have hPval_congr : ∀ i ∈ Iplus n r, Pval n r m ≡ Pval n' r m [MOD qi n r i] := by
        intros i hi;
        apply Pval_congr_mod n n' r m hn hn' hr2 (by
        grind) (by
        grind) hn0 hn0' hmn hmn' hIp hb ha he hqi i hi;
      have hPval_congr : ∀ i j, i ∈ Iplus n r → j ∈ Iplus n r → i ≠ j → Nat.Coprime (qi n r i) (qi n r j) := by
        intros i j hi hj hij
        have h_distinct : qi n r i ≠ qi n r j := by
          have h_distinct : StrictAntiOn (qi n r) (Iplus n r) := by
            intros i hi j hj hij;
            apply qi_lt_of_lt;
            · linarith;
            · grind;
            · exact hij;
            · exact Finset.mem_range.mp ( Finset.mem_filter.mp hj |>.1 ) |> lt_of_lt_of_le <| by unfold hr; unfold sr; omega;
          exact fun h => hij <| StrictAntiOn.injOn h_distinct hi hj h;
        have h_prime : Nat.Prime (qi n r i) ∧ Nat.Prime (qi n r j) := by
          exact ⟨ qi_prime n r i ( by linarith ) ( by linarith ) ( by
            exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hi |>.1 ) ) ( Nat.div_le_self _ _ ) ), qi_prime n r j ( by linarith ) ( by linarith ) ( by
            exact lt_of_lt_of_le ( Finset.mem_range.mp ( Finset.mem_filter.mp hj |>.1 ) ) ( by linarith [ show hr r ≤ sr r from by linarith [ two_hr_le_sr r ] ] ) ) ⟩;
        simpa [ h_distinct ] using Nat.coprime_primes h_prime.1 h_prime.2;
      have hPval_congr : ∀ {S : Finset ℕ}, (∀ i ∈ S, Pval n r m ≡ Pval n' r m [MOD qi n r i]) → (∀ i j, i ∈ S → j ∈ S → i ≠ j → Nat.Coprime (qi n r i) (qi n r j)) → Pval n r m ≡ Pval n' r m [MOD ∏ i ∈ S, qi n r i] := by
        intros S hS hS_coprime; induction' S using Finset.induction with i S hiS ih; simp_all +decide [ Nat.modEq_iff_dvd ] ;
        rw [ Finset.prod_insert hiS ];
        rw [ ← Nat.modEq_and_modEq_iff_modEq_mul ];
        · exact ⟨ hS i ( Finset.mem_insert_self _ _ ), ih ( fun j hj => hS j ( Finset.mem_insert_of_mem hj ) ) ( fun j k hj hk hjk => hS_coprime j k ( Finset.mem_insert_of_mem hj ) ( Finset.mem_insert_of_mem hk ) hjk ) ⟩;
        · exact Nat.Coprime.prod_right fun j hj => hS_coprime i j ( Finset.mem_insert_self _ _ ) ( Finset.mem_insert_of_mem hj ) ( by rintro rfl; exact hiS hj );
      exact hPval_congr ‹_› ‹_›;
    have hPval_lt_Rval : Pval n r m < Rval n r ∧ Pval n' r m < Rval n r := by
      have hPval_lt_Rval : Pval n r m < Rval n r := by
        apply Pval_lt_Rval;
        · linarith;
        · linarith;
        · assumption
      have hPval_lt_Rval' : Pval n' r m < Rval n' r := by
        apply Pval_lt_Rval n' r m (by linarith) (by linarith) (by
        exact hIp ▸ hIplus)
      rw [show Rval n' r = Rval n r from by
            exact Finset.prod_congr hIp.symm fun i hi => by
              apply Eq.symm; exact (by
                have := qi_eq_Iplus n n' r m (by linarith) (by linarith) (by linarith) hn0 hn0' hmn hmn' hIp hb i hi;
                exact this)] at hPval_lt_Rval'
      exact ⟨hPval_lt_Rval, hPval_lt_Rval'⟩;
    exact Nat.mod_eq_of_lt hPval_lt_Rval.1 ▸ Nat.mod_eq_of_lt hPval_lt_Rval.2 ▸ hPval_congr;
  · unfold Pval; simp_all +decide [ Fsel ] ;
    unfold hplus at *; aesop;

/-
`F ⊆ E`.
-/
theorem Fsel_subset_Esel (n r m : ℕ) : Fsel n r m ⊆ Esel n r := by
  exact fun x hx => Finset.mem_union_right _ <| Finset.mem_filter.mp hx |>.1

/-- Under record equality, the deleted divisor `Q_r` is determined. -/
theorem Qr_eq_of_data (n n' r m t : ℕ)
    (_hn : n ∈ Acal) (_hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (_hn0 : n ≠ 0) (_hn0' : n' ≠ 0)
    (_hmn : m = n / Qr n r) (_hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (_ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (hP : Pval n r m = Pval n' r m) : Qr n r = Qr n' r := by
  have hrn : r ≤ omegaCount n := ht ▸ hrt
  have hrn' : r ≤ omegaCount n' := ht' ▸ hrt
  have hEs : Esel n r = Esel n' r := Esel_congr n n' r hIp
  have hFs : Fsel n r m = Fsel n' r m := Fsel_congr n n' r m hr2 hrn hrn' hIp hb
  have e1 : (∏ k ∈ (Esel n r) \ (Fsel n r m), qi n r k) * (∏ k ∈ Fsel n r m, qi n r k) = Qr n r :=
    Finset.prod_sdiff (Fsel_subset_Esel n r m)
  have e2 : (∏ k ∈ (Esel n' r) \ (Fsel n' r m), qi n' r k) * (∏ k ∈ Fsel n' r m, qi n' r k)
      = Qr n' r := Finset.prod_sdiff (Fsel_subset_Esel n' r m)
  have hprodF : (∏ k ∈ Fsel n r m, qi n r k) = (∏ k ∈ Fsel n' r m, qi n' r k) := hP
  have hprodS : (∏ k ∈ (Esel n r) \ (Fsel n r m), qi n r k)
      = (∏ k ∈ (Esel n' r) \ (Fsel n' r m), qi n' r k) := by
    rw [← hEs, ← hFs]
    exact Finset.prod_congr rfl fun k hk =>
      hqi k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2
  rw [← e1, ← e2, hprodS, hprodF]

/-
**Fiber injectivity.**  An element of the fixed initial segment fiber is determined by
its record `(I₊, b, a, ε, κ)`.
-/
theorem fiber_inj (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hkap : ∀ i, i < hr r → kappav n r i = kappav n' r i) : n = n' := by
  have hqi := qi_recon_eq n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha he hkap
  have hP := Pval_eq n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha he hqi
  have hQr := Qr_eq_of_data n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha hqi hP
  rw [ n_eq_m_mul_Qr n r m ( by linarith ) ( ht ▸ hrt ) hn0 hmn,
    n_eq_m_mul_Qr n' r m ( by linarith ) ( ht' ▸ hrt ) hn0' hmn', hQr ]

/-! ### The fixed initial segment fiber bound (counting) -/

/-- The fixed initial segment fiber. -/
noncomputable def fixedFiber (x : ℝ) (t r m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qr n r = m)

/-- The record-encoding map into a finite product type. -/
noncomputable def encRec (_x : ℝ) (r m : ℕ) (n : ℕ) :
    Finset ℕ × (Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) × (Fin (hr r) → Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) :=
  (Iplus n r,
   (fun j => bvec n r m j),
   (fun i => avec n r m i),
   (fun i k => if (k : ℕ) ∈ Esel n r then epsv n r m i k else 0),
   (fun i => kappav n r i))

/-- The finite target of the encoding. -/
noncomputable def encTarget (x : ℝ) (r m : ℕ) :
    Finset (Finset ℕ × (Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) × (Fin (hr r) → Fin (sr r) → ℕ) × (Fin (hr r) → ℕ)) :=
  (Finset.range (hr r)).powerset ×ˢ
  (Fintype.piFinset fun _ => insert 0 m.primeFactors) ×ˢ
  (Fintype.piFinset fun _ => m.divisors) ×ˢ
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => ({0, 1} : Finset ℕ)) ×ˢ
  (Fintype.piFinset fun _ => Finset.range (Nat.log 2 ⌊x⌋₊ + 1))

/-
Cardinality of the encoding target.
-/
theorem encTarget_card (x : ℝ) (r m : ℕ) :
    (encTarget x r m).card
      = 2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * (tauCount m) ^ (hr r)
          * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r) := by
  unfold encTarget; simp +decide [ Fintype.card_fin ] ; ring;

/-
Each valuation-excess bit at a deleted slot is `≤ 1`.
-/
theorem epsv_le_one (n r m i k : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < sr r) (hk : k ∈ Esel n r) :
    epsv n r m i k ≤ 1 := by
  apply (valuation_bit (Qr n r) m (Dwit n (qi n r i)) (Qr_squarefree n r (by linarith) hrn) (by
  rw [ hm, Ne.eq_def, Nat.div_eq_zero_iff ];
  exact not_or.mpr ⟨ Nat.ne_of_gt ( Finset.prod_pos fun x hx => Nat.Prime.pos ( qi_prime n r x ( by linarith ) ( by linarith ) ( by
    exact Esel_lt_sr n r x hx ) ) ), not_lt_of_ge ( Nat.le_of_dvd ( Nat.pos_of_ne_zero hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ) ⟩) (by
  rw [ hm, Nat.div_mul_cancel ( Qr_dvd n r ( by linarith ) hrn hn0 ) ];
  exact Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) hrn hi ) ( qi_dvd n r i ( by linarith ) hrn hi ) hn0 |>.1) (by
  exact Nat.ne_of_gt ( Nat.pos_of_dvd_of_pos ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |>.1 ) ( Nat.pos_of_ne_zero hn0 ) ))).left (qi n r k) (by
  convert Qr_primeFactors n r ( by linarith ) hrn |> fun h => h.symm ▸ Finset.mem_image_of_mem _ hk using 1)

/-
The branch index is at most `log₂ N` whenever `n ≤ N`.
-/
theorem kappav_le_logx (n r i N : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) (hnN : n ≤ N) : kappav n r i ≤ Nat.log 2 N := by
  -- The index kappav n r i is the position of qi n r i in the sorted list of prime factors of Dwit n (qi n r i) - 1.
  have h_index : kappav n r i < (Dwit n (qi n r i) - 1).primeFactors.card := by
    have h_index : qi n r i ∈ ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)) := by
      convert Finset.mem_sort ( α := ℕ ) ( · ≤ · ) |>.2 _;
      have := qi_dvd_Dwit_sub_one n r i hn hr1 hrn hn0 hi;
      exact Nat.mem_primeFactors.mpr ⟨ qi_prime n r i hr1 hrn hi, this, Nat.sub_ne_zero_of_lt <| Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ by linarith [ Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 ], by linarith [ Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 ] ⟩ ⟩;
    simpa only [kappav, Finset.length_sort] using List.idxOf_lt_length_iff.mpr h_index
  refine le_trans h_index.le ?_;
  refine' Nat.le_log_of_pow_le ( by decide ) _;
  refine' le_trans _ ( Nat.le_trans ( Nat.le_of_dvd ( Nat.pos_of_ne_zero hn0 ) ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 |>.1 ) ) hnN );
  have h_prod_le : ∏ p ∈ (Dwit n (qi n r i) - 1).primeFactors, p ≤ Dwit n (qi n r i) - 1 := by
    exact Nat.le_of_dvd ( Nat.sub_pos_of_lt ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 |>.2.1 ) ) ( Nat.prod_primeFactors_dvd _ );
  exact le_trans ( by simpa using Finset.prod_le_prod' fun p hp => Nat.Prime.two_le <| Nat.prime_of_mem_primeFactors hp ) ( h_prod_le.trans <| Nat.pred_le _ )

/-
The `m`-quotient is positive on the fiber.
-/
theorem mval_pos (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn1 : 1 ≤ n)
    (hm : m = n / Qr n r) : 1 ≤ m := by
  rw [ hm ];
  refine' Nat.div_pos ( Nat.le_of_dvd hn1 _ ) ( Nat.pos_of_dvd_of_pos _ hn1 ); all_goals exact Qr_dvd n r hr1 hrn ( by linarith )

/-
The encoding maps the fiber into the target.
-/
theorem encRec_mapsTo (x : ℝ) (t r m : ℕ) (_hx : 3 ≤ x) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    ∀ n ∈ fixedFiber x t r m, encRec x r m n ∈ encTarget x r m := by
  intro n hn; simp +decide [ encTarget ] ;
  refine' ⟨ _, _, _, _, _ ⟩;
  · exact fun i hi => Finset.mem_range.mpr ( Finset.mem_filter.mp hi |>.1 |> Finset.mem_range.mp );
  · unfold fixedFiber at hn; simp_all +decide [ encRec ] ;
    intro a; unfold bvec; split_ifs <;> simp_all +decide ;
    exact Or.inr ⟨ qi_prime n r a ( by linarith ) ( by linarith ) ( by exact a.2 ), by linarith [ Nat.div_pos ( show n ≥ Qr n r from Nat.le_of_dvd ( by linarith ) ( Qr_dvd n r ( by linarith ) ( by linarith ) ( by linarith ) ) ) ( show 0 < Qr n r from Nat.pos_of_ne_zero ( by
                                                                                                                                                                                                                                        exact Finset.prod_ne_zero_iff.mpr fun i hi => Nat.Prime.ne_zero ( qi_prime n r i ( by linarith ) ( by linarith ) ( by exact Esel_lt_sr n r i hi ) ) ) ) ] ⟩;
  · unfold fixedFiber at hn; simp_all +decide [ encRec ] ;
    refine' fun a => ⟨ Nat.gcd_dvd_right _ _, _ ⟩;
    exact Nat.ne_of_gt ( mval_pos n r m ( by linarith ) ( by linarith ) ( by linarith ) ( by tauto ) );
  · intro i j; by_cases hij : j.val ∈ Esel n r <;> simp +decide [ *, encRec ] ;
    have := epsv_le_one n r m i j ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all +decide [ fixedFiber ];
    · interval_cases epsv n r m i j <;> trivial;
    · linarith;
    · exact lt_of_lt_of_le i.2 ( by linarith [ two_hr_le_sr r ] );
  · intro i; exact kappav_le_logx n r i ⌊x⌋₊ (by
    exact Finset.mem_filter.mp hn |>.2.1) (by
    linarith) (by
    unfold fixedFiber at hn; aesop;) (by
    exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 )) (by
    exact lt_of_lt_of_le i.2 ( Nat.le_of_lt_succ <| by linarith [ show sr r = 1 + Nat.log 2 r from rfl, show hr r = sr r / 2 from rfl, Nat.div_mul_le_self ( sr r ) 2 ] )) (by
    exact Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.2) ;

/-
The encoding is injective on the fiber.
-/
theorem encRec_injOn (x : ℝ) (t r m : ℕ) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    Set.InjOn (encRec x r m) (fixedFiber x t r m) := by
  -- By definition of `fixedFiber`, if `encRec x r m n = encRec x r m n'`, then `n` and `n'` must satisfy the same conditions.
  intro n hn n' hn' h_eq
  have h_eq_conditions : n ∈ Acal ∧ n' ∈ Acal ∧ omegaCount n = t ∧ omegaCount n' = t ∧ n / Qr n r = m ∧ n' / Qr n' r = m := by
    unfold fixedFiber at hn hn'; aesop;
  apply fiber_inj n n' r m t;
  all_goals simp_all +decide [ encRec ];
  all_goals norm_num [ funext_iff ] at *;
  any_goals intro i hi; exact h_eq.2.2.1 ⟨ i, hi ⟩;
  · exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 );
  · exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn' |>.1 ) |>.1 );
  · exact fun j hj => h_eq.2.1 ⟨ j, hj ⟩;
  · intro i k hi hk;
    have := h_eq.2.2.2.1 ⟨ i, hi ⟩ ⟨ k, by
      exact Esel_lt_sr n r k hk ⟩
    generalize_proofs at *;
    have hk2 : k ∈ Esel n' r := Esel_congr n n' r h_eq.1 ▸ hk
    simpa [hk, hk2] using this
  · exact fun i hi => h_eq.2.2.2.2 ⟨ i, hi ⟩

/-
**Fixed initial segment fiber bound, combinatorial form (Prop 8.5 pre-analysis).**
-/
theorem fixed_prefix_card_le (x : ℝ) (t r m : ℕ) (hx : 3 ≤ x) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    (fixedFiber x t r m).card
      ≤ 2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * (tauCount m) ^ (hr r)
          * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r) := by
  rw [ ← encTarget_card ];
  refine' le_trans _ ( Finset.card_le_card <| show encTarget x r m ≥ Finset.image ( encRec x r m ) ( fixedFiber x t r m ) from _ );
  · rw [ Finset.card_image_of_injOn ] ; exact fun a ha b hb hab => by have := encRec_injOn x t r m hr2 hrt ; exact this ha hb hab;
  · exact Finset.image_subset_iff.mpr fun n hn => encRec_mapsTo x t r m hx hr2 hrt n hn

/-! ### The canonical score-maximizing divisor -/

/-- The `r`-th largest prime factor of `n` (`1` if out of range). -/
noncomputable def pnth (n r : ℕ) : ℕ := (n.primeFactors.sort (· ≥ ·)).getD (r - 1) 1

/-- The canonical score `σ_1 = log p_1`, `σ_r = h_r log p_r` (`r ≥ 2`). -/
noncomputable def score (n r : ℕ) : ℝ :=
  if r = 1 then Real.log (pnth n 1) else (hr r : ℝ) * Real.log (pnth n r)

/-- The canonical maximizing index (a deterministic argmax over `[1, ω n]`). -/
noncomputable def rhoIdx (n : ℕ) : ℕ :=
  if h : (Finset.Icc 1 (omegaCount n)).Nonempty
  then (Finset.exists_max_image (Finset.Icc 1 (omegaCount n)) (score n) h).choose
  else 1

/-- The canonical compression divisor `Q(n)`. -/
noncomputable def Qcanon (n : ℕ) : ℕ :=
  if rhoIdx n = 1 then pnth n 1 else Qr n (rhoIdx n)

/-
Each selected prime is at least the `r`-th largest prime.
-/
theorem pnth_le_qi (n r j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hj : j ∈ Esel n r) :
    pnth n r ≤ qi n r j := by
  -- Let `L = n.primeFactors.sort (· ≥ ·)`. `L` is sorted in `≥` order (`Finset.sort_sorted`) and has length `omegaCount n` (`Finset.length_sort`, `= n.primeFactors.card`).
  set L := n.primeFactors.sort (· ≥ ·) with hL_def
  -- `L` is sorted in `≥` order; `Finset.pairwise_sort` states this directly as
  -- a `List.Pairwise`, which is exactly the form consumed by
  -- `List.pairwise_iff_get` below.
  have hL_sorted : List.Pairwise (· ≥ ·) L := by
    exact Finset.pairwise_sort _ _
  have hL_length : L.length = omegaCount n := by
    aesop
  have hL_getD : pnth n r = L.getD (r - 1) 1 := by
    rfl
  have hL_getD' : pnth n r = L.get ⟨r - 1, by
    omega⟩ := by
    grind
  generalize_proofs at *;
  -- `j ∈ Esel n r` gives `j < sr r` (`Esel_lt_sr`), so `qi n r j ∈ Siter n (topR n r) j` (`qi_mem_Siter`) `subseteq topR n r` (`Siter_subset`).
  have hq_subset_topR : qi n r j ∈ topR n r := by
    exact Siter_subset n r j |> fun h => h <| qi_mem_Siter n r j hr1 hrn <| Esel_lt_sr n r j hj;
  -- `topR n r = (L.take r).toFinset`, so `qi n r j ∈ (L.take r).toFinset`, i.e. `qi n r j ∈ L.take r` (`List.mem_toFinset`).
  have hq_mem_take : qi n r j ∈ L.take r := by
    unfold topR at hq_subset_topR; aesop;
  obtain ⟨ k, hk ⟩ := List.mem_iff_get.mp hq_mem_take;
  have := List.pairwise_iff_get.mp hL_sorted; simp_all +decide ;
  by_cases hk_lt_r : k.val < r - 1;
  · specialize this ⟨ k, by
      grind +revert ⟩ ⟨ r - 1, by
      grind ⟩ hk_lt_r
    generalize_proofs at *;
    grind;
  · grind

/-
Lower bound `Q_r(n) ≥ p_r ^ h_r`.
-/
theorem Qr_ge (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    (pnth n r) ^ (hr r) ≤ Qr n r := by
  convert Finset.prod_le_prod' fun j hj => pnth_le_qi n r j hr1 hrn hj;
  · rw [ Finset.prod_const, Esel_card ]
  · rfl

/-
`ρ(n) ∈ [1, ω n]`.
-/
theorem rhoIdx_mem (n : ℕ) (h : 1 ≤ omegaCount n) : rhoIdx n ∈ Finset.Icc 1 (omegaCount n) := by
  unfold rhoIdx; split_ifs ;
  · grind +qlia;
  · exact Finset.mem_Icc.mpr ⟨ le_rfl, h ⟩

/-
`ρ(n)` maximizes the score.
-/
theorem rhoIdx_max (n r : ℕ) (h : 1 ≤ omegaCount n) (hr : r ∈ Finset.Icc 1 (omegaCount n)) :
    score n r ≤ score n (rhoIdx n) := by
  convert ( Finset.exists_max_image ( Finset.Icc 1 ( omegaCount n ) ) ( score n ) ( by aesop ) ) |> Classical.choose_spec |> And.right |> fun h => h r hr using 1;
  unfold rhoIdx; aesop;

/-
`Q(n)` is squarefree.
-/
theorem Qcanon_squarefree (n : ℕ) : Squarefree (Qcanon n) := by
  unfold Qcanon;
  split_ifs;
  · -- If `rhoIdx n = 1`, then by definition `omegaCount n` is empty or `pnth n 1 = 1`. In either case, `pnth n 1` is squarefree.
    by_cases h_empty : omegaCount n = 0;
    · unfold pnth; aesop;
    · -- Since `omegaCount n ≠ 0`, `pnth n 1` is a prime factor of `n`.
      have h_prime : ∃ p, p ∈ n.primeFactors ∧ pnth n 1 = p := by
        unfold pnth;
        rcases x : n.primeFactors.sort ( · ≥ · ) with ( _ | ⟨ p, _ | ⟨ q, l ⟩ ⟩ ) <;> simp_all +decide;
        · replace x := congr_arg List.length x ; simp_all +decide;
        · replace x := congr_arg List.toFinset x; rw [ Finset.ext_iff ] at x; specialize x p; aesop;
        · replace x := congr_arg List.toFinset x; rw [ Finset.ext_iff ] at x; specialize x p; aesop;
      rcases h_prime with ⟨ p, hp₁, hp₂ ⟩ ; rw [ hp₂ ] ; exact Nat.prime_iff.mp ( Nat.prime_of_mem_primeFactors hp₁ ) |> fun h => h.squarefree;
  · apply Qr_squarefree;
    · unfold rhoIdx at *;
      grind;
    · by_cases h : 1 ≤ omegaCount n <;> simp_all +decide [ rhoIdx ];
      grind +splitIndPred

/-
`Q(n) ∣ n`.
-/
theorem Qcanon_dvd (n : ℕ) (hn : n ∈ Acal) (h2 : 2 ≤ omegaCount n) : Qcanon n ∣ n := by
  by_cases h : rhoIdx n = 1 <;> simp_all +decide [ Qcanon ];
  · unfold pnth;
    rcases k : n.primeFactors.sort ( fun x1 x2 => x1 ≥ x2 ) <;> simp_all +decide;
    replace k := congr_arg List.toFinset k; rw [ Finset.ext_iff ] at k; specialize k ‹_›; aesop;
  · apply Qr_dvd;
    · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
    · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.2;
    · unfold omegaCount at h2; aesop;

/-! ### The reciprocal staircase sum (Lemma 9.1) -/

/-
As reals, `hr r ≥ (log₂ r)/2`.
-/
theorem hr_ge_half_log (r : ℕ) : (Nat.log 2 r : ℝ) / 2 ≤ (hr r : ℝ) := by
  rw [ div_le_iff₀ ] <;> norm_cast;
  unfold hr;
  unfold sr; omega;

/-
`1 ≤ h_r` for `r ≥ 2`.
-/
theorem one_le_hr (r : ℕ) (hr2 : 2 ≤ r) : 1 ≤ hr r := by
  unfold hr;
  unfold sr;
  exact Nat.div_pos ( by linarith [ Nat.log_pos one_lt_two hr2 ] ) zero_lt_two

/-
If `h_r < K` then `r < 2 ^ (2 K)`.
-/
theorem hr_small_lt (r K : ℕ) (h : hr r < K) : r < 2 ^ (2 * K) := by
  rcases r with ( _ | _ | r ) <;> simp_all +arith +decide [ hr ];
  · grind;
  · unfold sr at h;
    have := Nat.lt_pow_of_log_lt ( by linarith ) ( show Nat.log 2 ( r + 2 ) < 2 * K from by omega ) ; linarith

/-
Asymptotic ratio: `h_t / (log t / (2 log 2)) → 1`.
-/
open Filter

theorem hr_div_log_tendsto :
    Tendsto (fun t : ℕ => (hr t : ℝ) / (Real.log t / (2 * Real.log 2)))
      atTop (nhds 1) := by
  let L (t : ℕ) : ℝ := Real.logb 2 t / 2
  have hL : Tendsto L atTop atTop :=
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have bounds (t : ℕ) : -1 ≤ (hr t : ℝ) - L t ∧ (hr t : ℝ) - L t ≤ 1 := by
    have ha := Real.natLog_le_logb t 2
    have hb := Nat.lt_floor_add_one (Real.logb 2 t)
    rw [← Nat.cast_ofNat, Real.natFloor_logb_natCast] at hb
    have lo : Nat.log 2 t ≤ 2 * hr t := by unfold hr sr; omega
    have hi : 2 * hr t ≤ Nat.log 2 t + 1 := by unfold hr sr; omega
    have lo' : (Nat.log 2 t : ℝ) ≤ 2 * hr t := by exact_mod_cast lo
    have hi' : 2 * (hr t : ℝ) ≤ Nat.log 2 t + 1 := by exact_mod_cast hi
    dsimp [L]
    norm_num at ha hb
    constructor <;> linarith
  have hz : Tendsto (fun t : ℕ => ((hr t : ℝ) - L t) / L t) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall fun t => (bounds t).1)
      (Eventually.of_forall fun t => (bounds t).2) hL
  have H := hz.add_const 1
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with t ht
  have heq : Real.log t / (2 * Real.log 2) = L t := by
    dsimp [L, Real.logb]; ring
  rw [heq]
  field_simp; ring
/-
**Reciprocal staircase upper bound.**  For every `ε > 0`, eventually
`∑_{r=2}^t 1/h_r ≤ (2 log 2 + ε) · t / log t`.
-/
theorem sum_inv_hr_le (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (∑ r ∈ Finset.Icc 2 t, (1 : ℝ) / (hr r)) ≤ (2 * Real.log 2 + ε) * t / Real.log t := by
  -- Choose δ ∈ (0,1) with 2 * Real.log 2 / (1 - δ) < 2 * Real.log 2 + ε/2.
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * Real.log 2 / (1 - δ) < 2 * Real.log 2 + ε / 2 := by
    have hδ : Filter.Tendsto (fun δ : ℝ => 2 * Real.log 2 / (1 - δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.log 2)) := by
      simpa using (show ContinuousAt (fun d : ℝ => 2 * Real.log 2 / (1-d)) 0 by fun_prop (disch := norm_num)).continuousWithinAt.tendsto (s := Set.Ioi 0)
    have := hδ.eventually ( gt_mem_nhds <| show 2 * Real.log 2 < 2 * Real.log 2 + ε / 2 by linarith ) ; have := this.and ( Ioo_mem_nhdsGT_of_mem ⟨ le_rfl, zero_lt_one ⟩ ) ; obtain ⟨ δ, hδ₁, hδ₂ ⟩ := this.exists; exact ⟨ δ, hδ₂.1, hδ₂.2, hδ₁ ⟩ ;
  -- Define the threshold `K t := ⌈(1-δ) * (hr t : ℝ)⌉₊`.
  set K := fun t : ℕ => Nat.ceil ((1 - δ) * (hr t : ℝ));
  -- Show that eventually `∑_{r∈L} 1/(hr r) ≤ (2 log 2 + ε/2) t/log t`.
  have h_sum_L : ∃ T : ℕ, ∀ t ≥ T, (∑ r ∈ Finset.filter (fun r => K t ≤ hr r) (Finset.Icc 2 t), (1 / (hr r : ℝ))) ≤ (2 * Real.log 2 + ε / 2) * t / Real.log t := by
    -- For `r ∈ L`, `1/(hr r) ≤ 1/(K t)` (since `hr r ≥ K t ≥ ...`, use `one_le_hr`, and `K t ≥ (1-δ) hr t`).
    have h_sum_L_bound : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ Finset.filter (fun r => K t ≤ hr r) (Finset.Icc 2 t), (1 / (hr r : ℝ))) ≤ (t : ℝ) / (K t : ℝ) := by
      intros t ht
      have h_card_L : (Finset.filter (fun r => K t ≤ hr r) (Finset.Icc 2 t)).card ≤ t := by
        exact le_trans ( Finset.card_filter_le _ _ ) ( by simp );
      refine' le_trans ( Finset.sum_le_sum fun x hx => one_div_le_one_div_of_le _ <| Nat.cast_le.mpr <| Finset.mem_filter.mp hx |>.2 ) _ <;> norm_num [ div_eq_mul_inv ];
      · exact Nat.ceil_pos.mpr ( mul_pos ( by linarith ) ( Nat.cast_pos.mpr ( one_le_hr t ht ) ) );
      · exact mul_le_mul_of_nonneg_right ( mod_cast h_card_L ) ( by positivity );
    -- Since `K t ≥ (1-δ) hr t`, we have `t / (K t) ≤ t / ((1-δ) hr t)`.
    have h_sum_L_bound' : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ Finset.filter (fun r => K t ≤ hr r) (Finset.Icc 2 t), (1 / (hr r : ℝ))) ≤ (t : ℝ) / ((1 - δ) * (hr t : ℝ)) := by
      intro t ht; specialize h_sum_L_bound t ht; refine le_trans h_sum_L_bound ?_; gcongr;
      · exact mul_pos ( by linarith ) ( Nat.cast_pos.mpr ( one_le_hr t ht ) );
      · exact Nat.le_ceil _;
    -- Since `hr t / (log t / (2 log 2)) → 1`, we have `t / ((1-δ) hr t) / (t/log t) → 2 log 2/(1-δ)`.
    have h_lim : Filter.Tendsto (fun t : ℕ => (t : ℝ) / ((1 - δ) * (hr t : ℝ)) / (t / Real.log t)) Filter.atTop (nhds (2 * Real.log 2 / (1 - δ))) := by
      have h_lim : Filter.Tendsto (fun t : ℕ => (hr t : ℝ) / (Real.log t / (2 * Real.log 2))) Filter.atTop (nhds 1) := by
        convert hr_div_log_tendsto using 1;
      have := h_lim.inv₀ ; norm_num at *;
      convert this.const_mul ( 2 * Real.log 2 / ( 1 - δ ) ) |> Filter.Tendsto.congr' _ using 2;
      · ring;
      · filter_upwards [ Filter.eventually_gt_atTop 1 ] with t ht ; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( zero_lt_one.trans_le ( Nat.one_le_cast.mpr ht.le ) ) ];
        exact Or.inl <| Or.inl <| by ring;
    have := h_lim.eventually ( gt_mem_nhds <| show 2 * Real.log 2 / ( 1 - δ ) < 2 * Real.log 2 + ε / 2 from hδ_lt.2 );
    simp +zetaDelta at *;
    obtain ⟨ T, hT ⟩ := this; use T + 2; intros t ht; specialize hT t ( by linarith ) ; rw [ div_lt_iff₀ ] at hT;
    · exact le_trans ( h_sum_L_bound' t ( by linarith ) ) ( by simpa only [ mul_div_assoc ] using hT.le );
    · exact div_pos ( Nat.cast_pos.mpr ( by linarith ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr ( by linarith ) ) );
  -- Show that eventually `∑_{r∈S} 1/(hr r) ≤ (ε/2) t/log t`.
  have h_sum_S : ∃ T : ℕ, ∀ t ≥ T, (∑ r ∈ Finset.filter (fun r => hr r < K t) (Finset.Icc 2 t), (1 / (hr r : ℝ))) ≤ (ε / 2) * t / Real.log t := by
    -- Since $hr r < K t$, we have $r < 2^{2K t}$.
    have h_bound_S : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ Finset.filter (fun r => hr r < K t) (Finset.Icc 2 t), (1 / (hr r : ℝ))) ≤ (2 ^ (2 * K t) : ℝ) := by
      intros t ht
      have h_bound_S : ∀ r ∈ Finset.filter (fun r => hr r < K t) (Finset.Icc 2 t), r < 2 ^ (2 * K t) := by
        intros r hr;
        have := hr_small_lt r ( K t ) ?_ <;> aesop;
      refine' le_trans ( Finset.sum_le_sum fun x hx => one_div_le_one_div_of_le _ <| show ( hr x : ℝ ) ≥ 1 from _ ) _ <;> norm_num;
      · exact one_le_hr x ( by linarith [ Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) ] );
      · exact_mod_cast le_trans ( Finset.card_le_card <| show Finset.filter ( fun r => hr r < K t ) ( Finset.Icc 2 t ) ⊆ Finset.Ico 2 ( 2 ^ ( 2 * K t ) ) from fun x hx => Finset.mem_Ico.mpr ⟨ Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) |>.1, h_bound_S x hx ⟩ ) ( by norm_num );
    -- Since $K t \leq (1-δ) hr t + 1$, we have $2^{2K t} \leq 4 \cdot (2^{2 hr t})^{1-δ}$.
    have h_exp_bound : ∀ t : ℕ, t ≥ 2 → (2 ^ (2 * K t) : ℝ) ≤ 4 * (2 ^ (2 * hr t)) ^ (1 - δ) := by
      intros t ht
      have h_exp_bound : (2 : ℝ) ^ (2 * K t) ≤ (2 : ℝ) ^ (2 * ((1 - δ) * (hr t : ℝ) + 1)) := by
        exact_mod_cast Real.rpow_le_rpow_of_exponent_le one_le_two ( show ( 2 * K t : ℝ ) ≤ 2 * ( ( 1 - δ ) * hr t + 1 ) by linarith [ Nat.ceil_lt_add_one ( show 0 ≤ ( 1 - δ ) * hr t by exact mul_nonneg ( sub_nonneg.mpr hδ_lt.1.le ) ( Nat.cast_nonneg _ ) ) ] );
      convert h_exp_bound using 1 ; norm_num [ Real.rpow_add, Real.rpow_mul ] ; ring_nf;
      norm_num [ pow_mul', ← Real.mul_rpow ] ; ring_nf;
      rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by positivity ), mul_comm, Real.rpow_mul ( by positivity ), Real.rpow_natCast ];
    -- Since $hr t \leq \log t / (2 \log 2) + 1$, we have \((2^{2 hr t})^{1-δ} \leq (t \cdot 2^{2})^{1-δ}$.
    have h_log_bound : ∀ t : ℕ, t ≥ 2 → (2 ^ (2 * hr t) : ℝ) ≤ (t * 2 ^ 2) := by
      intros t ht
      have h_hr_bound : (hr t : ℝ) ≤ Real.log t / (2 * Real.log 2) + 1 := by
        have h_log_bound : (hr t : ℝ) ≤ (Nat.log 2 t : ℝ) / 2 + 1 := by
          rw [ div_add_one, le_div_iff₀ ] <;> norm_cast;
          exact Nat.div_mul_le_self _ _ |> le_trans <| by unfold sr; linarith;
        refine le_trans h_log_bound ?_;
        rw [ div_add_one, div_add_one, div_le_div_iff₀ ] <;> try positivity;
        have := Real.log_le_log ( by positivity ) ( show ( t : ℝ ) ≥ 2 ^ Nat.log 2 t by exact_mod_cast Nat.pow_log_le_self 2 <| by linarith ) ; norm_num at * ; linarith;
      rw [ ← Real.log_le_log_iff ( by positivity ) ( by positivity ), Real.log_pow ];
      rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_pow ] ; norm_num ; nlinarith [ Real.log_pos one_lt_two, mul_div_cancel₀ ( Real.log t ) ( by positivity : ( 2 * Real.log 2 ) ≠ 0 ) ];
    -- Since $t^{1-δ} \cdot \log t / t \to 0$, we have $4 \cdot (t \cdot 2^{2})^{1-δ} \leq (ε/2) t / \log t$ eventually.
    have h_lim_zero : Filter.Tendsto (fun t : ℕ => (4 * (t * 2 ^ 2 : ℝ) ^ (1 - δ)) / (t / Real.log t)) Filter.atTop (nhds 0) := by
      -- Simplify the expression inside the limit.
      suffices h_simplify : Filter.Tendsto (fun t : ℕ => (4 * (2 ^ 2) ^ (1 - δ) * (t : ℝ) ^ (1 - δ) * Real.log t) / t) Filter.atTop (nhds 0) by
        refine h_simplify.congr' ?_;
        filter_upwards [ Filter.eventually_gt_atTop 0 ] with t ht using by rw [ Real.mul_rpow ( by positivity ) ( by positivity ) ] ; rw [ div_div_eq_mul_div ] ; ring;
      -- We can factor out $t^{1-δ}$ and use the fact that $\frac{\log t}{t^δ}$ tends to $0$ as $t$ tends to infinity.
      have h_factor : Filter.Tendsto (fun t : ℕ => (Real.log t : ℝ) / t ^ δ) Filter.atTop (nhds 0) := by
        -- Let $y = \log t$, therefore the expression becomes $\frac{y}{e^{y \delta}}$.
        suffices h_log : Filter.Tendsto (fun y : ℝ => y / Real.exp (y * δ)) Filter.atTop (nhds 0) by
          have := h_log.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
          refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with t ht using by simp +decide [ Real.rpow_def_of_pos ( Nat.cast_pos.mpr ht ), mul_comm ] );
        -- Let $z = y \delta$, therefore the expression becomes $\frac{z}{e^z}$.
        suffices h_z : Filter.Tendsto (fun z : ℝ => z / Real.exp z) Filter.atTop (nhds 0) by
          have := h_z.comp ( Filter.tendsto_id.atTop_mul_const hδ_pos );
          convert this.div_const δ using 2 <;> norm_num [ div_eq_mul_inv, mul_assoc, mul_comm δ, hδ_pos.ne' ];
        simpa [ Real.exp_neg, div_eq_mul_inv ] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;
      convert h_factor.const_mul ( 4 * ( 2 ^ 2 ) ^ ( 1 - δ ) ) using 2 <;> ring_nf;
      by_cases h : ‹_› = 0 <;> simp +decide [ h, mul_assoc, mul_comm, mul_left_comm ];
      rw [ ← mul_assoc, ← Real.rpow_neg ( by positivity ), ← Real.rpow_neg_one, ← Real.rpow_add ( by positivity ) ] ; ring_nf;
    have := h_lim_zero.eventually ( gt_mem_nhds <| show 0 < ε / 2 by positivity );
    obtain ⟨ T, hT ⟩ := Filter.eventually_atTop.mp this;
    refine' ⟨ T + 2, fun t ht => le_trans ( h_bound_S t ( by linarith ) ) ( le_trans ( h_exp_bound t ( by linarith ) ) _ ) ⟩;
    have := hT t ( by linarith );
    rw [ div_lt_iff₀ ( div_pos ( Nat.cast_pos.mpr ( by linarith ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr ( by linarith ) ) ) ) ] at this;
    rw [ mul_div_assoc ];
    exact le_trans ( mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by positivity ) ( h_log_bound t ( by linarith ) ) ( by linarith ) ) ( by positivity ) ) this.le;
  obtain ⟨ T₁, hT₁ ⟩ := h_sum_L; obtain ⟨ T₂, hT₂ ⟩ := h_sum_S; use Max.max T₁ T₂; intro t ht; specialize hT₁ t ( le_trans ( le_max_left _ _ ) ht ) ; specialize hT₂ t ( le_trans ( le_max_right _ _ ) ht ) ; simp_all +decide [ Finset.sum_filter ] ;
  convert add_le_add hT₁ hT₂ using 1 <;> ring_nf;
  simpa only [ ← Finset.sum_add_distrib ] using Finset.sum_congr rfl fun x hx => by split_ifs <;> linarith;

/-! ### The weighted initial segment bound (Proposition 9.2) -/

/-- The sum of logs of the ordered prime factors equals `log (rad n)`. -/
theorem sum_log_pnth (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 (omegaCount n), Real.log (pnth n r) = Real.log (rad n) := by
  set L := n.primeFactors.sort (· ≥ ·) with hL
  have hlen : L.length = omegaCount n := by rw [hL, Finset.length_sort]
  have hstep : ∑ r ∈ Finset.Icc 1 (omegaCount n), Real.log (pnth n r)
      = ∑ r ∈ Finset.Icc 1 L.length, Real.log ((L.getD (r-1) 1 : ℕ) : ℝ) := by
    rw [← hlen]
    apply Finset.sum_congr rfl
    intro r _
    simp only [pnth, ← hL]
  rw [hstep]
  have hreindex : ∑ r ∈ Finset.Icc 1 L.length, Real.log ((L.getD (r-1) 1 : ℕ):ℝ)
      = ∑ i ∈ Finset.range L.length, Real.log ((L.getD i 1 : ℕ):ℝ) := by
    apply Finset.sum_nbij' (fun r => r - 1) (fun i => i + 1) <;> simp_all;
    omega
  rw [hreindex]
  have hmap : ∑ i ∈ Finset.range L.length, Real.log ((L.getD i 1 : ℕ):ℝ)
      = (L.map (fun x : ℕ => Real.log (x:ℝ))).sum := by
    symm
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih, add_comm]
  rw [hmap]
  have hnodup : L.Nodup := by rw [hL]; exact Finset.sort_nodup _ _
  have htofin : (L.map (fun x : ℕ => Real.log (x:ℝ))).sum
      = ∑ x ∈ L.toFinset, Real.log (x:ℝ) := by
    rw [Finset.sum, List.toFinset_val, List.dedup_eq_self.mpr hnodup, Multiset.map_coe,
      Multiset.sum_coe]
  rw [htofin]
  have htoeq : L.toFinset = n.primeFactors := by rw [hL]; exact Finset.sort_toFinset _ _
  rw [htoeq, ← Real.log_prod]
  · congr 1
    rw [rad, Nat.cast_prod]; rfl
  · intro p hp
    have := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast this.ne_zero

/-
`log Q(n)` dominates the maximal score.
-/
theorem log_Qcanon_ge_score (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    score n (rhoIdx n) ≤ Real.log (Qcanon n) := by
  by_cases h : rhoIdx n = 1 <;> simp_all +decide [ score ];
  · unfold Qcanon; aesop;
  · rw [ Qcanon ];
    convert Real.log_le_log ?_ ( Nat.cast_le.mpr ( Qr_ge n ( rhoIdx n ) ?_ ?_ ) ) using 1 <;> norm_num [ h ];
    · exact pow_pos ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <| by
        unfold pnth;
        have h_prime_factors : ∀ x ∈ n.primeFactors.sort (· ≥ ·), x ≠ 0 := by
          exact fun x hx => Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors <| Finset.mem_sort ( α := ℕ ) ( · ≥ · ) |>.1 hx;
        grind ) _;
    · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
    · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.2

/-
The averaging bound: `log (rad n) ≤ M · (1 + ∑ 1/h_r)`.
-/
theorem W_le_M_sum (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    Real.log (rad n)
      ≤ score n (rhoIdx n) * (1 + ∑ r ∈ Finset.Icc 2 (omegaCount n), (1 : ℝ) / (hr r)) := by
  -- By definition of $score$, we know that for any $r \in \{1, 2, \ldots, \omega(n)\}$, $score n r \leq score n (rhoIdx n)$.
  have h_score_le : ∀ r ∈ Finset.Icc 1 (omegaCount n), (if r = 1 then Real.log (pnth n 1) else (hr r : ℝ) * Real.log (pnth n r)) ≤ score n (rhoIdx n) := by
    intro r hr; exact rhoIdx_max n r (by omega) hr
  -- Applying the bound from h_score_le to each term in the sum, we get:
  have h_sum_bound : ∑ r ∈ Finset.Icc 2 (omegaCount n), Real.log (pnth n r) ≤ ∑ r ∈ Finset.Icc 2 (omegaCount n), (score n (rhoIdx n)) / (hr r : ℝ) := by
    gcongr;
    rw [ le_div_iff₀ ( Nat.cast_pos.mpr <| one_le_hr _ <| by linarith [ Finset.mem_Icc.mp ‹_› ] ) ];
    grind +qlia;
  convert add_le_add ( show Real.log ( pnth n 1 ) ≤ score n ( rhoIdx n ) from by
                        simpa using h_score_le 1 ( Finset.mem_Icc.mpr ⟨ by norm_num, by linarith ⟩ ) ) h_sum_bound using 1;
  · rw [ ← sum_log_pnth ];
    rw [ Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; aesop;
  · simp +decide [ div_eq_mul_inv, mul_add, Finset.mul_sum _ _ _ ]

/-
**Proposition 9.2 (weighted initial segment).**
-/
theorem weighted_prefix (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ n, n ∈ Acal → T ≤ omegaCount n →
      (1 - η) / (2 * Real.log 2) * Real.log (rad n) * Real.log (omegaCount n) / (omegaCount n)
        ≤ Real.log (Qcanon n) := by
  by_cases hη1 : η ≥ 1;
  · use 1; intros n hn hn'; exact le_trans ( div_nonpos_of_nonpos_of_nonneg ( mul_nonpos_of_nonpos_of_nonneg ( mul_nonpos_of_nonpos_of_nonneg ( div_nonpos_of_nonpos_of_nonneg ( by linarith ) ( by positivity ) ) ( Real.log_nonneg ( mod_cast Nat.pos_of_ne_zero ( by
      exact Finset.prod_ne_zero_iff.mpr fun p hp => Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors hp ) ) ) ) ( Real.log_nonneg ( mod_cast Nat.one_le_iff_ne_zero.mpr ( by
      finiteness ) ) ) ) ( Nat.cast_nonneg _ ) ) ( Real.log_nonneg ( mod_cast Nat.pos_of_ne_zero ( by
      exact Nat.ne_of_gt ( Nat.pos_of_ne_zero ( by exact fun h => by have := Qcanon_squarefree n; simp_all +decide ) ) ) ) ) ;
  · -- Choose ε such that (1 - η) * (2 * Real.log 2 + ε) / (2 * Real.log 2) < 1.
    obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, (1 - η) * (2 * Real.log 2 + ε) / (2 * Real.log 2) < 1 := by
      exact ⟨ ( 2 * Real.log 2 * ( 1 - ( 1 - η ) ) / 2 ) / ( 1 - η ), div_pos ( div_pos ( mul_pos ( mul_pos two_pos ( Real.log_pos one_lt_two ) ) ( by linarith ) ) zero_lt_two ) ( by linarith ), by rw [ div_lt_iff₀ ( by positivity ) ] ; nlinarith [ Real.log_pos one_lt_two, mul_div_cancel₀ ( 2 * Real.log 2 * ( 1 - ( 1 - η ) ) / 2 ) ( by linarith : ( 1 - η ) ≠ 0 ) ] ⟩;
    -- Set `κ := (1 - η) * (2 * Real.log 2 + ε) / (2 * Real.log 2)`, so `κ < 1`.
    set κ : ℝ := (1 - η) * (2 * Real.log 2 + ε) / (2 * Real.log 2) with hκ_def
    have hκ_lt_1 : κ < 1 := by
      exact hε;
    obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, ∀ t : ℕ, T₁ ≤ t → (1 - η) / (2 * Real.log 2) * (Real.log t / t) ≤ 1 - κ := by
      have h_log_div_t_zero : Filter.Tendsto (fun t : ℕ => Real.log t / t) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{1}{x}$, so we can rewrite the limit as $\lim_{y \to 0^+} y \log(1/y)$.
        suffices h_log_recip : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
          exact h_log_recip.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      simpa using h_log_div_t_zero.const_mul _ |> fun h => h.eventually ( ge_mem_nhds <| by linarith );
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → (∑ r ∈ Finset.Icc 2 t, (1 : ℝ) / (hr r)) ≤ (2 * Real.log 2 + ε) * t / Real.log t := by
      convert sum_inv_hr_le ε hε_pos using 1;
    refine' ⟨ Max.max ( Max.max T₀ T₁ ) 3, fun n hn hn' => _ ⟩ ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
    -- Using the bounds from `hT₀` and `hT₁`, we can simplify the expression.
    have h_simplify : (1 - η) / (2 * Real.log 2) * Real.log (rad n) * Real.log (omegaCount n) / (omegaCount n) ≤ Real.log (rad n) / (1 + ∑ r ∈ Finset.Icc 2 (omegaCount n), (1 : ℝ) / (hr r)) := by
      have h_simplify : (1 - η) / (2 * Real.log 2) * Real.log (omegaCount n) / (omegaCount n) * (1 + ∑ r ∈ Finset.Icc 2 (omegaCount n), (1 : ℝ) / (hr r)) ≤ 1 := by
        have := hT₁ ( omegaCount n ) hn'.2.1; have := hT₀ ( omegaCount n ) hn'.1; norm_num at *;
        field_simp at *;
        rw [ div_le_iff₀ ( by norm_cast; linarith ) ] at *;
        rw [ le_div_iff₀ ( Real.log_pos <| by norm_cast; linarith ) ] at this;
        nlinarith [ show 0 ≤ ( 1 - η ) * Real.log ( omegaCount n ) by exact mul_nonneg ( sub_nonneg.2 hη1.le ) ( Real.log_nonneg ( by norm_cast; linarith ) ) ];
      rw [ le_div_iff₀ ];
      · convert mul_le_mul_of_nonneg_right h_simplify ( Real.log_nonneg <| show ( rad n : ℝ ) ≥ 1 from mod_cast Nat.one_le_iff_ne_zero.mpr <| by
                                                                            exact Finset.prod_ne_zero_iff.mpr fun p hp => Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors hp ) using 1 ; ring;
        ring;
      · exact add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun _ _ => by positivity;
    convert h_simplify.trans _ using 1;
    · unfold rad; norm_num [ Finset.prod_natCast ] ; ring;
    · refine' le_trans _ ( log_Qcanon_ge_score n ( by linarith ) );
      have := W_le_M_sum n ( by linarith );
      rwa [ div_le_iff₀ ( add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun _ _ => by positivity ) ]

end Erdos768Comp

/-!
# Erdős Problem 768 — the canonical compression fiber bound (Proposition 8.5)

This file assembles the canonical-compression *fiber bound* from the fixed initial segment
fiber bound (`Erdos768Comp.fixed_prefix_card_le`) and the one-prime compression
lemma, packaging everything (together with the squarefreeness / divisibility /
`ω(Q)` facts and the weighted initial segment bound already proved in
`RequestProject.Compression`) into `Erdos768.canonical_compression_exists`.
-/

open scoped Classical BigOperators
open Finset Filter

namespace Erdos768Comp

open Erdos768

/-! ### Elementary numerical bounds -/

/-
The number of distinct prime factors is at most `log₂`.
-/
theorem omegaCount_le_log2 (m : ℕ) : omegaCount m ≤ Nat.log 2 m := by
  by_cases hm : m = 0;
  · aesop;
  · exact Nat.le_log_of_pow_le ( by decide ) ( by exact le_trans ( by simpa using Finset.prod_le_prod' fun p hp => Nat.Prime.two_le <| Nat.prime_of_mem_primeFactors hp ) <| Nat.le_of_dvd ( Nat.pos_of_ne_zero hm ) <| Nat.prod_primeFactors_dvd m )

/-- `H_t ≥ 3`. -/
theorem three_le_Ht (t : ℕ) : 3 ≤ Ht t := by
  unfold Ht; omega

/-
`H_t` dominates `log(t+2)/(2 log 2)`.
-/
theorem val_le_Ht (t : ℕ) : Real.log (t + 2) / (2 * Real.log 2) ≤ (Ht t : ℝ) := by
  exact le_trans ( Nat.le_ceil _ ) ( by simp +decide [ Ht ] )

/-- `s_r` is monotone in `r`. -/
theorem sr_mono {r r' : ℕ} (h : r ≤ r') : sr r ≤ sr r' := by
  unfold sr; exact Nat.add_le_add_left (Nat.log_mono_right h) 1

/-
`h_r ≤ H_t` for `r ≤ t`.
-/
theorem hr_le_Ht {r t : ℕ} (h : r ≤ t) : hr r ≤ Ht t := by
  by_cases ht : t ≤ 1;
  · interval_cases t <;> interval_cases r <;> norm_num [ hr, sr, Ht ];
  · refine Nat.div_le_of_le_mul ?_;
    unfold sr Ht;
    -- We'll use that $Nat.log 2 t \leq Real.log (t + 2) / Real.log 2$.
    have h_log : (Nat.log 2 t : ℝ) ≤ Real.log (t + 2) / Real.log 2 := by
      rw [ le_div_iff₀ ( Real.log_pos ( by norm_num ) ), ← Real.log_pow ] ; exact Real.log_le_log ( by positivity ) ( by norm_cast; linarith [ Nat.pow_log_le_self 2 ( by linarith : t ≠ 0 ) ] ) ;
    rw [ show ( Real.log ( t + 2 ) / ( 2 * Real.log 2 ) ) = ( Real.log ( t + 2 ) / Real.log 2 ) / 2 by ring ];
    exact Nat.le_of_lt_succ <| by rw [ ← @Nat.cast_lt ℝ ] ; push_cast; linarith [ Nat.le_ceil ( Real.log ( t + 2 ) / Real.log 2 / 2 ), show ( Nat.log 2 r : ℝ ) ≤ Nat.log 2 t from mod_cast Nat.log_mono_right h ] ;

/-
Real bound on `s_r`: `s_r ≤ (3/(2 log 2)) · log(t+2)` for `2 ≤ r ≤ t`.
-/
theorem sr_le_Lt {r t : ℕ} (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    (sr r : ℝ) ≤ (3 / (2 * Real.log 2)) * Real.log (t + 2) := by
  -- Use the bounds on `Nat.log` and `Real.log`.
  have h_log_bound : (Nat.log 2 r : ℝ) ≤ Real.log r / Real.log 2 ∧ Real.log r ≤ Real.log (t + 2) := by
    exact ⟨ by rw [ le_div_iff₀ ( Real.log_pos ( by norm_num ) ) ] ; erw [ ← Real.log_pow ] ; exact Real.log_le_log ( by positivity ) ( mod_cast Nat.pow_log_le_self _ <| by linarith ), Real.log_le_log ( by positivity ) <| by norm_cast; linarith ⟩;
  rw [ div_mul_eq_mul_div, le_div_iff₀ ];
  · rw [ le_div_iff₀ ( Real.log_pos one_lt_two ) ] at h_log_bound;
    unfold sr; norm_num; nlinarith [ show ( Real.log 2 :ℝ ) > 0 by positivity, show ( Real.log 4 :ℝ ) = 2 * Real.log 2 by rw [ ← Real.log_rpow ] <;> norm_num, Real.log_le_log ( by norm_num ) ( show ( t:ℝ ) + 2 ≥ 4 by norm_cast; linarith ) ] ;
  · positivity

/-
`1 + log₂⌊x⌋ ≤ (log(3x))²`, i.e. `≤ exp(2 · log log(3x))`.
-/
theorem one_add_log2_le (x : ℝ) (hx : 3 ≤ x) :
    (1 + Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.exp (2 * Real.log (Real.log (3 * x))) := by
  rw [ two_mul, Real.exp_add, Real.exp_log ( Real.log_pos <| by linarith ) ];
  -- From Fact 2, we have `Nat.log 2 ⌊x⌋₊ ≤ Real.log x / Real.log 2`. So `1 + Nat.log 2 ⌊x⌋₊ ≤ 1 + Real.log x / Real.log 2`.
  have h_bound : 1 + Nat.log 2 ⌊x⌋₊ ≤ 1 + Real.log x / Real.log 2 := by
    gcongr;
    rw [ le_div_iff₀ ( Real.log_pos ( by norm_num ) ), ← Real.log_pow ] ; exact Real.log_le_log ( by positivity ) ( by exact le_trans ( mod_cast Nat.pow_log_le_self _ <| Nat.ne_of_gt <| Nat.floor_pos.mpr <| by linarith ) <| Nat.floor_le <| by positivity ) ;
  -- We'll use that $Real.log (3 * x) ≥ 2$ since $x ≥ 3$.
  have h_log_ge_two : 2 ≤ Real.log (3 * x) := by
    rw [ Real.le_log_iff_exp_le ( by positivity ) ];
    have := Real.exp_one_lt_d9.le ; norm_num1 at * ; rw [ show ( 2 : ℝ ) = 1 + 1 by norm_num, Real.exp_add ] ; nlinarith [ Real.add_one_le_exp 1 ];
  rw [ Real.log_mul ( by positivity ) ( by positivity ) ] at *;
  have := Real.log_two_gt_d9 ; norm_num at * ; nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_le_log ( by positivity ) ( by linarith : ( 3 : ℝ ) ≥ 2 ), mul_div_cancel₀ ( Real.log x ) ( ne_of_gt ( Real.log_pos one_lt_two ) ) ]

/-
`log log(3x) ≥ 0` for `x ≥ 3`.
-/
theorem LL_nonneg (x : ℝ) (hx : 3 ≤ x) : 0 ≤ Real.log (Real.log (3 * x)) := by
  exact Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) )

/-
`log(t+2) ≥ 1` for `t ≥ 2`.
-/
theorem one_le_Lt (t : ℕ) (ht : 2 ≤ t) : 1 ≤ Real.log (t + 2) := by
  exact Real.le_log_iff_exp_le ( by positivity ) |>.2 ( by linarith [ Real.exp_one_lt_d9.le, show ( t : ℝ ) ≥ 2 by norm_cast ] )

/-
The non-`τ(m)` part of the fixed initial segment combinatorial bound is at most
`exp(100·((log(t+2))² + log(t+2)·log log(3x)))`.
-/
theorem comb_G_le (x : ℝ) (hx : 3 ≤ x) (t r m : ℕ) (hr2 : 2 ≤ r) (hrt : r ≤ t)
    (hm : m ≤ ⌊x⌋₊) :
    ((2 : ℝ) ^ (hr r) * ((1 + omegaCount m : ℕ) : ℝ) ^ (sr r) * 2 ^ (hr r * sr r)
        * ((1 + Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ^ (hr r))
      ≤ Real.exp (100 * ((Real.log (t + 2)) ^ 2
          + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
  -- Applying the properties of logarithms and exponentials, we can simplify the inequality.
  have h_simplified : Real.log (2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r)) ≤ 100 * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x))) := by
    -- Applying the properties of logarithms and exponentials, we can simplify the inequality to:
    have h_simplified : (hr r : ℝ) * Real.log 2 + (sr r : ℝ) * Real.log (1 + omegaCount m) + (hr r * sr r : ℝ) * Real.log 2 + (hr r : ℝ) * Real.log (1 + Nat.log 2 ⌊x⌋₊) ≤ 100 * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x))) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        exact Real.log_two_lt_d9.le.trans <| by norm_num;
      have hlogx : Real.log (1 + Nat.log 2 ⌊x⌋₊) ≤ 2 * Real.log (Real.log (3 * x)) := by
        convert Real.log_le_log ?_ ( one_add_log2_le x hx ) using 1;
        · norm_num;
        · positivity
      have hlogm : Real.log (1 + omegaCount m) ≤ 2 * Real.log (Real.log (3 * x)) := by
        refine' le_trans _ hlogx;
        gcongr;
        exact le_trans ( omegaCount_le_log2 m ) ( Nat.log_mono_right hm )
      have hS : (sr r : ℝ) ≤ (3 / (2 * Real.log 2)) * Real.log (t + 2) := by
        convert sr_le_Lt hr2 hrt using 1
      have hHS : (hr r : ℝ) ≤ (sr r : ℝ) := by
        exact_mod_cast Nat.div_le_self _ _
      have hLt : 1 ≤ Real.log (t + 2) := by
        exact one_le_Lt t ( by linarith )
      have hLL : 0 ≤ Real.log (Real.log (3 * x)) := by
        exact Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) );
      -- Let $c = \frac{3}{2 \log 2}$, so $c > 0$.
      set c : ℝ := 3 / (2 * Real.log 2)
      have hc_pos : 0 < c := by
        positivity;
      -- Substitute $c$ into the inequality.
      have h_subst : (hr r : ℝ) * Real.log 2 + (sr r : ℝ) * (2 * Real.log (Real.log (3 * x))) + (hr r * sr r : ℝ) * Real.log 2 + (hr r : ℝ) * (2 * Real.log (Real.log (3 * x))) ≤ (c + c^2) * (Real.log (t + 2))^2 + 4 * c * Real.log (t + 2) * Real.log (Real.log (3 * x)) := by
        nlinarith [ mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ ( hr r : ℝ ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ ( sr r : ℝ ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ c * Real.log ( t + 2 ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ c ^ 2 * Real.log ( t + 2 ) ^ 2 by positivity ) ];
      -- We'll use that $c \approx 2.16$ to bound the terms.
      have hc_approx : c < 2.2 := by
        rw [ div_lt_iff₀ ] <;> have := Real.log_two_gt_d9 <;> norm_num at * <;> linarith;
      nlinarith [ mul_le_mul_of_nonneg_left hc_approx.le ( sq_nonneg ( Real.log ( t + 2 ) ) ), mul_le_mul_of_nonneg_left hc_approx.le ( mul_nonneg ( Real.log_nonneg ( show ( t:ℝ ) + 2 ≥ 1 by linarith ) ) hLL ) ];
    convert h_simplified using 1 ; rw [ Real.log_mul, Real.log_mul, Real.log_mul ] <;> first | positivity | norm_num;
  exact le_trans ( by rw [ Real.exp_log ( by positivity ) ] ; norm_cast ) ( Real.exp_le_exp.mpr h_simplified )

/-! ### The fixed initial segment fiber, exponential form -/

/-
**Fixed initial segment fiber bound, exponential form.**  There is an absolute
constant `C` such that, uniformly for `3 ≤ x`, `2 ≤ r ≤ t`, and every `m`, the
fixed initial segment fiber has size at most
`τ(m)^{H_t} · exp(C·((log(t+2))² + log(t+2)·log log(3x)))`.
-/
theorem fixed_prefix_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t r m : ℕ, 2 ≤ r → r ≤ t →
      ((fixedFiber x t r m).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) *
            Real.exp (C * ((Real.log (t + 2)) ^ 2
              + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
  refine' ⟨ 100, by norm_num, fun x hx t r m hr2 hrt => _ ⟩;
  by_cases h : ( fixedFiber x t r m ).Nonempty;
  · obtain ⟨ n₀, hn₀ ⟩ := h;
    refine' le_trans _ ( mul_le_mul_of_nonneg_left ( comb_G_le x hx t r m hr2 hrt _ ) _ );
    · refine' le_trans _ ( mul_le_mul_of_nonneg_right ( pow_le_pow_right₀ ( mod_cast Nat.one_le_iff_ne_zero.mpr <| _ ) <| hr_le_Ht hrt ) <| by positivity );
      · convert fixed_prefix_card_le x t r m hx hr2 hrt using 1;
        norm_cast ; ring_nf;
      · exact ne_of_gt <| Finset.card_pos.mpr ⟨ 1, Nat.one_mem_divisors.mpr <| by
          intro h; simp_all +decide [ fixedFiber ] ;
          exact absurd ( hn₀.2.2.2.resolve_left ( by exact ne_of_gt ( Nat.pos_of_ne_zero ( by exact ne_of_gt ( Nat.pos_of_ne_zero ( by exact ne_of_gt ( Nat.pos_of_ne_zero ( by exact ne_of_gt ( Nat.pos_of_ne_zero ( by exact fun h => by have := Qr_dvd n₀ r ( by linarith ) ( by linarith ) ( by linarith ) ; aesop ) ) ) ) ) ) ) ) ) ) ( not_lt_of_ge ( Nat.le_of_dvd ( by linarith ) ( Qr_dvd n₀ r ( by linarith ) ( by linarith ) ( by linarith ) ) ) ) ⟩;
    · unfold fixedFiber at hn₀;
      norm_num +zetaDelta at *;
      exact hn₀.2.2.2 ▸ Nat.div_le_self _ _ |> le_trans <| hn₀.1.2;
    · positivity;
  · rw [ Finset.not_nonempty_iff_eq_empty.mp h ] ; norm_num ; positivity

/-! ### The one-prime compression fiber -/

/-
For `ω(n) ≥ 1`, the largest prime factor `pnth n 1` is a genuine prime factor.
-/
theorem pnth1_mem (n : ℕ) (h : 1 ≤ omegaCount n) : pnth n 1 ∈ n.primeFactors := by
  unfold pnth; simp +decide [ omegaCount ] at h ⊢;
  rcases x : n.primeFactors.sort ( fun x1 x2 => x2 ≤ x1 ) with ( _ | ⟨ a, _ | ⟨ b, l ⟩ ⟩ ) <;> simp_all +decide;
  · replace x := congr_arg List.length x ; aesop;
  · replace x := congr_arg List.toFinset x; rw [ Finset.ext_iff ] at x; specialize x a; aesop;
  · replace x := congr_arg List.toFinset x; rw [ Finset.ext_iff ] at x; specialize x a; aesop;

/-- The one-prime fiber: `n ≤ x` in `𝒜` with `ω(n) = t` and `n / P⁺(n) = m`. -/
noncomputable def oneprimeSet (x : ℝ) (t m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / pnth n 1 = m)

/-- **One-prime compression (Lemma 8.6).**  `#(oneprimeSet x t m) ≤ τ(m)·(1+⌊log₂ x⌋)`. -/
theorem oneprime_card_le (x : ℝ) (t m : ℕ) (ht : 2 ≤ t) :
    (oneprimeSet x t m).card ≤ tauCount m * (1 + Nat.log 2 ⌊x⌋₊) := by
  set f : ℕ → ℕ × ℕ := fun n => (Dwit n (pnth n 1), List.idxOf (pnth n 1) ((Dwit n (pnth n 1) - 1).primeFactors.sort (· ≤ ·))) with hf_def;
  have h_mapsTo : ∀ n ∈ oneprimeSet x t m, f n ∈ m.divisors ×ˢ Finset.range (1 + Nat.log 2 ⌊x⌋₊) := by
    intro n hn
    simp [f] at *;
    refine' ⟨ ⟨ _, _ ⟩, _ ⟩;
    · have h_coprime : Nat.Coprime (Dwit n (pnth n 1)) (pnth n 1) := by
        apply Nat.Coprime.symm; exact (by
          have := Dwit_not_dvd n (pnth n 1) (by
          exact Finset.mem_filter.mp hn |>.2.1) (by
          exact Nat.prime_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) )) (by
          exact Nat.dvd_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) )) (by
          exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 ))
          exact Nat.Prime.coprime_iff_not_dvd ( by
            exact Nat.prime_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) ) ) |>.2 this);
      have h_div : Dwit n (pnth n 1) ∣ n := by
        apply (Dwit_spec n (pnth n 1) (by
        exact Finset.mem_filter.mp hn |>.2.1) (by
        exact Nat.prime_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn |>.2.2.1 ] ) )) (by
        exact Nat.dvd_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn |>.2.2.1 ] ) )) (by
        unfold oneprimeSet at hn; aesop;)).left;
      have h_div_m : Dwit n (pnth n 1) ∣ m * pnth n 1 := by
        convert h_div using 1;
        rw [ ← Finset.mem_filter.mp hn |>.2.2.2, Nat.div_mul_cancel ];
        exact Nat.dvd_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn |>.2.2.1 ] ) );
      exact h_coprime.dvd_of_dvd_mul_right h_div_m;
    · intro hm; simp_all +decide [ oneprimeSet ] ;
      have := pnth1_mem n ( by linarith ) ; simp_all +decide ;
      exact hn.2.2.2.elim ( fun h => by aesop ) fun h => by linarith [ Nat.le_of_dvd ( Nat.pos_of_ne_zero this.2.2 ) this.2.1 ] ;
    · refine' lt_of_lt_of_le ( List.idxOf_lt_length_iff.mpr _ ) _;
      · have := Dwit_spec n ( pnth n 1 ) ?_ ?_ ?_ ?_ <;> simp_all +decide [ Nat.dvd_iff_mod_eq_zero ];
        · have := pnth1_mem n ?_ <;> simp_all +decide [ Nat.dvd_iff_mod_eq_zero ];
          · exact ⟨ by rw [ ← Nat.mod_add_div ( Dwit n ( pnth n 1 ) ) ( pnth n 1 ), ‹n % Dwit n ( pnth n 1 ) = 0 ∧ 1 < Dwit n ( pnth n 1 ) ∧ Dwit n ( pnth n 1 ) % pnth n 1 = 1›.2.2 ] ; norm_num [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt this.1.one_lt ], Nat.sub_ne_zero_of_lt <| by linarith ⟩;
          · contrapose! this; interval_cases n <;> simp_all +decide ;
        · exact Finset.mem_filter.mp hn |>.2.1;
        · exact Nat.prime_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn |>.2.2.1 ] ) );
        · exact Nat.mod_eq_zero_of_dvd <| Nat.dvd_of_mem_primeFactors <| pnth1_mem n <| by linarith [ Finset.mem_filter.mp hn |>.2.2.1 ] ;
        · exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 );
      · have h_Dwit_le_floor : Dwit n (pnth n 1) - 1 ≤ ⌊x⌋₊ := by
          have h_Dwit_le_floor : Dwit n (pnth n 1) ≤ n := by
            have h_Dwit_le_n : Dwit n (pnth n 1) ∣ n := by
              apply (Dwit_spec n (pnth n 1) (by
              exact Finset.mem_filter.mp hn |>.2.1) (by
              exact Nat.prime_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) )) (by
              exact Nat.dvd_of_mem_primeFactors ( pnth1_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) )) (by
              exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 ))).left;
            apply Nat.le_of_dvd (Nat.pos_of_ne_zero (by
            exact Nat.ne_of_gt ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 ))) h_Dwit_le_n;
          exact Nat.sub_le_of_le_add <| by linarith [ show n ≤ ⌊x⌋₊ from Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.2 ] ;
        have h_prime_factors_card : (Dwit n (pnth n 1) - 1).primeFactors.card ≤ Nat.log 2 (Dwit n (pnth n 1) - 1) := by
          exact omegaCount_le_log2 _;
        simp +zetaDelta at *;
        exact le_trans h_prime_factors_card ( Nat.le_trans ( Nat.log_mono_right <| Nat.sub_le_sub_right h_Dwit_le_floor 1 ) <| by simp +arith +decide );
  have h_injOn : ∀ n n' : ℕ, n ∈ oneprimeSet x t m → n' ∈ oneprimeSet x t m → f n = f n' → n = n' := by
    intros n n' hn hn' h_eq
    have hp_mem : ∀ k ∈ oneprimeSet x t m, pnth k 1 ∈ k.primeFactors := by
      intro k hk; exact pnth1_mem k (by grind +locals)
    have hp_dvd : ∀ k ∈ oneprimeSet x t m, pnth k 1 ∣ Dwit k (pnth k 1) - 1 := by
      intro k hk
      have hpk := hp_mem k hk
      have hspec := Dwit_spec k (pnth k 1) (Finset.mem_filter.mp hk |>.2.1)
        (Nat.prime_of_mem_primeFactors hpk) (Nat.dvd_of_mem_primeFactors hpk)
        (Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hk |>.1) |>.1))
      exact Nat.dvd_of_mod_eq_zero (by
        rw [← Nat.mod_add_div (Dwit k (pnth k 1)) (pnth k 1), hspec.2.2]
        norm_num [Nat.mod_eq_of_lt (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hpk))])
    have hDpos : ∀ k ∈ oneprimeSet x t m, 1 < Dwit k (pnth k 1) := by
      intro k hk
      have hpk := hp_mem k hk
      exact (Dwit_spec k (pnth k 1) (Finset.mem_filter.mp hk |>.2.1)
        (Nat.prime_of_mem_primeFactors hpk) (Nat.dvd_of_mem_primeFactors hpk)
        (Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hk |>.1) |>.1))).2.1
    have hmemL : ∀ k ∈ oneprimeSet x t m,
        pnth k 1 ∈ (Dwit k (pnth k 1) - 1).primeFactors.sort (· ≤ ·) := by
      intro k hk
      rw [Finset.mem_sort]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (hp_mem k hk),
        hp_dvd k hk, Nat.sub_ne_zero_of_lt (hDpos k hk)⟩
    have hDeq : Dwit n (pnth n 1) = Dwit n' (pnth n' 1) := congrArg Prod.fst h_eq
    have hsnd := congrArg Prod.snd h_eq
    simp only [f] at hsnd
    rw [hDeq] at hsnd
    have hmem := hmemL n hn
    rw [hDeq] at hmem
    have hp_eq : pnth n 1 = pnth n' 1 := (List.idxOf_inj hmem).mp hsnd
    have h_n : n = m * pnth n 1 := by
      rw [← Finset.mem_filter.mp hn |>.2.2.2, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hp_mem n hn))]
    have h_n' : n' = m * pnth n' 1 := by
      rw [← Finset.mem_filter.mp hn' |>.2.2.2, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hp_mem n' hn'))]
    rw [h_n, h_n', hp_eq]
  calc (oneprimeSet x t m).card
      = (Finset.image f (oneprimeSet x t m)).card :=
        (Finset.card_image_of_injOn (fun n hn n' hn' h => h_injOn n n' hn hn' h)).symm
    _ ≤ (m.divisors ×ˢ Finset.range (1 + Nat.log 2 ⌊x⌋₊)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr h_mapsTo)
    _ = tauCount m * (1 + Nat.log 2 ⌊x⌋₊) := by
        rw [Finset.card_product, Finset.card_range]

/-
**One-prime fiber bound, exponential form.**
-/
theorem oneprime_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t m : ℕ, 2 ≤ t →
      ((oneprimeSet x t m).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) *
            Real.exp (C * ((Real.log (t + 2)) ^ 2
              + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
  refine' ⟨ 2, by norm_num, _ ⟩;
  intros x hx t m ht
  by_cases htau : tauCount m = 0;
  · by_cases hm : m = 0 <;> simp_all +decide [ tauCount ];
    rw [ Finset.card_eq_zero.mpr ] <;> norm_num [ oneprimeSet ];
    · positivity;
    · intro n hn₁ hn₂ hn₃ hn₄; exact ⟨ Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors <| pnth1_mem n <| by linarith, Nat.le_of_dvd hn₁ <| Nat.dvd_of_mem_primeFactors <| pnth1_mem n <| by linarith ⟩ ;
  · -- Applying the bounds from `oneprime_card_le` and `one_add_log2_le`.
    have h_bound : (oneprimeSet x t m).card ≤ (tauCount m : ℝ) * Real.exp (2 * Real.log (Real.log (3 * x))) := by
      refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( one_add_log2_le x hx ) <| Nat.cast_nonneg _ );
      exact_mod_cast oneprime_card_le x t m ht;
    refine le_trans h_bound ?_;
    gcongr;
    · exact_mod_cast Nat.le_self_pow ( by linarith [ three_le_Ht t ] ) _;
    · nlinarith only [ show 1 ≤ Real.log ( t + 2 ) from by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith [ show ( t : ℝ ) ≥ 2 by norm_cast ] ), show 0 ≤ Real.log ( Real.log ( 3 * x ) ) from Real.log_nonneg <| by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( x : ℝ ) ≥ 3 by norm_cast ] ]

/-! ### The canonical fiber bound -/

/-
**Canonical compression fiber (Proposition 8.5).**
-/
theorem canonical_fiber_bound :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ,
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qcanon n = m)).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) *
            Real.exp (Cfib * ((Real.log (t + 2)) ^ 2
              + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
  obtain ⟨C₁, hC₁pos, hfix⟩ := fixed_prefix_exp
  obtain ⟨C₂, hC₂pos, hone⟩ := oneprime_exp
  set Cfib := max C₁ C₂ + 1
  have hCfibpos : 0 < Cfib := by
    positivity
  use Cfib;
  refine' ⟨ hCfibpos, fun x hx t ht m => _ ⟩;
  -- Let `F := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qcanon n = m)` (this is the goal's set).
  set F := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qcanon n = m);
  -- Let `Fr := F.filter (fun n => rhoIdx n = r)`.
  have hFfib : ∀ r ∈ Finset.Icc 1 t, ((F.filter (fun n => rhoIdx n = r)).card : ℝ) ≤ (tauCount m : ℝ) ^ (Ht t) * Real.exp (max C₁ C₂ * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
    intro r hr; by_cases hr1 : r = 1 <;> simp_all +decide ;
    · refine' le_trans _ ( le_trans ( hone x hx t m ht ) _ );
      · refine' mod_cast Finset.card_le_card _;
        simp +contextual [ Finset.subset_iff, oneprimeSet ];
        simp +zetaDelta at *;
        unfold Qcanon; aesop;
      · gcongr;
        · exact add_nonneg ( sq_nonneg _ ) ( mul_nonneg ( Real.log_nonneg ( by linarith ) ) ( Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) ) ) );
        · exact le_max_right _ _;
    · refine' le_trans _ ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right ( le_max_left _ _ ) <| add_nonneg ( sq_nonneg _ ) <| mul_nonneg ( Real.log_nonneg <| by norm_cast; linarith ) <| Real.log_nonneg <| _ ) <| by positivity );
      · refine' le_trans _ ( hfix x hx t r m ( Nat.lt_of_le_of_ne hr.1 ( Ne.symm hr1 ) ) hr.2 );
        refine' mod_cast Finset.card_le_card _;
        simp +contextual [ Finset.subset_iff, fixedFiber ];
        simp +zetaDelta at *;
        unfold Qcanon; aesop;
      · exact Real.le_log_iff_exp_le ( by positivity ) |>.2 ( by exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) );
  -- By summing over all `r` in `Finset.Icc 1 t`, we get the desired inequality.
  have hFfib_sum : ((F).card : ℝ) ≤ (t : ℝ) * (tauCount m : ℝ) ^ (Ht t) * Real.exp (max C₁ C₂ * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
    have hFfib_sum : ((F).card : ℝ) = ∑ r ∈ Finset.Icc 1 t, ((F.filter (fun n => rhoIdx n = r)).card : ℝ) := by
      rw_mod_cast [ ← Finset.card_biUnion ];
      · congr with n ; simp +decide;
        intro hn; have := rhoIdx_mem n ( by linarith [ Finset.mem_filter.mp hn ] ) ; aesop;
      · exact fun a ha b hb hab => Finset.disjoint_left.mpr fun x hx₁ hx₂ => hab <| by aesop;
    exact hFfib_sum.symm ▸ le_trans ( Finset.sum_le_sum hFfib ) ( by norm_num; linarith );
  -- Since $t \leq \exp(\log(t+2))$, we can bound the right-hand side.
  have h_bound : (t : ℝ) * Real.exp (max C₁ C₂ * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))) ≤ Real.exp ((max C₁ C₂ + 1) * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))) := by
    rw [ ← Real.log_le_log_iff ( by positivity ) ( by positivity ), Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp, Real.log_exp ];
    nlinarith only [ show Real.log t ≤ Real.log ( t + 2 ) by exact Real.log_le_log ( by positivity ) ( by linarith ), show Real.log ( t + 2 ) ≥ 1 by exact Real.le_log_iff_exp_le ( by positivity ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( t : ℝ ) ≥ 2 by norm_cast ], show 0 ≤ Real.log ( Real.log ( 3 * x ) ) by exact Real.log_nonneg <| by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith, show 0 ≤ max C₁ C₂ by positivity ];
  exact hFfib_sum.trans ( by convert mul_le_mul_of_nonneg_left h_bound ( by positivity : 0 ≤ ( tauCount m : ℝ ) ^ Ht t ) using 1 ; ring )

/-
`ω(Q(n)) ≤ H_{ω(n)}` for `n ∈ 𝒜` with `ω(n) ≥ 2`.
-/
theorem omega_Qcanon_le (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    omegaCount (Qcanon n) ≤ Ht (omegaCount n) := by
  by_cases h : rhoIdx n = 1;
  · -- Since `rhoIdx n = 1`, we have `Qcanon n = pnth n 1`.
    have hQcanon : Qcanon n = pnth n 1 := by
      unfold Qcanon; aesop;
    -- Since `pnth n 1` is a prime factor of `n`, we have `omegaCount (pnth n 1) ≤ 1`.
    have homegaCount_pnth : omegaCount (pnth n 1) ≤ 1 := by
      unfold pnth omegaCount;
      rcases x : n.primeFactors.sort ( fun x1 x2 => x1 ≥ x2 ) with ( _ | ⟨ a, _ | ⟨ b, l ⟩ ⟩ ) <;> simp_all +decide;
      · replace x := congr_arg List.length x; simp_all +decide ;
      · replace x := congr_arg List.toFinset x; rw [ Finset.ext_iff ] at x; specialize x a; aesop;
    exact hQcanon ▸ homegaCount_pnth.trans ( by linarith [ three_le_Ht ( omegaCount n ) ] );
  · rw [ show Qcanon n = Qr n ( rhoIdx n ) from ?_ ];
    · rw [ Qr_omega ];
      · exact hr_le_Ht ( rhoIdx_mem n ( by linarith ) |> Finset.mem_Icc.mp |> And.right );
      · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
      · exact Finset.mem_Icc.mp ( rhoIdx_mem n ( by linarith ) ) |>.2;
    · exact if_neg h

end Erdos768Comp
open scoped Classical BigOperators
open Finset Filter

namespace Erdos768

/-- **Propositions 8.5 & 9.2 (canonical compression and reconstruction).**  There
is a deterministic squarefree divisor map `Q : ℕ → ℕ` and an absolute constant
`C_fib` such that, for every `n ∈ 𝒜` with `ω(n) ≥ 2`:

* `Q(n)` is squarefree, divides `n`, and `ω(Q(n)) ≤ H_{ω(n)}`;
* (fiber bound) the number of `n ≤ x` in `𝒜` with `ω(n) = t` and `n/Q(n) = m`
  is at most `τ(m)^{H_t} · exp(C_fib((log(t+2))² + log(t+2)·log log(3x)))`;
* (weighted initial segment) for every `η > 0` there is `T_η` such that for all
  `n ∈ 𝒜` with `ω(n) = t ≥ T_η`,
  `log Q(n) ≥ (1-η)/(2 log 2) · log(rad n) · log t / t`. -/
theorem canonical_compression_exists :
    ∃ (Cfib : ℝ) (Q : ℕ → ℕ), 0 < Cfib ∧
      (∀ n, Squarefree (Q n)) ∧
      (∀ n, n ∈ Acal → 2 ≤ omegaCount n → Q n ∣ n) ∧
      (∀ n, n ∈ Acal → 2 ≤ omegaCount n → omegaCount (Q n) ≤ Ht (omegaCount n)) ∧
      (∀ x : ℝ, 3 ≤ x → ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ,
        (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Q n = m)).card : ℝ)
          ≤ (tauCount m : ℝ) ^ (Ht t) *
              Real.exp (Cfib * ((Real.log (t + 2)) ^ 2
                + Real.log (t + 2) * Real.log (Real.log (3 * x))))) ∧
      (∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ n, n ∈ Acal → T ≤ omegaCount n →
        (1 - η) / (2 * Real.log 2)
            * Real.log (rad n) * Real.log (omegaCount n) / (omegaCount n)
          ≤ Real.log (Q n)) := by
  obtain ⟨Cfib, hCfib, hfiber⟩ := Erdos768Comp.canonical_fiber_bound
  exact ⟨Cfib, Erdos768Comp.Qcanon, hCfib, Erdos768Comp.Qcanon_squarefree,
    fun n hn h2 => Erdos768Comp.Qcanon_dvd n hn h2,
    fun n _ h2 => Erdos768Comp.omega_Qcanon_le n h2,
    hfiber, Erdos768Comp.weighted_prefix⟩


end Erdos768

-- Divisor moment estimates adapted from RequestProject/Elementary.lean.
section

namespace Erdos768

/-
**Lemma 2.1 (a uniform divisor-sum bound).**  For all real `X ≥ 1` and
integers `k ≥ 1`, `∑_{n ≤ X} d_k(n) ≤ X (1 + log X)^{k-1}`.
-/
set_option maxHeartbeats 4000000 in
theorem dk_sum_le (X : ℝ) (hX : 1 ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (dk k n : ℝ) ≤ X * (1 + Real.log X) ^ (k - 1) := by
  -- For `n ≥ 1`, the set counted by `dk k n` is in bijection with `{ f : Fin k → ℕ | (∀ i, 1 ≤ f i) ∧ ∏ i, f i = n }`, because `∏ f = n ≥ 1` forces each `f i ∣ n` and `f i ≥ 1`, so `f i ∈ n.divisors` is automatic. Hence
  have h_bij : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, dk k n = Finset.card (Finset.filter (fun f : Fin k → ℕ => ∏ i, f i = n) (Finset.Icc (fun _ => 1) (fun _ => ⌊X⌋₊))) := by
    intro n hn;
    refine' Finset.card_bij ( fun f hf => fun i => f i ) _ _ _ <;> simp_all +decide [ Finset.mem_filter, Finset.mem_Icc ];
    · exact fun a ha₁ ha₂ => ⟨ fun i => Nat.pos_of_dvd_of_pos ( ha₁ i |>.1 ) hn.1, fun i => Nat.le_trans ( Nat.le_of_dvd hn.1 ( ha₁ i |>.1 ) ) hn.2 ⟩;
    · exact fun b hb₁ hb₂ hb₃ a => ⟨ hb₃ ▸ Finset.dvd_prod_of_mem _ ( Finset.mem_univ _ ), by linarith ⟩;
  -- Thus, we can rewrite the sum as
  have h_sum : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dk k n = Finset.card (Finset.filter (fun f : Fin k → ℕ => 1 ≤ ∏ i, f i ∧ ∏ i, f i ≤ ⌊X⌋₊) (Finset.Icc (fun _ => 1) (fun _ => ⌊X⌋₊))) := by
    rw [ Finset.sum_congr rfl h_bij, Finset.card_filter ];
    simp +decide only [card_filter];
    rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; aesop;
  -- We bound the count of positive `k`-tuples with product `≤ N` by `∑_{n_1,…,n_{k-1} ≤ N} ⌊N/(n_1⋯n_{k-1})⌋`.
  have h_bound : Finset.card (Finset.filter (fun f : Fin k → ℕ => 1 ≤ ∏ i, f i ∧ ∏ i, f i ≤ ⌊X⌋₊) (Finset.Icc (fun _ => 1) (fun _ => ⌊X⌋₊))) ≤ ∑ f ∈ Finset.Icc (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), ⌊X / (∏ i, f i)⌋₊ := by
    rcases k with ( _ | k ) <;> simp_all +decide [ Fin.prod_univ_succ ];
    refine' le_trans ( Finset.card_le_card _ ) _;
    exact Finset.biUnion ( Finset.Icc ( fun _ => 1 ) fun _ => ⌊X⌋₊ ) fun f => Finset.image ( fun g => Fin.cons g f ) ( Finset.Icc 1 ⌊X / ∏ i, ( f i : ℝ ) ⌋₊ );
    · intro f hf; simp_all +decide ;
      refine' ⟨ Fin.tail f, _, f 0, _, _ ⟩ <;> simp_all +decide [ Fin.forall_fin_succ, Pi.le_def ];
      · exact ⟨ fun i => hf.1.1.2 i, fun i => hf.1.2.2 i ⟩;
      · rw [ Nat.le_floor_iff ( by positivity ), le_div_iff₀ ] <;> norm_cast;
        · exact le_trans ( mod_cast hf.2.2 ) ( Nat.floor_le ( by positivity ) );
        · exact Finset.prod_pos fun i _ => hf.1.1.2 i;
    · refine' le_trans ( Finset.card_biUnion_le ) _;
      exact Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans ( by simp );
  -- We bound the sum $\sum_{f : Fin (k - 1) → ℕ} \frac{1}{\prod_{i} f_i}$ by \((1 + \log X)^{k - 1}$.
  have h_sum_bound : ∑ f ∈ Finset.Icc (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), (1 / (∏ i, f i) : ℝ) ≤ (1 + Real.log ⌊X⌋₊) ^ (k - 1) := by
    -- We bound the sum $\sum_{f : Fin (k - 1) → ℕ} \frac{1}{\prod_{i} f_i}$ by \((1 + \log X)^{k - 1}$ using the inequality $\sum_{i=1}^{N} \frac{1}{i} \leq 1 + \log N$.
    have h_sum_bound : ∀ N : ℕ, 1 ≤ N → ∑ f ∈ Finset.Icc (fun _ : Fin (k - 1) => 1) (fun _ => N), (1 / (∏ i, f i) : ℝ) ≤ (∑ i ∈ Finset.Icc 1 N, (1 / (i : ℝ))) ^ (k - 1) := by
      intro N hN
      have h_sum_bound : ∑ f ∈ Finset.Icc (fun _ : Fin (k - 1) => 1) (fun _ => N), (1 / (∏ i, f i) : ℝ) = ∏ i : Fin (k - 1), (∑ j ∈ Finset.Icc 1 N, (1 / (j : ℝ))) := by
        erw [ Finset.prod_sum ];
        refine' Finset.sum_bij ( fun f hf => fun i _ => f i ) _ _ _ _ <;> simp +decide;
        · exact fun a ha₁ ha₂ i => ⟨ ha₁ i, ha₂ i ⟩;
        · simp +contextual [ funext_iff ];
        · exact fun b hb => ⟨ fun i => b i ( Finset.mem_univ i ), ⟨ fun i => hb i |>.1, fun i => hb i |>.2 ⟩, rfl ⟩;
      aesop;
    -- We bound the sum $\sum_{i=1}^{N} \frac{1}{i}$ by $1 + \log N$.
    have h_harmonic_bound : ∀ N : ℕ, 1 ≤ N → ∑ i ∈ Finset.Icc 1 N, (1 / (i : ℝ)) ≤ 1 + Real.log N := by
      intro N hN; induction' hN with N hN ih <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
      rw [ show ( N : ℝ ) + 1 = N * ( 1 + ( N : ℝ ) ⁻¹ ) by nlinarith only [ mul_inv_cancel₀ ( by positivity : ( N : ℝ ) ≠ 0 ) ], Real.log_mul ( by positivity ) ( by positivity ) ];
      nlinarith [ inv_pos.mpr ( by positivity : 0 < ( N : ℝ ) * ( 1 + ( N : ℝ ) ⁻¹ ) ), mul_inv_cancel₀ ( by positivity : ( N : ℝ ) * ( 1 + ( N : ℝ ) ⁻¹ ) ≠ 0 ), Real.log_inv ( 1 + ( N : ℝ ) ⁻¹ ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by positivity : 0 < ( 1 + ( N : ℝ ) ⁻¹ ) ) ), mul_inv_cancel₀ ( by positivity : ( N : ℝ ) ≠ 0 ), mul_inv_cancel₀ ( by positivity : ( 1 + ( N : ℝ ) ⁻¹ ) ≠ 0 ) ];
    exact le_trans ( h_sum_bound _ <| Nat.floor_pos.mpr hX ) ( pow_le_pow_left₀ ( Finset.sum_nonneg fun _ _ => by positivity ) ( h_harmonic_bound _ <| Nat.floor_pos.mpr hX ) _ );
  -- We combine the bounds to conclude the proof.
  have h_final_bound : ∑ f ∈ Finset.Icc (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), ⌊X / (∏ i, f i)⌋₊ ≤ X * (1 + Real.log ⌊X⌋₊) ^ (k - 1) := by
    refine' le_trans _ ( mul_le_mul_of_nonneg_left h_sum_bound <| by positivity );
    norm_num [ Finset.mul_sum _ _ _ ];
    exact Finset.sum_le_sum fun _ _ => Nat.floor_le <| div_nonneg ( by positivity ) <| Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _;
  refine le_trans ?_ ( h_final_bound.trans ?_ );
  · norm_cast ; aesop;
  · gcongr;
    · exact Nat.cast_pos.mpr ( Nat.floor_pos.mpr hX );
    · exact Nat.floor_le <| by positivity;

/-
Value of the ordered `K`-fold divisor function at a prime power:
`d_K(p^ν) = C(ν+K-1, ν)` (weak compositions of `ν` into `K` parts).
-/
set_option maxHeartbeats 4000000 in
theorem dk_prime_pow (K p ν : ℕ) (hp : p.Prime) :
    dk K (p ^ ν) = Nat.choose (ν + K - 1) ν := by
  -- The set of functions `f : Fin K → ℕ` with `∏ i, f i = p^ν` is in bijection with the set of `K`-tuples of non-negative integers that sum to `ν`.
  have h_bij : ((Fintype.piFinset (fun _ : Fin K => (p ^ ν).divisors)).filter (fun f => ∏ i, f i = p ^ ν)).card = ((Finset.Iic (fun _ : Fin K => ν)).filter (fun e => ∑ i, e i = ν)).card := by
    refine' Finset.card_bij ( fun f hf => fun i => Nat.factorization ( f i ) p ) _ _ _;
    · simp +zetaDelta at *;
      intro a ha hprod; refine' ⟨ fun i => _, _ ⟩;
      · obtain ⟨w, hw, h⟩ := (Nat.dvd_prime_pow hp).mp (ha i).1
        change (a i).factorization p ≤ ν
        rwa [h, Nat.factorization_pow_self hp]
      · change ∑ i, (a i).factorization p = ν
        rw [← Nat.factorization_prod_apply, hprod, Nat.factorization_pow_self hp]
        exact fun i _ => ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne_zero) (ha i).1
    · intro a₁ ha₁ a₂ ha₂ h; ext i; simp_all +decide [ funext_iff ] ;
      simp_all +decide [ Nat.mem_divisors, Nat.dvd_prime_pow hp ];
      obtain ⟨ ⟨ k₁, hk₁, hk₁' ⟩, hk₁'' ⟩ := ha₁.1 i; obtain ⟨ ⟨ k₂, hk₂, hk₂' ⟩, hk₂'' ⟩ := ha₂.1 i; specialize h i; simp_all +decide [ Nat.factorization_pow, hp.ne_zero ] ;
    · intro b hb; use fun i => p ^ b i; simp_all +decide [ Nat.factorization_pow, Finset.prod_pow_eq_pow_sum ] ;
      exact fun i => ⟨ pow_dvd_pow _ ( hb.1 i ), fun h => absurd h hp.ne_zero ⟩;
  -- The number of `K`-tuples of non-negative integers that sum to `ν` is given by the stars and bars theorem.
  have h_stars_and_bars : ∀ K ν : ℕ, ((Finset.Iic (fun _ : Fin K => ν)).filter (fun e => ∑ i, e i = ν)).card = Nat.choose (ν + K - 1) ν := by
    intro K ν; induction' K with K ih generalizing ν <;> simp_all +decide [ Fin.sum_univ_succ ] ;
    · cases ν <;> simp +decide;
    · -- We can split the sum into two parts: one over the first coordinate and one over the rest.
      have h_split : Finset.filter (fun e : Fin (K + 1) → ℕ => e 0 + ∑ i : Fin K, e (Fin.succ i) = ν) (Finset.Iic (fun _ => ν)) = Finset.biUnion (Finset.range (ν + 1)) (fun i => Finset.image (fun e : Fin K → ℕ => Fin.cons i e) (Finset.filter (fun e : Fin K → ℕ => ∑ i, e i = ν - i) (Finset.Iic (fun _ => ν - i)))) := by
        ext e; simp [Finset.mem_biUnion, Finset.mem_image];
        constructor <;> intro h;
        · use e 0, h.1 0, fun i => e i.succ;
          exact ⟨ ⟨ fun i => Nat.le_sub_of_add_le <| by linarith [ h.1 i.succ, Finset.single_le_sum ( fun a _ => Nat.zero_le ( e ( Fin.succ a ) ) ) ( Finset.mem_univ i ) ], eq_tsub_of_add_eq <| by linarith ⟩, by ext i; cases i using Fin.inductionOn <;> rfl ⟩;
        · rcases h with ⟨ a, ha, b, hb, rfl ⟩ ; simp_all +decide;
          exact fun i => by cases i using Fin.inductionOn <;> [ exact ha; exact le_trans ( hb.1 _ ) ( Nat.sub_le _ _ ) ] ;
      rw [ h_split, Finset.card_biUnion ];
      · rw [ Finset.sum_congr rfl fun i hi => Finset.card_image_of_injective _ <| fun x y hxy => by simpa [ Fin.ext_iff ] using hxy ] ; simp_all +decide [ add_comm ];
        exact Nat.recOn ν ( by norm_num ) fun n ih => by simp_all +decide [ Nat.choose, add_comm, add_left_comm, Finset.sum_range_succ' ] ;
      · intro i hi j hj hij; simp_all +decide [ Finset.disjoint_left ] ;
        intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; contrapose! hij; aesop;
  exact h_bij.trans ( h_stars_and_bars K ν )

/-
The ordered `K`-fold divisor function is multiplicative on coprime arguments.
-/
set_option maxHeartbeats 4000000 in
theorem dk_coprime_mul (K a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Nat.Coprime a b) :
    dk K (a * b) = dk K a * dk K b := by
  unfold dk;
  rw [ ← Finset.card_product ];
  refine' Finset.card_bij ( fun f hf => ( fun i => f i |> fun x => x.gcd a, fun i => f i |> fun x => x.gcd b ) ) _ _ _;
  · simp +zetaDelta at *;
    intro f hf hf'; have := hf; simp_all +decide ;
    -- By definition of gcd, we know that $\prod_{i} \gcd(f_i, a) = a$ and $\prod_{i} \gcd(f_i, b) = b$.
    have h_gcd_prod : (∏ i, Nat.gcd (f i) a) * (∏ i, Nat.gcd (f i) b) = a * b := by
      have h_gcd_prod : ∀ i, Nat.gcd (f i) a * Nat.gcd (f i) b = f i := by
        intro i; rw [ ← Nat.Coprime.gcd_mul ] ;
        · exact Nat.gcd_eq_left ( this i |>.1 );
        · assumption;
      rw [ ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun _ _ => h_gcd_prod _, hf' ];
    have h_gcd_prod_a : (∏ i, Nat.gcd (f i) a) ∣ a := by
      have h_gcd_prod_a : (∏ i, Nat.gcd (f i) a) ∣ a * b ∧ Nat.Coprime (∏ i, Nat.gcd (f i) a) b := by
        exact ⟨ h_gcd_prod ▸ dvd_mul_right _ _, Nat.Coprime.prod_left fun i _ => Nat.Coprime.coprime_dvd_left ( Nat.gcd_dvd_right _ _ ) h ⟩;
      exact h_gcd_prod_a.2.dvd_of_dvd_mul_right h_gcd_prod_a.1
    have h_gcd_prod_b : (∏ i, Nat.gcd (f i) b) ∣ b := by
      refine' Nat.Coprime.dvd_of_dvd_mul_left _ _;
      exact a;
      · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.coprime_dvd_left ( Nat.gcd_dvd_right _ _ ) ( h.symm );
      · exact h_gcd_prod ▸ dvd_mul_left _ _;
    exact ⟨ ⟨ fun i => ⟨ Nat.gcd_dvd_right _ _, hf i |>.1 ⟩, Nat.dvd_antisymm h_gcd_prod_a ( Nat.dvd_of_mul_dvd_mul_right ( by positivity ) <| h_gcd_prod ▸ Nat.mul_dvd_mul_left _ h_gcd_prod_b ) ⟩, ⟨ fun i => ⟨ Nat.gcd_dvd_right _ _, hf i |>.2 ⟩, Nat.dvd_antisymm h_gcd_prod_b ( Nat.dvd_of_mul_dvd_mul_left ( by positivity ) <| h_gcd_prod ▸ Nat.mul_dvd_mul_right h_gcd_prod_a _ ) ⟩ ⟩;
  · simp +contextual [ funext_iff ];
    intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ ha₅ ha₆ x; have := ha₁ x; have := ha₃ x; simp_all +decide ;
    have h_eq : a₁ x = Nat.gcd (a₁ x) a * Nat.gcd (a₁ x) b ∧ a₂ x = Nat.gcd (a₂ x) a * Nat.gcd (a₂ x) b := by
      have h_eq : ∀ {n : ℕ}, n ∣ a * b → n = Nat.gcd n a * Nat.gcd n b := by
        intros n hn; rw [ ← Nat.Coprime.gcd_mul ] ;
        · rw [ Nat.gcd_eq_left hn ];
        · assumption;
      exact ⟨ h_eq ( ha₁ x ), h_eq ( ha₃ x ) ⟩;
    grind;
  · simp +zetaDelta at *;
    intro a_1 b_1 ha_1 ha_2 hb_1 hb_2; use fun i => a_1 i * b_1 i; simp_all +decide ;
    refine' ⟨ ⟨ fun i => ⟨ mul_dvd_mul ( ha_1 i |>.1 ) ( hb_1 i |>.1 ), ha_1 i |>.2, hb_1 i |>.2 ⟩, _ ⟩, _, _ ⟩;
    · rw [ Finset.prod_mul_distrib, ha_2, hb_2 ];
    · ext i; simp +decide [ Nat.gcd_comm ] ;
      refine' Nat.dvd_antisymm _ _;
      · refine' Nat.Coprime.dvd_of_dvd_mul_right _ ( Nat.gcd_dvd_right _ _ );
        exact Nat.Coprime.coprime_dvd_left ( Nat.gcd_dvd_left _ _ ) ( h.coprime_dvd_right ( hb_1 i |>.1 ) );
      · exact Nat.dvd_gcd ( ha_1 i |>.1 ) ( dvd_mul_right _ _ );
    · ext i; simp +decide [ Nat.gcd_comm ] ;
      refine' Nat.dvd_antisymm _ _;
      · refine' Nat.Coprime.dvd_of_dvd_mul_left _ ( Nat.gcd_dvd_right _ _ );
        exact Nat.Coprime.coprime_dvd_left ( Nat.gcd_dvd_left _ _ ) ( h.symm.coprime_dvd_right ( ha_1 i |>.1 ) );
      · exact Nat.dvd_gcd ( hb_1 i |>.1 ) ( dvd_mul_left _ _ )

/-
The elementary combinatorial injection `(ν+1)^H ≤ C(ν + 2^H - 1, ν)`.
-/
set_option maxHeartbeats 4000000 in
theorem pow_le_choose (H ν : ℕ) :
    (ν + 1) ^ H ≤ Nat.choose (ν + 2 ^ H - 1) ν := by
  induction' H with H ih;
  · norm_num;
  · rw [ Nat.pow_succ' ];
    rw [ pow_succ' ];
    refine' le_trans ( Nat.mul_le_mul_left _ ih ) _;
    refine' Nat.le_induction _ _ _ ( show 2 ^ H ≥ 1 from Nat.one_le_pow _ _ ( by decide ) );
    · simp +arith +decide;
    · intro n hn ih; rw [ show ν + 2 * ( n + 1 ) - 1 = ( ν + 2 * n - 1 ) + 2 by omega, show ν + ( n + 1 ) - 1 = ( ν + n - 1 ) + 1 by omega ] ;
      rcases ν with ( _ | ν ) <;> simp_all +decide [ Nat.choose_succ_succ, add_mul ];
      have := Nat.add_one_mul_choose_eq ( ν + n ) ν; have := Nat.add_one_mul_choose_eq ( ν + 2 * n ) ν; simp_all +decide [ Nat.choose_succ_succ, add_mul ];
      nlinarith [ Nat.choose_pos ( by linarith : ν ≤ ν + n ), Nat.choose_pos ( by linarith : ν ≤ ν + 2 * n ), Nat.choose_le_succ ( ν + 2 * n ) ν ]

/-
Monotone growth of the multichoose ratio: for `1 ≤ J ≤ K` and `ν ≥ 1`,
`K/J ≤ C(ν+K-1, ν) / C(ν+J-1, ν)`.
-/
set_option maxHeartbeats 4000000 in
theorem choose_ratio_ge (J K ν : ℕ) (hJ : 1 ≤ J) (hJK : J ≤ K) (hν : 1 ≤ ν) :
    (K : ℝ) / J ≤ (Nat.choose (ν + K - 1) ν : ℝ) / (Nat.choose (ν + J - 1) ν : ℝ) := by
  have h_prod : (K : ℝ) / J ≤ ∏ j ∈ Finset.range ν, (K + j : ℝ) / (J + j) := by
    induction hν <;> simp_all +decide [ Finset.prod_range_succ ];
    rw [ mul_div_mul_comm ];
    exact le_trans ‹_› ( le_mul_of_one_le_right ( by positivity ) ( by rw [ le_div_iff₀ ] <;> norm_cast <;> linarith ) );
  convert h_prod using 1;
  have h_binom : ∀ m : ℕ, (Nat.choose (ν + m - 1) ν : ℝ) = (∏ j ∈ Finset.range ν, (m + j : ℝ)) / Nat.factorial ν := by
    intro m; rw [ eq_div_iff ( by positivity ) ] ; norm_cast;
    rw [ mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose ];
    rw [ Nat.descFactorial_eq_prod_range ];
    rw [ ← Finset.prod_range_reflect ];
    exact Finset.prod_congr rfl fun x hx => by cases ν <;> norm_num at * ; omega;
  rw [ h_binom K, h_binom J, Finset.prod_div_distrib, div_div_div_cancel_right₀ ( by positivity ) ]

/-
**Lemma 2.2 (growing divisor moments).**  Let `H ≥ 0`, `J = 2^H`, `z ≥ 1`
and `K = ⌈zJ⌉`.  Then for every positive integer `n`,
`z^{ω(n)} τ(n)^H ≤ d_K(n)`.
-/
set_option maxHeartbeats 4000000 in
theorem local_moment (H : ℕ) (z : ℝ) (hz : 1 ≤ z) (n : ℕ) (hn : 1 ≤ n) :
    z ^ (omegaCount n) * (tauCount n : ℝ) ^ H ≤ (dk ⌈z * (2 : ℝ) ^ H⌉₊ n : ℝ) := by
  -- By multiplicative property of dk, we have dk K n = ∏_{p ∈ n.primeFactors} dk K (p^{ν_p}).
  have h_mul : (dk ⌈z * 2 ^ H⌉₊ n : ℝ) = (∏ p ∈ n.primeFactors, (dk ⌈z * 2 ^ H⌉₊ (p ^ (Nat.factorization n p)) : ℝ)) := by
    have h_mul : ∀ {S : Finset ℕ} {f : ℕ → ℕ}, (∀ p ∈ S, Nat.Prime p) → (dk ⌈z * 2 ^ H⌉₊ (∏ p ∈ S, p ^ f p)) = (∏ p ∈ S, (dk ⌈z * 2 ^ H⌉₊ (p ^ f p) : ℕ)) := by
      intros S f hf; induction S using Finset.induction <;> simp_all +decide ;
      · convert dk_prime_pow ⌈z * 2 ^ H⌉₊ 2 0 Nat.prime_two using 1 ; norm_num;
      · rw [ ← ‹dk ⌈z * 2 ^ H⌉₊ ( ∏ p ∈ _, p ^ f p ) = ∏ p ∈ _, dk ⌈z * 2 ^ H⌉₊ ( p ^ f p ) ›, dk_coprime_mul ];
        · exact Nat.one_le_pow _ _ hf.1.pos;
        · exact Finset.prod_pos fun p hp => pow_pos ( Nat.Prime.pos ( hf.2 p hp ) ) _;
        · exact Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ <| hf.1.coprime_iff_not_dvd.mpr fun h => ‹¬_› <| by have := Nat.prime_dvd_prime_iff_eq hf.1 ( hf.2 p hp ) ; aesop;
    convert congr_arg ( ( ↑ ) : ℕ → ℝ ) ( @h_mul n.primeFactors ( fun p => n.factorization p ) fun p hp => Nat.prime_of_mem_primeFactors hp ) using 1;
    · exact congr_arg _ ( congr_arg _ ( Nat.prod_primeFactors_pow_factorization (by omega) ) );
    · norm_cast;
  -- By definition of `tauCount` and `omegaCount`, we have `tauCount n = ∏_{p ∈ n.primeFactors} (ν_p + 1)` and `omegaCount n = n.primeFactors.card`.
  have h_tau_omega : (tauCount n : ℝ) = (∏ p ∈ n.primeFactors, (Nat.factorization n p + 1 : ℝ)) ∧ (omegaCount n : ℝ) = n.primeFactors.card := by
    norm_cast;
    exact ⟨ by simpa using Nat.card_divisors ( by positivity ) |> Eq.trans <| by aesop, rfl ⟩;
  -- Apply the per-prime inequality to each term in the product.
  have h_per_prime : ∀ p ∈ n.primeFactors, z * (Nat.factorization n p + 1 : ℝ) ^ H ≤ (Nat.choose (Nat.factorization n p + ⌈z * 2 ^ H⌉₊ - 1) (Nat.factorization n p) : ℝ) := by
    intro p hp
    have h_per_prime_ineq : z * (Nat.factorization n p + 1 : ℝ) ^ H ≤ (Nat.choose (Nat.factorization n p + ⌈z * 2 ^ H⌉₊ - 1) (Nat.factorization n p) : ℝ) := by
      have h_choose_ratio : (⌈z * 2 ^ H⌉₊ : ℝ) / (2 ^ H : ℝ) ≤ (Nat.choose (Nat.factorization n p + ⌈z * 2 ^ H⌉₊ - 1) (Nat.factorization n p) : ℝ) / (Nat.choose (Nat.factorization n p + 2 ^ H - 1) (Nat.factorization n p) : ℝ) := by
        convert choose_ratio_ge ( 2 ^ H ) ⌈z * 2 ^ H⌉₊ ( Nat.factorization n p ) _ _ _ using 1 <;> norm_num;
        · grind +splitImp;
        · exact Nat.le_of_lt_succ <| by rw [ ← @Nat.cast_lt ℝ ] ; push_cast; nlinarith [ Nat.le_ceil ( z * 2 ^ H ), show ( 2 : ℝ ) ^ H > 0 by positivity ] ;
        · exact Nat.pos_of_ne_zero ( Finsupp.mem_support_iff.mp hp )
      have h_choose_ratio : (Nat.choose (Nat.factorization n p + 2 ^ H - 1) (Nat.factorization n p) : ℝ) ≥ (Nat.factorization n p + 1 : ℝ) ^ H := by
        exact_mod_cast pow_le_choose H ( Nat.factorization n p );
      rw [ div_le_div_iff₀ ] at * <;> try positivity;
      · nlinarith [ Nat.le_ceil ( z * 2 ^ H ), show ( 0 : ℝ ) < 2 ^ H by positivity, show ( 0 : ℝ ) < ( n.factorization p + 1 ) ^ H by positivity ];
      · exact lt_of_lt_of_le ( by positivity ) h_choose_ratio;
    convert h_per_prime_ineq using 1;
  convert Finset.prod_le_prod₀ ?_ h_per_prime using 1 <;> norm_num [ h_mul, h_tau_omega ];
  · norm_num [ Finset.prod_mul_distrib, Finset.prod_pow ];
  · exact Finset.prod_congr rfl fun p hp => mod_cast dk_prime_pow _ _ _ ( Nat.prime_of_mem_primeFactors hp );
  · exact fun _ _ _ _ => by positivity;

/-
**Lemma 2.3 (a restricted growing-moment estimate).**  With
`ℓ_X = log(1+log X)`, `B = 2^H · ℓ_X`, if `u > B` then
`∑_{m ≤ X, ω(m) ≥ u} τ(m)^H ≤ X exp(-u log(u/B) + u)`.
-/
set_option maxHeartbeats 4000000 in
theorem restricted_moment (X : ℝ) (hX : 3 ≤ X) (H : ℕ) (u : ℝ) (hu : 0 < u)
    (huB : (2 : ℝ) ^ H * Real.log (1 + Real.log X) < u) :
    ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => u ≤ (omegaCount m : ℝ)),
        (tauCount m : ℝ) ^ H
      ≤ X * Real.exp
          (-u * Real.log (u / ((2 : ℝ) ^ H * Real.log (1 + Real.log X))) + u) := by
  set ℓ := Real.log (1 + Real.log X)
  set B := 2 ^ H * ℓ
  set z := u / B
  have hz : 1 < z := by
    rwa [ one_lt_div ( mul_pos ( pow_pos zero_lt_two _ ) ( Real.log_pos ( by linarith [ Real.log_pos ( by linarith : 1 < X ) ] ) ) ) ];
  -- By `local_moment`, we have `tau(m)^H ≤ z^{-u} * dk(K, m)` for each `m` in the filtered set.
  have h_local_moment : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊, u ≤ (omegaCount m : ℝ) → (tauCount m : ℝ) ^ H ≤ z ^ (-u) * (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ) := by
    intros m hm hmu
    have h_local_moment_step : z ^ u * (tauCount m : ℝ) ^ H ≤ (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ) := by
      refine' le_trans _ ( local_moment H z ( by linarith ) m ( by linarith [ Finset.mem_Icc.mp hm ] ) );
      exact mul_le_mul_of_nonneg_right ( by exact_mod_cast Real.rpow_le_rpow_of_exponent_le hz.le hmu ) ( by positivity );
    convert mul_le_mul_of_nonneg_left h_local_moment_step ( Real.rpow_nonneg ( by positivity : 0 ≤ ( z : ℝ ) ) ( -u ) ) using 1 ; rw [ ← mul_assoc, ← Real.rpow_add ( by positivity ) ] ; norm_num [ hu.ne' ];
  -- Summing over the filtered set and then enlarging to all m ∈ Icc 1 ⌊X⌋₊ (all summands nonneg):
  have h_sum_le : (∑ m ∈ Finset.Icc 1 ⌊X⌋₊ with u ≤ (omegaCount m : ℝ), (tauCount m : ℝ) ^ H) ≤ z ^ (-u) * X * (1 + Real.log X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) := by
    refine' le_trans ( Finset.sum_le_sum fun m hm => h_local_moment m ( Finset.mem_filter.mp hm |>.1 ) ( Finset.mem_filter.mp hm |>.2 ) ) _;
    have h_sum_le : (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ)) ≤ X * (1 + Real.log X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) := by
      convert dk_sum_le X ( by linarith ) ⌈z * 2 ^ H⌉₊ ( Nat.ceil_pos.mpr ( by positivity ) ) using 1;
    simpa only [ mul_assoc, Finset.mul_sum _ _ _ ] using mul_le_mul_of_nonneg_left ( le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ ) fun _ _ _ => Nat.cast_nonneg _ ) h_sum_le ) ( by positivity );
  -- Bound the last factor: `(1 + Real.log X)^(K-1) = Real.exp (ℓ * (K-1)) ≤ Real.exp (ℓ * (u/ℓ)) = Real.exp u` since `1 + Real.log X = Real.exp ℓ` (as ℓ = log(1+logX), 1+logX>0), `ℓ ≥ 0`, and `(K-1) ≤ u/ℓ`.
  have h_exp_bound : (1 + Real.log X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) ≤ Real.exp u := by
    have h_exp_bound : (⌈z * (2 : ℝ) ^ H⌉₊ - 1) * ℓ ≤ u := by
      nlinarith [ Nat.ceil_lt_add_one ( show 0 ≤ u / ( 2 ^ H * Real.log ( 1 + Real.log X ) ) * 2 ^ H by positivity ), show ( 0 : ℝ ) < 2 ^ H by positivity, show ( 0 : ℝ ) < Real.log ( 1 + Real.log X ) by exact Real.log_pos <| by linarith [ Real.log_pos <| show 1 < X by linarith ], mul_div_cancel₀ u <| show ( 2 ^ H * Real.log ( 1 + Real.log X ) ) ≠ 0 by exact ne_of_gt <| mul_pos ( pow_pos zero_lt_two _ ) <| Real.log_pos <| by linarith [ Real.log_pos <| show 1 < X by linarith ] ];
    rw [ ← Real.rpow_natCast, Real.rpow_def_of_pos ] <;> norm_num;
    · rw [ Nat.cast_sub ] <;> norm_num ; linarith;
      positivity;
    · linarith [ Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ X ) ];
  convert h_sum_le.trans ( mul_le_mul_of_nonneg_left h_exp_bound <| by positivity ) using 1 ; rw [ Real.rpow_def_of_pos <| by positivity ] ; ring_nf;
  rw [ mul_assoc, ← Real.exp_add ] ; ring_nf

/-
**Corollary 2.4 (large-`ω` tail).**  With `ℓ_X = log(1+log X)` and `u > ℓ_X`,
`#{ m ≤ X : ω(m) ≥ u } ≤ X exp(-u log(u/ℓ_X) + u)`.
-/
set_option maxHeartbeats 4000000 in
theorem omega_tail (X : ℝ) (hX : 3 ≤ X) (u : ℝ)
    (hu : Real.log (1 + Real.log X) < u) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun m => u ≤ (omegaCount m : ℝ))).card : ℝ)
      ≤ X * Real.exp (-u * Real.log (u / Real.log (1 + Real.log X)) + u) := by
  convert restricted_moment X hX 0 u _ _ using 1 <;> norm_num;
  · exact lt_of_le_of_lt ( Real.log_nonneg ( by linarith [ Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ X ) ] ) ) hu;
  · linarith


end Erdos768

end

-- The square-divisor tail estimate is local. Regular-range estimates and the final
-- upper-bound assembly adapt RequestProject/UpperBound.lean and RequestProject/Main.lean.
open scoped Classical
open Finset Filter
namespace Erdos768
private theorem defect_square {n : ℕ} (hn : 0 < n) :
    ∃ b : ℕ, 0 < b ∧ b ^ 2 ∣ n ∧ (n : ℝ) / rad n ≤ (b : ℝ)^2 := by
  obtain ⟨a,b,ha,hb,hab,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : a ∣ n := hab ▸ dvd_mul_left a _
  have hsub := Nat.primeFactors_mono hd hn.ne'
  have har : a ≤ rad n := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_le
  refine ⟨b,hb,⟨a,hab.symm⟩,?_⟩
  apply (div_le_iff₀ (by exact_mod_cast (lt_of_lt_of_le ha har))).2
  exact_mod_cast (hab.symm.le.trans (Nat.mul_le_mul_left (b^2) har))

private theorem recip_square_sum (K N : ℕ) (hk : 0 < K) :
    (∑ j ∈ range N, 1 / ((K:ℝ) + j + 1)^2) ≤ 1 / K - 1 / ((K:ℝ) + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hz : 0 < (K:ℝ) + N := by positivity
    have ht : 1 / ((K:ℝ) + N + 1)^2 ≤ 1 / ((K:ℝ) + N) - 1 / ((K:ℝ) + N + 1) := by
      field_simp
      nlinarith [sq_nonneg ((K:ℝ)+N)]
    rw [← add_assoc]; linarith

theorem radical_defect_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n : ℕ => Y < (n : ℝ) / (rad n : ℝ))).card : ℝ)
          ≤ C * X * Y ^ (-(1 : ℝ) / 2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro X Y hx hy
  let N := ⌊X⌋₊
  let K := ⌊Real.sqrt Y⌋₊
  have hs : 1 ≤ Real.sqrt Y := by simpa using Real.sqrt_le_sqrt hy
  have hk : 0 < K := Nat.floor_pos.mpr hs
  let B (j : ℕ) := (range N.succ).filter (fun n => n ≠ 0 ∧ (K+j+1)^2 ∣ n)
  have cover : ((Icc 1 N).filter (fun n : ℕ => Y < (n:ℝ)/rad n)) ⊆
      (range N).biUnion B := by
    intro n hn
    obtain ⟨hn',hbad⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn'
    obtain ⟨b,hb,hdiv,hbound⟩ := defect_square hn1
    have hlt : Real.sqrt Y < b := (Real.sqrt_lt' (by positivity)).2 (hbad.trans_le hbound)
    have hkb : K < b := Nat.floor_lt (by positivity) |>.2 hlt
    have hbn := Nat.le_of_dvd hn1 hdiv
    have hj : b - K - 1 < N := by nlinarith [Nat.sub_add_cancel hkb.le, Nat.sub_add_cancel (show 1 ≤ b - K by omega)]
    refine mem_biUnion.mpr ⟨b-K-1, mem_range.mpr hj, ?_⟩
    simp only [B, mem_filter, mem_range, Nat.lt_succ_iff]
    rwa [show K + (b-K-1) + 1 = b by omega, and_iff_right hnN, and_iff_right (by omega : n ≠ 0)]
  have hcount := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hterm (j : ℕ) : ((B j).card : ℝ) ≤ X * (1 / ((K:ℝ)+j+1)^2) := by
    rw [show (B j).card = N / (K+j+1)^2 from Nat.card_multiples' ..]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact (show (((N / (K+j+1)^2) : ℕ):ℝ) * ((K:ℝ)+j+1)^2 ≤ N by
      exact_mod_cast Nat.div_mul_le_self N ((K+j+1)^2)).trans (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ j ∈ range N, ((B j).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ j ∈ range N, X * (1 / ((K:ℝ)+j+1)^2) := sum_le_sum fun j _ => hterm j
    _ ≤ X * (1 / K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((recip_square_sum K N hk).trans (sub_le_self _ (by positivity))) (by linarith)
    _ ≤ _ := by
      have hfloor := Nat.lt_floor_add_one (Real.sqrt Y)
      change Real.sqrt Y < (K : ℝ) + 1 at hfloor
      have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hk
      have hy0 : 0 < Y := by linarith
      rw [show -(1:ℝ)/2 = -(1/2:ℝ) by ring, Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hbound : Real.sqrt Y ≤ 2 * (K:ℝ) := by linarith
      calc
        X * (1 / (K:ℝ)) * Real.sqrt Y ≤ X * (1 / (K:ℝ)) * (2*K) := by gcongr
        _ = 2 * X := by field_simp
end Erdos768

open scoped Classical BigOperators
open Finset Filter
namespace Erdos768
theorem opt_lower (lam : ℝ) (hlam : 0 < lam) :
    c₀ ≤ max (lam / 2) (lam / 4 + 1 / (4 * lam * Real.log 2)) := by
  refine' le_max_of_le_right _;
  unfold c₀;
  rw [ div_add_div, div_le_div_iff₀ ] <;> try positivity;
  nlinarith [ sq_nonneg ( lam * Real.sqrt ( Real.log 2 ) - 1 ), Real.sqrt_nonneg ( Real.log 2 ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 by positivity ), Real.log_pos one_lt_two, mul_pos hlam ( Real.sqrt_pos.mpr ( show 0 < Real.log 2 by positivity ) ), mul_pos hlam ( Real.log_pos one_lt_two ) ]


theorem irregular_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ => (n : ℝ) ≤ x * Real.exp (-4 * Sscale x)
            ∨ Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ)
        ≤ x * Real.exp (-(c₀ - ε) * Sscale x) := by
  -- By definition of $S(x)$, we know that $S(x) \to \infty$ as $x \to \infty$.
  have h_S_inf : Filter.Tendsto Sscale Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.atTop_mul_atTop₀ ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) <| Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop;
  -- Using the bounds from `radical_defect_tail` and the trivial count of integers below `x·e^{-4S}`, we get
  have h_bound : ∀ᶠ x in Filter.atTop, (((Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ => (n : ℝ) ≤ x * Real.exp (-4 * Sscale x) ∨ Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ x * Real.exp (-2 * Sscale x) * (1 + Classical.choose (Erdos768.radical_defect_tail)) := by
      filter_upwards [ Filter.eventually_gt_atTop 1, h_S_inf.eventually_gt_atTop 0 ] with x hx₁ hx₂;
      have h_card_A : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * Real.exp (-4 * Sscale x))).card : ℝ) ≤ x * Real.exp (-4 * Sscale x) := by
        refine' le_trans _ ( Nat.floor_le ( by positivity ) );
        exact_mod_cast le_trans ( Finset.card_le_card <| show Finset.filter ( fun n : ℕ => ( n : ℝ ) ≤ x * Real.exp ( -4 * Sscale x ) ) ( Finset.Icc 1 ⌊x⌋₊ ) ⊆ Finset.Icc 1 ⌊x * Real.exp ( -4 * Sscale x ) ⌋₊ from fun n hn => Finset.mem_Icc.mpr ⟨ Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1, Nat.le_floor <| Finset.mem_filter.mp hn |>.2 ⟩ ) <| by simp;
      have h_card_B : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ Classical.choose (Erdos768.radical_defect_tail) * x * Real.exp (-2 * Sscale x) := by
        have := Classical.choose_spec Erdos768.radical_defect_tail;
        convert this.2 x ( Real.exp ( 4 * Sscale x ) ) hx₁.le ( Real.one_le_exp ( by positivity ) ) using 1 ; norm_num [ Real.rpow_def_of_pos ( Real.exp_pos _ ) ] ; ring_nf;
        norm_num;
      have h_card_union : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * Real.exp (-4 * Sscale x) ∨ Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * Real.exp (-4 * Sscale x))).card : ℝ) + (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) := by
        rw [Finset.filter_or]; exact_mod_cast Finset.card_union_le _ _
      nlinarith [ Real.exp_pos ( -4 * Sscale x ), Real.exp_le_exp.mpr ( show -4 * Sscale x ≤ -2 * Sscale x by linarith ) ];
  -- Since $2 - (c₀ - ε) > 0$, we have $\exp((2 - (c₀ - ε)) * S(x)) \to \infty$ as $x \to \infty$.
  have h_exp_inf : Filter.Tendsto (fun x => Real.exp ((2 - (c₀ - ε)) * Sscale x)) Filter.atTop Filter.atTop := by
    refine' Real.tendsto_exp_atTop.comp ( Filter.Tendsto.const_mul_atTop _ h_S_inf );
    unfold c₀; nlinarith [ show Real.sqrt ( Real.log 2 ) > 1 / 2 by exact Real.lt_sqrt_of_sq_lt ( by have := Real.log_two_gt_d9; norm_num1 at *; linarith ), Real.sqrt_nonneg ( Real.log 2 ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 by positivity ), mul_div_cancel₀ 1 ( show ( 2 * Real.sqrt ( Real.log 2 ) ) ≠ 0 by positivity ) ] ;
  filter_upwards [ h_bound, h_exp_inf.eventually_gt_atTop ( 1 + Classical.choose ( Erdos768.radical_defect_tail ) ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃;
  refine le_trans hx₁ ?_;
  rw [ mul_assoc ];
  exact mul_le_mul_of_nonneg_left ( by convert mul_le_mul_of_nonneg_left hx₂.le ( Real.exp_nonneg ( -2 * Sscale x ) ) using 1 ; rw [ ← Real.exp_add ] ; ring_nf ) ( by positivity )

/-
Monotonicity of `h(t) = -t·log(t/a) + t` on `(0, a]`: for `0 < t ≤ b ≤ a`,
`h(t) ≤ h(b)`.  (The maximum of `h` is at `t = a`.)
-/
theorem neg_t_log_div_mono (a b t : ℝ) (ht : 0 < t) (htb : t ≤ b) (hba : b ≤ a) :
    -t * Real.log (t / a) + t ≤ -b * Real.log (b / a) + b := by
  by_cases h : a = 0 <;> by_cases h' : b = 0 <;> by_cases h'' : t = 0 <;> simp_all +decide [ Real.log_div ];
  · grind +revert;
  · have := Real.log_le_sub_one_of_pos ( show 0 < b / t by exact div_pos ( by linarith ) ht );
    rw [ Real.log_div ] at this <;> try linarith;
    nlinarith [ mul_div_cancel₀ b ht.ne', Real.log_le_log ( by linarith ) htb, Real.log_le_log ( by linarith ) hba ]

/-
`log log(1+log x) / log log x → 0`: the numerator is `~ log log log x`.
-/
theorem loglog_ratio_tendsto :
    Filter.Tendsto
      (fun x : ℝ => Real.log (Real.log (1 + Real.log x)) / Real.log (Real.log x))
      Filter.atTop (nhds 0) := by
  -- Let $y = \log x$, therefore the limit becomes $\lim_{y \to \infty} \frac{\log(\log(1 + y))}{\log y}$.
  suffices h_log : Filter.Tendsto (fun y : ℝ => Real.log (Real.log (1 + y)) / Real.log y) Filter.atTop (nhds 0) by
    exact h_log.comp ( Real.tendsto_log_atTop );
  -- We'll use the fact that $\log(\log(1 + y)) = \log(\log y + \log(1 + 1/y))$.
  suffices h_log : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y + Real.log (1 + 1 / y)) / Real.log y) Filter.atTop (nhds 0) by
    refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by rw [ one_add_div hy.ne', Real.log_div ( by positivity ) ( by positivity ) ] ; ring_nf );
  -- We'll use the fact that $\log(\log y + \log(1 + 1/y)) = \log(\log y) + \log(1 + \frac{\log(1 + 1/y)}{\log y})$.
  suffices h_log : Filter.Tendsto (fun y : ℝ => (Real.log (Real.log y) + Real.log (1 + Real.log (1 + 1 / y) / Real.log y)) / Real.log y) Filter.atTop (nhds 0) by
    refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with y hy using by rw [ one_add_div ( ne_of_gt <| Real.log_pos hy ), Real.log_div ( ne_of_gt <| add_pos ( Real.log_pos hy ) <| Real.log_pos <| by norm_num; linarith ) ( ne_of_gt <| Real.log_pos hy ) ] ; ring );
  -- We'll use the fact that $\frac{\log(\log y)}{\log y} \to 0$ as $y \to \infty$.
  have h_log_log : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y) / Real.log y) Filter.atTop (nhds 0) := by
    -- Let $z = \log y$, therefore the expression becomes $\frac{\log z}{z}$.
    suffices h_log_z : Filter.Tendsto (fun z : ℝ => Real.log z / z) Filter.atTop (nhds 0) by
      exact h_log_z.comp ( Real.tendsto_log_atTop );
    -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{\log(1/w)}{1/w} = -w \log(w)$.
    suffices h_log_recip : Filter.Tendsto (fun w : ℝ => -w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
      exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
    norm_num;
    exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
  simpa [ add_div ] using h_log_log.add ( Filter.Tendsto.div_atTop ( Filter.Tendsto.log ( tendsto_const_nhds.add ( Filter.Tendsto.div_atTop ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero ) ) ( by norm_num ) ) ( Real.tendsto_log_atTop ) ) ) ( by norm_num ) ) ( Real.tendsto_log_atTop ) )

/-- The exponent inequality behind the ordinary tail rate: for `ℓ = log(1+log x) < t ≤ C√(log x)`,
the `omega_tail` exponent `-t·log(t/ℓ)+t` is at most `-(λ/2-ζ)·S(x)`. -/
theorem ordinary_rate_exp (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      Real.log (1 + Real.log x) < (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      -(t : ℝ) * Real.log ((t : ℝ) / Real.log (1 + Real.log x)) + (t : ℝ)
        ≤ -((t : ℝ) / Real.sqrt (Real.log x) / 2 - ζ) * Sscale x := by
  have h_eventually : ∃ x₀ : ℝ, ∀ x ≥ x₀, 3 ≤ Real.log x ∧ 1 ≤ Real.log (1 + Real.log x) ∧ C ≤ Real.log (1 + Real.log x) ∧ C * (Real.log (Real.log (1 + Real.log x)) - Real.log C + 1) ≤ ζ * Real.log (Real.log x) := by
    have h_log_x_ge_3 : ∃ x₀ : ℝ, ∀ x ≥ x₀, 3 ≤ Real.log x := by
      exact ⟨ Real.exp 3, fun x hx => by rw [ Real.le_log_iff_exp_le ] <;> linarith [ Real.exp_pos 3 ] ⟩;
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, ∀ x ≥ x₁, 1 ≤ Real.log (1 + Real.log x) := by
      exact Filter.eventually_atTop.mp ( Real.tendsto_log_atTop.comp ( tendsto_const_nhds.add_atTop ( Real.tendsto_log_atTop ) ) |> Filter.Tendsto.eventually_ge_atTop <| 1 )
    obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, ∀ x ≥ x₂, C ≤ Real.log (1 + Real.log x) := by
      exact ⟨ Real.exp ( Real.exp C ), fun x hx => by rw [ Real.le_log_iff_exp_le ] <;> linarith [ Real.add_one_le_exp C, Real.add_one_le_exp ( Real.exp C ), Real.log_exp C, Real.log_exp ( Real.exp C ), Real.log_le_log ( by positivity ) hx ] ⟩
    obtain ⟨x₃, hx₃⟩ : ∃ x₃ : ℝ, ∀ x ≥ x₃, C * (Real.log (Real.log (1 + Real.log x)) - Real.log C + 1) ≤ ζ * Real.log (Real.log x) := by
      have hLL : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      have hg : Filter.Tendsto (fun x => C * (Real.log (Real.log (1 + Real.log x)) - Real.log C + 1) / Real.log (Real.log x)) Filter.atTop (nhds 0) := by
        have h1 := loglog_ratio_tendsto.const_mul C
        have h2 : Filter.Tendsto (fun x : ℝ => C * (Real.log C - 1) / Real.log (Real.log x)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hLL
        have h3 := h1.sub h2
        simp only [mul_zero, sub_zero] at h3
        refine h3.congr' ?_
        filter_upwards [Real.tendsto_log_atTop.comp Real.tendsto_log_atTop |>.eventually_gt_atTop 0] with x hx
        field_simp [hx.ne']
        ring
      have := hg.eventually (gt_mem_nhds hζ)
      rw [Filter.eventually_atTop] at this; rcases this with ⟨x₃, hx₃⟩
      exact ⟨max x₃ (Real.exp (Real.exp 3)), fun x hx => by
        have hxpos : Real.exp (Real.exp 3) ≤ x := le_trans (le_max_right _ _) hx
        have hLLpos : 0 < Real.log (Real.log x) := by
          have hx0 : (0:ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxpos
          have h1 : Real.exp 3 ≤ Real.log x := by
            rw [Real.le_log_iff_exp_le hx0]; exact hxpos
          have h2 : (0:ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos 3) h1
          have : (3:ℝ) ≤ Real.log (Real.log x) := by
            rw [Real.le_log_iff_exp_le h2]; exact h1
          linarith
        have := hx₃ x (le_trans (le_max_left _ _) hx)
        rw [div_lt_iff₀ hLLpos] at this; linarith⟩;
    use max (max h_log_x_ge_3.choose (max x₁ x₂)) x₃
    intro x hx
    simp [] at *;
    exact ⟨ h_log_x_ge_3.choose_spec x hx.1.1, hx₁ x hx.1.2.1, hx₂ x hx.1.2.2, hx₃ x hx.2 ⟩;
  obtain ⟨ x₀, hx₀ ⟩ := h_eventually; refine Filter.eventually_atTop.mpr ⟨ x₀, fun x hx t ht₁ ht₂ ↦ ?_ ⟩ ; specialize hx₀ x hx; simp_all +decide [ Sscale ] ;
  have h_mono : -t * Real.log (t / (Real.log (1 + Real.log x) * Real.sqrt (Real.log x))) + t ≤ C * Real.sqrt (Real.log x) * (Real.log (Real.log (1 + Real.log x)) - Real.log C + 1) := by
    have := @neg_t_log_div_mono ( Real.log ( 1 + Real.log x ) * Real.sqrt ( Real.log x ) ) ( C * Real.sqrt ( Real.log x ) ) t ?_ ?_ ?_ <;> try nlinarith [ Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by linarith ) ];
    convert this using 1 ; rw [ Real.log_div ( by nlinarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ) ( by nlinarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ) ] ; ring_nf;
    rw [ Real.log_mul ( by linarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ) ( by linarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ), Real.log_mul ( by linarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ) ( by linarith [ Real.sqrt_pos.mpr ( show 0 < Real.log x by linarith ) ] ) ] ; ring;
  rw [ Real.log_div ( by linarith ) ( by nlinarith [ Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by linarith ) ] ) ] at h_mono;
  rw [ Real.log_div ( by linarith ) ( by linarith ) ];
  rw [ Real.log_mul ( by linarith ) ( by exact ne_of_gt ( Real.sqrt_pos.mpr ( by linarith ) ) ), Real.log_sqrt ( by linarith ) ] at h_mono ; ring_nf at * ; norm_num at *;
  rw [ mul_inv_cancel_right₀ ( ne_of_gt ( Real.sqrt_pos.mpr ( by linarith ) ) ) ];
  nlinarith [ h_mono, mul_le_mul_of_nonneg_right hx₀.2.2.2 ( Real.sqrt_nonneg ( Real.log x ) ), Real.sqrt_nonneg ( Real.log x ) ]

/-
**Ordinary tail rate (paper eq. (10.4)).**  Uniformly for `t ≤ C·√(log x)`,
the number of `n ≤ x` with `ω(n) ≥ t` is at most `x·exp(-(λ/2 - ζ)·S(x))`, where
`λ = t/√(log x)`.  This follows from `omega_tail`.
-/
theorem ordinary_rate (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ, (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n => (t : ℝ) ≤ (omegaCount n : ℝ))).card : ℝ)
        ≤ x * Real.exp (-((t : ℝ) / Real.sqrt (Real.log x) / 2 - ζ) * Sscale x) := by
  have h_exp : ∀ᶠ x in Filter.atTop, Real.log (1 + Real.log x) / Real.sqrt (Real.log x) ≤ 2 * ζ := by
    have h_exp : Filter.Tendsto (fun x : ℝ => Real.log (1 + Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
      -- Let $y = \log x$, therefore the expression becomes $\frac{\log(1 + y)}{\sqrt{y}}$.
      suffices h_log : Filter.Tendsto (fun y : ℝ => Real.log (1 + y) / Real.sqrt y) Filter.atTop (nhds 0) by
        exact h_log.comp ( Real.tendsto_log_atTop );
      -- We can use the fact that $\log(1 + y) \leq \log(y) + \log(2)$ for $y \geq 1$.
      have h_log_bound : ∀ y : ℝ, 1 ≤ y → Real.log (1 + y) ≤ Real.log y + Real.log 2 := by
        exact fun y hy => by rw [ ← Real.log_mul ( by positivity ) ( by positivity ) ] ; exact Real.log_le_log ( by positivity ) ( by linarith ) ;
      -- We can use the fact that $\frac{\log y}{\sqrt{y}}$ tends to $0$ as $y$ tends to infinity.
      have h_log_sqrt : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) := by
        -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log(z^2)}{z} = \frac{2 \log z}{z}$.
        suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
          have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop ( Filter.atTop ) by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by rw [ Function.comp_apply, Real.log_sqrt hy.le ] ; ring );
        -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log(1/w)}{1/w} = -2w \log(w)$.
        suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      refine' squeeze_zero_norm' _ _;
      use fun y => ( Real.log y + Real.log 2 ) / Real.sqrt y;
      · filter_upwards [ Filter.eventually_ge_atTop 1 ] with y hy using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg ( by linarith ) ) ( Real.sqrt_nonneg _ ) ) ] ; exact div_le_div_of_nonneg_right ( h_log_bound y hy ) ( Real.sqrt_nonneg _ ) ;
      · simpa [add_mul, div_eq_mul_inv] using h_log_sqrt.add ((tendsto_const_nhds (x := Real.log 2)).mul (tendsto_inv_atTop_zero.sqrt))
    exact h_exp.eventually ( ge_mem_nhds <| by positivity );
  filter_upwards [ h_exp, ordinary_rate_exp C ζ hC hζ, Filter.eventually_ge_atTop 3 ] with x hx₁ hx₂ hx₃ t ht;
  by_cases h_case : (t : ℝ) ≤ Real.log (1 + Real.log x);
  · refine' le_trans _ ( le_mul_of_one_le_right ( by positivity ) ( Real.one_le_exp _ ) );
    · exact le_trans ( Nat.cast_le.mpr <| Finset.card_filter_le _ _ ) <| by simpa using Nat.floor_le <| by positivity;
    · refine' mul_nonneg _ _;
      · rw [ div_le_iff₀ ] at hx₁ <;> nlinarith [ Real.sqrt_pos.mpr ( Real.log_pos ( by linarith : 1 < x ) ), Real.mul_self_sqrt ( Real.log_nonneg ( by linarith : 1 ≤ x ) ), mul_div_cancel₀ ( t : ℝ ) ( ne_of_gt ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith : 1 < x ) ) ) ) ];
      · exact mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.log_nonneg ( show 1 ≤ Real.log x from by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) ) );
  · refine' le_trans ( Erdos768.omega_tail x hx₃ t ( not_le.mp h_case ) ) _;
    exact mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr ( hx₂ t ( not_le.mp h_case ) ht ) ) ( by positivity )

/-- Number of *regular* `n ≤ x` in `𝒜` with exactly `t` distinct prime factors. -/
noncomputable def NregT (x : ℝ) (t : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter
    (fun n => SylowDivisor n ∧ omegaCount n = t
      ∧ ¬ ((n : ℝ) ≤ x * Real.exp (-4 * Sscale x))
      ∧ ¬ (Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))).card

/-
**Fiber reduction for the compression count.**  Eventually in `x`, for every
`t` with `δ·√(log x) ≤ t ≤ C·√(log x)`, the regular count `NregT x t` is bounded by
`E(x,t)·∑_{m ≤ x·e^{-M}, ω(m) ≥ t-H_t} τ(m)^{H_t}`, where `M = (1-η)²·log x·log t/(2t log 2)`
and `E(x,t) = exp(C_fib((log(t+2))² + log(t+2)·log log(3x)))`.
-/
set_option maxHeartbeats 1600000 in
theorem comp_fiber (C δ η : ℝ) (_hC : 0 < C) (hδ : 0 < δ) (_hδC : δ ≤ C)
    (hη : 0 < η) (hη4 : η < 1 / 4) :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤
        Real.exp (Cfib * ((Real.log (t + 2)) ^ 2
            + Real.log (t + 2) * Real.log (Real.log (3 * x))))
        * ∑ m ∈ (Finset.Icc 1 ⌊x * Real.exp
              (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊).filter
            (fun m => (t : ℝ) - Ht t ≤ (omegaCount m : ℝ)),
          (tauCount m : ℝ) ^ (Ht t) := by
  obtain ⟨Cfib, Q, hpos, hsq, hdvd, hom, hfiber, hprefix⟩ := canonical_compression_exists;
  -- Choose X₀ so that for x≥X₀: 3≤x, log x≥1, δ*√(log x) ≥ max (T:ℝ) 3, and 8*Sscale x ≤ η*log x (holds since Sscale x/log x→0).
  obtain ⟨T, hT⟩ := hprefix η hη
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x ≥ X₀, 1 ≤ Real.log x ∧ δ * Real.sqrt (Real.log x) ≥ max (T : ℝ) 3 ∧ 8 * Sscale x ≤ η * Real.log x := by
    -- Choose X₀ such that for x ≥ X₀, 8 * Sscale x ≤ η * Real.log x.
    obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, 8 * Sscale x ≤ η * Real.log x := by
      have h_log_log : Filter.Tendsto (fun x : ℝ => 8 * Real.sqrt (Real.log x) * Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) := by
        -- Let $y = \log x$, therefore the expression becomes $\frac{8 \sqrt{y} \log y}{y}$.
        suffices h_log : Filter.Tendsto (fun y : ℝ => 8 * Real.sqrt y * Real.log y / y) Filter.atTop (nhds 0) by
          exact h_log.comp ( Real.tendsto_log_atTop );
        -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{8z \log(z^2)}{z^2} = \frac{16 \log(z)}{z}$.
        suffices h_z : Filter.Tendsto (fun z : ℝ => 16 * Real.log z / z) Filter.atTop (nhds 0) by
          have := h_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop ( Filter.atTop ) from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
          refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by rw [ Function.comp_apply, Real.log_sqrt hy.le ] ; rw [ div_eq_div_iff ] <;> ring_nf <;> norm_num [ hy.le, hy.ne' ] );
        -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{16 \log(1/w)}{1/w} = -16w \log(w)$.
        suffices h_w : Filter.Tendsto (fun w : ℝ => -16 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
          exact h_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 16 );
      have := h_log_log.eventually ( gt_mem_nhds <| show 0 < η by positivity );
      rw [ Filter.eventually_atTop ] at this; rcases this with ⟨ X₀, hX₀ ⟩ ; exact ⟨ Max.max X₀ 3, fun x hx => by have := hX₀ x ( le_trans ( le_max_left _ _ ) hx ) ; rw [ div_lt_iff₀ ( Real.log_pos <| by linarith [ le_max_right X₀ 3 ] ) ] at this; unfold Sscale; linarith ⟩ ;
    obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, ∀ x ≥ X₁, 1 ≤ Real.log x ∧ δ * Real.sqrt (Real.log x) ≥ max (T : ℝ) 3 := by
      have h_log_growth : Filter.Tendsto (fun x : ℝ => δ * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
        exact Filter.Tendsto.const_mul_atTop hδ ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop );
      exact Filter.eventually_atTop.mp ( h_log_growth.eventually_ge_atTop ( Max.max ( T : ℝ ) 3 ) ) |> fun ⟨ X₁, hX₁ ⟩ ↦ ⟨ Max.max X₁ ( Real.exp 1 ), fun x hx ↦ ⟨ by linarith [ Real.log_exp 1, Real.log_le_log ( by positivity ) ( show x ≥ Real.exp 1 by linarith [ le_max_right X₁ ( Real.exp 1 ) ] ) ], hX₁ x ( le_trans ( le_max_left X₁ ( Real.exp 1 ) ) hx ) ⟩ ⟩;
    exact ⟨ Max.max X₀ ( Max.max X₁ 3 ), by norm_num, fun x hx => ⟨ hX₁ x ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hx ) |>.1, hX₁ x ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hx ) |>.2, hX₀ x ( le_trans ( le_max_left _ _ ) hx ) ⟩ ⟩;
  refine' ⟨ Cfib, hpos, Filter.eventually_atTop.mpr ⟨ X₀, fun x hx t ht₁ ht₂ => _ ⟩ ⟩;
  -- For each $n$ in $F$, let $m = n / Q(n)$. Then $m \in TSet$.
  have h_m_in_TSet : ∀ n ∈ Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (Finset.Icc 1 ⌊x⌋₊), (n / Q n : ℕ) ∈ Finset.filter (fun m => (t : ℝ) - Ht t ≤ omegaCount m) (Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊) := by
    intro n hn
    have h_log_rad : Real.log (rad n) ≥ (1 - η) * Real.log x := by
      have h_log_rad : Real.log (rad n) ≥ Real.log n - Real.log (n / rad n) := by
        rw [ Real.log_div ] <;> norm_num;
        · linarith [ Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) ];
        · exact Finset.prod_ne_zero_iff.mpr fun p hp => Nat.cast_ne_zero.mpr <| Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors hp;
      have h_log_n : Real.log n ≥ Real.log x - 4 * Sscale x := by
        have h_log_n : (n : ℝ) ≥ x * Real.exp (-4 * Sscale x) := by
          grind;
        have := Real.log_le_log ( by exact mul_pos ( by linarith ) ( Real.exp_pos _ ) ) h_log_n; rw [ Real.log_mul ( by linarith ) ( by positivity ), Real.log_exp ] at this; linarith;
      have h_log_n_div_rad : Real.log (n / rad n) ≤ 4 * Sscale x := by
        simp +zetaDelta at *;
        exact Real.log_le_iff_le_exp ( div_pos ( Nat.cast_pos.mpr hn.1.1 ) ( Finset.prod_pos fun p hp => Nat.cast_pos.mpr ( Nat.pos_of_mem_primeFactors hp ) ) ) |>.2 hn.2.2.2.2;
      linarith [ hX₀.2 x hx ]
    have h_log_Q : Real.log (Q n) ≥ ((1 - η) ^ 2 * Real.log x * Real.log t) / (2 * t * Real.log 2) := by
      have h_log_Q : Real.log (Q n) ≥ (1 - η) / (2 * Real.log 2) * Real.log (rad n) * Real.log t / t := by
        simp +zetaDelta at *;
        convert hT n hn.2.1 _ using 1;
        · rw [ hn.2.2.1 ];
        · exact hn.2.2.1.symm ▸ Nat.cast_le.mp ( le_trans ( hX₀.2 x hx |>.2.1.1 ) ht₁ );
      refine le_trans ?_ h_log_Q;
      convert mul_le_mul_of_nonneg_right h_log_rad ( show 0 ≤ ( 1 - η ) * Real.log t / ( 2 * t * Real.log 2 ) by exact div_nonneg ( mul_nonneg ( sub_nonneg.mpr <| by linarith ) <| Real.log_natCast_nonneg _ ) <| by exact mul_nonneg ( mul_nonneg zero_le_two <| Nat.cast_nonneg _ ) <| Real.log_nonneg <| by norm_num ) using 1 ; ring;
      ring
    have h_m_le : (n / Q n : ℕ) ≤ ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊ := by
      have h_m_le : (n : ℝ) / (Q n : ℝ) ≤ x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))) := by
        have h_m_le : (n : ℝ) / (Q n : ℝ) ≤ x / Real.exp ((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)) := by
          gcongr;
          · linarith;
          · exact le_trans ( Nat.cast_le.mpr <| Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.2 ) <| Nat.floor_le <| by linarith;
          · rw [ ← Real.log_le_log_iff ( by positivity ) ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <| by
              exact Nat.ne_of_gt ( Nat.pos_of_ne_zero fun h => by simpa [ h ] using hsq n ) ), Real.log_exp ] ; aesop;
        simpa [Real.exp_neg, div_eq_mul_inv] using h_m_le;
      exact Nat.le_floor <| Nat.cast_div_le .. |> le_trans <| h_m_le
    have h_m_ge : (t : ℝ) - Ht t ≤ omegaCount (n / Q n) := by
      have h_m_ge : omegaCount n ≤ omegaCount (Q n) + omegaCount (n / Q n) := by
        have h_m_ge : n.primeFactors ⊆ (Q n).primeFactors ∪ (n / Q n).primeFactors := by
          intro p hp; by_cases h : p ∣ Q n <;> simp_all +decide ;
          · exact Or.inl <| Nat.ne_of_gt <| Nat.pos_of_ne_zero <| by specialize hsq n; aesop;
          · refine' ⟨ Nat.dvd_div_of_mul_dvd _, _, _ ⟩;
            · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ( Nat.Coprime.symm <| hp.1.coprime_iff_not_dvd.mpr h ) ( hdvd n hn.2.1 <| by
                linarith [ show t ≥ 3 by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ) hp.2.1;
            · exact Nat.ne_of_gt ( Nat.pos_of_ne_zero ( by specialize hsq n; aesop ) );
            · exact Nat.le_of_dvd hn.1.1 ( hdvd n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by
                                                                          linarith [ show t ≥ 3 by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ] ) );
        exact le_trans ( Finset.card_mono h_m_ge ) ( Finset.card_union_le _ _ );
      simp +zetaDelta at *;
      norm_cast at *;
      linarith [ hom n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by linarith [ show 3 ≤ omegaCount n from by linarith [ show 3 ≤ t from by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ] ] ) |> le_trans <| show Ht ( omegaCount n ) ≤ Ht t from by aesop ]
    exact (by
    simp +zetaDelta at *;
    exact ⟨ ⟨ Nat.div_pos ( Nat.le_of_dvd hn.1.1 ( hdvd n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by linarith [ show 2 ≤ t from by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 2 :ℝ ) ≤ t ) ] ] ) ) ) ( Nat.pos_of_ne_zero ( by specialize hsq n; aesop ) ), h_m_le ⟩, h_m_ge ⟩);
  have h_card_F : (Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (Finset.Icc 1 ⌊x⌋₊)).card ≤ ∑ m ∈ Finset.filter (fun m => (t : ℝ) - Ht t ≤ omegaCount m) (Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊), (Finset.filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Q n = m) (Finset.Icc 1 ⌊x⌋₊)).card := by
    rw [ ← Finset.card_biUnion ];
    · refine Finset.card_mono ?_;
      intro n hn; specialize h_m_in_TSet n hn; aesop;
    · exact fun a ha b hb hab => Finset.disjoint_left.mpr fun n hn₁ hn₂ => hab <| by aesop;
  refine' le_trans ( Nat.cast_le.mpr h_card_F ) _;
  push_cast [ Finset.mul_sum _ _ _ ];
  exact Finset.sum_le_sum fun i hi => by rw [ mul_comm ] ; exact hfiber x ( by linarith ) t ( by exact_mod_cast ( by nlinarith [ hX₀.2 x hx, Real.sqrt_nonneg ( Real.log x ), le_max_right ( T : ℝ ) 3 ] : ( 2 : ℝ ) ≤ t ) ) i;

/-
`H_t ≤ log(t+2)/(2 log 2) + 4` as reals.
-/
theorem Ht_le_real (t : ℕ) : (Ht t : ℝ) ≤ Real.log (t + 2) / (2 * Real.log 2) + 4 := by
  norm_num [ Ht ];
  linarith [ Nat.ceil_lt_add_one ( show 0 ≤ Real.log ( t + 2 ) / ( 2 * Real.log 2 ) by exact div_nonneg ( Real.log_nonneg ( by linarith ) ) ( by positivity ) ) ]

/-
`2^{H_t} ≤ 16·√(t+2)`.
-/
theorem pow_Ht_le (t : ℕ) : (2 : ℝ) ^ (Ht t) ≤ 16 * Real.sqrt (t + 2) := by
  convert Real.rpow_le_rpow_of_exponent_le one_le_two ( Ht_le_real t ) using 1;
  · norm_cast;
  · rw [ Real.sqrt_eq_rpow, Real.rpow_add, Real.rpow_def_of_pos ] <;> norm_num;
    · rw [ Real.rpow_def_of_pos ( by positivity ) ] ; ring_nf;
      norm_num;
    · positivity

/-
`H_t / t → 0`, hence eventually `H_t < t`.
-/
theorem Ht_div_tendsto : Filter.Tendsto (fun t : ℕ => (Ht t : ℝ) / t) Filter.atTop (nhds 0) := by
  have h_squeeze : Filter.Tendsto (fun t : ℕ => (Real.log (t + 2) / (2 * Real.log 2) + 4) / (t : ℝ)) Filter.atTop (nhds 0) := by
    -- We'll use the fact that $\frac{\log(t+2)}{t}$ tends to $0$ as $t$ tends to infinity.
    have h_log : Filter.Tendsto (fun t : ℕ => Real.log (t + 2) / (t : ℝ)) Filter.atTop (nhds 0) := by
      -- We can use the fact that $\frac{\log(t+2)}{t} = \frac{\log(t)}{t} + \frac{\log(1 + \frac{2}{t})}{t}$.
      suffices h_log : Filter.Tendsto (fun t : ℕ => (Real.log t : ℝ) / t + (Real.log (1 + 2 / (t : ℝ)) : ℝ) / t) Filter.atTop (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with t ht using by rw [ show ( t : ℝ ) + 2 = t * ( 1 + 2 / t ) by rw [ mul_add, mul_div_cancel₀ _ ( by positivity ) ] ; ring ] ; rw [ Real.log_mul ( by positivity ) ( by positivity ) ] ; ring );
      -- We'll use the fact that $\frac{\log t}{t}$ tends to $0$ as $t$ tends to infinity.
      have h_log_t : Filter.Tendsto (fun t : ℕ => (Real.log t : ℝ) / t) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{1}{t}$, so we can rewrite the limit as $\lim_{y \to 0^+} y \log(1/y)$.
        suffices h_log_recip : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun t => 1 / (t : ℝ)) Filter.atTop) (nhds 0) by
          exact h_log_recip.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      simpa [div_eq_mul_inv] using h_log_t.add ( Filter.Tendsto.mul ( Filter.Tendsto.log ( tendsto_const_nhds.add ( (tendsto_const_nhds (x := (2:ℝ))).mul tendsto_inv_atTop_nhds_zero_nat ) ) ( by norm_num ) ) tendsto_inv_atTop_nhds_zero_nat );
    ring_nf at h_log ⊢;
    simpa [ mul_assoc, mul_comm, mul_left_comm ] using Filter.Tendsto.add ( h_log.const_mul ( Real.log 2 ) ⁻¹ |> Filter.Tendsto.mul_const ( 1 / 2 : ℝ ) ) ( tendsto_inv_atTop_nhds_zero_nat.mul_const 4 );
  refine' squeeze_zero_norm' _ h_squeeze;
  filter_upwards [ Filter.eventually_gt_atTop 0 ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact div_le_div_of_nonneg_right ( Ht_le_real t ) ( Nat.cast_nonneg _ ) ;

/-
Critical-range hypothesis (a) for `restricted_moment`: `3 ≤ x·e^{-M}`.
-/
theorem crit_hyp_X (η δ C : ℝ) (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (3 : ℝ) ≤ x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))) := by
  -- To show $M \leq \frac{L}{2}$ eventually uniformly, we bound $M$ as follows:
  have h_bound : ∀ᶠ x in atTop, ∀ t : ℕ, δ * Real.sqrt (Real.log x) ≤ t → t ≤ C * Real.sqrt (Real.log x) → (1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2) ≤ Real.log x / 2 := by
    -- We'll use that $\frac{\log t}{t}$ is bounded above by $\frac{\log(C \sqrt{\log x})}{\delta \sqrt{\log x}}$.
    have h_bound : ∀ᶠ x in Filter.atTop, ∀ t : ℕ, δ * Real.sqrt (Real.log x) ≤ t → t ≤ C * Real.sqrt (Real.log x) → Real.log t / t ≤ Real.log (C * Real.sqrt (Real.log x)) / (δ * Real.sqrt (Real.log x)) := by
      refine' Filter.eventually_atTop.mpr ⟨ 2, fun x hx t ht₁ ht₂ => _ ⟩;
      gcongr;
      · refine' Real.log_nonneg _;
        by_cases ht : t = 0;
        · exact absurd ht₁ ( by norm_num [ ht ] ; exact mul_pos hδ ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith ) ) ) );
        · exact le_trans ( mod_cast Nat.one_le_iff_ne_zero.mpr ht ) ht₂;
      · exact mul_pos hδ ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith ) ) );
      · exact lt_of_lt_of_le ( mul_pos hδ ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith ) ) ) ) ht₁;
    -- We'll use that $\frac{\log(C \sqrt{\log x})}{\delta \sqrt{\log x}}$ tends to $0$ as $x$ tends to infinity.
    have h_lim : Filter.Tendsto (fun x => Real.log (C * Real.sqrt (Real.log x)) / (δ * Real.sqrt (Real.log x)) * (1 - η) ^ 2 / (2 * Real.log 2)) Filter.atTop (nhds 0) := by
      -- We'll use that $\frac{\log(C \sqrt{\log x})}{\sqrt{\log x}}$ tends to $0$ as $x$ tends to infinity.
      have h_lim : Filter.Tendsto (fun x => Real.log (C * Real.sqrt (Real.log x)) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
        -- We can use the fact that $\frac{\log y}{y} \to 0$ as $y \to \infty$.
        have h_log_div_y : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
          -- Let $z = \frac{1}{y}$, so we can rewrite the limit as $\lim_{z \to 0^+} z \log(1/z)$.
          suffices h_log_recip : Filter.Tendsto (fun z : ℝ => z * Real.log (1 / z)) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
            exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
        have h_log_div_y : Filter.Tendsto (fun x : ℝ => Real.log (C * Real.sqrt (Real.log x)) / (C * Real.sqrt (Real.log x))) Filter.atTop (nhds 0) := by
          exact h_log_div_y.comp <| Filter.Tendsto.const_mul_atTop ( by linarith ) <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Real.exp ( x ^ 2 ), fun y hy => Real.le_sqrt_of_sq_le <| by simpa using Real.log_le_log ( by positivity ) hy ⟩;
        convert h_log_div_y.const_mul C using 2 <;> ring_nf;
        norm_num [ mul_assoc, mul_comm C, show C ≠ 0 by linarith ];
      convert h_lim.const_mul ( ( 1 - η ) ^ 2 / ( δ * ( 2 * Real.log 2 ) ) ) using 2 <;> ring;
    filter_upwards [ h_bound, h_lim.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃;
    intro t ht₁ ht₂; have := hx₁ t ht₁ ht₂; rw [ div_le_iff₀ ] at * <;> norm_num at *;
    · rw [ div_lt_iff₀ ( by positivity ) ] at hx₂;
      nlinarith [ show 0 ≤ Real.log x * t by exact mul_nonneg ( Real.log_nonneg hx₃.le ) ( Nat.cast_nonneg _ ), show 0 ≤ Real.log x * ( 1 - η ) ^ 2 by exact mul_nonneg ( Real.log_nonneg hx₃.le ) ( sq_nonneg _ ) ];
    · exact Nat.cast_pos.mp ( lt_of_lt_of_le ( mul_pos hδ ( Real.sqrt_pos.mpr ( Real.log_pos hx₃ ) ) ) ht₁ );
    · exact mul_pos ( mul_pos two_pos ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero ( by rintro rfl; norm_num at ht₁; nlinarith [ Real.sqrt_pos.mpr ( Real.log_pos hx₃ ) ] ) ) ) ) ( Real.log_pos one_lt_two );
  filter_upwards [ h_bound, Filter.eventually_gt_atTop 9 ] with x hx₁ hx₂ t ht₁ ht₂ ; refine' le_trans _ ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| neg_le_neg <| hx₁ t ht₁ ht₂ ) <| by positivity ) ; ring_nf ;
  rw [ show Real.log x * ( -1 / 2 ) = - ( Real.log x / 2 ) by ring, Real.exp_neg, Real.exp_half, Real.exp_log ( by positivity ) ] ; ring_nf;
  rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> nlinarith [ Real.sqrt_nonneg x, Real.sq_sqrt ( show 0 ≤ x by linarith ) ]

/-
Critical-range hypothesis (b) for `restricted_moment`: `0 < t - H_t`.
-/
theorem crit_hyp_u (δ C : ℝ) (hδ : 0 < δ) (_hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      0 < (t : ℝ) - Ht t := by
  -- From `Ht_div_tendsto` (which says `(Ht t)/t → 0`), we get `∀ᶠ t in atTop, (Ht t : ℝ) < t`: indeed `Ht_div_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))` gives eventually `(Ht t)/t < 1`, and together with `t > 0` this gives `Ht t < t`.
  have Ht_lt_t : ∀ᶠ t : ℕ in Filter.atTop, (Ht t : ℝ) < t := by
    have h_fiber : ∀ᶠ t : ℕ in Filter.atTop, (Ht t : ℝ) / t < 1 := by
      exact Ht_div_tendsto.eventually ( gt_mem_nhds zero_lt_one );
    filter_upwards [ h_fiber, Filter.eventually_gt_atTop 0 ] with t ht ht' using by rwa [ div_lt_one ( Nat.cast_pos.mpr ht' ) ] at ht;
  -- Since `δ * Real.sqrt (Real.log x) → atTop` as `x → atTop`, there exists `x₀` such that for all `x ≥ x₀`, `δ * Real.sqrt (Real.log x) ≥ t₀`.
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, δ * Real.sqrt (Real.log x) ≥ Nat.find (Filter.eventually_atTop.mp Ht_lt_t) := by
    have h_sqrt_log_inf : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
      exact Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Real.exp ( x ^ 2 ), fun y hy => Real.le_sqrt_of_sq_le <| by simpa using Real.log_le_log ( by positivity ) hy ⟩;
    exact Filter.eventually_atTop.mp ( h_sqrt_log_inf.eventually_ge_atTop ( Nat.find ( Filter.eventually_atTop.mp Ht_lt_t ) / δ ) ) |> fun ⟨ x₀, hx₀ ⟩ ↦ ⟨ x₀, fun x hx ↦ by nlinarith [ hx₀ x hx, mul_div_cancel₀ ( Nat.find ( Filter.eventually_atTop.mp Ht_lt_t ) : ℝ ) hδ.ne' ] ⟩;
  filter_upwards [ Filter.eventually_ge_atTop x₀ ] with x hx t ht₁ ht₂;
  exact sub_pos_of_lt ( Nat.find_spec ( Filter.eventually_atTop.mp Ht_lt_t ) t ( by exact_mod_cast ht₁.trans' ( hx₀ x hx ) ) )

/-
Critical-range hypothesis (c) for `restricted_moment`:
`2^{H_t}·log(1+log(x·e^{-M})) < t - H_t`.
-/
theorem crit_hyp_uB (η δ C : ℝ) (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (2 : ℝ) ^ (Ht t) * Real.log (1 + Real.log (x * Real.exp
          (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))))
        < (t : ℝ) - Ht t := by
  -- Rewrite the goal using the expressions for LHS and RHS.
  suffices h_suff : ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
    δ * Real.sqrt (Real.log x) ≤ t →
    t ≤ C * Real.sqrt (Real.log x) →
    16 * Real.sqrt (C * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x) +
    (Real.log (C * Real.sqrt (Real.log x) + 2)) / (2 * Real.log 2) + 4 <
    (δ * Real.sqrt (Real.log x)) by
      filter_upwards [ h_suff, Filter.eventually_gt_atTop 1, crit_hyp_X η δ C hδ hδC, crit_hyp_u δ C hδ hδC ] with x hx₁ hx₂ hx₃ hx₄;
      intro t ht₁ ht₂
      have h_lhs : (2 : ℝ) ^ (Ht t) * Real.log (1 + Real.log (x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))) ) ≤ 16 * Real.sqrt (t + 2) * Real.log (1 + Real.log x) := by
        gcongr;
        · exact Real.log_nonneg ( by linarith [ Real.log_nonneg ( show 1 ≤ x * Real.exp ( - ( ( 1 - η ) ^ 2 * Real.log x * Real.log t / ( 2 * t * Real.log 2 ) ) ) by linarith [ hx₃ t ht₁ ht₂ ] ) ] );
        · exact_mod_cast pow_Ht_le t;
        · exact add_pos_of_pos_of_nonneg zero_lt_one ( Real.log_nonneg ( by linarith [ hx₃ t ht₁ ht₂ ] ) );
        · exact mul_le_of_le_one_right ( by positivity ) ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) <| Real.log_nonneg <| by linarith ) <| Real.log_natCast_nonneg _ ) <| mul_nonneg ( mul_nonneg zero_le_two <| Nat.cast_nonneg _ ) <| Real.log_nonneg <| by norm_num );
      have h_rhs : (t : ℝ) - Ht t ≥ δ * Real.sqrt (Real.log x) - (Real.log (C * Real.sqrt (Real.log x) + 2)) / (2 * Real.log 2) - 4 := by
        have h_rhs : (Ht t : ℝ) ≤ Real.log (t + 2) / (2 * Real.log 2) + 4 := by
          convert Ht_le_real t using 1;
        linarith [ show Real.log ( t + 2 ) / ( 2 * Real.log 2 ) ≤ Real.log ( C * Real.sqrt ( Real.log x ) + 2 ) / ( 2 * Real.log 2 ) by exact div_le_div_of_nonneg_right ( Real.log_le_log ( by positivity ) ( by linarith ) ) ( by positivity ) ];
      linarith [ hx₁ t ht₁ ht₂, show 16 * Real.sqrt ( t + 2 ) * Real.log ( 1 + Real.log x ) ≤ 16 * Real.sqrt ( C * Real.sqrt ( Real.log x ) + 2 ) * Real.log ( 1 + Real.log x ) by exact mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( Real.sqrt_le_sqrt <| by linarith ) <| by positivity ) <| Real.log_nonneg <| by linarith [ Real.log_nonneg hx₂.le ] ];
  -- We'll use the fact that $\frac{\log(C\sqrt{\log x} + 2)}{\sqrt{\log x}}$ tends to $0$ as $x$ tends to infinity.
  have h_log_sqrt : Filter.Tendsto (fun x : ℝ => (Real.log (C * Real.sqrt (Real.log x) + 2)) / (2 * Real.log 2) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
    -- We can factor out $\frac{1}{\sqrt{\log x}}$ and use the fact that $\frac{\log(C\sqrt{\log x} + 2)}{\sqrt{\log x}} \to 0$ as $x \to \infty$.
    have h_log_sqrt : Filter.Tendsto (fun x : ℝ => Real.log (C * Real.sqrt (Real.log x) + 2) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
      -- Let $y = \sqrt{\log x}$, so we can rewrite the limit as $\lim_{y \to \infty} \frac{\log(Cy + 2)}{y}$.
      suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log (C * y + 2) / y) Filter.atTop (nhds 0) by
        exact h_log_y.comp ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop );
      -- We can use the fact that $\log(Cy + 2) = \log y + \log(C + 2/y)$ and apply the properties of logarithms.
      suffices h_log : Filter.Tendsto (fun y : ℝ => (Real.log y + Real.log (C + 2 / y)) / y) Filter.atTop (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by rw [ show C * y + 2 = y * ( C + 2 / y ) by rw [ mul_add, mul_div_cancel₀ _ hy.ne' ] ; ring ] ; rw [ Real.log_mul hy.ne' ( by nlinarith [ div_mul_cancel₀ 2 hy.ne' ] ) ] );
      -- We can use the fact that $\frac{\log y}{y} \to 0$ as $y \to \infty$.
      have h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
        -- Let $z = \frac{1}{y}$, so we can rewrite the limit as $\lim_{z \to 0^+} z \log(1/z)$.
        suffices h_log_recip : Filter.Tendsto (fun z : ℝ => z * Real.log (1 / z)) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
          exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      simpa [ add_div ] using h_log_y.add ( Filter.Tendsto.div_atTop ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop Filter.tendsto_id ) ) ( by linarith ) ) Filter.tendsto_id );
    convert h_log_sqrt.div_const ( 2 * Real.log 2 ) using 2 <;> ring;
  -- We'll use the fact that $\frac{\sqrt{C\sqrt{\log x} + 2} \cdot \log(1 + \log x)}{\sqrt{\log x}}$ tends to $0$ as $x$ tends to infinity.
  have h_sqrt_log : Filter.Tendsto (fun x : ℝ => Real.sqrt (C * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
    -- We can factor out $\sqrt{\log x}$ from the numerator and denominator.
    suffices h_factor : Filter.Tendsto (fun x : ℝ => Real.sqrt (C + 2 / Real.sqrt (Real.log x)) * Real.log (1 + Real.log x) / (Real.log x) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) by
      refine h_factor.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx;
      rw [ show C * Real.sqrt ( Real.log x ) + 2 = ( C + 2 / Real.sqrt ( Real.log x ) ) * Real.sqrt ( Real.log x ) by rw [ add_mul, div_mul_cancel₀ _ <| ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos hx ] ] ; rw [ Real.sqrt_mul <| by exact add_nonneg ( by linarith ) <| div_nonneg zero_le_two <| Real.sqrt_nonneg _ ] ; ring_nf;
      norm_num [ Real.sqrt_eq_rpow, ← Real.rpow_mul ( Real.log_nonneg hx.le ), ← Real.rpow_neg ( Real.log_nonneg hx.le ) ] ; ring_nf;
      rw [ show ( -1 / 4 : ℝ ) = -1 / 2 + 1 / 4 by norm_num, Real.rpow_add ( Real.log_pos hx ) ] ; ring;
    -- We can use the fact that $\frac{\log(1 + \log x)}{(\log x)^{1/4}}$ tends to $0$ as $x$ tends to infinity.
    have h_log : Filter.Tendsto (fun x : ℝ => Real.log (1 + Real.log x) / (Real.log x) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
      -- Let $y = \log x$, therefore the expression becomes $\frac{\log(1 + y)}{y^{1/4}}$.
      suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log (1 + y) / y ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) by
        exact h_log_y.comp ( Real.tendsto_log_atTop );
      -- We can use the fact that $\frac{\log(1 + y)}{y^{1/4}}$ tends to $0$ as $y$ tends to infinity.
      have h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
        -- Let $z = \frac{1}{y^{1/4}}$, therefore the expression becomes $\frac{\log(1/z^{-4})}{z^{-1}} = -4z \log(z)$.
        suffices h_log_z : Filter.Tendsto (fun z : ℝ => -4 * z * Real.log z) (Filter.map (fun y => 1 / y ^ (1 / 4 : ℝ)) Filter.atTop) (nhds 0) by
          refine h_log_z.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by simpa [ Real.log_rpow hy, Real.rpow_neg hy.le ] using by ring );
        norm_num;
        exact Filter.Tendsto.comp ( by simpa [ mul_assoc ] using Filter.Tendsto.neg ( tendsto_const_nhds.mul ( Real.continuous_mul_log.tendsto 0 ) ) ) ( tendsto_inv_atTop_zero.comp ( tendsto_rpow_atTop ( by norm_num ) ) );
      -- We can use the fact that $\log(1 + y) = \log y + \log(1 + 1/y)$.
      have h_log_split : Filter.Tendsto (fun y : ℝ => (Real.log y + Real.log (1 + 1 / y)) / y ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
        simpa [ add_div ] using h_log_y.add ( Filter.Tendsto.div_atTop ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero ) ) ( by norm_num ) ) ( tendsto_rpow_atTop ( by norm_num ) ) );
      refine h_log_split.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with y hy using by rw [ one_add_div hy.ne', Real.log_div ( by positivity ) ( by positivity ) ] ; ring_nf );
    simpa [ mul_div_assoc ] using Filter.Tendsto.mul ( Filter.Tendsto.sqrt ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) ) ) ) h_log;
  have h_combined : Filter.Tendsto (fun x : ℝ => (16 * Real.sqrt (C * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x) + (Real.log (C * Real.sqrt (Real.log x) + 2)) / (2 * Real.log 2) + 4) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
    simp_all +decide [ add_div, mul_assoc ];
    simpa [ mul_div_assoc ] using Filter.Tendsto.add ( Filter.Tendsto.add ( h_sqrt_log.const_mul 16 ) h_log_sqrt ) ( tendsto_const_nhds.div_atTop ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) );
  filter_upwards [ h_combined.eventually ( gt_mem_nhds <| show 0 < δ by positivity ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂;
  exact fun t ht₁ ht₂ => by rwa [ div_lt_iff₀ ( Real.sqrt_pos.mpr ( Real.log_pos hx₂ ) ) ] at hx₁;

/-- The raw exponent obtained by combining `comp_fiber` with `restricted_moment`. -/
noncomputable def compExp (η : ℝ) (x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))
    - ((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))
    - ((t : ℝ) - Ht t) * Real.log (((t : ℝ) - Ht t) /
        ((2 : ℝ) ^ (Ht t) * Real.log (1 + Real.log (x * Real.exp
          (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))))))
    + ((t : ℝ) - Ht t)

/-
**Raw compression bound.**  Combining `comp_fiber` with `restricted_moment`
(applied to `X = x·e^{-M}`, `H = H_t`, `u = t - H_t`) gives, eventually in `x`,
`NregT x t ≤ x·exp(compExp η x t Cfib)` for `t` in the critical range.
-/
theorem compression_raw (η δ C : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤ x * Real.exp (compExp η x t Cfib) := by
  obtain ⟨Cfib, hCfib, hcf⟩ := comp_fiber C δ η (lt_of_lt_of_le hδ hδC) hδ hδC hη hη4;
  refine' ⟨ Cfib, hCfib, _ ⟩;
  filter_upwards [ hcf, crit_hyp_X η δ C hδ hδC, crit_hyp_u δ C hδ hδC, crit_hyp_uB η δ C hδ hδC, Filter.eventually_gt_atTop 0 ] with x hx₁ hx₂ hx₃ hx₄ hx₅;
  intro t ht₁ ht₂; specialize hx₁ t ht₁ ht₂; specialize hx₂ t ht₁ ht₂; specialize hx₃ t ht₁ ht₂; specialize hx₄ t ht₁ ht₂;
  convert hx₁.trans ( mul_le_mul_of_nonneg_left ( restricted_moment _ hx₂ _ _ hx₃ hx₄ ) ( Real.exp_nonneg _ ) ) using 1;
  unfold compExp; ring_nf;
  norm_num [ mul_assoc, ← Real.exp_add ] ; ring_nf;
  norm_num

/-- A simplified upper bound for `compExp`, obtained by bounding the log-ratio
denominator using `2^{H_t} ≤ 16√(t+2)` and `log(1+log(x·e^{-M})) ≤ log(1+log x)`. -/
noncomputable def compExpLo (η : ℝ) (x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))
    - ((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))
    - ((t : ℝ) - Ht t) * Real.log (((t : ℝ) - Ht t) /
        (16 * Real.sqrt (t + 2) * Real.log (1 + Real.log x)))
    + ((t : ℝ) - Ht t)

/-
`compExp ≤ compExpLo` eventually in the critical range.
-/
theorem compExp_le_lo (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      compExp η x t Cfib ≤ compExpLo η x t Cfib := by
  filter_upwards [ crit_hyp_u δ C hδ hδC, crit_hyp_X η δ C hδ hδC, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃ t ht₁ ht₂;
  unfold compExp compExpLo;
  gcongr;
  any_goals linarith [ hx₁ t ht₁ ht₂ ];
  any_goals exact pow_Ht_le t;
  · exact div_pos ( hx₁ t ht₁ ht₂ ) ( mul_pos ( mul_pos ( by norm_num ) ( Real.sqrt_pos.mpr ( by positivity ) ) ) ( Real.log_pos ( by linarith [ Real.log_pos hx₃ ] ) ) );
  · exact mul_pos ( pow_pos ( by norm_num ) _ ) ( Real.log_pos ( by linarith [ Real.log_pos ( show 1 < x * Real.exp ( - ( ( 1 - η ) ^ 2 * Real.log x * Real.log t / ( 2 * t * Real.log 2 ) ) ) by linarith [ hx₂ t ht₁ ht₂ ] ) ] ) );
  · exact Real.log_nonneg ( by linarith [ Real.log_nonneg ( show 1 ≤ x * Real.exp ( - ( ( 1 - η ) ^ 2 * Real.log x * Real.log t / ( 2 * t * Real.log 2 ) ) ) by linarith [ hx₂ t ht₁ ht₂ ] ) ] );
  · exact add_pos_of_pos_of_nonneg zero_lt_one ( Real.log_nonneg ( by linarith [ hx₂ t ht₁ ht₂ ] ) );
  · exact mul_le_of_le_one_right ( by positivity ) ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) <| Real.log_nonneg <| by linarith ) <| Real.log_natCast_nonneg _ ) <| mul_nonneg ( mul_nonneg zero_le_two <| Nat.cast_nonneg _ ) <| Real.log_nonneg <| by norm_num )

/-
Key elementary inequality: `t·log t − W·log W ≤ H_t·(log t + 1)` for `W = t − H_t`
with `0 < W ≤ t`.  Uses `log y ≤ y − 1`.
-/
theorem WlogW_upper (t : ℕ) (ht : (Ht t : ℝ) < t) (ht1 : 1 ≤ t) :
    (t : ℝ) * Real.log t - ((t : ℝ) - Ht t) * Real.log ((t : ℝ) - Ht t)
      ≤ (Ht t : ℝ) * (Real.log t + 1) := by
  have h_log_div : Real.log ((t : ℝ) / ((t : ℝ) - (Ht t : ℝ))) ≤ (t : ℝ) / ((t : ℝ) - (Ht t : ℝ)) - 1 := by
    exact Real.log_le_sub_one_of_pos ( div_pos ( by positivity ) ( sub_pos.mpr ht ) );
  rw [ Real.log_div ] at h_log_div <;> try linarith;
  rw [ div_sub_one, le_div_iff₀ ] at h_log_div <;> nlinarith

/-- The collected lower-order (o(S)) terms of the compressed exponent after the
leading cancellations. -/
noncomputable def critBracket (η x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))
    + ((t : ℝ) - Ht t)
    + (Ht t : ℝ) * (Real.log t + 1)
    + (t : ℝ) * (Real.log 16 + (1 / 2) * Real.log 2)
    + (t : ℝ) * Real.log (Real.log (1 + Real.log x))
    - (1 / 2) * (t : ℝ) * Real.log ((t : ℝ) / Real.sqrt (Real.log x))
    - (1 - η) ^ 2 * Real.log x * Real.log ((t : ℝ) / Real.sqrt (Real.log x))
        / (2 * (t : ℝ) * Real.log 2)

/-
Algebraic reduction: after the two exact leading cancellations,
`compExpLo` is bounded by the target's leading negatives plus `critBracket`.
-/
theorem compExpLo_le_bracket (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      compExpLo η x t Cfib ≤
        (-(t : ℝ) * Real.log (Real.log x) / 4
          - (1 - η) ^ 2 * Real.log x * Real.log (Real.log x) / (4 * (t : ℝ) * Real.log 2))
        + critBracket η x t Cfib := by
  have h_eventually : ∀ᶠ x in Filter.atTop, Real.log x > 0 ∧ Real.log (1 + Real.log x) > 1 := by
    filter_upwards [ Filter.eventually_gt_atTop ( Real.exp 1 ), Filter.eventually_gt_atTop ( Real.exp ( Real.exp 1 ) ) ] with x hx₁ hx₂ using ⟨ Real.log_pos <| by linarith [ Real.add_one_le_exp 1 ], by rw [ gt_iff_lt ] ; rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1, Real.add_one_le_exp ( Real.exp 1 ), Real.log_exp 1, Real.log_exp ( Real.exp 1 ), Real.log_lt_log ( by positivity ) hx₁, Real.log_lt_log ( by positivity ) hx₂ ] ⟩;
  have h_eventually : ∀ᶠ x in Filter.atTop, ∀ t : ℕ, δ * Real.sqrt (Real.log x) ≤ t → t ≤ C * Real.sqrt (Real.log x) → 2 ≤ t := by
    have h_eventually : ∀ᶠ x in Filter.atTop, δ * Real.sqrt (Real.log x) ≥ 2 := by
      have h_eventually : Filter.Tendsto (fun x : ℝ => δ * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
        exact Filter.Tendsto.const_mul_atTop hδ ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop );
      exact h_eventually.eventually_ge_atTop 2;
    filter_upwards [ h_eventually ] with x hx using fun t ht₁ ht₂ => Nat.le_of_lt_succ <| by rw [ ← @Nat.cast_lt ℝ ] ; push_cast; linarith;
  filter_upwards [ h_eventually, ‹∀ᶠ x in Filter.atTop, Real.log x > 0 ∧ Real.log ( 1 + Real.log x ) > 1›, crit_hyp_u δ C hδ hδC ] with x hx₁ hx₂ hx₃ t ht₁ ht₂;
  have h_step1 : -((t : ℝ) - Ht t) * Real.log (((t : ℝ) - Ht t) / (16 * Real.sqrt (t + 2) * Real.log (1 + Real.log x))) ≤ -t * Real.log t + Ht t * (Real.log t + 1) + (t : ℝ) * (Real.log 16 + (1 / 2) * Real.log (t + 2)) + (t : ℝ) * Real.log (Real.log (1 + Real.log x)) := by
    rw [ Real.log_div, Real.log_mul, Real.log_mul, Real.log_sqrt ] <;> try positivity;
    · have h_step1 : (t : ℝ) * Real.log t - ((t : ℝ) - Ht t) * Real.log ((t : ℝ) - Ht t) ≤ Ht t * (Real.log t + 1) := by
        apply WlogW_upper;
        · linarith [ hx₃ t ht₁ ht₂ ];
        · linarith [ hx₁ t ht₁ ht₂ ];
      nlinarith [ hx₃ t ht₁ ht₂, Real.log_nonneg ( show ( 16 : ℝ ) ≥ 1 by norm_num ), Real.log_nonneg ( show ( t + 2 : ℝ ) ≥ 1 by linarith ), Real.log_nonneg ( show ( Real.log ( 1 + Real.log x ) ) ≥ 1 by linarith ) ];
    · grind +splitImp;
    · linarith [ hx₃ t ht₁ ht₂ ];
    · exact ne_of_gt ( mul_pos ( mul_pos ( by norm_num ) ( Real.sqrt_pos.mpr ( by positivity ) ) ) ( by linarith ) );
  have h_step2 : Real.log (t + 2) ≤ Real.log 2 + Real.log t := by
    rw [ ← Real.log_mul, Real.log_le_log_iff ] <;> norm_cast <;> nlinarith [ hx₁ t ht₁ ht₂ ];
  unfold compExpLo critBracket; ring_nf at *; norm_num at *;
  rw [ Real.log_mul, Real.log_mul, Real.log_inv, Real.log_sqrt ] at * <;> try positivity;
  · nlinarith [ show 0 < Real.log 2 by positivity, show 0 < Real.log ( 2 + t ) by exact Real.log_pos <| by linarith, show 0 < Real.log ( Real.log x + Real.log 3 ) by exact Real.log_pos <| by linarith [ show 1 < Real.log x + Real.log 3 by linarith [ show 1 < Real.log 3 by rw [ Real.lt_log_iff_exp_lt <| by positivity ] ; exact Real.exp_one_lt_d9.trans_le <| by norm_num ] ], mul_inv_cancel₀ <| show ( t : ℝ ) ≠ 0 by norm_cast; linarith [ hx₁ t ht₁ ht₂ ] ];
  · linarith;
  · exact ne_of_gt ( Nat.cast_pos.mpr ( by linarith [ hx₁ t ht₁ ht₂ ] ) );
  · exact inv_ne_zero <| ne_of_gt <| Real.sqrt_pos.mpr hx₂.1;
  · rintro rfl; norm_num at hx₂

/-- Explicit `t`-independent upper bound for `critBracket` on the critical range. -/
noncomputable def critUpper (η δ C Cfib x : ℝ) : ℝ :=
  Cfib * ((Real.log (Real.log x)) ^ 2
      + Real.log (Real.log x) * Real.log (Real.log (3 * x)))
    + C * Real.sqrt (Real.log x)
    + (Real.log (Real.log x) / (2 * Real.log 2) + 4) * (Real.log (Real.log x) + 1)
    + C * Real.sqrt (Real.log x) * (Real.log 16 + (1 / 2) * Real.log 2)
    + C * Real.sqrt (Real.log x) * Real.log (Real.log (1 + Real.log x))
    + (1 / 2) * C * Real.sqrt (Real.log x) * max |Real.log δ| |Real.log C|
    + (1 - η) ^ 2 * max |Real.log δ| |Real.log C| * Real.sqrt (Real.log x)
        / (2 * δ * Real.log 2)

/-
`critBracket ≤ critUpper` eventually, uniformly in the critical range.
-/
theorem critBracket_le_upper (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (_hδC : δ ≤ C) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      critBracket η x t Cfib ≤ critUpper η δ C Cfib x := by
  -- Let `L := Real.log x`, `L2 := Real.log (Real.log x)`. We work eventually in `x` large enough that: `x > e^e` (so `L > 1`, `L2 > 0`), `Real.log (1 + L) ≥ 1` (so `Real.log (Real.log (1+L)) ≥ 0`), `2 ≤ t` (from `δ√L → ∞`), `C*√L + 2 ≤ L`. `crit_hyp_u` gives `0 < t - Ht t`.
  have h_eventually : ∀ᶠ x in Filter.atTop, 1 < Real.log x ∧ 1 ≤ Real.log (1 + Real.log x) ∧ 2 ≤ δ * Real.sqrt (Real.log x) ∧ C * Real.sqrt (Real.log x) + 2 ≤ Real.log x := by
    have h_eventually : ∀ᶠ x in Filter.atTop, 1 < Real.log x ∧ 1 ≤ Real.log (1 + Real.log x) ∧ 2 ≤ δ * Real.sqrt (Real.log x) := by
      have h_eventually : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun x : ℝ => Real.log (1 + Real.log x)) Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun x : ℝ => δ * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
        exact ⟨ Real.tendsto_log_atTop, Real.tendsto_log_atTop.comp <| tendsto_const_nhds.add_atTop <| Real.tendsto_log_atTop, Filter.Tendsto.const_mul_atTop hδ <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Real.exp ( x ^ 2 ), fun y hy => Real.le_sqrt_of_sq_le <| by simpa using Real.log_le_log ( by positivity ) hy ⟩ ⟩;
      exact Filter.eventually_and.mpr ⟨ h_eventually.1.eventually_gt_atTop 1, Filter.eventually_and.mpr ⟨ h_eventually.2.1.eventually_ge_atTop 1, h_eventually.2.2.eventually_ge_atTop 2 ⟩ ⟩;
    have h_eventually : Filter.Tendsto (fun x => (C * Real.sqrt (Real.log x) + 2) / Real.log x) Filter.atTop (nhds 0) := by
      -- We can factor out $\sqrt{\log x}$ and use the fact that $\frac{1}{\sqrt{\log x}} \to 0$ as $x \to \infty$.
      have h_factor : Filter.Tendsto (fun x => (C + 2 / Real.sqrt (Real.log x)) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
        exact le_trans ( Filter.Tendsto.div_atTop ( tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop <| by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) <| by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) <| by norm_num;
      refine h_factor.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ add_div', div_div, Real.mul_self_sqrt ( Real.log_nonneg hx.le ) ] ; ring_nf ; norm_num [ ne_of_gt, Real.log_pos hx ] );
    filter_upwards [ h_eventually.eventually ( gt_mem_nhds zero_lt_one ), ‹∀ᶠ x in atTop, 1 < Real.log x ∧ 1 ≤ Real.log ( 1 + Real.log x ) ∧ 2 ≤ δ * Real.sqrt ( Real.log x ) ›, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃ using ⟨ hx₂.1, hx₂.2.1, hx₂.2.2, by rw [ div_lt_one ( Real.log_pos hx₃ ) ] at hx₁; linarith ⟩;
  filter_upwards [ h_eventually ] with x hx t ht₁ ht₂;
  refine' add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add _ _ ) _ ) _ ) _ ) _;
  refine' add_le_add _ _;
  refine' mul_le_mul_of_nonneg_left _ hCfib.le;
  any_goals nlinarith [ show 0 ≤ Real.log ( Real.log ( 1 + Real.log x ) ) by exact Real.log_nonneg hx.2.1 ];
  · refine' add_le_add _ _;
    · exact pow_le_pow_left₀ ( Real.log_nonneg ( by linarith ) ) ( Real.log_le_log ( by linarith ) ( by linarith ) ) _;
    · refine' mul_le_mul_of_nonneg_right _ ( Real.log_nonneg _ );
      · exact Real.log_le_log ( by positivity ) ( by linarith );
      · rw [ Real.log_mul ] <;> norm_num;
        · linarith [ Real.log_pos ( by norm_num : ( 3 : ℝ ) > 1 ) ];
        · rintro rfl; norm_num at hx;
  · gcongr;
    · exact add_nonneg ( div_nonneg ( Real.log_nonneg ( by linarith ) ) ( by positivity ) ) ( by positivity );
    · refine' le_trans ( Ht_le_real t ) _;
      gcongr;
      linarith;
    · linarith [hx.2.2.1]
    · linarith;
  · exact mul_le_mul_of_nonneg_right ht₂ ( by positivity );
  · -- Since $δ ≤ t / \sqrt{\log x} ≤ C$, we have $|\log (t / \sqrt{\log x})| ≤ \max |\log δ| |\log C|$.
    have h_log_bound : |Real.log (t / Real.sqrt (Real.log x))| ≤ max |Real.log δ| |Real.log C| := by
      have h_log_bound : Real.log δ ≤ Real.log (t / Real.sqrt (Real.log x)) ∧ Real.log (t / Real.sqrt (Real.log x)) ≤ Real.log C := by
        exact ⟨ Real.log_le_log ( by positivity ) ( by rw [ le_div_iff₀ ( Real.sqrt_pos.mpr ( by linarith ) ) ] ; linarith ), Real.log_le_log ( by exact div_pos ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero ( by rintro rfl; norm_num at * ; nlinarith [ Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by linarith ) ] ) ) ) ( Real.sqrt_pos.mpr ( by linarith ) ) ) ( by rw [ div_le_iff₀ ( Real.sqrt_pos.mpr ( by linarith ) ) ] ; linarith ) ⟩;
      grind;
    nlinarith [ abs_le.mp h_log_bound, show ( 0 : ℝ ) ≤ t by positivity, show ( 0 : ℝ ) ≤ C * Real.sqrt ( Real.log x ) by exact mul_nonneg ( by linarith ) ( Real.sqrt_nonneg _ ) ];
  · -- Since $t / \sqrt{\log x}$ is between $\delta$ and $C$, we have $|\log(t / \sqrt{\log x})| \leq \max(|\log \delta|, |\log C|)$.
    have h_log_bound : |Real.log (t / Real.sqrt (Real.log x))| ≤ max |Real.log δ| |Real.log C| := by
      have h_log_bound : Real.log δ ≤ Real.log (t / Real.sqrt (Real.log x)) ∧ Real.log (t / Real.sqrt (Real.log x)) ≤ Real.log C := by
        exact ⟨ Real.log_le_log ( by positivity ) ( by rw [ le_div_iff₀ ( Real.sqrt_pos.mpr ( by linarith ) ) ] ; linarith ), Real.log_le_log ( by exact div_pos ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero ( by rintro rfl; norm_num at * ; nlinarith [ Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by linarith ) ] ) ) ) ( Real.sqrt_pos.mpr ( by linarith ) ) ) ( by rw [ div_le_iff₀ ( Real.sqrt_pos.mpr ( by linarith ) ) ] ; linarith ) ⟩;
      grind;
    rw [ neg_div', div_le_div_iff₀ ];
    · refine' le_trans ( mul_le_mul_of_nonneg_right ( neg_le_abs _ ) ( by positivity ) ) _;
      rw [ abs_mul, abs_mul, abs_of_nonneg ( by positivity : 0 ≤ ( 1 - η ) ^ 2 ), abs_of_nonneg ( by linarith : 0 ≤ Real.log x ) ];
      refine' le_trans ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left h_log_bound <| by nlinarith [ Real.log_pos one_lt_two ] ) <| by positivity ) _;
      field_simp;
      nlinarith [ show 0 ≤ ( 1 - η ) ^ 2 * max |Real.log δ| |Real.log C| by positivity, show 0 ≤ ( 1 - η ) ^ 2 * max |Real.log δ| |Real.log C| * δ by positivity, show 0 ≤ ( 1 - η ) ^ 2 * max |Real.log δ| |Real.log C| * Real.sqrt ( Real.log x ) by positivity, Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by linarith ) ];
    · exact mul_pos ( mul_pos two_pos ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero ( by rintro rfl; norm_num at * ; nlinarith [ Real.sqrt_nonneg ( Real.log x ) ] ) ) ) ) ( Real.log_pos one_lt_two );
    · positivity

/-
`critUpper / S → 0` as `x → ∞`.
-/
theorem critUpper_div_S_tendsto (η δ C Cfib : ℝ) (hδ : 0 < δ) (_hδC : δ ≤ C) :
    Filter.Tendsto (fun x : ℝ => critUpper η δ C Cfib x / Sscale x)
      Filter.atTop (nhds 0) := by
  -- Let's simplify the expression inside the limit.
  suffices h_simp : Filter.Tendsto (fun x => (Cfib * ((Real.log (Real.log x)) ^ 2 + Real.log (Real.log x) * Real.log (Real.log (3 * x))) + C * Real.sqrt (Real.log x) + (Real.log (Real.log x) / (2 * Real.log 2) + 4) * (Real.log (Real.log x) + 1) + C * Real.sqrt (Real.log x) * (Real.log 16 + (1 / 2) * Real.log 2) + C * Real.sqrt (Real.log x) * Real.log (Real.log (1 + Real.log x)) + (1 / 2) * C * Real.sqrt (Real.log x) * max |Real.log δ| |Real.log C| + (1 - η) ^ 2 * max |Real.log δ| |Real.log C| * Real.sqrt (Real.log x) / (2 * δ * Real.log 2)) / (Real.sqrt (Real.log x) * Real.log (Real.log x))) Filter.atTop (nhds 0) by
    exact h_simp
  -- We'll use the fact that if the denominator grows much faster than the numerator, the limit will be zero. Hence, we can divide both the numerator and the denominator by $\sqrt{\log x}$.
  suffices h_div : Filter.Tendsto (fun x => (Cfib * ((Real.log (Real.log x)) ^ 2 + Real.log (Real.log x) * Real.log (Real.log (3 * x))) / (Real.sqrt (Real.log x) * Real.log (Real.log x)) + C / Real.log (Real.log x) + (Real.log (Real.log x) / (2 * Real.log 2) + 4) * (Real.log (Real.log x) + 1) / (Real.sqrt (Real.log x) * Real.log (Real.log x)) + C * (Real.log 16 + (1 / 2) * Real.log 2) / Real.log (Real.log x) + C * Real.log (Real.log (1 + Real.log x)) / Real.log (Real.log x) + (1 / 2) * C * max |Real.log δ| |Real.log C| / Real.log (Real.log x) + (1 - η) ^ 2 * max |Real.log δ| |Real.log C| / (2 * δ * Real.log 2 * Real.log (Real.log x))) ) Filter.atTop (nhds 0) by
    refine h_div.congr' ?_;
    filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂;
    field_simp;
    rw [ ← mul_div_mul_right _ _ ( ne_of_gt ( Real.sqrt_pos.mpr ( Real.log_pos hx₁ ) ) ) ] ; ring_nf;
    grind;
  -- Each term in the sum tends to zero as $x \to \infty$.
  have h_terms : Filter.Tendsto (fun x => Cfib * (Real.log (Real.log x) ^ 2 + Real.log (Real.log x) * Real.log (Real.log (3 * x))) / (Real.sqrt (Real.log x) * Real.log (Real.log x))) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x => C / Real.log (Real.log x)) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x => (Real.log (Real.log x) / (2 * Real.log 2) + 4) * (Real.log (Real.log x) + 1) / (Real.sqrt (Real.log x) * Real.log (Real.log x))) Filter.atTop (nhds 0) := by
    refine' ⟨ _, _, _ ⟩;
    · -- We can factor out $Cfib$ and simplify the expression.
      suffices h_simp : Filter.Tendsto (fun x => (Real.log (Real.log x) + Real.log (Real.log (3 * x))) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) by
        convert h_simp.const_mul Cfib |> Filter.Tendsto.congr' _ using 2;
        · ring;
        · filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ ← mul_div_mul_right _ _ ( show Real.log ( Real.log x ) ≠ 0 from ne_of_gt <| Real.log_pos <| show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt <| by positivity ] ; linarith ) ] ; ring;
      -- We can use the fact that $\log(\log(3x)) = \log(\log x + \log 3)$ and apply the properties of logarithms.
      suffices h_log : Filter.Tendsto (fun x => (Real.log (Real.log x) + Real.log (Real.log x + Real.log 3)) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Real.log_mul ( by positivity ) ( by positivity ) ] ; ring_nf );
      -- We can use the fact that $\log(\log x + \log 3) = \log(\log x) + \log(1 + \frac{\log 3}{\log x})$.
      suffices h_log : Filter.Tendsto (fun x => (Real.log (Real.log x) + Real.log (Real.log x) + Real.log (1 + Real.log 3 / Real.log x)) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ show Real.log x + Real.log 3 = Real.log x * ( 1 + Real.log 3 / Real.log x ) by rw [ mul_add, mul_div_cancel₀ _ ( ne_of_gt <| Real.log_pos hx ) ] ; ring, Real.log_mul ( ne_of_gt <| Real.log_pos hx ) ( ne_of_gt <| add_pos zero_lt_one <| div_pos ( Real.log_pos <| by norm_num ) <| Real.log_pos hx ) ] ; ring );
      -- We can use the fact that $\frac{\log(\log x)}{\sqrt{\log x}} \to 0$ as $x \to \infty$.
      have h_log_log : Filter.Tendsto (fun x => Real.log (Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
        -- Let $y = \log x$, therefore the expression becomes $\frac{\log y}{\sqrt{y}}$.
        suffices h_log_y : Filter.Tendsto (fun y => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
          exact h_log_y.comp ( Real.tendsto_log_atTop );
        -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
        suffices h_log_z : Filter.Tendsto (fun z => 2 * Real.log z / z) Filter.atTop (nhds 0) by
          have := h_log_z.comp ( show Filter.Tendsto ( fun y => Real.sqrt y ) Filter.atTop ( Filter.atTop ) by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
        -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
        suffices h_log_w : Filter.Tendsto (fun w => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      simpa [ add_div ] using Filter.Tendsto.add ( Filter.Tendsto.add h_log_log h_log_log ) ( Filter.Tendsto.div_atTop ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop ) ) ) ( by norm_num ) ) ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) );
    · exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp ( Real.tendsto_log_atTop ) );
    · -- We can factor out $\frac{1}{\sqrt{\log x}}$ and use the fact that $\frac{\log \log x}{\sqrt{\log x}} \to 0$ as $x \to \infty$.
      have h_factor : Filter.Tendsto (fun x => (Real.log (Real.log x) + 4 * 2 * Real.log 2) / (2 * Real.log 2 * Real.sqrt (Real.log x))) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x => (Real.log (Real.log x) + 1) / Real.log (Real.log x)) Filter.atTop (nhds 1) := by
        constructor;
        · -- We can use the fact that $\frac{\log \log x}{\sqrt{\log x}} \to 0$ as $x \to \infty$.
          have h_log_log : Filter.Tendsto (fun x => Real.log (Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
            -- Let $y = \log x$, therefore the expression becomes $\frac{\log y}{\sqrt{y}}$.
            suffices h_log_y : Filter.Tendsto (fun y => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
              exact h_log_y.comp ( Real.tendsto_log_atTop );
            -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
            suffices h_log_z : Filter.Tendsto (fun z => 2 * Real.log z / z) Filter.atTop (nhds 0) by
              have := h_log_z.comp ( show Filter.Tendsto ( fun y => Real.sqrt y ) Filter.atTop ( Filter.atTop ) by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by norm_num ) );
              refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
            -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
            suffices h_log_w : Filter.Tendsto (fun w => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
              exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
          convert h_log_log.div_const ( 2 * Real.log 2 ) |> Filter.Tendsto.add <| show Filter.Tendsto ( fun x : ℝ => ( 4 * 2 * Real.log 2 ) / ( 2 * Real.log 2 * Real.sqrt ( Real.log x ) ) ) Filter.atTop ( nhds 0 ) from ?_ using 2 <;> ring_nf;
          simpa using Filter.Tendsto.mul ( Filter.Tendsto.mul ( tendsto_const_nhds ) ( tendsto_inv_atTop_zero.sqrt.comp ( Real.tendsto_log_atTop ) ) ) tendsto_const_nhds;
        · ring_nf;
          exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx using by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) ) ) ] ) ) ( tendsto_inv_atTop_zero.comp ( Real.tendsto_log_atTop.comp ( Real.tendsto_log_atTop ) ) ) ) ( by norm_num );
      convert h_factor.1.mul h_factor.2 using 2 <;> ring_nf;
      norm_num ; ring;
  have h_log_log : Filter.Tendsto (fun x => Real.log (Real.log (1 + Real.log x)) / Real.log (Real.log x)) Filter.atTop (nhds 0) := by
    exact loglog_ratio_tendsto
  have h_log_log : Filter.Tendsto (fun x => C * Real.log (Real.log (1 + Real.log x)) / Real.log (Real.log x)) Filter.atTop (nhds 0) := by
    simpa [ mul_div_assoc ] using h_log_log.const_mul C;
  have L : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have aux (a : ℝ) := (tendsto_const_nhds (x := a)).div_atTop L
  have last := (tendsto_const_nhds (x := (1-η)^2 * max |Real.log δ| |Real.log C|)).div_atTop (L.const_mul_atTop (show 0 < 2 * δ * Real.log 2 by positivity))
  simpa only [zero_add, Function.comp_def] using ((((((h_terms.1.add h_terms.2.1).add h_terms.2.2).add (aux (C*(Real.log 16+(1/2)*Real.log 2)))).add h_log_log).add (aux ((1/2)*C*max |Real.log δ| |Real.log C|))).add last)

/-- The lower-order terms are `≤ ζ·S` eventually, uniformly in the critical range. -/
theorem critBracket_le (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      critBracket η x t Cfib ≤ ζ * Sscale x := by
  have hStendsto : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hSpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < Sscale x := by
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1),
      hStendsto.eventually_gt_atTop 0] with x hx hxL
    have hxpos : (1 : ℝ) < x := lt_trans (by nlinarith [Real.exp_pos 1, Real.add_one_le_exp 1]) hx
    have : 0 < Real.log x := Real.log_pos hxpos
    exact mul_pos (Real.sqrt_pos.mpr this) hxL
  filter_upwards [critBracket_le_upper η δ C Cfib hη hη4 hδ hδC hCfib,
    (critUpper_div_S_tendsto η δ C Cfib hδ hδC).eventually (gt_mem_nhds hζ),
    hSpos] with x hub hlim hSp t ht1 ht2
  refine (hub t ht1 ht2).trans ?_
  rw [div_lt_iff₀ hSp] at hlim
  linarith [hlim]

/-- The uniform asymptotic bound on the simplified exponent `compExpLo`. -/
theorem compExpLo_bound (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      compExpLo η x t Cfib ≤ -(((t : ℝ) / Real.sqrt (Real.log x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) - ζ)
          * Sscale x := by
  have hC : 0 < C := lt_of_lt_of_le hδ hδC
  filter_upwards [compExpLo_le_bracket η δ C Cfib hη hη4 hδ hδC,
    critBracket_le η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib,
    Filter.eventually_gt_atTop (Real.exp 1)] with x h1 h2 hx t ht1 ht2
  have hxpos : (1 : ℝ) < x := lt_trans (by nlinarith [Real.exp_pos 1, Real.add_one_le_exp 1]) hx
  have hLpos : 0 < Real.log x := Real.log_pos hxpos
  have hpos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hLpos
  have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht1
  have hs : Real.sqrt (Real.log x) ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt hLpos.le
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  refine (h1 t ht1 ht2).trans ?_
  have e1 : ((t : ℝ) / Real.sqrt (Real.log x)) / 4 * Sscale x
        = (t : ℝ) * Real.log (Real.log x) / 4 := by
    unfold Sscale; field_simp
  have e2 : (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) * Sscale x
        = (1 - η) ^ 2 * Real.log x * Real.log (Real.log x) / (4 * (t : ℝ) * Real.log 2) := by
    unfold Sscale
    have hstep : (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2)
          * (Real.sqrt (Real.log x) * Real.log (Real.log x))
        = (1 - η) ^ 2 * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) * Real.log (Real.log x)
          / (4 * (t : ℝ) * Real.log 2) := by
      field_simp
    rw [hstep, hsq]
  have hRHS : -(((t : ℝ) / Real.sqrt (Real.log x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) - ζ) * Sscale x
        = (-(t : ℝ) * Real.log (Real.log x) / 4
          - (1 - η) ^ 2 * Real.log x * Real.log (Real.log x) / (4 * (t : ℝ) * Real.log 2))
          + ζ * Sscale x := by
    have expand : -(((t : ℝ) / Real.sqrt (Real.log x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) - ζ) * Sscale x
        = -(((t : ℝ) / Real.sqrt (Real.log x)) / 4 * Sscale x)
          - ((1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) * Sscale x)
          + ζ * Sscale x := by ring
    rw [expand, e1, e2]; ring
  rw [hRHS]
  have := h2 t ht1 ht2
  linarith [this]

/-- **Compression exponent bound (the uniform asymptotics of paper eq. (10.6)).**
For `Cfib > 0`, eventually in `x`, uniformly for `t` in the critical range,
`compExp η x t Cfib ≤ -(λ/4 + (1-η)²/(4λ log 2) - ζ)·S` where `λ = t/√L`. -/
theorem compression_exp_bound (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      compExp η x t Cfib ≤ -(((t : ℝ) / Real.sqrt (Real.log x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) - ζ)
          * Sscale x := by
  filter_upwards [compExp_le_lo η δ C Cfib hη hη4 hδ hδC,
    compExpLo_bound η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib] with x h1 h2 t ht1 ht2
  exact (h1 t ht1 ht2).trans (h2 t ht1 ht2)

theorem compression_rate (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤ x * Real.exp (-(((t : ℝ) / Real.sqrt (Real.log x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / Real.sqrt (Real.log x)) * Real.log 2) - ζ)
          * Sscale x) := by
  obtain ⟨Cfib, hCfib, hraw⟩ := compression_raw η δ C hη hη4 hδ hδC
  filter_upwards [hraw, compression_exp_bound η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib,
    Filter.eventually_gt_atTop 0] with x hx hexp hx0 t ht1 ht2
  refine (hx t ht1 ht2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr (hexp t ht1 ht2)

/-
Optimisation lower bound with the `(1-η)` factor:
`(1-η)·c₀ ≤ max(λ/2, λ/4 + (1-η)²/(4λ log 2))`.
-/
theorem opt_lower_eta (η lam : ℝ) (hη : η < 1) (hlam : 0 < lam) :
    (1 - η) * c₀ ≤ max (lam / 2) (lam / 4 + (1 - η) ^ 2 / (4 * lam * Real.log 2)) := by
  convert mul_le_mul_of_nonneg_left ( opt_lower ( lam / ( 1 - η ) ) ( by exact div_pos hlam ( sub_pos.mpr hη ) ) ) ( sub_nonneg.mpr hη.le ) using 1;
  rw [ mul_max_of_nonneg _ _ ( by linarith ) ];
  grind

/-
**Critical range per-`t` bound.**  For `δ√L ≤ t ≤ C√L`, taking the better of the
ordinary tail and the compression bound and optimising gives
`NregT x t ≤ x·exp(-((1-η)c₀ - ζ)S)`.
-/
theorem critical_per_t_bound (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤ x * Real.exp (-((1 - η) * c₀ - ζ) * Sscale x) := by
  -- Use `compression_rate` and `ordinary_rate` to bound `NregT x t`.
  have h₁ : ∀ᶠ x in Filter.atTop, ∀ t : ℕ,
    δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
    (NregT x t : ℝ) ≤ x * Real.exp (-((t / Real.sqrt (Real.log x)) / 2 - ζ) * Sscale x) := by
      filter_upwards [ Filter.eventually_gt_atTop ( Real.exp 1 ), ordinary_rate C ζ ( lt_of_lt_of_le hδ hδC ) hζ ] with x hx₁ hx₂ t ht₁ ht₂;
      refine' le_trans _ ( hx₂ t ht₂ );
      refine' Nat.cast_le.mpr ( Finset.card_mono _ );
      intro n hn; aesop;
  generalize_proofs at *; (
  have h₂ : ∀ᶠ x in Filter.atTop, ∀ t : ℕ,
    δ * Real.sqrt (Real.log x) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
    (NregT x t : ℝ) ≤ x * Real.exp (-((t / Real.sqrt (Real.log x)) / 4 + (1 - η) ^ 2 / (4 * (t / Real.sqrt (Real.log x)) * Real.log 2) - ζ) * Sscale x) := by
      exact compression_rate η δ C ζ hη hη4 hδ hδC hζ
  generalize_proofs at *; (
  filter_upwards [ h₁, h₂, Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ hx₃ hx₄ t ht₁ ht₂
  have h₃ : Sscale x ≥ 0 := by
    exact mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; linarith [ Real.add_one_le_exp 1 ] ) )
  generalize_proofs at *; (
  have h₄ : (1 - η) * c₀ ≤ max ((t / Real.sqrt (Real.log x)) / 2) ((t / Real.sqrt (Real.log x)) / 4 + (1 - η) ^ 2 / (4 * (t / Real.sqrt (Real.log x)) * Real.log 2)) := by
    apply opt_lower_eta η (t / Real.sqrt (Real.log x)) (by linarith) (by
    exact div_pos ( lt_of_lt_of_le ( mul_pos hδ ( Real.sqrt_pos.mpr ( Real.log_pos hx₃ ) ) ) ht₁ ) ( Real.sqrt_pos.mpr ( Real.log_pos hx₃ ) ))
  generalize_proofs at *; (
  cases max_cases ( ( t : ℝ ) / Real.sqrt ( Real.log x ) / 2 ) ( ( t : ℝ ) / Real.sqrt ( Real.log x ) / 4 + ( 1 - η ) ^ 2 / ( 4 * ( t / Real.sqrt ( Real.log x ) ) * Real.log 2 ) ) <;> simp_all +decide only [mul_assoc];
  · exact le_trans ( hx₁ t ht₁ ht₂ ) ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| by nlinarith ) <| by linarith );
  · exact le_trans ( hx₂ t ht₁ ht₂ ) ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| by nlinarith ) <| by linarith )))))

/-
**High-`ω` tail.**  The number of `n ≤ x` with `ω(n) > C√L` is
`≤ x·exp(-(C/2 - ζ)S)`.
-/
theorem high_tail_bound (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n => C * Real.sqrt (Real.log x) < (omegaCount n : ℝ))).card : ℝ)
        ≤ x * Real.exp (-(C / 2 - ζ) * Sscale x) := by
  have h_ordinary_rate : ∀ᶠ x in Filter.atTop, ∀ t : ℕ, (t : ℝ) ≤ (C + 1) * Real.sqrt (Real.log x) → (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => (t : ℝ) ≤ (omegaCount n : ℝ))).card : ℝ) ≤ x * Real.exp (-((t : ℝ) / Real.sqrt (Real.log x) / 2 - ζ) * Sscale x) := by
    exact Erdos768.ordinary_rate ( C + 1 ) ζ ( by linarith ) hζ;
  filter_upwards [ h_ordinary_rate, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂;
  refine le_trans ?_ ( le_trans ( hx₁ ( Nat.floor ( C * Real.sqrt ( Real.log x ) ) + 1 ) ?_ ) ?_ );
  · norm_num +zetaDelta at *;
    exact Finset.card_mono fun n hn => Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hn |>.1, by exact_mod_cast Nat.succ_le_of_lt <| Nat.floor_lt ( by positivity ) |>.2 <| Finset.mem_filter.mp hn |>.2 ⟩;
  · norm_num;
    nlinarith [ Nat.floor_le ( show 0 ≤ C * Real.sqrt ( Real.log x ) by positivity ), Real.sqrt_nonneg ( Real.log x ), Real.mul_self_sqrt ( show 0 ≤ Real.log x by exact Real.log_nonneg ( by linarith [ Real.add_one_le_exp 1 ] ) ), Real.log_exp 1, Real.log_lt_log ( by positivity ) hx₂ ];
  · gcongr;
    · linarith [ Real.exp_pos 1 ];
    · exact mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by linarith [ Real.exp_pos 1 ] ) ] ; linarith [ Real.add_one_le_exp 1 ] ) );
    · rw [ le_div_iff₀ ( Real.sqrt_pos.mpr ( Real.log_pos ( lt_trans ( by norm_num ) hx₂ ) ) ) ] ; push_cast ; linarith [ Nat.lt_floor_add_one ( C * Real.sqrt ( Real.log x ) ) ]

/-
`NregT x 0 ≤ 1` (only `n = 1` has `ω(n) = 0`).
-/
theorem Nreg_zero_le (x : ℝ) : (NregT x 0 : ℝ) ≤ 1 := by
  refine' mod_cast _;
  refine' Finset.card_le_one.mpr _;
  unfold omegaCount; aesop;

/-
`NregT x 1 = 0` (prime powers are not Sylow-divisor numbers).
-/
theorem Nreg_one_eq_zero (x : ℝ) : NregT x 1 = 0 := by
  refine' Finset.card_eq_zero.mpr ( Finset.filter_eq_empty_iff.mpr _ );
  intro n hn; rintro ⟨ h₁, h₂, h₃, h₄ ⟩ ;
  -- Since `omegaCount n = 1`, `n` is a prime power: `n = p^k` for some prime `p` and `k ≥ 1`.
  obtain ⟨p, k, hp, hk⟩ : ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ n = p^k := by
    obtain ⟨p, hp⟩ : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ n.primeFactors = {p} := by
      exact Exists.elim ( Finset.card_eq_one.mp h₂ ) fun p hp => ⟨ p, Nat.prime_of_mem_primeFactors ( hp.symm ▸ Finset.mem_singleton_self _ ), Nat.dvd_of_mem_primeFactors ( hp.symm ▸ Finset.mem_singleton_self _ ), hp ⟩;
    exact ⟨ p, n.factorization p, hp.1, Nat.pos_of_ne_zero ( Finsupp.mem_support_iff.mp ( by aesop ) ), by nth_rw 1 [ ← Nat.prod_factorization_pow_eq_self ( by linarith [ Finset.mem_Icc.mp hn ] : n ≠ 0 ) ] ; rw [ Finsupp.prod ] ; aesop ⟩;
  specialize h₁ p hp ; simp_all +decide [ Nat.dvd_prime_pow ];
  exact absurd ( h₁ ( Or.inl ( ne_bot_of_gt hk.1 ) ) ) ( by rintro ⟨ m, hm₁, hm₂, hm₃ ⟩ ; rcases m with ( _ | _ | m ) <;> simp_all +decide [ Nat.pow_succ' ] )

/-
**One-prime fiber bound (Lemma 6.x).**  For a fixed `m`, the number of
Sylow-divisor `n ≤ x` of the form `n = p·m` with `p` prime the largest prime
factor is `≤ τ(m)·(1 + log₂ x)`.
-/
theorem one_prime_fiber (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => SylowDivisor n ∧ (∃ p : ℕ, p.Prime ∧ n = p * m ∧
          ∀ q ∈ n.primeFactors, q ≤ p))).card : ℝ)
      ≤ (tauCount m : ℝ) * (1 + Real.logb 2 x) := by
  revert m;
  by_contra h_contra;
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Finset.filter (fun n => SylowDivisor n ∧ ∃ p : ℕ, Nat.Prime p ∧ n = p * m ∧ ∀ q ∈ n.primeFactors, q ≤ p) (Finset.Icc 1 ⌊x⌋₊)).card > (tauCount m : ℝ) * (1 + Real.logb 2 x) := by
    exact by push_neg at h_contra; exact h_contra;
  -- Let F be the filtered set. We build an injection from F into pairs `(D, p)` with `D ∈ m.divisors` and `p ∈ (D-1).primeFactors`, then bound the count.
  set F := Finset.filter (fun n => SylowDivisor n ∧ ∃ p : ℕ, Nat.Prime p ∧ n = p * m ∧ ∀ q ∈ n.primeFactors, q ≤ p) (Finset.Icc 1 ⌊x⌋₊)
  have hF_card : F.card ≤ (Finset.biUnion (Nat.divisors m) (fun D => Nat.primeFactors (D - 1))).card := by
    have hF_card : ∀ n ∈ F, ∃ D ∈ Nat.divisors m, ∃ p ∈ Nat.primeFactors (D - 1), n = p * m := by
      intro n hn
      obtain ⟨hn_sylow, p, hp_prime, hn_eq, hp_max⟩ := (Finset.mem_filter.mp hn).right
      obtain ⟨D, hD_div, hD_gt1, hD_mod⟩ : ∃ D ∈ Nat.divisors n, 1 < D ∧ D % p = 1 := by
        have := hn_sylow p hp_prime ( hn_eq.symm ▸ dvd_mul_right _ _ ) ; aesop;
      -- Since $D \mid n$ and $n = p * m$, we have $D \mid p * m$. Given that $p$ is prime and $D \equiv 1 \pmod{p}$, it follows that $D \mid m$.
      have hD_div_m : D ∣ m := by
        have hD_div_m : D ∣ p * m := by
          grind +splitIndPred;
        refine' Nat.Coprime.dvd_of_dvd_mul_left _ hD_div_m;
        exact Nat.Coprime.symm ( hp_prime.coprime_iff_not_dvd.mpr fun h => by have := Nat.mod_eq_zero_of_dvd h; aesop );
      use D, by
        exact Nat.mem_divisors.mpr ⟨ hD_div_m, by aesop_cat ⟩, p, by
        simp_all +decide [ Nat.Prime.dvd_iff_not_coprime ];
        exact ⟨ by rw [ ← Nat.mod_add_div D p, hD_mod ] ; norm_num [ hp_prime.ne_one ], Nat.sub_ne_zero_of_lt hD_gt1 ⟩;
    have hF_card : F ⊆ Finset.image (fun p => p * m) (Finset.biUnion (Nat.divisors m) (fun D => Nat.primeFactors (D - 1))) := by
      intro n hn; obtain ⟨ D, hD₁, p, hp₁, rfl ⟩ := hF_card n hn; exact Finset.mem_image.mpr ⟨ p, Finset.mem_biUnion.mpr ⟨ D, hD₁, hp₁ ⟩, rfl ⟩ ;
    exact le_trans ( Finset.card_le_card hF_card ) ( Finset.card_image_le );
  -- Bound each `(D-1).primeFactors.card = ω(D-1) ≤ 1 + Real.logb 2 x`: for `D ∈ m.divisors`, `D ∣ m` so `D ≤ m ≤ n ≤ x`... more directly `D - 1 < D ≤ x`, and `ω(k) ≤ Real.logb 2 k ≤ Real.logb 2 x` for `1 ≤ k` (since `2^{ω(k)} ≤ k`); include `+1` slack.
  have h_bound : ∀ D ∈ Nat.divisors m, (Nat.primeFactors (D - 1)).card ≤ 1 + Real.logb 2 x := by
    intro D hD
    have hD_le_x : D - 1 ≤ x := by
      by_cases hm : m = 0 <;> simp_all +decide [ Nat.dvd_iff_mod_eq_zero ];
      by_cases hF_empty : F = ∅ <;> simp_all +decide [ Finset.ext_iff ];
      · exact False.elim <| absurd ‹ ( tauCount m : ℝ ) * ( 1 + Real.logb 2 x ) < 0 › <| not_lt_of_ge <| mul_nonneg ( Nat.cast_nonneg _ ) <| add_nonneg zero_le_one <| Real.logb_nonneg ( by norm_num ) <| by linarith;
      · obtain ⟨ n, hn ⟩ := hF_empty; simp_all +decide [ F ] ;
        exact le_trans ( Nat.cast_le.mpr ( Nat.le_of_dvd ( Nat.pos_of_ne_zero hm ) ( Nat.dvd_of_mod_eq_zero hD ) ) ) ( by nlinarith [ Nat.floor_le ( show 0 ≤ x by positivity ), show ( n : ℝ ) ≤ ⌊x⌋₊ by exact_mod_cast hn.1.2, show ( n : ℝ ) ≥ 1 by exact_mod_cast hn.1.1, show ( m : ℝ ) ≤ n by exact_mod_cast hn.2.2.choose_spec.2.1.symm ▸ Nat.le_mul_of_pos_left _ hn.2.2.choose_spec.1.pos ] );
    rcases D with ( _ | _ | D ) <;> norm_num at *;
    · exact add_nonneg zero_le_one ( Real.logb_nonneg ( by norm_num ) hx );
    · have h_prime_factors_card : (Nat.primeFactors (D + 1)).card ≤ Real.logb 2 (D + 1) := by
        rw [ Real.le_logb_iff_rpow_le ] <;> norm_cast <;> try linarith;
        exact Nat.le_trans ( by simpa using Finset.prod_le_prod' fun p hp => Nat.Prime.two_le <| Nat.prime_of_mem_primeFactors hp ) <| Nat.le_of_dvd ( Nat.succ_pos _ ) <| Nat.prod_primeFactors_dvd _;
      exact le_trans h_prime_factors_card ( by linarith [ show Real.logb 2 ( D + 1 ) ≤ Real.logb 2 x from by gcongr ; linarith ] );
  -- Therefore, `F.card ≤ τ(m) * (1 + Real.logb 2 x)`.
  have h_final_bound : F.card ≤ (Nat.divisors m).card * (1 + Real.logb 2 x) := by
    refine' le_trans ( Nat.cast_le.mpr hF_card ) _;
    refine' le_trans ( Nat.cast_le.mpr <| Finset.card_biUnion_le ) _;
    simpa using Finset.sum_le_sum h_bound |> le_trans <| by simp +decide [ mul_add ] ;
  exact (not_lt_of_ge h_final_bound) hm

/-
**Small-`ω` bound.**  For fixed `2 ≤ t < T`, `NregT x t ≤ x·exp(-(c₀+1)S)`
eventually (a power saving `x^{1-1/t+o(1)}`).
-/
theorem small_t_bound (t : ℕ) (ht2 : 2 ≤ t) :
    ∀ᶠ x : ℝ in Filter.atTop, (NregT x t : ℝ) ≤ x * Real.exp (-(c₀ + 1) * Sscale x) := by
  -- For x ≥ 1, X_t(x) ≥ 0, so ⌊X_t(x)⌋₊ ∈ ℕ. Let X_t(x) := x * Real.exp (-(L - 8*S)/t). Then NregT x t ≤ ∑_{mm ∈ Finset.Icc 1 ⌊X_t(x)⌋₊} τ(mm)*(1 + Real.logb 2 x).
  have h_bound : ∀ᶠ x in Filter.atTop, ((NregT x t : ℝ) ≤
      (1 + Real.logb 2 x) * ∑ mm ∈ Finset.Icc 1 ⌊x * Real.exp (-(Real.log x - 8 * Sscale x) / t)⌋₊, (tauCount mm : ℝ)) := by
        refine' Filter.eventually_atTop.mpr ⟨ 3, fun x hx => _ ⟩;
        -- For each `n` in the `NregT x t` set, let `p := n.primeFactors.max' (nonempty since t = ω n ≥ 2 > 0)` and `mm := n / p`.
        have h_fiber : ∀ n ∈ Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (Finset.Icc 1 ⌊x⌋₊), ∃ p mm : ℕ, p.Prime ∧ n = p * mm ∧ mm ≤ ⌊x * Real.exp (-(Real.log x - 8 * Sscale x) / t)⌋₊ ∧ (∀ q ∈ n.primeFactors, q ≤ p) := by
          intro n hn
          obtain ⟨p, hp_prime, hp_div⟩ : ∃ p : ℕ, p.Prime ∧ p ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, q ≤ p := by
            have h_prime_factors : n.primeFactors.Nonempty := by
              simp +zetaDelta at *;
              contrapose! hn; interval_cases n <;> simp_all +decide ;
              unfold omegaCount; aesop;
            exact ⟨ Finset.max' _ h_prime_factors, Nat.prime_of_mem_primeFactors <| Finset.max'_mem _ h_prime_factors, Finset.max'_mem _ h_prime_factors, fun q hq => Finset.le_max' _ _ hq ⟩;
          refine' ⟨ p, n / p, hp_prime, Eq.symm ( Nat.mul_div_cancel' <| Nat.dvd_of_mem_primeFactors hp_div.1 ), _, hp_div.2 ⟩;
          -- Since $p \geq (\text{rad } n)^{1/t}$, we have $p \geq (x e^{-8S})^{1/t}$.
          have hp_ge : (p : ℝ) ≥ (x * Real.exp (-8 * Sscale x)) ^ (1 / t : ℝ) := by
            have hp_ge : (p : ℝ) ≥ (rad n) ^ (1 / t : ℝ) := by
              have hp_ge_rad : (rad n : ℝ) ≤ p ^ t := by
                have hp_ge_rad : (rad n : ℝ) ≤ ∏ q ∈ n.primeFactors, p := by
                  exact_mod_cast Finset.prod_le_prod' fun q hq => hp_div.2 q hq;
                simp_all +decide [ omegaCount ];
              exact le_trans ( Real.rpow_le_rpow ( Nat.cast_nonneg _ ) hp_ge_rad ( by positivity ) ) ( by rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( Nat.cast_nonneg _ ), mul_one_div_cancel ( by positivity ), Real.rpow_one ] );
            refine le_trans ?_ hp_ge;
            gcongr;
            have h_rad_ge : (rad n : ℝ) ≥ n * Real.exp (-4 * Sscale x) := by
              simp +zetaDelta at *;
              rw [ div_le_iff₀ ( Finset.prod_pos fun q hq => Nat.cast_pos.mpr <| Nat.pos_of_mem_primeFactors hq ) ] at hn ; rw [ Real.exp_neg ] at * ; nlinarith [ Real.exp_pos ( 4 * Sscale x ), mul_inv_cancel₀ ( ne_of_gt <| Real.exp_pos ( 4 * Sscale x ) ) ];
            refine le_trans ?_ h_rad_ge;
            refine' le_trans _ ( mul_le_mul_of_nonneg_right ( show ( n : ℝ ) ≥ x * Real.exp ( -4 * Sscale x ) from _ ) ( Real.exp_nonneg _ ) );
            · rw [ mul_assoc, ← Real.exp_add ] ; ring_nf ; norm_num;
            · grind;
          -- Since $n \leq x$, we have $n / p \leq x / p$.
          have h_div_le : (n : ℝ) / p ≤ x / (x * Real.exp (-8 * Sscale x)) ^ (1 / t : ℝ) := by
            gcongr;
            exact le_trans ( Nat.cast_le.mpr <| Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.2 ) <| Nat.floor_le <| by positivity;
          refine Nat.le_floor ?_;
          convert h_div_le.trans _ using 1;
          · rw [ Nat.cast_div ( Nat.dvd_of_mem_primeFactors hp_div.1 ) ( Nat.cast_ne_zero.mpr hp_prime.ne_zero ) ];
          · rw [ Real.rpow_def_of_pos ( by positivity ) ] ; ring_nf;
            rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp ] ; ring_nf;
            rw [ ← Real.exp_neg ] ; ring_nf ; norm_num;
        -- By `Finset.card_le_sum_card_fiberwise`, we can bound the cardinality of the set by the sum of the cardinalities of the fibers.
        have h_card_le_sum : (Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (Finset.Icc 1 ⌊x⌋₊)).card ≤ ∑ mm ∈ Finset.Icc 1 ⌊x * Real.exp (-(Real.log x - 8 * Sscale x) / t)⌋₊, (Finset.filter (fun n => SylowDivisor n ∧ ∃ p : ℕ, p.Prime ∧ n = p * mm ∧ ∀ q ∈ n.primeFactors, q ≤ p) (Finset.Icc 1 ⌊x⌋₊)).card := by
          have h_card_le_sum : Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (Finset.Icc 1 ⌊x⌋₊) ⊆ Finset.biUnion (Finset.Icc 1 ⌊x * Real.exp (-(Real.log x - 8 * Sscale x) / t)⌋₊) (fun mm => Finset.filter (fun n => SylowDivisor n ∧ ∃ p : ℕ, p.Prime ∧ n = p * mm ∧ ∀ q ∈ n.primeFactors, q ≤ p) (Finset.Icc 1 ⌊x⌋₊)) := by
            intro n hn; specialize h_fiber n hn; simp_all +decide ;
            rcases h_fiber with ⟨ p, hp, a, rfl, ha, h ⟩ ; exact ⟨ a, ⟨ Nat.pos_of_ne_zero ( by aesop_cat ), ha ⟩, p, hp, rfl, h ⟩ ;
          exact le_trans ( Finset.card_le_card h_card_le_sum ) ( Finset.card_biUnion_le );
        refine' le_trans ( Nat.cast_le.mpr h_card_le_sum ) _;
        rw [ Nat.cast_sum, Finset.mul_sum _ _ _ ];
        apply Finset.sum_le_sum; intro mm hmm
        simpa [mul_comm] using one_prime_fiber x (by linarith) mm

  -- Now `τ(mm) = dk 2 mm` (divisors = ordered pairs), and by `dk_sum_le X_t (…) 2 (…)`, `∑_{mm ≤ ⌊X_t⌋₊} dk 2 mm ≤ X_t*(1 + Real.log X_t)`.
  have h_sum_bound : ∀ᶠ x in Filter.atTop, ((NregT x t : ℝ) ≤
      (1 + Real.logb 2 x) * (x * Real.exp (-(Real.log x - 8 * Sscale x) / t)) * (1 + Real.log (x * Real.exp (-(Real.log x - 8 * Sscale x) / t))) ) := by
        have h_sum_bound : ∀ᶠ x in Filter.atTop, (∑ mm ∈ Finset.Icc 1 ⌊x * Real.exp (-(Real.log x - 8 * Sscale x) / t)⌋₊, (tauCount mm : ℝ)) ≤
            (x * Real.exp (-(Real.log x - 8 * Sscale x) / t)) * (1 + Real.log (x * Real.exp (-(Real.log x - 8 * Sscale x) / t))) := by
              have h_sum_bound : ∀ X : ℝ, 1 ≤ X → ∑ mm ∈ Finset.Icc 1 ⌊X⌋₊, (tauCount mm : ℝ) ≤ X * (1 + Real.log X) := by
                intro X hX;
                convert dk_sum_le X hX 2 ( by norm_num ) using 1;
                · refine' Finset.sum_congr rfl fun n hn => _;
                  refine' congr_arg _ ( Finset.card_bij ( fun x hx => fun i => if i = 0 then x else n / x ) _ _ _ ) <;> simp +decide;
                  · exact fun a ha hn => ⟨ ⟨ ⟨ ha, hn ⟩, Nat.div_dvd_of_dvd ha, hn ⟩, Nat.mul_div_cancel' ha ⟩;
                  · intro a₁ ha₁ hn a₂ ha₂ hn' h; have := congr_fun h 0; have := congr_fun h 1; aesop;
                  · intro b hb₁ hb₂ hb₃ hb₄ hb₅; use b 0; simp_all +decide [ funext_iff, Fin.forall_fin_two ] ;
                    rw [ Nat.div_eq_of_eq_mul_left ] <;> nlinarith [ Nat.pos_of_dvd_of_pos hb₁ hn.1 ];
                · norm_num;
              have h_exp_bound : Filter.Tendsto (fun x => x * Real.exp (-(Real.log x - 8 * Sscale x) / t)) Filter.atTop Filter.atTop := by
                -- We can simplify the expression inside the exponential further by noting that $Sscale x = \sqrt{\log x} \log \log x$.
                have h_simplify'' : Filter.Tendsto (fun x => Real.exp (-(Real.log x - 8 * Real.sqrt (Real.log x) * Real.log (Real.log x)) / t + Real.log x)) Filter.atTop Filter.atTop := by
                  refine' Real.tendsto_exp_atTop.comp _;
                  have h_simplify'' : Filter.Tendsto (fun x => (8 * Real.sqrt (Real.log x) * Real.log (Real.log x)) / t + (1 - 1 / t) * Real.log x) Filter.atTop Filter.atTop := by
                    have h_simplify'' : Filter.Tendsto (fun x => (1 - 1 / t) * Real.log x) Filter.atTop Filter.atTop := by
                      exact Filter.Tendsto.const_mul_atTop ( sub_pos.mpr <| by rw [ div_lt_iff₀ ] <;> norm_cast <;> linarith ) <| Real.tendsto_log_atTop;
                    refine' Filter.tendsto_atTop_mono' _ _ h_simplify'';
                    filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using le_add_of_nonneg_left <| div_nonneg ( mul_nonneg ( mul_nonneg ( by norm_num ) <| Real.sqrt_nonneg _ ) <| Real.log_nonneg <| by rw [ Real.le_log_iff_exp_le <| by positivity ] ; linarith [ Real.add_one_le_exp 1 ] ) <| by positivity;
                  convert h_simplify'' using 2 ; ring;
                refine h_simplify''.congr' ?_;
                filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ show Sscale x = Real.sqrt ( Real.log x ) * Real.log ( Real.log x ) by rfl ] ; rw [ Real.exp_add, Real.exp_log ( by positivity ) ] ; ring_nf;
              filter_upwards [ h_exp_bound.eventually_ge_atTop 1 ] with x hx using h_sum_bound _ hx;
        filter_upwards [ h_bound, h_sum_bound, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃ using le_trans hx₁ <| by simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left hx₂ <| add_nonneg zero_le_one <| Real.logb_nonneg one_lt_two <| by linarith;
  -- It remains to show `4L² * exp(-(L - 8S)/t) ≤ exp(-(c₀+1)*S)` eventually.
  have h_exp_bound : Filter.Tendsto (fun x => Real.log (4 * (Real.log x) ^ 2) + (c₀ + 1) * Sscale x - (Real.log x - 8 * Sscale x) / t) Filter.atTop Filter.atBot := by
    -- We'll use the fact that $Sscale x = \sqrt{\log x} \log \log x$ grows slower than $\log x$.
    have h_Sscale_growth : Filter.Tendsto (fun x => Sscale x / Real.log x) Filter.atTop (nhds 0) := by
      -- We can simplify the expression inside the limit.
      suffices h_simplify : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x) * Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) by
        exact h_simplify;
      -- Let $y = \log x$, therefore the expression becomes $\frac{\sqrt{y} \log y}{y} = \frac{\log y}{\sqrt{y}}$.
      suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
        have := h_log_y.comp ( Real.tendsto_log_atTop );
        refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ Function.comp_apply, div_eq_mul_inv ] ; rw [ ← Real.sqrt_div_self ] ; ring );
      -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
      suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
        have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
        refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
      -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
      suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
        exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
      norm_num;
      exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
    -- We can factor out $Real.log x$ from the expression.
    suffices h_factor : Filter.Tendsto (fun x => Real.log x * (Real.log (4 * (Real.log x) ^ 2) / Real.log x + (c₀ + 1) * (Sscale x / Real.log x) - (1 - 8 * (Sscale x / Real.log x)) / t)) Filter.atTop Filter.atBot by
      refine h_factor.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx;
      field_simp;
      rw [ mul_sub, mul_div_cancel₀ _ ( ne_of_gt ( Real.log_pos hx ) ) ] ; ring_nf;
      simpa [ mul_comm, ne_of_gt ( Real.log_pos hx ) ] using by ring;
    -- We'll use the fact that $Real.log (4 * (Real.log x) ^ 2) / Real.log x$ tends to $0$ as $x$ tends to infinity.
    have h_log_term : Filter.Tendsto (fun x => Real.log (4 * (Real.log x) ^ 2) / Real.log x) Filter.atTop (nhds 0) := by
      -- We can simplify the expression inside the limit further by separating the terms.
      suffices h_simplify'' : Filter.Tendsto (fun x => Real.log 4 / Real.log x + 2 * Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) by
        refine h_simplify''.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ Real.log_mul ( by positivity ) ( by exact ne_of_gt ( sq_pos_of_pos ( Real.log_pos hx ) ) ), Real.log_pow ] ; ring );
      -- We'll use the fact that $\frac{\log(\log x)}{\log x}$ tends to $0$ as $x$ tends to infinity.
      have h_log_log : Filter.Tendsto (fun x => Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) := by
        -- Let $y = \log x$, therefore the expression becomes $\frac{\log y}{y}$.
        suffices h_log_y : Filter.Tendsto (fun y => Real.log y / y) Filter.atTop (nhds 0) by
          exact h_log_y.comp ( Real.tendsto_log_atTop );
        -- Let $z = \frac{1}{y}$, therefore the expression becomes $\frac{\log (1/z)}{1/z} = -z \log z$.
        suffices h_log_z : Filter.Tendsto (fun z => -z * Real.log z) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
          exact h_log_z.congr ( by simp +contextual [ div_eq_inv_mul ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      simpa [ mul_div_assoc ] using Filter.Tendsto.add ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop ) ) ( h_log_log.const_mul 2 );
    apply Filter.Tendsto.atTop_mul_neg;
    exact show ( 0 + ( c₀ + 1 ) * 0 - ( 1 - 8 * 0 ) / t : ℝ ) < 0 from by norm_num; positivity;
    · exact Real.tendsto_log_atTop;
    · exact Filter.Tendsto.sub ( Filter.Tendsto.add h_log_term ( tendsto_const_nhds.mul h_Sscale_growth ) ) ( Filter.Tendsto.div_const ( tendsto_const_nhds.sub ( tendsto_const_nhds.mul h_Sscale_growth ) ) _ );
  -- Conclude via a `Tendsto ... atBot`/eventually argument (e.g. show `(L-8S)/t - Real.log(4L²) - (c₀+1)S → atTop`).
  have h_final : ∀ᶠ x in Filter.atTop, (1 + Real.logb 2 x) * (1 + Real.log (x * Real.exp (-(Real.log x - 8 * Sscale x) / t))) ≤ 4 * (Real.log x) ^ 2 := by
    have h_final : ∀ᶠ x in Filter.atTop, (1 + Real.logb 2 x) ≤ 2 * Real.log x ∧ (1 + Real.log (x * Real.exp (-(Real.log x - 8 * Sscale x) / t))) ≤ 2 * Real.log x := by
      have h_final : ∀ᶠ x in Filter.atTop, (1 + Real.logb 2 x) ≤ 2 * Real.log x := by
        norm_num [ Real.logb ];
        field_simp;
        exact ⟨ Real.exp 2, fun x hx => by nlinarith [ Real.add_one_le_exp 2, Real.log_exp 2, Real.log_le_log ( by positivity ) hx, Real.log_pos one_lt_two, mul_le_mul_of_nonneg_right ( Real.log_two_gt_d9.le ) ( Real.log_nonneg ( show 1 ≤ x by linarith [ Real.add_one_le_exp 2, Real.log_exp 2, Real.log_le_log ( by positivity ) hx ] ) ) ] ⟩;
      have h_final : ∀ᶠ x in Filter.atTop, Real.log (x * Real.exp (-(Real.log x - 8 * Sscale x) / t)) ≤ Real.log x := by
        have h_final : ∀ᶠ x in Filter.atTop, -(Real.log x - 8 * Sscale x) / t ≤ 0 := by
          have h_final : Filter.Tendsto (fun x => (8 * Sscale x) / Real.log x) Filter.atTop (nhds 0) := by
            have h_final : Filter.Tendsto (fun x => Real.sqrt (Real.log x) * Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) := by
              have h_final : Filter.Tendsto (fun x => Real.log (Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
                have h_final : Filter.Tendsto (fun x => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
                  -- Let $y = \sqrt{x}$, so we can rewrite the limit as $\lim_{y \to \infty} \frac{\log(y^2)}{y}$.
                  suffices h_log_y : Filter.Tendsto (fun y => Real.log (y^2) / y) Filter.atTop (nhds 0) by
                    have := h_log_y.comp ( show Filter.Tendsto ( fun x : ℝ => Real.sqrt x ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
                    exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.sq_sqrt hx.le ] );
                  -- Let $z = \frac{1}{y}$, so we can rewrite the limit as $\lim_{z \to 0^+} 2z \log(1/z)$.
                  suffices h_log_z : Filter.Tendsto (fun z => 2 * z * Real.log (1 / z)) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
                    exact h_log_z.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
                  norm_num +zetaDelta at *;
                  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
                exact h_final.comp ( Real.tendsto_log_atTop );
              grind +splitImp;
            convert h_final.const_mul 8 using 2 <;> norm_num [ Sscale ] ; ring;
          filter_upwards [ h_final.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ using by rw [ div_le_iff₀ <| by positivity ] ; nlinarith [ Real.log_pos hx₂, mul_div_cancel₀ ( 8 * Sscale x ) <| ne_of_gt <| Real.log_pos hx₂ ] ;
        filter_upwards [ h_final, Filter.eventually_gt_atTop 0 ] with x hx₁ hx₂ using Real.log_le_log ( by positivity ) ( by nlinarith [ Real.exp_le_one_iff.mpr hx₁ ] );
      filter_upwards [ ‹∀ᶠ x in atTop, 1 + Real.logb 2 x ≤ 2 * Real.log x›, h_final, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ hx₃ using ⟨ hx₁, by linarith [ Real.log_exp 1, Real.log_le_log ( by positivity ) hx₃.le ] ⟩;
    filter_upwards [ h_final, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ using by nlinarith [ show 0 ≤ 1 + Real.logb 2 x from add_nonneg zero_le_one ( Real.logb_nonneg ( by norm_num ) ( by linarith ) ) ] ;
  filter_upwards [ h_sum_bound, h_final, h_exp_bound.eventually ( Filter.eventually_lt_atBot 0 ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃ hx₄;
  refine le_trans hx₁ ?_;
  refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| show - ( c₀ + 1 ) * Sscale x ≥ Real.log ( 4 * Real.log x ^ 2 ) - ( Real.log x - 8 * Sscale x ) / t by linarith ) <| by positivity );
  convert mul_le_mul_of_nonneg_left hx₂ ( show 0 ≤ x * Real.exp ( - ( Real.log x - 8 * Sscale x ) / t ) by positivity ) using 1 ; ring;
  rw [ Real.exp_sub, Real.exp_log ( by exact mul_pos zero_lt_four ( sq_pos_of_pos ( Real.log_pos hx₄ ) ) ) ] ; ring_nf;
  rw [ ← Real.exp_neg ] ; ring_nf

/-
**Low-range fiber reduction.**  Mirroring `comp_fiber` but for the low range
`T ≤ t ≤ δ√L` (with `T` the weighted initial segment threshold) and summing over the
unrestricted range of `m ≤ x·e^{-M_t}` with `M_t = (1-η)²·L·log t/(2t log2)`.
-/
set_option maxHeartbeats 1600000 in
theorem low_fiber (η δ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (_hδ : 0 < δ) :
    ∃ (Cfib : ℝ) (T : ℕ), 0 < Cfib ∧ 3 ≤ T ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      (T : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤
        Real.exp (Cfib * ((Real.log (t + 2)) ^ 2
            + Real.log (t + 2) * Real.log (Real.log (3 * x))))
        * ∑ m ∈ (Finset.Icc 1 ⌊x * Real.exp
              (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊),
          (tauCount m : ℝ) ^ (Ht t) := by
  obtain ⟨Cfib, Q, hpos, hsq, hdvd, hom, hfiber, hprefix⟩ := canonical_compression_exists;
  refine' ⟨ Cfib, hprefix η hη |> Classical.choose |> Nat.max 3, hpos, _, _ ⟩;
  · exact le_max_left _ _;
  · obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, 3 ≤ x ∧ 1 ≤ Real.log x ∧ 8 * Sscale x ≤ η * Real.log x := by
      have h_Sscale_log : Filter.Tendsto (fun x : ℝ => Sscale x / Real.log x) Filter.atTop (nhds 0) := by
        unfold Sscale;
        -- Let $y = \log x$, therefore the expression becomes $\frac{\sqrt{y} \log y}{y} = \frac{\log y}{\sqrt{y}}$.
        suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
          convert h_log_y.comp ( Real.tendsto_log_atTop ) using 2 ; norm_num ; ring_nf;
          rw [ ← Real.sqrt_div_self ] ; ring;
        -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
        suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
          have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop ( Filter.atTop ) by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
        -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
        suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      have := h_Sscale_log.eventually ( gt_mem_nhds <| show 0 < η / 8 by positivity );
      rw [ Filter.eventually_atTop ] at this; rcases this with ⟨ X₀, hX₀ ⟩ ; exact ⟨ Max.max X₀ 3, fun x hx => ⟨ by linarith [ le_max_right X₀ 3 ], by rw [ Real.le_log_iff_exp_le ( by linarith [ le_max_right X₀ 3 ] ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith [ le_max_right X₀ 3 ] ), by have := hX₀ x ( le_trans ( le_max_left X₀ 3 ) hx ) ; rw [ div_lt_iff₀ ( Real.log_pos <| by linarith [ le_max_right X₀ 3 ] ) ] at this; linarith ⟩ ⟩ ;
    filter_upwards [ Filter.eventually_ge_atTop X₀ ] with x hx t ht₁ ht₂;
    -- For each $n$ in the $NregT$ set, we have $log(Q n) \geq M_t$.
    have h_log_Q_ge_Mt : ∀ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))), Real.log (Q n) ≥ ((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)) := by
      intro n hn
      have h_log_rad : Real.log (rad n) ≥ (1 - η) * Real.log x := by
        have h_log_rad : (n : ℝ) / (rad n : ℝ) ≤ Real.exp (4 * Sscale x) := by
          grind;
        have h_log_rad : (rad n : ℝ) ≥ (n : ℝ) / Real.exp (4 * Sscale x) := by
          rw [ ge_iff_le, div_le_iff₀ ] <;> norm_num at *;
          · rwa [ ← div_le_iff₀' ( Finset.prod_pos fun p hp => Nat.cast_pos.mpr <| Nat.pos_of_mem_primeFactors hp ) ];
          · positivity;
        have h_log_rad : Real.log (rad n) ≥ Real.log (n : ℝ) - 4 * Sscale x := by
          have h_log_rad : Real.log (rad n) ≥ Real.log (n / Real.exp (4 * Sscale x)) := by
            exact Real.log_le_log ( div_pos ( Nat.cast_pos.mpr ( Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.1 ) ) ( Real.exp_pos _ ) ) h_log_rad;
          rwa [ Real.log_div ( by norm_cast; linarith [ Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) ] ) ( by positivity ), Real.log_exp ] at h_log_rad;
        have h_log_n : Real.log (n : ℝ) ≥ Real.log x - 4 * Sscale x := by
          have h_log_n : (n : ℝ) ≥ x * Real.exp (-4 * Sscale x) := by
            grind;
          have h_log_n : Real.log (n : ℝ) ≥ Real.log (x * Real.exp (-4 * Sscale x)) := by
            exact Real.log_le_log ( mul_pos ( by linarith [ hX₀ x hx ] ) ( Real.exp_pos _ ) ) h_log_n;
          rw [ Real.log_mul ( by linarith [ hX₀ x hx ] ) ( by positivity ), Real.log_exp ] at h_log_n ; linarith;
        linarith [ hX₀ x hx ]
      have h_log_Q : Real.log (Q n) ≥ (1 - η) / (2 * Real.log 2) * Real.log (rad n) * Real.log t / t := by
        have := Classical.choose_spec ( hprefix η hη ) n ( by
          exact Finset.mem_filter.mp hn |>.2.1 ) ( by
          norm_num +zetaDelta at *;
          linarith );
        aesop;
      refine le_trans ?_ h_log_Q;
      convert mul_le_mul_of_nonneg_right h_log_rad ( show 0 ≤ ( 1 - η ) * Real.log t / ( 2 * t * Real.log 2 ) by exact div_nonneg ( mul_nonneg ( sub_nonneg.2 <| by linarith ) <| Real.log_nonneg <| Nat.one_le_cast.2 <| by linarith [ show t ≥ 1 by exact Nat.one_le_iff_ne_zero.2 <| by rintro rfl; norm_num at ht₁ ] ) <| by positivity ) using 1 ; ring;
      ring;
    -- For each $n$ in the $NregT$ set, we have $n / Q n \leq \lfloor x \cdot e^{-M_t} \rfloor$.
    have h_n_div_Q_le_floor : ∀ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * Real.exp (-4 * Sscale x)) ∧ ¬(Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))), n / Q n ≤ ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊ := by
      intro n hn
      have h_n_div_Q_le_floor : (n : ℝ) / Q n ≤ x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))) := by
        have h_n_div_Q_le_floor : (n : ℝ) ≤ x := by
          exact le_trans ( Nat.cast_le.mpr <| Finset.mem_Icc.mp ( Finset.mem_filter.mp hn |>.1 ) |>.2 ) <| Nat.floor_le <| by linarith [ hX₀ x hx ] ;
        have h_n_div_Q_le_floor : (n : ℝ) / Q n ≤ x * Real.exp (-Real.log (Q n)) := by
          rw [ Real.exp_neg, Real.exp_log ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <| by
            exact Nat.ne_of_gt ( Nat.pos_of_ne_zero fun h => by simpa [ h ] using hsq n ) ) ];
          exact mul_le_mul_of_nonneg_right h_n_div_Q_le_floor <| inv_nonneg.2 <| Nat.cast_nonneg _;
        exact h_n_div_Q_le_floor.trans ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| neg_le_neg <| h_log_Q_ge_Mt n hn ) <| by linarith [ hX₀ x hx ] );
      exact Nat.le_floor <| by simpa using h_n_div_Q_le_floor.trans' <| Nat.cast_div_le ..;
    have h_card_le_sum : (NregT x t : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊, (Finset.filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ n / Q n = m) (Finset.Icc 1 ⌊x⌋₊)).card := by
      refine' mod_cast le_trans _ ( Finset.card_biUnion_le );
      refine Finset.card_mono ?_;
      intro n hn; simp_all +decide ;
      refine' Nat.div_pos _ ( Nat.pos_of_dvd_of_pos ( hdvd n hn.2.1 ( by linarith ) ) hn.1.1 );
      exact Nat.le_of_dvd hn.1.1 ( hdvd n hn.2.1 ( by linarith ) );
    refine le_trans h_card_le_sum ?_;
    push_cast [ Finset.mul_sum _ _ _ ];
    apply Finset.sum_le_sum; intro m hm
    convert hfiber x ( hX₀ x hx |>.1 ) t ( by norm_cast at *; linarith [ Nat.le_max_left 3 ( Classical.choose ( hprefix η hη ) ), Nat.le_max_right 3 ( Classical.choose ( hprefix η hη ) ) ] ) m using 1 <;> first | rfl | ring

/-
Lower bound on the compression exponent `M_t` in the low range: for any
`κ < (1-η)²/(4δ log 2)`, eventually `κ·S ≤ M_t` for `3 ≤ t ≤ δ√L`.
-/
theorem low_Mt_ge (η δ κ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (hδ : 0 < δ)
    (hκ : κ < (1 - η) ^ 2 / (4 * δ * Real.log 2)) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      (3 : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * Real.sqrt (Real.log x) →
      κ * Sscale x ≤ (1 - η) ^ 2 * Real.log x * Real.log t / (2 * (t : ℝ) * Real.log 2) := by
  -- Let L := Real.log x and S := Sscale x := Real.sqrt L·log L.
  set Lx := fun x : ℝ => Real.log x
  set Sx := fun x : ℝ => Real.sqrt (Lx x) * Real.log (Lx x);
  -- For x large enough that δ √L ≥ 3 ≥ e, both t and δ √L lie in [e, ∞) with t ≤ δ √L.
  have h_t_bound : ∀ᶠ x in Filter.atTop, ∀ t : ℕ, 3 ≤ (t : ℝ) → (t : ℝ) ≤ δ * Real.sqrt (Lx x) →
      Real.log t / t ≥ Real.log (δ * Real.sqrt (Lx x)) / (δ * Real.sqrt (Lx x)) := by
        -- The function $f(s) = \frac{\log s}{s}$ is antitone on $[e, \infty)$.
        have h_antitone : ∀ s t : ℝ, Real.exp 1 ≤ s → s ≤ t → Real.log s / s ≥ Real.log t / t := by
          intros s t hs ht
          have h_deriv_neg : ∀ s : ℝ, Real.exp 1 < s → deriv (fun s => Real.log s / s) s < 0 := by
            intro s hs; norm_num [ show s ≠ 0 by linarith [ Real.exp_pos 1 ] ];
            exact div_neg_of_neg_of_pos ( by linarith [ Real.log_exp 1, Real.log_lt_log ( by positivity ) hs ] ) ( sq_pos_of_pos ( by linarith [ Real.exp_pos 1 ] ) );
          by_contra h_contra;
          have := exists_deriv_eq_slope ( f := fun s => Real.log s / s ) ( show s < t from ht.lt_of_ne ( by rintro rfl; linarith ) ) ; norm_num at *;
          exact absurd ( this ( by exact continuousOn_of_forall_continuousAt fun x hx => DifferentiableAt.continuousAt ( by exact DifferentiableAt.div ( Real.differentiableAt_log ( by linarith [ hx.1, Real.exp_pos 1 ] ) ) differentiableAt_id ( by linarith [ hx.1, Real.exp_pos 1 ] ) ) ) ( by exact fun x hx => DifferentiableAt.differentiableWithinAt ( by exact DifferentiableAt.div ( Real.differentiableAt_log ( by linarith [ hx.1, Real.exp_pos 1 ] ) ) differentiableAt_id ( by linarith [ hx.1, Real.exp_pos 1 ] ) ) ) ) ( by rintro ⟨ c, ⟨ hsc, hct ⟩, hcd ⟩ ; have := h_deriv_neg c ( by linarith ) ; rw [ hcd, div_lt_iff₀ ] at this <;> linarith );
        -- Choose x large enough so that δ * Real.sqrt (Lx x) ≥ e.
        obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, δ * Real.sqrt (Lx x) ≥ Real.exp 1 := by
          have h_sqrt_log : Filter.Tendsto (fun x => δ * Real.sqrt (Lx x)) Filter.atTop Filter.atTop := by
            exact Filter.Tendsto.const_mul_atTop hδ ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop );
          exact Filter.eventually_atTop.mp ( h_sqrt_log.eventually_ge_atTop ( Real.exp 1 ) );
        filter_upwards [ Filter.eventually_ge_atTop X₀ ] with x hx t ht₁ ht₂ using h_antitone _ _ ( show Real.exp 1 ≤ ( t : ℝ ) by exact le_trans ( Real.exp_one_lt_d9.le ) ( by norm_num; linarith ) ) ht₂;
  -- Hence `M_t ≥ ((1-η)²·L/(2·log2)) · Real.log (δ√L)/(δ√L) =: M_min(x)`.
  have h_M_min : ∀ᶠ x in Filter.atTop, ∀ t : ℕ, 3 ≤ (t : ℝ) → (t : ℝ) ≤ δ * Real.sqrt (Lx x) →
      (1 - η) ^ 2 * Lx x * Real.log t / (2 * t * Real.log 2) ≥ (1 - η) ^ 2 * Lx x * Real.log (δ * Real.sqrt (Lx x)) / (2 * δ * Real.sqrt (Lx x) * Real.log 2) := by
        filter_upwards [ h_t_bound, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂;
        intro t ht₁ ht₂; specialize hx₁ t ht₁ ht₂; rw [ ge_iff_le ] at *; rw [ div_le_div_iff₀ ] at * <;> try positivity;
        · convert mul_le_mul_of_nonneg_left hx₁ ( show 0 ≤ ( 1 - η ) ^ 2 * Lx x * ( 2 * Real.log 2 ) by exact mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( Real.log_nonneg hx₂.le ) ) ( by positivity ) ) using 1 <;> ring;
        · exact lt_of_lt_of_le ( by positivity ) ht₂;
        · exact mul_pos ( mul_pos ( mul_pos two_pos hδ ) ( Real.sqrt_pos.mpr ( Real.log_pos hx₂ ) ) ) ( Real.log_pos one_lt_two );
  -- Now `M_min(x)/S = (1-η)²/(4δ log2)·(1 + 2 Real.log δ / Real.log L)`, which tends to `(1-η)²/(4δ log2) > κ` as `x → ∞`.
  have h_M_min_div_S : Filter.Tendsto (fun x => (1 - η) ^ 2 * Lx x * Real.log (δ * Real.sqrt (Lx x)) / (2 * δ * Real.sqrt (Lx x) * Real.log 2) / Sx x) Filter.atTop (nhds ((1 - η) ^ 2 / (4 * δ * Real.log 2))) := by
    -- Simplify the expression inside the limit.
    suffices h_simplify : Filter.Tendsto (fun x => (1 - η) ^ 2 * Real.log (δ * Real.sqrt (Lx x)) / (2 * δ * Real.log 2 * Real.log (Lx x))) Filter.atTop (nhds ((1 - η) ^ 2 / (4 * δ * Real.log 2))) by
      refine h_simplify.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂;
      rw [ div_div, div_eq_div_iff ] <;> ring_nf!;
      · rw [ Real.sq_sqrt ( Real.log_nonneg hx₁.le ) ] ; ring;
      · exact mul_ne_zero ( mul_ne_zero ( mul_ne_zero hδ.ne' ( by positivity ) ) ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) ) ) ) two_ne_zero;
      · exact mul_ne_zero ( mul_ne_zero ( mul_ne_zero ( mul_ne_zero hδ.ne' ( pow_ne_zero 2 ( Real.sqrt_ne_zero'.mpr ( Real.log_pos hx₁ ) ) ) ) ( by positivity ) ) ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) ) ) ) two_ne_zero;
    -- We can simplify the expression inside the limit further.
    suffices h_simplify' : Filter.Tendsto (fun x => (Real.log δ + (1 / 2) * Real.log (Lx x)) / Real.log (Lx x)) Filter.atTop (nhds (1 / 2)) by
      convert h_simplify'.const_mul ( ( 1 - η ) ^ 2 / ( 2 * δ * Real.log 2 ) ) |> Filter.Tendsto.congr' _ using 2 <;> norm_num;
      · ring;
      · filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ Real.log_mul ( by positivity ) ( by exact ne_of_gt ( Real.sqrt_pos.mpr ( Real.log_pos hx ) ) ), Real.log_sqrt ( Real.log_nonneg hx.le ) ] ; ring;
    ring_nf;
    exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.mul ( tendsto_inv_atTop_zero.comp ( Real.tendsto_log_atTop.comp ( Real.tendsto_log_atTop ) ) ) ) ( Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) ) ) ] ) tendsto_const_nhds ) ) ( by norm_num );
  filter_upwards [ h_M_min_div_S.eventually ( lt_mem_nhds hκ ), h_M_min, Filter.eventually_gt_atTop ( Real.exp 1 ), Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂ hx₃ hx₄;
  intro t ht₁ ht₂; rw [ lt_div_iff₀ ] at hx₁;
  · exact le_trans hx₁.le ( hx₂ t ht₁ ht₂ );
  · exact mul_pos ( Real.sqrt_pos.mpr ( Real.log_pos hx₄ ) ) ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) )

/-
Upper bound on the lower-order terms `E + (K-1)·log(1+log x)` in the low range:
for any `ρ > 0`, eventually `≤ ρ·S` for `t ≤ δ√L` (here `K = ⌈2^{H_t}⌉`).
-/
theorem low_EP_small (δ ρ Cfib : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hCfib : 0 ≤ Cfib) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      (t : ℝ) ≤ δ * Real.sqrt (Real.log x) →
      Cfib * ((Real.log (t + 2)) ^ 2 + Real.log (t + 2) * Real.log (Real.log (3 * x)))
        + (((⌈(2 : ℝ) ^ (Ht t)⌉₊ - 1 : ℕ) : ℝ)) * Real.log (1 + Real.log x)
        ≤ ρ * Sscale x := by
  -- By combining the bounds on `U(x)` and `Sscale x`, we can conclude the proof.
  have h_U_le_rho_S : ∀ᶠ x in Filter.atTop, Cfib * ((Real.log (δ * Real.sqrt (Real.log x) + 2)) ^ 2 + Real.log (δ * Real.sqrt (Real.log x) + 2) * Real.log (Real.log (3 * x))) + 16 * Real.sqrt (δ * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x) ≤ ρ * Sscale x := by
    -- Let $L = \log x$ and $L2 = \log (\log x)$. We need to show that $U(x)/Sscale(x) \to 0$ as $x \to \infty$.
    suffices h_lim : Filter.Tendsto (fun x : ℝ => (Cfib * ((Real.log (δ * Real.sqrt (Real.log x) + 2)) ^ 2 + Real.log (δ * Real.sqrt (Real.log x) + 2) * Real.log (Real.log (3 * x))) + 16 * Real.sqrt (δ * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x)) / Sscale x) Filter.atTop (nhds 0) by
      filter_upwards [ h_lim.eventually ( gt_mem_nhds <| show 0 < ρ by positivity ), Filter.eventually_gt_atTop 3 ] with x hx₁ hx₂;
      rw [ div_lt_iff₀ ] at hx₁ <;> norm_num [ Sscale ] at *;
      · linarith;
      · exact mul_pos ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith ) ) ) ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ( by linarith ) ] ; exact Real.exp_one_lt_d9.trans_le ( by norm_num; linarith ) ) );
    -- We'll use the fact that if the denominator grows faster than the numerator, the limit will be zero.
    have h_lim : Filter.Tendsto (fun x : ℝ => (Real.log (δ * Real.sqrt (Real.log x) + 2)) ^ 2 / Sscale x) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x : ℝ => (Real.log (δ * Real.sqrt (Real.log x) + 2)) * Real.log (Real.log (3 * x)) / Sscale x) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x : ℝ => Real.sqrt (δ * Real.sqrt (Real.log x) + 2) * Real.log (1 + Real.log x) / Sscale x) Filter.atTop (nhds 0) := by
      refine' ⟨ _, _, _ ⟩;
      · -- We'll use the fact that $\log(\delta \sqrt{\log x} + 2) \sim \frac{1}{2} \log \log x$ as $x \to \infty$.
        have h_log : Filter.Tendsto (fun x : ℝ => Real.log (δ * Real.sqrt (Real.log x) + 2) / Real.log (Real.log x)) Filter.atTop (nhds (1 / 2)) := by
          -- We can use the fact that $\log(\delta \sqrt{\log x} + 2) = \log(\sqrt{\log x}) + \log(\delta + \frac{2}{\sqrt{\log x}})$.
          suffices h_log_split : Filter.Tendsto (fun x : ℝ => (Real.log (Real.sqrt (Real.log x)) + Real.log (δ + 2 / Real.sqrt (Real.log x))) / Real.log (Real.log x)) Filter.atTop (nhds (1 / 2)) by
            refine h_log_split.congr' ?_;
            filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ ← Real.log_mul ( by exact ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos hx ) ( by positivity ), mul_add, mul_div_cancel₀ _ <| ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos hx ] ; ring_nf;
          rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ Real.log_sqrt ( Real.log_nonneg hx.le ) ] ) ] ; ring_nf ; norm_num;
          exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith ) ) ) ] ) ) ( Filter.Tendsto.mul ( Filter.Tendsto.log ( tendsto_const_nhds.add ( Filter.Tendsto.mul ( tendsto_inv_atTop_zero.comp ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) ) tendsto_const_nhds ) ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop ) ) <| by norm_num;
        -- We can rewrite the limit expression using the fact that $\log(\delta \sqrt{\log x} + 2) \sim \frac{1}{2} \log \log x$.
        have h_rewrite : Filter.Tendsto (fun x : ℝ => (Real.log (δ * Real.sqrt (Real.log x) + 2) / Real.log (Real.log x)) ^ 2 * (Real.log (Real.log x) / Real.sqrt (Real.log x))) Filter.atTop (nhds 0) := by
          have h_rewrite : Filter.Tendsto (fun x : ℝ => (Real.log (Real.log x) / Real.sqrt (Real.log x))) Filter.atTop (nhds 0) := by
            -- Let $y = \log x$, therefore the expression becomes $\frac{\log y}{\sqrt{y}}$.
            suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
              exact h_log_y.comp ( Real.tendsto_log_atTop );
            -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
            suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
              have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
              refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
            -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
            suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
              exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
          simpa using Filter.Tendsto.mul ( h_log.pow 2 ) h_rewrite;
        convert h_rewrite using 2 ; norm_num [ Sscale ] ; ring_nf;
        grind;
      · -- We'll use the fact that $\log(\delta \sqrt{\log x} + 2) \sim \frac{1}{2} \log \log x$ and $\log(\log(3x)) \sim \log \log x$ as $x \to \infty$.
        have h_log_approx : Filter.Tendsto (fun x : ℝ => Real.log (δ * Real.sqrt (Real.log x) + 2) / Real.log (Real.log x)) Filter.atTop (nhds (1 / 2)) ∧ Filter.Tendsto (fun x : ℝ => Real.log (Real.log (3 * x)) / Real.log (Real.log x)) Filter.atTop (nhds 1) := by
          constructor;
          · -- We can use the fact that $\log(\delta \sqrt{\log x} + 2) = \log(\sqrt{\log x}) + \log(\delta + \frac{2}{\sqrt{\log x}})$.
            suffices h_log_split : Filter.Tendsto (fun x : ℝ => (Real.log (Real.sqrt (Real.log x)) + Real.log (δ + 2 / Real.sqrt (Real.log x))) / Real.log (Real.log x)) Filter.atTop (nhds (1 / 2)) by
              refine h_log_split.congr' ?_;
              filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ ← Real.log_mul ( by exact ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos hx ) ( by positivity ), mul_add, mul_div_cancel₀ _ <| ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos hx ] ; ring_nf;
            rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ Real.log_sqrt ( Real.log_nonneg hx.le ) ] ) ] ; ring_nf ; norm_num;
            exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith ) ) ) ] ) ) ( Filter.Tendsto.mul ( Filter.Tendsto.log ( tendsto_const_nhds.add ( Filter.Tendsto.mul ( tendsto_inv_atTop_zero.comp ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) ) tendsto_const_nhds ) ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop ) ) <| by norm_num;
          · -- We can use the fact that $\log(3x) = \log 3 + \log x$ to simplify the expression.
            suffices h_log_simplified : Filter.Tendsto (fun x : ℝ => Real.log (Real.log 3 + Real.log x) / Real.log (Real.log x)) Filter.atTop (nhds 1) by
              refine h_log_simplified.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Real.log_mul ( by positivity ) ( by positivity ) ] );
            -- We can use the fact that $\log(\log 3 + \log x) = \log(\log x) + \log(1 + \frac{\log 3}{\log x})$.
            suffices h_log_simplified : Filter.Tendsto (fun x : ℝ => (Real.log (Real.log x) + Real.log (1 + Real.log 3 / Real.log x)) / Real.log (Real.log x)) Filter.atTop (nhds 1) by
              refine h_log_simplified.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ one_add_div ( ne_of_gt <| Real.log_pos hx ), Real.log_div ( by linarith [ Real.log_pos hx, Real.log_pos ( show ( 3 : ℝ ) > 1 by norm_num ) ] ) ( by linarith [ Real.log_pos hx, Real.log_pos ( show ( 3 : ℝ ) > 1 by norm_num ) ] ) ] ; ring_nf );
            ring_nf;
            exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' <| by filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ <| ne_of_gt <| Real.log_pos <| show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt <| by positivity ] ; linarith ] ) <| Filter.Tendsto.mul ( Filter.Tendsto.log ( tendsto_const_nhds.add <| tendsto_const_nhds.mul <| tendsto_inv_atTop_zero.comp <| Real.tendsto_log_atTop ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop ) <| by norm_num;
        -- Using the fact that $\log(\log x) / \sqrt{\log x} \to 0$ as $x \to \infty$, we can simplify the expression.
        have h_log_log_sqrt : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) := by
          -- Let $y = \log x$, therefore the expression becomes $\frac{\log y}{\sqrt{y}}$.
          suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
            exact h_log_y.comp ( Real.tendsto_log_atTop );
          -- Let $z = \sqrt{y}$, therefore the expression becomes $\frac{\log z^2}{z} = \frac{2 \log z}{z}$.
          suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
            have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
            refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
          -- Let $w = \frac{1}{z}$, therefore the expression becomes $\frac{2 \log (1/w)}{1/w} = -2w \log w$.
          suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
            exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
        convert h_log_approx.1.mul ( h_log_approx.2.mul h_log_log_sqrt ) using 2 <;> norm_num [ Sscale ] ; ring_nf;
        grind;
      · -- We can simplify the expression inside the limit.
        suffices h_simplify : Filter.Tendsto (fun x : ℝ => Real.sqrt (δ * Real.sqrt (Real.log x) + 2) / Real.sqrt (Real.log x)) Filter.atTop (nhds 0) by
          convert h_simplify.mul ( show Filter.Tendsto ( fun x : ℝ => Real.log ( 1 + Real.log x ) / Real.log ( Real.log x ) ) Filter.atTop ( nhds 1 ) from ?_ ) using 2 <;> norm_num [ Sscale ] ; ring;
          -- We can use the fact that $\log(1 + \log x) = \log(\log x) + \log(1 + 1/\log x)$.
          suffices h_log : Filter.Tendsto (fun x : ℝ => (Real.log (Real.log x) + Real.log (1 + 1 / Real.log x)) / Real.log (Real.log x)) Filter.atTop (nhds 1) by
            refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ one_add_div ( ne_of_gt <| Real.log_pos hx ), Real.log_div ( by linarith [ Real.log_pos hx ] ) ( by linarith [ Real.log_pos hx ] ) ] ; ring_nf );
          ring_nf;
          exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show 1 < Real.log x from by rw [ Real.lt_log_iff_exp_lt ] <;> linarith ) ) ) ] ) ) ( Filter.Tendsto.mul ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero.comp ( Real.tendsto_log_atTop ) ) ) ( by norm_num ) ) ( tendsto_inv_atTop_zero.comp ( Real.tendsto_log_atTop.comp ( Real.tendsto_log_atTop ) ) ) ) ) ( by norm_num );
        -- We can simplify the expression inside the square root.
        suffices h_simplify : Filter.Tendsto (fun x : ℝ => Real.sqrt (δ / Real.sqrt (Real.log x) + 2 / Real.log x)) Filter.atTop (nhds 0) by
          refine h_simplify.congr' ?_;
          filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx;
          rw [ ← Real.sqrt_div ( by positivity ) ] ; ring_nf;
          rw [ ← Real.sqrt_div_self ] ; ring_nf;
        exact le_trans ( Filter.Tendsto.sqrt <| Filter.Tendsto.add ( tendsto_const_nhds.div_atTop <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Real.exp ( x ^ 2 ), fun y hy => Real.le_sqrt_of_sq_le <| by simpa using Real.log_le_log ( by positivity ) hy ⟩ ) <| tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop ) <| by norm_num;
    convert Filter.Tendsto.add ( Filter.Tendsto.add ( h_lim.1.const_mul Cfib ) ( h_lim.2.1.const_mul Cfib ) ) ( h_lim.2.2.const_mul 16 ) using 2 <;> ring;
  filter_upwards [ h_U_le_rho_S, Filter.eventually_gt_atTop 1 ] with x hx₁ hx₂;
  intro t ht; refine le_trans ?_ hx₁; gcongr;
  · exact Real.log_nonneg ( by linarith );
  · exact Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) );
  · exact Real.log_nonneg ( by linarith [ Real.log_nonneg hx₂.le ] );
  · refine' le_trans _ ( mul_le_mul_of_nonneg_left ( Real.sqrt_le_sqrt <| show ( δ * Real.sqrt ( Real.log x ) + 2 ) ≥ ( t + 2 ) by nlinarith [ Real.sqrt_nonneg ( Real.log x ) ] ) <| by positivity );
    rw [ Nat.cast_sub ] <;> norm_num;
    exact le_trans ( Nat.ceil_lt_add_one ( by positivity ) |> le_of_lt ) ( by linarith [ pow_Ht_le t ] )

/-
**Low noncritical range.**  For `δ` small (`(1-η)²/(4δ log 2) > c₀ + 1`), there is
a threshold `T ≥ 3` such that for `T ≤ t ≤ δ√L`, `NregT x t ≤ x·exp(-(c₀+1)S)`.
-/
theorem low_noncritical_bound (η δ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (hδ : 0 < δ)
    (hlow : (1 - η) ^ 2 / (4 * δ * Real.log 2) > c₀ + 1) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      (T : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤ x * Real.exp (-(c₀ + 1) * Sscale x) := by
  obtain ⟨Cfib, T, hCfib, hT3, hlf⟩ := low_fiber η δ hη hη4 hδ;
  set κ := ((1 - η)^2 / (4 * δ * Real.log 2) + (c₀ + 1)) / 2;
  set ρ := κ - (c₀ + 1);
  have hκ : c₀ + 1 < κ ∧ κ < (1 - η)^2 / (4 * δ * Real.log 2) := by
    grind;
  have hρ : 0 < ρ := by
    exact sub_pos_of_lt hκ.1;
  refine' ⟨ T, hT3, _ ⟩;
  filter_upwards [ hlf, low_Mt_ge η δ κ hη hη4 hδ ( by linarith ), low_EP_small δ ρ Cfib hδ hρ hCfib.le, Filter.eventually_gt_atTop ( Real.exp 1 ), Filter.eventually_gt_atTop 16 ] with x hx₁ hx₂ hx₃ hx₄ hx₅;
  intro t ht₁ ht₂
  have hM_t : (1 - η)^2 * Real.log x * Real.log t / (2 * t * Real.log 2) ≤ Real.log x := by
    have hM_t : (1 - η)^2 * Real.log t / (2 * t * Real.log 2) ≤ 1 := by
      have hM_t : Real.log t / t ≤ Real.log 3 / 3 := by
        rw [ div_le_div_iff₀ ] <;> norm_num;
        · norm_num +zetaDelta at *;
          rw [ mul_comm, ← Real.log_rpow, mul_comm, ← Real.log_rpow, Real.log_le_log_iff ] <;> norm_cast <;> try positivity;
          · exact Nat.le_induction ( by norm_num ) ( fun k hk ih => by norm_num [ Nat.pow_succ' ] at * ; nlinarith ) t ( show t ≥ 3 by linarith );
          · exact pow_pos ( by linarith ) _;
          · lia;
        · exact Nat.cast_pos.mp ( lt_of_lt_of_le ( by positivity ) ht₁ );
      have hM_t : (1 - η)^2 * (Real.log 3 / 3) / (2 * Real.log 2) ≤ 1 := by
        rw [ div_le_iff₀ ( by positivity ) ];
        have := Real.log_two_gt_d9 ; norm_num at * ; nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_le_sub_one_of_pos zero_lt_three, Real.log_pos one_lt_two, Real.log_lt_log ( by norm_num ) ( by norm_num : ( 3 : ℝ ) > 2 ) ];
      convert le_trans _ hM_t using 1;
      convert mul_le_mul_of_nonneg_left ‹Real.log t / t ≤ Real.log 3 / 3› ( show 0 ≤ ( 1 - η ) ^ 2 / ( 2 * Real.log 2 ) by positivity ) using 1 <;> ring;
    convert mul_le_mul_of_nonneg_left hM_t ( Real.log_nonneg ( show x ≥ 1 by linarith ) ) using 1 <;> ring;
  have hX_ge_one : 1 ≤ x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))) := by
    rw [ ← Real.log_le_log_iff ( by positivity ) ( by positivity ), Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp ] ; norm_num ; linarith [ Real.log_exp 1, Real.log_lt_log ( by positivity ) hx₄ ];
  have h_sum_bound : ∑ m ∈ Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊, (tauCount m : ℝ) ^ (Ht t) ≤ x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2))) * Real.exp (((⌈(2 : ℝ) ^ (Ht t)⌉₊ - 1 : ℕ) : ℝ) * Real.log (1 + Real.log x)) := by
    have h_sum_bound : ∑ m ∈ Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊, (tauCount m : ℝ) ^ (Ht t) ≤ ∑ m ∈ Finset.Icc 1 ⌊x * Real.exp (-((1 - η) ^ 2 * Real.log x * Real.log t / (2 * t * Real.log 2)))⌋₊, (dk ⌈(2 : ℝ) ^ (Ht t)⌉₊ m : ℝ) := by
      apply Finset.sum_le_sum; intro i hi

      simpa using local_moment (Ht t) 1 (by norm_num) i (Finset.mem_Icc.mp hi).1

    refine le_trans h_sum_bound ?_;
    refine le_trans ( dk_sum_le _ ?_ _ ?_ ) ?_;
    · linarith;
    · exact Nat.ceil_pos.mpr ( by positivity );
    · gcongr;
      rw [ ← Real.rpow_natCast, Real.rpow_def_of_pos ( by linarith [ Real.log_nonneg hX_ge_one ] ) ] ; norm_num;
      rw [ mul_comm ] ; gcongr;
      · exact sub_nonneg_of_le ( mod_cast Nat.one_le_iff_ne_zero.mpr <| Nat.ne_of_gt <| Nat.ceil_pos.mpr <| by positivity );
      · exact add_pos_of_pos_of_nonneg zero_lt_one ( Real.log_nonneg hX_ge_one );
      · exact mul_le_of_le_one_right ( by linarith ) ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ( div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( Real.log_nonneg ( by linarith ) ) ) ( Real.log_nonneg ( by norm_cast; linarith [ show t ≥ 1 by exact Nat.one_le_iff_ne_zero.mpr ( by rintro rfl; norm_num at ht₁; linarith ) ] ) ) ) ( mul_nonneg ( mul_nonneg zero_le_two ( Nat.cast_nonneg _ ) ) ( Real.log_nonneg ( by norm_num ) ) ) ) ) );
  refine le_trans ( hx₁ t ht₁ ht₂ ) ?_;
  refine le_trans ( mul_le_mul_of_nonneg_left h_sum_bound <| Real.exp_nonneg _ ) ?_;
  convert mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr ( show Cfib * ( Real.log ( t + 2 ) ^ 2 + Real.log ( t + 2 ) * Real.log ( Real.log ( 3 * x ) ) ) + ( ⌈ ( 2 : ℝ ) ^ Ht t⌉₊ - 1 : ℕ ) * Real.log ( 1 + Real.log x ) - ( ( 1 - η ) ^ 2 * Real.log x * Real.log t / ( 2 * t * Real.log 2 ) ) ≤ - ( c₀ + 1 ) * Sscale x from ?_ ) ) ( show 0 ≤ x by positivity ) using 1;
  · norm_num [ Real.exp_add, Real.exp_sub, Real.exp_neg ] ; ring;
  · linarith [ hx₃ t ht₂, hx₂ t ( by linarith [ show ( T : ℝ ) ≥ 3 by norm_cast ] ) ht₂ ]

/-- **Combined per-`t` bound over `2 ≤ t ≤ C√L`.**  Combines the small-`ω`
(one-prime), low-noncritical, and critical-range estimates into a single uniform
bound `NregT x t ≤ x·exp(-((1-η)c₀ - ζ)S)`. -/
theorem Nreg_uniform (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ)
    (hlowineq : (1 - η) ^ 2 / (4 * δ * Real.log 2) > c₀ + 1) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ t : ℕ,
      (2 : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ C * Real.sqrt (Real.log x) →
      (NregT x t : ℝ) ≤ x * Real.exp (-((1 - η) * c₀ - ζ) * Sscale x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 < c₀ := by
    have : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
    unfold c₀; positivity
  have hle : (1 - η) * c₀ - ζ ≤ c₀ + 1 := by nlinarith [hc0, hη, hζ]
  obtain ⟨T, hT3, hlow⟩ := low_noncritical_bound η δ hη hη4 hδ hlowineq
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop, ∀ t ∈ Finset.Ico 2 T,
      (NregT x t : ℝ) ≤ x * Real.exp (-(c₀ + 1) * Sscale x) :=
    (Finset.eventually_all (Finset.Ico 2 T)).2 (fun t ht => small_t_bound t (Finset.mem_Ico.mp ht).1)
  filter_upwards [hsmall, hlow, critical_per_t_bound η δ C ζ hη hη4 hδ hδC hζ,
    Filter.eventually_ge_atTop (Real.exp 1)] with x hs hl hcrit hxe t h2 hC
  have hxpos : (0 : ℝ) ≤ x := le_trans (Real.exp_pos 1).le hxe
  have hLge1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hxe)]; simpa using hxe
  have hSnonneg : 0 ≤ Sscale x := by
    unfold Sscale
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hLge1)
  have hdown : ∀ b : ℝ, (NregT x t : ℝ) ≤ x * Real.exp (-(c₀ + 1) * Sscale x) →
      (NregT x t : ℝ) ≤ x * Real.exp (-((1 - η) * c₀ - ζ) * Sscale x) := by
    intro _ hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hxpos)
    exact Real.exp_le_exp.mpr (by nlinarith [hle, hSnonneg])
  by_cases htT : t < T
  · exact hdown 0 (hs t (Finset.mem_Ico.mpr ⟨by exact_mod_cast h2, htT⟩))
  · push_neg at htT
    by_cases htδ : (t : ℝ) ≤ δ * Real.sqrt (Real.log x)
    · exact hdown 0 (hl t (by exact_mod_cast htT) htδ)
    · push_neg at htδ
      exact hcrit t (le_of_lt htδ) hC

/-- `S(x)/log x → 0`. -/
theorem Sscale_div_log_tendsto :
    Filter.Tendsto (fun x : ℝ => Sscale x / Real.log x) Filter.atTop (nhds 0) := by
  unfold Sscale
  suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds 0) by
    have hcomp := h_log_y.comp Real.tendsto_log_atTop
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (Real.log_pos hx)
    have hL : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
      Real.mul_self_sqrt (Real.log_pos hx).le
    rw [Function.comp_apply, div_eq_div_iff hs.ne' (Real.log_pos hx).ne']
    linear_combination (-Real.log (Real.log x)) * hL
  suffices h_log_z : Filter.Tendsto (fun z : ℝ => 2 * Real.log z / z) Filter.atTop (nhds 0) by
    have := h_log_z.comp ( show Filter.Tendsto ( fun y : ℝ => Real.sqrt y ) Filter.atTop ( Filter.atTop ) by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by norm_num ) );
    refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.log_sqrt hx.le ] ; ring );
  suffices h_log_w : Filter.Tendsto (fun w : ℝ => -2 * w * Real.log w) (Filter.map (fun z => 1 / z) Filter.atTop) (nhds 0) by
    exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
  norm_num;
  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );

/-- `log x - d·S(x) → ∞` for any real `d` (since `S = o(log x)`). -/
theorem log_sub_smul_Sscale_atTop (d : ℝ) :
    Filter.Tendsto (fun x : ℝ => Real.log x - d * Sscale x) Filter.atTop Filter.atTop := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (1 / 2) * Real.log x ≤ Real.log x - d * Sscale x := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, |d| * (Sscale x / Real.log x) < 2⁻¹ :=
      (Sscale_div_log_tendsto.const_mul |d|).eventually
        (by simpa using gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h1, Filter.eventually_gt_atTop 1, Filter.eventually_ge_atTop (Real.exp 1)]
      with x hx hx1 hxe
    have hlogpos : 0 < Real.log x := Real.log_pos hx1
    have hLge1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by positivity)]; simpa using hxe
    have hSnn : 0 ≤ Sscale x := by
      unfold Sscale; exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hLge1)
    have hkey : |d| * Sscale x < (1 / 2) * Real.log x := by
      have h2 := mul_lt_mul_of_pos_right hx hlogpos
      rw [mul_assoc, div_mul_cancel₀ _ hlogpos.ne'] at h2
      linarith [h2]
    have hdd : d * Sscale x ≤ |d| * Sscale x := by
      have := le_abs_self (d * Sscale x)
      rwa [abs_mul, abs_of_nonneg hSnn] at this
    linarith [hkey, hdd]
  exact Filter.tendsto_atTop_mono' atTop hev
    (Filter.Tendsto.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num) Real.tendsto_log_atTop)

/-- `x·exp(-d·S(x)) → ∞` for any real `d`. -/
theorem x_mul_exp_neg_Sscale_atTop (d : ℝ) :
    Filter.Tendsto (fun x : ℝ => x * Real.exp (-d * Sscale x)) Filter.atTop Filter.atTop := by
  have hcomp := Real.tendsto_exp_atTop.comp (log_sub_smul_Sscale_atTop d)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, Real.exp_sub, Real.exp_log hx, neg_mul, Real.exp_neg]; ring

/-- `y·exp(-b·y) → 0` for `b > 0`. -/
theorem id_mul_exp_neg_atTop (b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (fun y : ℝ => y * Real.exp (-b * y)) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hs : Filter.Tendsto (fun y : ℝ => b * y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_id
  have h2 := (h.comp hs).const_mul (1 / b)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with y hy
  simp only [Function.comp_apply, pow_one]
  field_simp

/-- `exp(-b·y) → 0` for `b > 0`. -/
theorem exp_neg_mul_atTop (b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (fun y : ℝ => Real.exp (-b * y)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun y : ℝ => b * y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_id
  have hbig : Filter.Tendsto (fun y : ℝ => -b * y) Filter.atTop Filter.atBot := by
    have := Filter.tendsto_neg_atTop_atBot.comp h
    refine this.congr ?_; intro y; simp [Function.comp, neg_mul]
  have := Real.tendsto_exp_atBot.comp hbig
  refine this.congr ?_; intro y; simp [Function.comp]

/-- `(a√(log x) + 2)·exp(-b·S(x)) → 0` for `b > 0`. -/
theorem poly_mul_exp_neg_Sscale_zero (a b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (fun x : ℝ => (a * Real.sqrt (Real.log x) + 2) * Real.exp (-b * Sscale x))
      Filter.atTop (nhds 0) := by
  have hy : Filter.Tendsto (fun y : ℝ => (|a| * y + 2) * Real.exp (-b * y)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => |a| * (y * Real.exp (-b * y))) Filter.atTop (nhds 0) := by
      simpa using (id_mul_exp_neg_atTop b hb).const_mul |a|
    have h2 : Filter.Tendsto (fun y : ℝ => (2 : ℝ) * Real.exp (-b * y)) Filter.atTop (nhds 0) := by
      simpa using (exp_neg_mul_atTop b hb).const_mul 2
    have hsum : Filter.Tendsto (fun y : ℝ => |a| * (y * Real.exp (-b * y)) + 2 * Real.exp (-b * y))
        Filter.atTop (nhds 0) := by simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards with y using by ring
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ (hy.comp hsqrt)
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLe : Real.exp 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; simpa using hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hLe
  have hLLge1 : 1 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hLpos]; simpa using hLe
  have hSge : Real.sqrt (Real.log x) ≤ Sscale x := by
    unfold Sscale
    nlinarith [Real.sqrt_nonneg (Real.log x), hLLge1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Function.comp_apply]
  have h1 : |a * Real.sqrt (Real.log x) + 2| ≤ |a| * Real.sqrt (Real.log x) + 2 := by
    calc |a * Real.sqrt (Real.log x) + 2|
        ≤ |a * Real.sqrt (Real.log x)| + |(2 : ℝ)| := abs_add_le _ _
      _ = |a| * Real.sqrt (Real.log x) + 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num
  have h2 : Real.exp (-b * Sscale x) ≤ Real.exp (-b * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith [hSge])
  have hposb : (0 : ℝ) ≤ |a| * Real.sqrt (Real.log x) + 2 := by positivity
  calc |a * Real.sqrt (Real.log x) + 2| * Real.exp (-b * Sscale x)
      ≤ (|a| * Real.sqrt (Real.log x) + 2) * Real.exp (-b * Sscale x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ ≤ (|a| * Real.sqrt (Real.log x) + 2) * Real.exp (-b * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_left h2 hposb

set_option maxHeartbeats 1600000 in
/-- **Regular integers (paper Section 10, the critical + noncritical analysis).**
For a regular `n ∈ 𝒜` (i.e. `SylowDivisor n`, `¬(n ≤ x·e^{-4S})` and
`¬(n/rad(n) > e^{4S})`), the count with `n ≤ x` is `≤ x·exp(-(c₀-ε)·S(x))`
eventually, for every `ε > 0`.

This packages the paper's critical-range estimate (Lemma 10.1) via the canonical
compression `canonical_compression_exists` and the divisor moment bounds
`restricted_moment`/`local_moment`/`dk_sum_le`, together with the noncritical -- maxHeartbeats set below
ranges (Lemma 10.2) via `omega_tail` and `valuation_bit`, and the entropy
optimisation `opt_lower`. -/
theorem regular_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n => SylowDivisor n
            ∧ ¬ ((n : ℝ) ≤ x * Real.exp (-4 * Sscale x))
            ∧ ¬ (Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))).card : ℝ)
        ≤ x * Real.exp (-(c₀ - ε) * Sscale x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 < c₀ := by
    have : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
    unfold c₀; positivity
  set η := min (ε / (4 * c₀)) (1 / 8) with hη_def
  set ζ := ε / 4 with hζ_def
  set C := 2 * c₀ + 2 with hC_def
  set δ := (1 - η) ^ 2 / (4 * (c₀ + 2) * Real.log 2) with hδ_def
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1mη : 0 < 1 - η := by have := lt_of_le_of_lt (min_le_right (ε / (4 * c₀)) (1/8)) (by norm_num : (1:ℝ)/8 < 1); linarith
  have hηc0 : η * c₀ ≤ ε / 4 := by
    have h : η ≤ ε / (4 * c₀) := min_le_left _ _
    calc η * c₀ ≤ ε / (4 * c₀) * c₀ := by exact mul_le_mul_of_nonneg_right h hc0.le
      _ = ε / 4 := by field_simp
  have hζ0 : 0 < ζ := by rw [hζ_def]; positivity
  have hδ0 : 0 < δ := by rw [hδ_def]; exact div_pos (pow_pos h1mη 2) (by positivity)
  have hC0 : 0 < C := by rw [hC_def]; positivity
  have hnum : (1 - η) ^ 2 ≤ 1 := by nlinarith [hη0, h1mη]
  have hden : (1 : ℝ) ≤ 4 * (c₀ + 2) * Real.log 2 := by
    nlinarith [hc0, Real.log_two_gt_d9]
  have hδC : δ ≤ C := by
    have hδ1 : δ ≤ 1 := by rw [hδ_def, div_le_one (by positivity)]; nlinarith [hnum, hden]
    rw [hC_def]; nlinarith [hδ1, hc0]
  have hlowineq : (1 - η) ^ 2 / (4 * δ * Real.log 2) > c₀ + 1 := by
    have heq : (1 - η) ^ 2 / (4 * δ * Real.log 2) = c₀ + 2 := by
      rw [hδ_def]
      field_simp
    rw [heq]; linarith
  have hcritrate : c₀ - ε / 2 ≤ (1 - η) * c₀ - ζ := by rw [hζ_def]; nlinarith [hηc0]
  have hhighrate : c₀ - ε / 2 ≤ C / 2 - ζ := by rw [hC_def, hζ_def]; linarith
  filter_upwards [Nreg_uniform η δ C ζ hη0 hη4 hδ0 hδC hζ0 hlowineq,
    high_tail_bound C ζ hC0 hζ0,
    (x_mul_exp_neg_Sscale_atTop (c₀ - ε / 2)).eventually_ge_atTop 1,
    (poly_mul_exp_neg_Sscale_zero (2 * C + 1) (ε / 2) (by positivity)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    Filter.eventually_ge_atTop (Real.exp 1), Filter.eventually_gt_atTop 1]
    with x huni hhigh hD1 hMexp hxe hx1
  have hxpos : (0 : ℝ) < x := lt_trans one_pos hx1
  have hLge1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; simpa using hxe
  have hSnn : 0 ≤ Sscale x := by
    unfold Sscale; exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hLge1)
  have hsqrtge1 : 1 ≤ Real.sqrt (Real.log x) := by
    rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hLge1
  set B := x * Real.exp (-((1 - η) * c₀ - ζ) * Sscale x) with hB_def
  set D := x * Real.exp (-(c₀ - ε / 2) * Sscale x) with hD_def
  set M := ⌊C * Real.sqrt (Real.log x)⌋₊ with hM_def
  have hDnn : 0 ≤ D := by rw [hD_def]; positivity
  have hBnn : 0 ≤ B := by rw [hB_def]; positivity
  have hBle : B ≤ D := by
    rw [hB_def, hD_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hcritrate, hSnn])) hxpos.le
  have hMle : (M : ℝ) ≤ C * Real.sqrt (Real.log x) := by
    rw [hM_def]; exact Nat.floor_le (by positivity)
  -- the regular set
  set Rset := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n => SylowDivisor n ∧ ¬ ((n : ℝ) ≤ x * Real.exp (-4 * Sscale x))
        ∧ ¬ (Real.exp (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) with hRset_def
  -- NregT is the ω-fiber of Rset
  have hNeq : ∀ t : ℕ, (Rset.filter (fun n => omegaCount n = t)).card = NregT x t := by
    intro t
    rw [hRset_def, Finset.filter_filter]
    unfold NregT
    congr 1
    ext n
    simp only [Finset.mem_filter]
    tauto
  -- per-t bound `NregT ≤ 1 + B`
  have hNle : ∀ t : ℕ, (t : ℝ) ≤ C * Real.sqrt (Real.log x) → (NregT x t : ℝ) ≤ 1 + B := by
    intro t ht
    rcases lt_or_ge t 2 with h2 | h2
    · interval_cases t
      · exact le_trans (Nreg_zero_le x) (by linarith [hBnn])
      · rw [Nreg_one_eq_zero]; push_cast; linarith [hBnn]
    · exact le_trans (huni t (by exact_mod_cast h2) ht) (by linarith [hBnn, hBle])
  -- split Rset by ω ≤ M
  have hsplit : (Rset.card : ℝ)
      = ((Rset.filter (fun n => omegaCount n ≤ M)).card : ℝ)
        + ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  -- low part
  have hlowcard : ((Rset.filter (fun n => omegaCount n ≤ M)).card : ℝ) ≤ (↑M + 1) * (1 + B) := by
    have hfib : (Rset.filter (fun n => omegaCount n ≤ M)).card
        = ∑ t ∈ Finset.range (M + 1),
            ((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro n hn
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    rw [hfib]
    push_cast
    calc ∑ t ∈ Finset.range (M + 1),
            (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
        ≤ ∑ _t ∈ Finset.range (M + 1), (1 + B) := by
          apply Finset.sum_le_sum
          intro t ht
          have hsub : (Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)
              ⊆ Rset.filter (fun n => omegaCount n = t) := by
            intro n hn
            rw [Finset.mem_filter] at hn ⊢
            exact ⟨(Finset.mem_filter.mp hn.1).1, hn.2⟩
          have htM : (t : ℝ) ≤ C * Real.sqrt (Real.log x) := by
            have : t ≤ M := by have := Finset.mem_range.mp ht; omega
            exact le_trans (by exact_mod_cast this) hMle
          have hcard : (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
              ≤ (NregT x t : ℝ) := by
            calc (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
                ≤ ((Rset.filter (fun n => omegaCount n = t)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ = (NregT x t : ℝ) := by exact_mod_cast hNeq t
          exact le_trans hcard (hNle t htM)
      _ = (↑M + 1) * (1 + B) := by
          rw [Finset.sum_const, Finset.card_range]; ring
  -- high part
  have hHle : ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ) ≤ D := by
    have hsub : Rset.filter (fun n => ¬ omegaCount n ≤ M)
        ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => C * Real.sqrt (Real.log x) < (omegaCount n : ℝ)) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnR, hnω⟩ := hn
      refine ⟨(Finset.mem_filter.mp hnR).1, ?_⟩
      have hMω : M < omegaCount n := by omega
      have : (M : ℝ) + 1 ≤ (omegaCount n : ℝ) := by exact_mod_cast hMω
      have hlt : C * Real.sqrt (Real.log x) < (M : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith
    calc ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ)
        ≤ (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n => C * Real.sqrt (Real.log x) < (omegaCount n : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ x * Real.exp (-(C / 2 - ζ) * Sscale x) := hhigh
      _ ≤ D := by
          rw [hD_def]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hhighrate, hSnn])) hxpos.le
  -- combine
  have hRle : (Rset.card : ℝ) ≤ (↑M + 1) * (1 + B) + D := by
    rw [hsplit]; linarith [hlowcard, hHle]
  -- (M+1)(1+B) + D ≤ (2M+3) D
  have hstep : (↑M + 1) * (1 + B) + D ≤ (2 * ↑M + 3) * D := by
    have h1B : 1 + B ≤ 2 * D := by linarith [hBle, hD1]
    have hMnn : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1B hMnn, hDnn]
  -- 2M+3 ≤ exp((ε/2) S)
  have hMexp' : (2 * (M : ℝ) + 3) ≤ Real.exp ((ε / 2) * Sscale x) := by
    have hp : ((2 * C + 1) * Real.sqrt (Real.log x) + 2) < Real.exp ((ε / 2) * Sscale x) := by
      have hepos := Real.exp_pos ((ε / 2) * Sscale x)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one hepos] at hMexp
      exact hMexp
    have hchain : (2 * (M : ℝ) + 3) ≤ (2 * C + 1) * Real.sqrt (Real.log x) + 2 := by
      nlinarith [hMle, hsqrtge1]
    linarith [hp, hchain]
  -- final
  have hexp_eq : x * Real.exp (-(c₀ - ε) * Sscale x) = D * Real.exp ((ε / 2) * Sscale x) := by
    rw [hD_def, mul_assoc, ← Real.exp_add,
      show -(c₀ - ε) * Sscale x = -(c₀ - ε / 2) * Sscale x + (ε / 2) * Sscale x from by ring]
  calc (Rset.card : ℝ)
      ≤ (↑M + 1) * (1 + B) + D := hRle
    _ ≤ (2 * ↑M + 3) * D := hstep
    _ ≤ Real.exp ((ε / 2) * Sscale x) * D := mul_le_mul_of_nonneg_right hMexp' hDnn
    _ = D * Real.exp ((ε / 2) * Sscale x) := by ring
    _ = x * Real.exp (-(c₀ - ε) * Sscale x) := hexp_eq.symm

theorem upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (Acount x : ℝ) ≤ x * Real.exp (-(c₀ - ε) * Sscale x) := by
  have h_irregular_bound := Erdos768.irregular_bound ( ε / 2 ) ( by positivity );
  have h_regular_bound := Erdos768.regular_bound ( ε / 2 ) ( by positivity );
  have h_Sscale_bound : ∀ᶠ x in atTop, Real.log 2 ≤ (ε / 2) * Sscale x := by
    have h_Sscale_bound : Filter.Tendsto Sscale Filter.atTop Filter.atTop := by
      exact Filter.Tendsto.atTop_mul_atTop₀ ( by simpa only [ Function.comp_def, Real.sqrt_eq_rpow ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Real.tendsto_log_atTop ) <| Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop;
    exact h_Sscale_bound.eventually_ge_atTop ( Real.log 2 / ( ε / 2 ) ) |> fun h => h.mono fun x hx => by nlinarith [ mul_div_cancel₀ ( Real.log 2 ) ( by positivity : ( ε / 2 ) ≠ 0 ) ] ;
  filter_upwards [ h_irregular_bound, h_regular_bound, h_Sscale_bound, Filter.eventually_ge_atTop 1 ] with x hx₁ hx₂ hx₃ hx₄;
  -- Combine the bounds from `hx₁` and `hx₂`.
  have h_combined : (Acount x : ℝ) ≤ x * Real.exp (-(c₀ - ε / 2) * Sscale x) + x * Real.exp (-(c₀ - ε / 2) * Sscale x) := by
    refine' le_trans _ ( add_le_add hx₁ hx₂ );
    norm_cast;
    refine' le_trans _ ( Finset.card_union_le _ _ );
    refine Finset.card_mono ?_;
    intro n hn; by_cases h : ( n : ℝ ) ≤ x * Real.exp ( -4 * Sscale x ) <;> by_cases h' : Real.exp ( 4 * Sscale x ) < ( n : ℝ ) / ( rad n : ℝ ) <;> aesop;
  rw [ show - ( c₀ - ε ) * Sscale x = - ( c₀ - ε / 2 ) * Sscale x + ( ε / 2 ) * Sscale x by ring, Real.exp_add ];
  nlinarith [ Real.add_one_le_exp ( ε / 2 * Sscale x ), Real.log_le_iff_le_exp ( by positivity ) |>.1 hx₃, show 0 ≤ x * Real.exp ( - ( c₀ - ε / 2 ) * Sscale x ) by positivity ]


end Erdos768

-- Constructive lower bound, adapted from RequestProject/LowerBound.lean and
-- RequestProject/SubsetProductCount.lean at the Apache-2.0 revision cited above.
open scoped Classical BigOperators
open Finset Filter

namespace Erdos768

/-- `α = log 2`. -/
noncomputable def alphaParam : ℝ := Real.log 2

/-- `v = α(r-1) - 10 log r`. -/
noncomputable def vParam (r : ℕ) : ℝ := alphaParam * ((r : ℝ) - 1) - 10 * Real.log r

/-- `δ = 8α / log r`. -/
noncomputable def deltaParam (r : ℕ) : ℝ := 8 * alphaParam / Real.log r

/-- `u_j = v - (r - j)δ`, the right endpoint of the `j`-th logarithmic layer. -/
noncomputable def uParam (r j : ℕ) : ℝ := vParam r - ((r : ℝ) - j) * deltaParam r

/-- `L_r = ∑_{j=1}^r u_j`, so every selected product is at most `e^{L_r}`. -/
noncomputable def Lr (r : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 r, uParam r j

/-
Closed form of `L_r`.  Since `u_j = v - (r-j)δ`, summing over `j = 1,…,r`
gives `L_r = r·v - δ·(r(r-1)/2)`.
-/
theorem Lr_closed (r : ℕ) :
    Lr r = (r : ℝ) * vParam r - deltaParam r * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
  convert Finset.sum_sub_distrib ( fun j => vParam r ) ( fun j => ( r - j ) * deltaParam r ) using 1 ; ring_nf;
  any_goals exact Finset.image ( fun x : ℕ => x : ℕ → ℝ ) ( Finset.Icc 1 r );
  · rw [ Finset.sum_image ] <;> norm_num;
    exact Finset.sum_congr rfl fun x hx => by rw [ uParam ] ; ring;
  · rw [ Finset.sum_image, Finset.sum_image ] <;> norm_num [ Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm, Finset.sum_mul ] ; ring_nf;
    erw [ Finset.sum_Ico_eq_sub _ _ ] <;> norm_num ; ring_nf;
    rw [ add_comm 1 r, ← Finset.mul_sum _ _ _ ] ; rw [ show ( ∑ x ∈ Finset.range ( r + 1 ), ( x : ℝ ) ) = r * ( r + 1 ) / 2 from Nat.recOn r ( by norm_num ) fun n ih => by norm_num [ Finset.sum_range_succ ] at * ; linarith ] ; ring;

/-
`L_r → ∞` as `r → ∞` (the leading term is `(log 2)·r²`).
-/
theorem Lr_tendsto_atTop : Filter.Tendsto Lr Filter.atTop Filter.atTop := by
  -- To show that $L_r \to \infty$, we can use the fact that the term $\alpha r^2$ dominates the other terms as $r \to \infty$.
  have h_dominate : Filter.Tendsto (fun r : ℕ => (Real.log 2) * r * (r - 1) - 10 * r * Real.log r - 4 * Real.log 2 * r * (r - 1) / Real.log r) Filter.atTop Filter.atTop := by
    -- We can factor out $r^2$ from the expression.
    suffices h_factor : Filter.Tendsto (fun r : ℕ => (Real.log 2) * (r : ℝ) ^ 2 * (1 - 1 / (r : ℝ) - 10 / (Real.log 2) * (Real.log r) / (r : ℝ) - 4 / (Real.log r) * (1 - 1 / (r : ℝ)))) Filter.atTop Filter.atTop by
      convert h_factor using 2 ; ring_nf;
      by_cases h : ‹_› = 0 <;> simp +decide [ h, sq, mul_assoc, mul_comm, mul_left_comm ] ; ring_nf;
      norm_num [ mul_assoc, mul_comm, mul_left_comm ] ; ring;
    -- We'll use the fact that $1 - \frac{1}{r} - \frac{10}{\log 2} \cdot \frac{\log r}{r} - \frac{4}{\log r} \cdot (1 - \frac{1}{r})$ tends to $1$ as $r$ tends to infinity.
    have h_limit : Filter.Tendsto (fun r : ℕ => 1 - 1 / (r : ℝ) - 10 / Real.log 2 * (Real.log r) / (r : ℝ) - 4 / Real.log r * (1 - 1 / (r : ℝ))) Filter.atTop (nhds 1) := by
      -- We'll use the fact that $\frac{\log r}{r}$ tends to $0$ as $r$ tends to infinity.
      have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
        suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
          exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      norm_num [ mul_div_assoc ];
      exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( Filter.Tendsto.mul ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) ) ( by norm_num );
    apply Filter.Tendsto.atTop_mul_pos;
    exacts [ zero_lt_one, Filter.Tendsto.const_mul_atTop ( by positivity ) ( Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ), h_limit ];
  convert h_dominate using 2 ; ring_nf;
  rw [ Lr_closed ] ; norm_num [ vParam, deltaParam, uParam ] ; ring_nf;
  unfold alphaParam; ring;

/-
Auxiliary limit: `((r+1)·log(r+1) − r·log r)/r → 0`.
-/
theorem gap_log_ratio_tendsto :
    Filter.Tendsto
      (fun r : ℕ => (((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) - (r : ℝ) * Real.log r) / (r : ℝ))
      Filter.atTop (nhds 0) := by
  -- We'll use the fact that $\log(r+1) - \log(r) = \log\left(1 + \frac{1}{r}\right)$.
  suffices h_log : Filter.Tendsto (fun r : ℕ => (Real.log (1 + 1 / (r : ℝ)) + (Real.log (r + 1)) / (r : ℝ))) Filter.atTop (nhds 0) by
    refine h_log.congr' ?_;
    filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr ; rw [ one_add_div ( by positivity ) ] ; rw [ Real.log_div ( by positivity ) ( by positivity ) ] ; ring_nf;
    simpa [ hr.ne', mul_assoc, mul_comm, mul_left_comm ] using by ring;
  -- We'll use the fact that $\frac{\log(r+1)}{r} \to 0$ as $r \to \infty$.
  have h_log_div_r : Filter.Tendsto (fun r : ℕ => Real.log (r + 1) / (r : ℝ)) Filter.atTop (nhds 0) := by
    -- We can use the fact that $\frac{\log(r+1)}{r} = \frac{\log(r)}{r} + \frac{\log(1 + \frac{1}{r})}{r}$.
    suffices h_log_r : Filter.Tendsto (fun r : ℕ => Real.log (r : ℝ) / (r : ℝ)) Filter.atTop (nhds 0) by
      -- We can use the fact that $\log(r+1) = \log(r) + \log(1 + 1/r)$.
      suffices h_log_r : Filter.Tendsto (fun r : ℕ => (Real.log (r : ℝ) + Real.log (1 + 1 / (r : ℝ))) / (r : ℝ)) Filter.atTop (nhds 0) by
        refine h_log_r.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ ← Real.log_mul ( by positivity ) ( by positivity ), mul_add, mul_one_div_cancel ( by positivity ), mul_one ] );
      simpa [ add_div, div_eq_mul_inv, add_mul ] using h_log_r.add ( Filter.Tendsto.mul ( Filter.Tendsto.log ( (tendsto_const_nhds (x := (1 : ℝ))).add ( tendsto_inv_atTop_nhds_zero_nat ) ) ( by norm_num ) ) ( tendsto_inv_atTop_nhds_zero_nat ) );
    -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
    suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
      exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
    norm_num;
    exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
  convert Filter.Tendsto.add ( Filter.Tendsto.log ( tendsto_const_nhds.add ( tendsto_one_div_atTop_nhds_zero_nat ) ) _ ) h_log_div_r using 2 <;> norm_num

/-
Auxiliary limit: `((r+1)r/log(r+1) − r(r−1)/log r)/r → 0`.
-/
theorem gap_invlog_ratio_tendsto :
    Filter.Tendsto
      (fun r : ℕ =>
        (((r : ℝ) + 1) * (r : ℝ) / Real.log ((r : ℝ) + 1)
          - (r : ℝ) * ((r : ℝ) - 1) / Real.log r) / (r : ℝ))
      Filter.atTop (nhds 0) := by
  -- Simplify the expression inside the limit:
  suffices h_simp : Filter.Tendsto (fun r : ℕ => (r + 1) / Real.log (r + 1) - (r - 1) / Real.log r) Filter.atTop (nhds 0) by
    refine h_simp.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ eq_div_iff ( by positivity ) ] ; ring );
  -- We'll use the fact that $\frac{r+1}{\log(r+1)} - \frac{r-1}{\log r}$ can be rewritten as $\frac{(r+1)\log r - (r-1)\log(r+1)}{\log(r+1)\log r}$.
  suffices h_rewrite : Filter.Tendsto (fun r : ℕ => ((r + 1) * Real.log r - (r - 1) * Real.log (r + 1)) / (Real.log (r + 1) * Real.log r)) Filter.atTop (nhds 0) by
    refine h_rewrite.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with r hr using by rw [ div_sub_div _ _ ( ne_of_gt <| Real.log_pos <| by norm_cast; linarith ) ( ne_of_gt <| Real.log_pos <| by norm_cast ) ] ; ring );
  -- We'll use the fact that $\log(r+1) = \log r + \log(1 + 1/r)$ to simplify the expression.
  suffices h_log : Filter.Tendsto (fun r : ℕ => ((r + 1) * Real.log r - (r - 1) * (Real.log r + Real.log (1 + 1 / r))) / (Real.log (r + 1) * Real.log r)) Filter.atTop (nhds 0) by
    refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ one_add_div ( by positivity ), Real.log_div ( by positivity ) ( by positivity ) ] ; ring );
  -- Simplify the numerator: \((r + 1) \log r - (r - 1) (\log r + \log (1 + 1/r)) = 2 \log r - (r - 1) \log (1 + 1/r)$.
  suffices h_num : Filter.Tendsto (fun r : ℕ => (2 * Real.log r - (r - 1) * Real.log (1 + 1 / r)) / (Real.log (r + 1) * Real.log r)) Filter.atTop (nhds 0) by
    exact h_num.congr fun x => by ring;
  -- We'll use the fact that $\log(1 + 1/r) \approx 1/r$ for large $r$.
  have h_log_approx : Filter.Tendsto (fun r : ℕ => (r - 1) * Real.log (1 + 1 / r) / Real.log r) Filter.atTop (nhds 0) := by
    -- We'll use the fact that \((r - 1) \log(1 + 1/r) \leq 1$ for all $r \geq 2$.
    have h_bound : ∀ r : ℕ, 2 ≤ r → (r - 1) * Real.log (1 + 1 / r) ≤ 1 := by
      intro r hr; have := Real.log_le_sub_one_of_pos ( by positivity : 0 < ( 1 + 1 / ( r : ℝ ) ) ) ; norm_num at *;
      nlinarith [ show ( r : ℝ ) ≥ 2 by norm_cast, inv_mul_cancel₀ ( by positivity : ( r : ℝ ) ≠ 0 ), Real.log_nonneg ( show ( 1 + ( r : ℝ ) ⁻¹ ) ≥ 1 by exact le_add_of_nonneg_right ( by positivity ) ) ];
    refine' squeeze_zero_norm' _ _;
    exacts [ fun n => 1 / Real.log n, Filter.eventually_atTop.mpr ⟨ 2, fun n hn => by rw [ Real.norm_of_nonneg ( div_nonneg ( mul_nonneg ( sub_nonneg.mpr <| Nat.one_le_cast.mpr <| by linarith ) <| Real.log_nonneg <| by norm_num ) <| Real.log_nonneg <| by norm_cast; linarith ) ] ; exact div_le_div_of_nonneg_right ( h_bound n hn ) <| Real.log_nonneg <| by norm_cast; linarith ⟩, tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ];
  -- We can factor out $\frac{1}{\log r}$ from the expression.
  suffices h_factor : Filter.Tendsto (fun r : ℕ => (2 - (r - 1) * Real.log (1 + 1 / r) / Real.log r) / Real.log (r + 1)) Filter.atTop (nhds 0) by
    refine h_factor.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with r hr using by rw [ sub_div' ( by exact ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hr ) ] ; ring );
  simpa using Filter.Tendsto.div_atTop ( tendsto_const_nhds.sub h_log_approx ) ( Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop )

/-
The gap `L_{r+1} − L_r`, divided by `r`, tends to `2·log 2`.
-/
theorem Lr_gap_div_r_tendsto :
    Filter.Tendsto (fun r : ℕ => (Lr (r + 1) - Lr r) / (r : ℝ))
      Filter.atTop (nhds (2 * alphaParam)) := by
  -- By definition of $Lr$, we can write
  have hLr_def : ∀ r : ℕ, r ≥ 2 → (Lr (r + 1) - Lr r) = 2 * alphaParam * r - 10 * ((r + 1) * Real.log (r + 1) - r * Real.log r) - 4 * alphaParam * ((r + 1) * r / Real.log (r + 1) - r * (r - 1) / Real.log r) := by
    intro r hr; rw [ Lr_closed, Lr_closed ] ; ring_nf;
    unfold vParam deltaParam; push_cast; ring;
  -- Dividing both sides of the equation by $r$, we get
  have h_div_r : Filter.Tendsto (fun r : ℕ => (2 * alphaParam - 10 * (((r + 1) * Real.log (r + 1) - r * Real.log r) / (r : ℝ)) - 4 * alphaParam * (((r + 1) * r / Real.log (r + 1) - r * (r - 1) / Real.log r) / (r : ℝ)))) Filter.atTop (nhds (2 * alphaParam)) := by
    exact le_trans ( Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_const_nhds.mul gap_log_ratio_tendsto ) ) ( tendsto_const_nhds.mul gap_invlog_ratio_tendsto ) ) ( by norm_num );
  refine h_div_r.congr' ( by filter_upwards [ Filter.eventually_ge_atTop 2 ] with r hr; rw [ hLr_def r hr ] ; simp [ sub_div, mul_div_assoc, ne_of_gt ( zero_lt_two.trans_le hr ) ] )

/-
Eventual quadratic lower bound: `(log 2)/2 · r² ≤ L_r`.
-/
theorem Lr_lower_quad :
    ∀ᶠ r : ℕ in Filter.atTop, alphaParam / 2 * (r : ℝ) ^ 2 ≤ Lr r := by
  -- We'll use that `Lr r / r^2` tends to `alphaParam`.
  have h_tendsto : Filter.Tendsto (fun r : ℕ => Lr r / (r : ℝ) ^ 2) Filter.atTop (nhds alphaParam) := by
    -- We'll use the fact that $L_r = r \cdot v_r - \delta_r \cdot \frac{r(r-1)}{2}$ to simplify the expression.
    suffices h_simplify : Filter.Tendsto (fun r : ℕ => (vParam r / (r : ℝ) - deltaParam r * ((r - 1) / (2 * r)))) Filter.atTop (nhds (alphaParam)) by
      refine h_simplify.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr ; rw [ Lr_closed ] ; ring_nf;
      grind;
    -- We'll use the fact that $v_r / r \to \alpha$ and $\delta_r \to 0$ as $r \to \infty$.
    have h_lim : Filter.Tendsto (fun r : ℕ => vParam r / (r : ℝ)) Filter.atTop (nhds alphaParam) ∧ Filter.Tendsto (fun r : ℕ => deltaParam r) Filter.atTop (nhds 0) := by
      constructor;
      · -- We can use the fact that `vParam r / r = alphaParam * (1 - 1/r) - 10 * (Real.log r / r)`.
        suffices h_suff : Filter.Tendsto (fun r : ℕ => alphaParam * (1 - 1 / (r : ℝ)) - 10 * (Real.log r / (r : ℝ))) Filter.atTop (nhds (alphaParam)) by
          refine h_suff.congr' ?_;
          filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr ; unfold vParam ; ring_nf;
          norm_num [ hr.ne' ];
        -- We'll use the fact that $\frac{\log r}{r}$ tends to $0$ as $r$ tends to infinity.
        have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
          -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
          suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
            exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
        convert Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) using 2 ; norm_num;
      · exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
    simpa using h_lim.1.sub ( h_lim.2.mul ( show Filter.Tendsto ( fun r : ℕ => ( r - 1 : ℝ ) / ( 2 * r ) ) Filter.atTop ( nhds ( 1 / 2 ) ) from by erw [ Metric.tendsto_nhds ] ; intro ε hε; exact Filter.eventually_atTop.mpr ⟨ ⌈ε⁻¹ * 2⌉₊ + 1, fun n hn => abs_lt.mpr ⟨ by nlinarith [ Nat.le_ceil ( ε⁻¹ * 2 ), mul_inv_cancel₀ ( ne_of_gt hε ), show ( n : ℝ ) ≥ ⌈ε⁻¹ * 2⌉₊ + 1 by exact_mod_cast hn, div_mul_cancel₀ ( ( n : ℝ ) - 1 ) ( by norm_cast; linarith : ( 2 * n : ℝ ) ≠ 0 ) ], by nlinarith [ Nat.le_ceil ( ε⁻¹ * 2 ), mul_inv_cancel₀ ( ne_of_gt hε ), show ( n : ℝ ) ≥ ⌈ε⁻¹ * 2⌉₊ + 1 by exact_mod_cast hn, div_mul_cancel₀ ( ( n : ℝ ) - 1 ) ( by norm_cast; linarith : ( 2 * n : ℝ ) ≠ 0 ) ] ⟩ ⟩ ) );
  filter_upwards [ h_tendsto.eventually ( lt_mem_nhds ( show alphaParam > alphaParam / 2 by exact div_lt_self ( Real.log_pos one_lt_two ) ( by norm_num ) ) ), Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ using by rw [ ← le_div_iff₀ ( by positivity ) ] ; linarith;

/-
`L_r` is eventually strictly increasing in `r`.
-/
theorem Lr_eventually_lt : ∀ᶠ r : ℕ in Filter.atTop, Lr r < Lr (r + 1) := by
  -- By definition of $Lr$, we know that $Lr (r + 1) - Lr r > 0$ for sufficiently large $r$.
  have h_diff_pos : ∀ᶠ r : ℕ in Filter.atTop, (Lr (r + 1) - Lr r) / (r : ℝ) > alphaParam := by
    exact Filter.Tendsto.eventually ( by exact Lr_gap_div_r_tendsto ) ( lt_mem_nhds <| by linarith [ show 0 < alphaParam by exact Real.log_pos one_lt_two ] );
  filter_upwards [ h_diff_pos, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ using by have := hr₁; rw [ gt_iff_lt ] at *; rw [ lt_div_iff₀ ( Nat.cast_pos.mpr hr₂ ) ] at *; nlinarith [ show 0 < alphaParam from Real.log_pos one_lt_two ] ;

/-
The gaps of `L_r` are negligible against the scale `√{L_r}·log L_r`:
`(L_{r+1} - L_r)/(√{L_r}·log L_r) → 0`.  Indeed `L_r ∼ (log 2)·r²`, so the gap is
`∼ 2(log 2)·r ∼ 2√{log 2}·√{L_r}`, while `√{L_r}·log L_r ∼ √{log 2}·r·(2 log r) → ∞`
faster.
-/
theorem Lr_gap_negligible :
    Filter.Tendsto
      (fun r : ℕ => (Lr (r + 1) - Lr r) / (Real.sqrt (Lr r) * Real.log (Lr r)))
      Filter.atTop (nhds 0) := by
  -- We'll use the fact that $L_r$ is eventually strictly increasing and grows quadratically.
  have h_Lr_growth : Filter.Tendsto (fun r => (Lr (r + 1) - Lr r) / (r : ℝ)) Filter.atTop (nhds (2 * alphaParam)) ∧ Filter.Tendsto (fun r => Real.sqrt (Lr r) / (r : ℝ)) Filter.atTop (nhds (Real.sqrt (alphaParam))) := by
    constructor;
    · convert Lr_gap_div_r_tendsto using 1;
    · -- We'll use the fact that $L_r \sim \alpha r^2$ to show that $\sqrt{L_r} / r \to \sqrt{\alpha}$.
      have h_sqrt : Filter.Tendsto (fun r : ℕ => Lr r / (r : ℝ) ^ 2) Filter.atTop (nhds alphaParam) := by
        -- We'll use the fact that $L_r = r \cdot v_r - \delta_r \cdot \frac{r(r-1)}{2}$ to simplify the expression.
        suffices h_simplify : Filter.Tendsto (fun r : ℕ => (vParam r / (r : ℝ) - deltaParam r * ((r - 1) / (2 * r)))) Filter.atTop (nhds (alphaParam)) by
          convert h_simplify using 2;
          by_cases hr : ‹_› = 0 <;> simp +decide [ hr, Lr_closed, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv, sq ];
          grind;
        -- We'll use the fact that $v_r = \alpha(r-1) - 10 \log r$ and $\delta_r = \frac{8 \alpha}{\log r}$ to simplify the expression.
        suffices h_simplify : Filter.Tendsto (fun r : ℕ => (alphaParam * (r - 1) - 10 * Real.log r) / (r : ℝ) - (8 * alphaParam / Real.log r) * ((r - 1) / (2 * r))) Filter.atTop (nhds (alphaParam)) by
          exact h_simplify
        -- Simplify the expression inside the limit.
        suffices h_simplify : Filter.Tendsto (fun r : ℕ => alphaParam * (1 - 1 / (r : ℝ)) - 10 * (Real.log r) / (r : ℝ) - 4 * alphaParam * (1 - 1 / (r : ℝ)) / Real.log r) Filter.atTop (nhds (alphaParam)) by
          refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr; rw [ one_sub_div ( by positivity ) ] ; ring );
        -- We'll use the fact that $\frac{\log r}{r} \to 0$ as $r \to \infty$.
        have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
          -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
          suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
            exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
        norm_num [ mul_div_assoc ] at *;
        exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( tendsto_const_nhds.mul ( Filter.Tendsto.div_atTop ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ) ) ( by norm_num [ alphaParam ] );
      convert h_sqrt.sqrt using 2;
      rw [ Real.sqrt_div' _ ( by positivity ), Real.sqrt_sq ( by positivity ) ];
  -- Using the fact that $L_r \to \infty$, we can simplify the expression.
  have h_simplify : Filter.Tendsto (fun r => (Lr (r + 1) - Lr r) / (r : ℝ) / (Real.sqrt (Lr r) / (r : ℝ)) * (1 / Real.log (Lr r))) Filter.atTop (nhds 0) := by
    have h := h_Lr_growth.1.div h_Lr_growth.2 (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)).ne'
    simpa using h.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Real.tendsto_log_atTop.comp Lr_tendsto_atTop))
  refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr; simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hr.ne' ] )

/-- The `j`-th prime layer `𝒫_j = { p prime : e^{u_j - δ} < p ≤ e^{u_j} }`. -/
noncomputable def primeLayer (r j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (uParam r j)⌋₊).filter
    (fun p => Nat.Prime p ∧ Real.exp (uParam r j - deltaParam r) < (p : ℝ))

/-- Number of ordered factorizations `n = q₁·q₂` with `q₁, q₂ ∈ P`. -/
def bcount (P : Finset ℕ) (n : ℕ) : ℕ :=
  ((P ×ˢ P).filter (fun x => x.1 * x.2 = n)).card

/-
The product of two primes determines the unordered pair of prime factors.
-/
lemma prod_two_primes_eq {q1 q2 q3 q4 : ℕ} (h1 : q1.Prime) (h2 : q2.Prime)
    (h3 : q3.Prime) (h4 : q4.Prime) (h : q1 * q2 = q3 * q4) :
    (q3 = q1 ∧ q4 = q2) ∨ (q3 = q2 ∧ q4 = q1) := by
  have := h3.dvd_mul.mp ( h.symm ▸ dvd_mul_right _ _ );
  rcases this with ( h | h ) <;> simp_all +decide [ Nat.prime_dvd_prime_iff_eq ];
  · aesop;
  · exact Or.inr ( by nlinarith [ h1.two_le, h2.two_le ] )

/-
Character-square identity: `(∑_{q∈P} χ q)² = ∑_n b(n) χ(n)`, where `b` counts
ordered factorizations, provided all products `q₁q₂` lie in `Icc 1 N`.  Uses complete
multiplicativity of the Dirichlet character.
-/
lemma char_sq_eq_bcount_sum (P : Finset ℕ) (N p : ℕ) (χ : DirichletCharacter ℂ p)
    (hPN : ∀ q1 ∈ P, ∀ q2 ∈ P, q1 * q2 ∈ Finset.Icc 1 N) :
    (∑ q ∈ P, χ q) ^ 2 = ∑ n ∈ Finset.Icc 1 N, (bcount P n : ℂ) * χ n := by
  -- Apply the fact that the sum over the image of a function can be rewritten as a sum over the domain, grouped by the image.
  have h_image : ∑ q ∈ P, ∑ q' ∈ P, χ (q * q' : ℕ) = ∑ n ∈ Icc 1 N, ∑ q ∈ P, ∑ q' ∈ P, if q * q' = n then χ (n : ℕ) else 0 := by
    simp +decide only [← sum_product'];
    rw [ ← Finset.sum_filter ];
    refine' Finset.sum_bij ( fun x hx => ( x.1 * x.2, x.1, x.2 ) ) _ _ _ _ <;> aesop;
  simp_all +decide [ Finset.sum_ite, bcount ];
  convert h_image using 2 <;> norm_num [ sq, Finset.sum_product ];
  · simp +decide only [sum_mul_sum];
  · simp +decide only [card_filter];
    erw [ Finset.sum_product ] ; simp +decide [ Finset.sum_mul _ _ _ ]

/-
For a set of primes `P`, the second moment of the ordered-factorization count is
small: `∑_n b(n)² ≤ 2·|P|²` (each product of two primes has at most two ordered
factorizations into primes).
-/
lemma bcount_sq_sum_le (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((bcount P n : ℝ)) ^ 2 ≤ 2 * (P.card : ℝ) ^ 2 := by
  norm_cast;
  -- By definition of $bcount$, we know that \((bcount P n)^2$ counts the number of pairs \((q_1, q_2)$ and \((q_3, q_4)$ in $P$ such that $q_1 * q_2 = n$ and $q_3 * q_4 = n$.
  have h_count : ∑ n ∈ Finset.Icc 1 N, (bcount P n : ℕ) ^ 2 ≤ Finset.card (Finset.filter (fun (p : ℕ × ℕ × ℕ × ℕ) => p.1 * p.2.1 = p.2.2.1 * p.2.2.2) (P ×ˢ P ×ˢ P ×ˢ P)) := by
    have h_count : ∑ n ∈ Finset.Icc 1 N, (bcount P n : ℕ) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, Finset.card (Finset.filter (fun (p : ℕ × ℕ × ℕ × ℕ) => p.1 * p.2.1 = n ∧ p.2.2.1 * p.2.2.2 = n) (P ×ˢ P ×ˢ P ×ˢ P)) := by
      refine Finset.sum_le_sum fun n hn => ?_;
      rw [ sq, bcount ];
      rw [ ← Finset.card_product ];
      refine' le_of_eq ( Finset.card_bij ( fun x hx => ( x.1.1, x.1.2, x.2.1, x.2.2 ) ) _ _ _ ) <;> aesop;
    refine le_trans h_count ?_;
    rw [ ← Finset.card_biUnion ];
    · exact Finset.card_le_card fun x hx => by aesop;
    · exact fun x hx y hy hxy => Finset.disjoint_left.mpr fun p hp hp' => hxy <| by aesop;
  -- For each pair \((q_1, q_2)$ in $P$, there are at most 2 pairs \((q_3, q_4)$ in $P$ such that $q_1 * q_2 = q_3 * q_4$.
  have h_pair_count : ∀ q1 q2 : ℕ, q1 ∈ P → q2 ∈ P → Finset.card (Finset.filter (fun (p : ℕ × ℕ) => p.1 * p.2 = q1 * q2) (P ×ˢ P)) ≤ 2 := by
    intros q1 q2 hq1 hq2
    have h_pair_count : ∀ p : ℕ × ℕ, p ∈ Finset.filter (fun (p : ℕ × ℕ) => p.1 * p.2 = q1 * q2) (P ×ˢ P) → p = (q1, q2) ∨ p = (q2, q1) := by
      simp +zetaDelta at *;
      intro a b ha hb hab; have := prod_two_primes_eq ( hP a ha ) ( hP b hb ) ( hP q1 hq1 ) ( hP q2 hq2 ) hab; aesop;
    exact le_trans ( Finset.card_le_card ( show { p ∈ P ×ˢ P | p.1 * p.2 = q1 * q2 } ⊆ { ( q1, q2 ), ( q2, q1 ) } by intros p hp; simpa using h_pair_count p hp ) ) ( Finset.card_insert_le _ _ );
  refine le_trans h_count ?_;
  rw [ show { p ∈ P ×ˢ P ×ˢ P ×ˢ P | p.1 * p.2.1 = p.2.2.1 * p.2.2.2 } = Finset.biUnion ( P ×ˢ P ) ( fun p => Finset.image ( fun q => ( p.1, p.2, q.1, q.2 ) ) ( Finset.filter ( fun q => q.1 * q.2 = p.1 * p.2 ) ( P ×ˢ P ) ) ) from ?_ ];
  · refine' le_trans ( Finset.card_biUnion_le ) _;
    exact le_trans ( Finset.sum_le_sum fun x hx => Finset.card_image_le.trans ( h_pair_count _ _ ( Finset.mem_product.mp hx |>.1 ) ( Finset.mem_product.mp hx |>.2 ) ) ) ( by norm_num [ sq, mul_comm ] );
  · ext ⟨a, b, c, d⟩; simp [Finset.mem_biUnion, Finset.mem_image];
    grind +splitImp

/-
**Fourth-moment large-sieve bound.**  Applying the multiplicative large sieve to
the ordered-factorization sequence `b_j` of the layer `𝒫_j`, and restricting to prime
moduli (where nonprincipal characters are primitive and `p/φ(p) ≥ 1`), gives
`∑_{p ≤ e^v} ∑_{χ≠1} |∑_{q∈𝒫_j} χ(q)|⁴ ≤ C·e^{2v}·M_j²` with an absolute constant.
-/
lemma fourth_moment_ls_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r j : ℕ), 2 ≤ r → j ∈ Finset.Icc 1 r →
      ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊).filter (fun p => Nat.Prime p),
        ∑ χ : DirichletCharacter ℂ p,
          (if χ ≠ 1 then ‖∑ q ∈ primeLayer r j, χ q‖ ^ 4 else 0)
      ≤ C * Real.exp (2 * vParam r) * ((primeLayer r j).card : ℝ) ^ 2 := by
  obtain ⟨ C, hC₀, hC ⟩ := multiplicative_large_sieve;
  refine' ⟨ 8 * C, mul_pos ( by norm_num ) hC₀, fun r j hr₁ hr₂ => _ ⟩;
  -- Apply the large sieve with $N = \lfloor e^{u_j} \rfloor^2$ and $Q = \lfloor e^{v_r} \rfloor$.
  have h_large_sieve : (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊), (∑ χ : DirichletCharacter ℂ p, if χ ≠ 1 then ‖∑ q ∈ primeLayer r j, (χ q : ℂ)‖ ^ 4 else 0)) ≤ C * (⌊Real.exp (uParam r j)⌋₊ ^ 2 + ⌊Real.exp (vParam r)⌋₊ ^ 2) * (∑ n ∈ Finset.Icc 1 (⌊Real.exp (uParam r j)⌋₊ ^ 2), (bcount (primeLayer r j) n : ℝ) ^ 2) := by
    have h_large_sieve : ∀ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊), (∑ χ : DirichletCharacter ℂ p, if χ ≠ 1 then ‖∑ q ∈ primeLayer r j, (χ q : ℂ)‖ ^ 4 else 0) ≤ (p : ℝ) / (Nat.totient p) * (∑ χ : DirichletCharacter ℂ p, if χ.IsPrimitive then ‖∑ n ∈ Finset.Icc 1 (⌊Real.exp (uParam r j)⌋₊ ^ 2), (bcount (primeLayer r j) n : ℂ) * χ n‖ ^ 2 else 0) := by
      intro p hp
      have h_char_sq : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖∑ q ∈ primeLayer r j, (χ q : ℂ)‖ ^ 4 = ‖∑ n ∈ Finset.Icc 1 (⌊Real.exp (uParam r j)⌋₊ ^ 2), (bcount (primeLayer r j) n : ℂ) * χ n‖ ^ 2 := by
        intro χ hχ
        have h_char_sq : (∑ q ∈ primeLayer r j, (χ q : ℂ)) ^ 2 = ∑ n ∈ Finset.Icc 1 (⌊Real.exp (uParam r j)⌋₊ ^ 2), (bcount (primeLayer r j) n : ℂ) * χ n := by
          convert char_sq_eq_bcount_sum ( primeLayer r j ) ( ⌊Real.exp ( uParam r j ) ⌋₊ ^ 2 ) p χ _ using 1;
          simp +zetaDelta at *;
          exact fun q1 hq1 q2 hq2 => ⟨ Nat.mul_pos ( Nat.Prime.pos ( by unfold primeLayer at hq1; aesop ) ) ( Nat.Prime.pos ( by unfold primeLayer at hq2; aesop ) ), by nlinarith [ show q1 ≤ ⌊Real.exp ( uParam r j ) ⌋₊ from by unfold primeLayer at hq1; aesop, show q2 ≤ ⌊Real.exp ( uParam r j ) ⌋₊ from by unfold primeLayer at hq2; aesop ] ⟩;
        rw [ ← h_char_sq, norm_pow ] ; ring;
      have h_char_sq : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ.IsPrimitive := by
        intro χ hχ_ne_one
        have h_conductor : χ.conductor = p := by
          have h_conductor : χ.conductor ∣ p := by
            exact χ.conductor_dvd_level
          rw [ Nat.dvd_prime ( Finset.mem_filter.mp hp |>.2 ) ] at h_conductor;
          haveI : NeZero p := ⟨(Finset.mem_filter.mp hp).2.ne_zero⟩
          exact h_conductor.resolve_left (fun hc => hχ_ne_one ((χ.eq_one_iff_conductor_eq_one).2 hc))
        exact h_conductor;
      rw [ Finset.mul_sum _ _ _ ];
      refine' Finset.sum_le_sum fun χ _ => _;
      by_cases h : χ = 1 <;> simp_all +decide;
      · positivity;
      · exact le_mul_of_one_le_left ( sq_nonneg _ ) ( by rw [ le_div_iff₀ ( Nat.cast_pos.mpr <| Nat.totient_pos.mpr hp.2.pos ) ] ; norm_cast; linarith [ Nat.totient_le p ] );
    refine le_trans ( Finset.sum_le_sum h_large_sieve ) ?_;
    convert hC ( ⌊Real.exp ( uParam r j ) ⌋₊ ^ 2 ) ⌊Real.exp ( vParam r ) ⌋₊ ( fun n => bcount ( primeLayer r j ) n ) |> le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ ) fun _ _ _ => mul_nonneg ( div_nonneg ( Nat.cast_nonneg _ ) ( Nat.cast_nonneg _ ) ) ( Finset.sum_nonneg fun _ _ => by positivity ) ) using 1;
    norm_num;
  -- Bound the sum of squares of bcount by 2 times the square of the cardinality of primeLayer r j.
  have h_bcount_sq_sum : (∑ n ∈ Finset.Icc 1 (⌊Real.exp (uParam r j)⌋₊ ^ 2), (bcount (primeLayer r j) n : ℝ) ^ 2) ≤ 2 * (primeLayer r j).card ^ 2 := by
    convert bcount_sq_sum_le ( primeLayer r j ) _ _ using 1;
    exact fun q hq => Finset.mem_filter.mp hq |>.2.1;
  -- Bound the sum of squares of bcount by 2 times the square of the cardinality of primeLayer r j, and use the fact that $vParam r \geq uParam r j$.
  have h_bound : (⌊Real.exp (uParam r j)⌋₊ ^ 2 + ⌊Real.exp (vParam r)⌋₊ ^ 2 : ℝ) ≤ 2 * Real.exp (2 * vParam r) := by
    have h_bound : (⌊Real.exp (uParam r j)⌋₊ : ℝ) ^ 2 ≤ Real.exp (2 * uParam r j) ∧ (⌊Real.exp (vParam r)⌋₊ : ℝ) ^ 2 ≤ Real.exp (2 * vParam r) := by
      exact ⟨ by rw [ two_mul, Real.exp_add ] ; exact le_trans ( pow_le_pow_left₀ ( Nat.cast_nonneg _ ) ( Nat.floor_le ( Real.exp_nonneg _ ) ) _ ) ( by norm_num [ sq, Real.exp_add ] ), by rw [ two_mul, Real.exp_add ] ; exact le_trans ( pow_le_pow_left₀ ( Nat.cast_nonneg _ ) ( Nat.floor_le ( Real.exp_nonneg _ ) ) _ ) ( by norm_num [ sq, Real.exp_add ] ) ⟩;
    have h_bound : uParam r j ≤ vParam r := by
      unfold uParam vParam deltaParam alphaParam; norm_num;
      exact mul_nonneg ( sub_nonneg.2 <| Nat.cast_le.2 <| Finset.mem_Icc.1 hr₂ |>.2 ) <| div_nonneg ( by positivity ) <| Real.log_nonneg <| Nat.one_le_cast.2 <| by linarith;
    linarith [ Real.exp_le_exp.mpr ( mul_le_mul_of_nonneg_left h_bound zero_le_two ) ];
  refine le_trans h_large_sieve ?_;
  refine le_trans ( mul_le_mul_of_nonneg_left h_bcount_sq_sum <| by positivity ) ?_;
  nlinarith [ show 0 ≤ C * ( primeLayer r j |> Finset.card : ℝ ) ^ 2 by positivity ]

end Erdos768
open scoped Classical BigOperators
open Finset

namespace Erdos768

/-
**Counting form of Lemma 3.1.**  Let `G` be a finite abelian group,
`S_j ⊆ ℕ` nonempty finite index sets, and `f_j : ℕ → G`.  If every nonprincipal
Fourier coefficient of the pushforward of uniform-on-`S_j` is at most `ρ`
(equivalently `‖∑_{q∈S_j} χ(f_j q)‖ ≤ ρ·|S_j|`), `mρ ≤ 1`, and
`2^m/|G| ≥ Λ₀`, then the number of tuples `s ∈ ∏_j S_j` for which no nonempty
subset of `{f_j(s_j)}` sums to `0` is at most `C₁·|G|/2^m·∏_j|S_j|`.
-/
private noncomputable def layerPMF (S : Finset ℕ) (h : S.Nonempty) : PMF ℕ :=
  PMF.ofFinset (fun q => if q ∈ S then ((S.card : ENNReal)⁻¹) else 0) S
    (by simp [Finset.sum_const, nsmul_eq_mul]; exact ENNReal.mul_inv_cancel (by exact_mod_cast Finset.card_ne_zero.mpr h) (by simp)) (by simp)
@[simp] private lemma layerPMF_apply (S : Finset ℕ) (h : S.Nonempty) (q : ℕ) :
    layerPMF S h q = if q ∈ S then (S.card : ENNReal)⁻¹ else 0 := rfl

theorem subset_product_count :
    ∃ (Λ₀ C₁ : ℝ), 0 < Λ₀ ∧ 0 < C₁ ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (m : ℕ)
        (S : Fin m → Finset ℕ) (f : Fin m → ℕ → G) (ρ : ℝ),
        (∀ j, (S j).Nonempty) →
        (∀ j, ∀ χ : AddChar G ℂ, χ ≠ 1 →
            ‖∑ q ∈ S j, χ (f j q)‖ ≤ ρ * ((S j).card : ℝ)) →
        (m : ℝ) * ρ ≤ 1 →
        Λ₀ ≤ (2 : ℝ) ^ m / (Fintype.card G : ℝ) →
        (((Fintype.piFinset S).filter
            (fun s => ∀ J : Finset (Fin m), J.Nonempty →
              ∑ j ∈ J, f j (s j) ≠ 0)).card : ℝ)
          ≤ C₁ * (Fintype.card G : ℝ) / (2 : ℝ) ^ m * ∏ j, ((S j).card : ℝ) := by
  obtain ⟨ Λ₀, C₁, hΛ₀, hC₁, h ⟩ := subset_product_core;
  refine' ⟨ Λ₀, C₁, hΛ₀, hC₁, fun G _ _ m S f ρ hSne hFourier hmρ hΛ => _ ⟩;
  convert mul_le_mul_of_nonneg_right ( h G m ( fun j => PMF.map ( f j ) ( layerPMF ( S j ) ( hSne j ) ) ) ρ _ hmρ hΛ ) ( show 0 ≤ ( ∏ j : Fin m, ( S j |> Finset.card : ℝ ) ) by exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _ ) using 1;
  · -- By definition of $μ$, we know that \((μ j (ω j)).toReal = ((S j).filter (fun q => f j q = ω j)).card / (S j).card$.
    have hμ : ∀ j ω, ((PMF.map (f j) (layerPMF (S j) (hSne j)) ω).toReal) = ((S j).filter (fun q => f j q = ω)).card / (S j).card := by
      intro j ω;
      rw [ PMF.map_apply ];
      rw [ tsum_eq_sum ];
      any_goals exact S j;
      · simp +decide [ Finset.sum_ite, layerPMF_apply ];
        simp +decide [ eq_comm, Finset.filter_inter ];
        ring;
      · simp +contextual [ layerPMF_apply ];
    simp +decide only [hμ, mul_comm];
    simp +decide [ Finset.prod_div_distrib, Finset.mul_sum, Finset.sum_ite ];
    rw [ Finset.sum_congr rfl fun x hx => by rw [ mul_div_cancel₀ _ <| Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr <| ne_of_gt <| Finset.card_pos.mpr <| hSne _ ] ] ; norm_cast;
    rw [ show ( Finset.filter ( fun s : Fin m → ℕ => ∀ J : Finset ( Fin m ), J.Nonempty → ¬∑ j ∈ J, f j ( s j ) = 0 ) ( Fintype.piFinset S ) ) = Finset.biUnion ( Finset.filter ( fun ω : Fin m → G => ∀ J : Finset ( Fin m ), J.Nonempty → ¬∑ j ∈ J, ω j = 0 ) ( Finset.univ : Finset ( Fin m → G ) ) ) ( fun ω => Finset.filter ( fun s : Fin m → ℕ => ∀ j, f j ( s j ) = ω j ) ( Fintype.piFinset S ) ) from ?_, Finset.card_biUnion ];
    · refine' Finset.sum_congr rfl fun x hx => _;
      rw [ ← Fintype.card_piFinset ];
      congr with s ; simp +decide;
      exact ⟨ fun h j => ⟨ h.1 j, h.2 j ⟩, fun h => ⟨ fun j => h j |>.1, fun j => h j |>.2 ⟩ ⟩;
    · intros ω hω ω' hω' hωω';
      simp +decide [ Finset.disjoint_left ];
      grind +splitIndPred;
    · ext; simp [Finset.mem_biUnion];
      exact ⟨ fun h => ⟨ _, h.2, h.1, fun j => rfl ⟩, by rintro ⟨ a, ha₁, ha₂, ha₃ ⟩ ; exact ⟨ ha₂, fun J hJ => by simpa only [ ha₃ ] using ha₁ J hJ ⟩ ⟩;
  · intro j χ hχ;
    -- By definition of $μ$, we know that
    have hμ : ∑ g : G, (PMF.map (f j) (layerPMF (S j) (hSne j)) g).toReal * χ g = (∑ q ∈ S j, χ (f j q)) / (S j).card := by
      simp +decide [ PMF.map_apply, Finset.sum_div _ _ _ ];
      rw [ ← Finset.sum_subset ( Finset.subset_univ ( Finset.image ( f j ) ( S j ) ) ) ];
      · rw [ Finset.sum_image' ];
        intro i hi; rw [ tsum_eq_sum ];
        any_goals exact S j;
        · simp +decide [ Finset.sum_ite, div_eq_mul_inv, mul_comm, mul_left_comm ];
          rw [ Finset.sum_congr rfl fun x hx => by rw [ show f j x = f j i from (Finset.mem_filter.mp hx).2 ] ] ; simp +decide [ mul_assoc, mul_comm ];
          simp +decide [ eq_comm, Finset.filter_inter ];
        · grind;
      · intro x hx hx'; rw [ tsum_eq_single ( Classical.choose ( hSne j ) ) ] <;> simp +contextual [ Classical.choose_spec ( hSne j ) ] ;
        · exact Or.inl ( by rw [ if_neg ( by intro h; exact hx' <| h.symm ▸ Finset.mem_image_of_mem _ ( Classical.choose_spec ( hSne j ) ) ) ] ; norm_num );
        · exact fun y hy₁ hy₂ hy₃ => hx' <| hy₂ ▸ Finset.mem_image_of_mem _ hy₃;
    rw [ hμ, norm_div ];
    rw [ div_le_iff₀ ] <;> norm_cast <;> norm_num [ hSne j ];
    exact hFourier j χ hχ

/-
**Fintype-indexed counting form.**  Same as `subset_product_count` but with an
arbitrary finite index type `ι` in place of `Fin m`.  Obtained from the `Fin m`
version by transporting along an equivalence `ι ≃ Fin (Fintype.card ι)`.
-/
set_option maxHeartbeats 1000000 in
theorem subset_product_count_fintype :
    ∃ (Λ₀ C₁ : ℝ), 0 < Λ₀ ∧ 0 < C₁ ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G]
        (ι : Type) [Fintype ι] [DecidableEq ι]
        (S : ι → Finset ℕ) (f : ι → ℕ → G) (ρ : ℝ),
        (∀ j, (S j).Nonempty) →
        (∀ j, ∀ χ : AddChar G ℂ, χ ≠ 1 →
            ‖∑ q ∈ S j, χ (f j q)‖ ≤ ρ * ((S j).card : ℝ)) →
        (Fintype.card ι : ℝ) * ρ ≤ 1 →
        Λ₀ ≤ (2 : ℝ) ^ (Fintype.card ι) / (Fintype.card G : ℝ) →
        (((Fintype.piFinset S).filter
            (fun s => ∀ J : Finset ι, J.Nonempty →
              ∑ j ∈ J, f j (s j) ≠ 0)).card : ℝ)
          ≤ C₁ * (Fintype.card G : ℝ) / (2 : ℝ) ^ (Fintype.card ι) * ∏ j, ((S j).card : ℝ) := by
  obtain ⟨ Λ₀, C₁, hΛ₀, hC₁, h ⟩ := subset_product_count;
  refine' ⟨ Λ₀, C₁, hΛ₀, hC₁, _ ⟩;
  intro G _ _ ι _ _ S f ρ hSne hFourier hmρ hΛ;
  specialize h G ( Fintype.card ι ) ( fun k => S ( Fintype.equivFin ι |>.symm k ) ) ( fun k => f ( Fintype.equivFin ι |>.symm k ) ) ρ;
  convert h ( fun j => hSne _ ) ( fun j χ hχ => hFourier _ _ hχ ) hmρ hΛ using 1;
  · refine' congr_arg _ ( Finset.card_bij ( fun s hs => fun k => s ( Fintype.equivFin ι |>.symm k ) ) _ _ _ ) <;> simp +decide [ Fintype.mem_piFinset ];
    · intro a ha₁ ha₂; refine' ⟨ fun j => ha₁ _, fun J hJ => _ ⟩ ; contrapose! ha₂; simp_all +decide ;
      use Finset.image ( fun x => ( Fintype.equivFin ι ).symm x ) J; aesop;
    · exact fun a₁ ha₁ ha₂ a₂ ha₃ ha₄ h => funext fun x => by simpa using congr_fun h ( Fintype.equivFin ι x ) ;
    · intro b hb hb'; use fun j => b ( Fintype.equivFin ι j ) ; simp +decide ;
      refine' ⟨ _, _ ⟩;
      · exact fun a => by simpa using hb ( Fintype.equivFin ι a ) ;
      · intro J hJ; specialize hb' ( Finset.image ( Fintype.equivFin ι ) J ) ; simp_all +decide [ Finset.Nonempty ] ;
  · rw [ ← Equiv.prod_comp ( Fintype.equivFin ι ) ] ; aesop

end Erdos768

-- Counting, cleaning and interpolation adapted from RequestProject/LowerBound.lean,
-- LowerBoundCount.lean and Main.lean at the Apache-2.0 revision cited above.
open scoped Classical BigOperators
open Finset Filter
namespace Erdos768

private theorem vParam_ratio : Tendsto (fun r : ℕ => vParam r / (r:ℝ)) atTop (nhds alphaParam) := by
  have hLog : Tendsto (fun r : ℕ => Real.log r / (r:ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Pi.div_def] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_nhds_zero_nat).const_mul alphaParam
  have h' := h.sub (hLog.const_mul 10)
  simp only [sub_zero, mul_one, mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  dsimp [vParam]
  field_simp [Nat.cast_ne_zero.mpr hr.ne']
  <;> ring

def LayerEstimate : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j)
        ≤ ((primeLayer r j).card : ℝ)


/-
**Markov step.**  Combining `fourth_moment_ls_bound` with Markov's inequality,
the number of bad primes is `≤ C·(20r)⁴·e^{2v}/M²`.  (When `M = 0` both sides are
`0`, using the `x/0 = 0` convention.)
-/
lemma fourth_moment_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (r j : ℕ), 2 ≤ r → j ∈ Finset.Icc 1 r →
      (((Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊).filter
          (fun p => Nat.Prime p ∧ ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
            (primeLayer r j).card / (20 * (r : ℝ)) <
              ‖∑ q ∈ primeLayer r j, χ q‖)).card : ℝ)
        ≤ C * (20 * (r : ℝ)) ^ 4 * Real.exp (2 * vParam r)
            / ((primeLayer r j).card : ℝ) ^ 2 := by
  obtain ⟨ C, hC₀, hC ⟩ := fourth_moment_ls_bound;
  refine' ⟨ C, hC₀, _ ⟩;
  intro r j hr hj
  by_cases hM : (primeLayer r j).card = 0;
  · aesop;
  · rw [ le_div_iff₀ ( by positivity ) ];
    have h_markov : (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊), ∑ χ : DirichletCharacter ℂ p, (if χ ≠ 1 then ‖∑ q ∈ primeLayer r j, χ q‖ ^ 4 else 0)) ≥ (∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ (primeLayer r j).card / (20 * r : ℝ) < ‖∑ q ∈ primeLayer r j, χ q‖) (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊), ((primeLayer r j).card / (20 * r : ℝ)) ^ 4) := by
      refine' le_trans ( Finset.sum_le_sum fun p hp => _ ) ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
      · obtain ⟨ χ, hχ₁, hχ₂ ⟩ := Finset.mem_filter.mp hp |>.2.2;
        exact le_trans ( pow_le_pow_left₀ ( by positivity ) hχ₂.le 4 ) ( Finset.single_le_sum ( fun x _ => by positivity ) ( Finset.mem_univ χ ) |> le_trans ( by aesop ) );
      · exact fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hx |>.1, Finset.mem_filter.mp hx |>.2.1 ⟩;
      · exact fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity;
    simp_all +decide [ div_pow, mul_pow ];
    rw [ mul_div, div_le_iff₀ ] at h_markov <;> nlinarith [ hC r j hr hj.1 hj.2, show ( 0 : ℝ ) < 20 ^ 4 * r ^ 4 by positivity, show ( 0 : ℝ ) < ( primeLayer r j |> Finset.card ) ^ 2 by exact sq_pos_of_pos <| Nat.cast_pos.mpr <| Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty hM ]

/-
**Asymptotic step.**  For every `ε > 0`, eventually in `r`, uniformly over
`j ∈ [1,r]`, `C·(20r)⁴·e^{2v}/M_j² ≤ e^{εr}` (all logarithmic factors are `o(r)`
by the layer-size lower bound `hLayer`).
-/
set_option maxHeartbeats 1600000 in
lemma fourth_moment_asymp (hLayer : LayerEstimate) (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      C * (20 * (r : ℝ)) ^ 4 * Real.exp (2 * vParam r)
          / ((primeLayer r j).card : ℝ) ^ 2
        ≤ Real.exp (ε * r) := by
  -- By hLayer, eventually ∀j∈[1,r], M ≥ L_j := (1-e^{-δ})e^{u}/(2u) where δ=deltaParam r.
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℕ, ∀ r ≥ R1, ∀ j ∈ Finset.Icc 1 r, (primeLayer r j).card ≥ ((1 / 2 * (deltaParam r) * Real.exp (uParam r j)) / (2 * uParam r j)) := by
    have hL_lower_bound : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j) ≤ ((primeLayer r j).card : ℝ) := by
      exact hLayer;
    have hL_lower_bound : ∀ᶠ r in atTop, deltaParam r ∈ Set.Ioc 0 1 := by
      have hL_lower_bound : Filter.Tendsto (fun r : ℕ => deltaParam r) Filter.atTop (nhds 0) := by
        exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
      filter_upwards [ hL_lower_bound.eventually ( gt_mem_nhds zero_lt_one ), Filter.eventually_gt_atTop 1 ] with r hr₁ hr₂ using ⟨ by exact div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr hr₂ ) ), hr₁.le ⟩;
    have hL_lower_bound : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, uParam r j ≥ 1 := by
      have hL_lower_bound : ∀ᶠ r in atTop, vParam r ≥ 1 + deltaParam r * (r : ℝ) := by
        have hL_lower_bound : ∀ᶠ r in atTop, (alphaParam * ((r : ℝ) - 1) - 10 * Real.log r) ≥ 1 + (8 * alphaParam / Real.log r) * (r : ℝ) := by
          have hL_lower_bound : Filter.Tendsto (fun r : ℝ => (alphaParam * (r - 1) - 10 * Real.log r - 1 - 8 * alphaParam / Real.log r * r) / r) Filter.atTop (nhds (alphaParam)) := by
            have hL_lower_bound : Filter.Tendsto (fun r : ℝ => alphaParam - alphaParam / r - 10 * Real.log r / r - 1 / r - 8 * alphaParam / Real.log r) Filter.atTop (nhds (alphaParam)) := by
              have hL_lower_bound : Filter.Tendsto (fun r : ℝ => 10 * Real.log r / r) Filter.atTop (nhds 0) := by
                -- Let $y = \frac{1}{x}$, so we can rewrite the limit as $\lim_{y \to 0^+} 10y \log(1/y)$.
                suffices h_log_recip : Filter.Tendsto (fun y : ℝ => 10 * y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
                  exact h_log_recip.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
                norm_num;
                exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 10 );
              exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_const_nhds.div_atTop Filter.tendsto_id ) ) hL_lower_bound ) ( tendsto_const_nhds.div_atTop Filter.tendsto_id ) ) ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop ) ) ) ( by norm_num );
            refine hL_lower_bound.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by simp [ hr.ne', mul_sub, sub_div, mul_div_assoc ] );
          have := hL_lower_bound.eventually ( lt_mem_nhds <| show alphaParam > 0 from Real.log_pos one_lt_two );
          filter_upwards [ this, Filter.eventually_gt_atTop 0 ] with x hx₁ hx₂ using by rw [ lt_div_iff₀ hx₂ ] at hx₁; linarith;
        exact hL_lower_bound.natCast_atTop.mono fun r hr => hr;
      filter_upwards [ hL_lower_bound, ‹∀ᶠ r in atTop, deltaParam r ∈ Set.Ioc 0 1› ] with r hr₁ hr₂ j hj;
      unfold uParam at *; nlinarith [ hr₂.1, hr₂.2, show ( j : ℝ ) ≤ r by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ;
    have hL_lower_bound : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, (1 - Real.exp (-deltaParam r)) ≥ deltaParam r / 2 := by
      filter_upwards [ ‹∀ᶠ r in atTop, deltaParam r ∈ Set.Ioc 0 1› ] with r hr j hj using by nlinarith [ hr.1, hr.2, Real.exp_pos ( -deltaParam r ), Real.exp_neg ( deltaParam r ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( deltaParam r ) ) ), Real.add_one_le_exp ( deltaParam r ), Real.add_one_le_exp ( -deltaParam r ) ] ;
    simp +zetaDelta at *;
    obtain ⟨ R1, hR1 ⟩ := ‹∃ a, ∀ b : ℕ, a ≤ b → ∀ j : ℕ, 1 ≤ j → j ≤ b → ( 1 - Real.exp ( -deltaParam b ) ) * Real.exp ( uParam b j ) / ( 2 * uParam b j ) ≤ ↑ ( # ( primeLayer b j ) ) ›; obtain ⟨ R2, hR2 ⟩ := ‹∃ a, ∀ b : ℕ, a ≤ b → 0 < deltaParam b ∧ deltaParam b ≤ 1›; obtain ⟨ R3, hR3 ⟩ := ‹∃ a, ∀ b : ℕ, a ≤ b → ∀ j : ℕ, 1 ≤ j → j ≤ b → 1 ≤ uParam b j›; obtain ⟨ R4, hR4 ⟩ := hL_lower_bound; use Max.max R1 ( Max.max R2 ( Max.max R3 R4 ) ) ; intros r hr j hj₁ hj₂; specialize hR1 r ( le_trans ( le_max_left _ _ ) hr ) j hj₁ hj₂; specialize hR2 r ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hr ) ; specialize hR3 r ( le_trans ( le_max_of_le_right ( le_max_of_le_right ( le_max_left _ _ ) ) ) hr ) j hj₁ hj₂; specialize hR4 r ( le_trans ( le_max_of_le_right ( le_max_of_le_right ( le_max_right _ _ ) ) ) hr ) j hj₁ hj₂;
    exact le_trans ( by rw [ div_le_div_iff_of_pos_right ( by positivity ) ] ; nlinarith [ Real.exp_pos ( uParam r j ) ] ) hR1;
  -- By hLayer, eventually ∀j∈[1,r], M ≥ L_j := (1-e^{-δ})e^{u}/(2u) where δ=deltaParam r. Also eventually δ∈(0,1], u ≥ 1 (since u≥u_1→∞), and using 1-e^{-δ} ≥ δ/2 we get L_j ≥ δ e^{u}/(4u) > 0.
  have hR1_pos : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, 0 < deltaParam r ∧ 0 < uParam r j := by
    have hR1_pos : ∀ᶠ r in Filter.atTop, 0 < deltaParam r ∧ 0 < uParam r 1 := by
      have hR1_pos : Filter.Tendsto (fun r : ℕ => uParam r 1) Filter.atTop Filter.atTop := by
        unfold uParam vParam deltaParam alphaParam;
        -- We'll use the fact that $Real.log r$ grows slower than $r$ to show that the expression tends to infinity.
        have h_log_growth : Filter.Tendsto (fun r : ℕ => (Real.log 2 * (r - 1) - 10 * Real.log r) / r) Filter.atTop (nhds (Real.log 2)) := by
          exact vParam_ratio
        have h_log_growth : Filter.Tendsto (fun r : ℕ => (Real.log 2 * (r - 1) - 10 * Real.log r) - (r - 1) * (8 * Real.log 2 / Real.log r)) Filter.atTop Filter.atTop := by
          have h_log_growth : Filter.Tendsto (fun r : ℕ => (Real.log 2 * (r - 1) - 10 * Real.log r) / r - (1 - 1 / (r : ℝ)) * (8 * Real.log 2 / Real.log r)) Filter.atTop (nhds (Real.log 2)) := by
            have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).mul ((tendsto_const_nhds (x := 8 * Real.log 2)).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
            simpa using h_log_growth.sub h
          have h_log_growth : Filter.Tendsto (fun r : ℕ => r * ((Real.log 2 * (r - 1) - 10 * Real.log r) / r - (1 - 1 / (r : ℝ)) * (8 * Real.log 2 / Real.log r))) Filter.atTop Filter.atTop := by
            apply Filter.Tendsto.atTop_mul_pos;
            exacts [ show 0 < Real.log 2 by positivity, tendsto_natCast_atTop_atTop, h_log_growth ];
          refine h_log_growth.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ mul_sub, mul_div_cancel₀ _ ( by positivity ) ] ; simp [ hr.ne', mul_sub, sub_mul, div_eq_mul_inv ] );
        aesop;
      filter_upwards [ hR1_pos.eventually_gt_atTop 0, Filter.eventually_gt_atTop 1 ] with r hr₁ hr₂ using ⟨ div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr hr₂ ) ), hr₁ ⟩;
    filter_upwards [ hR1_pos, Filter.eventually_ge_atTop 1 ] with r hr₁ hr₂ j hj₁;
    simp_all +decide [ uParam ];
    nlinarith [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith, show ( j : ℝ ) ≤ r by norm_cast; linarith ];
  -- Step 2 (take logs; reduce to an r-only bound). Since the RHS-to-bound is positive, it is ≤ e^{εr} iff its log ≤ εr.
  have h_log_bound : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, Real.log (C * (20 * r) ^ 4 * Real.exp (2 * vParam r) / ((1 / 2 * deltaParam r * Real.exp (uParam r j) / (2 * uParam r j)) ^ 2)) ≤ ε * r := by
    -- Now 2v - 2u = 2(v-u) = 2((r:ℝ)-j)δ ≤ 2(r-1)δ ≤ 16 α r/log r (since δ = 8α/log r and (r-1)≤r).
    have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, Real.log (C * (20 * r) ^ 4 * Real.exp (2 * vParam r) / ((1 / 2 * deltaParam r * Real.exp (uParam r j) / (2 * uParam r j)) ^ 2)) ≤ Real.log C + 4 * Real.log (20 * r) + 16 * alphaParam * r / Real.log r + Real.log 16 + 2 * Real.log (vParam r) - 2 * Real.log (8 * alphaParam) + 2 * Real.log (Real.log r) := by
      have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, Real.log (C * (20 * r) ^ 4 * Real.exp (2 * vParam r) / ((1 / 2 * deltaParam r * Real.exp (uParam r j) / (2 * uParam r j)) ^ 2)) ≤ Real.log C + 4 * Real.log (20 * r) + 2 * vParam r - 2 * Real.log (deltaParam r) + 2 * Real.log (uParam r j) - 2 * uParam r j + Real.log 16 := by
        filter_upwards [ hR1_pos, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂;
        intro j hj; rw [ Real.log_div, Real.log_mul, Real.log_mul ] <;> norm_num <;> try positivity;
        · rw [ Real.log_div, Real.log_mul, Real.log_mul ] <;> norm_num <;> try linarith [ hr₁ j hj ];
          rw [ Real.log_mul, Real.log_mul ] <;> norm_num <;> try linarith [ hr₁ j hj ];
          rw [ show ( 16 : ℝ ) = 2 ^ 4 by norm_num, Real.log_pow ] ; norm_num [ Real.log_div ] ; ring_nf ; norm_num;
        · exact ⟨ hC.ne', hr₂.ne' ⟩;
        · exact ⟨ hC.ne', hr₂.ne' ⟩;
        · exact ⟨ ne_of_gt ( hr₁ j hj |>.1 ), ne_of_gt ( hr₁ j hj |>.2 ) ⟩;
      have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, 2 * vParam r - 2 * uParam r j ≤ 16 * alphaParam * r / Real.log r := by
        filter_upwards [ hR1_pos ] with r hr j hj;
        unfold uParam deltaParam; ring_nf; norm_num;
        exact mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.log_nonneg ( by norm_num ) ) ) ( inv_nonneg.mpr ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith [ Finset.mem_Icc.mp hj ] ) ) ) );
      have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, -2 * Real.log (deltaParam r) = -2 * Real.log (8 * alphaParam) + 2 * Real.log (Real.log r) := by
        filter_upwards [ hR1_pos, Filter.eventually_gt_atTop 1 ] with r hr₁ hr₂;
        intro j hj; rw [ show deltaParam r = 8 * alphaParam / Real.log r from rfl ] ; rw [ Real.log_div ( by exact ne_of_gt <| mul_pos ( by norm_num ) <| Real.log_pos one_lt_two ) ( by exact ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hr₂ ) ] ; ring;
      have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, 2 * Real.log (uParam r j) ≤ 2 * Real.log (vParam r) := by
        have h_log_bound_step : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, uParam r j ≤ vParam r := by
          simp +zetaDelta at *;
          exact ⟨ 1, fun r hr j hj₁ hj₂ => sub_le_self _ <| mul_nonneg ( sub_nonneg.mpr <| Nat.cast_le.mpr hj₂ ) <| div_nonneg ( mul_nonneg ( by norm_num ) <| Real.log_nonneg one_le_two ) <| Real.log_nonneg <| Nat.one_le_cast.mpr <| by linarith ⟩;
        filter_upwards [ h_log_bound_step, hR1_pos ] with r hr₁ hr₂ using fun j hj => mul_le_mul_of_nonneg_left ( Real.log_le_log ( hr₂ j hj |>.2 ) ( hr₁ j hj ) ) zero_le_two;
      filter_upwards [ ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, Real.log ( C * ( 20 * r ) ^ 4 * Real.exp ( 2 * vParam r ) / ( 1 / 2 * deltaParam r * Real.exp ( uParam r j ) / ( 2 * uParam r j ) ) ^ 2 ) ≤ Real.log C + 4 * Real.log ( 20 * r ) + 2 * vParam r - 2 * Real.log ( deltaParam r ) + 2 * Real.log ( uParam r j ) - 2 * uParam r j + Real.log 16›, ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, 2 * vParam r - 2 * uParam r j ≤ 16 * alphaParam * r / Real.log r›, ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, -2 * Real.log ( deltaParam r ) = -2 * Real.log ( 8 * alphaParam ) + 2 * Real.log ( Real.log r )›, ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, 2 * Real.log ( uParam r j ) ≤ 2 * Real.log ( vParam r )› ] with r hr₁ hr₂ hr₃ hr₄ using fun j hj => by linarith [ hr₁ j hj, hr₂ j hj, hr₃ j hj, hr₄ j hj ] ;
    -- Each summand divided by r tends to 0 — constants/r→0; log(20r)/r→0; (16α/log r)→0; log(vParam r)/r→0 (since vParam r ~ αr, log ~ log r, /r→0); log(log r)/r→0.
    have h_log_bound_step2 : Filter.Tendsto (fun r : ℕ => (Real.log C + 4 * Real.log (20 * r) + 16 * alphaParam * r / Real.log r + Real.log 16 + 2 * Real.log (vParam r) - 2 * Real.log (8 * alphaParam) + 2 * Real.log (Real.log r)) / (r : ℝ)) Filter.atTop (nhds 0) := by
      -- We'll use the fact that $\log(v_r) / r \to 0$ as $r \to \infty$.
      have h_log_v_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (vParam r) / (r : ℝ)) Filter.atTop (nhds 0) := by
        -- We'll use the fact that $v_r \sim \alpha r$ as $r \to \infty$.
        have h_v_r_sim : Filter.Tendsto (fun r : ℕ => vParam r / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
          exact vParam_ratio
        have h_log_v_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (vParam r / (r : ℝ)) / (r : ℝ)) Filter.atTop (nhds 0) := by
          simpa using Filter.Tendsto.div_atTop ( Filter.Tendsto.log h_v_r_sim <| by norm_num [ alphaParam ] ) tendsto_natCast_atTop_atTop;
        have h_log_v_r_div_r : Filter.Tendsto (fun r : ℕ => (Real.log (vParam r / (r : ℝ)) + Real.log (r : ℝ)) / (r : ℝ)) Filter.atTop (nhds 0) := by
          have h_log_v_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (r : ℝ) / (r : ℝ)) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
            suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          simpa [ add_div ] using Filter.Tendsto.add ‹Tendsto ( fun r : ℕ => Real.log ( vParam r / ( r : ℝ ) ) / ( r : ℝ ) ) atTop ( nhds 0 ) › h_log_v_r_div_r;
        refine h_log_v_r_div_r.congr' ?_;
        filter_upwards [ h_v_r_sim.eventually ( lt_mem_nhds <| show alphaParam > 0 from Real.log_pos one_lt_two ) ] with r hr using by rw [ Real.log_div ( by aesop ) ( by aesop ) ] ; ring;
      -- We'll use the fact that $\log(\log r) / r \to 0$ as $r \to \infty$.
      have h_log_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (Real.log r) / (r : ℝ)) Filter.atTop (nhds 0) := by
        -- We can use the fact that $\frac{\log \log r}{r}$ tends to $0$ as $r$ tends to infinity.
        have h_log_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (Real.log r) / Real.log r) Filter.atTop (nhds 0) := by
          have h_log_log_r_div_r : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$, so we can rewrite the limit as $\lim_{y \to 0^+} y \log(1/y)$.
            suffices h_log_recip : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          exact h_log_log_r_div_r.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
        refine' squeeze_zero_norm' _ h_log_log_r_div_r;
        filter_upwards [ Filter.eventually_gt_atTop 2 ] with n hn using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg <| show 1 ≤ Real.log n from by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( n : ℝ ) ≥ 3 by norm_cast ] ) <| by positivity ) ] ; exact div_le_div_of_nonneg_left ( Real.log_nonneg <| show 1 ≤ Real.log n from by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( n : ℝ ) ≥ 3 by norm_cast ] ) ( Real.log_pos <| by norm_num; linarith ) <| by linarith [ Real.log_le_sub_one_of_pos <| show 0 < ( n : ℝ ) by positivity ] ;
      -- We'll use the fact that $\log(20r) / r \to 0$ as $r \to \infty$.
      have h_log_20r_div_r : Filter.Tendsto (fun r : ℕ => Real.log (20 * r) / (r : ℝ)) Filter.atTop (nhds 0) := by
        have h_log_20r_div_r : Filter.Tendsto (fun r : ℕ => (Real.log 20 + Real.log r) / (r : ℝ)) Filter.atTop (nhds 0) := by
          -- We can use the fact that $\frac{\log r}{r}$ tends to $0$ as $r$ tends to infinity.
          have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
            suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          simpa [ add_div, div_eq_mul_inv, add_mul ] using Filter.Tendsto.add ( (tendsto_const_nhds (x := Real.log 20)).mul tendsto_inv_atTop_nhds_zero_nat ) h_log_r_div_r;
        refine h_log_20r_div_r.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ Real.log_mul ( by positivity ) ( by positivity ) ] );
      -- We'll use the fact that $16 * \alpha * r / \log r / r \to 0$ as $r \to \infty$.
      have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => 16 * alphaParam * r / Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
        norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
        exact le_trans ( Filter.Tendsto.const_mul _ <| Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with r hr; aesop ) <| tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) <| by norm_num;
      ring_nf;
      convert Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( tendsto_inv_atTop_nhds_zero_nat.mul_const ( Real.log C ) ) ( h_log_r_div_r ) ) ( h_log_20r_div_r.const_mul 4 ) ) ( tendsto_inv_atTop_nhds_zero_nat.mul_const ( Real.log 16 ) ) ) ( Filter.Tendsto.sub ( h_log_v_r_div_r.const_mul 2 ) ( tendsto_inv_atTop_nhds_zero_nat.mul_const ( 2 * Real.log ( alphaParam * 8 ) ) ) ) ) ( h_log_log_r_div_r.const_mul 2 ) using 1
      · funext r; ring_nf
      · norm_num
    filter_upwards [ h_log_bound_step, h_log_bound_step2.eventually ( gt_mem_nhds <| show 0 < ε by positivity ), Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ hr₃;
    exact fun j hj => le_trans ( hr₁ j hj ) ( by rw [ div_lt_iff₀ ( by positivity ) ] at hr₂; linarith );
  filter_upwards [ hR1_pos, h_log_bound, Filter.eventually_ge_atTop R1 ] with r hr₁ hr₂ hr₃;
  intro j hj
  specialize hr₂ j hj
  have h_exp_bound : C * (20 * r) ^ 4 * Real.exp (2 * vParam r) / ((1 / 2 * deltaParam r * Real.exp (uParam r j) / (2 * uParam r j)) ^ 2) ≤ Real.exp (ε * r) := by
    rwa [ Real.log_le_iff_le_exp ( div_pos ( mul_pos ( mul_pos hC ( pow_pos ( by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ) _ ) ) ( Real.exp_pos _ ) ) ( sq_pos_of_pos ( div_pos ( mul_pos ( mul_pos ( by norm_num ) ( hr₁ j hj |>.1 ) ) ( Real.exp_pos _ ) ) ( mul_pos ( by norm_num ) ( hr₁ j hj |>.2 ) ) ) ) ) ] at hr₂;
  refine le_trans ?_ h_exp_bound;
  gcongr;
  · exact sq_pos_of_pos ( div_pos ( mul_pos ( mul_pos ( by norm_num ) ( hr₁ j hj |>.1 ) ) ( Real.exp_pos _ ) ) ( mul_pos zero_lt_two ( hr₁ j hj |>.2 ) ) );
  · exact div_nonneg ( mul_nonneg ( mul_nonneg ( by norm_num ) ( le_of_lt ( hr₁ j hj |>.1 ) ) ) ( Real.exp_nonneg _ ) ) ( mul_nonneg zero_le_two ( le_of_lt ( hr₁ j hj |>.2 ) ) );
  · exact hR1 r hr₃ j hj

/-- **Lemma 5.1 (fourth-moment cleaning).**  For each layer `j`, the set `ℬ_j` of
primes `p ≤ e^v` admitting a nonprincipal character `χ (mod p)` with
`|∑_{q ∈ 𝒫_j} χ(q)| > M_j/(20r)` is of size `exp(o(r))`. -/
theorem fourth_moment_cleaning (hLayer : LayerEstimate) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      (((Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊).filter
          (fun p => Nat.Prime p ∧ ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
            (primeLayer r j).card / (20 * (r : ℝ)) <
              ‖∑ q ∈ primeLayer r j, χ q‖)).card : ℝ)
        ≤ Real.exp (ε * r) := by
  intro ε hε
  obtain ⟨C, hC, hcard⟩ := fourth_moment_card_le
  filter_upwards [(fourth_moment_asymp hLayer) C hC ε hε, Filter.eventually_ge_atTop 2]
    with r hasymp hr j hj
  exact le_trans (hcard r j hr hj) (hasymp j hj)

/-- The exceptional (bad) primes `ℬ = ⋃_j ℬ_j` removed in the cleaning step. -/
noncomputable def badSet (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).biUnion (fun j =>
    (Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊).filter
      (fun p => Nat.Prime p ∧ ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
        (primeLayer r j).card / (20 * (r : ℝ)) < ‖∑ q ∈ primeLayer r j, χ q‖))

/-- The cleaned prime layer `𝒫_j^* = 𝒫_j ∖ ℬ`. -/
noncomputable def cleanLayer (r j : ℕ) : Finset ℕ := primeLayer r j \ badSet r

/-
**Size of the exceptional set.**  `|ℬ| = exp(o(r))`: for every `ε > 0`,
eventually `|ℬ| ≤ e^{εr}`.
-/
lemma badSet_card_small (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ((badSet r).card : ℝ) ≤ Real.exp (ε * r) := by
  have h_card_bound : ∀ᶠ r : ℕ in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, ((Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊).filter (fun p => Nat.Prime p ∧ ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ (primeLayer r j).card / (20 * (r : ℝ)) < ‖∑ q ∈ primeLayer r j, χ q‖)).card ≤ Real.exp ((ε / 2) * r) := by
    convert (fourth_moment_cleaning hLayer) ( ε / 2 ) ( half_pos hε ) using 1;
  have h_card_bound : ∀ᶠ r : ℕ in Filter.atTop, (badSet r).card ≤ r * Real.exp ((ε / 2) * r) := by
    filter_upwards [ h_card_bound, Filter.eventually_ge_atTop 1 ] with r hr₁ hr₂;
    refine' le_trans ( Nat.cast_le.mpr <| Finset.card_biUnion_le ) _;
    simpa using Finset.sum_le_sum hr₁;
  have h_card_bound : ∀ᶠ r : ℕ in Filter.atTop, (r : ℝ) ≤ Real.exp ((ε / 2) * r) := by
    have h_card_bound : Filter.Tendsto (fun r : ℕ => (r : ℝ) / Real.exp ((ε / 2) * r)) Filter.atTop (nhds 0) := by
      -- Let $y = \frac{\epsilon}{2} r$, therefore the limit becomes $\lim_{y \to \infty} \frac{y}{e^y}$.
      suffices h_lim_y : Filter.Tendsto (fun y : ℝ => y / Real.exp y) Filter.atTop (nhds 0) by
        have := h_lim_y.comp ( tendsto_natCast_atTop_atTop.const_mul_atTop ( by positivity : 0 < ε / 2 ) );
        convert this.const_mul ( 2 / ε ) using 2 <;> norm_num [ Function.comp, mul_div, mul_comm, hε.ne' ];
      simpa [ Real.exp_neg, div_eq_mul_inv ] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;
    filter_upwards [ h_card_bound.eventually ( gt_mem_nhds zero_lt_one ) ] with r hr using by rw [ div_lt_one ( Real.exp_pos _ ) ] at hr; linarith;
  filter_upwards [ ‹∀ᶠ r : ℕ in atTop, ( # ( badSet r ) : ℝ ) ≤ r * Real.exp ( ε / 2 * r ) ›, h_card_bound ] with r hr₁ hr₂ using le_trans hr₁ <| by rw [ show ε * r = ε / 2 * r + ε / 2 * r by ring ] ; rw [ Real.exp_add ] ; nlinarith [ Real.exp_pos ( ε / 2 * r ) ] ;

/-
**Exponential lower bound on the raw layer sizes.**  For every `ε > 0`,
eventually in `r`, every layer has `M_j ≥ e^{(α-ε)r}`.
-/
lemma layer_card_ge_exp (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      Real.exp ((alphaParam - ε) * r) ≤ ((primeLayer r j).card : ℝ) := by
  -- By definition of $uParam$, we know that for large enough $r$, $uParam r 1 \geq 1$.
  have h_uParam1_ge_1 : ∀ᶠ r in Filter.atTop, 1 ≤ uParam r 1 := by
    have h_uParam1_ge_1 : Filter.Tendsto (fun r : ℕ => uParam r 1 / (r : ℝ)) Filter.atTop (nhds alphaParam) := by
      unfold uParam vParam deltaParam;
      -- Simplify the expression inside the limit.
      suffices h_simplify : Filter.Tendsto (fun r : ℕ => alphaParam * (1 - 1 / (r : ℝ)) - 10 * Real.log r / (r : ℝ) - 8 * alphaParam / Real.log r * (1 - 1 / (r : ℝ))) Filter.atTop (nhds (alphaParam)) by
        refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr; rw [ one_sub_div ( by positivity ) ] ; ring );
      -- We'll use the fact that $\frac{\log r}{r}$ tends to $0$ as $r$ tends to infinity.
      have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
        suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
          exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      norm_num [ mul_div_assoc ] at *;
      exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( Filter.Tendsto.mul ( tendsto_const_nhds.mul ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ) ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) ) ( by norm_num );
    have := h_uParam1_ge_1.eventually ( lt_mem_nhds <| show alphaParam > 1 / 2 by exact Real.log_two_gt_d9.trans_le' <| by norm_num );
    filter_upwards [ this, Filter.eventually_gt_atTop 2 ] with r hr₁ hr₂ using by rw [ lt_div_iff₀ ( by positivity ) ] at hr₁; nlinarith [ show ( r : ℝ ) ≥ 3 by norm_cast ] ;
  -- By definition of $deltaParam$, we know that for large enough $r$, $deltaParam r \in (0, 1)$.
  have h_deltaParam_lt_1 : ∀ᶠ r in Filter.atTop, deltaParam r ∈ Set.Ioo 0 1 := by
    norm_num [ deltaParam ];
    obtain ⟨ N, hN ⟩ := Metric.tendsto_atTop.mp ( show Filter.Tendsto ( fun r : ℕ => 8 * alphaParam / Real.log r ) Filter.atTop ( nhds 0 ) from tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) 1 zero_lt_one ; use N + 2 ; intros ;
    exact ⟨ div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( by norm_cast; linarith ) ), by linarith [ abs_lt.mp ( hN _ ( by linarith ) ) ] ⟩;
  -- By definition of $uParam$, we know that for large enough $r$, $uParam r j \geq uParam r 1$.
  have h_uParam_ge_uParam1 : ∀ᶠ r in Filter.atTop, ∀ j ∈ Finset.Icc 1 r, uParam r j ≥ uParam r 1 := by
    filter_upwards [ h_deltaParam_lt_1 ] with r hr j hj;
    unfold uParam; norm_num; nlinarith [ hr.1, hr.2, show ( j : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp hj ], show ( r : ℝ ) ≥ j by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ;
  -- By definition of $B$, we know that for large enough $r$, $B r / r \to \alphaParam$.
  have h_B_div_r_tendsto : Filter.Tendsto (fun r : ℕ => (Real.log (1 - Real.exp (-deltaParam r)) + uParam r 1 - Real.log (2 * uParam r 1)) / (r : ℝ)) Filter.atTop (nhds alphaParam) := by
    -- We'll use the fact that $uParam r 1 \sim \alpha r$ and $\log(2 * uParam r 1) \sim \log r$.
    have h_uParam1 : Filter.Tendsto (fun r : ℕ => uParam r 1 / (r : ℝ)) Filter.atTop (nhds alphaParam) := by
      unfold uParam vParam deltaParam;
      -- We can simplify the expression inside the limit.
      suffices h_simplify : Filter.Tendsto (fun r : ℕ => alphaParam * (1 - 1 / (r : ℝ)) - 10 * (Real.log r / (r : ℝ)) - 8 * alphaParam / Real.log r * (1 - 1 / (r : ℝ))) Filter.atTop (nhds alphaParam) by
        refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by simp [ hr.ne', mul_sub, sub_mul, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv ] );
      -- We'll use the fact that $\frac{\log r}{r} \to 0$ as $r \to \infty$.
      have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
        suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
          exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
      exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( Filter.Tendsto.mul ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ) ) ( by norm_num );
    -- We'll use the fact that $\log(2 * uParam r 1) \sim \log r$.
    have h_log_uParam1 : Filter.Tendsto (fun r : ℕ => Real.log (2 * uParam r 1) / (r : ℝ)) Filter.atTop (nhds 0) := by
      have h_log_uParam1 : Filter.Tendsto (fun r : ℕ => Real.log (uParam r 1) / (r : ℝ)) Filter.atTop (nhds 0) := by
        have h_log_uParam1 : Filter.Tendsto (fun r : ℕ => Real.log (uParam r 1) / (uParam r 1) * (uParam r 1 / (r : ℝ))) Filter.atTop (nhds 0) := by
          have h_log_uParam1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$, so we can rewrite the limit as $\lim_{y \to 0^+} y \log(1/y)$.
            suffices h_log_recip : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          convert h_log_uParam1.comp ( show Filter.Tendsto ( fun r : ℕ => uParam r 1 ) Filter.atTop ( Filter.atTop ) from ?_ ) |> Filter.Tendsto.mul <| h_uParam1 using 2 <;> norm_num;
          have h_uParam1_inf : Filter.Tendsto (fun r : ℕ => uParam r 1 / (r : ℝ) * (r : ℝ)) Filter.atTop Filter.atTop := by
            apply Filter.Tendsto.pos_mul_atTop;
            exacts [ show 0 < alphaParam by exact Real.log_pos one_lt_two, h_uParam1, tendsto_natCast_atTop_atTop ];
          exact h_uParam1_inf.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr; rw [ div_mul_cancel₀ _ ( by positivity ) ] );
        refine h_log_uParam1.congr' ( by filter_upwards [ h_uParam1_ge_1 ] with r hr using by rw [ div_mul_div_cancel₀ ( by linarith ) ] );
      have h_log_uParam1 : Filter.Tendsto (fun r : ℕ => (Real.log 2 + Real.log (uParam r 1)) / (r : ℝ)) Filter.atTop (nhds 0) := by
        simpa [ add_div, div_eq_mul_inv, add_mul ] using Filter.Tendsto.add ( (tendsto_const_nhds (x := Real.log 2)).mul tendsto_inv_atTop_nhds_zero_nat ) h_log_uParam1;
      refine h_log_uParam1.congr' ( by filter_upwards [ h_uParam1_ge_1 ] with r hr using by rw [ Real.log_mul ( by positivity ) ( by positivity ) ] );
    -- We'll use the fact that $\log(1 - \exp(-\deltaParam r)) \sim \log(\deltaParam r)$.
    have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => Real.log (1 - Real.exp (-deltaParam r)) / (r : ℝ)) Filter.atTop (nhds 0) := by
      have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => Real.log (deltaParam r) / (r : ℝ)) Filter.atTop (nhds 0) := by
        have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => Real.log (8 * alphaParam / Real.log r) / (r : ℝ)) Filter.atTop (nhds 0) := by
          have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => Real.log (8 * alphaParam) / (r : ℝ) - Real.log (Real.log r) / (r : ℝ)) Filter.atTop (nhds 0) := by
            have h_log_log_r : Filter.Tendsto (fun r : ℕ => Real.log (Real.log r) / (r : ℝ)) Filter.atTop (nhds 0) := by
              have h_log_log_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
                -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
                suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
                  exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
                norm_num;
                exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
              refine' squeeze_zero_norm' _ h_log_log_r;
              filter_upwards [ Filter.eventually_gt_atTop 2 ] with n hn using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg <| by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( n : ℝ ) ≥ 3 by norm_cast ] ) <| by positivity ) ] ; exact div_le_div_of_nonneg_right ( le_trans ( Real.log_le_sub_one_of_pos <| Real.log_pos <| by norm_cast; linarith ) <| by norm_num ) <| by positivity;
            simpa [div_eq_mul_inv] using Filter.Tendsto.sub ( (tendsto_const_nhds (x := Real.log (8 * alphaParam))).mul tendsto_inv_atTop_nhds_zero_nat ) h_log_log_r;
          refine h_log_deltaParam.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with r hr using by rw [ Real.log_div ( by exact ne_of_gt <| mul_pos ( by norm_num ) <| Real.log_pos one_lt_two ) ( by exact ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hr ) ] ; ring );
        exact h_log_deltaParam;
      have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => (Real.log (1 - Real.exp (-deltaParam r)) - Real.log (deltaParam r)) / (r : ℝ)) Filter.atTop (nhds 0) := by
        have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => Real.log ((1 - Real.exp (-deltaParam r)) / deltaParam r)) Filter.atTop (nhds 0) := by
          have h_log_deltaParam : Filter.Tendsto (fun r : ℕ => (1 - Real.exp (-deltaParam r)) / deltaParam r) Filter.atTop (nhds 1) := by
            have h_log_deltaParam : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
              simpa [ div_eq_inv_mul ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( hasDerivAt_const 0 1 ) ( HasDerivAt.exp ( hasDerivAt_neg 0 ) ) );
            refine' h_log_deltaParam.comp _;
            rw [ tendsto_nhdsWithin_iff ];
            exact ⟨ tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ), h_deltaParam_lt_1.mono fun r hr => hr.1 ⟩;
          simpa using Filter.Tendsto.log h_log_deltaParam;
        have := h_log_deltaParam.div_atTop tendsto_natCast_atTop_atTop;
        refine' this.congr' ( by filter_upwards [ h_deltaParam_lt_1 ] with r hr using by rw [ Real.log_div ( by exact ne_of_gt <| sub_pos.mpr <| Real.exp_lt_one_iff.mpr <| neg_lt_zero.mpr hr.1 ) ( by exact ne_of_gt hr.1 ) ] );
      convert h_log_deltaParam.add ‹Tendsto ( fun r : ℕ => Real.log ( deltaParam r ) / ( r : ℝ ) ) atTop ( nhds 0 ) › using 2 <;> ring;
    convert h_log_deltaParam.add ( h_uParam1.sub h_log_uParam1 ) using 2 <;> ring;
  -- By definition of $B$, we know that for large enough $r$, $B r \geq (\alphaParam - \epsilon) r$.
  have h_B_ge : ∀ᶠ r in Filter.atTop, Real.log (1 - Real.exp (-deltaParam r)) + uParam r 1 - Real.log (2 * uParam r 1) ≥ (alphaParam - ε) * (r : ℝ) := by
    have := h_B_div_r_tendsto.eventually ( lt_mem_nhds <| show alphaParam > alphaParam - ε by linarith );
    filter_upwards [ this, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ using by rw [ lt_div_iff₀ ( Nat.cast_pos.mpr hr₂ ) ] at hr₁; linarith;
  filter_upwards [ h_B_ge, h_uParam1_ge_1, h_deltaParam_lt_1, h_uParam_ge_uParam1, hLayer ] with r hr₁ hr₂ hr₃ hr₄ hr₅ j hj₁;
  refine le_trans ?_ ( hr₅ j hj₁ );
  rw [ le_div_iff₀ ];
  · have h_exp_log : Real.exp (Real.log (1 - Real.exp (-deltaParam r)) + uParam r 1 - Real.log (2 * uParam r 1)) ≤ (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j) := by
      rw [ Real.exp_sub, Real.exp_add, Real.exp_log ( show 0 < 1 - Real.exp ( -deltaParam r ) from sub_pos.mpr <| Real.exp_lt_one_iff.mpr <| neg_lt_zero.mpr hr₃.1 ), Real.exp_log <| show 0 < 2 * uParam r 1 from mul_pos zero_lt_two <| by linarith ];
      rw [ div_le_div_iff₀ ] <;> try linarith [ hr₄ j hj₁ ];
      rw [ mul_assoc, mul_assoc ];
      rw [ mul_le_mul_iff_right₀ ( sub_pos.mpr <| Real.exp_lt_one_iff.mpr <| neg_lt_zero.mpr hr₃.1 ) ];
      rw [ ← div_le_div_iff₀ ] <;> try linarith [ hr₄ j hj₁ ];
      have h_exp_log : ∀ x y : ℝ, 1 ≤ x → x ≤ y → Real.exp x / x ≤ Real.exp y / y := by
        intros x y hx hy
        have h_deriv_pos : ∀ x : ℝ, 1 < x → deriv (fun x => Real.exp x / x) x > 0 := by
          intro x hx; norm_num [ Real.differentiableAt_exp, ne_of_gt ( zero_lt_one.trans hx ) ];
          exact div_pos ( by nlinarith [ Real.exp_pos x, Real.add_one_le_exp x ] ) ( sq_pos_of_pos ( by linarith ) );
        by_contra h_contra;
        have := exists_deriv_eq_slope ( f := fun x => Real.exp x / x ) ( show x < y from hy.lt_of_ne ( by rintro rfl; norm_num at h_contra ) ) ; norm_num at this;
        exact absurd ( this ( ContinuousOn.div ( Real.continuousOn_exp ) continuousOn_id fun x hx => by linarith [ hx.1 ] ) ( DifferentiableOn.div ( Real.differentiable_exp.differentiableOn ) differentiableOn_id fun x hx => by linarith [ hx.1 ] ) ) ( by rintro ⟨ c, ⟨ hxc, hcy ⟩, hcd ⟩ ; have := h_deriv_pos c ( by linarith ) ; rw [ hcd, div_eq_mul_inv ] at this; nlinarith [ inv_mul_cancel₀ ( by linarith : ( y - x ) ≠ 0 ) ] );
      convert mul_le_mul_of_nonneg_left ( h_exp_log ( uParam r 1 ) ( uParam r j ) hr₂ ( hr₄ j hj₁ ) ) ( show ( 0 : ℝ ) ≤ 1 / 2 by norm_num ) using 1 <;> ring;
    rw [ le_div_iff₀ ( mul_pos zero_lt_two ( by linarith [ hr₄ j hj₁ ] ) ) ] at h_exp_log;
    exact le_trans ( mul_le_mul_of_nonneg_right ( Real.exp_le_exp.mpr hr₁ ) ( mul_nonneg zero_le_two ( by linarith [ hr₄ j hj₁ ] ) ) ) h_exp_log;
  · linarith [ hr₄ j hj₁ ]

/-
The cleaned layers are eventually nonempty, uniformly in `j`.
-/
lemma cleanLayer_card_pos (hLayer : LayerEstimate) :
    ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, 0 < (cleanLayer r j).card := by
  -- Use `(layer_card_ge_exp hLayer)` and `(badSet_card_small hLayer)` to find `r ≥ R`, apply `Finset.le_card_sdiff`.
  have h:
    ∀ᶠ r : ℕ in atTop,
      ((badSet r).card : ℝ) < Real.exp ((alphaParam / 2) * r) := by
        have := (badSet_card_small hLayer) ( alphaParam / 4 ) ( by exact div_pos ( Real.log_pos one_lt_two ) zero_lt_four );
        filter_upwards [ this, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ using lt_of_le_of_lt hr₁ ( Real.exp_lt_exp.mpr <| by nlinarith [ show 0 < alphaParam by exact Real.log_pos one_lt_two, show ( r : ℝ ) ≥ 1 by exact_mod_cast hr₂ ] )
  have h' :
    ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      Real.exp ((alphaParam / 2) * r) ≤ ((primeLayer r j).card : ℝ) := by
        convert (layer_card_ge_exp hLayer) ( alphaParam / 2 ) ( by exact div_pos ( Real.log_pos one_lt_two ) zero_lt_two ) using 2 ; ring_nf;
  filter_upwards [ h, h' ] with r hr₁ hr₂ j hj₁; specialize hr₂ j hj₁; simp_all +decide [ cleanLayer ] ;
  contrapose! hr₁;
  exact hr₂.trans ( mod_cast Finset.card_le_card <| Finset.subset_iff.mpr fun x hx => by rw [ Finset.ext_iff ] at hr₁; specialize hr₁ x; aesop )

/-- Unit of `q` modulo `p` (junk value `1` when `q` is not a unit mod `p`). -/
noncomputable def unitOf (p q : ℕ) : (ZMod p)ˣ :=
  if h : IsUnit ((q : ℕ) : ZMod p) then h.unit else 1

/-- The `j`-th cleaned layer re-indexed by `Fin r` (so `j = k+1 ∈ [1,r]`). -/
noncomputable def LF (r : ℕ) (k : Fin r) : Finset ℕ := cleanLayer r (k.val + 1)

/-- Tuple `s` is *good for index `i`* if some nonempty subset of the **other**
coordinates multiplies to `1 (mod s i)` — a Sylow witness for the factor `s i`. -/
def subProdGoodP (r : ℕ) (s : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, ∃ J : Finset (Fin r), J.Nonempty ∧ i ∉ J ∧ (∏ k ∈ J, s k) % (s i) = 1

/-- Tuple `s` is *bad for index `i`* if no nonempty subset of the other
coordinates multiplies to `1 (mod s i)`. -/
def badForI (r : ℕ) (i : Fin r) (s : Fin r → ℕ) : Prop :=
  ∀ J : Finset (Fin r), J.Nonempty → i ∉ J → (∏ k ∈ J, s k) % (s i) ≠ 1

/-- **Bridge.**  A nonprincipal additive character of `(ℤ/pℤ)ˣ` (written
additively) is the restriction of a nonprincipal Dirichlet character mod `p`. -/
lemma dirichlet_of_addChar {p : ℕ} [Fact p.Prime]
    (χ : AddChar (Additive (ZMod p)ˣ) ℂ) (hχ : χ ≠ 1) :
    ∃ ψ : DirichletCharacter ℂ p, ψ ≠ 1 ∧
      ∀ a : (ZMod p)ˣ, ψ (a : ZMod p) = χ (Additive.ofMul a) := by
  set u : (ZMod p)ˣ →* ℂ := χ.toMonoidHom with hu
  have hval : ∀ a : (ZMod p)ˣ,
      (MulChar.ofUnitHom u.toHomUnits) (a : ZMod p) = χ (Additive.ofMul a) := by
    intro a
    rw [MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits, hu]
    exact AddChar.toMonoidHom_apply χ (Additive.ofMul a)
  refine ⟨MulChar.ofUnitHom u.toHomUnits, ?_, hval⟩
  intro h
  apply hχ
  ext x
  have hx : χ x =
      (MulChar.ofUnitHom u.toHomUnits) ((Additive.toMul x : (ZMod p)ˣ) : ZMod p) := by
    rw [hval]; rfl
  rw [hx, h]
  simp

/-
**Dirichlet-character clean Fourier bound.**  If `p ∈ 𝒫_i^*` then for every
layer `j` and every nonprincipal `ψ (mod p)`, `‖∑_{q∈𝒫_j^*} ψ(q)‖ ≤ |𝒫_j^*|/(10r)`.
-/
lemma cleanLayer_dirichlet_fourier (hLayer : LayerEstimate) :
    ∀ᶠ r : ℕ in atTop, ∀ i ∈ Finset.Icc 1 r, ∀ p ∈ cleanLayer r i,
      ∀ j ∈ Finset.Icc 1 r, ∀ ψ : DirichletCharacter ℂ p, ψ ≠ 1 →
        ‖∑ q ∈ cleanLayer r j, ψ q‖ ≤ ((cleanLayer r j).card : ℝ) / (10 * r) := by
  -- Let `α := alphaParam = Real.log 2`.
  set α := alphaParam with hα_def
  have hα_pos : 0 < α := Real.log_pos one_lt_two;
  -- Gather eventual hypotheses.
  obtain ⟨hr₁, hr₂⟩ : (∀ᶠ r : ℕ in atTop, ((badSet r).card : ℝ) ≤ Real.exp ((α / 4) * r)) ∧ (∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, Real.exp ((3 * α / 4) * r) ≤ ((primeLayer r j).card : ℝ)) := by
    constructor;
    · exact (badSet_card_small hLayer) ( α / 4 ) ( by positivity );
    · have := (layer_card_ge_exp hLayer) ( α / 4 ) ( by positivity );
      grind;
  obtain ⟨hr₃, hr₄⟩ : (∀ᶠ r : ℕ in atTop, 2 * (10 * r + 1) ≤ Real.exp ((α / 2) * r)) ∧ (∀ᶠ r : ℕ in atTop, 0 ≤ deltaParam r) := by
    have hr₃ : Filter.Tendsto (fun r : ℕ => (2 * (10 * r + 1) : ℝ) / Real.exp ((α / 2) * r)) Filter.atTop (nhds 0) := by
      -- We can factor out the constant $2$ and use the fact that $\frac{r}{e^{cr}}$ tends to $0$ as $r$ tends to infinity for any $c > 0$.
      have h_factor : Filter.Tendsto (fun r : ℕ => (r : ℝ) / Real.exp ((α / 2) * r)) Filter.atTop (nhds 0) := by
        -- Let $y = \frac{\alpha}{2} r$, therefore the limit becomes $\lim_{y \to \infty} \frac{y}{e^y}$.
        suffices h_lim_y : Filter.Tendsto (fun y : ℝ => y / Real.exp y) Filter.atTop (nhds 0) by
          have := h_lim_y.comp ( tendsto_natCast_atTop_atTop.const_mul_atTop ( show 0 < α / 2 by positivity ) );
          convert this.const_mul ( 2 / α ) using 2 <;> norm_num [ Function.comp, mul_div, mul_comm, hα_pos.ne' ];
        simpa [ Real.exp_neg, div_eq_mul_inv ] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;
      convert h_factor.const_mul 20 |> Filter.Tendsto.add <| tendsto_inv_atTop_zero.comp ( Real.tendsto_exp_atTop.comp <| tendsto_natCast_atTop_atTop.const_mul_atTop ( show 0 < α / 2 by positivity ) ) |> Filter.Tendsto.const_mul 2 using 2 <;> ring_nf;
      norm_num [ mul_assoc, mul_comm, mul_left_comm ];
    exact ⟨ by filter_upwards [ hr₃.eventually ( gt_mem_nhds zero_lt_one ) ] with r hr using by rw [ div_lt_one ( Real.exp_pos _ ) ] at hr; exact_mod_cast hr.le, by filter_upwards [ Filter.eventually_gt_atTop 1 ] with r hr using div_nonneg ( mul_nonneg ( by norm_num ) hα_pos.le ) ( Real.log_nonneg ( by norm_cast; linarith ) ) ⟩;
  filter_upwards [ hr₁, hr₂, hr₃, hr₄, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ hr₃ hr₄ hr₅;
  intro i hi p hp j hj ψ hψ
  have h₁ : ‖∑ q ∈ primeLayer r j, (ψ q : ℂ)‖ ≤ ((primeLayer r j).card : ℝ) / (20 * r) := by
    have h₁ : p ∈ Finset.Icc 1 ⌊Real.exp (vParam r)⌋₊ ∧ Nat.Prime p := by
      simp_all +decide [ cleanLayer, primeLayer ];
      refine' le_trans hp.1.1.2 _;
      refine' Nat.floor_mono <| Real.exp_le_exp.mpr _;
      exact sub_le_self _ ( mul_nonneg ( sub_nonneg.mpr <| Nat.cast_le.mpr hi.2 ) hr₄ );
    have h₂ : p ∉ badSet r := by
      exact Finset.mem_sdiff.mp hp |>.2;
    contrapose! h₂;
    exact Finset.mem_biUnion.mpr ⟨ j, hj, Finset.mem_filter.mpr ⟨ h₁.1, h₁.2, ψ, hψ, h₂ ⟩ ⟩
  have h₂ : ‖∑ q ∈ (primeLayer r j ∩ badSet r), (ψ q : ℂ)‖ ≤ (badSet r).card := by
    refine' le_trans ( norm_sum_le _ _ ) _;
    refine' le_trans ( Finset.sum_le_sum fun x hx => show ‖ψ x‖ ≤ 1 from _ ) _;
    · convert ψ.norm_le_one x using 1;
    · norm_num;
      exact Finset.card_le_card fun x hx => by aesop;
  have h₃ : ‖∑ q ∈ cleanLayer r j, (ψ q : ℂ)‖ ≤ ((primeLayer r j).card : ℝ) / (20 * r) + (badSet r).card := by
    convert le_trans ( norm_sub_le _ _ ) ( add_le_add h₁ h₂ ) using 1;
    rw [ ← Finset.sum_sdiff ( show primeLayer r j ∩ badSet r ⊆ primeLayer r j from Finset.inter_subset_left ) ];
    simp +decide [ cleanLayer ];
  have h₄ : ((cleanLayer r j).card : ℝ) ≥ ((primeLayer r j).card : ℝ) - (badSet r).card := by
    simp +decide [ cleanLayer ];
    exact_mod_cast by rw [ Finset.card_sdiff_add_card ] ; exact Finset.card_le_card fun x hx => by aesop;
  have h₅ : 2 * (10 * r + 1) * (badSet r).card ≤ (primeLayer r j).card := by
    have h₅ : 2 * (10 * r + 1) * (badSet r).card ≤ Real.exp ((α / 2) * r) * Real.exp ((α / 4) * r) := by
      exact mul_le_mul hr₃ hr₁ ( by positivity ) ( by positivity );
    have h₆ : Real.exp ((α / 2) * r) * Real.exp ((α / 4) * r) ≤ Real.exp ((3 * α / 4) * r) := by
      rw [ ← Real.exp_add ] ; ring_nf ; norm_num;
    exact_mod_cast h₅.trans ( h₆.trans ( hr₂ j hj ) );
  rw [ le_div_iff₀ ( by positivity ) ] at *;
  rw [ div_add', le_div_iff₀ ] at h₃ <;> nlinarith [ show ( r : ℝ ) ≥ 1 by norm_cast, show ( 2 * ( 10 * r + 1 ) * #(badSet r) : ℝ ) ≤ #(primeLayer r j) by exact_mod_cast h₅ ]

/-
**Additive-character clean Fourier bound.**  For `p ∈ 𝒫_i^*` and `j ≠ i`,
the pushforward Fourier coefficient of uniform-on-`𝒫_j^*` is `≤ 1/(10r)`.
-/
lemma cleanLayer_addChar_fourier (hLayer : LayerEstimate) :
    ∀ᶠ r : ℕ in atTop, ∀ i ∈ Finset.Icc 1 r, ∀ p ∈ cleanLayer r i,
      ∀ j ∈ Finset.Icc 1 r, j ≠ i →
        ∀ χ : AddChar (Additive (ZMod p)ˣ) ℂ, χ ≠ 1 →
          ‖∑ q ∈ cleanLayer r j, χ (Additive.ofMul (unitOf p q))‖
            ≤ (1 / (10 * r)) * ((cleanLayer r j).card : ℝ) := by
  -- By combining the results from (cleanLayer_dirichlet_fourier hLayer) and dirichlet_of_addChar, we can conclude the proof.
  have h_combined : ∀ᶠ r in Filter.atTop, ∀ i ∈ Finset.Icc 1 r, ∀ p ∈ cleanLayer r i, ∀ j ∈ Finset.Icc 1 r, j ≠ i → ∀ χ : AddChar (Additive (ZMod p)ˣ) ℂ, χ ≠ 1 → ‖∑ q ∈ cleanLayer r j, χ (Additive.ofMul (unitOf p q))‖ ≤ ((cleanLayer r j).card : ℝ) / (10 * r) := by
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ r ≥ N₁, ∀ i ∈ Finset.Icc 1 r, ∀ p ∈ cleanLayer r i, ∀ j ∈ Finset.Icc 1 r, j ≠ i → ∀ ψ : DirichletCharacter ℂ p, ψ ≠ 1 → ‖∑ q ∈ cleanLayer r j, ψ q‖ ≤ ((cleanLayer r j).card : ℝ) / (10 * r) := by
      have := (cleanLayer_dirichlet_fourier hLayer);
      exact Filter.eventually_atTop.mp ( this.mono fun r hr i hi p hp j hj hj' ψ hψ => hr i hi p hp j hj ψ hψ );
    refine' Filter.eventually_atTop.mpr ⟨ N₁ + 2, fun r hr i hi p hp j hj hij χ hχ => _ ⟩;
    have h_p_prime : Nat.Prime p := by
      exact Finset.mem_filter.mp ( Finset.mem_sdiff.mp hp |>.1 ) |>.2.1;
    have h_q_prime : ∀ q ∈ cleanLayer r j, Nat.Prime q ∧ q ≠ p := by
      intros q hq
      have hq_prime : Nat.Prime q := by
        exact Finset.mem_filter.mp ( Finset.mem_sdiff.mp hq |>.1 ) |>.2.1
      have hq_ne_p : q ≠ p := by
        intro hqp
        have h_interval : Real.exp (uParam r j - deltaParam r) < q ∧ q ≤ Real.exp (uParam r j) ∧ Real.exp (uParam r i - deltaParam r) < p ∧ p ≤ Real.exp (uParam r i) := by
          unfold cleanLayer at hp hq; simp_all +decide [ primeLayer ] ;
          exact ⟨ le_trans ( Nat.cast_le.mpr hq.1 ) ( Nat.floor_le ( Real.exp_nonneg _ ) ), le_trans ( Nat.cast_le.mpr hp.1.1.2 ) ( Nat.floor_le ( Real.exp_nonneg _ ) ) ⟩;
        have h_interval_disjoint : uParam r j - deltaParam r ≥ uParam r i ∨ uParam r i - deltaParam r ≥ uParam r j := by
          unfold uParam deltaParam; ring_nf;
          cases lt_or_gt_of_ne hij <;> first | left; nlinarith [ show ( i : ℝ ) + 1 ≤ j by exact_mod_cast ‹_›, show ( alphaParam : ℝ ) * ( Real.log r ) ⁻¹ > 0 by exact mul_pos ( show ( alphaParam : ℝ ) > 0 by exact Real.log_pos one_lt_two ) ( inv_pos.mpr ( Real.log_pos ( show ( r : ℝ ) > 1 by norm_cast; linarith ) ) ) ] | right; nlinarith [ show ( j : ℝ ) + 1 ≤ i by exact_mod_cast ‹_›, show ( alphaParam : ℝ ) * ( Real.log r ) ⁻¹ > 0 by exact mul_pos ( show ( alphaParam : ℝ ) > 0 by exact Real.log_pos one_lt_two ) ( inv_pos.mpr ( Real.log_pos ( show ( r : ℝ ) > 1 by norm_cast; linarith ) ) ) ] ;
        cases h_interval_disjoint <;> simp_all +decide; all_goals linarith [ Real.exp_le_exp.mpr ‹_› ]
      exact ⟨hq_prime, hq_ne_p⟩;
    obtain ⟨ψ, hψ1, hψval⟩ : ∃ ψ : DirichletCharacter ℂ p, ψ ≠ 1 ∧ ∀ a : (ZMod p)ˣ, ψ (a : ZMod p) = χ (Additive.ofMul a) := by
      haveI := Fact.mk h_p_prime; exact dirichlet_of_addChar χ hχ |> fun ⟨ ψ, hψ1, hψval ⟩ => ⟨ ψ, hψ1, fun a => hψval a ▸ rfl ⟩ ;
    convert hN₁ r ( by linarith ) i hi p hp j hj hij ψ hψ1 using 1;
    refine' congr_arg Norm.norm ( Finset.sum_congr rfl fun q hq => _ );
    have h_unit : IsUnit ((q : ℕ) : ZMod p) := by
      haveI := Fact.mk h_p_prime; exact IsUnit.mk0 _ ( by rw [ Ne.eq_def, ZMod.natCast_eq_zero_iff ] ; exact fun h => h_q_prime q hq |>.2 <| by have := Nat.prime_dvd_prime_iff_eq h_p_prime ( h_q_prime q hq |>.1 ) ; tauto ) ;
    convert hψval ( h_unit.unit ) |> Eq.symm using 1;
    all_goals simp [unitOf, h_unit]
  exact h_combined.mono fun r hr i hi p hp j hj hij χ hχ => by convert hr i hi p hp j hj hij χ hχ using 1 ; ring;

/-
A prime lies in at most one cleaned layer: the layer index is determined by the
prime (the layer intervals are pairwise disjoint).
-/
lemma layer_index_unique :
    ∀ᶠ r : ℕ in atTop, ∀ a ∈ Finset.Icc 1 r, ∀ b ∈ Finset.Icc 1 r, ∀ q : ℕ,
      q ∈ cleanLayer r a → q ∈ cleanLayer r b → a = b := by
  refine' Filter.eventually_atTop.mpr ⟨ 2, fun r hr => _ ⟩;
  intro a ha b hb q hqa hqb;
  -- By definition of `cleanLayer`, we know that `q` is in `primeLayer r a` and `primeLayer r b`.
  have hq_primeLayer_a : q ∈ primeLayer r a := by
    exact Finset.mem_sdiff.mp hqa |>.1
  have hq_primeLayer_b : q ∈ primeLayer r b := by
    exact Finset.mem_sdiff.mp hqb |>.1;
  unfold primeLayer at *; simp_all +decide [ Finset.mem_filter ] ;
  -- Since $a \neq b$, without loss of generality, assume $a < b$.
  wlog hlt : a < b generalizing a b;
  · grind;
  · -- Since $a < b$, we have $uParam r a \leq uParam r b - deltaParam r$.
    have h_uParam_le : uParam r a ≤ uParam r b - deltaParam r := by
      unfold uParam; ring_nf;
      nlinarith [ show ( a : ℝ ) + 1 ≤ b by norm_cast, show ( deltaParam r : ℝ ) ≥ 0 by exact div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( by norm_cast; linarith ) ) ];
    contrapose! hq_primeLayer_b;
    exact fun _ => le_trans ( Nat.cast_le.mpr hq_primeLayer_a.1.2 ) ( Nat.floor_le ( Real.exp_nonneg _ ) |> le_trans <| Real.exp_le_exp.mpr h_uParam_le )

/-- Each element of a cleaned layer `𝒫_j^*` (with `j ∈ [1,r]`) is a prime `≤ e^{u_j}`. -/
lemma mem_cleanLayer_le_exp {r j q : ℕ} (h : q ∈ cleanLayer r j) :
    Nat.Prime q ∧ (q : ℝ) ≤ Real.exp (uParam r j) := by
  have h' : q ∈ primeLayer r j := (Finset.mem_sdiff.mp h).1
  rw [primeLayer, Finset.mem_filter, Finset.mem_Icc] at h'
  exact ⟨h'.2.1, le_trans (Nat.cast_le.mpr h'.1.2) (Nat.floor_le (Real.exp_nonneg _))⟩

/-
The good tuples embed into `𝒜 ∩ [1, e^{L_r}]`, so their number is `≤ A(e^{L_r})`.
-/
lemma good_le_Acount :
    ∀ᶠ r : ℕ in atTop,
      (((Fintype.piFinset (LF r)).filter
          (fun s => SylowDivisor (∏ k, s k))).card : ℝ)
        ≤ (Acount (Real.exp (Lr r)) : ℝ) := by
  filter_upwards [ layer_index_unique, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂;
  -- Fix an `r` large enough so that `layer_index_unique` holds.
  have h_mapsTo : ∀ s ∈ (Fintype.piFinset (LF r)).filter (fun s => SylowDivisor (∏ k, s k)), (∏ k, s k) ∈ Finset.Icc 1 ⌊Real.exp (Lr r)⌋₊ := by
    intro s hs; refine' Finset.mem_Icc.mpr ⟨ _, _ ⟩ <;> norm_num at *;
    · exact Finset.prod_pos fun i _ => Nat.Prime.pos ( by have := hs.1 i; exact ( mem_cleanLayer_le_exp this ) |>.1 );
    · refine' Nat.le_floor _;
      -- By definition of `Lr`, we know that $\prod_{k=1}^r \exp(u_r(k)) = \exp(L_r)$.
      have h_prod_exp : ∏ k : Fin r, Real.exp (uParam r (k.val + 1)) = Real.exp (Lr r) := by
        rw [ ← Real.exp_sum, Lr ];
        erw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ add_comm, Finset.sum_range ];
      rw [ ← h_prod_exp, Nat.cast_prod ];
      exact Finset.prod_le_prod₀ ( fun _ _ => Nat.cast_nonneg _ ) fun i _ => by simpa using mem_cleanLayer_le_exp ( hs.1 i ) |>.2;
  have h_injOn : ∀ s s' : Fin r → ℕ, s ∈ (Fintype.piFinset (LF r)).filter (fun s => SylowDivisor (∏ k, s k)) → s' ∈ (Fintype.piFinset (LF r)).filter (fun s => SylowDivisor (∏ k, s k)) → (∏ k, s k) = (∏ k, s' k) → s = s' := by
    intros s s' hs hs' hprod
    have h_prime_div : ∀ k : Fin r, ∃ l : Fin r, s k = s' l := by
      intro k
      have h_div : s k ∣ ∏ k, s' k := by
        exact hprod ▸ Finset.dvd_prod_of_mem _ ( Finset.mem_univ _ );
      have h_prime_div : Nat.Prime (s k) := by
        simp +zetaDelta at *;
        exact mem_cleanLayer_le_exp ( hs.1 k ) |>.1;
      have := h_prime_div.dvd_iff_not_coprime.mp h_div;
      contrapose! this;
      exact Nat.Coprime.prod_right fun l _ => h_prime_div.coprime_iff_not_dvd.mpr fun h => this l <| by have := Nat.prime_dvd_prime_iff_eq h_prime_div ( show Nat.Prime ( s' l ) from by
                                                                                                                                                          simp +zetaDelta at *;
                                                                                                                                                          exact mem_cleanLayer_le_exp ( hs'.1 l ) |>.1 ) ; tauto;
    choose f hf using h_prime_div;
    have h_inj : ∀ k : Fin r, f k = k := by
      intros k
      have h_eq : s k ∈ cleanLayer r (k.val + 1) ∧ s' (f k) ∈ cleanLayer r ((f k).val + 1) := by
        simp +zetaDelta at *;
        exact ⟨ hs.1 k, hs'.1 ( f k ) ⟩;
      grind;
    exact funext fun k => by simpa [ h_inj ] using hf k;
  refine' mod_cast _;
  refine' le_trans _ ( Finset.card_mono <| show Finset.image ( fun s : Fin r → ℕ => ∏ k, s k ) ( Finset.filter ( fun s : Fin r → ℕ => SylowDivisor ( ∏ k, s k ) ) ( Fintype.piFinset ( LF r ) ) ) ⊆ Finset.filter SylowDivisor ( Finset.Icc 1 ⌊Real.exp ( Lr r ) ⌋₊ ) from _ );
  · rw [ Finset.card_image_of_injOn fun s hs s' hs' h => h_injOn s s' hs hs' h ];
  · grind +qlia

/-
The subset-product-good tuples are a subset of the Sylow-good tuples.
-/
lemma subProd_le_good :
    ∀ᶠ r : ℕ in atTop,
      (((Fintype.piFinset (LF r)).filter (subProdGoodP r)).card : ℝ)
        ≤ (((Fintype.piFinset (LF r)).filter (fun s => SylowDivisor (∏ k, s k))).card : ℝ) := by
  refine' Filter.Eventually.of_forall fun r => Nat.cast_le.mpr _;
  refine Finset.card_le_card ?_;
  intro s hs;
  simp_all +decide [ Finset.mem_filter ];
  -- By definition of `LF`, we know that each `s k` is prime.
  have h_prime : ∀ k, Nat.Prime (s k) := by
    intro k; specialize hs; have := hs.1 k; simp_all +decide [ LF, cleanLayer, primeLayer ] ;
  intro P hP hP_div
  obtain ⟨i, hi⟩ : ∃ i, P ∣ s i := by
    simp_all +decide [ Nat.Prime.dvd_iff_not_coprime, Nat.coprime_prod_right_iff ];
  obtain ⟨ J, hJ₁, hJ₂, hJ₃ ⟩ := hs.2 i;
  refine' ⟨ ∏ k ∈ J, s k, _, _, _ ⟩;
  · apply_rules [ Finset.prod_dvd_prod_of_subset, Finset.subset_univ ];
  · exact lt_of_lt_of_le ( Nat.Prime.one_lt ( h_prime _ ) ) ( Nat.le_of_dvd ( Finset.prod_pos fun _ _ => Nat.Prime.pos ( h_prime _ ) ) ( Finset.dvd_prod_of_mem _ hJ₁.choose_spec ) );
  · rw [ Nat.dvd_prime ( h_prime i ) ] at hi ; aesop

/-
Complement/union bound: the good tuples are at least the total minus the sum
of the per-index bad counts.
-/
lemma good_ge_prod_sub_bad (r : ℕ) :
    (∏ k : Fin r, ((LF r k).card : ℝ))
        - ∑ i : Fin r, (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ)
      ≤ (((Fintype.piFinset (LF r)).filter (subProdGoodP r)).card : ℝ) := by
  rw [ sub_le_iff_le_add ];
  rw_mod_cast [ ← Fintype.card_piFinset ];
  have h_complement : (Fintype.piFinset (LF r)).filter (fun s => ¬subProdGoodP r s) ⊆ Finset.biUnion Finset.univ (fun i => (Fintype.piFinset (LF r)).filter (badForI r i)) := by
    unfold subProdGoodP badForI; simp +contextual [ Finset.subset_iff ] ;
  have h := (Finset.card_mono h_complement).trans Finset.card_biUnion_le
  have hp := (Fintype.piFinset (LF r)).card_filter_add_card_filter_not (subProdGoodP r)
  omega


/-
**Product ≡ 1 (mod p) ↔ additive subset-sum vanishes.**  If every factor is a
unit mod the prime `p`, the product is `≡ 1` iff the images sum to `0`.
-/
lemma prod_mod_eq_one_iff_sum_zero {p : ℕ} [Fact p.Prime] {α : Type*}
    (J : Finset α) (g : α → ℕ) (hg : ∀ x ∈ J, IsUnit ((g x : ℕ) : ZMod p)) :
    (∏ x ∈ J, g x) % p = 1 ↔ ∑ x ∈ J, Additive.ofMul (unitOf p (g x)) = 0 := by
  change _ ↔ (∏ x ∈ J, unitOf p (g x)) = 1
  have hv : (((∏ x ∈ J, unitOf p (g x)) : (ZMod p)ˣ) : ZMod p) =
      ((∏ x ∈ J, g x : ℕ) : ZMod p) := by
    rw [Units.coe_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun x hx => by rw [unitOf, dif_pos (hg x hx), IsUnit.unit_spec]
  constructor
  · intro h
    apply Units.ext
    rw [hv, Units.val_one]
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast, ZMod.val_one] using h
  · intro h
    rw [← ZMod.val_natCast, ← hv, h, Units.val_one, ZMod.val_one]


/-
**Fiber count identity.**  Fixing the value at `i` to a prime `p` (all other
coordinates being coprime to `p`), the tuples bad for `i` correspond to the
tuples over the remaining coordinates whose images have no vanishing nonempty
subset-sum.
-/
lemma badForI_count_eq {r : ℕ} (i : Fin r) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ LF r i)
    (hcop : ∀ (k' : {k : Fin r // k ≠ i}), ∀ q ∈ LF r k'.1, IsUnit ((q : ℕ) : ZMod p)) :
    ((Fintype.piFinset (LF r)).filter (fun s => badForI r i s ∧ s i = p)).card
      = ((Fintype.piFinset (fun k' : {k : Fin r // k ≠ i} => LF r k'.1)).filter
          (fun t => ∀ J : Finset {k : Fin r // k ≠ i}, J.Nonempty →
            ∑ k' ∈ J, Additive.ofMul (unitOf p (t k')) ≠ 0)).card := by
  refine' Finset.card_bij ( fun s hs => fun k => s k ) _ _ _;
  · simp +zetaDelta at *;
    intro a ha hbad hap; refine' ⟨ fun k hk => ha k, _ ⟩ ; intro J hJ; contrapose! hbad; simp_all +decide [ badForI ] ;
    use J.image Subtype.val; simp_all +decide [ Finset.prod_image ] ;
    convert prod_mod_eq_one_iff_sum_zero J ( fun k' => a k'.1 ) ( fun k' hk' => ?_ ) |>.2 hbad using 1;
    exact isUnit_iff_ne_zero.mpr ( hcop _ k'.2 _ ( ha _ ) );
  · simp +contextual [ funext_iff, Finset.mem_filter ];
    grind;
  · intro t ht; use fun k => if h : k = i then p else t ⟨ k, h ⟩ ; simp_all +decide [ Finset.mem_filter, Fintype.mem_piFinset ] ;
    refine' ⟨ ⟨ _, _ ⟩, _ ⟩;
    · aesop;
    · intro J hJ₁ hJ₂; simp_all +decide ;
      convert ht.2 ( Finset.subtype ( fun k => k ≠ i ) J ) _ using 1;
      · rw [ ← prod_mod_eq_one_iff_sum_zero ];
        · convert Iff.rfl using 2;
          refine' congr_arg ( · % p ) ( Finset.prod_bij ( fun x hx => x ) _ _ _ _ ) <;> simp +decide;
          · exact fun x hx => ⟨ hx, by rintro rfl; exact hJ₂ hx ⟩;
          · grobner;
        · exact fun x hx => isUnit_iff_ne_zero.mpr ( hcop _ x.2 _ ( ht.1 _ _ ) );
      · exact ⟨ ⟨ hJ₁.choose, fun h => hJ₂ <| h ▸ hJ₁.choose_spec ⟩, Finset.mem_subtype.mpr hJ₁.choose_spec ⟩;
    · grind

/-
`exp(v) · r^{10} = 2^{r-1}` (from `v = (log 2)(r-1) - 10 log r`).
-/
lemma exp_vParam_mul (r : ℕ) (hr : 1 ≤ r) :
    Real.exp (vParam r) * (r : ℝ) ^ 10 = 2 ^ (r - 1) := by
  unfold vParam alphaParam;
  rw [ Real.exp_sub, Real.exp_mul, Real.exp_log ] <;> norm_num;
  rw [ div_mul_eq_mul_div, div_eq_iff ] <;> first | positivity | cases r <;> norm_num [ ← Real.log_rpow, Real.exp_log ] at *;
  rw [ mul_comm, Real.exp_mul, Real.exp_log ] <;> norm_cast ; norm_num

/-
Every element of `LF r i` is a prime that is `≤ e^{v}` (eventually in `r`).
-/
lemma LF_mem_le_exp_vParam :
    ∀ᶠ r : ℕ in atTop, ∀ i : Fin r, ∀ p ∈ LF r i,
      Nat.Prime p ∧ (p : ℝ) ≤ Real.exp (vParam r) := by
  -- By definition of `cleanLayer`, every element in `cleanLayer r (i.val + 1)` is a prime that is `≤ e^{v}`.
  have h_cleanLayer_le_exp : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, ∀ p ∈ cleanLayer r j, Nat.Prime p ∧ (p : ℝ) ≤ Real.exp (vParam r) := by
    refine' Filter.eventually_atTop.mpr ⟨ 8, fun r hr => _ ⟩;
    intro j hj p hp
    have h_exp : Real.exp (uParam r j) ≤ Real.exp (vParam r) := by
      unfold uParam;
      norm_num +zetaDelta at *;
      exact mul_nonneg ( sub_nonneg.mpr ( Nat.cast_le.mpr hj.2 ) ) ( div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( by norm_cast; linarith ) ) );
    exact ⟨ mem_cleanLayer_le_exp hp |>.1, le_trans ( mod_cast mem_cleanLayer_le_exp hp |>.2 ) h_exp ⟩;
  filter_upwards [ h_cleanLayer_le_exp ] with r hr i p hp using hr ( i.val + 1 ) ( Finset.mem_Icc.mpr ⟨ by linarith [ Fin.is_lt i ], by linarith [ Fin.is_lt i ] ⟩ ) p hp

/-
**Per-`p` subset-product bound.**  There is an absolute `C` with, eventually,
for every `i` and `p ∈ LF r i`, the number of tuples bad for `i` with `s i = p` is
`≤ C·r^{-10}·∏_{k≠i}|𝒫_k^*|`.
-/
set_option maxHeartbeats 1600000 in
lemma badForI_perp_bound (hLayer : LayerEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin r, ∀ p ∈ LF r i,
      (((Fintype.piFinset (LF r)).filter (fun s => badForI r i s ∧ s i = p)).card : ℝ)
        ≤ C / (r : ℝ) ^ 10 * (∏ k' : {k : Fin r // k ≠ i}, ((LF r k'.1).card : ℝ)) := by
  by_contra h;
  obtain ⟨Λ₀, C₁, hΛ₀, hC₁, hspc⟩ := subset_product_count_fintype;
  refine' h ⟨ C₁, hC₁, _ ⟩;
  filter_upwards [ layer_index_unique, LF_mem_le_exp_vParam, (cleanLayer_addChar_fourier hLayer), (cleanLayer_card_pos hLayer), Filter.eventually_ge_atTop ⌈Λ₀⌉₊, Filter.eventually_ge_atTop 2 ] with r hr₁ hr₂ hr₃ hr₄ hr₅ hr₆;
  intro i p hp;
  have hp2 : (p : ℝ) ≤ Real.exp (vParam r) := (hr₂ i p hp).2
  have hpprime : Nat.Prime p := (hr₂ i p hp).1
  haveI : Fact p.Prime := ⟨hpprime⟩
  have hp_ge2 : 2 ≤ p := hpprime.two_le
  have hpr : ((p : ℝ) - 1) * (r : ℝ) ^ 10 ≤ 2 ^ (r - 1) := by
    have := exp_vParam_mul r ( by linarith );
    nlinarith [ show ( p : ℝ ) ≥ 2 by norm_cast, show ( r : ℝ ) ^ 10 ≥ 0 by positivity ];
  have hcop : ∀ k' : {k : Fin r // k ≠ i}, ∀ q ∈ LF r k'.1, IsUnit ((q : ℕ) : ZMod p) := by
    intros k' q hq
    have hq_prime : Nat.Prime q := by
      exact hr₂ _ _ hq |>.1
    have hq_ne_p : q ≠ p := by
      contrapose! hr₁;
      use k'.val + 1, by
        exact Finset.mem_Icc.mpr ⟨ Nat.succ_pos _, Nat.succ_le_of_lt k'.1.2 ⟩, i.val + 1, by
        exact Finset.mem_Icc.mpr ⟨ Nat.succ_pos _, Nat.succ_le_of_lt i.2 ⟩, q, by
        exact hq, by
        simpa [LF, ‹q = p›] using hp, by
        exact fun h => k'.2 <| Fin.ext <| by simpa [ Fin.ext_iff ] using h;
    have hq_coprime : Nat.gcd q p = 1 := by
      exact hq_prime.coprime_iff_not_dvd.mpr fun h => hq_ne_p <| Nat.prime_dvd_prime_iff_eq hq_prime hpprime |>.1 h
    exact ZMod.isUnit_iff_coprime q p |>.2 hq_coprime;
  have := hspc ( Additive ( ZMod p ) ˣ ) { k : Fin r // k ≠ i } ( fun k' => LF r k'.1 ) ( fun k' q => Additive.ofMul ( unitOf p q ) ) ( 1 / ( 10 * r ) ) ?_ ?_ ?_ ?_;
  · convert this.trans _ using 1;
    · rw [ badForI_count_eq i p hp hcop ];
      congr! 3;
    · rw [ show Fintype.card ( Additive ( ZMod p ) ˣ ) = p - 1 from ?_, show Fintype.card { k : Fin r // k ≠ i } = r - 1 from ?_ ];
      · rw [ Nat.cast_pred hpprime.pos ];
        rw [ div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ ] <;> try positivity;
        convert mul_le_mul_of_nonneg_left hpr ( show 0 ≤ C₁ * ∏ k' : { k : Fin r // k ≠ i }, ( # ( LF r k'.1 ) : ℝ ) by exact mul_nonneg hC₁.le <| Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _ ) using 1 ; ring;
      · simp +decide;
      · simp +decide [ Nat.totient_prime hpprime ];
  · exact fun k' => Finset.card_pos.mp ( hr₄ _ <| Finset.mem_Icc.mpr ⟨ by linarith [ Fin.is_lt k'.1 ], by linarith [ Fin.is_lt k'.1 ] ⟩ );
  · intro k' χ hχ;
    exact hr₃ ( i.val + 1 ) ( Finset.mem_Icc.mpr ⟨ by linarith [ Fin.is_lt i ], by linarith [ Fin.is_lt i ] ⟩ ) p hp ( k'.val + 1 ) ( Finset.mem_Icc.mpr ⟨ by linarith [ Fin.is_lt k'.val ], by linarith [ Fin.is_lt k'.val ] ⟩ ) ( by simpa [ Fin.ext_iff ] using k'.2 ) χ hχ;
  · rw [ mul_one_div, div_le_iff₀ ] <;> norm_cast <;> norm_num [ Finset.filter_ne' ]; all_goals linarith;
  · simp +decide [ Fintype.card_subtype_compl, Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime hpprime ];
    rw [ le_div_iff₀ ] <;> norm_num [ hpprime.pos ];
    · refine le_trans ?_ hpr;
      rw [ mul_comm ] ; gcongr;
      · exact sub_nonneg_of_le ( mod_cast hpprime.pos );
      · exact le_trans ( Nat.le_ceil _ ) ( mod_cast Nat.le_trans hr₅ ( Nat.le_self_pow ( by norm_num ) _ ) );
    · linarith

/-
Splitting off the value at `i`: `|𝒫_i^*| · ∏_{k≠i}|𝒫_k^*| = ∏_k |𝒫_k^*|`.
-/
lemma LF_prod_split (r : ℕ) (i : Fin r) :
    ((LF r i).card : ℝ) * (∏ k' : {k : Fin r // k ≠ i}, ((LF r k'.1).card : ℝ))
      = ∏ k : Fin r, ((LF r k).card : ℝ) := by
  rw [ ← Finset.prod_erase_mul _ _ ( Finset.mem_univ i ), mul_comm ];
  refine' congrArg₂ _ ( Finset.prod_bij ( fun x hx => x.val ) _ _ _ _ ) rfl <;> simp +decide

/-- **Subset-product bound per index.**  There is an absolute `C` with, eventually,
for every `i`, the number of tuples bad for `i` is `≤ C·r^{-10}·∏_k|𝒫_k^*|`. -/
lemma badForI_card_le (hLayer : LayerEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin r,
      (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ)
        ≤ C / (r : ℝ) ^ 10 * (∏ k : Fin r, ((LF r k).card : ℝ)) := by
  obtain ⟨C, hC, hperp⟩ := (badForI_perp_bound hLayer)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hperp, Filter.eventually_gt_atTop 0] with r hperp hr0
  intro i
  have hr0' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  set Q : ℝ := ∏ k' : {k : Fin r // k ≠ i}, ((LF r k'.1).card : ℝ) with hQ
  have hQnn : (0 : ℝ) ≤ Q := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  -- partition by value at `i`
  have hmaps : ∀ s ∈ (Fintype.piFinset (LF r)).filter (badForI r i), s i ∈ LF r i := by
    intro s hs
    exact (Fintype.mem_piFinset.mp (Finset.mem_of_mem_filter s hs)) i
  have hpart :
      ((Fintype.piFinset (LF r)).filter (badForI r i)).card
        = ∑ p ∈ LF r i,
            ((Fintype.piFinset (LF r)).filter (fun s => badForI r i s ∧ s i = p)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    ext s
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    tauto
  rw [hpart, Nat.cast_sum]
  calc ∑ p ∈ LF r i,
          (((Fintype.piFinset (LF r)).filter (fun s => badForI r i s ∧ s i = p)).card : ℝ)
        ≤ ∑ p ∈ LF r i, (C / (r : ℝ) ^ 10 * Q) :=
          Finset.sum_le_sum (fun p hp => by rw [hQ]; exact hperp i p hp)
      _ = ((LF r i).card : ℝ) * (C / (r : ℝ) ^ 10 * Q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C / (r : ℝ) ^ 10 * (((LF r i).card : ℝ) * Q) := by ring
      _ = C / (r : ℝ) ^ 10 * (∏ k : Fin r, ((LF r k).card : ℝ)) := by
          rw [hQ, LF_prod_split]

/-
Reindexing the `Fin r` product to the `Icc 1 r` product.
-/
lemma prod_LF_eq (r : ℕ) :
    (∏ k : Fin r, ((LF r k).card : ℝ))
      = ∏ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ) := by
  erw [ Finset.prod_Ico_eq_prod_range ];
  simp +decide [ add_comm, Finset.prod_range, LF ]

/-- **Combinatorial lower bound (the crux).**  There is an absolute constant `C`
so that, eventually in `r`,
`A(e^{L_r}) ≥ (1 - C/r⁹) · ∏_j |𝒫_j^*|`. -/
lemma clean_count_crux (hLayer : LayerEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      (1 - C / (r : ℝ) ^ 9) * (∏ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ))
        ≤ (Acount (Real.exp (Lr r)) : ℝ) := by
  obtain ⟨C, hC, hbad⟩ := (badForI_card_le hLayer)
  refine ⟨C, hC, ?_⟩
  filter_upwards [good_le_Acount, subProd_le_good, hbad, Filter.eventually_gt_atTop 0]
    with r hgood hsub hbadr hr0
  have hr0' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  set P : ℝ := ∏ k : Fin r, ((LF r k).card : ℝ) with hP
  have hPpos : (0 : ℝ) ≤ P := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hsum : ∑ i : Fin r, (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ)
      ≤ C / (r : ℝ) ^ 9 * P := by
    calc ∑ i : Fin r, (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ)
        ≤ ∑ _i : Fin r, (C / (r : ℝ) ^ 10 * P) := Finset.sum_le_sum (fun i _ => hbadr i)
      _ = (r : ℝ) * (C / (r : ℝ) ^ 10 * P) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ = C / (r : ℝ) ^ 9 * P := by
          rw [show (r : ℝ) ^ 10 = (r : ℝ) ^ 9 * r by ring]
          field_simp
  have hcompl := good_ge_prod_sub_bad r
  rw [← hP] at hcompl
  have key : (1 - C / (r : ℝ) ^ 9) * P ≤ (Acount (Real.exp (Lr r)) : ℝ) := by
    have h1 : (1 - C / (r : ℝ) ^ 9) * P
        ≤ P - ∑ i : Fin r, (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ) := by
      nlinarith [hsum]
    calc (1 - C / (r : ℝ) ^ 9) * P
        ≤ P - ∑ i : Fin r, (((Fintype.piFinset (LF r)).filter (badForI r i)).card : ℝ) := h1
      _ ≤ (((Fintype.piFinset (LF r)).filter (subProdGoodP r)).card : ℝ) := hcompl
      _ ≤ (((Fintype.piFinset (LF r)).filter (fun s => SylowDivisor (∏ k, s k))).card : ℝ) := hsub
      _ ≤ (Acount (Real.exp (Lr r)) : ℝ) := hgood
  rwa [hP, prod_LF_eq r] at key

/-
**Log-sum lower bound for the raw layers.**  There is a constant `K` with,
eventually, `∑_j log M_j ≥ L_r - r·log r - r·log log r - K·r`.
-/
set_option maxHeartbeats 1000000 in
lemma primeLayer_log_sum_lower (hLayer : LayerEstimate) :
    ∃ K : ℝ, ∀ᶠ r : ℕ in atTop,
      Lr r - (r : ℝ) * Real.log r - (r : ℝ) * Real.log (Real.log r) - K * (r : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 r, Real.log ((primeLayer r j).card : ℝ) := by
  by_contra h_contra;
  -- By combining the results from `hLayer` and `(layer_card_ge_exp hLayer)`, we can derive the required inequality.
  have h_combined : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, Real.log ((primeLayer r j).card : ℝ) ≥ Real.log (1 - Real.exp (-deltaParam r)) + uParam r j - Real.log (2 * uParam r j) := by
    have h_combined : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j) ≤ ((primeLayer r j).card : ℝ) := by
      exact hLayer;
    have h_combined : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, 0 < (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j) := by
      have h_combined : ∀ᶠ r in atTop, 0 < deltaParam r ∧ deltaParam r < 1 := by
        have h_combined : Filter.Tendsto deltaParam Filter.atTop (nhds 0) := by
          exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
        have h_combined : ∀ᶠ r in atTop, 0 < deltaParam r := by
          exact Filter.eventually_atTop.mpr ⟨ 2, fun r hr => div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr hr ) ) ⟩;
        exact h_combined.and ( ‹Tendsto deltaParam atTop ( nhds 0 ) ›.eventually ( gt_mem_nhds zero_lt_one ) );
      have h_combined : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, 0 < uParam r j := by
        have h_combined : ∀ᶠ r in atTop, 0 < vParam r - (r : ℝ) * deltaParam r := by
          have h_combined : Filter.Tendsto (fun r : ℕ => vParam r / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
            unfold vParam;
            exact vParam_ratio
          have h_combined : Filter.Tendsto (fun r : ℕ => (vParam r / (r : ℝ)) - deltaParam r) Filter.atTop (nhds (alphaParam - 0)) := by
            refine' h_combined.sub _;
            exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
          have := h_combined.eventually ( lt_mem_nhds <| show alphaParam - 0 > 0 from sub_pos.mpr <| by exact Real.log_pos <| by norm_num );
          filter_upwards [ this, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂ using by rw [ div_sub', lt_div_iff₀ ] at hr₁ <;> first | positivity | linarith;
        filter_upwards [ h_combined, ‹∀ᶠ r in atTop, 0 < deltaParam r ∧ deltaParam r < 1› ] with r hr₁ hr₂ j hj using by unfold uParam; nlinarith [ hr₂.1, hr₂.2, show ( j : ℝ ) ≤ r by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ;
      filter_upwards [ ‹∀ᶠ r in atTop, 0 < deltaParam r ∧ deltaParam r < 1›, h_combined ] with r hr₁ hr₂ using fun j hj => div_pos ( mul_pos ( sub_pos.mpr ( Real.exp_lt_one_iff.mpr ( neg_lt_zero.mpr hr₁.1 ) ) ) ( Real.exp_pos _ ) ) ( mul_pos zero_lt_two ( hr₂ j hj ) );
    filter_upwards [ h_combined, ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, ( 1 - Real.exp ( -deltaParam r ) ) * Real.exp ( uParam r j ) / ( 2 * uParam r j ) ≤ ↑ ( # ( primeLayer r j ) ) › ] with r hr₁ hr₂ j hj;
    have := Real.log_le_log ( hr₁ j hj ) ( hr₂ j hj ) ; simp_all +decide ;
    rw [ Real.log_div ( by specialize hr₁ j hj.1 hj.2; aesop ) ( by specialize hr₁ j hj.1 hj.2; aesop ), Real.log_mul ( by specialize hr₁ j hj.1 hj.2; aesop ) ( by specialize hr₁ j hj.1 hj.2; aesop ), Real.log_exp ] at this ; linarith;
  -- Similarly, we can derive the required inequality for the second part.
  have h_combined2 : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, Real.log (2 * uParam r j) ≤ Real.log r + Real.log (2 * alphaParam) := by
    have h_combined2 : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, 2 * uParam r j ≤ 2 * alphaParam * r := by
      have h_combined2 : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, uParam r j ≤ alphaParam * r := by
        have h_uParam_le : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, uParam r j ≤ vParam r := by
          have h_uParam_le : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, deltaParam r ≥ 0 := by
            norm_num [ deltaParam ];
            exact ⟨ 2, fun n hn j hj₁ hj₂ => div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg ( by norm_num ) ) ) ( Real.log_nonneg ( by norm_cast; linarith ) ) ⟩;
          filter_upwards [ h_uParam_le ] with r hr j hj using sub_le_self _ ( mul_nonneg ( sub_nonneg.mpr <| Nat.cast_le.mpr <| Finset.mem_Icc.mp hj |>.2 ) <| hr j hj )
        filter_upwards [ h_uParam_le, Filter.eventually_gt_atTop 1 ] with r hr₁ hr₂ j hj ; refine le_trans ( hr₁ j hj ) ?_ ; norm_num [ vParam, alphaParam ] ; ring_nf ;
        nlinarith [ Real.log_pos one_lt_two, Real.log_nonneg ( show ( r : ℝ ) ≥ 1 by norm_cast; linarith ) ];
      filter_upwards [ h_combined2 ] with r hr using fun j hj => by linarith [ hr j hj ] ;
    have h_combined2 : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, 0 < uParam r j := by
      have h_combined2 : ∀ᶠ r in atTop, ∀ j ∈ Finset.Icc 1 r, 0 < vParam r - ((r : ℝ) - j) * deltaParam r := by
        have h_vParam_pos : Filter.Tendsto (fun r : ℕ => vParam r / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
          exact vParam_ratio
        have h_deltaParam_pos : Filter.Tendsto (fun r : ℕ => deltaParam r) Filter.atTop (nhds 0) := by
          exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
        have h_combined2 : ∀ᶠ r in atTop, vParam r / (r : ℝ) > deltaParam r := by
          have := h_vParam_pos.sub h_deltaParam_pos;
          filter_upwards [ this.eventually ( lt_mem_nhds <| show alphaParam - 0 > 0 from sub_pos.mpr <| by exact Real.log_pos <| by norm_num ) ] with r hr using by linarith;
        filter_upwards [ h_combined2, Filter.eventually_gt_atTop 0 ] with r hr₁ hr₂;
        intro j hj; rw [ gt_iff_lt, lt_div_iff₀ ( by positivity ) ] at hr₁; nlinarith [ show ( j : ℝ ) ≤ r by norm_cast; linarith [ Finset.mem_Icc.mp hj ], show ( j : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp hj ], show ( r : ℝ ) ≥ 1 by norm_cast, show ( deltaParam r : ℝ ) ≥ 0 by exact div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( Nat.one_le_cast.mpr hr₂ ) ) ] ;
      exact h_combined2;
    filter_upwards [ ‹∀ᶠ r in atTop, ∀ j ∈ Icc 1 r, 2 * uParam r j ≤ 2 * alphaParam * ↑r›, h_combined2 ] with r hr₁ hr₂;
    intro j hj; rw [ ← Real.log_mul ( by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ) ( by norm_num [ alphaParam ] ) ] ; exact Real.log_le_log ( by linarith [ hr₂ j hj ] ) ( by linarith [ hr₁ j hj ] ) ;
  -- By combining the results from `hLayer` and `(layer_card_ge_exp hLayer)`, we can derive the required inequality for the first part.
  have h_combined1 : ∀ᶠ r in atTop, Real.log (1 - Real.exp (-deltaParam r)) ≥ -Real.log (Real.log r) + (Real.log (8 * alphaParam) - 1) := by
    -- By definition of $deltaParam$, we know that $deltaParam r = 8 * alphaParam / Real.log r$.
    have h_deltaParam : ∀ᶠ r in atTop, deltaParam r ∈ Set.Ioc 0 1 := by
      norm_num [ deltaParam ];
      refine' ⟨ ⌈Real.exp ( 8 * alphaParam ) ⌉₊ + 1, fun n hn => ⟨ _, _ ⟩ ⟩;
      · exact div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr ( by linarith [ Nat.ceil_pos.mpr ( Real.exp_pos ( 8 * alphaParam ) ) ] ) ) );
      · rw [ div_le_iff₀ ( Real.log_pos <| by norm_cast; linarith [ Nat.ceil_pos.mpr <| Real.exp_pos <| 8 * alphaParam ] ) ];
        have := Nat.lt_of_ceil_lt hn ; rw [ one_mul ] ; exact Real.le_log_iff_exp_le ( by norm_cast; linarith ) |>.2 <| by linarith;
    -- Using the inequality $1 - e^{-\delta} \geq \delta / e$ for $\delta \in (0, 1]$, we get $\log(1 - e^{-\delta}) \geq \log(\delta / e) = \log \delta - 1$.
    have h_log_ineq : ∀ᶠ r in atTop, Real.log (1 - Real.exp (-deltaParam r)) ≥ Real.log (deltaParam r) - 1 := by
      filter_upwards [ h_deltaParam ] with r hr;
      rw [ ge_iff_le, sub_le_iff_le_add, Real.log_le_iff_le_exp ];
      · rw [ Real.exp_add, Real.exp_log ( sub_pos.mpr <| Real.exp_lt_one_iff.mpr <| neg_lt_zero.mpr hr.1 ) ];
        have := Real.add_one_le_exp ( deltaParam r );
        rw [ Real.exp_neg ];
        nlinarith [ hr.1, hr.2, Real.add_one_le_exp 1, Real.exp_pos ( deltaParam r ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( deltaParam r ) ) ), Real.exp_le_exp.2 hr.2 ];
      · linarith [ hr.1 ];
    filter_upwards [ h_log_ineq, h_deltaParam, Filter.eventually_gt_atTop 1 ] with r hr₁ hr₂ hr₃;
    convert hr₁ using 1 ; rw [ show deltaParam r = 8 * alphaParam / Real.log r by rfl ] ; rw [ Real.log_div ( by exact ne_of_gt <| mul_pos ( by norm_num ) <| Real.log_pos one_lt_two ) ( by exact ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hr₃ ) ] ; ring;
  refine' h_contra ⟨ 1 - Real.log ( 8 * alphaParam ) + Real.log ( 2 * alphaParam ), _ ⟩;
  filter_upwards [ h_combined, h_combined2, h_combined1 ] with r hr₁ hr₂ hr₃;
  have := Finset.sum_le_sum hr₁;
  simp_all +decide [ Finset.sum_add_distrib, Lr ];
  have := Finset.sum_le_sum fun i ( hi : i ∈ Finset.Icc 1 r ) => hr₂ i ( Finset.mem_Icc.mp hi |>.1 ) ( Finset.mem_Icc.mp hi |>.2 ) ; norm_num at * ; nlinarith;

/-
**Cleaning is negligible in the log-sum.**  Eventually,
`∑_j log|𝒫_j^*| ≥ ∑_j log M_j - 1`.
-/
set_option maxHeartbeats 1000000 in
lemma clean_ge_primeLayer_log_sum (hLayer : LayerEstimate) :
    ∀ᶠ r : ℕ in atTop,
      (∑ j ∈ Finset.Icc 1 r, Real.log ((primeLayer r j).card : ℝ)) - 1
        ≤ ∑ j ∈ Finset.Icc 1 r, Real.log ((cleanLayer r j).card : ℝ) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, Real.log ((cleanLayer r j).card : ℝ) ≥ Real.log ((primeLayer r j).card : ℝ) - 2 * (Real.exp ((alphaParam / 4) * r)) / (Real.exp ((3 * alphaParam / 4) * r)) := by
    have h_log_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, Real.log ((cleanLayer r j).card : ℝ) ≥ Real.log ((primeLayer r j).card : ℝ) - 2 * ((badSet r).card : ℝ) / ((primeLayer r j).card : ℝ) := by
      have h_log_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ) ≥ ((primeLayer r j).card : ℝ) / 2 := by
        have h_card_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ) ≥ ((primeLayer r j).card : ℝ) - Real.exp ((alphaParam / 4) * r) := by
          have h_card_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ) ≥ ((primeLayer r j).card : ℝ) - ((badSet r).card : ℝ) := by
            refine' Filter.Eventually.of_forall fun r j hj => _;
            simp +decide [ cleanLayer ];
            exact_mod_cast le_trans ( Finset.card_le_card ( show primeLayer r j ⊆ primeLayer r j \ badSet r ∪ badSet r from fun x hx => by by_cases hx' : x ∈ badSet r <;> aesop ) ) ( Finset.card_union_le _ _ );
          filter_upwards [ h_card_bound, (badSet_card_small hLayer) ( alphaParam / 4 ) ( by exact div_pos ( Real.log_pos one_lt_two ) zero_lt_four ) ] with r hr₁ hr₂ using fun j hj => le_trans ( sub_le_sub_left hr₂ _ ) ( hr₁ j hj );
        have h_card_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, ((primeLayer r j).card : ℝ) ≥ Real.exp ((3 * alphaParam / 4) * r) := by
          convert (layer_card_ge_exp hLayer) ( alphaParam / 4 ) ( by linarith [ show 0 < alphaParam by exact Real.log_pos one_lt_two ] ) using 1;
          grind;
        have h_card_bound : ∀ᶠ r : ℕ in atTop, Real.exp ((alphaParam / 4) * r) ≤ (1 / 2) * Real.exp ((3 * alphaParam / 4) * r) := by
          have h_card_bound : ∀ᶠ r : ℕ in atTop, Real.exp ((alphaParam / 4) * r) ≤ Real.exp ((3 * alphaParam / 4) * r - Real.log 2) := by
            norm_num [ alphaParam ];
            exact ⟨ 2, fun n hn => by nlinarith [ Real.log_pos one_lt_two, show ( n : ℝ ) ≥ 2 by norm_cast ] ⟩;
          filter_upwards [ h_card_bound ] with r hr using hr.trans_eq ( by rw [ Real.exp_sub, Real.exp_log ( by positivity ) ] ; ring );
        filter_upwards [ ‹∀ᶠ r : ℕ in atTop, ∀ j ∈ Icc 1 r, ↑ ( # ( cleanLayer r j ) ) ≥ ↑ ( # ( primeLayer r j ) ) - Real.exp ( alphaParam / 4 * ↑r ) ›, ‹∀ᶠ r : ℕ in atTop, ∀ j ∈ Icc 1 r, ↑ ( # ( primeLayer r j ) ) ≥ Real.exp ( 3 * alphaParam / 4 * ↑r ) ›, h_card_bound ] with r hr₁ hr₂ hr₃ using fun j hj => by linarith [ hr₁ j hj, hr₂ j hj, hr₃ ] ;
      filter_upwards [ h_log_bound ] with r hr j hj;
      by_cases h : ( primeLayer r j ).card = 0 <;> simp_all +decide [ div_eq_mul_inv ];
      · exact Real.log_natCast_nonneg _;
      · have h_log_bound : Real.log ((cleanLayer r j).card : ℝ) ≥ Real.log ((primeLayer r j).card : ℝ) - 2 * ((primeLayer r j).card - (cleanLayer r j).card : ℝ) / ((primeLayer r j).card : ℝ) := by
          have h_log_bound : Real.log ((cleanLayer r j).card / (primeLayer r j).card : ℝ) ≥ -2 * (1 - (cleanLayer r j).card / (primeLayer r j).card : ℝ) := by
            have h_log_bound : ∀ x : ℝ, 1 / 2 ≤ x ∧ x ≤ 1 → Real.log x ≥ -2 * (1 - x) := by
              exact fun x hx => by nlinarith [ Real.log_inv x ▸ Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by linarith : 0 < x ) ), mul_inv_cancel₀ ( ne_of_gt ( by linarith : 0 < x ) ) ] ;
            apply h_log_bound;
            exact ⟨ by rw [ le_div_iff₀ ( Nat.cast_pos.mpr <| Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty h ) ] ; have := hr j hj.1 hj.2; norm_num at *; linarith, by rw [ div_le_iff₀ ( Nat.cast_pos.mpr <| Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty h ) ] ; have := Finset.card_le_card <| show cleanLayer r j ⊆ primeLayer r j from Finset.sdiff_subset; norm_num at *; linarith ⟩;
          rw [ Real.log_div ] at h_log_bound <;> norm_num at *;
          · rename_i hpoint; convert hpoint using 1 <;> ring_nf;
            rw [ mul_inv_cancel₀ ( Nat.cast_ne_zero.mpr <| Finset.card_ne_zero_of_mem <| Classical.choose_spec <| Finset.nonempty_of_ne_empty h ) ] ; ring;
          · exact Finset.Nonempty.ne_empty ( Finset.card_pos.mp ( Nat.cast_pos.mp ( lt_of_lt_of_le ( by exact mul_pos ( Nat.cast_pos.mpr ( Finset.card_pos.mpr ( Finset.nonempty_of_ne_empty h ) ) ) ( by norm_num ) ) ( hr j hj.1 hj.2 ) ) ) );
          · assumption;
        have h_card_bound : (cleanLayer r j).card + (badSet r).card ≥ (primeLayer r j).card := by
          rw [ ← Finset.card_union_add_card_inter ];
          exact le_add_right ( Finset.card_le_card fun x hx => by unfold cleanLayer; aesop );
        field_simp at *;
        rw [ add_div', le_div_iff₀ ] <;> nlinarith [ hr j hj.1 hj.2, show ( primeLayer r j |> Finset.card : ℝ ) > 0 from Nat.cast_pos.mpr ( Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty h ), show ( cleanLayer r j |> Finset.card : ℝ ) + ( badSet r |> Finset.card : ℝ ) ≥ ( primeLayer r j |> Finset.card : ℝ ) from mod_cast h_card_bound, mul_div_cancel₀ ( 2 * ( ( primeLayer r j |> Finset.card : ℝ ) - ( cleanLayer r j |> Finset.card : ℝ ) ) ) ( show ( primeLayer r j |> Finset.card : ℝ ) ≠ 0 from Nat.cast_ne_zero.mpr <| Nat.ne_of_gt <| Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty h ) ];
    have h_card_bound : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r, ((primeLayer r j).card : ℝ) ≥ Real.exp ((3 * alphaParam / 4) * r) := by
      convert (layer_card_ge_exp hLayer) ( alphaParam / 4 ) ( by linarith [ show 0 < alphaParam by exact Real.log_pos one_lt_two ] ) using 1;
      grind +qlia;
    obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ r : ℕ in atTop, ((badSet r).card : ℝ) ≤ Real.exp ((alphaParam / 4) * r) := by
      have := (badSet_card_small hLayer) ( alphaParam / 4 ) ( by exact div_pos ( Real.log_pos one_lt_two ) zero_lt_four );
      exact ⟨ 1, zero_lt_one, this ⟩;
    refine' ⟨ C₁, hC₁.1, _ ⟩;
    filter_upwards [ h_log_bound, h_card_bound, hC₁.2 ] with r hr₁ hr₂ hr₃ j hj using le_trans ( sub_le_sub_left ( by rw [ div_le_div_iff₀ ] <;> nlinarith [ hr₂ j hj, hr₃, Real.exp_pos ( 3 * alphaParam / 4 * r ), Real.exp_pos ( alphaParam / 4 * r ) ] ) _ ) ( hr₁ j hj );
  have h_sum_bound : ∀ᶠ r : ℕ in atTop, 2 * r * (Real.exp ((alphaParam / 4) * r)) / (Real.exp ((3 * alphaParam / 4) * r)) ≤ 1 := by
    have h_sum_bound : Filter.Tendsto (fun r : ℕ => 2 * (r : ℝ) * Real.exp (-(alphaParam / 2) * r)) Filter.atTop (nhds 0) := by
      -- Let $y = \frac{\alpha}{2} r$, therefore the expression becomes $\frac{4}{\alpha} y e^{-y}$.
      suffices h_y : Filter.Tendsto (fun y : ℝ => (4 / alphaParam) * y * Real.exp (-y)) Filter.atTop (nhds 0) by
        convert h_y.comp ( tendsto_natCast_atTop_atTop.const_mul_atTop ( show 0 < alphaParam / 2 by exact div_pos ( Real.log_pos one_lt_two ) zero_lt_two ) ) using 2 ; norm_num ; ring_nf;
        norm_num [ alphaParam ];
      simpa [ mul_assoc ] using Filter.Tendsto.const_mul ( 4 / alphaParam ) ( Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 );
    filter_upwards [ h_sum_bound.eventually ( gt_mem_nhds zero_lt_one ) ] with r hr using by convert hr.le using 1; rw [ mul_div_assoc, ← Real.exp_sub ] ; ring_nf;
  filter_upwards [ hC₁.2, h_sum_bound ] with r hr₁ hr₂;
  refine' le_trans _ ( Finset.sum_le_sum hr₁ );
  norm_num [ mul_div_assoc ] at * ; linarith

/-
**The target rate dominates the second-order terms.**  For every constant `K`
and every `ε > 0`, eventually,
`r·log r + r·log log r + K·r ≤ (c₀ + ε)·√{L_r}·log L_r`.
-/
set_option maxHeartbeats 1000000 in
lemma rate_dominates (K : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (r : ℝ) * Real.log r + (r : ℝ) * Real.log (Real.log r) + K * (r : ℝ)
        ≤ (c₀ + ε) * Real.sqrt (Lr r) * Real.log (Lr r) := by
  -- Prove that `Lr r / r^2 → alphaParam` as `r → ∞`.
  have h1 : Filter.Tendsto (fun r : ℕ => Lr r / (r : ℝ) ^ 2) Filter.atTop (nhds alphaParam) := by
    -- We'll use the fact that $vParam r / r \to \alpha$ and $\deltaParam r * (r - 1) / (2r) \to 0$ as $r \to \infty$.
    have h_vParam : Filter.Tendsto (fun r : ℕ => vParam r / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
      exact vParam_ratio
    have h_deltaParam : Filter.Tendsto (fun r : ℕ => deltaParam r * (r - 1) / (2 * (r : ℝ))) Filter.atTop (nhds 0) := by
      -- We'll use the fact that $\deltaParam r = 8 * alphaParam / \log r$.
      suffices h_deltaParam_simplified : Filter.Tendsto (fun r : ℕ => (8 * alphaParam / Real.log r) * (1 - 1 / (r : ℝ)) / 2) Filter.atTop (nhds 0) by
        refine h_deltaParam_simplified.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by rw [ show deltaParam r = 8 * alphaParam / Real.log r by rfl ] ; rw [ one_sub_div ( by positivity ) ] ; ring );
      simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using Filter.Tendsto.div_const ( Filter.Tendsto.mul ( (tendsto_const_nhds (x := 8 * alphaParam)).mul ( tendsto_inv_atTop_zero.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ) ((tendsto_const_nhds (x := (1:ℝ))).sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) 2;
    convert h_vParam.sub h_deltaParam using 2 <;> norm_num [ Lr_closed ] ; ring_nf;
    grind;
  -- Prove that `Real.log (Lr r) / Real.log r → 2` as `r → ∞`.
  have h3 : Filter.Tendsto (fun r : ℕ => Real.log (Lr r) / Real.log r) Filter.atTop (nhds 2) := by
    -- Use the fact that $\log(L_r) = \log((L_r / r^2) * r^2) = \log(L_r / r^2) + 2 \log(r)$.
    have h_log : Filter.Tendsto (fun r : ℕ => (Real.log (Lr r / (r : ℝ) ^ 2) + 2 * Real.log r) / Real.log r) Filter.atTop (nhds 2) := by
      have h_log : Filter.Tendsto (fun r : ℕ => Real.log (Lr r / (r : ℝ) ^ 2) / Real.log r) Filter.atTop (nhds 0) := by
        exact (h1.log (Real.log_pos one_lt_two).ne').div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [ add_div ] using h_log.add_const 2 |> Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx; rw [ mul_div_cancel_right₀ _ ( ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hx ) ] );
    refine h_log.congr' ?_;
    filter_upwards [ h1.eventually ( lt_mem_nhds <| show alphaParam > 0 from Real.log_pos one_lt_two ) ] with r hr;
    rw [ Real.log_div ] <;> norm_num;
    · aesop;
    · rintro rfl; norm_num at hr;
  -- Prove that `Real.log (Real.log r) / Real.log (Lr r) → 0` and `1 / Real.log (Lr r) → 0` as `r → ∞`.
  have h4 : Filter.Tendsto (fun r : ℕ => Real.log (Real.log r) / Real.log (Lr r)) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun r : ℕ => Real.log (Real.log r) / Real.log r) Filter.atTop (nhds 0) := by
      -- Let $y = \log r$, therefore the expression becomes $\frac{\log y}{y}$.
      suffices h_log_y : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) by
        exact h_log_y.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
      -- Let $z = \frac{1}{y}$, therefore the expression becomes $\frac{\log (1/z)}{1/z} = -z \log z$.
      suffices h_log_z : Filter.Tendsto (fun z : ℝ => -z * Real.log z) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
        exact h_log_z.congr ( by simp +contextual [ div_eq_inv_mul ] );
      norm_num;
      exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
    have := h4.div h3;
    simpa using this two_ne_zero |> fun h => h.congr' ( by filter_upwards [ h3.eventually_ne two_ne_zero ] with x hx using by rw [ Pi.div_apply, div_div_div_cancel_right₀ ( by aesop ) ] )
  have h5 : Filter.Tendsto (fun r : ℕ => 1 / Real.log (Lr r)) Filter.atTop (nhds 0) := by
    refine' tendsto_const_nhds.div_atTop _;
    exact Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr fun x => by rcases Filter.eventually_atTop.mp ( Lr_tendsto_atTop.eventually_ge_atTop x ) with ⟨ r, hr ⟩ ; exact ⟨ r, fun n hn => hr n hn ⟩ ;
  -- Prove that `(r*log r + r*log log r + K*r)/D r → c₀` as `r → ∞`.
  have h6 : Filter.Tendsto (fun r : ℕ => (r * Real.log r + r * Real.log (Real.log r) + K * r) / (Real.sqrt (Lr r) * Real.log (Lr r))) Filter.atTop (nhds (c₀)) := by
    -- Prove that `(r/Real.sqrt (Lr r)) → 1/Real.sqrt alphaParam` as `r → ∞`.
    have h2 : Filter.Tendsto (fun r : ℕ => (r : ℝ) / Real.sqrt (Lr r)) Filter.atTop (nhds (1 / Real.sqrt alphaParam)) := by
      have h2 : Filter.Tendsto (fun r : ℕ => Real.sqrt (Lr r / (r : ℝ) ^ 2)) Filter.atTop (nhds (Real.sqrt alphaParam)) := by
        exact Filter.Tendsto.sqrt h1;
      convert h2.inv₀ _ using 1 <;> norm_num [ alphaParam ];
      positivity;
    convert Filter.Tendsto.add ( Filter.Tendsto.add ( h2.mul ( h3.inv₀ ( by positivity ) ) ) ( h2.mul h4 ) ) ( h2.const_mul K |> Filter.Tendsto.mul <| h5 ) using 2 <;> ring_nf! ; norm_num [ c₀ ] ; ring!;
    unfold c₀ alphaParam; ring;
  have := h6.eventually ( gt_mem_nhds <| show c₀ < c₀ + ε by linarith );
  filter_upwards [ this, Lr_tendsto_atTop.eventually_gt_atTop 1, h3.eventually ( lt_mem_nhds one_lt_two ) ] with r hr₁ hr₂ hr₃;
  rw [ div_lt_iff₀ ] at hr₁ <;> nlinarith [ show 0 < Real.sqrt ( Lr r ) * Real.log ( Lr r ) by exact mul_pos ( Real.sqrt_pos.mpr ( by positivity ) ) ( Real.log_pos hr₂ ) ]

/-- **Asymptotic size of the cleaned product.**  For every `ε > 0`, eventually,
`∑_j log|𝒫_j^*| ≥ L_r - (c₀ + ε)·√{L_r}·log L_r`. -/
lemma clean_product_asymp (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      Lr r - (c₀ + ε) * Real.sqrt (Lr r) * Real.log (Lr r)
        ≤ ∑ j ∈ Finset.Icc 1 r, Real.log ((cleanLayer r j).card : ℝ) := by
  obtain ⟨K, hK⟩ := (primeLayer_log_sum_lower hLayer)
  filter_upwards [hK, (clean_ge_primeLayer_log_sum hLayer), rate_dominates (K + 1) ε hε,
    Filter.eventually_ge_atTop 1]
    with r hr₁ hr₂ hr₃ hr₄
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₄
  nlinarith [hr₁, hr₂, hr₃, hr]

/-
**Theorem 5.3 along the subsequence `x = e^{L_r}`.**  For every `ε > 0`,
eventually in `r`,
`A(e^{L_r}) ≥ e^{L_r} · exp(-(c₀ + ε)·√{L_r}·log L_r)`.
-/
theorem lower_bound_subsequence (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      Real.exp (Lr r) *
          Real.exp (-(c₀ + ε) * Real.sqrt (Lr r) * Real.log (Lr r))
        ≤ (Acount (Real.exp (Lr r)) : ℝ) := by
  obtain ⟨ C, hC, hcrux ⟩ := (clean_count_crux hLayer);
  -- Use `(clean_product_asymp hLayer)` to bound the product of the sizes of the clean layers.
  have h_prod_bound : ∀ᶠ r : ℕ in atTop,
      (∏ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ)) ≥ Real.exp (Lr r - (c₀ + ε / 2) * Real.sqrt (Lr r) * Real.log (Lr r)) := by
        have := (clean_product_asymp hLayer) ( ε / 2 ) ( half_pos hε );
        filter_upwards [ this, (cleanLayer_card_pos hLayer) ] with r hr₁ hr₂ using le_trans ( Real.exp_le_exp.mpr hr₁ ) ( by rw [ Real.exp_sum, Finset.prod_congr rfl fun _ _ => Real.exp_log ( Nat.cast_pos.mpr <| hr₂ _ ‹_› ) ] );
  -- Use `(cleanLayer_card_pos hLayer)` to bound the size of the bad set.
  have h_bad_set_bound : ∀ᶠ r : ℕ in atTop,
      (1 - C / (r : ℝ) ^ 9) * (∏ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ)) ≥
      (1 / 2) * (∏ j ∈ Finset.Icc 1 r, ((cleanLayer r j).card : ℝ)) := by
        have h_bad_set_bound : ∀ᶠ r : ℕ in atTop, C / (r : ℝ) ^ 9 ≤ 1 / 2 := by
          exact Filter.eventually_atTop.mpr ⟨ ⌈C * 2⌉₊ + 1, fun r hr => by rw [ div_le_div_iff₀ ] <;> norm_num <;> nlinarith [ Nat.le_ceil ( C * 2 ), show ( r : ℝ ) ≥ ⌈C * 2⌉₊ + 1 by exact_mod_cast hr, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 2, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 3, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 4, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 5, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 6, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 7, pow_pos ( show ( r : ℝ ) > 0 by norm_cast; linarith ) 8 ] ⟩;
        filter_upwards [ h_bad_set_bound, h_prod_bound ] with r hr₁ hr₂ using mul_le_mul_of_nonneg_right ( by linarith ) ( Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _ );
  -- Use `Lr_tendsto_atTop` to bound the size of the bad set.
  have h_bad_set_bound : ∀ᶠ r : ℕ in atTop,
      (1 / 2) * Real.exp (Lr r - (c₀ + ε / 2) * Real.sqrt (Lr r) * Real.log (Lr r)) ≥
      Real.exp (Lr r - (c₀ + ε) * Real.sqrt (Lr r) * Real.log (Lr r)) := by
        have h_bad_set_bound : ∀ᶠ r : ℕ in atTop,
            (ε / 2) * Real.sqrt (Lr r) * Real.log (Lr r) ≥ Real.log 2 := by
              have h_bad_set_bound : Filter.Tendsto (fun r : ℕ => Real.sqrt (Lr r) * Real.log (Lr r)) Filter.atTop Filter.atTop := by
                have h_bad_set_bound : Filter.Tendsto (fun r : ℕ => Lr r) Filter.atTop Filter.atTop := by
                  convert Lr_tendsto_atTop using 1;
                exact Filter.Tendsto.atTop_mul_atTop₀ ( by simpa only [ Real.sqrt_eq_rpow, Function.comp_def ] using tendsto_rpow_atTop ( by positivity ) |> Filter.Tendsto.comp <| h_bad_set_bound ) ( Real.tendsto_log_atTop.comp h_bad_set_bound );
              filter_upwards [ h_bad_set_bound.eventually_gt_atTop ( Real.log 2 / ( ε / 2 ) ) ] with r hr using by nlinarith [ mul_div_cancel₀ ( Real.log 2 ) ( by positivity : ( ε / 2 ) ≠ 0 ) ] ;
        filter_upwards [ h_bad_set_bound ] with r hr;
        rw [ show ( 1 / 2 : ℝ ) = Real.exp ( -Real.log 2 ) by norm_num [ Real.exp_neg, Real.exp_log ] ] ; rw [ ← Real.exp_add ] ; ring_nf at * ; norm_num at *;
        linarith;
  filter_upwards [ hcrux, h_prod_bound, ‹∀ᶠ r : ℕ in atTop, ( 1 - C / ( r : ℝ ) ^ 9 ) * ∏ j ∈ Icc 1 r, ( # ( cleanLayer r j ) : ℝ ) ≥ 1 / 2 * ∏ j ∈ Icc 1 r, ( # ( cleanLayer r j ) : ℝ ) ›, h_bad_set_bound ] with r hr₁ hr₂ hr₃ hr₄ using by rw [ ← Real.exp_add ] ; ring_nf at *; linarith;


/-- Basic positivity: `1` satisfies the Sylow divisor condition (vacuously). -/
theorem sylowDivisor_one : SylowDivisor 1 := by
  intro p hp hpd
  exact (hp.not_dvd_one hpd).elim

/-- For `x ≥ 1` the count `A(x)` is at least `1`, since `1 ∈ [1, ⌊x⌋]` lies in `𝒜`. -/
theorem one_le_Acount {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Acount x := by
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 ⌊x⌋₊).filter SylowDivisor := by
    refine Finset.mem_filter.2 ⟨?_, sylowDivisor_one⟩
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    simpa using h1
  exact Finset.card_pos.2 ⟨1, h1⟩

/-- `A(x)` is monotone in `x` (larger interval `[1, ⌊x⌋]`). -/
theorem Acount_mono {x y : ℝ} (h : x ≤ y) : Acount x ≤ Acount y := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)

/-
`S(x) = √(log x)·log log x` is monotone once `x ≥ e^e` (so `log x ≥ e ≥ 1`
and `log log x ≥ 1 > 0`).
-/
theorem Sscale_le {a b : ℝ} (ha : Real.exp (Real.exp 1) ≤ a) (hab : a ≤ b) :
    Sscale a ≤ Sscale b := by
  apply_rules [ mul_le_mul, Real.sqrt_le_sqrt, Real.log_le_log ];
  · linarith [ Real.exp_pos ( Real.exp 1 ) ];
  · exact Real.log_pos ( lt_of_lt_of_le ( by norm_num [ Real.exp_pos ] ) ha );
  · linarith [ Real.exp_pos ( Real.exp 1 ) ];
  · exact Real.log_nonneg ( by rw [ Real.le_log_iff_exp_le ( by linarith [ Real.exp_pos ( Real.exp 1 ) ] ) ] ; linarith [ Real.add_one_le_exp 1, Real.add_one_le_exp ( Real.exp 1 ) ] );
  · positivity

/-
**Block bound.**  For all sufficiently large `r`, the constructive lower
bound holds throughout the whole block `[e^{L_r}, e^{L_{r+1}})`.
-/
theorem lower_bound_block (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ x : ℝ,
      Real.exp (Lr r) ≤ x → x < Real.exp (Lr (r + 1)) →
        x * Real.exp (-(c₀ + ε) * Sscale x) ≤ (Acount x : ℝ) := by
  -- By `(lower_bound_subsequence hLayer) (ε/2) (half_pos hε)`, we get `hsub`.
  have h_lower_bound_subsequence : ∀ᶠ r in atTop, Real.exp (Lr r) * Real.exp (-(c₀ + ε / 2) * Real.sqrt (Lr r) * Real.log (Lr r)) ≤ (Acount (Real.exp (Lr r)) : ℝ) := by
    convert (lower_bound_subsequence hLayer) ( ε / 2 ) ( half_pos hε ) using 1;
  -- By `Lr_gap_negligible`, we get `hgap`.
  have h_Lr_gap_negligible : ∀ᶠ r in atTop, |(Lr (r + 1) - Lr r) / (Real.sqrt (Lr r) * Real.log (Lr r))| < ε / 2 := by
    convert Metric.tendsto_nhds.mp ( Lr_gap_negligible ) ( ε / 2 ) ( half_pos hε ) using 1 ; norm_num [ abs_div, abs_mul ];
  filter_upwards [ h_lower_bound_subsequence, h_Lr_gap_negligible, Lr_eventually_lt, Lr_tendsto_atTop.eventually_ge_atTop ( Real.exp 1 ) ] with r hr₁ hr₂ hr₃ hr₄;
  intro x hx₁ hx₂
  have h_log_x : Real.log x < Lr (r + 1) := by
    rwa [ Real.log_lt_iff_lt_exp ( lt_of_lt_of_le ( by positivity ) hx₁ ) ]
  have h_Sscale_x : Sscale x ≥ Real.sqrt (Lr r) * Real.log (Lr r) := by
    have h_Sscale_x : Sscale x ≥ Sscale (Real.exp (Lr r)) := by
      apply Sscale_le;
      · exact Real.exp_le_exp.mpr hr₄;
      · linarith;
    convert h_Sscale_x using 1 ; norm_num [ Sscale ]
  have h_gr : Lr (r + 1) - Lr r ≤ (ε / 2) * Real.sqrt (Lr r) * Real.log (Lr r) := by
    rw [ abs_lt ] at hr₂;
    rw [ div_lt_iff₀ ] at hr₂ <;> nlinarith [ show 0 < Real.sqrt ( Lr r ) * Real.log ( Lr r ) from mul_pos ( Real.sqrt_pos.mpr <| by linarith [ Real.exp_pos 1 ] ) ( Real.log_pos <| by linarith [ Real.add_one_le_exp 1 ] ) ];
  refine le_trans ?_ ( hr₁.trans ?_ );
  · rw [ ← Real.exp_log ( show 0 < x from lt_of_lt_of_le ( by positivity ) hx₁ ) ];
    rw [ ← Real.exp_add, ← Real.exp_add ] ; norm_num [ Sscale ] at * ; nlinarith [ show 0 < c₀ by exact one_div_pos.mpr <| mul_pos zero_lt_two <| Real.sqrt_pos.mpr <| Real.log_pos one_lt_two ] ;
  · exact_mod_cast Acount_mono ( show Real.exp ( Lr r ) ≤ x from hx₁ )

/-
**Theorem 5.3 (constructive lower bound).**  For every `ε > 0`, eventually
`A(x) ≥ x · exp(-(c₀ + ε)·S(x))`.
-/
theorem lower_bound (hLayer : LayerEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      x * Real.exp (-(c₀ + ε) * Sscale x) ≤ (Acount x : ℝ) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ r ≥ R, ∀ x : ℝ, Real.exp (Lr r) ≤ x → x < Real.exp (Lr (r + 1)) → x * Real.exp (-(c₀ + ε) * Sscale x) ≤ (Acount x : ℝ) := by
    exact Filter.eventually_atTop.mp ( (lower_bound_block hLayer) ε hε ) |> fun ⟨ R, hR ⟩ => ⟨ R, fun r hr x hx₁ hx₂ => hR r hr x hx₁ hx₂ ⟩;
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k ≤ R, Lr k ≤ M := by
    exact ⟨ ∑ k ∈ Finset.range ( R + 1 ), |Lr k|, fun k hk => le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun a _ => abs_nonneg ( Lr a ) ) ( Finset.mem_range_succ_iff.mpr hk ) ) ⟩;
  -- For any $x \geq \exp(M)$, there exists $r \geq R$ such that $\exp(Lr(r)) \leq x < \exp(Lr(r+1))$.
  have h_exists_r : ∀ᶠ x in atTop, ∃ r ≥ R, Real.exp (Lr r) ≤ x ∧ x < Real.exp (Lr (r + 1)) := by
    have h_exists_r : ∀ᶠ x in atTop, ∃ r ≥ R, x < Real.exp (Lr (r + 1)) := by
      have h_exists_r : Filter.Tendsto (fun r : ℕ => Real.exp (Lr (r + 1))) Filter.atTop Filter.atTop := by
        exact Real.tendsto_exp_atTop.comp ( Lr_tendsto_atTop.comp ( Filter.tendsto_add_atTop_nat 1 ) );
      exact Filter.eventually_atTop.mpr ⟨ R, fun x hx => by rcases Filter.eventually_atTop.mp ( h_exists_r.eventually_gt_atTop x ) with ⟨ r, hr ⟩ ; exact ⟨ r + R, by linarith, hr _ <| by linarith ⟩ ⟩;
    filter_upwards [ h_exists_r, Filter.eventually_ge_atTop ( Real.exp M ) ] with x hx₁ hx₂;
    contrapose! hx₁;
    intro r hr; induction hr <;> simp_all +decide [ Nat.succ_eq_add_one ] ;
    · exact hx₁ R le_rfl ( le_trans ( Real.exp_le_exp.mpr ( hM R le_rfl ) ) hx₂ );
    · exact hx₁ _ ( by linarith ) ( by linarith );
  filter_upwards [ h_exists_r ] with x hx using by obtain ⟨ r, hr₁, hr₂, hr₃ ⟩ := hx; exact hR r hr₁ x hr₂ hr₃;
/-
Eventually `S(x) = √(log x)·log log x` is positive.
-/
theorem eventually_Sscale_pos : ∀ᶠ x : ℝ in atTop, 0 < Sscale x := by
  filter_upwards [ Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx using mul_pos ( Real.sqrt_pos.mpr ( Real.log_pos ( by linarith [ Real.add_one_le_exp 1 ] ) ) ) ( Real.log_pos ( by rw [ Real.lt_log_iff_exp_lt ] <;> linarith [ Real.add_one_le_exp 1 ] ) )

/-
**Main Theorem (Erdős Problem 768).**  One has
`lim_{x→∞} log(x / A(x)) / (√(log x) · log log x) = 1 / (2√(log 2))`.
-/
theorem log_ratio_of_layer_estimate (hLayer : LayerEstimate) :
    Tendsto
      (fun x : ℝ =>
        Real.log (x / (Acount x : ℝ)) / (Real.sqrt (Real.log x) * Real.log (Real.log x)))
      atTop (nhds c₀) := by
  refine' Metric.tendsto_nhds.mpr fun ε hε => _;
  filter_upwards [ Filter.eventually_gt_atTop 1, eventually_Sscale_pos, (lower_bound hLayer) ( ε / 2 ) ( half_pos hε ), upper_bound ( ε / 2 ) ( half_pos hε ) ] with x hx₁ hx₂ hx₃ hx₄;
  -- From the bounds, we have \((c₀ - ε/2) * Sscale x ≤ Real.log x - Real.log (Acount x) ≤ (c₀ + ε/2) * Sscale x$.
  have h_bounds : (c₀ - ε / 2) * Sscale x ≤ Real.log x - Real.log (Acount x) ∧ Real.log x - Real.log (Acount x) ≤ (c₀ + ε / 2) * Sscale x := by
    constructor <;> have := Real.log_le_log ( by positivity ) hx₃ <;> have := Real.log_le_log ( by exact Nat.cast_pos.mpr <| one_le_Acount <| by linarith ) hx₄ <;> norm_num at *; all_goals rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp ] at * ; linarith;
  rw [ Real.log_div ( by positivity ) ( by norm_cast; linarith [ one_le_Acount ( by linarith : ( 1 :ℝ ) ≤ x ) ] ) ];
  exact abs_lt.mpr ⟨ by rw [ show Sscale x = Real.sqrt ( Real.log x ) * Real.log ( Real.log x ) by rfl ] at *; nlinarith [ mul_div_cancel₀ ( Real.log x - Real.log ( Acount x ) ) hx₂.ne' ], by rw [ show Sscale x = Real.sqrt ( Real.log x ) * Real.log ( Real.log x ) by rfl ] at *; nlinarith [ mul_div_cancel₀ ( Real.log x - Real.log ( Acount x ) ) hx₂.ne' ] ⟩


end Erdos768


private theorem density_of_layer_estimate (h : Erdos768.LayerEstimate) :
    (open Filter Asymptotics in
let HasErdos768Property (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ d, d ∣ n ∧ 1 < d ∧ d % p = 1;
let erdos768Count (N : ℕ) : ℕ := (by
  classical
  exact ((Finset.Icc 1 N).filter HasErdos768Property).card);
let erdos768Density (N : ℕ) : ℝ :=
  (erdos768Count N : ℝ) / (N : ℝ);
let erdos768Scale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ));
∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      erdos768Density N = Real.exp (-(c + error N) * erdos768Scale N)) :=
  Erdos768.natural_density_of_limit (Erdos768.log_ratio_of_layer_estimate h)


end

namespace Erdos768
open Filter Finset
open scoped Classical

private theorem theta_exp_accuracy :
    ∀ᶠ u : ℝ in atTop,
      |Chebyshev.theta (Real.exp u) - Real.exp u| ≤ Real.exp u / (32 * u^2) := by
  obtain ⟨M, hM, X, hX, hs⟩ := OAI.LargePrimeGaps.siegelWalfisz 4 1 (by norm_num) (by norm_num)
  have hg := Real.tendsto_exp_atTop.eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 4 (s := 1/2) (by norm_num))
  filter_upwards [hg, Real.tendsto_exp_atTop.eventually_ge_atTop X,
    eventually_ge_atTop (max 128 (64*M))] with u hg hX' hu
  let x := Real.exp u
  have hx : 0 < x := Real.exp_pos _
  have hu128 := (le_max_left _ _).trans hu
  have huM := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hl : Real.log x = u := Real.log_exp u
  have h := hs x hX' 1 (by norm_num) (by simp [hl]; linarith) (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
  have hChar (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]
    simp
  have hid : OAI.LargePrimeGaps.primeCharacterError x (1 : DirichletCharacter ℂ 1) =
      ((Chebyshev.psi x - x : ℝ) : ℂ) := by
    simp [OAI.LargePrimeGaps.primeCharacterError, OAI.LargePrimeGaps.primeCharacterPrefix,
      hChar, Chebyshev.psi, Complex.ofReal_sum]
  rw [hid, Complex.norm_real, Real.norm_eq_abs, hl, Real.rpow_neg hu0.le,
    show u ^ (4:ℝ) = u^4 by exact Real.rpow_natCast u 4] at h
  have hsmall : |Chebyshev.psi x - x| ≤ x / (64*u^2) := by
    apply h.trans
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hMu : M * 64 ≤ u^2 := by nlinarith [mul_nonneg hu0.le (show 0 ≤ u-1 by linarith)]
    calc M*x*(64*u^2) = (M*64)*(x*u^2) := by ring
         _ ≤ u^2*(x*u^2) := mul_le_mul_of_nonneg_right hMu (by positivity)
         _ = x*u^4 := by ring
  have hroot : u^4 ≤ Real.sqrt x := by
    change Real.log x ^ (4:ℝ) ≤ x ^ (1/2 : ℝ) at hg
    rw [hl, ← Real.sqrt_eq_rpow, show u^(4:ℝ) = u^4 from Real.rpow_natCast u 4] at hg
    exact hg
  have hv : 128 * u^3 ≤ Real.sqrt x :=
    (show 128 * u^3 ≤ u^4 by nlinarith [mul_nonneg (sub_nonneg.mpr hu128) (pow_nonneg hu0.le 3)]).trans hroot
  have hx1 : 1 ≤ x := by exact le_trans hX.le hX'
  have hpt := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  rw [hl] at hpt
  have hsmall' : |Chebyshev.psi x - Chebyshev.theta x| ≤ x / (64*u^2) := by
    apply hpt.trans
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg x), Real.sq_sqrt hx.le]
  calc |Chebyshev.theta (Real.exp u) - Real.exp u| ≤
        |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
       _ ≤ x / (64*u^2) + x / (64*u^2) := add_le_add (by simpa only [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x)] using hsmall') hsmall
       _ = Real.exp u / (32*u^2) := by dsimp [x]; ring

private theorem window_theta_le {u v : ℝ} (hvu : v ≤ u) :
    Chebyshev.theta (Real.exp u) - Chebyshev.theta (Real.exp v) ≤
      (((Finset.Icc 1 ⌊Real.exp u⌋₊).filter (fun p => Nat.Prime p ∧ Real.exp v < (p:ℝ))).card : ℝ) * u := by
  let P (w : ℝ) := (Finset.Ioc 0 ⌊Real.exp w⌋₊).filter Nat.Prime
  have hs : P v ⊆ P u := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hi, hprime⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hi).1,
      (Finset.mem_Ioc.mp hi).2.trans (Nat.floor_mono (Real.exp_le_exp.mpr hvu))⟩,hprime⟩
  have hdiff : P u \ P v = (Finset.Icc 1 ⌊Real.exp u⌋₊).filter
      (fun p => Nat.Prime p ∧ Real.exp v < (p:ℝ)) := by
    ext p
    simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Nat.le_floor_iff (Real.exp_pos _).le]
    constructor <;> intro h
    · exact ⟨⟨h.1.1.1, h.1.1.2⟩,h.1.2,lt_of_not_ge (fun e => h.2 ⟨⟨h.1.1.1,e⟩,h.1.2⟩)⟩
    · exact ⟨⟨⟨h.1.1,h.1.2⟩,h.2.1⟩,fun e => h.2.2.not_ge e.1.2⟩
  change (∑ p ∈ P u, Real.log p) - (∑ p ∈ P v, Real.log p) ≤ _
  rw [← Finset.sum_sdiff_eq_sub hs, ← hdiff]
  calc ∑ p ∈ P u \ P v, Real.log p ≤ ∑ _p ∈ P u \ P v, u := by
         apply Finset.sum_le_sum
         intro p hp
         have ht := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1)
         exact (Real.log_le_log (by exact_mod_cast ht.2.pos)
           ((Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Ioc.mp ht.1).2)).trans_eq (Real.log_exp u)
       _ = _ := by simp

private theorem sw_window_count :
    ∃ U : ℝ, ∀ u δ : ℝ, U ≤ u → u⁻¹ ^ 2 ≤ δ → δ ≤ 1 →
      (((Finset.Icc 1 ⌊Real.exp u⌋₊).filter
          (fun p => Nat.Prime p ∧ Real.exp (u - δ) < (p : ℝ))).card : ℝ)
          / ((1 - Real.exp (-δ)) * Real.exp u / u) ≥ 1 / 2 := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp theta_exp_accuracy
  refine ⟨max (T+1) 4, ?_⟩
  intro u δ hu hd hd1
  have huT := (le_max_left _ _).trans hu
  have hu4 := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hd0 : 0 < δ := lt_of_lt_of_le (by positivity) hd
  let v := u - δ
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hvu : v ≤ u := by dsimp [v]; linarith
  have hvhalf : u ≤ 2*v := by dsimp [v]; linarith
  have hxu : |Chebyshev.theta (Real.exp u) - Real.exp u| ≤ Real.exp u / (32*u^2) :=
    hT u (by linarith)
  have hxv : |Chebyshev.theta (Real.exp v) - Real.exp v| ≤ Real.exp v / (32*v^2) :=
    hT v (by dsimp [v]; linarith)
  have hden : 8*u^2 ≤ 32*v^2 := by
    nlinarith [sq_le_sq' (by linarith : -(2*v) ≤ u) hvhalf]
  have he : Real.exp v / (32*v^2) ≤ Real.exp u / (8*u^2) := by
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hvu) (by positivity) hden
  have hδ : 1 / u^2 ≤ δ := by simpa only [one_div, inv_pow] using hd
  have hx : Real.exp u / (8*u^2) ≤ δ * Real.exp u / 8 := by
    calc Real.exp u / (8*u^2) = (1 / u^2) * (Real.exp u / 8) := by ring
         _ ≤ δ * (Real.exp u / 8) := mul_le_mul_of_nonneg_right hδ (by positivity)
         _ = _ := by ring
  have hwin : δ/2 ≤ 1 - Real.exp (-δ) := by
    rw [Real.exp_neg]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ)
      (show 0 ≤ 1-δ/2 by linarith)
    have hi : (Real.exp δ)⁻¹ ≤ 1-δ/2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos δ)]
      nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr hd1)]
    linarith
  have hmain : 0 < (1-Real.exp (-δ))*Real.exp u / u := by
    exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) hu0
  apply (le_div_iff₀ hmain).2
  apply (le_of_mul_le_mul_right (a := u) ?_ hu0)
  have hcount := window_theta_le hvu
  have hupper := (abs_le.mp hxv).2.trans (he.trans hx)
  have hlower := (abs_le.mp hxu).1
  have hx' : Real.exp u / (32*u^2) ≤ δ*Real.exp u/8 :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith [sq_nonneg u])).trans hx
  have hey : Real.exp v = Real.exp u * Real.exp (-δ) := by
    dsimp [v]; rw [sub_eq_add_neg, Real.exp_add]
  have hw := mul_le_mul_of_nonneg_right hwin (Real.exp_pos u).le
  rw [mul_assoc, div_mul_cancel₀ _ hu0.ne']
  apply le_trans ?_ hcount
  nlinarith only [hupper, hlower, hx', hey, hw]


private theorem actual_layer_bound :
    ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.Icc 1 r,
      (1 - Real.exp (-deltaParam r)) * Real.exp (uParam r j) / (2 * uParam r j)
        ≤ ((primeLayer r j).card : ℝ) := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u δ : ℝ, U ≤ u → u⁻¹ ^ 2 ≤ δ → δ ≤ 1 →
      (((Finset.Icc 1 ⌊Real.exp u⌋₊).filter
          (fun p => Nat.Prime p ∧ Real.exp (u - δ) < (p : ℝ))).card : ℝ)
          / ((1 - Real.exp (-δ)) * Real.exp u / u) ≥ 1 / 2 := sw_window_count
  -- Obtain the conditions on uParam r 1 and deltaParam r eventually.
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℕ, ∀ r ≥ R₁, uParam r 1 ≥ max U 1 := by
    have h_uParam_r1_tendsto : Filter.Tendsto (fun r : ℕ => uParam r 1) Filter.atTop Filter.atTop := by
      -- We'll use the fact that $uParam r 1 = vParam r - (r - 1) * deltaParam r$ and the definitions of $vParam$ and $deltaParam$.
      have h_uParam_r1 : ∀ r : ℕ, r ≥ 2 → uParam r 1 = alphaParam * ((r : ℝ) - 1) - 10 * Real.log r - ((r : ℝ) - 1) * (8 * alphaParam / Real.log r) := by
        unfold uParam vParam deltaParam; aesop;
      -- We'll use the fact that $uParam r 1$ is asymptotically equivalent to $alphaParam * r$.
      have h_uParam_r1_equiv : Filter.Tendsto (fun r : ℕ => (uParam r 1) / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
        -- We can divide the numerator and the denominator by $r$ and then take the limit as $r$ approaches infinity.
        have h_div : Filter.Tendsto (fun r : ℕ => (alphaParam * (1 - 1 / (r : ℝ)) - 10 * (Real.log r / (r : ℝ)) - (1 - 1 / (r : ℝ)) * (8 * alphaParam / Real.log r))) Filter.atTop (nhds (alphaParam)) := by
          -- We'll use the fact that $\frac{\log r}{r}$ tends to $0$ as $r$ tends to infinity.
          have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
            suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( Filter.Tendsto.mul ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ) ) ( by norm_num );
        refine h_div.congr' ( by filter_upwards [ Filter.eventually_ge_atTop 2 ] with r hr; rw [ h_uParam_r1 r hr ] ; simp [ show r ≠ 0 by linarith, sub_mul, mul_sub, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ] );
      have h_uParam_r1_pos : Filter.Tendsto (fun r : ℕ => (uParam r 1) / (r : ℝ) * (r : ℝ)) Filter.atTop Filter.atTop := by
        apply Filter.Tendsto.pos_mul_atTop;
        exacts [ show 0 < alphaParam by exact Real.log_pos one_lt_two, h_uParam_r1_equiv, tendsto_natCast_atTop_atTop ];
      exact h_uParam_r1_pos.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr; rw [ div_mul_cancel₀ _ ( by positivity ) ] );
    exact Filter.eventually_atTop.mp ( h_uParam_r1_tendsto.eventually_ge_atTop ( Max.max U 1 ) )
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℕ, ∀ r ≥ R₂, deltaParam r ≤ 1 := by
    have h_deltaParam_zero : Filter.Tendsto deltaParam Filter.atTop (nhds 0) := by
      exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
    simpa using h_deltaParam_zero.eventually ( ge_mem_nhds zero_lt_one )
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℕ, ∀ r ≥ R₃, (uParam r 1)⁻¹ ^ 2 ≤ deltaParam r := by
    have h_lim : Filter.Tendsto (fun r : ℕ => (uParam r 1)⁻¹ ^ 2 / deltaParam r) Filter.atTop (nhds 0) := by
      -- We'll use that $u \sim \alpha r$ and $\delta \sim 8\alpha / \log r$ to show that the limit is zero.
      have h_u_delta : Filter.Tendsto (fun r : ℕ => (uParam r 1)⁻¹ ^ 2 * (Real.log r) / (8 * alphaParam)) Filter.atTop (nhds 0) := by
        -- We'll use that $u \sim \alpha r$ to show that the limit is zero.
        have h_u : Filter.Tendsto (fun r : ℕ => (uParam r 1) / (r : ℝ)) Filter.atTop (nhds (alphaParam)) := by
          unfold uParam vParam deltaParam alphaParam;
          -- We can divide the numerator and the denominator by $r$ and then take the limit as $r \to \infty$.
          suffices h_div : Filter.Tendsto (fun r : ℕ => (Real.log 2 * (1 - 1 / (r : ℝ)) - 10 * Real.log r / (r : ℝ) - (1 - 1 / (r : ℝ)) * (8 * Real.log 2 / Real.log r))) Filter.atTop (nhds (Real.log 2)) by
            refine h_div.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with r hr using by simp [ hr.ne', div_eq_mul_inv, mul_sub, sub_mul, mul_comm, mul_left_comm ] );
          -- We'll use the fact that $\frac{\log r}{r} \to 0$ as $r \to \infty$.
          have h_log_r_div_r : Filter.Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) Filter.atTop (nhds 0) := by
            -- Let $y = \frac{1}{x}$ so we can rewrite the limit expression as $\lim_{y \to 0^+} y \ln(1/y)$.
            suffices h_change_var : Filter.Tendsto (fun y : ℝ => y * Real.log (1 / y)) (Filter.map (fun x => 1 / x) Filter.atTop) (nhds 0) by
              exact h_change_var.comp ( Filter.map_mono tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [Pi.neg_def] using Real.continuous_mul_log.neg.tendsto 0 );
          norm_num [ mul_div_assoc ];
          exact le_trans ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.mul ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ) ( tendsto_const_nhds.mul h_log_r_div_r ) ) ( Filter.Tendsto.mul ( tendsto_const_nhds.sub ( tendsto_inv_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.mul ( tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop ) ) ) ) ) ( by norm_num );
        have h_log_r : Filter.Tendsto (fun r : ℕ => (Real.log r) / (r : ℝ) ^ 2) Filter.atTop (nhds 0) := by
          refine' squeeze_zero_norm' _ tendsto_inv_atTop_nhds_zero_nat;
          filter_upwards [ Filter.eventually_gt_atTop 1 ] with n hn using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; rw [ inv_eq_one_div, div_le_div_iff₀ ] <;> first | positivity | nlinarith [ Real.log_le_sub_one_of_pos ( by positivity : 0 < ( n : ℝ ) ) ] ;
        convert h_log_r.mul ( h_u.inv₀ ( show alphaParam ≠ 0 by exact ne_of_gt ( Real.log_pos one_lt_two ) ) |> Filter.Tendsto.pow <| 2 ) |> Filter.Tendsto.div_const <| 8 * alphaParam using 2 <;> ring_nf;
        by_cases h : ‹_› = 0 <;> simp +decide [ h ];
      convert h_u_delta using 2 ; norm_num [ deltaParam ] ; ring_nf;
      norm_num ; ring;
    have := h_lim.eventually ( gt_mem_nhds zero_lt_one );
    obtain ⟨ R₃, hR₃ ⟩ := Filter.eventually_atTop.mp this;
    exact ⟨ R₃ + 2, fun r hr => by have := hR₃ r ( by linarith ) ; rw [ div_lt_one ( show 0 < deltaParam r from div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( by norm_cast; linarith ) ) ) ] at this; linarith ⟩;
  refine' Filter.eventually_atTop.mpr ⟨ Max.max R₁ ( Max.max R₂ R₃ ), fun r hr j hj => _ ⟩ ; specialize hU ( uParam r j ) ( deltaParam r ) _ _ _ <;> simp_all +decide [ primeLayer ];
  · refine' le_trans ( hR₁ r hr.1 |>.1 ) _;
    unfold uParam; norm_num;
    nlinarith [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith, show ( r : ℝ ) ≥ j by norm_cast; linarith, show ( deltaParam r : ℝ ) ≥ 0 by exact div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith ) ) ) ];
  · refine' le_trans _ ( hR₃ r hr.2.2 );
    gcongr;
    · exact sq_pos_of_pos ( by linarith [ hR₁ r hr.1 ] );
    · linarith [ hR₁ r hr.1 ];
    · unfold uParam; norm_num;
      nlinarith [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith, show ( r : ℝ ) ≥ j by norm_cast; linarith, show ( deltaParam r : ℝ ) ≥ 0 by exact div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith ) ) ) ];
  · rw [ le_div_iff₀ ] at hU <;> norm_num at *;
    · convert hU using 1 ; ring;
    · refine' div_pos ( mul_pos ( sub_pos.mpr ( Real.exp_lt_one_iff.mpr _ ) ) ( Real.exp_pos _ ) ) ( _ );
      · exact neg_neg_of_pos ( div_pos ( mul_pos ( by norm_num ) ( Real.log_pos one_lt_two ) ) ( Real.log_pos ( Nat.one_lt_cast.mpr ( Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ by linarith, by rintro rfl; norm_num [ deltaParam ] at * ⟩ ) ) ) );
      · refine' lt_of_lt_of_le _ ( show uParam r j ≥ uParam r 1 from _ );
        · linarith [ hR₁ r hr.1 ];
        · unfold uParam; norm_num;
          nlinarith [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith, show ( r : ℝ ) ≥ j by norm_cast; linarith, show ( deltaParam r : ℝ ) ≥ 0 by exact div_nonneg ( mul_nonneg ( by norm_num ) ( Real.log_nonneg one_le_two ) ) ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith ) ) ) ]


end Erdos768

theorem Conjectures.Erdos.P768 : (open Filter Asymptotics in
let HasErdos768Property (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ d, d ∣ n ∧ 1 < d ∧ d % p = 1;
let erdos768Count (N : ℕ) : ℕ := (by
  classical
  exact ((Finset.Icc 1 N).filter HasErdos768Property).card);
let erdos768Density (N : ℕ) : ℝ :=
  (erdos768Count N : ℝ) / (N : ℝ);
let erdos768Scale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ));
∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      erdos768Density N = Real.exp (-(c + error N) * erdos768Scale N)) :=
  density_of_layer_estimate Erdos768.actual_layer_bound
