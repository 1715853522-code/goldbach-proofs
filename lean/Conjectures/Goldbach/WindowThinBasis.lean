import Main
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Conjectures.Goldbach.FrontierGrhMediumZones

section GoldbachFrontierSqrtModulusArcBand

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace GoldbachFrontierSqrt

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap center centers arc radius mem_centers centers_mono
  measurable_arc arc_eq_Icc mem_cap measurable_cap arc_mono cap_mono common_arc_unique
  sum_centers_eq sum_numerators_le_real)
open GoldbachGRHKernel (kernel mass kernel_continuous mass_nonneg mass_mono mass_loss)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachGRHApproximation (integrand)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)
open GoldbachWindow (poly moving)

private theorem goldbach_grh : Goldbach.GRH := LFunction_eq_zero_re

/-! ### Section 1: Elementary Gaussian Plancherel bound -/

private theorem integral_gaussian_kernel_right (t : ℝ) :
    (∫ s : ℝ, Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4))) = 2 * Real.pi := by
  have hrew : (fun s : ℝ => Real.exp (-((t - s) ^ 2 / 4))) =
      (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * (s - t) ^ 2)) := by
    funext s; congr 1; ring
  rw [integral_const_mul, hrew,
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) t,
    integral_gaussian (1 / 4 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  nlinarith [Real.mul_self_sqrt hpi]

private theorem integral_gaussian_kernel_left (s : ℝ) :
    (∫ t : ℝ, Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4))) = 2 * Real.pi := by
  have hrew : (fun t : ℝ => Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4))) =
      (fun t : ℝ => Real.sqrt Real.pi * Real.exp (-((s - t) ^ 2 / 4))) := by
    funext t; congr 2; ring
  rw [hrew]
  exact integral_gaussian_kernel_right s

private theorem gaussian_plancherel_zero {g : ℝ → ℂ}
    (hg1 : Integrable g) (hg2 : Integrable (fun t : ℝ => ‖g t‖ ^ 2)) :
    (∫ v : ℝ, Real.exp (-v ^ 2) *
        ‖∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      (2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
  let F (v : ℝ) : ℂ := ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hExpInt : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hPairNorm : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖g p.2‖) :=
    hg1.norm.mul_prod hg1.norm
  have hTripleNorm :
      Integrable (fun x : ℝ × (ℝ × ℝ) => Real.exp (-x.1 ^ 2) * (‖g x.2.1‖ * ‖g x.2.2‖)) :=
    hExpInt.mul_prod hPairNorm
  let K (v : ℝ) (p : ℝ × ℝ) : ℂ :=
    (Real.exp (-v ^ 2) : ℂ) *
      (g p.1 * conj (g p.2) * Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v : ℂ)))
  have hKint : Integrable (Function.uncurry K) := by
    refine hTripleNorm.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => (Real.exp (-x.1 ^ 2) : ℂ)) volume :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_fst.pow 2).neg)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => g x.2.1) volume :=
        hg1.aestronglyMeasurable.comp_fst.comp_snd
      have h3 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => conj (g x.2.2)) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hg1.aestronglyMeasurable).comp_snd.comp_snd
      have h4 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * ((x.2.1 - x.2.2 : ℝ) : ℂ) * (x.1 : ℂ))) volume := by
        fun_prop
      exact h1.mul ((h2.mul h3).mul h4)
    · filter_upwards with x
      simp only [Function.uncurry, K, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_conj]
      rw [show Complex.I * ((x.2.1 - x.2.2 : ℝ) : ℂ) * (x.1 : ℂ) =
        (((x.2.1 - x.2.2) * x.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hFsq (v : ℝ) : ((Real.exp (-v ^ 2) * ‖F v‖ ^ 2 : ℝ) : ℂ) = ∫ p : ℝ × ℝ, K v p := by
    have hconj : conj (F v) = ∫ s : ℝ, conj (g s) * Complex.exp (-(Complex.I * (s : ℂ) * (v : ℂ))) := by
      unfold F
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hprod : F v * conj (F v) =
        ∫ p : ℝ × ℝ, g p.1 * conj (g p.2) *
          Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v : ℂ)) := by
      rw [hconj, ← integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      calc
        g p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * (v : ℂ)) *
            (conj (g p.2) * Complex.exp (-(Complex.I * (p.2 : ℂ) * (v : ℂ)))) =
          g p.1 * conj (g p.2) *
            (Complex.exp (Complex.I * (p.1 : ℂ) * (v : ℂ)) *
              Complex.exp (-(Complex.I * (p.2 : ℂ) * (v : ℂ)))) := by ring
        _ = g p.1 * conj (g p.2) *
            Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hprod, ← integral_const_mul]
  have hSwap : ((∫ v : ℝ, Real.exp (-v ^ 2) * ‖F v‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, g p.1 * conj (g p.2) *
        ((Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hFsq]
    rw [integral_integral_swap hKint]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hpull : (fun v : ℝ => K v p) = fun v : ℝ =>
        (g p.1 * conj (g p.2)) *
          (Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v : ℂ)) *
            Complex.exp (-(1 : ℂ) * (v : ℂ) ^ 2)) := by
      funext v
      dsimp only [K]
      rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
      ring_nf
    rw [hpull, integral_const_mul, fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num)]
    congr 1
    have hsqrtPi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      congr 1
      norm_num
    rw [div_one, hsqrtPi, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hKernelLe (p : ℝ × ℝ) :
      Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) ≤ Real.sqrt Real.pi :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hInt1 : Integrable (fun p : ℝ × ℝ =>
      ‖g p.1‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) := by
    change Integrable _ (volume.prod volume)
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
      · have hrew : (fun s : ℝ => Real.exp (-((t - s) ^ 2 / 4))) =
            (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * (s - t) ^ 2)) := by
          funext s; congr 1; ring
        have hi : Integrable (fun s : ℝ => Real.exp (-((t - s) ^ 2 / 4))) := by
          rw [hrew]
          exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right t
        exact (hi.const_mul (Real.sqrt Real.pi)).const_mul (‖g t‖ ^ 2)
      · have heq : (fun t : ℝ =>
            ∫ s : ℝ, ‖‖g t‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))‖) =
            fun t : ℝ => (2 * Real.pi) * ‖g t‖ ^ 2 := by
          funext t
          have h1 : (fun s : ℝ =>
              ‖‖g t‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))‖) =
              fun s : ℝ => ‖g t‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4))) := by
            funext s
            exact Real.norm_of_nonneg (by positivity)
          rw [h1, integral_const_mul, integral_gaussian_kernel_right]
          ring
        rw [heq]
        exact hg2.const_mul (2 * Real.pi)
    · exact (hg2.aestronglyMeasurable.comp_fst).mul (by fun_prop)
  have hInt2 : Integrable (fun p : ℝ × ℝ =>
      ‖g p.2‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) := by
    change Integrable _ (volume.prod volume)
    rw [integrable_prod_iff']
    · refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
      · have hrew : (fun t : ℝ => Real.exp (-((t - s) ^ 2 / 4))) =
            (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * (t - s) ^ 2)) := by
          funext t; congr 1; ring
        have hi : Integrable (fun t : ℝ => Real.exp (-((t - s) ^ 2 / 4))) := by
          rw [hrew]
          exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right s
        exact (hi.const_mul (Real.sqrt Real.pi)).const_mul (‖g s‖ ^ 2)
      · have heq : (fun s : ℝ =>
            ∫ t : ℝ, ‖‖g s‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))‖) =
            fun s : ℝ => (2 * Real.pi) * ‖g s‖ ^ 2 := by
          funext s
          have h1 : (fun t : ℝ =>
              ‖‖g s‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))‖) =
              fun t : ℝ => ‖g s‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4))) := by
            funext t
            exact Real.norm_of_nonneg (by positivity)
          rw [h1, integral_const_mul, integral_gaussian_kernel_left]
          ring
        rw [heq]
        exact hg2.const_mul (2 * Real.pi)
    · exact (hg2.aestronglyMeasurable.comp_snd).mul (by fun_prop)
  have hIntMid : Integrable (fun p : ℝ × ℝ =>
      ‖g p.1 * conj (g p.2) *
        ((Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) : ℝ) : ℂ)‖) := by
    refine (hPairNorm.const_mul (Real.sqrt Real.pi)).mono' ?_ ?_
    · exact ((hg1.aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hg1.aestronglyMeasurable).comp_snd).mul
        (by fun_prop)).norm
    · filter_upwards with p
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        ‖g p.1‖ * ‖g p.2‖ * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4))) ≤
          ‖g p.1‖ * ‖g p.2‖ * Real.sqrt Real.pi :=
            mul_le_mul_of_nonneg_left (hKernelLe p) (by positivity)
        _ = _ := by ring
  have hRe := congrArg Complex.re hSwap
  rw [Complex.ofReal_re] at hRe
  calc
    (∫ v : ℝ, Real.exp (-v ^ 2) * ‖F v‖ ^ 2) =
        (∫ p : ℝ × ℝ, g p.1 * conj (g p.2) *
          ((Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) : ℝ) : ℂ)).re := hRe
    _ ≤ ‖∫ p : ℝ × ℝ, g p.1 * conj (g p.2) *
          ((Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) : ℝ) : ℂ)‖ := Complex.re_le_norm _
    _ ≤ ∫ p : ℝ × ℝ, ‖g p.1 * conj (g p.2) *
          ((Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, (1 / 2 : ℝ) *
          (‖g p.1‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4))) +
            ‖g p.2‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) := by
        refine integral_mono hIntMid ((hInt1.add hInt2).const_mul (1 / 2 : ℝ)) fun p => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have ham : ‖g p.1‖ * ‖g p.2‖ ≤ (1 / 2 : ℝ) * (‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) := by
          nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖)]
        have hkn : 0 ≤ Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right ham hkn]
    _ = (1 / 2 : ℝ) *
          ((∫ p : ℝ × ℝ, ‖g p.1‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) +
            (∫ p : ℝ × ℝ, ‖g p.2‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4))))) := by
        rw [integral_const_mul, integral_add hInt1 hInt2]
    _ = (2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
        have hA : (∫ p : ℝ × ℝ,
            ‖g p.1‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) =
            (2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
          change (∫ p : ℝ × ℝ, _ ∂(volume.prod volume)) = _
          rw [integral_prod _ hInt1]
          have hinner : (fun t : ℝ =>
              ∫ s : ℝ, ‖g t‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))) =
              fun t : ℝ => (2 * Real.pi) * ‖g t‖ ^ 2 := by
            funext t
            rw [integral_const_mul, integral_gaussian_kernel_right]
            ring
          rw [hinner, integral_const_mul]
        have hB : (∫ p : ℝ × ℝ,
            ‖g p.2‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((p.1 - p.2) ^ 2 / 4)))) =
            (2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
          change (∫ p : ℝ × ℝ, _ ∂(volume.prod volume)) = _
          rw [integral_prod_symm _ hInt2]
          have hinner : (fun s : ℝ =>
              ∫ t : ℝ, ‖g s‖ ^ 2 * (Real.sqrt Real.pi * Real.exp (-((t - s) ^ 2 / 4)))) =
              fun s : ℝ => (2 * Real.pi) * ‖g s‖ ^ 2 := by
            funext s
            rw [integral_const_mul, integral_gaussian_kernel_left]
            ring
          rw [hinner, integral_const_mul]
        rw [hA, hB]
        ring

private theorem gaussian_plancherel_interval {g : ℝ → ℂ}
    (hg1 : Integrable g) (hg2 : Integrable (fun t : ℝ => ‖g t‖ ^ 2))
    {u₀ L : ℝ} (hL : 0 ≤ L) :
    (∫ u in u₀..(u₀ + L),
        ‖(1 / (2 * Real.pi) : ℝ) •
          (∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))‖ ^ 2) ≤
      (Real.exp (L ^ 2) / (2 * Real.pi)) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
  let g' (t : ℝ) : ℂ := g t * Complex.exp (Complex.I * (t : ℂ) * (u₀ : ℂ))
  have hgn (t : ℝ) : ‖g' t‖ = ‖g t‖ := by
    dsimp only [g']
    rw [norm_mul, show Complex.I * (t : ℂ) * (u₀ : ℂ) = ((t * u₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg'1 : Integrable g' :=
    hg1.norm.mono' (hg1.aestronglyMeasurable.mul (by fun_prop))
      (Eventually.of_forall fun t => le_of_eq (hgn t))
  have hg'2 : Integrable (fun t : ℝ => ‖g' t‖ ^ 2) := by
    simpa only [hgn] using hg2
  let F (u : ℝ) : ℂ := ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
  let F' (v : ℝ) : ℂ := ∫ t : ℝ, g' t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hFshift (v : ℝ) : F (v + u₀) = F' v := by
    unfold F F' g'
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_assoc (g t), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hF'cont : Continuous F' := by
    refine continuous_of_dominated (bound := fun t => ‖g' t‖) ?_ ?_ hg'1.norm ?_
    · intro v; exact hg'1.aestronglyMeasurable.mul (by fun_prop)
    · intro v; filter_upwards with t
      rw [norm_mul, show Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    · filter_upwards with t; fun_prop
  have hF'bound (v : ℝ) : ‖F' v‖ ≤ ∫ t : ℝ, ‖g t‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, hgn, show Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hExpInt : Integrable (fun v : ℝ => Real.exp (-v ^ 2) * ‖F' v‖ ^ 2) := by
    have hG := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      ((∫ t : ℝ, ‖g t‖) ^ 2)
    refine hG.mono'
      ((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        (hF'cont.norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hF'bound v) 2
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-v ^ 2)).le,
      show Real.exp (-1 * v ^ 2) = Real.exp (-v ^ 2) by congr 1; ring]
  have hMain := gaussian_plancherel_zero hg'1 hg'2
  simp_rw [hgn] at hMain
  have hInterval : Real.exp (-L ^ 2) * (∫ v in (0 : ℝ)..L, ‖F' v‖ ^ 2) ≤
      (2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hL, ← integral_const_mul]
    calc
      (∫ v in Set.Ioc (0 : ℝ) L, Real.exp (-L ^ 2) * ‖F' v‖ ^ 2) ≤
          ∫ v in Set.Ioc (0 : ℝ) L, Real.exp (-v ^ 2) * ‖F' v‖ ^ 2 := by
        refine setIntegral_mono_on (((hF'cont.norm.pow 2).intervalIntegrable 0 L).1.const_mul _)
          hExpInt.integrableOn measurableSet_Ioc fun v hv => ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply Real.exp_le_exp.mpr
        have hv0 : 0 ≤ v := hv.1.le
        have hvL : v ≤ L := hv.2
        nlinarith [sq_nonneg (L - v)]
      _ ≤ ∫ v : ℝ, Real.exp (-v ^ 2) * ‖F' v‖ ^ 2 :=
        setIntegral_le_integral hExpInt (Eventually.of_forall fun v => by positivity)
      _ ≤ _ := hMain
  have hShiftInt : (∫ u in u₀..(u₀ + L), ‖F u‖ ^ 2) = ∫ v in (0 : ℝ)..L, ‖F' v‖ ^ 2 := by
    have hs := intervalIntegral.integral_comp_add_right (fun u : ℝ => ‖F u‖ ^ 2) u₀ (a := 0) (b := L)
    simp only [zero_add, add_comm L u₀, hFshift] at hs
    exact hs.symm
  have hScale (u : ℝ) :
      ‖(1 / (2 * Real.pi) : ℝ) • F u‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖F u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  change (∫ u in u₀..(u₀ + L), ‖(1 / (2 * Real.pi) : ℝ) • F u‖ ^ 2) ≤ _
  simp_rw [hScale, intervalIntegral.integral_const_mul, hShiftInt]
  have hI : (∫ v in (0 : ℝ)..L, ‖F' v‖ ^ 2) ≤
      Real.exp (L ^ 2) * ((2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hInterval (Real.exp_pos (L ^ 2)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    (1 / (2 * Real.pi)) ^ 2 * (∫ v in (0 : ℝ)..L, ‖F' v‖ ^ 2) ≤
        (1 / (2 * Real.pi)) ^ 2 * (Real.exp (L ^ 2) * ((2 * Real.pi) * (∫ t : ℝ, ‖g t‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (Real.exp (L ^ 2) / (2 * Real.pi)) * (∫ t : ℝ, ‖g t‖ ^ 2) := by
      field_simp [hpi.ne']

/-! ### Section 2: Smoothed contour shift and Dirichlet multiplicative variance -/

private noncomputable def smoothFactor (ε₀ : ℝ) (s : ℂ) : ℂ :=
  (((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - 1) / ((ε₀ : ℂ) * (s + 1))

private noncomputable def diffKernel (r ε₀ : ℝ) (s : ℂ) : ℂ :=
  (((r : ℂ) ^ s - 1) / s) * smoothFactor ε₀ s

private theorem kernel_scale_eq {y ε₀ : ℝ} (hy : 0 < y) (hε : 0 < ε₀) (s : ℂ) :
    GoldbachSmoothing.kernel y (ε₀ * y) s = (y : ℂ) ^ s * (smoothFactor ε₀ s / s) := by
  unfold GoldbachSmoothing.kernel smoothFactor
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hadd : ((y + ε₀ * y : ℝ) : ℂ) = (y : ℂ) * ((1 + ε₀ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, Complex.mul_cpow_ofReal_nonneg hy.le (by positivity : (0 : ℝ) ≤ 1 + ε₀),
    Complex.cpow_add _ _ hyC, Complex.cpow_one]
  have hnum : (y : ℂ) ^ s * (y : ℂ) * ((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ s * (y : ℂ) =
      (y : ℂ) * ((y : ℂ) ^ s * (((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - 1)) := by ring
  rw [hnum, Complex.ofReal_mul]
  by_cases hs : s = 0
  · simp [hs]
  by_cases hs1 : s + 1 = 0
  · simp [hs1]
  have hεC : (ε₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp [hyC, hεC, hs, hs1]

private theorem kernel_diff_eq {r y ε₀ : ℝ} (hr : 0 < r) (hy : 0 < y) (hε : 0 < ε₀) (s : ℂ) :
    GoldbachSmoothing.kernel (r * y) (ε₀ * (r * y)) s - GoldbachSmoothing.kernel y (ε₀ * y) s =
      (y : ℂ) ^ s * diffKernel r ε₀ s := by
  rw [kernel_scale_eq (mul_pos hr hy) hε, kernel_scale_eq hy hε,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hy.le]
  unfold diffKernel
  ring

private theorem norm_smoothFactor_le {ε₀ : ℝ} (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re ≤ 2) :
    ‖smoothFactor ε₀ s‖ ≤ 4 := by
  have hint : (∫ u : ℝ in (1 : ℝ)..(1 + ε₀), (u : ℂ) ^ s) =
      (((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1) := by
    have h := integral_cpow (a := (1 : ℝ)) (b := 1 + ε₀) (r := s) (Or.inl (by linarith : -1 < s.re))
    simpa only [Complex.ofReal_one, Complex.one_cpow] using h
  have hsf : smoothFactor ε₀ s = (∫ u : ℝ in (1 : ℝ)..(1 + ε₀), (u : ℂ) ^ s) / (ε₀ : ℂ) := by
    rw [hint]
    unfold smoothFactor
    rw [div_div, mul_comm]
  have hbound : ∀ u ∈ Set.uIoc (1 : ℝ) (1 + ε₀), ‖(u : ℂ) ^ s‖ ≤ 4 := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    calc
      u ^ s.re ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow hu0.le (by linarith [hu.2]) hs0.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
      _ = 4 := by norm_num
  rw [hsf, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show 1 + ε₀ - 1 = ε₀ by ring, abs_of_pos hε] at hi
  exact (div_le_iff₀ hε).2 hi

private theorem norm_diffKernel_small {r ε₀ : ℝ} (hr1 : 1 ≤ r)
    (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) :
    ‖diffKernel r ε₀ s‖ ≤ 4 * (r - 1) := by
  have hint : (∫ u : ℝ in (1 : ℝ)..r, (u : ℂ) ^ (s - 1)) = ((r : ℂ) ^ s - 1) / s := by
    have h := integral_cpow (a := (1 : ℝ)) (b := r) (r := s - 1)
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith : -1 < (s - 1).re))
    simpa only [sub_add_cancel, Complex.ofReal_one, Complex.one_cpow] using h
  have hbd : ∀ u ∈ Set.uIoc (1 : ℝ) r, ‖(u : ℂ) ^ (s - 1)‖ ≤ 1 := by
    intro u hu
    rw [Set.uIoc_of_le hr1] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu.1.le (by linarith)
  have h1 : ‖((r : ℂ) ^ s - 1) / s‖ ≤ r - 1 := by
    rw [← hint]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hr1)] using hi
  have h2 := norm_smoothFactor_le hε hε1 hs0 (by linarith)
  unfold diffKernel
  rw [norm_mul]
  calc
    ‖((r : ℂ) ^ s - 1) / s‖ * ‖smoothFactor ε₀ s‖ ≤ (r - 1) * 4 :=
      mul_le_mul h1 h2 (norm_nonneg _) (sub_nonneg.mpr hr1)
    _ = 4 * (r - 1) := by ring

private theorem norm_diffKernel_med {r ε₀ : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : s.im ≠ 0) :
    ‖diffKernel r ε₀ s‖ ≤ 12 / |s.im| := by
  have hr0 : 0 < r := by linarith
  have hnum : ‖(r : ℂ) ^ s - 1‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
    have hrpow : r ^ s.re ≤ 2 := by
      calc
        r ^ s.re ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow hr0.le hr2 hs0.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := by norm_num
    linarith
  have h1 : ‖((r : ℂ) ^ s - 1) / s‖ ≤ 3 / |s.im| := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr ht) (Complex.abs_im_le_norm s))
  have h2 := norm_smoothFactor_le hε hε1 hs0 (by linarith)
  unfold diffKernel
  rw [norm_mul]
  calc
    ‖((r : ℂ) ^ s - 1) / s‖ * ‖smoothFactor ε₀ s‖ ≤ (3 / |s.im|) * 4 :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 12 / |s.im| := by ring

private theorem norm_diffKernel_tail {r ε₀ : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re ≤ 2) (ht : s.im ≠ 0) :
    ‖diffKernel r ε₀ s‖ ≤ 45 / (ε₀ * |s.im| ^ 2) := by
  have hr0 : 0 < r := by linarith
  have h1 : ‖(r : ℂ) ^ s - 1‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
    have hp : r ^ s.re ≤ 4 := by
      calc
        r ^ s.re ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow hr0.le hr2 hs0.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
        _ = 4 := by norm_num
    linarith
  have h2 : ‖((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - 1‖ ≤ 9 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.add_re, Complex.one_re]
    have hp : (1 + ε₀) ^ (s.re + 1) ≤ 8 := by
      calc
        (1 + ε₀) ^ (s.re + 1) ≤ (2 : ℝ) ^ (s.re + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := by norm_num
    linarith
  have htpos : 0 < |s.im| := abs_pos.mpr ht
  have hs_im : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs1_im : |s.im| ≤ ‖s + 1‖ := by
    simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
  unfold diffKernel smoothFactor
  rw [norm_mul, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  calc
    (‖(r : ℂ) ^ s - 1‖ / ‖s‖) * (‖((1 + ε₀ : ℝ) : ℂ) ^ (s + 1) - 1‖ / (ε₀ * ‖s + 1‖)) ≤
        (5 / |s.im|) * (9 / (ε₀ * |s.im|)) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact (div_le_div_of_nonneg_right h1 (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by norm_num) htpos hs_im)
      · exact (div_le_div_of_nonneg_right h2 (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos hε htpos)
            (mul_le_mul_of_nonneg_left hs1_im hε.le))
    _ = 45 / (ε₀ * |s.im| ^ 2) := by ring

private theorem contourLog_vertical_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (σ t : ℝ), 1 / 2 < σ → σ ≤ 3 / 4 →
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        A * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ - 1 / 2)⁻¹) := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨C + 4, by positivity, ?_⟩
  intro q _ χ σ t hσlo hσhi
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzp : z = (⟨σ, t⟩ : ℂ) := by apply Complex.ext <;> simp [z]
  have hd : 0 < σ - 1 / 2 := sub_pos.mpr hσlo
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Goldbach.regularizedL χ ρ = 0) :
      σ - 1 / 2 ≤ ‖(⟨σ, t⟩ : ℂ) - ρ‖ := by
    have hre := Goldbach.regularizedL_zero_line χ goldbach_grh hρ hZ
    have h1 := Complex.re_le_norm ((⟨σ, t⟩ : ℂ) - ρ)
    simpa only [Complex.sub_re, hre] using h1
  have hld := hLog q χ t σ (σ - 1 / 2) (by linarith) (by linarith) hd hsep
  rw [← hzp] at hld
  have hpole_dist : (1 / 4 : ℝ) ≤ ‖z - 1‖ := by
    have h1 := Complex.re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re, show z.re = σ by simp [z], norm_sub_rev] at h1
    linarith
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hpole : ‖Goldbach.principalFlag χ / (z - 1)‖ ≤ 4 := by
    rw [norm_div]
    calc
      ‖Goldbach.principalFlag χ‖ / ‖z - 1‖ ≤ 1 / (1 / 4 : ℝ) :=
        (div_le_div_of_nonneg_right hflag (norm_nonneg _)).trans
          (one_div_le_one_div_of_le (by norm_num) hpole_dist)
      _ = 4 := by norm_num
  have hL1 : 1 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) := Goldbach.logHeight_ge_one q t
  have hD1 : 1 ≤ 1 + (σ - 1 / 2)⁻¹ := by
    have : 0 ≤ (σ - 1 / 2)⁻¹ := inv_nonneg.mpr hd.le
    linarith
  have h4 : 4 ≤ 4 * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ - 1 / 2)⁻¹) := by
    have hm : 1 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ - 1 / 2)⁻¹) :=
      one_le_mul_of_one_le_of_one_le hL1 hD1
    linarith
  change ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ / (z - 1)‖ ≤ _
  calc
    ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ / (z - 1)‖ ≤
        ‖logDeriv (Goldbach.regularizedL χ) z‖ + ‖Goldbach.principalFlag χ / (z - 1)‖ := by
      simpa only [norm_neg] using norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) _
    _ ≤ C * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ - 1 / 2)⁻¹) + 4 :=
      (add_le_add hld hpole)
    _ ≤ _ := by linarith

private theorem contourLog_horizontal_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (σ₀ σ t : ℝ), 1 / 2 < σ₀ → σ₀ ≤ σ → σ ≤ 2 → 1 ≤ |t| →
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        A * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ₀ - 1 / 2)⁻¹) := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨C + 1, by positivity, ?_⟩
  intro q _ χ σ₀ σ t hσ0 hσlo hσhi ht1
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzp : z = (⟨σ, t⟩ : ℂ) := by apply Complex.ext <;> simp [z]
  have hd : 0 < σ₀ - 1 / 2 := sub_pos.mpr hσ0
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Goldbach.regularizedL χ ρ = 0) :
      σ₀ - 1 / 2 ≤ ‖(⟨σ, t⟩ : ℂ) - ρ‖ := by
    have hre := Goldbach.regularizedL_zero_line χ goldbach_grh hρ hZ
    have h1 := Complex.re_le_norm ((⟨σ, t⟩ : ℂ) - ρ)
    rw [Complex.sub_re, hre] at h1
    linarith
  have hld := hLog q χ t σ (σ₀ - 1 / 2) (by linarith) hσhi hd hsep
  rw [← hzp] at hld
  have hpole_dist : (1 : ℝ) ≤ ‖z - 1‖ :=
    ht1.trans (by simpa [z] using Complex.abs_im_le_norm (z - 1))
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hpole : ‖Goldbach.principalFlag χ / (z - 1)‖ ≤ 1 := by
    rw [norm_div]
    calc
      ‖Goldbach.principalFlag χ‖ / ‖z - 1‖ ≤ 1 / 1 :=
        (div_le_div_of_nonneg_right hflag (norm_nonneg _)).trans
          (one_div_le_one_div_of_le zero_lt_one hpole_dist)
      _ = 1 := by norm_num
  have hL1 : 1 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) := Goldbach.logHeight_ge_one q t
  have hD1 : 1 ≤ 1 + (σ₀ - 1 / 2)⁻¹ := by
    have : 0 ≤ (σ₀ - 1 / 2)⁻¹ := inv_nonneg.mpr hd.le
    linarith
  have h1le : 1 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ₀ - 1 / 2)⁻¹) :=
    one_le_mul_of_one_le_of_one_le hL1 hD1
  change ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ / (z - 1)‖ ≤ _
  calc
    ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ / (z - 1)‖ ≤
        ‖logDeriv (Goldbach.regularizedL χ) z‖ + ‖Goldbach.principalFlag χ / (z - 1)‖ := by
      simpa only [norm_neg] using norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) _
    _ ≤ C * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ₀ - 1 / 2)⁻¹) + 1 :=
      (add_le_add hld hpole)
    _ ≤ _ := by linarith

private theorem contourLog_continuous_on_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσlo : 1 / 2 < σ) (hσhi : σ < 1) :
    Continuous (fun t : ℝ => Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hcz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hzr (t : ℝ) : (z t).re = σ := by simp [z]
  have hnz (t : ℝ) : Goldbach.regularizedL χ (z t) ≠ 0 := by
    intro hz
    have h := Goldbach.regularizedL_zero_line χ goldbach_grh (by rw [hzr]; linarith) hz
    rw [hzr] at h
    linarith
  have ho (t : ℝ) : z t - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh := congrArg Complex.re h
    rw [hzr, Complex.one_re] at hh
    linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hF : AnalyticAt ℂ (Goldbach.regularizedL χ) (z t) :=
    Goldbach.analytic_regularizedL χ (z t) (Set.mem_univ _)
  have hLog : AnalyticAt ℂ (logDeriv (Goldbach.regularizedL χ)) (z t) := by
    simpa only [logDeriv, Pi.div_apply] using hF.deriv.div hF (hnz t)
  have hDen : AnalyticAt ℂ (fun w : ℂ => w - 1) (z t) := analyticAt_id.sub analyticAt_const
  have hFlag : AnalyticAt ℂ (fun _ : ℂ => Goldbach.principalFlag χ) (z t) := analyticAt_const
  have hPole : AnalyticAt ℂ (fun w : ℂ => Goldbach.principalFlag χ / (w - 1)) (z t) :=
    hFlag.div hDen (ho t)
  have hContour : AnalyticAt ℂ (Goldbach.contourLog χ) (z t) := hLog.neg.add hPole
  exact hContour.continuousAt.comp (hcz.continuousAt : ContinuousAt z t)

private theorem diffKernel_continuous_on_line {r ε₀ σ : ℝ} (hr : 0 < r) (hε : 0 < ε₀) (hσ : 0 < σ) :
    Continuous (fun t : ℝ => diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne0 (t : ℝ) : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne1 (t : ℝ) : (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hcpow (b : ℝ) (hb : 0 < b) (g : ℝ → ℂ) (hg : Continuous g) :
      Continuous (fun t => (b : ℂ) ^ g t) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')]
    exact Complex.continuous_exp.comp (continuous_const.mul hg)
  unfold diffKernel smoothFactor
  refine (((hcpow r hr _ hline).sub continuous_const).div hline hne0).mul ?_
  refine (((hcpow (1 + ε₀) (by linarith) _ (hline.add continuous_const)).sub continuous_const).div
    (continuous_const.mul (hline.add continuous_const)) fun t =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (hne1 t))

private theorem integrable_contour_diffKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {r ε₀ σ : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 3 / 4) :
    Integrable (fun t : ℝ =>
      Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨A, hA, hCL⟩ := contourLog_vertical_bound
  have hcont : Continuous (fun t : ℝ =>
      Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    (contourLog_continuous_on_line χ hσlo (by linarith)).mul
      (diffKernel_continuous_on_line (by linarith) hε (by linarith))
  have hσd : 0 < σ - 1 / 2 := sub_pos.mpr hσlo
  have hD : 0 < 1 + (σ - 1 / 2)⁻¹ := by positivity
  let M : ℝ := A * (1 + (σ - 1 / 2)⁻¹) * (45 / ε₀ + 4) * (Real.log (2 * (q : ℝ)) + 2 + 4)
  have hM : 0 ≤ M := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlogq : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
    dsimp [M]
    positivity
  have hW : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
  refine (hW.const_mul (16 * M)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog_bd : Real.log (2 * (q : ℝ) * (2 + |t|)) ≤
      (Real.log (2 * (q : ℝ)) + 2 + 4) * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h1 : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    have h2 : Real.log (2 + |t|) ≤ Real.log (2 * (1 + |t|)) :=
      Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
    have h3 : Real.log (1 + |t|) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      have hh := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 + |t|)
        (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogq : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.log_mul (by positivity) (by positivity)]
    have hmul : Real.log (2 * (1 + |t|)) = Real.log 2 + Real.log (1 + |t|) :=
      Real.log_mul (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hlogq]
  have hcl := hCL q χ σ t hσlo hσhi
  have hdk : ‖diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      16 * (45 / ε₀ + 4) * (1 + |t|) ^ (-(2 : ℝ)) := by
    have hu : (0 : ℝ) < 1 + |t| := by positivity
    by_cases ht1 : |t| ≤ 1
    · have hsmall := norm_diffKernel_small hr1 hε hε1 (s := (σ : ℂ) + (t : ℂ) * Complex.I)
        (by simp; linarith) (by simp; linarith)
      have hpow : (1 / 4 : ℝ) ≤ (1 + |t|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hle : (1 + |t|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg t]
        have hinv : (4 : ℝ)⁻¹ ≤ ((1 + |t|) ^ 2)⁻¹ := inv_anti₀ (by positivity) hle
        linarith
      have h45 : 0 ≤ 45 / ε₀ := by positivity
      nlinarith
    · have htgt : 1 < |t| := lt_of_not_ge ht1
      have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      have htne : ((σ : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by
        rw [him]; intro h; rw [h, abs_zero] at htgt; linarith
      have htail := norm_diffKernel_tail hr1 hr2 hε hε1 (s := (σ : ℂ) + (t : ℂ) * Complex.I)
        (by simp; linarith) (by simp; linarith) htne
      rw [him] at htail
      have hsq : (1 + |t|) ^ 2 ≤ 4 * |t| ^ 2 := by nlinarith
      have hpow : 1 / |t| ^ 2 ≤ 4 * (1 + |t|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [one_div, show 4 * ((1 + |t|) ^ 2)⁻¹ = 4 / (1 + |t|) ^ 2 by ring]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc
        ‖diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (45 / ε₀) * (1 / |t| ^ 2) := by
          refine htail.trans_eq ?_; ring
        _ ≤ (45 / ε₀) * (4 * (1 + |t|) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 16 * (45 / ε₀ + 4) * (1 + |t|) ^ (-(2 : ℝ)) := by
          have hp0 : 0 ≤ (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_nonneg hu.le _
          have h45 : 0 ≤ 45 / ε₀ := by positivity
          nlinarith
  have hu : (0 : ℝ) < 1 + |t| := by positivity
  have hlog_nonneg : 0 ≤ (Real.log (2 * (q : ℝ)) + 2 + 4) * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hlogq : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  rw [norm_mul]
  calc
    ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (A * ((Real.log (2 * (q : ℝ)) + 2 + 4) * (1 + |t|) ^ (1 / 2 : ℝ)) * (1 + (σ - 1 / 2)⁻¹)) *
        (16 * (45 / ε₀ + 4) * (1 + |t|) ^ (-(2 : ℝ))) := by
      refine mul_le_mul ?_ hdk (norm_nonneg _) (mul_nonneg (mul_nonneg hA.le hlog_nonneg) hD.le)
      exact hcl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_bd hA.le) hD.le)
    _ = (16 * M) * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-(2 : ℝ))) := by dsimp [M]; ring
    _ = (16 * M) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hu]
      norm_num

private theorem horizontal_diff_tendsto_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {r ε₀ σ y sSign : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 3 / 4) (hy : 0 < y) (hsSign : |sSign| = 1) :
    Tendsto (fun T : ℕ => ∫ x : ℝ in σ..(2 : ℝ),
      Goldbach.contourLog χ ((x : ℂ) + ((sSign * ((T : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
        (((y : ℂ) ^ ((x : ℂ) + ((sSign * ((T : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) *
          diffKernel r ε₀ ((x : ℂ) + ((sSign * ((T : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  obtain ⟨Ah, hAh, hHbd⟩ := contourLog_horizontal_bound
  have hσd : 0 < σ - 1 / 2 := sub_pos.mpr hσlo
  have hD : 0 < 1 + (σ - 1 / 2)⁻¹ := by positivity
  let D0 : ℝ := (2 - σ) * (Ah * (1 + (σ - 1 / 2)⁻¹)) * (max 1 y ^ 2) * (45 / ε₀)
  have hLim : Tendsto (fun T : ℕ =>
      D0 * (Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) / ((T : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hLog1 : Tendsto (fun T : ℕ =>
        Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) / ((T : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hInv : Tendsto (fun T : ℕ => (Real.log (2 * (q : ℝ)) + 2 + 2) / ((T : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun T => by
        have : 0 ≤ Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) :=
          Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
        positivity) (fun T => ?_) hInv
      have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
      have h2T : 2 + ((T : ℝ) + 1) ≤ 3 * ((T : ℝ) + 1) := by linarith
      have hlog : Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) ≤
          Real.log (2 * (q : ℝ)) + 2 + ((T : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity)]
        have h3 : Real.log (2 + ((T : ℝ) + 1)) ≤ Real.log (3 * ((T : ℝ) + 1)) :=
          Real.log_le_log (by positivity) h2T
        rw [Real.log_mul (by norm_num) (by positivity)] at h3
        have hl3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlt : Real.log ((T : ℝ) + 1) ≤ (T : ℝ) + 1 := Real.log_le_self (by positivity)
        linarith
      have hlogq : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hT1 hlogq]
    simpa only [mul_zero] using hLog1.const_mul D0
  refine squeeze_zero_norm (fun T => ?_) hLim
  let u : ℝ := sSign * ((T : ℝ) + 1)
  have hu_abs : |u| = (T : ℝ) + 1 := by
    dsimp only [u]
    rw [abs_mul, hsSign, one_mul, abs_of_pos (by positivity)]
  have hu1 : 1 ≤ |u| := by rw [hu_abs]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hbd (x : ℝ) (hx : x ∈ Set.uIoc σ (2 : ℝ)) :
      ‖Goldbach.contourLog χ ((x : ℂ) + (u : ℂ) * Complex.I) *
        (((y : ℂ) ^ ((x : ℂ) + (u : ℂ) * Complex.I)) *
          diffKernel r ε₀ ((x : ℂ) + (u : ℂ) * Complex.I))‖ ≤
        (Ah * (1 + (σ - 1 / 2)⁻¹)) * (max 1 y ^ 2) * (45 / ε₀) *
          (Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) / ((T : ℝ) + 1) ^ 2) := by
    rw [Set.uIoc_of_le (by linarith)] at hx
    let z : ℂ := (x : ℂ) + (u : ℂ) * Complex.I
    have hzre : z.re = x := by simp [z]
    have hzim : z.im = u := by simp [z]
    have hcl := hHbd q χ σ x u hσlo hx.1.le hx.2 hu1
    rw [hu_abs] at hcl
    have hune : z.im ≠ 0 := by rw [hzim]; intro h; rw [h, abs_zero] at hu1; linarith
    have hdk := norm_diffKernel_tail hr1 hr2 hε hε1 (s := z)
      (by rw [hzre]; linarith [hx.1]) (by rw [hzre]; exact hx.2) hune
    rw [hzim, hu_abs] at hdk
    have hypow : ‖(y : ℂ) ^ z‖ ≤ max 1 y ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hzre]
      calc
        y ^ x ≤ (max 1 y) ^ x :=
          Real.rpow_le_rpow hy.le (le_max_right 1 y) (by linarith [hx.1])
        _ ≤ (max 1 y) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 y) hx.2
        _ = max 1 y ^ 2 := by norm_num
    have hlog_nonneg : 0 ≤ Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
    have hcl_nonneg : 0 ≤ Ah * Real.log (2 * (q : ℝ) * (2 + ((T : ℝ) + 1))) * (1 + (σ - 1 / 2)⁻¹) :=
      mul_nonneg (mul_nonneg hAh.le hlog_nonneg) hD.le
    change ‖Goldbach.contourLog χ z * ((y : ℂ) ^ z * diffKernel r ε₀ z)‖ ≤ _
    rw [norm_mul, norm_mul, ← mul_assoc]
    have h1 := mul_le_mul (mul_le_mul hcl hypow (norm_nonneg _) hcl_nonneg) hdk
      (norm_nonneg _) (mul_nonneg hcl_nonneg (sq_nonneg _))
    refine h1.trans_eq ?_
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    field_simp [hε.ne', hTpos.ne']
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 - σ)] at hi
  exact hi.trans_eq (by dsimp [D0]; ring)

private noncomputable def smoothedMultDiff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r ε₀ y : ℝ) : ℂ :=
  (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
      GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k) -
    (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
      GoldbachSmoothing.cutoff y (ε₀ * y) k) -
    Goldbach.principalFlag χ * (((r - 1) * (1 + ε₀ / 2) * y : ℝ) : ℂ)

private theorem smoothedMultDiff_eq_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {r ε₀ σ y : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 3 / 4) (hy : 0 < y) :
    smoothedMultDiff χ r ε₀ y =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
            diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hr : 0 < r := by linarith
  have hry : 0 < r * y := mul_pos hr hy
  have hεy : 0 < ε₀ * y := mul_pos hε hy
  have hεry : 0 < ε₀ * (r * y) := mul_pos hε hry
  let K (s : ℂ) : ℂ :=
    GoldbachSmoothing.kernel (r * y) (ε₀ * (r * y)) s - GoldbachSmoothing.kernel y (ε₀ * y) s
  have hKeq (s : ℂ) : K s = (y : ℂ) ^ s * diffKernel r ε₀ s := kernel_diff_eq hr hy hε s
  have hK1 : K 1 = (((r - 1) * (1 + ε₀ / 2) * y : ℝ) : ℂ) := by
    dsimp only [K]
    rw [GoldbachSmoothing.kernel_at_one hεry, GoldbachSmoothing.kernel_at_one hεy]
    push_cast
    ring
  let G (z : ℂ) : ℂ := Goldbach.contourLog χ z * K z
  let rightF (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
      K (2 + (t : ℂ) * Complex.I)
  let leftF (t : ℝ) : ℂ := G ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hRightEq (t : ℝ) : G (2 + (t : ℂ) * Complex.I) = rightF t := by
    let s : ℂ := 2 + (t : ℂ) * Complex.I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs; have := congrArg Complex.re hs; rw [hsr, Complex.one_re] at this; norm_num at this
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv (Goldbach.regularizedL χ) s + Goldbach.principalFlag χ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable rightF := by
    have h1 := GoldbachSmoothing.integrable_twist_vertical χ hry hεry
    have h2 := GoldbachSmoothing.integrable_twist_vertical χ hy hεy
    refine (h1.sub h2).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.sub_apply, rightF, K]
    ring
  have hLint : Integrable leftF := by
    let leftF' (t : ℝ) : ℂ :=
      Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I))
    have hbase := integrable_contour_diffKernel χ hr1 hr2 hε hε1 hσlo hσhi
    have hpow_bd (t : ℝ) : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    have hcy : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
      fun_prop
    have hcL' : Continuous leftF' :=
      (contourLog_continuous_on_line χ hσlo (by linarith)).mul
        (hcy.mul (diffKernel_continuous_on_line hr hε (by linarith)))
    have hLint' : Integrable leftF' := by
      refine (hbase.norm.const_mul (y ^ σ)).mono' hcL'.aestronglyMeasurable ?_
      filter_upwards with t
      dsimp only [leftF']
      rw [norm_mul, norm_mul, hpow_bd, norm_mul]
      exact le_of_eq (by ring)
    refine hLint'.congr (Eventually.of_forall fun t => ?_)
    dsimp only [leftF', leftF, G]
    rw [hKeq]
  let lo (T : ℕ) : ℝ := -((T : ℝ) + 1)
  let up (T : ℕ) : ℝ := (T : ℝ) + 1
  have hBot : Tendsto (fun T : ℕ => ∫ x : ℝ in σ..(2 : ℝ),
      G ((x : ℂ) + (lo T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := horizontal_diff_tendsto_zero χ hr1 hr2 hε hε1 hσlo hσhi hy (sSign := -1) (by norm_num)
    refine h.congr fun T => ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [G, lo]
    rw [hKeq]
    have hz : ((x : ℂ) + (((-((T : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) =
        ((x : ℂ) + (((-1 * ((T : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) := by
      push_cast; ring
    rw [hz]
  have hTop : Tendsto (fun T : ℕ => ∫ x : ℝ in σ..(2 : ℝ),
      G ((x : ℂ) + (up T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := horizontal_diff_tendsto_zero χ hr1 hr2 hε hε1 hσlo hσhi hy (sSign := 1) (by norm_num)
    refine h.congr fun T => ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [G, up]
    rw [hKeq]
    have hz : ((x : ℂ) + ((((T : ℝ) + 1 : ℝ) : ℂ)) * Complex.I) =
        ((x : ℂ) + (((1 * ((T : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) := by
      push_cast; ring
    rw [hz]
  have hLoLim : Tendsto lo atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hUpLim : Tendsto up atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hRect (T : ℕ) :
      (∫ t : ℝ in lo T..up T, rightF t) =
        (∫ t : ℝ in lo T..up T, leftF t) +
          (2 * Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1) +
          Complex.I * ((∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (lo T : ℂ) * Complex.I)) -
            (∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (up T : ℂ) * Complex.I))) := by
    have hFana : AnalyticOnNhd ℂ (Goldbach.regularizedL χ)
        (Set.Icc σ 2 ×ℂ Set.Icc (lo T) (up T)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKana : AnalyticOnNhd ℂ K (Set.Icc σ 2 ×ℂ Set.Icc (lo T) (up T)) := by
      have ha1 := GoldbachSmoothing.kernel_analytic hry hεry
      have ha2 := GoldbachSmoothing.kernel_analytic hy hεy
      intro z hz
      have hz0 : 0 < z.re := by linarith [hz.1.1]
      exact (ha1 z hz0).sub (ha2 z hz0)
    have hNoZeros : ∀ z ∈ Set.Icc σ 2 ×ℂ Set.Icc (lo T) (up T),
        Goldbach.regularizedL χ z = 0 ↔ z ∈ (∅ : Finset ℂ) := by
      intro z hz
      simp only [Finset.notMem_empty, iff_false]
      intro hzero
      have hre := Goldbach.regularizedL_zero_line χ goldbach_grh (by linarith [hz.1.1]) hzero
      linarith [hz.1.1]
    have hrc := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
      (Goldbach.regularizedL χ) K ∅ (Goldbach.principalFlag χ)
      (by linarith) (by norm_num) (by dsimp [lo]; linarith [Nat.cast_nonneg (α := ℝ) T])
      (by dsimp [up]; positivity)
      hFana hKana hNoZeros (by simp) (by simp) (Goldbach.regularizedL_ne_zero_at_one χ)
    simp only [Finset.sum_empty, sub_zero] at hrc
    have hrv := Goldbach.right_vertical_integral_of_rect hrc
    have hR : (∫ t : ℝ in lo T..up T,
        (-logDeriv (Goldbach.regularizedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I) +
          Goldbach.principalFlag χ / ((2 : ℂ) + (t : ℂ) * Complex.I - 1)) *
        K ((2 : ℂ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ in lo T..up T, rightF t :=
      intervalIntegral.integral_congr fun t _ => hRightEq t
    simpa only [Complex.ofReal_ofNat, hR, leftF, G, Goldbach.contourLog] using hrv
  have hEqFull : (∫ t : ℝ, rightF t) =
      (∫ t : ℝ, leftF t) + (2 * Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1) := by
    have hLimL := intervalIntegral_tendsto_integral hRint hLoLim hUpLim
    have hLimR : Tendsto (fun T : ℕ =>
        (∫ t : ℝ in lo T..up T, leftF t) +
          (2 * Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1) +
          Complex.I * ((∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (lo T : ℂ) * Complex.I)) -
            (∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (up T : ℂ) * Complex.I))))
        atTop (𝓝 ((∫ t : ℝ, leftF t) + (2 * Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1))) := by
      have hL1 := intervalIntegral_tendsto_integral hLint hLoLim hUpLim
      have hErr : Tendsto (fun T : ℕ =>
          Complex.I * ((∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (lo T : ℂ) * Complex.I)) -
            (∫ x : ℝ in σ..(2 : ℝ), G ((x : ℂ) + (up T : ℂ) * Complex.I)))) atTop (𝓝 0) := by
        simpa only [sub_zero, mul_zero] using (tendsto_const_nhds.mul (hBot.sub hTop))
      simpa only [add_zero] using (hL1.add tendsto_const_nhds).add hErr
    exact tendsto_nhds_unique hLimL (hLimR.congr fun T => (hRect T).symm)
  have hSub : (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
      GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k) -
      (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff y (ε₀ * y) k) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, rightF t := by
    rw [GoldbachSmoothing.smoothed_twist_eq_vertical χ hry hεry,
      GoldbachSmoothing.smoothed_twist_eq_vertical χ hy hεy, ← smul_sub,
      ← integral_sub (GoldbachSmoothing.integrable_twist_vertical χ hry hεry)
        (GoldbachSmoothing.integrable_twist_vertical χ hy hεy)]
    exact congrArg ((1 / (2 * Real.pi) : ℝ) • ·) (integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only [Pi.sub_apply, rightF, K]
      ring))
  unfold smoothedMultDiff
  rw [hSub, hEqFull, smul_add, Complex.real_smul, Complex.real_smul, hK1]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcancel : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((2 * Real.pi : ℂ) * (Goldbach.principalFlag χ * (((r - 1) * (1 + ε₀ / 2) * y : ℝ) : ℂ))) =
      Goldbach.principalFlag χ * (((r - 1) * (1 + ε₀ / 2) * y : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi]
  rw [hcancel, add_sub_cancel_right, ← Complex.real_smul]
  exact congrArg ((1 / (2 * Real.pi) : ℝ) • ·) (integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only [leftF, G]
    rw [hKeq]))

private theorem log_tail_l2_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (r ε₀ σ : ℝ), 64 ≤ n → q ≤ n → 1 < r → r ≤ 2 →
      1 / (32 * (n : ℝ)) ≤ r - 1 → 0 < ε₀ → ε₀ ≤ 1 →
      σ = 1 / 2 + 1 / Real.log (n : ℝ) →
      Integrable (fun t : ℝ => ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ∧
      (∫ t : ℝ, ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * (r - 1) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨A, hA, hCL⟩ := contourLog_vertical_bound
  refine ⟨60000 * A ^ 2, by positivity, ?_⟩
  intro q n _ χ r ε₀ σ hn hqn hr1 hr2 hdelta hε hε1 hσeq
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  have hLpos : 0 < Real.log (n : ℝ) := by linarith
  have hσlo : 1 / 2 < σ := by rw [hσeq]; linarith [one_div_pos.mpr hLpos]
  have hσhi : σ ≤ 3 / 4 := by
    rw [hσeq]
    have : 1 / Real.log (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
    linarith
  have hinv : 1 + (σ - 1 / 2)⁻¹ ≤ 2 * Real.log (n : ℝ) := by
    rw [hσeq, add_sub_cancel_left, one_div, inv_inv]
    linarith
  let δ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr1
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  let T := 1 / δ
  have hT1 : 1 ≤ T := (one_le_div hδ).2 hδ1
  have hTpos : 0 < T := by linarith
  have hTle : T ≤ 32 * (n : ℝ) := by
    dsimp [T, δ]
    have h := (one_div_le_one_div (by positivity : (0 : ℝ) < r - 1)
      (by positivity : (0 : ℝ) < 1 / (32 * (n : ℝ)))).2 hdelta
    simpa only [one_div_one_div] using h
  let g (t : ℝ) : ℂ :=
    Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hgcont : Continuous (fun t => ‖g t‖ ^ 2) :=
    (((contourLog_continuous_on_line χ hσlo (by linarith)).mul
      (diffKernel_continuous_on_line (by linarith) hε (by linarith))).norm).pow 2
  let M : ℝ := 2 * A * Real.log (n : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcl_t (t : ℝ) :
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    have h1 := hCL q χ σ t hσlo hσhi
    have hL0 : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) :=
      zero_le_one.trans (Goldbach.logHeight_ge_one q t)
    calc
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          A * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + (σ - 1 / 2)⁻¹) := h1
      _ ≤ A * Real.log (2 * (q : ℝ) * (2 + |t|)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg hA.le hL0)
      _ = M * Real.log (2 * (q : ℝ) * (2 + |t|)) := by dsimp [M]; ring
  have hLogMid (t : ℝ) (ht : |t| ≤ T) :
      Real.log (2 * (q : ℝ) * (2 + |t|)) ≤ 4 * Real.log (n : ℝ) := by
    have harg : 2 * (q : ℝ) * (2 + |t|) ≤ (n : ℝ) ^ (4 : ℕ) := by
      have h1 : 2 + |t| ≤ 34 * (n : ℝ) := by linarith
      have h2 : 2 * (q : ℝ) * (2 + |t|) ≤ 68 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) - 64)]
    have h := Real.log_le_log (by positivity) harg
    rwa [Real.log_pow] at h
  have hMidBound (t : ℝ) (ht : |t| ≤ T) :
      ‖g t‖ ^ 2 ≤ 256 * M ^ 2 * δ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * M * Real.log (n : ℝ) :=
      (hcl_t t).trans (by linarith [mul_le_mul_of_nonneg_left (hLogMid t ht) hM])
    have h2 : ‖diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * δ :=
      norm_diffKernel_small hr1.le hε hε1 (by simp; linarith) (by simp; linarith)
    have hprod : ‖g t‖ ≤ 16 * M * δ * Real.log (n : ℝ) := by
      dsimp only [g]
      rw [norm_mul]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) hprod 2).trans_eq (by ring)
  have hTailBound (t : ℝ) (ht : T ≤ |t|) :
      ‖g t‖ ^ 2 ≤ 144 * M ^ 2 *
        (32 * (Real.log (n : ℝ)) ^ 2 * |t| ^ (-(2 : ℝ)) +
          32 * T ^ (-(1 / 2 : ℝ)) * |t| ^ (-(3 / 2 : ℝ))) := by
    have htpos : 0 < |t| := hTpos.trans_le ht
    have harg : 2 * (q : ℝ) * (2 + |t|) ≤ (n : ℝ) ^ (4 : ℕ) * (|t| / T) := by
      have h1 : 2 + |t| ≤ 3 * |t| := by linarith
      have h2 : 2 * (q : ℝ) * (2 + |t|) ≤ 6 * (n : ℝ) * |t| := by nlinarith
      have h3 : 6 * (n : ℝ) * T ≤ (n : ℝ) ^ (4 : ℕ) := by
        have : 6 * (n : ℝ) * T ≤ 192 * (n : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((n : ℝ) - 64)]
      have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg htpos.le hTpos.le)
      have h5 : 6 * (n : ℝ) * T * (|t| / T) = 6 * (n : ℝ) * |t| := by field_simp [hTpos.ne']
      linarith
    have hlog : Real.log (2 * (q : ℝ) * (2 + |t|)) ≤
        4 * Real.log (n : ℝ) + 4 * (|t| / T) ^ (1 / 4 : ℝ) := by
      have hl1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (pow_ne_zero 4 (by linarith)) (by positivity), Real.log_pow] at hl1
      have hl2 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ |t| / T)
        (by norm_num : (0 : ℝ) < 1 / 4)
      push_cast at hl1
      linarith
    have hlogSq : Real.log (2 * (q : ℝ) * (2 + |t|)) ^ 2 ≤
        32 * (Real.log (n : ℝ)) ^ 2 + 32 * (|t| / T) ^ (1 / 2 : ℝ) := by
      have hL0 : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) :=
        zero_le_one.trans (Goldbach.logHeight_ge_one q t)
      have hsq := pow_le_pow_left₀ hL0 hlog 2
      have hrp : ((|t| / T) ^ (1 / 4 : ℝ)) ^ 2 = (|t| / T) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      nlinarith [sq_nonneg (4 * Real.log (n : ℝ) - 4 * (|t| / T) ^ (1 / 4 : ℝ)), hrp]
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have htne : ((σ : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by
      rw [him]; intro h; rw [h, abs_zero] at htpos; exact lt_irrefl _ htpos
    have hdk := norm_diffKernel_med hr1.le hr2 hε hε1 (s := (σ : ℂ) + (t : ℂ) * Complex.I)
      (by simp; linarith) (by simp; linarith) htne
    rw [him] at hdk
    have hgsq : ‖g t‖ ^ 2 ≤ M ^ 2 * Real.log (2 * (q : ℝ) * (2 + |t|)) ^ 2 * (144 / |t| ^ 2) := by
      dsimp only [g]
      rw [norm_mul, mul_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcl_t t) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hdk 2
      rw [mul_pow] at h1
      rw [div_pow] at h2
      calc
        ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            ‖diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          (M ^ 2 * Real.log (2 * (q : ℝ) * (2 + |t|)) ^ 2) * (12 ^ 2 / |t| ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = _ := by norm_num
    have hpow2 : (1 : ℝ) / |t| ^ 2 = |t| ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg htpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have hpow32 : (|t| / T) ^ (1 / 2 : ℝ) / |t| ^ 2 = T ^ (-(1 / 2 : ℝ)) * |t| ^ (-(3 / 2 : ℝ)) := by
      have hinv2 : (|t| ^ (2 : ℕ))⁻¹ = |t| ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg htpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [Real.div_rpow htpos.le hTpos.le, div_div, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hTpos.le, hinv2]
      rw [show |t| ^ (1 / 2 : ℝ) * (T ^ (-(1 / 2 : ℝ)) * |t| ^ (-(2 : ℝ))) =
        T ^ (-(1 / 2 : ℝ)) * (|t| ^ (1 / 2 : ℝ) * |t| ^ (-(2 : ℝ))) by ring,
        ← Real.rpow_add htpos]
      norm_num
    calc
      ‖g t‖ ^ 2 ≤ M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 + 32 * (|t| / T) ^ (1 / 2 : ℝ)) * (144 / |t| ^ 2) :=
        hgsq.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogSq (sq_nonneg M)) (by positivity))
      _ = 144 * M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 * (1 / |t| ^ 2) +
            32 * ((|t| / T) ^ (1 / 2 : ℝ) / |t| ^ 2)) := by ring
      _ = _ := by rw [hpow2, hpow32]; ring
  let envR (t : ℝ) : ℝ :=
    144 * M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 * t ^ (-(2 : ℝ)) +
      32 * T ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)))
  have hIntRight : IntegrableOn envR (Set.Ioi T) :=
    (((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hTpos).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hTpos).const_mul _)).const_mul _
  have hRightG : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Ioi T) := by
    refine hIntRight.mono' hgcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hTpos.trans ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hTailBound t (by rw [abs_of_pos ht0]; exact ht.le)
    rwa [abs_of_pos ht0] at h1
  have hLeftG : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Iio (-T)) := by
    have hcomp : IntegrableOn (fun t => envR (-t)) (Set.Iio (-T)) := by
      have heq : (fun t : ℝ => envR (-t)) = envR ∘ Neg.neg := rfl
      rw [heq]
      have hpre : Set.Iio (-T) = Neg.neg ⁻¹' Set.Ioi T := by ext t; simp
      rw [hpre]
      exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hIntRight
    refine hcomp.mono' hgcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have ht0 : t < 0 := lt_trans ht (neg_lt_zero.mpr hTpos)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hTailBound t (by rw [abs_of_neg ht0]; linarith [Set.mem_Iio.mp ht])
    rwa [abs_of_neg ht0] at h1
  have hMidG : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Icc (-T) T) := hgcont.integrableOn_Icc
  have hFullInt : Integrable (fun t => ‖g t‖ ^ 2) := by
    have h1 : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Iic T) := by
      have hu : Set.Iic T = Set.Iio (-T) ∪ Set.Icc (-T) T := by
        ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
        constructor
        · intro h; by_cases hlt : t < -T
          · exact Or.inl hlt
          · exact Or.inr ⟨le_of_not_gt hlt, h⟩
        · rintro (h | ⟨_, h⟩) <;> linarith
      rw [hu]
      exact hLeftG.union hMidG
    have h2 : (Set.univ : Set ℝ) = Set.Iic T ∪ Set.Ioi T := by ext t; simp
    rw [← integrableOn_univ, h2]
    exact h1.union hRightG
  have hEvalRight : (∫ t in Set.Ioi T, envR t) =
      144 * M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 + 64) * δ := by
    have hInt1 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hTpos).const_mul
      (32 * (Real.log (n : ℝ)) ^ 2)
    have hInt2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hTpos).const_mul
      (32 * T ^ (-(1 / 2 : ℝ)))
    dsimp only [envR]
    rw [integral_const_mul, integral_add hInt1 hInt2, integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hTpos,
      integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hTpos]
    have h1' : -T ^ (-(2 : ℝ) + 1) / (-(2 : ℝ) + 1) = δ := by
      norm_num [Real.rpow_neg_one, T]
    have h2' : T ^ (-(1 / 2 : ℝ)) * (-T ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1)) = 2 * δ := by
      have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, show -T ^ (-(1 / 2 : ℝ)) / -(1 / 2 : ℝ) = 2 * T ^ (-(1 / 2 : ℝ)) by ring]
      rw [show T ^ (-(1 / 2 : ℝ)) * (2 * T ^ (-(1 / 2 : ℝ))) =
        2 * (T ^ (-(1 / 2 : ℝ)) * T ^ (-(1 / 2 : ℝ))) by ring, ← Real.rpow_add hTpos]
      norm_num [Real.rpow_neg_one, T]
    rw [h1', show 32 * T ^ (-(1 / 2 : ℝ)) * (-T ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1)) =
      32 * (T ^ (-(1 / 2 : ℝ)) * (-T ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1))) by ring, h2']
    ring
  have hRightBound : (∫ t in Set.Ioi T, ‖g t‖ ^ 2) ≤
      144 * M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 + 64) * δ := by
    calc
      (∫ t in Set.Ioi T, ‖g t‖ ^ 2) ≤ ∫ t in Set.Ioi T, envR t := by
        refine setIntegral_mono_on hRightG hIntRight measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := hTpos.trans ht
        have h1 := hTailBound t (by rw [abs_of_pos ht0]; exact ht.le)
        rwa [abs_of_pos ht0] at h1
      _ = _ := hEvalRight
  have hLeftBound : (∫ t in Set.Iio (-T), ‖g t‖ ^ 2) ≤
      144 * M ^ 2 * (32 * (Real.log (n : ℝ)) ^ 2 + 64) * δ := by
    have hcomp : IntegrableOn (fun t => envR (-t)) (Set.Iio (-T)) := by
      have heq : (fun t : ℝ => envR (-t)) = envR ∘ Neg.neg := rfl
      rw [heq]
      have hpre : Set.Iio (-T) = Neg.neg ⁻¹' Set.Ioi T := by ext t; simp
      rw [hpre]
      exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hIntRight
    have hEqNeg : (∫ t in Set.Iio (-T), envR (-t)) = ∫ t in Set.Ioi T, envR t := by
      have hpre : Set.Iio (-T) = Neg.neg ⁻¹' Set.Ioi T := by ext t; simp
      rw [hpre]
      exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding envR (Set.Ioi T)
    calc
      (∫ t in Set.Iio (-T), ‖g t‖ ^ 2) ≤ ∫ t in Set.Iio (-T), envR (-t) := by
        refine setIntegral_mono_on hLeftG hcomp measurableSet_Iio fun t ht => ?_
        have ht0 : t < 0 := lt_trans ht (neg_lt_zero.mpr hTpos)
        have h1 := hTailBound t (by rw [abs_of_neg ht0]; linarith [Set.mem_Iio.mp ht])
        rwa [abs_of_neg ht0] at h1
      _ = ∫ t in Set.Ioi T, envR t := hEqNeg
      _ = _ := hEvalRight
  have hMidIntBound : (∫ t in Set.Icc (-T) T, ‖g t‖ ^ 2) ≤
      512 * M ^ 2 * δ * (Real.log (n : ℝ)) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (hgcont.intervalIntegrable (-T) T) (intervalIntegrable_const (μ := volume))
      (fun t ht => hMidBound t (abs_le.mpr ht))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans_eq ?_
    have hTd : T * δ = 1 := by dsimp [T]; field_simp [hδ.ne']
    calc
      (T - -T) * (256 * M ^ 2 * δ ^ 2 * (Real.log (n : ℝ)) ^ 2) =
          512 * M ^ 2 * (T * δ) * δ * (Real.log (n : ℝ)) ^ 2 := by ring
      _ = 512 * M ^ 2 * δ * (Real.log (n : ℝ)) ^ 2 := by rw [hTd]; ring
  have hSplitFull : (∫ t : ℝ, ‖g t‖ ^ 2) =
      (∫ t in Set.Iio (-T), ‖g t‖ ^ 2) + (∫ t in Set.Icc (-T) T, ‖g t‖ ^ 2) +
        (∫ t in Set.Ioi T, ‖g t‖ ^ 2) := by
    have hu1 : Set.Iic T = Set.Iio (-T) ∪ Set.Icc (-T) T := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro h; by_cases hlt : t < -T
        · exact Or.inl hlt
        · exact Or.inr ⟨le_of_not_gt hlt, h⟩
      · rintro (h | ⟨_, h⟩) <;> linarith
    have hd1 : Disjoint (Set.Iio (-T)) (Set.Icc (-T) T) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_le.mpr h1 h2.1
    have hu2 : (Set.univ : Set ℝ) = Set.Iic T ∪ Set.Ioi T := by ext t; simp
    have hd2 : Disjoint (Set.Iic T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
    rw [← setIntegral_univ, hu2, setIntegral_union hd2 measurableSet_Ioi
      hFullInt.integrableOn hRightG, hu1, setIntegral_union hd1 measurableSet_Icc hLeftG hMidG]
  refine ⟨hFullInt, ?_⟩
  rw [hSplitFull]
  have hLogSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hMsq : M ^ 2 = 4 * A ^ 2 * (Real.log (n : ℝ)) ^ 2 := by dsimp [M]; ring
  have hSum : (∫ t in Set.Iio (-T), ‖g t‖ ^ 2) + (∫ t in Set.Icc (-T) T, ‖g t‖ ^ 2) +
      (∫ t in Set.Ioi T, ‖g t‖ ^ 2) ≤
      (2 * 144 * (32 * (Real.log (n : ℝ)) ^ 2 + 64) + 512 * (Real.log (n : ℝ)) ^ 2) * M ^ 2 * δ := by
    linarith
  calc
    _ ≤ (2 * 144 * (32 * (Real.log (n : ℝ)) ^ 2 + 64) + 512 * (Real.log (n : ℝ)) ^ 2) * M ^ 2 * δ := hSum
    _ ≤ (15000 * (Real.log (n : ℝ)) ^ 2) * M ^ 2 * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ.le
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
      nlinarith
    _ = 60000 * A ^ 2 * δ * (Real.log (n : ℝ)) ^ 4 := by rw [hMsq]; ring

private noncomputable def sharpMultDiff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r y : ℝ) : ℂ :=
  (∑ k ∈ (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
      GoldbachSmoothing.twistedCoefficient χ k) -
    Goldbach.principalFlag χ * (((r - 1) * y : ℝ) : ℂ)

private theorem norm_cutoff_sub_floor_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    ‖(∑' k, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k) -
      (∑ k ∈ Finset.range (⌊x⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k)‖ ≤
      (h + 2) * Real.log (x + h + 1) := by
  let B := ⌊x + h⌋₊
  have hXB : ⌊x⌋₊ ≤ B := Nat.floor_mono (by linarith)
  have hB : (B : ℝ) ≤ x + h := Nat.floor_le (by linarith)
  have hfin : (∑' k, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k) =
      ∑ k ∈ Finset.range (B + 1),
        GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k := by
    apply tsum_eq_sum
    intro k hk
    have hkB : B + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
    have hkBR : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkB
    have htop : x + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le (htop.le.trans hkBR), mul_zero]
  have hbelow : (∑ k ∈ Finset.range (⌊x⌋₊ + 1),
        GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k) =
      ∑ k ∈ Finset.range (⌊x⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkX : k ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkR : (k : ℝ) ≤ x := (show (k : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hkX).trans
      (Nat.floor_le (by linarith))
    rw [GoldbachSmoothing.cutoff_eq_one hh hkR, mul_one]
  have hcard : ((Finset.Ico (⌊x⌋₊ + 1) (B + 1)).card : ℝ) ≤ h + 2 := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1), hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ k ∈ Finset.Ico (⌊x⌋₊ + 1) (B + 1),
          ‖GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (⌊x⌋₊ + 1) (B + 1), Real.log (x + h + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkB : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        have hk0 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hkR : (k : ℝ) ≤ x + h := (show (k : ℝ) ≤ B by exact_mod_cast hkB).trans hB
        rw [norm_mul]
        have hc : ‖GoldbachSmoothing.cutoff x h k‖ ≤ 1 := GoldbachSmoothing.norm_cutoff_le_one x hh k
        have ht : ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ Real.log (x + h + 1) := by
          unfold GoldbachSmoothing.twistedCoefficient
          change ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc
            ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k ≤
                1 * ArithmeticFunction.vonMangoldt k :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
            _ ≤ Real.log (k : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log (x + h + 1) :=
              Real.log_le_log (by exact_mod_cast hk0) (by linarith)
        calc
          ‖GoldbachSmoothing.twistedCoefficient χ k‖ * ‖GoldbachSmoothing.cutoff x h k‖ ≤
              Real.log (x + h + 1) * 1 :=
            mul_le_mul ht hc (norm_nonneg _) (Real.log_nonneg (by linarith))
          _ = _ := mul_one _
    _ = ((Finset.Ico (⌊x⌋₊ + 1) (B + 1)).card : ℝ) * Real.log (x + h + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 2) * Real.log (x + h + 1) :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith))

private theorem sharp_sub_smoothed_le {q n : ℕ} (χ : DirichletCharacter ℂ q)
    {r y : ℝ} (hn : 64 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hy1 : 1 ≤ y) (hyn : y ≤ 4 * (n : ℝ)) :
    ‖sharpMultDiff χ r y - smoothedMultDiff χ r (1 / (n : ℝ)) y‖ ≤ 40 * Real.log (n : ℝ) := by
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  let ε₀ : ℝ := 1 / (n : ℝ)
  have hε : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hry1 : 1 ≤ r * y := one_le_mul_of_one_le_of_one_le hr1 hy1
  have hfilt : (∑ k ∈ (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
        GoldbachSmoothing.twistedCoefficient χ k) =
      (∑ k ∈ Finset.range (⌊r * y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
      (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) := by
    have hle : ⌊y⌋₊ ≤ ⌊r * y⌋₊ := Nat.floor_mono (by nlinarith)
    have hIco : (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)) =
        Finset.Ico (⌊y⌋₊ + 1) (⌊r * y⌋₊ + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hk, hky⟩
        refine ⟨?_, hk⟩
        have : ⌊y⌋₊ < k := (Nat.floor_lt (by linarith)).2 hky
        omega
      · rintro ⟨hk1, hk2⟩
        refine ⟨hk2, ?_⟩
        exact (Nat.floor_lt (by linarith)).1 (by omega)
    rw [hIco]
    have hs := Finset.sum_range_add_sum_Ico (fun k => GoldbachSmoothing.twistedCoefficient χ k)
      (Nat.add_le_add_right hle 1)
    exact eq_sub_of_add_eq' hs
  have hsplit : sharpMultDiff χ r y - smoothedMultDiff χ r ε₀ y =
      ((∑ k ∈ Finset.range (⌊r * y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
        (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
          GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k)) +
      ((∑' k, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff y (ε₀ * y) k) -
        (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k)) +
      Goldbach.principalFlag χ * (((r - 1) * (ε₀ / 2) * y : ℝ) : ℂ) := by
    unfold sharpMultDiff smoothedMultDiff
    rw [hfilt]
    push_cast
    ring
  have h1 := norm_cutoff_sub_floor_le χ (x := r * y) (h := ε₀ * (r * y)) hry1
    (mul_pos hε (by linarith))
  have h2 := norm_cutoff_sub_floor_le χ (x := y) (h := ε₀ * y) hy1
    (mul_pos hε (by linarith))
  have hεy_le : ε₀ * y ≤ 4 := by
    dsimp [ε₀]
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  have hεry_le : ε₀ * (r * y) ≤ 8 := by nlinarith
  have hlog_arg : r * y + ε₀ * (r * y) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hlog_y : y + ε₀ * y + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hL1 : Real.log (r * y + ε₀ * (r * y) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hlog_arg
    rwa [Real.log_pow] at h
  have hL2 : Real.log (y + ε₀ * y + 1) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hlog_y
    rwa [Real.log_pow] at h
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have h3 : ‖Goldbach.principalFlag χ * (((r - 1) * (ε₀ / 2) * y : ℝ) : ℂ)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hm : (r - 1) * (ε₀ / 2) * y ≤ 2 := by nlinarith
    exact (mul_le_mul hflag hm (by positivity) zero_le_one).trans_eq (one_mul _)
  have h1' :
      ‖(∑ k ∈ Finset.range (⌊r * y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
        (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
          GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k)‖ ≤
        (ε₀ * (r * y) + 2) * Real.log (r * y + ε₀ * (r * y) + 1) := by
    rw [norm_sub_rev]
    exact h1
  rw [hsplit]
  have htri1 := norm_add_le
    (((∑ k ∈ Finset.range (⌊r * y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
      (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k)) +
     ((∑' k, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff y (ε₀ * y) k) -
      (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k)))
    (Goldbach.principalFlag χ * (((r - 1) * (ε₀ / 2) * y : ℝ) : ℂ))
  have htri2 := norm_add_le
    ((∑ k ∈ Finset.range (⌊r * y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
      (∑' k, GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff (r * y) (ε₀ * (r * y)) k))
    ((∑' k, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff y (ε₀ * y) k) -
      (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k))
  have hb1 : (ε₀ * (r * y) + 2) * Real.log (r * y + ε₀ * (r * y) + 1) ≤ 20 * Real.log (n : ℝ) := by
    have hge1 : (1 : ℝ) ≤ r * y + ε₀ * (r * y) + 1 := by
      have : 0 ≤ ε₀ * (r * y) := by positivity
      linarith
    nlinarith [Real.log_nonneg hge1]
  have hb2 : (ε₀ * y + 2) * Real.log (y + ε₀ * y + 1) ≤ 12 * Real.log (n : ℝ) := by
    have hge1 : (1 : ℝ) ≤ y + ε₀ * y + 1 := by
      have : 0 ≤ ε₀ * y := by positivity
      linarith
    nlinarith [Real.log_nonneg hge1]
  linarith

private theorem mult_variance_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (r M : ℝ), 64 ≤ n → q ≤ n → 1 < r → r ≤ 2 →
      1 / (32 * (n : ℝ)) ≤ r - 1 → 1 ≤ M → M ≤ (n : ℝ) →
      (∫ y in M..(4 * M), ‖sharpMultDiff χ r y‖ ^ 2) ≤
        C * (M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4 + M * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C0, hC0, hL2⟩ := log_tail_l2_bound
  let C1 : ℝ := 32 * Real.exp 4 * (Real.exp ((Real.log 4) ^ 2) / (2 * Real.pi)) * C0
  refine ⟨max C1 10000, by positivity, ?_⟩
  intro q n _ χ r M hn hqn hr1 hr2 hdelta hM1 hMn
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hMpos : 0 < M := by linarith
  let ε₀ : ℝ := 1 / (n : ℝ)
  let σ : ℝ := 1 / 2 + 1 / Real.log (n : ℝ)
  have hε : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε1 : ε₀ ≤ 1 := by
    dsimp [ε₀]; exact (div_le_one (by linarith)).2 (by linarith)
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  have hLpos : 0 < Real.log (n : ℝ) := by linarith
  have hσlo : 1 / 2 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hLpos]
  have hσhi : σ ≤ 3 / 4 := by
    dsimp [σ]
    have : 1 / Real.log (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
    linarith
  let g (t : ℝ) : ℂ :=
    Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      diffKernel r ε₀ ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hg1 : Integrable g := integrable_contour_diffKernel χ hr1.le hr2 hε hε1 hσlo hσhi
  obtain ⟨hg2, hg2bd⟩ := hL2 q n χ r ε₀ σ hn hqn hr1 hr2 hdelta hε hε1 rfl
  let F (u : ℝ) : ℂ :=
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
  have hSmEq (u : ℝ) : smoothedMultDiff χ r ε₀ (Real.exp u) = (Real.exp (σ * u) : ℂ) * F u := by
    rw [smoothedMultDiff_eq_vertical χ hr1.le hr2 hε hε1 hσlo hσhi (Real.exp_pos u)]
    dsimp only [F, g]
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm ((Real.exp (σ * u) : ℂ)),
      mul_assoc, ← MeasureTheory.integral_const_mul ((Real.exp (σ * u) : ℂ))]
    refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
    dsimp only
    have hexp : ((Real.exp u : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (Real.exp (σ * u) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hFcont : Continuous F := by
    have hI : Continuous (fun u : ℝ => ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
      refine continuous_of_dominated (bound := fun t => ‖g t‖) ?_ ?_ hg1.norm ?_
      · intro u; exact hg1.aestronglyMeasurable.mul (by fun_prop)
      · intro u; filter_upwards with t
        rw [norm_mul, show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      · filter_upwards with t; fun_prop
    exact hI.const_smul (1 / (2 * Real.pi) : ℝ)
  have hOnPos : ContinuousOn (fun y : ℝ => ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun y : ℝ => ‖(Real.exp (σ * Real.log y) : ℂ) * F (Real.log y)‖ ^ 2)
        (Set.Ioi 0) := by
      have hl : ContinuousOn Real.log (Set.Ioi 0) := Real.continuousOn_log.mono fun x hx => ne_of_gt hx
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).comp_continuousOn hl
        |>.mul (hFcont.comp_continuousOn hl)).norm.pow 2
    refine h1.congr fun y hy => ?_
    have h := hSmEq (Real.log y)
    rw [Real.exp_log hy] at h
    rw [h]
  have hOnIcc : ContinuousOn (fun y : ℝ => ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) (Set.Icc M (4 * M)) :=
    hOnPos.mono fun y hy => lt_of_lt_of_le hMpos hy.1
  have hSmInt : IntervalIntegrable (fun y : ℝ => ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) volume M (4 * M) :=
    hOnIcc.intervalIntegrable_of_Icc (by linarith)
  let a : ℝ := Real.log M
  let b : ℝ := Real.log (4 * M)
  have hab : a ≤ b := Real.log_le_log hMpos (by linarith)
  have hbEq : b = a + Real.log 4 := by
    dsimp [a, b]
    rw [Real.log_mul (by norm_num) hMpos.ne']
    ring
  have hChVar : (∫ y in M..(4 * M), ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) =
      ∫ u in a..b, ‖smoothedMultDiff χ r ε₀ (Real.exp u)‖ ^ 2 * Real.exp u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
      (f := Real.exp) (f' := Real.exp) (g := fun y => ‖smoothedMultDiff χ r ε₀ y‖ ^ 2)
      (fun u _ => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn
      (hOnIcc.mono (by
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hab] at hu
        exact ⟨by rw [← Real.exp_log hMpos]; exact Real.exp_le_exp.mpr hu.1,
          by rw [← Real.exp_log (by linarith : 0 < 4 * M)]; exact Real.exp_le_exp.mpr hu.2⟩))
    rw [Real.exp_log hMpos, Real.exp_log (by linarith : 0 < 4 * M)] at hsub
    exact hsub.symm
  have hSmBound : (∫ y in M..(4 * M), ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) ≤
      (C1 / 2) * M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4 := by
    rw [hChVar]
    have hpt (u : ℝ) (hu : u ∈ Set.Icc a b) :
        ‖smoothedMultDiff χ r ε₀ (Real.exp u)‖ ^ 2 * Real.exp u ≤
          (16 * Real.exp 4 * M ^ 2) * ‖F u‖ ^ 2 := by
      rw [hSmEq u, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_eq : Real.exp (σ * u) ^ 2 * ‖F u‖ ^ 2 * Real.exp u =
          (Real.exp (2 * u) * Real.exp ((2 / Real.log (n : ℝ)) * u)) * ‖F u‖ ^ 2 := by
        have h1 : Real.exp (σ * u) ^ 2 * Real.exp u =
            Real.exp (2 * u) * Real.exp ((2 / Real.log (n : ℝ)) * u) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [σ]
          ring
        rw [mul_right_comm, h1]
      rw [hexp_eq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have heu : Real.exp u ≤ 4 * M := by
        rw [← Real.exp_log (by linarith : 0 < 4 * M)]
        exact Real.exp_le_exp.mpr hu.2
      have h2u : Real.exp (2 * u) ≤ 16 * M ^ 2 := by
        have : Real.exp (2 * u) = (Real.exp u) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_pos u).le heu 2).trans_eq (by ring)
      have hu2L : u ≤ 2 * Real.log (n : ℝ) := by
        have h4n : 4 * M ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
        have h1 := hu.2.trans (Real.log_le_log (by linarith : 0 < 4 * M) h4n)
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hrem : Real.exp ((2 / Real.log (n : ℝ)) * u) ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hu2L (by positivity : (0 : ℝ) ≤ 2 / Real.log (n : ℝ))
        have h2 : (2 / Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) = 4 := by
          field_simp [hLpos.ne']; norm_num
        linarith
      calc
        Real.exp (2 * u) * Real.exp ((2 / Real.log (n : ℝ)) * u) ≤
            (16 * M ^ 2) * Real.exp 4 :=
          mul_le_mul h2u hrem (Real.exp_pos _).le (by positivity)
        _ = 16 * Real.exp 4 * M ^ 2 := by ring
    have hLhsInt : IntervalIntegrable
        (fun u => ‖smoothedMultDiff χ r ε₀ (Real.exp u)‖ ^ 2 * Real.exp u) volume a b := by
      have hc : ContinuousOn (fun u => ‖smoothedMultDiff χ r ε₀ (Real.exp u)‖ ^ 2 * Real.exp u)
          (Set.Icc a b) := by
        refine (hOnPos.comp Real.continuous_exp.continuousOn
          (fun u _ => Real.exp_pos u)).mono (Set.subset_univ _) |>.mul Real.continuous_exp.continuousOn
      exact hc.intervalIntegrable_of_Icc hab
    have hRhsInt : IntervalIntegrable (fun u => (16 * Real.exp 4 * M ^ 2) * ‖F u‖ ^ 2) volume a b :=
      (continuous_const.mul (hFcont.norm.pow 2)).intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab hLhsInt hRhsInt hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpl := gaussian_plancherel_interval hg1 hg2 (u₀ := a) (L := Real.log 4)
      (Real.log_nonneg (by norm_num))
    rw [← hbEq] at hpl
    calc
      (∫ u in a..b, ‖smoothedMultDiff χ r ε₀ (Real.exp u)‖ ^ 2 * Real.exp u) ≤
          (16 * Real.exp 4 * M ^ 2) * ∫ u in a..b, ‖F u‖ ^ 2 := hmono
      _ ≤ (16 * Real.exp 4 * M ^ 2) *
            (Real.exp ((Real.log 4) ^ 2) / (2 * Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpl (by positivity)
      _ ≤ (16 * Real.exp 4 * M ^ 2) *
            (Real.exp ((Real.log 4) ^ 2) / (2 * Real.pi) *
              (C0 * (r - 1) * (Real.log (n : ℝ)) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2bd (by positivity)) (by positivity)
      _ = (C1 / 2) * M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4 := by dsimp [C1]; ring
  have hPtSharp (y : ℝ) (hy : y ∈ Set.Icc M (4 * M)) :
      ‖sharpMultDiff χ r y‖ ^ 2 ≤
        2 * ‖smoothedMultDiff χ r ε₀ y‖ ^ 2 + 2 * (40 * Real.log (n : ℝ)) ^ 2 := by
    have hdiff : ‖sharpMultDiff χ r y - smoothedMultDiff χ r ε₀ y‖ ≤ 40 * Real.log (n : ℝ) :=
      sharp_sub_smoothed_le χ hn hr1.le hr2 (hM1.trans hy.1) (hy.2.trans (by linarith))
    have htri : ‖sharpMultDiff χ r y‖ ≤
        ‖smoothedMultDiff χ r ε₀ y‖ + 40 * Real.log (n : ℝ) := by
      have h1 : sharpMultDiff χ r y =
          smoothedMultDiff χ r ε₀ y + (sharpMultDiff χ r y - smoothedMultDiff χ r ε₀ y) := by ring
      have h2 := norm_add_le (smoothedMultDiff χ r ε₀ y)
        (sharpMultDiff χ r y - smoothedMultDiff χ r ε₀ y)
      rw [← h1] at h2
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖smoothedMultDiff χ r ε₀ y‖ - 40 * Real.log (n : ℝ))]
  have hSharpInt : IntervalIntegrable (fun y : ℝ => ‖sharpMultDiff χ r y‖ ^ 2) volume M (4 * M) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    let K : ℕ := ⌊8 * M⌋₊ + 1
    let alt (y : ℝ) : ℂ :=
      (∑ k ∈ Finset.range K,
        if y < (k : ℝ) ∧ (k : ℝ) ≤ r * y then GoldbachSmoothing.twistedCoefficient χ k else 0) -
      Goldbach.principalFlag χ * (((r - 1) * y : ℝ) : ℂ)
    have haltMeas : Measurable alt := by
      refine Measurable.sub ?_ (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_const.mul measurable_id)))
      refine Finset.measurable_sum _ fun k _ => ?_
      have hms : MeasurableSet {y : ℝ | y < (k : ℝ) ∧ (k : ℝ) ≤ r * y} :=
        (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_const.mul measurable_id))
      exact Measurable.ite hms measurable_const measurable_const
    have hMaj : IntegrableOn (fun y : ℝ =>
        2 * ‖smoothedMultDiff χ r ε₀ y‖ ^ 2 + 2 * (40 * Real.log (n : ℝ)) ^ 2)
        (Set.Ioc M (4 * M)) volume :=
      ((hSmInt.1.const_mul 2).add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
    refine hMaj.mono' ?_ ?_
    · refine ((haltMeas.norm.pow_const 2).aestronglyMeasurable.congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hryK : ⌊r * y⌋₊ + 1 ≤ K := by
        dsimp [K]
        exact Nat.add_le_add_right (Nat.floor_mono (by nlinarith [hy.2])) 1
      have hsumEq :
          (∑ k ∈ Finset.range K,
            if y < (k : ℝ) ∧ (k : ℝ) ≤ r * y then GoldbachSmoothing.twistedCoefficient χ k else 0) =
          ∑ k ∈ (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
            GoldbachSmoothing.twistedCoefficient χ k := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (by nlinarith)).2 h2), h1⟩
        · rintro ⟨hk, h1⟩
          have hk2 : (k : ℝ) ≤ r * y :=
            (show (k : ℝ) ≤ (⌊r * y⌋₊ : ℝ) by exact_mod_cast Nat.lt_succ_iff.mp hk).trans
              (Nat.floor_le (by nlinarith))
          exact ⟨lt_of_lt_of_le hk hryK, h1, hk2⟩
      simp only [alt, sharpMultDiff, hsumEq]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPtSharp y ⟨hy.1.le, hy.2⟩
  have hRhsInt : IntervalIntegrable
      (fun y : ℝ => 2 * ‖smoothedMultDiff χ r ε₀ y‖ ^ 2 + 2 * (40 * Real.log (n : ℝ)) ^ 2)
      volume M (4 * M) :=
    (hSmInt.const_mul 2).add intervalIntegrable_const
  have hMain := intervalIntegral.integral_mono_on (by linarith : M ≤ 4 * M) hSharpInt hRhsInt hPtSharp
  rw [intervalIntegral.integral_add (hSmInt.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hMain
  have hC1le : C1 ≤ max C1 10000 := le_max_left _ _
  have h10kle : (10000 : ℝ) ≤ max C1 10000 := le_max_right _ _
  have hTerm1 : 2 * (∫ y in M..(4 * M), ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) ≤
      max C1 10000 * (M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4) := by
    calc
      2 * (∫ y in M..(4 * M), ‖smoothedMultDiff χ r ε₀ y‖ ^ 2) ≤
          2 * ((C1 / 2) * M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hSmBound (by norm_num)
      _ = C1 * (M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4) := by ring
      _ ≤ max C1 10000 * (M ^ 2 * (r - 1) * (Real.log (n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_right hC1le (by positivity)
  have hTerm2 : (4 * M - M) * (2 * (40 * Real.log (n : ℝ)) ^ 2) ≤
      max C1 10000 * (M * (Real.log (n : ℝ)) ^ 2) := by
    have h1 : (4 * M - M) * (2 * (40 * Real.log (n : ℝ)) ^ 2) =
        9600 * (M * (Real.log (n : ℝ)) ^ 2) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ### Section 3: Multiplicative-to-Additive Bridge and Discrete Variance -/

private theorem range_filter_gt_eq_Ico {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    (Finset.range (⌊b⌋₊ + 1)).filter (fun k : ℕ => a < (k : ℝ)) =
      Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hk, hka⟩
    have : ⌊a⌋₊ < k := (Nat.floor_lt ha).2 hka
    exact ⟨by omega, hk⟩
  · rintro ⟨hk1, hk2⟩
    exact ⟨hk2, (Nat.floor_lt ha).1 (by omega)⟩

private noncomputable def sharpIntDiff {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ) : ℂ :=
  (∑ k ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun k : ℕ => a < (k : ℝ)),
      GoldbachSmoothing.twistedCoefficient χ k) -
    Goldbach.principalFlag χ * ((b - a : ℝ) : ℂ)

private theorem sharpIntDiff_self {q : ℕ} (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 0 ≤ a) :
    sharpIntDiff χ a a = 0 := by
  unfold sharpIntDiff
  rw [range_filter_gt_eq_Ico ha le_rfl, Finset.Ico_self, Finset.sum_empty]
  simp

private theorem sharpIntDiff_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (r y : ℝ) :
    sharpIntDiff χ y (r * y) = sharpMultDiff χ r y := by
  unfold sharpIntDiff sharpMultDiff
  congr 2
  push_cast
  ring

private theorem sharpIntDiff_add {q : ℕ} (χ : DirichletCharacter ℂ q) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    sharpIntDiff χ a c = sharpIntDiff χ a b + sharpIntDiff χ b c := by
  unfold sharpIntDiff
  have hb : 0 ≤ b := ha.trans hab
  rw [range_filter_gt_eq_Ico ha (hab.trans hbc), range_filter_gt_eq_Ico ha hab,
    range_filter_gt_eq_Ico hb hbc]
  have h1 : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono hab) 1
  have h2 : ⌊b⌋₊ + 1 ≤ ⌊c⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono hbc) 1
  rw [← Finset.sum_Ico_consecutive _ h1 h2]
  push_cast
  ring

private theorem norm_sharpIntDiff_short_le {q n : ℕ} (χ : DirichletCharacter ℂ q)
    {a b : ℝ} (hn : 64 ≤ n) (ha : 1 ≤ a) (hab : a ≤ b) (hlen : b - a ≤ 3)
    (hb : b ≤ 3 * (n : ℝ)) :
    ‖sharpIntDiff χ a b‖ ≤ 7 * Real.log (n : ℝ) := by
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  have hfa : ⌊b⌋₊ ≤ ⌊a⌋₊ + 3 := by
    have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
    have h2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    have h3 : (⌊b⌋₊ : ℝ) < ((⌊a⌋₊ + 4 : ℕ) : ℝ) := by push_cast; linarith
    have h4 : ⌊b⌋₊ < ⌊a⌋₊ + 4 := by exact_mod_cast h3
    omega
  have hcard : ((Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1)).card : ℝ) ≤ 3 := by
    rw [Nat.card_Ico, Nat.add_sub_add_right]
    have : ⌊b⌋₊ - ⌊a⌋₊ ≤ 3 := by omega
    exact_mod_cast this
  unfold sharpIntDiff
  rw [range_filter_gt_eq_Ico (by linarith) hab]
  have hsum : ‖∑ k ∈ Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1),
        GoldbachSmoothing.twistedCoefficient χ k‖ ≤ 6 * Real.log (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1),
            ‖GoldbachSmoothing.twistedCoefficient χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1), 2 * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
          have hkB : (k : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
            have hk1 : k ≤ ⌊b⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
            have hk2 : (k : ℝ) ≤ b := (show (k : ℝ) ≤ (⌊b⌋₊ : ℝ) by exact_mod_cast hk1).trans
              (Nat.floor_le (by linarith))
            nlinarith
          unfold GoldbachSmoothing.twistedCoefficient
          change ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc
            ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k ≤
                1 * ArithmeticFunction.vonMangoldt k :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
            _ ≤ Real.log (k : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by exact_mod_cast hk0) hkB
            _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
      _ = ((Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1)).card : ℝ) * (2 * Real.log (n : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 6 * Real.log (n : ℝ) := by ring
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hmain : ‖Goldbach.principalFlag χ * ((b - a : ℝ) : ℂ)‖ ≤ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    exact (mul_le_mul hflag hlen (sub_nonneg.mpr hab) zero_le_one).trans_eq (one_mul _)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem sharpMultDiff_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M) :
    IntervalIntegrable (fun y : ℝ => ‖sharpMultDiff χ r y‖ ^ 2) volume M (4 * M) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  let K : ℕ := ⌊4 * r * M⌋₊ + 1
  let alt (y : ℝ) : ℂ :=
    (∑ k ∈ Finset.range K,
      if y < (k : ℝ) ∧ (k : ℝ) ≤ r * y then GoldbachSmoothing.twistedCoefficient χ k else 0) -
    Goldbach.principalFlag χ * (((r - 1) * y : ℝ) : ℂ)
  have haltMeas : Measurable alt := by
    refine Measurable.sub ?_ (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul measurable_id)))
    refine Finset.measurable_sum _ fun k _ => ?_
    have hms : MeasurableSet {y : ℝ | y < (k : ℝ) ∧ (k : ℝ) ≤ r * y} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_const.mul measurable_id))
    exact Measurable.ite hms measurable_const measurable_const
  let B : ℝ := (∑ k ∈ Finset.range K, ‖GoldbachSmoothing.twistedCoefficient χ k‖) +
    (r - 1) * (4 * M)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by nlinarith)
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  refine (integrableOn_const (C := B ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · refine (haltMeas.norm.pow_const 2).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hryK : ⌊r * y⌋₊ + 1 ≤ K := by
      dsimp [K]
      exact Nat.add_le_add_right (Nat.floor_mono (by nlinarith [hy.2])) 1
    have hsumEq :
        (∑ k ∈ Finset.range K,
          if y < (k : ℝ) ∧ (k : ℝ) ≤ r * y then GoldbachSmoothing.twistedCoefficient χ k else 0) =
        ∑ k ∈ (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
          GoldbachSmoothing.twistedCoefficient χ k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (by nlinarith [hy.1])).2 h2), h1⟩
      · rintro ⟨hk, h1⟩
        have hk2 : (k : ℝ) ≤ r * y :=
          (show (k : ℝ) ≤ (⌊r * y⌋₊ : ℝ) by exact_mod_cast Nat.lt_succ_iff.mp hk).trans
            (Nat.floor_le (by nlinarith [hy.1]))
        exact ⟨lt_of_lt_of_le hk hryK, h1, hk2⟩
    simp only [alt, sharpMultDiff, hsumEq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hleB : ‖sharpMultDiff χ r y‖ ≤ B := by
      unfold sharpMultDiff
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc
          _ ≤ ∑ k ∈ (Finset.range (⌊r * y⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
                ‖GoldbachSmoothing.twistedCoefficient χ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range K, ‖GoldbachSmoothing.twistedCoefficient χ k‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro k hk
              have hk1 : k < ⌊r * y⌋₊ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              have hryK : ⌊r * y⌋₊ + 1 ≤ K := Nat.add_le_add_right (Nat.floor_mono (by nlinarith [hy.2])) 1
              exact Finset.mem_range.mpr (lt_of_lt_of_le hk1 hryK)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hy.1])]
        have hmy : (r - 1) * y ≤ (r - 1) * (4 * M) := by nlinarith [hy.2]
        exact (mul_le_mul hflag hmy (by nlinarith [hy.1]) zero_le_one).trans_eq (one_mul _)
    exact pow_le_pow_left₀ (norm_nonneg _) hleB 2

private theorem sharpAddDiff_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let K : ℕ := ⌊b + (h : ℝ)⌋₊ + 1
  let alt (y : ℝ) : ℂ :=
    (∑ k ∈ Finset.range K,
      if y < (k : ℝ) ∧ (k : ℝ) ≤ y + (h : ℝ) then GoldbachSmoothing.twistedCoefficient χ k else 0) -
    Goldbach.principalFlag χ * ((h : ℝ) : ℂ)
  have haltMeas : Measurable alt := by
    refine Measurable.sub ?_ measurable_const
    refine Finset.measurable_sum _ fun k _ => ?_
    have hms : MeasurableSet {y : ℝ | y < (k : ℝ) ∧ (k : ℝ) ≤ y + (h : ℝ)} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    exact Measurable.ite hms measurable_const measurable_const
  let B : ℝ := (∑ k ∈ Finset.range K, ‖GoldbachSmoothing.twistedCoefficient χ k‖) + (h : ℝ)
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  refine (integrableOn_const (C := B ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · refine (haltMeas.norm.pow_const 2).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hK : ⌊y + (h : ℝ)⌋₊ + 1 ≤ K :=
      Nat.add_le_add_right (Nat.floor_mono (by linarith [hy.2])) 1
    have hsumEq :
        (∑ k ∈ Finset.range K,
          if y < (k : ℝ) ∧ (k : ℝ) ≤ y + (h : ℝ) then GoldbachSmoothing.twistedCoefficient χ k else 0) =
        ∑ k ∈ (Finset.range (⌊y + (h : ℝ)⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
          GoldbachSmoothing.twistedCoefficient χ k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (by linarith [hy.1, Nat.cast_nonneg (α := ℝ) h])).2 h2), h1⟩
      · rintro ⟨hk, h1⟩
        have hk2 : (k : ℝ) ≤ y + (h : ℝ) :=
          (show (k : ℝ) ≤ (⌊y + (h : ℝ)⌋₊ : ℝ) by exact_mod_cast Nat.lt_succ_iff.mp hk).trans
            (Nat.floor_le (by linarith [hy.1, Nat.cast_nonneg (α := ℝ) h]))
        exact ⟨lt_of_lt_of_le hk hK, h1, hk2⟩
    have hsub : y + (h : ℝ) - y = (h : ℝ) := by ring
    simp only [alt, sharpIntDiff, hsumEq, hsub]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hleB : ‖sharpIntDiff χ y (y + (h : ℝ))‖ ≤ B := by
      unfold sharpIntDiff
      have hsub : y + (h : ℝ) - y = (h : ℝ) := by ring
      rw [hsub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc
          _ ≤ ∑ k ∈ (Finset.range (⌊y + (h : ℝ)⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)),
                ‖GoldbachSmoothing.twistedCoefficient χ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range K, ‖GoldbachSmoothing.twistedCoefficient χ k‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro k hk
              have hk1 : k < ⌊y + (h : ℝ)⌋₊ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              have hK : ⌊y + (h : ℝ)⌋₊ + 1 ≤ K :=
                Nat.add_le_add_right (Nat.floor_mono (by linarith [hy.2])) 1
              exact Finset.mem_range.mpr (lt_of_lt_of_le hk1 hK)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact (mul_le_mul_of_nonneg_right hflag (Nat.cast_nonneg _)).trans_eq (one_mul _)
    exact pow_le_pow_left₀ (norm_nonneg _) hleB 2

private theorem norm_sum_sq_weighted_le (L : ℕ) (a : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range L, a j‖ ^ 2 ≤
      4 * ∑ j ∈ Finset.range L, (4 / 3 : ℝ) ^ j * ‖a j‖ ^ 2 := by
  have hnorm : ‖∑ j ∈ Finset.range L, a j‖ ≤
      ∑ j ∈ Finset.range L, Real.sqrt ((3 / 4 : ℝ) ^ j) *
        (Real.sqrt ((4 / 3 : ℝ) ^ j) * ‖a j‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow]
    norm_num
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
    (fun j => Real.sqrt ((3 / 4 : ℝ) ^ j))
    (fun j => Real.sqrt ((4 / 3 : ℝ) ^ j) * ‖a j‖)
  have hsum1 : (∑ j ∈ Finset.range L, (Real.sqrt ((3 / 4 : ℝ) ^ j)) ^ 2) ≤ 4 := by
    have hrew : (∑ j ∈ Finset.range L, (Real.sqrt ((3 / 4 : ℝ) ^ j)) ^ 2) =
        ∑ j ∈ Finset.range L, (3 / 4 : ℝ) ^ j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (by positivity)
    rw [hrew, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnon : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
    have hsimp : ((3 / 4 : ℝ) ^ L - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ L) := by ring
    linarith
  have hsum2 : (∑ j ∈ Finset.range L, (Real.sqrt ((4 / 3 : ℝ) ^ j) * ‖a j‖) ^ 2) =
      ∑ j ∈ Finset.range L, (4 / 3 : ℝ) ^ j * ‖a j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsum2] at hcs
  have hnon2 : 0 ≤ ∑ j ∈ Finset.range L, (4 / 3 : ℝ) ^ j * ‖a j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hsum1 hnon2))

private theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : 0 < 1 - u := by linarith
  have h3 : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h2]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    linarith
  have h4 : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h2.ne']; ring
  have h5 : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ h2]
    nlinarith
  linarith

set_option maxHeartbeats 600000 in
private theorem add_variance_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M : ℝ), 64 ≤ n → q ≤ n → 1 ≤ h → 2 * (h : ℝ) ≤ M → M ≤ (n : ℝ) →
      (∫ y in M..(2 * M), ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) ≤
        C * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨Cm, hCm, hMult⟩ := mult_variance_sharp
  refine ⟨264 * Cm + 100, by positivity, ?_⟩
  intro q n h _ χ M hn hqn hh h2hM hMn
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  let L : ℕ := Nat.log 2 h + 1
  have h2L_gt : (h : ℝ) < (2 : ℝ) ^ L := by
    have h1 : h < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    exact_mod_cast h1
  have h2L_le : (2 : ℝ) ^ L ≤ 2 * (h : ℝ) := by
    have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ L ≤ 2 * h := by dsimp [L]; rw [pow_succ']; omega
    exact_mod_cast h2
  let α₀ : ℝ := Real.log (1 + (h : ℝ) / (2 * M))
  have hx_pos : 0 < (h : ℝ) / (2 * M) := by positivity
  have hx_le : (h : ℝ) / (2 * M) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
    linarith
  have hα_hi : α₀ ≤ (h : ℝ) / (2 * M) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (h : ℝ) / (2 * M))
    dsimp [α₀]; linarith
  have hα_lo : (h : ℝ) / (4 * M) ≤ α₀ := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (1 + (h : ℝ) / (2 * M))⁻¹)
    rw [Real.log_inv] at h1
    have hden : 0 < 1 + (h : ℝ) / (2 * M) := by positivity
    have hsub : 1 - (1 + (h : ℝ) / (2 * M))⁻¹ = ((h : ℝ) / (2 * M)) / (1 + (h : ℝ) / (2 * M)) := by
      field_simp [hden.ne']; ring
    have hlow : (h : ℝ) / (4 * M) ≤ ((h : ℝ) / (2 * M)) / (1 + (h : ℝ) / (2 * M)) := by
      rw [le_div_iff₀ hden]
      have : 1 + (h : ℝ) / (2 * M) ≤ 2 := by linarith
      have : (h : ℝ) / (4 * M) * (1 + (h : ℝ) / (2 * M)) ≤ (h : ℝ) / (4 * M) * 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have heq2 : (h : ℝ) / (4 * M) * 2 = (h : ℝ) / (2 * M) := by ring
      linarith
    dsimp [α₀]
    linarith
  have hα_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα_lo
  have hα_q : α₀ ≤ 1 / 4 := hα_hi.trans hx_le
  let lam (k : ℕ) : ℝ := Real.exp (α₀ / (2 : ℝ) ^ k)
  have hlam_gt1 (k : ℕ) : 1 < lam k := Real.one_lt_exp_iff.mpr (by positivity)
  have hlam_sub_le (k : ℕ) : lam k - 1 ≤ (h : ℝ) / (M * (2 : ℝ) ^ k) := by
    have hu1 : α₀ / (2 : ℝ) ^ k ≤ 1 / 2 := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact (div_le_self hα_pos.le h2k).trans (by linarith)
    have h1 := exp_sub_one_le_two_mul (by positivity : 0 ≤ α₀ / (2 : ℝ) ^ k) hu1
    have h2 : 2 * (α₀ / (2 : ℝ) ^ k) ≤ (h : ℝ) / (M * (2 : ℝ) ^ k) := by
      calc
        2 * (α₀ / (2 : ℝ) ^ k) ≤ 2 * (((h : ℝ) / (2 * M)) / (2 : ℝ) ^ k) := by
          gcongr
        _ = (h : ℝ) / (M * (2 : ℝ) ^ k) := by field_simp [hMpos.ne']
    exact h1.trans h2
  have hlam_le2 (k : ℕ) : lam k ≤ 2 := by
    have h1 := hlam_sub_le k
    have h2 : (h : ℝ) / (M * (2 : ℝ) ^ k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hlam_delta (k : ℕ) (hk : k ≤ L) : 1 / (32 * (n : ℝ)) ≤ lam k - 1 := by
    have h1 : α₀ / (2 : ℝ) ^ k ≤ lam k - 1 := by
      dsimp [lam]; linarith [Real.add_one_le_exp (α₀ / (2 : ℝ) ^ k)]
    have h2k : (2 : ℝ) ^ k ≤ 2 * (h : ℝ) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans h2L_le
    have h2 : 1 / (8 * M) ≤ α₀ / (2 : ℝ) ^ k := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        1 * (2 : ℝ) ^ k ≤ 2 * (h : ℝ) := by linarith
        _ = (h : ℝ) / (4 * M) * (8 * M) := by field_simp [hMpos.ne']; ring
        _ ≤ α₀ * (8 * M) := mul_le_mul_of_nonneg_right hα_lo (by positivity)
    have h3 : 1 / (32 * (n : ℝ)) ≤ 1 / (8 * M) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  let u (y : ℝ) : ℝ := (Real.log (1 + (h : ℝ) / y) - α₀) / α₀
  have hu_bounds (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) : 0 ≤ u y ∧ u y < 1 := by
    have hypos : 0 < y := lt_of_lt_of_le hMpos hy.1
    have hlo : 1 + (h : ℝ) / (2 * M) ≤ 1 + (h : ℝ) / y := by
      gcongr; exact hy.2
    have hlog_lo : α₀ ≤ Real.log (1 + (h : ℝ) / y) :=
      Real.log_le_log (by positivity) hlo
    have hhi : 1 + (h : ℝ) / y < (1 + (h : ℝ) / (2 * M)) ^ (2 : ℕ) := by
      have h1 : (h : ℝ) / y ≤ (h : ℝ) / M := by gcongr; exact hy.1
      have hsq : 0 < ((h : ℝ) / (2 * M)) ^ 2 := by positivity
      have hexp : (1 + (h : ℝ) / (2 * M)) ^ (2 : ℕ) =
          1 + (h : ℝ) / M + ((h : ℝ) / (2 * M)) ^ 2 := by
        field_simp [hMpos.ne']; ring
      linarith
    have hlog_hi : Real.log (1 + (h : ℝ) / y) < 2 * α₀ := by
      have h1 := Real.log_lt_log (by positivity) hhi
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    refine ⟨div_nonneg (sub_nonneg.mpr hlog_lo) hα_pos.le, (div_lt_one hα_pos).2 (by linarith)⟩
  let p (j : ℕ) (y : ℝ) : ℕ := ⌊(2 : ℝ) ^ j * u y⌋₊
  have hp0 (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) : p 0 y = 0 := by
    dsimp [p]
    rw [pow_zero, one_mul]
    exact Nat.floor_eq_zero.mpr (hu_bounds y hy).2
  have hp_lt (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) : p j y < 2 ^ j := by
    dsimp [p]
    have h1 : (2 : ℝ) ^ j * u y < ((2 ^ j : ℕ) : ℝ) := by
      push_cast
      have := (hu_bounds y hy).2
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
    exact (Nat.floor_lt (mul_nonneg (by positivity) (hu_bounds y hy).1)).2 h1
  have hp_step (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      p (j + 1) y = 2 * p j y ∨ p (j + 1) y = 2 * p j y + 1 := by
    have hu0 : 0 ≤ (2 : ℝ) ^ j * u y := mul_nonneg (by positivity) (hu_bounds y hy).1
    have hlo : (p j y : ℝ) ≤ (2 : ℝ) ^ j * u y := Nat.floor_le hu0
    have hhi : (2 : ℝ) ^ j * u y < (p j y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (2 : ℝ) ^ (j + 1) * u y = 2 * ((2 : ℝ) ^ j * u y) := by rw [pow_succ']; ring
    have hge : 2 * p j y ≤ p (j + 1) y := by
      dsimp [p]
      rw [hpow]
      exact Nat.le_floor (by push_cast; linarith)
    have hlt : p (j + 1) y < 2 * p j y + 2 := by
      dsimp [p]
      rw [hpow]
      exact (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
    omega
  let Cfac (j m : ℕ) : ℝ := Real.exp (α₀ * (1 + (m : ℝ) / (2 : ℝ) ^ j))
  let z (j : ℕ) (y : ℝ) : ℝ := Cfac j (p j y) * y
  have hz0 (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) : z 0 y = lam 0 * y := by
    dsimp [z, Cfac, lam]
    rw [hp0 y hy]
    simp
  have hz_step (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      z (j + 1) y = z j y ∨ z (j + 1) y = lam (j + 1) * z j y := by
    rcases hp_step j y hy with h0 | h1
    · left
      dsimp [z, Cfac]
      rw [h0]
      congr 2
      push_cast
      rw [pow_succ']
      field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
    · right
      dsimp [z, Cfac, lam]
      rw [h1, ← mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      rw [pow_succ']
      field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  have hz_le_end (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      z j y ≤ y + (h : ℝ) ∧ y + (h : ℝ) < lam j * z j y := by
    have hypos : 0 < y := lt_of_lt_of_le hMpos hy.1
    have hu0 : 0 ≤ (2 : ℝ) ^ j * u y := mul_nonneg (by positivity) (hu_bounds y hy).1
    have hlo : (p j y : ℝ) / (2 : ℝ) ^ j ≤ u y :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).2 (by linarith [Nat.floor_le hu0])
    have hhi : u y < ((p j y : ℝ) + 1) / (2 : ℝ) ^ j :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).2 (by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ j * u y)])
    have hlogEq : Real.log (1 + (h : ℝ) / y) = α₀ * (1 + u y) := by
      dsimp [u]
      field_simp [hα_pos.ne']
      ring
    have hexpEq : Real.exp (α₀ * (1 + u y)) * y = y + (h : ℝ) := by
      rw [← hlogEq, Real.exp_log (by positivity)]
      field_simp [hypos.ne']
    have hleft : α₀ * (1 + (p j y : ℝ) / (2 : ℝ) ^ j) ≤ α₀ * (1 + u y) := by
      gcongr
    have hright : α₀ * (1 + u y) < α₀ / (2 : ℝ) ^ j + α₀ * (1 + (p j y : ℝ) / (2 : ℝ) ^ j) := by
      have : 1 + u y < 1 / (2 : ℝ) ^ j + (1 + (p j y : ℝ) / (2 : ℝ) ^ j) := by
        have : ((p j y : ℝ) + 1) / (2 : ℝ) ^ j = (p j y : ℝ) / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ j := by ring
        linarith
      have hm := mul_lt_mul_of_pos_left this hα_pos
      have hd : α₀ * (1 / (2 : ℝ) ^ j + (1 + (p j y : ℝ) / (2 : ℝ) ^ j)) =
          α₀ / (2 : ℝ) ^ j + α₀ * (1 + (p j y : ℝ) / (2 : ℝ) ^ j) := by ring
      linarith
    constructor
    · dsimp [z, Cfac]
      rw [← hexpEq]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hleft) hypos.le
    · dsimp [z, Cfac, lam]
      rw [← mul_assoc, ← Real.exp_add, ← hexpEq]
      exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hright) hypos
  have hz_mem (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      z j y ∈ Set.Icc M (4 * M) := by
    have hc1 : 1 ≤ Cfac j (p j y) := Real.one_le_exp (by positivity)
    have hy0 : 0 ≤ y := hMpos.le.trans hy.1
    refine ⟨hy.1.trans (by nlinarith), (hz_le_end j y hy).1.trans (by linarith [hy.2])⟩
  have hz_mono (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) : z j y ≤ z (j + 1) y := by
    rcases hz_step j y hy with h0 | h1
    · rw [h0]
    · rw [h1]
      have hz0' : 0 ≤ z j y := hMpos.le.trans (hz_mem j y hy).1
      nlinarith [hlam_gt1 (j + 1)]
  let stepTerm (k : ℕ) (y : ℝ) : ℂ :=
    match k with
    | 0 => sharpIntDiff χ y (z 0 y)
    | j + 1 => sharpIntDiff χ (z j y) (z (j + 1) y)
  have htele (m : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      sharpIntDiff χ y (z m y) = ∑ k ∈ Finset.range (m + 1), stepTerm k y := by
    induction m with
    | zero =>
      simp [stepTerm]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hyz0 : y ≤ z 0 y := by
        rw [hz0 y hy]
        nlinarith [hlam_gt1 0, hMpos.le.trans hy.1]
      have hyzm : y ≤ z m y := by
        have : ∀ k, y ≤ z k y := by
          intro k
          induction k with
          | zero => exact hyz0
          | succ k ihk => exact ihk.trans (hz_mono k y hy)
        exact this m
      exact sharpIntDiff_add χ (hMpos.le.trans hy.1) hyzm (hz_mono m y hy)
  let gTerm (k : ℕ) (y : ℝ) : ℝ :=
    match k with
    | 0 => ‖sharpMultDiff χ (lam 0) y‖ ^ 2
    | j + 1 => ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2
  have hstep_le (k : ℕ) (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      ‖stepTerm k y‖ ^ 2 ≤ gTerm k y := by
    cases k with
    | zero =>
      dsimp [stepTerm, gTerm]
      rw [hz0 y hy, sharpIntDiff_mul]
    | succ j =>
      dsimp [stepTerm, gTerm]
      rcases hz_step j y hy with h0 | h1
      · rw [h0, sharpIntDiff_self χ (hMpos.le.trans (hz_mem j y hy).1), norm_zero, zero_pow two_ne_zero]
        positivity
      · rw [h1, sharpIntDiff_mul]
  have hrem_le (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      ‖sharpIntDiff χ (z L y) (y + (h : ℝ))‖ ≤ 7 * Real.log (n : ℝ) := by
    obtain ⟨h1, h2⟩ := hz_le_end L y hy
    have hlen : (y + (h : ℝ)) - z L y ≤ 3 := by
      have hzL_le : z L y ≤ 3 * M := h1.trans (by linarith [hy.2])
      have hlamL : lam L - 1 ≤ (h : ℝ) / (M * (2 : ℝ) ^ L) := hlam_sub_le L
      have hmul : (lam L - 1) * z L y ≤ (h : ℝ) / (M * (2 : ℝ) ^ L) * (3 * M) :=
        mul_le_mul hlamL hzL_le (hMpos.le.trans (hz_mem L y hy).1) (by positivity)
      have hdiv : (h : ℝ) / (M * (2 : ℝ) ^ L) * (3 * M) = 3 * ((h : ℝ) / (2 : ℝ) ^ L) := by
        field_simp [hMpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) L).ne']
      have hratio : (h : ℝ) / (2 : ℝ) ^ L ≤ 1 := (div_le_one (by positivity)).2 h2L_gt.le
      linarith
    exact norm_sharpIntDiff_short_le χ hn (hM1.trans (hz_mem L y hy).1) h1 hlen
      (by linarith [hy.2])
  have hPt (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
      ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 ≤
        8 * (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y) +
          2 * (7 * Real.log (n : ℝ)) ^ 2 := by
    have hyzL : y ≤ z L y := by
      have : ∀ k, y ≤ z k y := by
        intro k
        induction k with
        | zero =>
          rw [hz0 y hy]
          nlinarith [hlam_gt1 0, hMpos.le.trans hy.1]
        | succ k ihk => exact ihk.trans (hz_mono k y hy)
      exact this L
    have hsplit : sharpIntDiff χ y (y + (h : ℝ)) =
        (∑ k ∈ Finset.range (L + 1), stepTerm k y) + sharpIntDiff χ (z L y) (y + (h : ℝ)) := by
      rw [← htele L y hy]
      exact sharpIntDiff_add χ (hMpos.le.trans hy.1) hyzL (hz_le_end L y hy).1
    have htri : ‖sharpIntDiff χ y (y + (h : ℝ))‖ ≤
        ‖∑ k ∈ Finset.range (L + 1), stepTerm k y‖ + 7 * Real.log (n : ℝ) := by
      have h1 := norm_add_le (∑ k ∈ Finset.range (L + 1), stepTerm k y)
        (sharpIntDiff χ (z L y) (y + (h : ℝ)))
      have h2 := hrem_le y hy
      rw [← hsplit] at h1
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 ≤
        2 * ‖∑ k ∈ Finset.range (L + 1), stepTerm k y‖ ^ 2 + 2 * (7 * Real.log (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (‖∑ k ∈ Finset.range (L + 1), stepTerm k y‖ - 7 * Real.log (n : ℝ))]
    have hw := norm_sum_sq_weighted_le (L + 1) (fun k => stepTerm k y)
    have hsum_le : (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * ‖stepTerm k y‖ ^ 2) ≤
        ∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hstep_le k y hy) (by positivity)
    linarith
  -- Step A: integrability and integral bound for each gTerm k
  have hgTerm_bound (k : ℕ) (hk : k ∈ Finset.range (L + 1)) :
      IntervalIntegrable (gTerm k) volume M (2 * M) ∧
        (∫ y in M..(2 * M), gTerm k y) ≤
          3 * Cm * (M ^ 2 * (lam k - 1) * (Real.log (n : ℝ)) ^ 4 + M * (Real.log (n : ℝ)) ^ 2) := by
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero =>
      dsimp only [gTerm]
      have hI4 := sharpMultDiff_intervalIntegrable χ (hlam_gt1 0).le hMpos.le
      have hI2 : IntervalIntegrable (fun y => ‖sharpMultDiff χ (lam 0) y‖ ^ 2) volume M (2 * M) :=
        hI4.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
      refine ⟨hI2, ?_⟩
      have hle4 : (∫ y in M..(2 * M), ‖sharpMultDiff χ (lam 0) y‖ ^ 2) ≤
          ∫ y in M..(4 * M), ‖sharpMultDiff χ (lam 0) y‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set hI4.1 (Eventually.of_forall fun _ => sq_nonneg _)
          (Set.Ioc_subset_Ioc_right (by linarith)).eventuallySubset
      have hm := hMult q n χ (lam 0) M hn hqn (hlam_gt1 0) (hlam_le2 0)
        (hlam_delta 0 hkL) hM1 hMn
      have hnon : 0 ≤ Cm * (M ^ 2 * (lam 0 - 1) * (Real.log (n : ℝ)) ^ 4 +
          M * (Real.log (n : ℝ)) ^ 2) := by
        have : 0 ≤ lam 0 - 1 := sub_nonneg.mpr (hlam_gt1 0).le
        positivity
      linarith
    | succ j =>
      dsimp only [gTerm]
      let f (w : ℝ) : ℝ :=
        (Set.Icc M (4 * M)).indicator (fun w => ‖sharpMultDiff χ (lam (j + 1)) w‖ ^ 2) w
      have hf_nonneg (w : ℝ) : 0 ≤ f w := by
        by_cases hw : w ∈ Set.Icc M (4 * M) <;> simp [f, hw]
      have hf_int : Integrable f volume := by
        have hI4 := sharpMultDiff_intervalIntegrable χ (hlam_gt1 (j + 1)).le hMpos.le
        have hIcc : IntegrableOn (fun w => ‖sharpMultDiff χ (lam (j + 1)) w‖ ^ 2)
            (Set.Icc M (4 * M)) volume :=
          (integrableOn_Icc_iff_integrableOn_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            (by linarith)).1 hI4)
        exact hIcc.integrable_indicator measurableSet_Icc
      have hf_eq : (∫ w : ℝ, f w) = ∫ w in M..(4 * M), ‖sharpMultDiff χ (lam (j + 1)) w‖ ^ 2 := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by linarith)]
      let S (m : ℕ) : Set ℝ := {y : ℝ | y ∈ Set.Icc M (2 * M) ∧ p j y = m}
      have hu_meas : Measurable u := by
        dsimp [u]
        exact ((Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id))).sub
          measurable_const).div_const _
      have hS_meas (m : ℕ) : MeasurableSet (S m) := by
        have heq : S m = Set.Icc M (2 * M) ∩
            {y : ℝ | (m : ℝ) ≤ (2 : ℝ) ^ j * u y ∧ (2 : ℝ) ^ j * u y < (m : ℝ) + 1} := by
          ext y
          simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hy, hpm⟩
            refine ⟨hy, ?_, ?_⟩
            · rw [← hpm]
              exact Nat.floor_le (mul_nonneg (by positivity) (hu_bounds y hy).1)
            · rw [← hpm]
              exact Nat.lt_floor_add_one _
          · rintro ⟨hy, h1, h2⟩
            refine ⟨hy, ?_⟩
            dsimp [p]
            exact Nat.floor_eq_iff (mul_nonneg (by positivity) (hu_bounds y hy).1) |>.2 ⟨h1, h2⟩
        rw [heq]
        have hm2 : Measurable (fun y => (2 : ℝ) ^ j * u y) := measurable_const.mul hu_meas
        exact measurableSet_Icc.inter ((measurableSet_le measurable_const hm2).inter
          (measurableSet_lt hm2 measurable_const))
      let Tset (m : ℕ) : Set ℝ := (fun w : ℝ => w / Cfac j m) ⁻¹' S m
      have hT_meas (m : ℕ) : MeasurableSet (Tset m) :=
        (hS_meas m).preimage (measurable_id.div_const _)
      have hTermEq (m : ℕ) (y : ℝ) :
          (Tset m).indicator f (Cfac j m * y) = (S m).indicator (fun y => f (Cfac j m * y)) y := by
        have hCpos : 0 < Cfac j m := Real.exp_pos _
        by_cases hy : y ∈ S m
        · have hT : Cfac j m * y ∈ Tset m := by
            show (Cfac j m * y) / Cfac j m ∈ S m
            rwa [mul_div_cancel_left₀ y hCpos.ne']
          simp [hT, hy]
        · have hT : Cfac j m * y ∉ Tset m := by
            intro hmem
            have : (Cfac j m * y) / Cfac j m ∈ S m := hmem
            rw [mul_div_cancel_left₀ y hCpos.ne'] at this
            exact hy this
          simp [hT, hy]
      have hPieceInt (m : ℕ) : Integrable (fun y => (S m).indicator (fun y => f (Cfac j m * y)) y) volume := by
        have hCpos : 0 < Cfac j m := Real.exp_pos _
        have h1 : Integrable (fun y => (Tset m).indicator f (Cfac j m * y)) volume :=
          (hf_int.indicator (hT_meas m)).comp_mul_left' hCpos.ne'
        exact h1.congr (Eventually.of_forall (hTermEq m))
      have hDecomp (y : ℝ) (hy : y ∈ Set.Icc M (2 * M)) :
          ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2 =
            ∑ m ∈ Finset.range (2 ^ j), (S m).indicator (fun y => f (Cfac j m * y)) y := by
        have hm0 : p j y ∈ Finset.range (2 ^ j) := Finset.mem_range.mpr (hp_lt j y hy)
        rw [Finset.sum_eq_single (p j y)]
        · have hyS : y ∈ S (p j y) := ⟨hy, rfl⟩
          rw [Set.indicator_of_mem hyS]
          have hzm : Cfac j (p j y) * y ∈ Set.Icc M (4 * M) := hz_mem j y hy
          simp only [f, Set.indicator_of_mem hzm, z]
        · intro m _ hne
          have hyS : y ∉ S m := fun h => hne h.2.symm
          exact Set.indicator_of_notMem hyS _
        · intro hnot; exact absurd hm0 hnot
      have hGint : IntervalIntegrable (fun y => ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2)
          volume M (2 * M) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hSumInt : IntegrableOn (fun y => ∑ m ∈ Finset.range (2 ^ j),
            (S m).indicator (fun y => f (Cfac j m * y)) y) (Set.Ioc M (2 * M)) volume :=
          (integrable_finsetSum _ fun m _ => hPieceInt m).integrableOn
        refine hSumInt.congr_fun (fun y hy => (hDecomp y ⟨hy.1.le, hy.2⟩).symm) measurableSet_Ioc
      refine ⟨hGint, ?_⟩
      -- Multiplicity ≤ 3 for Tset m
      have hMult3 (w : ℝ) :
          (∑ m ∈ Finset.range (2 ^ j), (if w ∈ Tset m then (1 : ℝ) else 0)) ≤ 3 := by
        let hit := (Finset.range (2 ^ j)).filter (fun m => w ∈ Tset m)
        have hrew : (∑ m ∈ Finset.range (2 ^ j), (if w ∈ Tset m then (1 : ℝ) else 0)) =
            (hit.card : ℝ) := by
          rw [← Finset.sum_filter]
          simp [hit]
        rw [hrew]
        by_cases hemp : hit = ∅
        · simp [hemp]
        · have hne : hit.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          let m₀ := hit.min' hne
          have hm₀ : m₀ ∈ hit := Finset.min'_mem hit hne
          have hsub : hit ⊆ Finset.Icc m₀ (m₀ + 2) := by
            intro m hm
            have hle : m₀ ≤ m := Finset.min'_le hit m hm
            have hm0T : w ∈ Tset m₀ := (Finset.mem_filter.mp hm₀).2
            have hmT : w ∈ Tset m := (Finset.mem_filter.mp hm).2
            let y₀ := w / Cfac j m₀
            let y₁ := w / Cfac j m
            have hy₀ : y₀ ∈ S m₀ := hm0T
            have hy₁ : y₁ ∈ S m := hmT
            have hC0pos : 0 < Cfac j m₀ := Real.exp_pos _
            have hC1pos : 0 < Cfac j m := Real.exp_pos _
            have hw0 : z j y₀ = w := by
              dsimp [z]; rw [hy₀.2]; exact mul_div_cancel₀ w hC0pos.ne'
            have hw1 : z j y₁ = w := by
              dsimp [z]; rw [hy₁.2]; exact mul_div_cancel₀ w hC1pos.ne'
            have h1 := (hz_le_end j y₀ hy₀.1).2
            rw [hw0] at h1
            have h2 := (hz_le_end j y₁ hy₁.1).1
            rw [hw1] at h2
            have hy1pos : 0 < y₁ := lt_of_lt_of_le hMpos hy₁.1.1
            have hw_le : w ≤ (3 / 2 : ℝ) * y₁ := by
              have : (h : ℝ) ≤ y₁ / 2 := by linarith [hy₁.1.1]
              linarith
            have hδj_le : α₀ / (2 : ℝ) ^ j ≤ 1 / 2 := by
              have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              exact (div_le_self hα_pos.le h2j).trans (by linarith)
            have hlam_j : lam j - 1 ≤ 2 * (α₀ / (2 : ℝ) ^ j) :=
              exp_sub_one_le_two_mul (by positivity) hδj_le
            have hy_diff : y₀ - y₁ < w * (lam j - 1) := by linarith
            have hy_ratio : y₀ / y₁ < Real.exp (3 * (α₀ / (2 : ℝ) ^ j)) := by
              have hdiv : y₀ / y₁ < 1 + (w / y₁) * (lam j - 1) := by
                have : y₀ / y₁ - 1 = (y₀ - y₁) / y₁ := by field_simp [hy1pos.ne']
                have : (y₀ - y₁) / y₁ < (w * (lam j - 1)) / y₁ :=
                  div_lt_div_of_pos_right hy_diff hy1pos
                linarith [mul_div_right_comm w (lam j - 1) y₁]
              have hwy : w / y₁ ≤ 3 / 2 := (div_le_iff₀ hy1pos).2 hw_le
              have hmul : (w / y₁) * (lam j - 1) ≤ (3 / 2) * (2 * (α₀ / (2 : ℝ) ^ j)) :=
                mul_le_mul hwy hlam_j (sub_nonneg.mpr (hlam_gt1 j).le) (by norm_num)
              have hexp : 1 + 3 * (α₀ / (2 : ℝ) ^ j) ≤ Real.exp (3 * (α₀ / (2 : ℝ) ^ j)) := by
                linarith [Real.add_one_le_exp (3 * (α₀ / (2 : ℝ) ^ j))]
              linarith
            have hratio_eq : y₀ / y₁ = Real.exp (((m : ℝ) - (m₀ : ℝ)) * (α₀ / (2 : ℝ) ^ j)) := by
              dsimp [y₀, y₁]
              have hwpos : 0 < w := by
                have := hy₁.1.1
                have : 0 < Cfac j m * y₁ := mul_pos hC1pos hy1pos
                have : Cfac j m * y₁ = w := mul_div_cancel₀ w hC1pos.ne'
                linarith
              have hcancel : w / Cfac j m₀ / (w / Cfac j m) = Cfac j m / Cfac j m₀ := by
                field_simp [hwpos.ne', hC0pos.ne', hC1pos.ne']
              rw [hcancel]
              dsimp [Cfac]
              rw [← Real.exp_sub]
              congr 1
              ring
            rw [hratio_eq, Real.exp_lt_exp] at hy_ratio
            have hmdiff : (m : ℝ) - (m₀ : ℝ) < 3 := by
              have hpos : 0 < α₀ / (2 : ℝ) ^ j := by positivity
              exact lt_of_mul_lt_mul_right hy_ratio hpos.le
            have hmlt : m < m₀ + 3 := by
              have : (m : ℝ) < ((m₀ + 3 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
          have hcard : hit.card ≤ 3 := by
            calc
              hit.card ≤ (Finset.Icc m₀ (m₀ + 2)).card := Finset.card_le_card hsub
              _ = 3 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      have hStepBound : (∫ y in M..(2 * M), ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2) ≤
          3 * ∫ w : ℝ, f w := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        have hEqSum : (∫ y in Set.Icc M (2 * M), ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2) =
            ∑ m ∈ Finset.range (2 ^ j), ∫ y : ℝ, (S m).indicator (fun y => f (Cfac j m * y)) y := by
          have h1 : (∫ y in Set.Icc M (2 * M), ‖sharpMultDiff χ (lam (j + 1)) (z j y)‖ ^ 2) =
              ∫ y in Set.Icc M (2 * M),
                ∑ m ∈ Finset.range (2 ^ j), (S m).indicator (fun y => f (Cfac j m * y)) y :=
            setIntegral_congr_fun measurableSet_Icc hDecomp
          rw [h1, integral_finsetSum _ (fun m _ => (hPieceInt m).integrableOn)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Set.Icc M (2 * M)
          · simp [hy]
          · have hyS : y ∉ S m := fun h => hy h.1
            simp [hy, hyS]
        rw [hEqSum]
        have hEach (m : ℕ) : (∫ y : ℝ, (S m).indicator (fun y => f (Cfac j m * y)) y) ≤
            ∫ w : ℝ, (Tset m).indicator f w := by
          have hrew : (∫ y : ℝ, (S m).indicator (fun y => f (Cfac j m * y)) y) =
              ∫ y : ℝ, (Tset m).indicator f (Cfac j m * y) :=
            integral_congr_ae (Eventually.of_forall fun y => (hTermEq m y).symm)
          rw [hrew, Measure.integral_comp_mul_left ((Tset m).indicator f) (Cfac j m), smul_eq_mul]
          have hC1 : 1 ≤ Cfac j m := Real.one_le_exp (by positivity)
          have hinv_le : |(Cfac j m)⁻¹| ≤ 1 := by
            rw [abs_of_pos (inv_pos.mpr (by linarith))]
            exact inv_le_one_of_one_le₀ hC1
          have hnon : 0 ≤ ∫ w : ℝ, (Tset m).indicator f w :=
            integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => hf_nonneg w) w
          exact (mul_le_mul_of_nonneg_right hinv_le hnon).trans_eq (one_mul _)
        calc
          (∑ m ∈ Finset.range (2 ^ j), ∫ y : ℝ, (S m).indicator (fun y => f (Cfac j m * y)) y) ≤
              ∑ m ∈ Finset.range (2 ^ j), ∫ w : ℝ, (Tset m).indicator f w :=
            Finset.sum_le_sum fun m _ => hEach m
          _ = ∫ w : ℝ, ∑ m ∈ Finset.range (2 ^ j), (Tset m).indicator f w :=
            (integral_finsetSum _ fun m _ => hf_int.indicator (hT_meas m)).symm
          _ ≤ ∫ w : ℝ, 3 * f w := by
            refine integral_mono (integrable_finsetSum _ fun m _ => hf_int.indicator (hT_meas m))
              (hf_int.const_mul 3) fun w => ?_
            have hfw : (∑ m ∈ Finset.range (2 ^ j), (Tset m).indicator f w) =
                (∑ m ∈ Finset.range (2 ^ j), (if w ∈ Tset m then (1 : ℝ) else 0)) * f w := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hm : w ∈ Tset m <;> simp [hm]
            rw [hfw]
            exact mul_le_mul_of_nonneg_right (hMult3 w) (hf_nonneg w)
          _ = 3 * ∫ w : ℝ, f w := integral_const_mul 3 f
      rw [hf_eq] at hStepBound
      have hm := hMult q n χ (lam (j + 1)) M hn hqn (hlam_gt1 (j + 1)) (hlam_le2 (j + 1))
        (hlam_delta (j + 1) hkL) hM1 hMn
      calc
        _ ≤ 3 * ∫ w in M..(4 * M), ‖sharpMultDiff χ (lam (j + 1)) w‖ ^ 2 := hStepBound
        _ ≤ 3 * (Cm * (M ^ 2 * (lam (j + 1) - 1) * (Real.log (n : ℝ)) ^ 4 +
              M * (Real.log (n : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = _ := by ring
  -- Step B: integrate hPt over [M, 2*M]
  have hLhsInt := sharpAddDiff_intervalIntegrable χ h hMpos.le (by linarith : M ≤ 2 * M)
  have hsG : IntervalIntegrable (fun y => ∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y)
      volume M (2 * M) := by
    have h1 := IntervalIntegrable.sum (Finset.range (L + 1)) fun k hk =>
      (hgTerm_bound k hk).1.const_mul ((4 / 3 : ℝ) ^ k)
    have heq : (∑ i ∈ Finset.range (L + 1), fun x => (4 / 3 : ℝ) ^ i * gTerm i x) =
        fun y => ∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y := by
      ext y; simp only [Finset.sum_apply]
    rwa [heq] at h1
  have hSumGInt : IntervalIntegrable
      (fun y => 8 * (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y) +
        2 * (7 * Real.log (n : ℝ)) ^ 2) volume M (2 * M) :=
    (hsG.const_mul 8).add intervalIntegrable_const
  have hIntSumEq : (∫ y in M..(2 * M), ∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k * gTerm k y) =
      ∑ k ∈ Finset.range (L + 1), ∫ y in M..(2 * M), (4 / 3 : ℝ) ^ k * gTerm k y := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : M ≤ 2 * M)]
    exact integral_finsetSum _ fun k hk => ((hgTerm_bound k hk).1.const_mul ((4 / 3 : ℝ) ^ k)).1
  have hIntMono := intervalIntegral.integral_mono_on (by linarith : M ≤ 2 * M) hLhsInt hSumGInt hPt
  rw [intervalIntegral.integral_add (hsG.const_mul 8) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hIntSumEq,
    intervalIntegral.integral_const, smul_eq_mul] at hIntMono
  have hMainSum :
      (∑ k ∈ Finset.range (L + 1), ∫ y in M..(2 * M), (4 / 3 : ℝ) ^ k * gTerm k y) ≤
        33 * Cm * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    have h1 : (∑ k ∈ Finset.range (L + 1), ∫ y in M..(2 * M), (4 / 3 : ℝ) ^ k * gTerm k y) ≤
        ∑ k ∈ Finset.range (L + 1),
          (4 / 3 : ℝ) ^ k *
            (3 * Cm * (M ^ 2 * (lam k - 1) * (Real.log (n : ℝ)) ^ 4 +
              M * (Real.log (n : ℝ)) ^ 2)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgTerm_bound k hk).2 (by positivity)
    have h2 : (∑ k ∈ Finset.range (L + 1),
          (4 / 3 : ℝ) ^ k *
            (3 * Cm * (M ^ 2 * (lam k - 1) * (Real.log (n : ℝ)) ^ 4 +
              M * (Real.log (n : ℝ)) ^ 2))) ≤
        3 * Cm * (M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 *
          (∑ k ∈ Finset.range (L + 1), (2 / 3 : ℝ) ^ k) +
          M * (Real.log (n : ℝ)) ^ 2 * (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hlk := hlam_sub_le k
      have hterm1 : (4 / 3 : ℝ) ^ k * (M ^ 2 * (lam k - 1) * (Real.log (n : ℝ)) ^ 4) ≤
          M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 * (2 / 3 : ℝ) ^ k := by
        calc
          (4 / 3 : ℝ) ^ k * (M ^ 2 * (lam k - 1) * (Real.log (n : ℝ)) ^ 4) ≤
              (4 / 3 : ℝ) ^ k * (M ^ 2 * ((h : ℝ) / (M * (2 : ℝ) ^ k)) * (Real.log (n : ℝ)) ^ 4) := by
            gcongr
          _ = M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 * ((4 / 3 : ℝ) ^ k / (2 : ℝ) ^ k) := by
            field_simp [hMpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
          _ = M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 * (2 / 3 : ℝ) ^ k := by
            rw [← div_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add_right hterm1 ((4 / 3 : ℝ) ^ k * (M * (Real.log (n : ℝ)) ^ 2)))
        (by positivity : 0 ≤ 3 * Cm)
      refine le_trans ?_ (hmul.trans_eq (by ring))
      exact le_of_eq (by ring)
    have hgeom1 : (∑ k ∈ Finset.range (L + 1), (2 / 3 : ℝ) ^ k) ≤ 3 := by
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have hnon : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (L + 1) := by positivity
      have hsimp : ((2 / 3 : ℝ) ^ (L + 1) - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ (L + 1)) := by
        ring
      linarith
    have hgeom2 : (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k) ≤ 8 * (h : ℝ) := by
      rw [geom_sum_eq (by norm_num : (4 / 3 : ℝ) ≠ 1)]
      have hpow : (4 / 3 : ℝ) ^ L ≤ (2 : ℝ) ^ L :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) L
      have hstep : (4 / 3 : ℝ) ^ (L + 1) = (4 / 3) * (4 / 3 : ℝ) ^ L := pow_succ' _ _
      have hsimp : ((4 / 3 : ℝ) ^ (L + 1) - 1) / (4 / 3 - 1) = 3 * ((4 / 3 : ℝ) ^ (L + 1) - 1) := by
        ring
      linarith
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    have hpart1 : M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 *
        (∑ k ∈ Finset.range (L + 1), (2 / 3 : ℝ) ^ k) ≤ 3 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4)
      linarith
    have hpart2 : M * (Real.log (n : ℝ)) ^ 2 * (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k) ≤
        8 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      calc
        M * (Real.log (n : ℝ)) ^ 2 * (∑ k ∈ Finset.range (L + 1), (4 / 3 : ℝ) ^ k) ≤
            M * (Real.log (n : ℝ)) ^ 2 * (8 * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom2 (by positivity)
        _ = 8 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ 8 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    calc
      _ ≤ 3 * Cm * (3 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 +
            8 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)))
      _ = 33 * Cm * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring
  have hRemInt : (2 * M - M) * (2 * (7 * Real.log (n : ℝ)) ^ 2) ≤
      100 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    calc
      (2 * M - M) * (2 * (7 * Real.log (n : ℝ)) ^ 2) = 98 * M * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ 100 * M * (1 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
          have : 98 * (Real.log (n : ℝ)) ^ 2 ≤ 100 * (Real.log (n : ℝ)) ^ 4 := by
            nlinarith [sq_nonneg (Real.log (n : ℝ))]
          nlinarith [hMpos]
      _ ≤ 100 * M * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hhR (by positivity : 0 ≤ 100 * M)
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 4)
          linarith
  linarith

private theorem add_variance_discrete :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      64 ≤ n → q ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
            (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
          (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨Cd, hCd, hDyad⟩ := add_variance_dyadic
  obtain ⟨Cg, hCg, hGRH⟩ := GoldbachGRHCharacter.twistedMangoldtInterval goldbach_grh
  refine ⟨2 * Cd + 324 * Cg ^ 2, by positivity, ?_⟩
  intro q n h _ χ hn hqn hh hhn
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let term (m : ℕ) : ℝ :=
    ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
        (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
      (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2
  let mid : Finset ℕ := (Finset.range (n + 1 + h)).filter (fun m => 3 * h ≤ m ∧ m ≤ n)
  let bdy : Finset ℕ := (Finset.range (n + 1 + h)).filter (fun m => ¬ (3 * h ≤ m ∧ m ≤ n))
  have hSplit : (∑ m ∈ Finset.range (n + 1 + h), term m) =
      (∑ m ∈ mid, term m) + (∑ m ∈ bdy, term m) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Boundary bound: at most 4*h terms, each bounded by pointwise GRH
  have hBdyCard : bdy.card ≤ 4 * h := by
    have hsub : bdy ⊆ Finset.range (3 * h) ∪ Finset.Ioc n (n + h) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      omega
    calc
      bdy.card ≤ (Finset.range (3 * h) ∪ Finset.Ioc n (n + h)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (3 * h)).card + (Finset.Ioc n (n + h)).card := Finset.card_union_le _ _
      _ = 3 * h + h := by rw [Finset.card_range, Nat.card_Ioc, Nat.add_sub_cancel_left]
      _ = 4 * h := by ring
  have hTermGRH (m : ℕ) : term m ≤ 81 * Cg ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    dsimp only [term]
    by_cases hle : m + 1 - h ≤ min m n
    · have h1 := hGRH q χ n (m + 1 - h) (min m n) (by omega) hle (min_le_right m n)
      have hlog : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have harg : 2 * (q : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
          have h2q : 2 * (q : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
          nlinarith
        have h := Real.log_le_log (by positivity) harg
        rwa [Real.log_pow] at h
      have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) := Real.log_nonneg (by nlinarith)
      have hbd : Cg * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 ≤
          9 * Cg * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have hs := pow_le_pow_left₀ hlog0 hlog 2
        have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Cg * Real.sqrt (n : ℝ))
        linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1.trans hbd) 2
      have hsq_eq : (9 * Cg * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) ^ 2 =
          81 * Cg ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      by_cases hχ : χ = 1 <;>
        simpa only [hχ, ite_true, ite_false] using hsq.trans_eq hsq_eq
    · have hemp : Finset.Icc (m + 1 - h) (min m n) = ∅ :=
        Finset.Icc_eq_empty_of_lt (lt_of_not_ge hle)
      rw [hemp]
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, ite_self, sub_zero, norm_zero,
        zero_pow two_ne_zero]
      positivity
  have hBdySum : (∑ m ∈ bdy, term m) ≤
      324 * Cg ^ 2 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    calc
      (∑ m ∈ bdy, term m) ≤ ∑ _m ∈ bdy, 81 * Cg ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
        Finset.sum_le_sum fun m _ => hTermGRH m
      _ = (bdy.card : ℝ) * (81 * Cg ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * h : ℕ) : ℝ) * (81 * Cg ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBdyCard) (by positivity)
      _ = 324 * Cg ^ 2 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by push_cast; ring
  -- Middle bound: exact discretization + dyadic sum
  have hMidSum : (∑ m ∈ mid, term m) ≤ 2 * Cd * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    by_cases h3h : 3 * h ≤ n
    · have hMidEq : mid = Finset.Icc (3 * h) n := by
        ext m
        simp only [mid, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hMidEq]
      have hUnitEq (m : ℕ) (hm : m ∈ Finset.Icc (3 * h) n) :
          term m = ∫ y in ((m - h : ℕ) : ℝ)..((m - h + 1 : ℕ) : ℝ),
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 := by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        have hEqConst (y : ℝ) (hy : y ∈ Set.Ico ((m - h : ℕ) : ℝ) ((m - h + 1 : ℕ) : ℝ)) :
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 = term m := by
          have hfl1 : ⌊y⌋₊ = m - h :=
            (Nat.floor_eq_iff (Nat.cast_nonneg (m - h) |>.trans hy.1)).2
              ⟨hy.1, by push_cast at hy; exact hy.2⟩
          have hfl2 : ⌊y + (h : ℝ)⌋₊ = m := by
            have hy0 : 0 ≤ y := (Nat.cast_nonneg (m - h) : (0 : ℝ) ≤ _).trans hy.1
            have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
            refine (Nat.floor_eq_iff (add_nonneg hy0 hh0)).2 ⟨?_, ?_⟩
            · have : ((m - h : ℕ) : ℝ) + (h : ℝ) = (m : ℝ) := by
                rw [Nat.cast_sub (by omega)]; ring
              linarith [hy.1]
            · have : ((m - h + 1 : ℕ) : ℝ) + (h : ℝ) = (m : ℝ) + 1 := by
                push_cast; rw [Nat.cast_sub (by omega)]; ring
              linarith [hy.2]
          have hset : (Finset.range (⌊y + (h : ℝ)⌋₊ + 1)).filter (fun k : ℕ => y < (k : ℝ)) =
              Finset.Icc (m + 1 - h) (min m n) := by
            have hy0 : 0 ≤ y := (Nat.cast_nonneg (m - h) : (0 : ℝ) ≤ _).trans hy.1
            have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
            rw [range_filter_gt_eq_Ico hy0 (by linarith), hfl1, hfl2, min_eq_left hm2]
            ext k
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          have hcard : (Finset.Icc (m + 1 - h) (min m n)).card = h := by
            rw [min_eq_left hm2, Nat.card_Icc]; omega
          have hsum : (∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
                GoldbachSmoothing.twistedCoefficient χ k) =
              ∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
                (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold GoldbachSmoothing.twistedCoefficient
            change χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) = _
            ring
          have hmain : Goldbach.principalFlag χ * ((y + (h : ℝ) - y : ℝ) : ℂ) =
              if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0 := by
            rw [hcard, show y + (h : ℝ) - y = (h : ℝ) by ring]
            by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
          dsimp only [term]
          unfold sharpIntDiff
          rw [hset, hsum, hmain]
        have hle : ((m - h : ℕ) : ℝ) ≤ ((m - h + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc]
        rw [setIntegral_congr_fun measurableSet_Ico hEqConst, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
        push_cast
        ring
      have hSumInt : (∑ m ∈ Finset.Icc (3 * h) n, term m) =
          ∫ y in ((2 * h : ℕ) : ℝ)..((n - h + 1 : ℕ) : ℝ),
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 := by
        have hrew : (∑ m ∈ Finset.Icc (3 * h) n, term m) =
            ∑ j ∈ Finset.Ico (2 * h) (n - h + 1),
              ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 := by
          refine Finset.sum_bij (fun m _ => m - h) ?_ ?_ ?_ ?_
          · intro m hm
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hm₁
            obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hm₂
            omega
          · intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
            refine ⟨j + h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            exact hUnitEq m hm
        rw [hrew]
        exact intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : 2 * h ≤ n - h + 1)
          (fun j hj => sharpAddDiff_intervalIntegrable χ h (Nat.cast_nonneg j) (by push_cast; linarith))
      rw [hSumInt]
      let Kdyad : ℕ := Nat.log 2 (n / (2 * h)) + 1
      have hEnd : ((n - h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Kdyad * ((2 * h : ℕ) : ℝ) := by
        have h1 : n / (2 * h) < 2 ^ Kdyad :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / (2 * h))
        have h2 : n < 2 ^ Kdyad * (2 * h) := by
          have := Nat.div_add_mod n (2 * h)
          have hmod := Nat.mod_lt n (by omega : 0 < 2 * h)
          nlinarith
        have h3 : n - h + 1 ≤ 2 ^ Kdyad * (2 * h) := by omega
        exact_mod_cast h3
      have hBase : ((2 * h : ℕ) : ℝ) ≤ ((n - h + 1 : ℕ) : ℝ) := by
        have : 2 * h ≤ n - h + 1 := by omega
        exact_mod_cast this
      have hMonoTop : (∫ y in ((2 * h : ℕ) : ℝ)..((n - h + 1 : ℕ) : ℝ),
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) ≤
          ∫ y in ((2 * h : ℕ) : ℝ)..((2 : ℝ) ^ Kdyad * ((2 * h : ℕ) : ℝ)),
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 := by
        have hIntBig := sharpAddDiff_intervalIntegrable χ h (Nat.cast_nonneg (2 * h))
          (hBase.trans hEnd)
        rw [intervalIntegral.integral_of_le hBase,
          intervalIntegral.integral_of_le (hBase.trans hEnd)]
        exact setIntegral_mono_set hIntBig.1 (Eventually.of_forall fun _ => sq_nonneg _)
          (Set.Ioc_subset_Ioc_right hEnd).eventuallySubset
      have hDyadSplit : (∫ y in ((2 * h : ℕ) : ℝ)..((2 : ℝ) ^ Kdyad * ((2 * h : ℕ) : ℝ)),
            ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) =
          ∑ k ∈ Finset.range Kdyad,
            ∫ y in ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ))..((2 : ℝ) ^ (k + 1) * ((2 * h : ℕ) : ℝ)),
              ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2 := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun y => ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2)
          (a := fun k => (2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ))
          (n := Kdyad)
          (fun k _ => sharpAddDiff_intervalIntegrable χ h (by positivity)
            (by rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k,
              (Nat.cast_nonneg (2 * h) : (0 : ℝ) ≤ _)]))
        simpa only [pow_zero, one_mul] using hadj.symm
      have hDyadBound : (∑ k ∈ Finset.range Kdyad,
            ∫ y in ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ))..((2 : ℝ) ^ (k + 1) * ((2 * h : ℕ) : ℝ)),
              ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) ≤
          2 * Cd * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        have hEach (k : ℕ) (hk : k ∈ Finset.range Kdyad) :
            (∫ y in ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ))..((2 : ℝ) ^ (k + 1) * ((2 * h : ℕ) : ℝ)),
              ‖sharpIntDiff χ y (y + (h : ℝ))‖ ^ 2) ≤
              Cd * ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
          have hklt : k ≤ Nat.log 2 (n / (2 * h)) := by
            have := Finset.mem_range.mp hk; dsimp [Kdyad] at this; omega
          have hMk_le : (2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ) ≤ (n : ℝ) := by
            have h1 : 2 ^ k ≤ n / (2 * h) :=
              (Nat.pow_le_pow_right (by decide : 0 < 2) hklt).trans
                (Nat.pow_log_le_self 2 (by
                  have : 1 ≤ n / (2 * h) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
                  omega))
            have h2 : 2 ^ k * (2 * h) ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 h1
            exact_mod_cast h2
          have h2h_le : 2 * (h : ℝ) ≤ (2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ) := by
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            push_cast
            nlinarith
          have htop : (2 : ℝ) ^ (k + 1) * ((2 * h : ℕ) : ℝ) =
              2 * ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) := by rw [pow_succ']; ring
          rw [htop]
          exact hDyad q n h χ ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) hn hqn hh h2h_le hMk_le
        have hPowSum : (∑ k ∈ Finset.range Kdyad, (2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
          rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          have h1 : 2 ^ Nat.log 2 (n / (2 * h)) ≤ n / (2 * h) :=
            Nat.pow_log_le_self 2 (by
              have : 1 ≤ n / (2 * h) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
              omega)
          have h2 : 2 ^ Kdyad * (2 * h) ≤ 2 * n := by
            have hdiv : 2 ^ Nat.log 2 (n / (2 * h)) * (2 * h) ≤ n :=
              (Nat.le_div_iff_mul_le (by omega)).1 h1
            calc
              2 ^ Kdyad * (2 * h) = 2 * (2 ^ Nat.log 2 (n / (2 * h)) * (2 * h)) := by
                dsimp [Kdyad]; rw [pow_succ']; ring
              _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdiv
          have h2R : (2 : ℝ) ^ Kdyad * ((2 * h : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2
          have hnon : 0 ≤ ((2 * h : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        calc
          _ ≤ ∑ k ∈ Finset.range Kdyad,
                Cd * ((2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
            Finset.sum_le_sum hEach
          _ = Cd * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 *
                (∑ k ∈ Finset.range Kdyad, (2 : ℝ) ^ k * ((2 * h : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ Cd * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hPowSum (by positivity)
          _ = 2 * Cd * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring
      exact hMonoTop.trans (hDyadSplit ▸ hDyadBound)
    · have hemp : mid = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have := (Finset.mem_filter.mp hm).2
        omega
      rw [hemp, Finset.sum_empty]
      positivity
  rw [hSplit]
  linarith

/-! ### Section 4: Prime-Power Gap, Average-Over-χ Parseval, and Per-Denominator L² Bound -/

private noncomputable def primeGap (k : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k

private theorem primeGap_nonneg (k : ℕ) : 0 ≤ primeGap k := by
  unfold primeGap GoldbachFourthMoment.primeWeight
  by_cases hp : Nat.Prime k
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp]

private theorem gap_window_l2_le (n h : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.range (n + 1 + h),
      (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) ^ 2) ≤
      4 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  let G : ℝ := ∑ k ∈ Finset.range (n + 1), primeGap k
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun k _ => primeGap_nonneg k
  have hG_le : G ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hp : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
    have ht : Chebyshev.theta (n : ℝ) =
        ∑ k ∈ Finset.range (n + 1), GoldbachFourthMoment.primeWeight k :=
      GoldbachFourthMoment.theta_eq_prime_log_sum n
    have hsub : G = Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
      dsimp only [G, primeGap]
      rw [Finset.sum_sub_distrib, hp, ht]
    rw [hsub]
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)
  have hEachLe (m : ℕ) : (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) ≤ G := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => primeGap_nonneg k)
    intro k hk
    have h2 := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr ((le_min_iff.mp h2).2.trans_lt (Nat.lt_succ_self n))
  have hSqLe : (∑ m ∈ Finset.range (n + 1 + h),
      (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) ^ 2) ≤
      G * (∑ m ∈ Finset.range (n + 1 + h), ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hEachLe m) (Finset.sum_nonneg fun k _ => primeGap_nonneg k)
  have hDouble : (∑ m ∈ Finset.range (n + 1 + h),
      ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) ≤ (h : ℝ) * G := by
    have hrew (m : ℕ) : (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) =
        ∑ k ∈ Finset.range (n + 1), if m + 1 - h ≤ k ∧ k ≤ m then primeGap k else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, le_min_iff]
      omega
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (primeGap_nonneg k)
    have hcard : ((Finset.range (n + 1 + h)).filter (fun m => m + 1 - h ≤ k ∧ k ≤ m)).card ≤ h := by
      by_cases hh0 : h = 0
      · subst hh0
        have hemp : (Finset.range (n + 1 + 0)).filter (fun m => m + 1 - 0 ≤ k ∧ k ≤ m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have := (Finset.mem_filter.mp hm).2
          omega
        simp
      · have hsub : (Finset.range (n + 1 + h)).filter (fun m => m + 1 - h ≤ k ∧ k ≤ m) ⊆
            Finset.Ico k (k + h) := by
          intro m hm
          have := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
    exact_mod_cast hcard
  have hGsq : G ^ 2 ≤ 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hG_nonneg hG_le 2
    have h2 : (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2 =
        4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    linarith
  calc
    _ ≤ G * (∑ m ∈ Finset.range (n + 1 + h),
          ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) := hSqLe
    _ ≤ G * ((h : ℝ) * G) := mul_le_mul_of_nonneg_left hDouble hG_nonneg
    _ = (h : ℝ) * G ^ 2 := by ring
    _ ≤ (h : ℝ) * (4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hGsq (Nat.cast_nonneg h)
    _ = 4 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

private theorem prime_variance_discrete :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      64 ≤ n → q ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
            GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
          (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨Cv, hCv, hVon⟩ := add_variance_discrete
  refine ⟨2 * Cv + 8, by positivity, ?_⟩
  intro q n h _ χ hn hqn hh hhn
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  have hPt (m : ℕ) :
      ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
          GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
        (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2 ≤
      2 * ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2 +
      2 * (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), primeGap k) ^ 2 := by
    let I := Finset.Icc (m + 1 - h) (min m n)
    let P : ℂ := if χ = 1 then (I.card : ℂ) else 0
    have hdiff : (∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) - P =
        ((∑ k ∈ I, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) - P) -
        (∑ k ∈ I, (primeGap k : ℂ) * χ (k : ZMod q)) := by
      have hg : (∑ k ∈ I, (primeGap k : ℂ) * χ (k : ZMod q)) =
          (∑ k ∈ I, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
          (∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← sub_mul]
        congr 1
        unfold primeGap GoldbachGRHWindow.primeLog GoldbachFourthMoment.primeWeight
        push_cast
        rfl
      rw [hg]; ring
    have hgapNorm : ‖∑ k ∈ I, (primeGap k : ℂ) * χ (k : ZMod q)‖ ≤ ∑ k ∈ I, primeGap k := by
      calc
        _ ≤ ∑ k ∈ I, ‖(primeGap k : ℂ) * χ (k : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ I, primeGap k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeGap_nonneg k)]
            exact mul_le_of_le_one_right (primeGap_nonneg k) (χ.norm_le_one _)
    have htri : ‖(∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) - P‖ ≤
        ‖(∑ k ∈ I, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) - P‖ +
          ∑ k ∈ I, primeGap k := by
      have hns := norm_sub_le
        ((∑ k ∈ I, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) - P)
        (∑ k ∈ I, (primeGap k : ℂ) * χ (k : ZMod q))
      rw [← hdiff] at hns
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(∑ k ∈ I, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) - P‖ -
      ∑ k ∈ I, primeGap k)]
  have hSum := Finset.sum_le_sum (s := Finset.range (n + 1 + h)) fun m _ => hPt m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have h1 := hVon q n h χ hn hqn hh hhn
  have h2 := gap_window_l2_le n h (by omega)
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
    have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log (n : ℝ))]
  have h2' : 4 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      4 * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  linarith

private noncomputable def resSum {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

private noncomputable def resErr {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  resSum I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

private theorem sum_resSum_mul {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (K : ZMod q → ℂ) :
    (∑ r : ZMod q, resSum I w r * K r) = ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [resSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

private theorem sum_if_unit_local {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  rw [← Finset.sum_filter]
  have hs : (Finset.univ : Finset (ZMod q)).filter IsUnit =
      (Finset.univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r; simp [IsUnit]
  rw [hs, Finset.sum_map]
  rfl

private theorem resErr_char {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, resErr I w r * χ r) =
      (∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0) := by
  unfold resErr
  simp only [sub_mul, Finset.sum_sub_distrib, sum_resSum_mul]
  congr 1
  have hs : (∑ r : ZMod q, (if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0) * χ r) =
      ((I.card : ℂ) / (q.totient : ℂ)) * (∑ r : ZMod q, χ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · simp [hr]
    · simp [hr, MulChar.map_nonunit χ hr]
  rw [hs]
  by_cases hχ : χ = 1
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, ite_eq_left rfl]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, ite_eq_right hχ]

private theorem resErr_add {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (a : ZMod q) :
    (∑ r : ZMod q, resErr I w r * ZMod.stdAddChar (a * r)) =
      ∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) - GoldbachGRHWindow.additiveModel q a) := by
  simp only [resErr, sub_mul, Finset.sum_sub_distrib, sum_resSum_mul]
  congr 1
  calc
    _ = ((I.card : ℂ) / (q.totient : ℂ)) *
        (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r <;> simp [hr]
    _ = _ := by
      rw [sum_if_unit_local, Finset.sum_const, nsmul_eq_mul]
      unfold GoldbachGRHWindow.additiveModel
      simp only [div_eq_mul_inv]
      ring

private theorem sum_additive_window_error_sq_avg_le {q : ℕ} [NeZero q] (I : Finset ℕ) :
    (∑ a : ZMod q,
      ‖∑ k ∈ I, (GoldbachGRHWindow.primeLog k * ZMod.stdAddChar (a * (k : ZMod q)) -
        GoldbachGRHWindow.additiveModel q a)‖ ^ 2) ≤
      ((q : ℝ) / (q.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ q,
          ‖(∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
            (if χ = 1 then (I.card : ℂ) else 0)‖ ^ 2) +
        (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hUnit : (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
      ‖resErr I GoldbachGRHWindow.primeLog r‖ ^ 2) =
      (1 / (q.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ q,
          ‖(∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
            (if χ = 1 then (I.card : ℂ) else 0)‖ ^ 2) := by
    have hM := GoldbachGRHWindow.multiplicative_energy (q := q) (resErr I GoldbachGRHWindow.primeLog)
    simp_rw [resErr_char] at hM
    rw [hM]
    field_simp [hφ.ne']
  let V : Finset (ZMod q) := Finset.univ.filter (fun r => ¬ IsUnit r)
  have hV : (∑ r ∈ V, ‖resErr I GoldbachGRHWindow.primeLog r‖) ≤ Real.log (q : ℝ) := by
    calc
      _ ≤ ∑ r ∈ V, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), ‖GoldbachGRHWindow.primeLog k‖ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (Finset.mem_filter.mp hr).2
        simpa [resErr, hr', resSum] using
          norm_sum_le (I.filter (fun k : ℕ => (k : ZMod q) = r)) GoldbachGRHWindow.primeLog
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖GoldbachGRHWindow.primeLog k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp [V]
      _ ≤ Real.log (q : ℝ) := GoldbachGRHWindow.primeLog_nonunit_mass_le I
  have hNonUnit : (∑ r ∈ V, ‖resErr I GoldbachGRHWindow.primeLog r‖ ^ 2) ≤ (Real.log (q : ℝ)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  simp_rw [← resErr_add]
  rw [GoldbachGRHWindow.additive_energy]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod q))) (p := IsUnit)]
  rw [mul_add, hUnit]
  have hrew : (q : ℝ) * ((1 / (q.totient : ℝ)) *
      (∑ χ : DirichletCharacter ℂ q,
        ‖(∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
          (if χ = 1 then (I.card : ℂ) else 0)‖ ^ 2)) =
      ((q : ℝ) / (q.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ q,
          ‖(∑ k ∈ I, GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
            (if χ = 1 then (I.card : ℂ) else 0)‖ ^ 2) := by ring
  rw [hrew]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hNonUnit (Nat.cast_nonneg q))

private theorem window_filter_eq_Icc (n h m : ℕ) :
    (Finset.range (n + 1)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m) =
      Finset.Icc (m + 1 - h) (min m n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
  omega

private theorem per_denominator_energy_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q H : ℕ) [NeZero q], 64 ≤ n → q ≤ n →
      let δ := (H : ℝ) / ((q : ℝ) * (n : ℝ))
      0 < δ → δ ≤ 1 / 24 → 1 ≤ ((n + 1 : ℕ) : ℝ) * δ →
      (∑ a : ZMod q, ∫ β in (-δ)..δ,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
        C * (H : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨Cp, hCp, hVar⟩ := prime_variance_discrete
  refine ⟨96 * (Cp + 3), by positivity, ?_⟩
  intro n q H _ hn hqn δ hδ hsmall hlarge
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h64 : (Real.exp 1) ^ (4 : ℕ) ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    rw [← Real.exp_nat_mul] at h64
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by norm_num at h64; linarith)
  let h : ℕ := ⌊1 / (12 * δ)⌋₊
  have hz : 0 < 12 * δ := by positivity
  have hrec : 2 ≤ 1 / (12 * δ) := (le_div_iff₀ hz).2 (by linarith)
  have hh : 1 ≤ h := le_trans (by decide : 1 ≤ 2) (Nat.le_floor (by simpa using hrec))
  have hhpos : 0 < h := by omega
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hhpos
  have hhlo : 1 / (24 * δ) ≤ (h : ℝ) := by
    have hfl := Nat.lt_floor_add_one (1 / (12 * δ))
    change 1 / (12 * δ) < (h : ℝ) + 1 at hfl
    have heq : 1 / (24 * δ) = (1 / (12 * δ)) / 2 := by ring
    rw [heq]
    linarith
  have hhhi : (h : ℝ) ≤ 1 / (12 * δ) := Nat.floor_le (by positivity)
  have hwidth : 6 * (h : ℝ) * δ ≤ 1 := by
    have h1 := (le_div_iff₀ hz).1 hhhi
    nlinarith
  have hhn : h ≤ n := by
    have h1 : (h : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 12 := by
      refine hhhi.trans ?_
      rw [div_le_div_iff₀ hz (by norm_num : (0 : ℝ) < 12)]
      nlinarith
    have h2 : (h : ℝ) ≤ (n : ℝ) := by push_cast at h1; linarith
    exact_mod_cast h2
  have hLow : (h : ℝ) ^ 2 / 4 *
      (∑ a : ZMod q, ∫ β in (-δ)..δ,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
      ∑ m ∈ Finset.range (n + 1 + h), ∑ a : ZMod q,
        ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a : ZMod q, ∑ m ∈ Finset.range (n + 1 + h),
            ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          GoldbachWindow.low_frequency_le (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) δ
            hhpos hδ.le hwidth
      _ = _ := Finset.sum_comm
  have hMovBound : (∑ m ∈ Finset.range (n + 1 + h), ∑ a : ZMod q,
        ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2) ≤
      (Cp + 3) * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    have hEachM (m : ℕ) :
        (∑ a : ZMod q,
          ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2) ≤
        ((q : ℝ) / (q.totient : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q,
            ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
                GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
              (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2) +
          (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
      simp_rw [GoldbachWindow.moving_eq_sum, window_filter_eq_Icc, GoldbachGRHAnalytic.errorCoeff]
      exact sum_additive_window_error_sq_avg_le (q := q) (Finset.Icc (m + 1 - h) (min m n))
    have hSumM := Finset.sum_le_sum fun m (_ : m ∈ Finset.range (n + 1 + h)) => hEachM m
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hSumM
    have hSwap : (∑ m ∈ Finset.range (n + 1 + h), ∑ χ : DirichletCharacter ℂ q,
        ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
            GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
          (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ q, ∑ m ∈ Finset.range (n + 1 + h),
        ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
            GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
          (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2 :=
      Finset.sum_comm
    rw [hSwap] at hSumM
    have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hPart1 : ((q : ℝ) / (q.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ q, ∑ m ∈ Finset.range (n + 1 + h),
          ‖(∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
              GoldbachGRHWindow.primeLog k * χ (k : ZMod q)) -
            (if χ = 1 then ((Finset.Icc (m + 1 - h) (min m n)).card : ℂ) else 0)‖ ^ 2) ≤
        Cp * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      calc
        _ ≤ ((q : ℝ) / (q.totient : ℝ)) *
              (∑ _χ : DirichletCharacter ℂ q, Cp * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
            exact hVar q n h χ hn hqn hh hhn
        _ = ((q : ℝ) / (q.totient : ℝ)) *
              ((q.totient : ℝ) * (Cp * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
        _ = Cp * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
            field_simp [hφ.ne']
    have hPart2 : ((n + 1 + h : ℕ) : ℝ) * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) ≤
        3 * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have hlogq : Real.log (q : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hqpos (by exact_mod_cast hqn)
      have hlogq2 : (Real.log (q : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg hqR) hlogq 2
        have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
          have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (Real.log (n : ℝ))]
        exact h1.trans h2
      have hnh : ((n + 1 + h : ℕ) : ℝ) ≤ 3 * (n : ℝ) * (h : ℝ) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have hhnR : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhn
        push_cast
        nlinarith
      calc
        ((n + 1 + h : ℕ) : ℝ) * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) ≤
            (3 * (n : ℝ) * (h : ℝ)) * ((q : ℝ) * (Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul hnh (mul_le_mul_of_nonneg_left hlogq2 hqpos.le) (by positivity) (by positivity)
        _ = 3 * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring
    linarith
  have hInv : 1 / (h : ℝ) ≤ 24 * δ := by
    rw [div_le_iff₀ hhR]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 24 * δ)).1 hhlo
    linarith
  have hComb := hLow.trans hMovBound
  have hDiv : (∑ a : ZMod q, ∫ β in (-δ)..δ,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
      (4 / (h : ℝ) ^ 2) * ((Cp + 3) * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left hComb (by positivity : (0 : ℝ) ≤ 4 / (h : ℝ) ^ 2)
    have hlhs : 4 / (h : ℝ) ^ 2 * ((h : ℝ) ^ 2 / 4 *
        (∑ a : ZMod q, ∫ β in (-δ)..δ,
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2)) =
        ∑ a : ZMod q, ∫ β in (-δ)..δ,
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2 := by
      field_simp [hhR.ne']
    linarith
  calc
    _ ≤ (4 / (h : ℝ) ^ 2) * ((Cp + 3) * (q : ℝ) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4) := hDiv
    _ = 4 * (Cp + 3) * (q : ℝ) * (n : ℝ) * (1 / (h : ℝ)) * (Real.log (n : ℝ)) ^ 4 := by
        field_simp [hhR.ne']
    _ ≤ 4 * (Cp + 3) * (q : ℝ) * (n : ℝ) * (24 * δ) * (Real.log (n : ℝ)) ^ 4 := by
        gcongr
    _ = 96 * (Cp + 3) * (H : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        dsimp [δ]
        field_simp [hqpos.ne', hnpos.ne']
        ring


end GoldbachFrontierSqrt

end GoldbachFrontierSqrtModulusArcBand

section GoldbachShortWindowSection

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace GoldbachShortWindow

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachGRHKernel (kernel mass kernel_continuous kernel_periodic kernel_eq_sum
  full_parseval mass_nonneg mass_mono mass_loss phase_nat)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)
open GoldbachWindow (poly)


/-! ### Subsection 5.2: Elementary Euler-product bounds on squarefree sums -/

theorem sum_telescoping_inv_mul_pred (Q : ℕ) :
    (∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 := by
  induction Q with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        have hexact : ∀ N : ℕ, 1 ≤ N →
            (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (N : ℝ) := by
          intro N
          induction N with
          | zero => intro h; omega
          | succ r ihr =>
            intro hr
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : 1 ≤ r := by omega
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hn : r + 1 ∉ Finset.Icc 2 r := by simp
              rw [hs, Finset.sum_insert hn, ihr hr1]
              have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
              have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hrR]
              ring
        rw [hexact (m + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

theorem sqfree_mult_sum_le_exp (Q : ℕ) (_hQ : 1 ≤ Q)
    (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p) :
    (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0,
      by simp⟩
  have hf_eq : (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) =
      ∑ d ∈ Finset.Icc 1 Q, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [f, hd0]
  rw [hf_eq]
  have hf_nonneg (d : ℕ) : 0 ≤ f d := by
    dsimp [f]
    split_ifs with h0 hs
    · exact le_rfl
    · exact Finset.prod_nonneg fun p _ => hc0 p
    · exact le_rfl
  have hf_mult : ArithmeticFunction.IsMultiplicative f := by
    refine ⟨by simp [f], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [f]
    have hsf : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
    simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsf.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
  let A : ArithmeticFunction ℝ := f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  let M := Q.factorial
  have hM : 0 < M := Nat.factorial_pos Q
  have hsub : Finset.Icc 1 Q ⊆ M.divisors := BandTail.prefixDiv Q
  have hprod := hA_mult.multiplicative_factorization A hM.ne'
  rw [hA_eq] at hprod
  have hApow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : A (p ^ k) = 1 + c p := by
    rw [hA_eq, Nat.sum_divisors_prime_pow hp]
    have hsplit : ∑ i ∈ Finset.range (k + 1), f (p ^ i) = f (p ^ 0) + f (p ^ 1) := by
      have h2 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        omega
      symm
      rw [show f (p ^ 0) + f (p ^ 1) = ∑ i ∈ ({0, 1} : Finset ℕ), f (p ^ i) by simp]
      refine Finset.sum_subset h2 fun i hi hnot => ?_
      have hi2 : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      have hns : ¬ Squarefree (p ^ i) := by
        intro hsf
        have hsq : p * p ∣ p ^ i := by
          rw [← pow_two]
          exact pow_dvd_pow p hi2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
      simp [f, hns]
    rw [hsplit]
    have hf0 : f (p ^ 0) = 1 := by simp [f]
    have hf1 : f (p ^ 1) = c p := by
      simp [f, hp.ne_zero, hp.squarefree, hp.primeFactors]
    rw [hf0, hf1]
  have hsupp_sub : M.factorization.support ⊆ (Finset.Icc 1 Q).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hdvd : p ∣ Q.factorial := Nat.dvd_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hle : p ≤ Q := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  calc
    (∑ d ∈ Finset.Icc 1 Q, f d) ≤ ∑ d ∈ M.divisors, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hf_nonneg d
    _ = ∏ p ∈ M.factorization.support, A (p ^ M.factorization p) := by
      rw [hprod, Finsupp.prod]
    _ = ∏ p ∈ M.factorization.support, (1 + c p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
      have hk : 1 ≤ M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact hApow p (M.factorization p) hprime hk
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (c p) := by
      refine Finset.prod_le_prod₀ (fun p _ => by linarith [hc0 p]) fun p _ => ?_
      linarith [Real.add_one_le_exp (c p)]
    _ = Real.exp (∑ p ∈ M.factorization.support, c p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) :=
      Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun p _ _ => hc0 p)

theorem sqfree_totient_eq_prod {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_prod_factorization hq.ne'
  have h2 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [h1, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac1 : q.factorization p = 1 := by
      have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
      have hle1 : q.factorization p ≤ 1 := by
        by_contra hgt
        have h2dvd : p * p ∣ q := by
          rw [← pow_two]
          exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans
            (Nat.ordProj_dvd q p)
        exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
      omega
    rw [hfac1]
    simp
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_sub hprime.pos, Nat.cast_one]

theorem sqfree_div_totient_eq_sum {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q : ℝ) / (q.totient : ℝ) =
      ∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0 := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then 1 / (d.totient : ℝ) else 0, by simp⟩
  have hg_mult : ArithmeticFunction.IsMultiplicative g := by
    refine ⟨by simp [g], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [g]
    have hsfm : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsfm.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.totient_mul hab, Nat.cast_mul]
      ring
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
  let A : ArithmeticFunction ℝ := g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hg_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, g d := ArithmeticFunction.coe_mul_zeta_apply
  have hprod := hA_mult.multiplicative_factorization A hq.ne'
  rw [hA_eq] at hprod
  have hrhs : (∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0) =
      ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [g, hd0]
  rw [hrhs, hprod, Finsupp.prod, Nat.support_factorization]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
  rw [hqprod, sqfree_totient_eq_prod hq hsf, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hfac1 : q.factorization p = 1 := by
    have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
    have hle1 : q.factorization p ≤ 1 := by
      by_contra hgt
      have h2dvd : p * p ∣ q := by
        rw [← pow_two]
        exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans (Nat.ordProj_dvd q p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
    omega
  rw [hfac1, pow_one, hA_eq, hprime.divisors, Finset.sum_pair hprime.ne_one.symm]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    linarith
  have hgp : g p = 1 / ((p : ℝ) - 1) := by
    simp only [g, ArithmeticFunction.coe_mk, hprime.ne_zero, ite_false, hprime.squarefree,
      ite_true, Nat.totient_prime hprime]
    rw [Nat.cast_sub hprime.pos, Nat.cast_one]
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1, hgp]
  field_simp [hp1]
  ring

theorem sum_sqfree_q_div_totient_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤ 3 * (Q : ℝ) := by
  let g : ℕ → ℝ := fun d => if Squarefree d then 1 / (d.totient : ℝ) else 0
  have hg0 (d : ℕ) : 0 ≤ g d := by dsimp [g]; split_ifs <;> positivity
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq0 := (Finset.mem_Icc.mp hq).1
    by_cases hsf : Squarefree q
    · rw [ite_eq_left hsf, sqfree_div_totient_eq_sum hq0 hsf]
    · rw [ite_eq_right hsf]
      exact Finset.sum_nonneg fun d _ => hg0 d
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d := by
    have hrew : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ v ∈ q.divisorsAntidiagonal, g v.1 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.sum_divisorsAntidiagonal (fun d _ => g d)]
    rw [hrew]
    let S := Finset.Icc 1 Q
    have hf (q : ℕ) (hq : q ∈ S) :
        q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      ext ab
      constructor
      · intro hab
        have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
            (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
            hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,
          (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
      · intro hh
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hh).2, by omega⟩
    calc
      (∑ q ∈ S, ∑ v ∈ q.divisorsAntidiagonal, g v.1)
          = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q), g v.1 :=
        Finset.sum_congr rfl fun q hq => by rw [hf q hq]
      _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ S), g v.1 :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ d ∈ S, ∑ k ∈ S.filter (fun k => d * k ∈ S), g d := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
      _ = ∑ d ∈ S, ((Q / d : ℕ) : ℝ) * g d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := (Finset.mem_Icc.mp hd).1
        have hkd : S.filter (fun k => d * k ∈ S) = Finset.Icc 1 (Q / d) := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk, _⟩, _, hdk⟩
            exact ⟨hk, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
          · rintro ⟨hk, hkx⟩
            exact ⟨⟨hk, hkx.trans (Nat.div_le_self _ _)⟩, Nat.mul_pos hd0 hk,
              by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
        rw [hkd, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs with h
    · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
      have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one this.le
    · exact le_rfl
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      g d / (d : ℝ) = if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    dsimp only [g]
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf]
      have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
        rw [Nat.cast_prod]
      have htot := sqfree_totient_eq_prod hd0 hsf
      rw [div_div, mul_comm (d.totient : ℝ) (d : ℝ), hdprod, htot, ← Finset.prod_mul_distrib,
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hQsum : (∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d) ≤
      (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self Q d)
    calc
      ((Q / d : ℕ) : ℝ) * g d ≤ ((Q : ℝ) / (d : ℝ)) * g d :=
        mul_le_mul_of_nonneg_right hdiv (hg0 d)
      _ = (Q : ℝ) * (g d / (d : ℝ)) := by ring
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 1 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ Finset.Icc 2 Q := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp h1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ p ∈ Finset.Icc 2 Q, c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hc0 p
      _ = ∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [c, (Finset.mem_Icc.mp hk).1]
      _ ≤ 1 := sum_telescoping_inv_mul_pred Q
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0)
        ≤ (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := (hstep1.trans_eq hswap).trans hQsum
    _ ≤ (Q : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ (Q : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_c) (Nat.cast_nonneg Q)
    _ ≤ (Q : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg Q)
    _ = 3 * (Q : ℝ) := by ring

theorem sum_sqfree_inv_totient_sq_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0) ≤ 8 := by
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / (((p : ℝ) - 1) ^ 2) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs <;> positivity
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      (if Squarefree d then 1 / ((d.totient : ℝ) ^ 2) else 0) =
        (if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf, sqfree_totient_eq_prod hd0 hsf,
        ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 2 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ insert 2 (Finset.Icc 3 Q) := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      have h2 := hpr.two_le
      have hle := (Finset.mem_Icc.mp h1).2
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : 2 ∉ Finset.Icc 3 Q := by simp
    have h3 : (∑ k ∈ Finset.Icc 3 Q, c k) ≤ 1 := by
      let ψ : ℕ → ℝ := fun j => (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1))
      calc
        (∑ k ∈ Finset.Icc 3 Q, c k)
            ≤ ∑ k ∈ Finset.Icc 3 Q, ψ (k - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          dsimp only [ψ]
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          simp only [c, show 2 ≤ k by omega, ite_true]
          have hpos : (0 : ℝ) < ((k : ℝ) - 1) * (((k : ℝ) - 1) - 1) := by nlinarith
          exact one_div_le_one_div_of_le hpos (by nlinarith)
        _ = ∑ j ∈ (Finset.Icc 3 Q).image (fun k => k - 1), ψ j := by
          symm
          refine Finset.sum_image ?_
          intro a ha b hb hab
          dsimp only at hab
          have ha3 := (Finset.mem_Icc.mp ha).1
          have hb3 := (Finset.mem_Icc.mp hb).1
          omega
        _ ≤ ∑ j ∈ Finset.Icc 2 Q, ψ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => ?_
          · intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            have : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := by nlinarith
            exact div_nonneg zero_le_one this.le
        _ ≤ 1 := sum_telescoping_inv_mul_pred Q
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ k ∈ insert 2 (Finset.Icc 3 Q), c k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hc0 k
      _ = c 2 + ∑ k ∈ Finset.Icc 3 Q, c k := Finset.sum_insert hnot2
      _ ≤ 1 + 1 := by
        have hc2 : c 2 = 1 := by norm_num [c]
        linarith
      _ = 2 := by norm_num
  have hexp2 : Real.exp 2 ≤ 8 := by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0)
        ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum_c
    _ ≤ 8 := hexp2

/-! ### Subsection 5.3: Farey dissection via sorted rationals in `[0, 1)` -/

theorem rat_div_nat_eq_mk {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)) = ⟨(a : ℤ), q, hq.ne', by simpa using hcop⟩ := by
  let r : ℚ := ⟨(a : ℤ), q, hq.ne', by simpa using hcop⟩
  simpa [r] using Rat.num_div_den r

theorem rat_div_nat_den {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)).den = q := by
  rw [rat_div_nat_eq_mk hq hcop]

theorem rat_div_nat_num {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)).num = (a : ℤ) := by
  rw [rat_div_nat_eq_mk hq hcop]

def fareyPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

def fareyRatSet (Q : ℕ) : Finset ℚ :=
  (fareyPairs Q).image (fun p => (p.2 : ℚ) / (p.1 : ℚ))

def fareyList (Q : ℕ) : List ℚ :=
  (fareyRatSet Q).sort (· ≤ ·)

theorem mem_fareyRatSet_iff {Q : ℕ} {r : ℚ} :
    r ∈ fareyRatSet Q ↔ 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hprod, hlt, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqI, _⟩ := Finset.mem_product.mp hprod
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
    have hqpos : (0 : ℚ) < p.1 := by exact_mod_cast hq1
    have hden : ((p.2 : ℚ) / (p.1 : ℚ)).den = p.1 := rat_div_nat_den hq1 hcop
    refine ⟨by positivity, (div_lt_one hqpos).2 (by exact_mod_cast hlt), by rw [hden]; exact hqQ⟩
  · rintro ⟨hr0, hr1, hdenQ⟩
    have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
    let a : ℕ := r.num.toNat
    let q : ℕ := r.den
    have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_nonneg
    have hqpos : 0 < q := r.den_pos
    have hcop : Nat.Coprime a q := by
      have hr := r.reduced
      have habs : r.num.natAbs = a := by omega
      rwa [habs] at hr
    have hr_eq : (a : ℚ) / (q : ℚ) = r := by
      have := Rat.num_div_den r
      rw [← this, ← haZ]
      simp [q]
    have ha_lt_q : a < q := by
      have hqR : (0 : ℚ) < q := by exact_mod_cast hqpos
      have : (a : ℚ) < (q : ℚ) := (div_lt_one hqR).1 (hr_eq.symm ▸ hr1)
      exact_mod_cast this
    have hp : (q, a) ∈ fareyPairs Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hdenQ⟩,
        Finset.mem_range.mpr (ha_lt_q.trans_le hdenQ)⟩, ha_lt_q, hcop⟩
    exact Finset.mem_image.mpr ⟨(q, a), hp, hr_eq⟩

theorem farey_bezout_successor {Q : ℕ} (hQ : 2 ≤ Q) {r : ℚ}
    (hr : r ∈ fareyRatSet Q) :
    ∃ w : ℚ, (w ∈ fareyRatSet Q ∨ w = 1) ∧ r < w ∧
      w.num * (r.den : ℤ) - r.num * (w.den : ℤ) = 1 ∧
      Q < r.den + w.den ∧ r.den + w.den ≤ 2 * Q ∧
      ∀ u : ℚ, (u ∈ fareyRatSet Q ∨ u = 1) → r < u → w ≤ u := by
  obtain ⟨hr0, hr1, hdenQ⟩ := mem_fareyRatSet_iff.mp hr
  let q : ℕ := r.den
  let a : ℕ := r.num.toNat
  have hqpos : 0 < q := r.den_pos
  have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  have hcop : Nat.Coprime a q := by
    have hred := r.reduced
    have : r.num.natAbs = a := by omega
    rwa [this] at hred
  have ha_lt_q : a < q := by
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hqpos
    have hreq : (a : ℚ) / (q : ℚ) = r := by
      rw [← Rat.num_div_den r, ← haZ]; simp [q]
    have : (a : ℚ) < (q : ℚ) := (div_lt_one hqQ).1 (hreq.symm ▸ hr1)
    exact_mod_cast this
  have hbez : (a : ℤ) * Nat.gcdA a q + (q : ℤ) * Nat.gcdB a q = 1 := by
    have h := Nat.gcd_eq_gcd_ab a q
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linarith
  let y₀ : ℤ := -Nat.gcdA a q
  let x₀ : ℤ := Nat.gcdB a q
  have hxy₀ : (q : ℤ) * x₀ - (a : ℤ) * y₀ = 1 := by dsimp [x₀, y₀]; linarith
  let t : ℤ := ((Q : ℤ) - y₀) / (q : ℤ)
  let y : ℤ := y₀ + t * (q : ℤ)
  let x : ℤ := x₀ + t * (a : ℤ)
  have hxy : (q : ℤ) * x - (a : ℤ) * y = 1 := by dsimp [x, y]; linarith
  have hmod_nonneg : 0 ≤ ((Q : ℤ) - y₀) % (q : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hqpos.ne')
  have hmod_lt : ((Q : ℤ) - y₀) % (q : ℤ) < (q : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hqpos)
  have hQy : (Q : ℤ) - y = ((Q : ℤ) - y₀) % (q : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod ((Q : ℤ) - y₀) (q : ℤ)
    dsimp [y, t]
    linarith
  have hy_le : y ≤ Q := by linarith
  have hy_gt : (Q : ℤ) - (q : ℤ) < y := by linarith
  have hy_pos : 0 < y := by
    have hqQ : (q : ℤ) ≤ Q := by exact_mod_cast hdenQ
    linarith
  have hx_pos : 0 < x := by
    have h1 : 1 ≤ (q : ℤ) * x := by nlinarith
    nlinarith
  have hx_le_y : x ≤ y := by
    have haq : (a : ℤ) + 1 ≤ (q : ℤ) := by omega
    have : (q : ℤ) * x ≤ (q : ℤ) * y := by nlinarith
    nlinarith
  let yN : ℕ := y.toNat
  let xN : ℕ := x.toNat
  have hyN : (yN : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
  have hxN : (xN : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
  have hcopXY : Nat.Coprime xN yN := by
    refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
    have h1 : (p : ℤ) ∣ (x : ℤ) := by rw [← hxN]; exact_mod_cast hpx
    have h2 : (p : ℤ) ∣ (y : ℤ) := by rw [← hyN]; exact_mod_cast hpy
    have h3 : (p : ℤ) ∣ (q : ℤ) * x - (a : ℤ) * y := dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    rw [hxy] at h3
    have hp1 : p ∣ 1 := by exact_mod_cast h3
    exact hp.not_dvd_one hp1
  let w : ℚ := Rat.mk' (xN : ℤ) yN (by omega) (by simpa using hcopXY)
  have hw_num : w.num = x := by simp [w, hxN]
  have hw_den : w.den = yN := rfl
  have hw_eq : w = (x : ℚ) / (y : ℚ) := by
    have hyQ : (yN : ℚ) = (y : ℚ) := by exact_mod_cast hyN
    rw [← Rat.num_div_den w, hw_num, hw_den, hyQ]
  have hr_eq : r = (a : ℚ) / (q : ℚ) := by
    rw [← Rat.num_div_den r, ← haZ]; simp [q]
  have hr_lt_w : r < w := by
    rw [hr_eq, hw_eq, div_lt_div_iff₀ (by exact_mod_cast hqpos) (by exact_mod_cast hy_pos)]
    have hxyQ : (q : ℚ) * (x : ℚ) - (a : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hxy
    linarith
  have hw_mem : w ∈ fareyRatSet Q ∨ w = 1 := by
    by_cases hxyeq : x = y
    · right
      rw [hw_eq, hxyeq, div_self (by exact_mod_cast hy_pos.ne')]
    · left
      refine mem_fareyRatSet_iff.mpr ⟨?_, ?_, ?_⟩
      · rw [hw_eq]; exact div_nonneg (by exact_mod_cast hx_pos.le) (by exact_mod_cast hy_pos.le)
      · rw [hw_eq, div_lt_one (by exact_mod_cast hy_pos)]
        exact_mod_cast (show x < y by omega)
      · rw [hw_den]; omega
  refine ⟨w, hw_mem, hr_lt_w, ?_, ?_, ?_, ?_⟩
  · rw [hw_num, hw_den, ← haZ, hyN]; change x * (q : ℤ) - (a : ℤ) * y = 1; linarith
  · rw [hw_den]; omega
  · rw [hw_den]; omega
  · intro u hu hru
    by_contra hlt
    push Not at hlt
    have hu_den_le : u.den ≤ Q := by
      rcases hu with huF | rfl
      · exact (mem_fareyRatSet_iff.mp huF).2.2
      · simp; omega
    have hu_den_pos : (0 : ℤ) < u.den := by exact_mod_cast u.den_pos
    have h1 : 1 ≤ u.num * (q : ℤ) - (a : ℤ) * (u.den : ℤ) := by
      have hru' : ((a : ℚ) / (q : ℚ)) < (u.num : ℚ) / (u.den : ℚ) := by
        rw [← hr_eq, Rat.num_div_den]; exact hru
      have hmul := (div_lt_div_iff₀ (by exact_mod_cast hqpos) (by exact_mod_cast u.den_pos)).1 hru'
      have hZ : (a : ℤ) * (u.den : ℤ) < u.num * (q : ℤ) := by exact_mod_cast hmul
      omega
    have h2 : 1 ≤ x * (u.den : ℤ) - u.num * y := by
      have huw' : (u.num : ℚ) / (u.den : ℚ) < (x : ℚ) / (y : ℚ) := by
        rw [Rat.num_div_den, ← hw_eq]; exact hlt
      have hmul := (div_lt_div_iff₀ (by exact_mod_cast u.den_pos) (by exact_mod_cast hy_pos)).1 huw'
      have hZ : u.num * y < x * (u.den : ℤ) := by exact_mod_cast hmul
      omega
    have hid : (u.den : ℤ) =
        (q : ℤ) * (x * (u.den : ℤ) - u.num * y) + y * (u.num * (q : ℤ) - (a : ℤ) * (u.den : ℤ)) := by
      linear_combination (u.den : ℤ) * hxy.symm
    have hbig : (q : ℤ) + y ≤ (u.den : ℤ) := by nlinarith
    have : (u.den : ℤ) ≤ Q := by exact_mod_cast hu_den_le
    linarith

def fareyExt (Q : ℕ) (k : ℕ) : ℚ :=
  if h : k < (fareyList Q).length then (fareyList Q)[k] else 1

theorem fareyList_pairwise_lt (Q : ℕ) : (fareyList Q).Pairwise (· < ·) := by
  have hle : (fareyList Q).Pairwise (· ≤ ·) := Finset.pairwise_sort (fareyRatSet Q) (· ≤ ·)
  have hnd : (fareyList Q).Nodup := Finset.sort_nodup (fareyRatSet Q) (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem fareyList_strictMono (Q : ℕ) {i j : ℕ}
    (hi : i < (fareyList Q).length) (hj : j < (fareyList Q).length) (hij : i < j) :
    (fareyList Q)[i] < (fareyList Q)[j] :=
  List.pairwise_iff_getElem.mp (fareyList_pairwise_lt Q) i j hi hj hij

theorem fareyList_nonempty {Q : ℕ} (hQ : 2 ≤ Q) : 0 < (fareyList Q).length := by
  have h0 : (0 : ℚ) ∈ fareyRatSet Q := mem_fareyRatSet_iff.mpr ⟨le_rfl, zero_lt_one, by simp; omega⟩
  have hmem : (0 : ℚ) ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr h0
  exact List.length_pos_of_mem hmem

theorem fareyExt_zero {Q : ℕ} (hQ : 2 ≤ Q) : fareyExt Q 0 = 0 := by
  have hlen := fareyList_nonempty hQ
  simp only [fareyExt, hlen, dite_true]
  have h0mem : (0 : ℚ) ∈ fareyList Q :=
    (Finset.mem_sort (· ≤ ·)).mpr (mem_fareyRatSet_iff.mpr ⟨le_rfl, zero_lt_one, by simp; omega⟩)
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h0mem
  have hmem0 : (fareyList Q)[0] ∈ fareyRatSet Q :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
  have hge0 : 0 ≤ (fareyList Q)[0] := (mem_fareyRatSet_iff.mp hmem0).1
  by_cases hk0 : k = 0
  · subst hk0; exact hkeq
  · have hlt := fareyList_strictMono Q hlen hk (by omega)
    linarith

theorem fareyExt_step {Q : ℕ} (hQ : 2 ≤ Q) {k : ℕ} (hk : k < (fareyList Q).length) :
    let r := fareyExt Q k
    let r' := fareyExt Q (k + 1)
    r < r' ∧ r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 ∧
      Q < r.den + r'.den ∧ r.den + r'.den ≤ 2 * Q := by
  have hr_mem : fareyExt Q k ∈ fareyRatSet Q := by
    simp only [fareyExt, hk, dite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  obtain ⟨w, hw_mem, hr_lt_w, hdet, hsum_gt, hsum_le, hmin⟩ := farey_bezout_successor hQ hr_mem
  have hr'_eq : fareyExt Q (k + 1) = w := by
    by_cases hk1 : k + 1 < (fareyList Q).length
    · have hr'_mem : fareyExt Q (k + 1) ∈ fareyRatSet Q := by
        simp only [fareyExt, hk1, dite_true]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk1)
      have hr_lt_r' : fareyExt Q k < fareyExt Q (k + 1) := by
        simp only [fareyExt, hk, hk1, dite_true]
        exact fareyList_strictMono Q hk hk1 (Nat.lt_succ_self k)
      have hw_le_r' : w ≤ fareyExt Q (k + 1) := hmin _ (Or.inl hr'_mem) hr_lt_r'
      have hr'_le_w : fareyExt Q (k + 1) ≤ w := by
        rcases hw_mem with hwF | rfl
        · have hwL : w ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hwF
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwL
          have hkj : k < j := by
            by_contra hle
            push Not at hle
            rcases hle.eq_or_lt with rfl | hjk
            · simp only [fareyExt, hk, dite_true] at hr_lt_w
              linarith
            · have := fareyList_strictMono Q hj hk hjk
              simp only [fareyExt, hk, dite_true] at hr_lt_w
              linarith
          have hk1j : k + 1 ≤ j := hkj
          rcases hk1j.eq_or_lt with rfl | hlt
          · simp only [fareyExt, hk1, dite_true, hjeq, le_rfl]
          · simp only [fareyExt, hk1, dite_true, ← hjeq]
            exact (fareyList_strictMono Q hk1 hj hlt).le
        · exact (mem_fareyRatSet_iff.mp hr'_mem).2.1.le
      exact le_antisymm hr'_le_w hw_le_r'
    · have hk_last : k + 1 = (fareyList Q).length := by omega
      have hr'_val : fareyExt Q (k + 1) = 1 := by simp [fareyExt, hk1]
      rw [hr'_val]
      rcases hw_mem with hwF | rfl
      · exfalso
        have hwL : w ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hwF
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwL
        have hjk : j ≤ k := by omega
        rcases hjk.eq_or_lt with rfl | hlt
        · simp only [fareyExt, hk, dite_true] at hr_lt_w; linarith
        · have := fareyList_strictMono Q hj hk hlt
          simp only [fareyExt, hk, dite_true] at hr_lt_w; linarith
      · rfl
  simp only [hr'_eq]
  exact ⟨hr_lt_w, hdet, hsum_gt, hsum_le⟩

theorem fareyExt_one {Q : ℕ} (hQ : 2 ≤ Q) : fareyExt Q 1 = 1 / (Q : ℚ) := by
  have hlen := fareyList_nonempty hQ
  obtain ⟨hlt, hdet, hgt, hle⟩ := fareyExt_step hQ hlen
  rw [fareyExt_zero hQ] at hlt hdet hgt hle
  simp only [zero_add, Rat.num_zero, Rat.den_zero, zero_mul, sub_zero] at hdet hgt hle
  have hnum1 : (fareyExt Q 1).num = 1 := by omega
  have hdenQ : (fareyExt Q 1).den = Q := by
    have hden_le : (fareyExt Q 1).den ≤ Q := by
      by_cases h1 : 1 < (fareyList Q).length
      · have hm : fareyExt Q 1 ∈ fareyRatSet Q := by
          simp only [fareyExt, h1, dite_true]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
        exact (mem_fareyRatSet_iff.mp hm).2.2
      · simp [fareyExt, h1]; omega
    omega
  rw [← Rat.num_div_den (fareyExt Q 1), hnum1, hdenQ]
  simp

theorem fareyExt_last {Q : ℕ} (hQ : 2 ≤ Q) :
    fareyExt Q ((fareyList Q).length - 1) = ((Q - 1 : ℕ) : ℚ) / (Q : ℚ) := by
  have hlen := fareyList_nonempty hQ
  let k := (fareyList Q).length - 1
  have hk : k < (fareyList Q).length := by omega
  have hk1 : k + 1 = (fareyList Q).length := by omega
  obtain ⟨_, hdet, hgt, _⟩ := fareyExt_step hQ hk
  have hr' : fareyExt Q (k + 1) = 1 := by simp [fareyExt, hk1]
  rw [hr'] at hdet hgt
  simp only [Rat.num_one, Rat.den_one, one_mul] at hdet hgt
  have hmem : fareyExt Q k ∈ fareyRatSet Q := by
    simp only [fareyExt, hk, dite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hden_le : (fareyExt Q k).den ≤ Q := (mem_fareyRatSet_iff.mp hmem).2.2
  have hdenQ : (fareyExt Q k).den = Q := by omega
  have hnumQ : (fareyExt Q k).num = (Q : ℤ) - 1 := by omega
  rw [← Rat.num_div_den (fareyExt Q k), hnumQ, hdenQ]
  have : ((Q - 1 : ℕ) : ℚ) = (Q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
  rw [this]; push_cast; rfl

noncomputable def fareyPt (Q : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then -(1 : ℝ) / ((Q : ℝ) + 1)
  else
    let r₁ := fareyExt Q (k - 1)
    let r₂ := fareyExt Q k
    ((r₁.num + r₂.num : ℤ) : ℝ) / ((r₁.den + r₂.den : ℕ) : ℝ)

theorem fareyPt_end {Q : ℕ} (hQ : 2 ≤ Q) :
    fareyPt Q (fareyList Q).length = fareyPt Q 0 + 1 := by
  have hlen := fareyList_nonempty hQ
  have hne : (fareyList Q).length ≠ 0 := hlen.ne'
  simp only [fareyPt, hne, ite_false, ite_true]
  have hlast := fareyExt_last hQ
  have hend : fareyExt Q (fareyList Q).length = 1 := by simp [fareyExt]
  rw [hend, hlast]
  have hcop : Nat.Coprime (Q - 1) Q := by
    have : Nat.Coprime (Q - 1) ((Q - 1) + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at this
  rw [rat_div_nat_num (by omega : 0 < Q) hcop, rat_div_nat_den (by omega : 0 < Q) hcop]
  simp only [Rat.num_one, Rat.den_one]
  have hQ1 : ((Q : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
  field_simp [hQ1]
  ring

theorem fareyPt_bounds {Q : ℕ} (hQ : 2 ≤ Q) {k : ℕ} (hk : k < (fareyList Q).length) :
    let r := fareyExt Q k
    let c : ℝ := (r : ℝ)
    let β₁ : ℝ := c - fareyPt Q k
    let β₂ : ℝ := fareyPt Q (k + 1) - c
    (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₁ ∧ β₁ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) ∧
    (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₂ ∧ β₂ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
  intro r c β₁ β₂
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr_den_pos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hc_eq : c = (r.num : ℝ) / (r.den : ℝ) := by
    dsimp [c]; rw [Rat.cast_def]
  have hright : (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₂ ∧
      β₂ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
    obtain ⟨_, hdet, hgt, hle⟩ := fareyExt_step hQ hk
    let r' := fareyExt Q (k + 1)
    have hsum_pos : (0 : ℝ) < (r.den : ℝ) + (r'.den : ℝ) := by positivity
    have hβ₂_eq : β₂ = 1 / ((r.den : ℝ) * ((r.den : ℝ) + (r'.den : ℝ))) := by
      dsimp only [β₂, fareyPt]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hc_eq]
      change ((r.num + r'.num : ℤ) : ℝ) / ((r.den + r'.den : ℕ) : ℝ) - (r.num : ℝ) / (r.den : ℝ) = _
      have hdetR : (r'.num : ℝ) * (r.den : ℝ) - (r.num : ℝ) * (r'.den : ℝ) = 1 := by
        exact_mod_cast hdet
      push_cast
      field_simp [hr_den_pos.ne', hsum_pos.ne']
      linarith
    rw [hβ₂_eq]
    have hgtR : (Q : ℝ) ≤ (r.den : ℝ) + (r'.den : ℝ) := by exact_mod_cast hgt.le
    have hleR : (r.den : ℝ) + (r'.den : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hle
    constructor
    · refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    · refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
  have hleft : (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₁ ∧
      β₁ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hr0 : r = 0 := fareyExt_zero hQ
      have hden1 : (r.den : ℝ) = 1 := by simp [hr0]
      have hβ₁ : β₁ = 1 / ((Q : ℝ) + 1) := by
        dsimp only [β₁, c, fareyPt]
        simp [hr0]
        ring
      rw [hβ₁, hden1]
      constructor
      · refine one_div_le_one_div_of_le (by positivity) (by linarith)
      · refine one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hkprev : k - 1 < (fareyList Q).length := by omega
      have hsucc : k - 1 + 1 = k := by omega
      obtain ⟨_, hdet, hgt, hle⟩ := fareyExt_step hQ hkprev
      rw [hsucc] at hdet hgt hle
      let r₀ := fareyExt Q (k - 1)
      have hsum_pos : (0 : ℝ) < (r₀.den : ℝ) + (r.den : ℝ) := by positivity
      have hβ₁_eq : β₁ = 1 / ((r.den : ℝ) * ((r₀.den : ℝ) + (r.den : ℝ))) := by
        dsimp only [β₁, fareyPt]
        simp only [hk0, ite_false]
        rw [hc_eq]
        change (r.num : ℝ) / (r.den : ℝ) - ((r₀.num + r.num : ℤ) : ℝ) / ((r₀.den + r.den : ℕ) : ℝ) = _
        have hdetR : (r.num : ℝ) * (r₀.den : ℝ) - (r₀.num : ℝ) * (r.den : ℝ) = 1 := by
          exact_mod_cast hdet
        push_cast
        field_simp [hr_den_pos.ne', hsum_pos.ne']
        linarith
      rw [hβ₁_eq]
      have hgtR : (Q : ℝ) ≤ (r₀.den : ℝ) + (r.den : ℝ) := by exact_mod_cast hgt.le
      have hleR : (r₀.den : ℝ) + (r.den : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hle
      constructor
      · refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      · refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
  exact ⟨hleft.1, hleft.2, hright.1, hright.2⟩

theorem farey_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℕ} (hQ : 2 ≤ Q) {F : ℝ → E} (hF : Continuous F) :
    (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), F t) =
      ∑ k ∈ Finset.range (fareyList Q).length, ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), F t := by
  rw [← fareyPt_end hQ]
  have htel : ∀ m : ℕ, (∫ t in (fareyPt Q 0)..(fareyPt Q m), F t) =
      ∑ k ∈ Finset.range m, ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), F t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  exact htel (fareyList Q).length

theorem farey_sum_reindex {β : Type*} [AddCommMonoid β] (Q : ℕ) (f : ℚ → β) :
    (∑ k ∈ Finset.range (fareyList Q).length, f (fareyExt Q k)) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f ((a : ℚ) / (q : ℚ)) := by
  have h1 : (∑ k ∈ Finset.range (fareyList Q).length, f (fareyExt Q k)) =
      ∑ r ∈ fareyRatSet Q, f r := by
    refine Finset.sum_bij (fun k _ => fareyExt Q k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [fareyExt, hk', dite_true]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk')
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      simp only [fareyExt, hi', hj', dite_true] at hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (fareyList_strictMono Q hi' hj' hlt).ne
      · exact heq
      · exact absurd hij.symm (fareyList_strictMono Q hj' hi' hgt).ne
    · intro r hr
      have hmem : r ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨k, Finset.mem_range.mpr hk, by simp [fareyExt, hk]⟩
  rw [h1]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℚ) / (p.1 : ℚ)) (↑(fareyPairs Q) : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    obtain ⟨hpP, hplt, hpcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqlt, hqcop⟩ := Finset.mem_filter.mp hq
    have hp1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpP).1).1
    have hq1 : 0 < q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hqP).1).1
    have hmul : (p.2 : ℚ) * (q.1 : ℚ) = (q.2 : ℚ) * (p.1 : ℚ) :=
      (div_eq_div_iff (by exact_mod_cast hp1.ne') (by exact_mod_cast hq1.ne')).1 heq
    have hN : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast hmul
    have hd1 : p.1 ∣ q.1 := hpcop.symm.dvd_of_dvd_mul_left ⟨q.2, by linarith⟩
    have hd2 : q.1 ∣ p.1 := hqcop.symm.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
    have h1eq : p.1 = q.1 := Nat.dvd_antisymm hd1 hd2
    have h2eq : p.2 = q.2 := by
      rw [h1eq] at hN
      exact Nat.eq_of_mul_eq_mul_right hq1 hN
    exact Prod.ext h1eq h2eq
  rw [fareyRatSet, Finset.sum_image hinj]
  have hpair : (∑ p ∈ fareyPairs Q, f ((p.2 : ℚ) / (p.1 : ℚ))) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f ((a : ℚ) / (q : ℚ)) := by
    unfold fareyPairs
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    rw [Finset.sum_filter]
    have hsub : Finset.range q ⊆ Finset.range Q := Finset.range_mono hqQ
    have hcongr : (∑ a ∈ Finset.range q, if a.Coprime q then f ((a : ℚ) / (q : ℚ)) else 0) =
        ∑ a ∈ Finset.range q, if a < q ∧ a.Coprime q then f ((a : ℚ) / (q : ℚ)) else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_range.mp ha]
    rw [hcongr]
    symm
    refine Finset.sum_subset hsub ?_
    intro a _ hnot
    have haq : ¬ a < q := by simpa [Finset.mem_range] using hnot
    simp [haq]
  exact hpair

/-! ### Subsection 5.4: Elementary Cauchy-Schwarz and FTC Sobolev-Parseval bound -/

theorem intervalIntegral_cauchy_schwarz {u v : ℝ} (huv : u ≤ v)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in u..v, f t * g t) ^ 2 ≤ (∫ t in u..v, f t ^ 2) * (∫ t in u..v, g t ^ 2) := by
  let A := ∫ t in u..v, f t ^ 2
  let B := ∫ t in u..v, f t * g t
  let C := ∫ t in u..v, g t ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg (f t)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg huv fun t _ => mul_nonneg (hf0 t) (hg0 t)
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg (g t)
  have hquad (s : ℝ) : 0 ≤ s ^ 2 * A - 2 * s * B + C := by
    have hnon : 0 ≤ ∫ t in u..v, (s * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg _
    have hexp : (fun t => (s * f t - g t) ^ 2) =
        (fun t => (s ^ 2 * f t ^ 2 - 2 * s * (f t * g t)) + g t ^ 2) := by
      funext t; ring
    have hc1 : Continuous (fun t => s ^ 2 * f t ^ 2) := continuous_const.mul (hf.pow 2)
    have hc2 : Continuous (fun t => 2 * s * (f t * g t)) := continuous_const.mul (hf.mul hg)
    have hc12 : Continuous (fun t => s ^ 2 * f t ^ 2 - 2 * s * (f t * g t)) := hc1.sub hc2
    have hc3 : Continuous (fun t => g t ^ 2) := hg.pow 2
    rw [hexp,
      intervalIntegral.integral_add (hc12.intervalIntegrable u v) (hc3.intervalIntegrable u v),
      intervalIntegral.integral_sub (hc1.intervalIntegrable u v) (hc2.intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnon
    exact hnon
  change B ^ 2 ≤ A * C
  by_cases hA : A = 0
  · have hB_eq : B = 0 := by
      by_contra hBne
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBne)
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
      linarith
    rw [hB_eq, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad (B / A)
    have hmul := mul_nonneg hApos.le hq
    have hrew : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']
      ring
    linarith

theorem hasDerivAt_norm_sq_complex {g g' : ℝ → ℂ} {t : ℝ}
    (hg : HasDerivAt g (g' t) t) :
    HasDerivAt (fun x => ‖g x‖ ^ 2) (2 * ((g t).re * (g' t).re + (g t).im * (g' t).im)) t := by
  have hre : HasDerivAt (fun x => (g x).re) (g' t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun x => (g x).im) (g' t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hsq : (fun x => ‖g x‖ ^ 2) = fun x => (g x).re ^ 2 + (g x).im ^ 2 := by
    funext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  ring

theorem ftc_pointwise_sq_le {g g' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg'c : Continuous g')
    {u v : ℝ} (huv : u < v) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    ‖g x‖ ^ 2 ≤ (1 / (v - u)) * (∫ t in u..v, ‖g t‖ ^ 2) +
      2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let φ (t : ℝ) : ℝ := ‖g t‖ ^ 2
  let φ' (t : ℝ) : ℝ := 2 * ((g t).re * (g' t).re + (g t).im * (g' t).im)
  have hφ'c : Continuous φ' := by
    dsimp [φ']
    exact continuous_const.mul
      (((Complex.continuous_re.comp hgc).mul (Complex.continuous_re.comp hg'c)).add
        ((Complex.continuous_im.comp hgc).mul (Complex.continuous_im.comp hg'c)))
  have hφ'_abs (t : ℝ) : |φ' t| ≤ 2 * (‖g t‖ * ‖g' t‖) := by
    dsimp [φ']
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsq : ((g t).re * (g' t).re + (g t).im * (g' t).im) ^ 2 ≤
        (‖g t‖ * ‖g' t‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      nlinarith [sq_nonneg ((g t).re * (g' t).im - (g t).im * (g' t).re)]
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdiff (y : ℝ) (hy : y ∈ Set.Icc u v) :
      φ x ≤ φ y + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
    have hftc : ∫ t in y..x, φ' t = φ x - φ y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_norm_sq_complex (hg t)) (hφ'c.intervalIntegrable y x)
    have h2int : ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) = 2 * ∫ t in u..v, ‖g t‖ * ‖g' t‖ :=
      intervalIntegral.integral_const_mul 2 _
    have hnonneg : ∀ t, 0 ≤ 2 * (‖g t‖ * ‖g' t‖) := fun t => by positivity
    have hcont2 : Continuous (fun t => 2 * (‖g t‖ * ‖g' t‖)) :=
      continuous_const.mul (hgc.norm.mul hg'c.norm)
    have hbound : φ x - φ y ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) := by
      by_cases hyx : y ≤ x
      · rw [← hftc]
        calc
          (∫ t in y..x, φ' t) ≤ ∫ t in y..x, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_on hyx (hφ'c.intervalIntegrable y x)
              (hcont2.intervalIntegrable y x) fun t _ => (le_abs_self _).trans (hφ'_abs t)
          _ ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_interval hy.1 hyx hx.2
              (Filter.Eventually.of_forall hnonneg) (hcont2.intervalIntegrable u v)
      · have hxy : x ≤ y := le_of_not_ge hyx
        rw [← hftc, intervalIntegral.integral_symm x y]
        calc
          -(∫ t in x..y, φ' t) = ∫ t in x..y, -φ' t := (intervalIntegral.integral_neg).symm
          _ ≤ ∫ t in x..y, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_on hxy (hφ'c.neg.intervalIntegrable x y)
              (hcont2.intervalIntegrable x y) fun t _ => (neg_le_abs _).trans (hφ'_abs t)
          _ ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_interval hx.1 hxy hy.2
              (Filter.Eventually.of_forall hnonneg) (hcont2.intervalIntegrable u v)
    linarith
  have hφc : Continuous φ := hgc.norm.pow 2
  have hφc_add : Continuous (fun y => φ y + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖)) :=
    hφc.add continuous_const
  have hint := intervalIntegral.integral_mono_on huv.le
    (continuous_const.intervalIntegrable (μ := volume) u v)
    (hφc_add.intervalIntegrable (μ := volume) u v)
    (fun y hy => hdiff y hy)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hφc.intervalIntegrable (μ := volume) u v)
      (continuous_const.intervalIntegrable (μ := volume) u v),
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hdiv := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hvu.le)
  have hL : (v - u)⁻¹ * ((v - u) * φ x) = φ x := by field_simp [hvu.ne']
  have hR : (v - u)⁻¹ * ((∫ t in u..v, φ t) + (v - u) * (2 * ∫ t in u..v, ‖g t‖ * ‖g' t‖)) =
      (1 / (v - u)) * (∫ t in u..v, φ t) + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
    field_simp [hvu.ne']
  change φ x ≤ (1 / (v - u)) * (∫ t in u..v, φ t) + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖)
  linarith

theorem short_window_sobolev_envelope {X H Q : ℕ} (hH : 1 ≤ H) (hQ : 2 ≤ Q)
    (hQsq : Q ^ 2 ≤ H) {E : Finset ℕ} (hE : E ⊆ Finset.Icc (X - H) X) :
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k < (fareyList Q).length, ∀ t ∈ Set.Icc (fareyPt Q k) (fareyPt Q (k + 1)),
        ‖K t‖ ≤ M k) ∧
      (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) ≤ 17 * (H : ℝ) * (E.card : ℝ) := by
  intro K
  let g : ℝ → ℂ := fun t => ∑ n ∈ E, phase (((n - (X - H) : ℕ) : ℝ) * t)
  let g' : ℝ → ℂ := fun t =>
    ∑ n ∈ E, (((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      phase (((n - (X - H) : ℕ) : ℝ) * t)
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have heach (n : ℕ) : HasDerivAt (fun x : ℝ => phase (((n - (X - H) : ℕ) : ℝ) * x))
        ((((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          phase (((n - (X - H) : ℕ) : ℝ) * t)) t := by
      let c : ℂ := ((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
      have hfun : (fun x : ℝ => phase (((n - (X - H) : ℕ) : ℝ) * x)) =
          fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
        funext x; unfold phase; dsimp [c]; congr 1; push_cast; ring
      rw [hfun]
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa [mul_one] using hof.const_mul c
      convert hlin.cexp using 1
      rw [mul_comm]
      unfold phase
      dsimp only [c]
      congr 2
      push_cast; ring
    have hsum : ∀ s : Finset ℕ,
        HasDerivAt (fun x : ℝ => ∑ n ∈ s, phase (((n - (X - H) : ℕ) : ℝ) * x))
          (∑ n ∈ s, (((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            phase (((n - (X - H) : ℕ) : ℝ) * t)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const t (0 : ℂ)
      | insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (heach a).add ih
    exact hsum E
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
  have hg'c : Continuous g' := by
    unfold g' phase
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (by fun_prop)
  have hK_norm (t : ℝ) : ‖K t‖ = ‖g t‖ := by
    have hphase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
      unfold phase
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hEq : K t = phase (-((X - H : ℕ) : ℝ) * t) * conj (g t) := by
      dsimp only [K, g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hge : X - H ≤ n := (Finset.mem_Icc.mp (hE hn)).1
      rw [hphase_conj, ← phase_add]
      congr 1
      have hsub : ((n - (X - H) : ℕ) : ℝ) = (n : ℝ) - ((X - H : ℕ) : ℝ) := Nat.cast_sub hge
      rw [hsub]; ring
    rw [hEq, norm_mul, Complex.norm_conj]
    have hunit : ‖phase (-((X - H : ℕ) : ℝ) * t)‖ = 1 := by
      unfold phase
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, one_mul]
  let V (k : ℕ) : ℝ :=
    (1 / (fareyPt Q (k + 1) - fareyPt Q k)) * (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2) +
      2 * (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ * ‖g' t‖)
  let M (k : ℕ) : ℝ := Real.sqrt (max (V k) 0)
  refine ⟨M, fun k => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro k hk t ht
    obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
    have hlen_pos : 0 < fareyPt Q (k + 1) - fareyPt Q k := by
      have h1 : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos
        positivity
      linarith
    have hpt := ftc_pointwise_sq_le hg_deriv hg'c (sub_pos.mp hlen_pos) ht
    have hsq : ‖K t‖ ^ 2 ≤ M k ^ 2 := by
      rw [hK_norm, Real.sq_sqrt (le_max_right _ _)]
      exact hpt.trans (le_max_left _ _)
    have hle : |‖K t‖| ≤ |M k| := sq_le_sq.mp hsq
    have hMk0 : 0 ≤ M k := Real.sqrt_nonneg _
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hMk0] at hle
  · have hVnonneg (k : ℕ) (hk : k < (fareyList Q).length) : 0 ≤ V k := by
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
      have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos; positivity
      have hle : fareyPt Q k ≤ fareyPt Q (k + 1) := by linarith
      have h1 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ * ‖g' t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (by linarith)) h1)
        (mul_nonneg (by norm_num) h2)
    have hwidth (k : ℕ) (hk : k < (fareyList Q).length) :
        1 / (fareyPt Q (k + 1) - fareyPt Q k) ≤ (Q : ℝ) ^ 2 := by
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
      have hden_le : ((fareyExt Q k).den : ℝ) ≤ (Q : ℝ) := by
        have hm : fareyExt Q k ∈ fareyRatSet Q := by
          simp only [fareyExt, hk, dite_true]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
        exact_mod_cast (mem_fareyRatSet_iff.mp hm).2.2
      have hden_pos : (0 : ℝ) < (fareyExt Q k).den := by exact_mod_cast (fareyExt Q k).den_pos
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      have hinv : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ fareyPt Q (k + 1) - fareyPt Q k := by
        have h1 : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ 1 / (((fareyExt Q k).den : ℝ) * (Q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2 : 1 / (((fareyExt Q k).den : ℝ) * (Q : ℝ)) =
            1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) +
            1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by ring
        linarith
      exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) hinv)).2
        (by have := mul_le_mul_of_nonneg_left hinv (sq_nonneg (Q : ℝ)); field_simp [hQpos.ne'] at this; linarith)
    have hsum_le : (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) ≤
        (Q : ℝ) ^ 2 * (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ ^ 2) +
          2 * (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ * ‖g' t‖) := by
      have hsp1 := farey_integral_split hQ (F := fun t => ‖g t‖ ^ 2) (hgc.norm.pow 2)
      have hsp2 := farey_integral_split hQ (F := fun t => ‖g t‖ * ‖g' t‖) (hgc.norm.mul hg'c.norm)
      rw [hsp1, hsp2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hMk : M k ^ 2 = V k := by
        dsimp [M]; rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hVnonneg k hk')]
      rw [hMk]
      dsimp only [V]
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk'
      have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos; positivity
      have hint0 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_right (hwidth k hk') hint0) le_rfl
    have hg_per : Function.Periodic g 1 := by
      intro t
      dsimp only [g]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
    have hg'_per : Function.Periodic g' 1 := by
      intro t
      dsimp only [g']
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
    have hshift1 : (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
      have hp : Function.Periodic (fun t => ‖g t‖ ^ 2) 1 := fun t => by simp [hg_per t]
      simpa using hp.intervalIntegral_add_eq (fareyPt Q 0) 0
    have hshift2 : (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ * ‖g' t‖) =
        ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖ := by
      have hp : Function.Periodic (fun t => ‖g t‖ * ‖g' t‖) 1 := fun t => by simp [hg_per t, hg'_per t]
      simpa using hp.intervalIntegral_add_eq (fareyPt Q 0) 0
    let b : ℕ → ℂ := fun j => if X - H + j ∈ E then 1 else 0
    let b' : ℕ → ℂ := fun j =>
      if X - H + j ∈ E then ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I else 0
    have hg_eq_poly (t : ℝ) : g t = poly (H + 1) b t := by
      dsimp only [g, poly, b]
      have h1 : (∑ j ∈ Finset.range (H + 1), (if X - H + j ∈ E then (1 : ℂ) else 0) * phase ((j : ℝ) * t)) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E), phase ((j : ℝ) * t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => X - H + j) ?_ ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
      · intro j _; simp only [Nat.add_sub_cancel_left]
    have hg'_eq_poly (t : ℝ) : g' t = poly (H + 1) b' t := by
      dsimp only [g', poly, b']
      have h1 : (∑ j ∈ Finset.range (H + 1),
            (if X - H + j ∈ E then ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I else 0) *
              phase ((j : ℝ) * t)) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E),
            (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) * phase ((j : ℝ) * t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => X - H + j) ?_ ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
      · intro j _; simp only [Nat.add_sub_cancel_left]
    have hcard_eq : ((Finset.range (H + 1)).filter (fun j => X - H + j ∈ E)).card = E.card := by
      refine Finset.card_bij (fun j _ => X - H + j) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
    have hg_L2 : (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) = (E.card : ℝ) := by
      simp_rw [hg_eq_poly]
      rw [GoldbachWindow.parseval (H + 1) b]
      have : (∑ j ∈ Finset.range (H + 1), ‖b j‖ ^ 2) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by dsimp [b]; split_ifs <;> simp
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq]
    have hg'_L2 : (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) ≤ (2 * Real.pi * (H : ℝ)) ^ 2 * (E.card : ℝ) := by
      simp_rw [hg'_eq_poly]
      rw [GoldbachWindow.parseval (H + 1) b']
      calc
        (∑ j ∈ Finset.range (H + 1), ‖b' j‖ ^ 2)
            ≤ ∑ j ∈ Finset.range (H + 1),
                if X - H + j ∈ E then (2 * Real.pi * (H : ℝ)) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp [b']
          split_ifs with hmem
          · have hjH : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hjH (by positivity)) 2
          · simp
        _ = (2 * Real.pi * (H : ℝ)) ^ 2 * (E.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq, mul_comm]
    have hlam_pos : 0 < 2 * Real.pi * (H : ℝ) := by
      have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
      have := Real.pi_pos
      positivity
    have hcross : 2 * (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖) ≤
        4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
      let lam := 2 * Real.pi * (H : ℝ)
      have hpw (t : ℝ) : 2 * (‖g t‖ * ‖g' t‖) ≤ lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        have hs2 : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by rw [inv_pow, hs1]
        have hs3 : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam_pos).ne'
        have hexp : (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2 =
            lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 - 2 * (‖g t‖ * ‖g' t‖) := by
          calc
            (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2
                = Real.sqrt lam ^ 2 * ‖g t‖ ^ 2 + ((Real.sqrt lam)⁻¹) ^ 2 * ‖g' t‖ ^ 2 -
                    2 * (Real.sqrt lam * (Real.sqrt lam)⁻¹) * (‖g t‖ * ‖g' t‖) := by ring
            _ = lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 - 2 * (‖g t‖ * ‖g' t‖) := by
              rw [hs1, hs2, hs3, mul_one]
        linarith
      have hcl1 : Continuous (fun t => lam * ‖g t‖ ^ 2) := continuous_const.mul (hgc.norm.pow 2)
      have hcl2 : Continuous (fun t => lam⁻¹ * ‖g' t‖ ^ 2) := continuous_const.mul (hg'c.norm.pow 2)
      calc
        2 * (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖)
            = ∫ t in (0 : ℝ)..1, 2 * (‖g t‖ * ‖g' t‖) := (intervalIntegral.integral_const_mul 2 _).symm
        _ ≤ ∫ t in (0 : ℝ)..1, (lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.mul (hgc.norm.mul hg'c.norm)).intervalIntegrable 0 1)
            ((hcl1.add hcl2).intervalIntegrable 0 1)
            fun t _ => hpw t
        _ = lam * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) + lam⁻¹ * (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hcl1.intervalIntegrable 0 1) (hcl2.intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ lam * (E.card : ℝ) + lam⁻¹ * (lam ^ 2 * (E.card : ℝ)) := by
          rw [hg_L2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg'_L2 (inv_nonneg.mpr hlam_pos.le))
        _ = 4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
          dsimp [lam]; field_simp [hlam_pos.ne']; ring
    have hQsqR : (Q : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hQsq
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc
      (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2)
          ≤ (Q : ℝ) ^ 2 * (E.card : ℝ) + 4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
        rw [hshift1, hshift2, hg_L2] at hsum_le
        linarith
      _ ≤ (H : ℝ) * (E.card : ℝ) + 4 * 4 * (H : ℝ) * (E.card : ℝ) := by
        have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
        have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        have h1 : (Q : ℝ) ^ 2 * (E.card : ℝ) ≤ (H : ℝ) * (E.card : ℝ) :=
          mul_le_mul_of_nonneg_right hQsqR hE0
        have h2 : 4 * Real.pi * (H : ℝ) * (E.card : ℝ) ≤ 4 * 4 * (H : ℝ) * (E.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpi4 (by norm_num : (0 : ℝ) ≤ 4))
            (mul_nonneg hH0 hE0)
          linarith only [this, show 4 * Real.pi * ((H : ℝ) * (E.card : ℝ)) =
            4 * Real.pi * (H : ℝ) * (E.card : ℝ) by ring,
            show 4 * 4 * ((H : ℝ) * (E.card : ℝ)) = 4 * 4 * (H : ℝ) * (E.card : ℝ) by ring]
        linarith
      _ = 17 * (H : ℝ) * (E.card : ℝ) := by ring

/-! ### Subsection 5.5: Fourier orthogonality, vanishing on exceptions, and main-term floor -/

theorem intervalIntegral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert k u hk ih =>
      intro hu
      have h1 := hu k (Finset.mem_insert_self k u)
      have h2 := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hk] using h1.add h2
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj (hint_sum s hfs), ih hfs]

theorem mode_integral_unit (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m; simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c; congr 1; push_cast; ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

theorem primeSum_sq_integral_zero_of_no_pair {X n : ℕ} (_hnX : n ≤ X)
    (hbad : ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))) :
    (∫ t in (0 : ℝ)..1, primeSum X t ^ 2 * phase (-(n : ℝ) * t)) = 0 := by
  have hexp (t : ℝ) : primeSum X t ^ 2 * phase (-(n : ℝ) * t) =
      ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (X + 1),
        ((primeWeight a * primeWeight b : ℝ) : ℂ) *
          phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    rw [sq, primeSum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcast : ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
        (a : ℝ) * t + ((b : ℝ) * t + -(n : ℝ) * t) := by push_cast; ring
    rw [hcast, phase_add, phase_add]
    push_cast
    ring
  simp_rw [hexp]
  have hcont (a b : ℕ) : Continuous (fun t : ℝ =>
      ((primeWeight a * primeWeight b : ℝ) : ℂ) *
        phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    unfold phase; fun_prop
  rw [intervalIntegral_finset_sum fun a _ =>
    (continuous_finsetSum _ fun b _ => hcont a b).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [intervalIntegral_finset_sum fun b _ => (hcont a b).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [intervalIntegral.integral_const_mul, mode_integral_unit ((a : ℤ) + (b : ℤ) - (n : ℤ))]
  split_ifs with hzero
  · have hab : a + b = n := by omega
    have ha_mem : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hb_eq : b = n - a := by omega
    have hnot := hbad a ha_mem
    rw [← hb_eq] at hnot
    have hw0 : primeWeight a * primeWeight b = 0 := by
      unfold primeWeight
      by_cases hpa : Nat.Prime a
      · have hpb : ¬ Nat.Prime b := fun h => hnot ⟨hpa, h⟩
        simp [hpb]
      · simp [hpa]
    simp [hw0]
  · simp

theorem kernel_sq_full_integral {X n : ℕ} (hnX : n ≤ X) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), kernel X β ^ 2 * phase (-(n : ℝ) * β)) =
      ((n + 1 : ℕ) : ℂ) := by
  have hper : Function.Periodic (fun β : ℝ => kernel X β ^ 2 * phase (-(n : ℝ) * β)) 1 := by
    intro β
    have hpn : phase (-(n : ℝ) * (β + 1)) = phase (-(n : ℝ) * β) := by
      rw [mul_add, mul_one, phase_add]
      have h1 : phase (-(n : ℝ)) = 1 := by
        have := phase_nat n
        have h0 : phase (n : ℝ) * phase (-(n : ℝ)) = 1 := by
          rw [← phase_add, add_neg_cancel]; simp [phase]
        rw [this, one_mul] at h0
        exact h0
      rw [h1, mul_one]
    dsimp only
    rw [kernel_periodic X β, hpn]
  have hshift : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), kernel X β ^ 2 * phase (-(n : ℝ) * β)) =
      ∫ β in (0 : ℝ)..1, kernel X β ^ 2 * phase (-(n : ℝ) * β) := by
    have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    have he1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he1, zero_add] at h
    exact h
  rw [hshift]
  have hexp (β : ℝ) : kernel X β ^ 2 * phase (-(n : ℝ) * β) =
      ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (X + 1),
        phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * β) := by
    rw [sq, kernel_eq_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcast : ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * β) =
        (a : ℝ) * β + ((b : ℝ) * β + -(n : ℝ) * β) := by push_cast; ring
    rw [hcast, phase_add, phase_add]
    ring
  simp_rw [hexp]
  have hcont (a b : ℕ) : Continuous (fun β : ℝ =>
      phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * β)) := by unfold phase; fun_prop
  rw [intervalIntegral_finset_sum fun a _ =>
    (continuous_finsetSum _ fun b _ => hcont a b).intervalIntegrable 0 1]
  simp_rw [intervalIntegral_finset_sum fun b _ => (hcont _ b).intervalIntegrable 0 1,
    mode_integral_unit]
  have hinner (a : ℕ) :
      (∑ b ∈ Finset.range (X + 1), if (a : ℤ) + (b : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) =
        if a ≤ n then 1 else 0 := by
    by_cases han : a ≤ n
    · rw [ite_eq_left han]
      have hbmem : n - a ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (n - a)]
      · simp [show (a : ℤ) + ((n - a : ℕ) : ℤ) - (n : ℤ) = 0 by omega]
      · intro b _ hne
        simp [show (a : ℤ) + (b : ℤ) - (n : ℤ) ≠ 0 by omega]
      · intro hnot; exact absurd hbmem hnot
    · rw [ite_eq_right han]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [show (a : ℤ) + (b : ℤ) - (n : ℤ) ≠ 0 by omega]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hfil : (Finset.range (X + 1)).filter (fun a => a ≤ n) = Finset.range (n + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem kernel_sq_tail_norm_le {X n : ℕ} (hnX : n ≤ X)
    {β₁ β₂ r : ℝ} (hr : 0 < r) (hr1 : r ≤ β₁) (hr2 : r ≤ β₂)
    (hβ₁ : β₁ ≤ 1 / 2) (hβ₂ : β₂ ≤ 1 / 2) :
    ‖(∫ β in (-β₁)..β₂, kernel X β ^ 2 * phase (-(n : ℝ) * β)) - ((n + 1 : ℕ) : ℂ)‖ ≤
      1 / (2 * r) := by
  let f (β : ℝ) : ℂ := kernel X β ^ 2 * phase (-(n : ℝ) * β)
  have hf : Continuous f := ((kernel_continuous X).pow 2).mul (by unfold phase; fun_prop)
  have hfnorm (β : ℝ) : ‖f β‖ = ‖kernel X β‖ ^ 2 := by
    dsimp [f]
    rw [norm_mul, norm_pow]
    have hu : ‖phase (-(n : ℝ) * β)‖ = 1 := by unfold phase; exact Complex.norm_exp_ofReal_mul_I _
    rw [hu, mul_one]
  have hfull := kernel_sq_full_integral hnX
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) (-β₁))
    (hf.intervalIntegrable (μ := volume) (-β₁) β₂)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) β₂)
    (hf.intervalIntegrable (μ := volume) β₂ (1 / 2))
  have hdiff : (∫ β in (-β₁)..β₂, f β) - ((n + 1 : ℕ) : ℂ) =
      -((∫ β in (-1 / 2 : ℝ)..(-β₁), f β) + (∫ β in β₂..(1 / 2 : ℝ), f β)) := by
    rw [← hfull]
    change (∫ β in (-β₁)..β₂, f β) - (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β) = _
    rw [← hsplit2, ← hsplit1]; ring
  have hnorm_le : ‖(∫ β in (-β₁)..β₂, f β) - ((n + 1 : ℕ) : ℂ)‖ ≤
      (∫ β in (-1 / 2 : ℝ)..(-β₁), ‖kernel X β‖ ^ 2) +
        (∫ β in β₂..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2) := by
    rw [hdiff, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [hfnorm] using
        intervalIntegral.norm_integral_le_integral_norm (f := f) (by linarith : (-1 / 2 : ℝ) ≤ -β₁)
    · simpa only [hfnorm] using
        intervalIntegral.norm_integral_le_integral_norm (f := f) hβ₂
  have hkc : Continuous (fun β => ‖kernel X β‖ ^ 2) := (kernel_continuous X).norm.pow 2
  have hmono1 : (∫ β in (-1 / 2 : ℝ)..(-β₁), ‖kernel X β‖ ^ 2) ≤
      ∫ β in (-1 / 2 : ℝ)..(-r), ‖kernel X β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hkc.intervalIntegrable _ _)
  have hmono2 : (∫ β in β₂..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2) ≤
      ∫ β in r..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hr2 hβ₂ le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hkc.intervalIntegrable _ _)
  have hperK : Function.Periodic (fun β => ‖kernel X β‖ ^ 2) 1 := fun β => by
    simp [kernel_periodic X β]
  have hfullK : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2) = (X : ℝ) + 1 := by
    have h := hperK.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    have he1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he1, zero_add] at h
    exact h.trans (full_parseval X)
  have hsumK : (∫ β in (-1 / 2 : ℝ)..(-r), ‖kernel X β‖ ^ 2) +
      (∫ β in r..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2) = (X : ℝ) + 1 - mass X r := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable (μ := volume) (-1 / 2) (-r))
      (hkc.intervalIntegrable (μ := volume) (-r) r)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable (μ := volume) (-1 / 2) r)
      (hkc.intervalIntegrable (μ := volume) r (1 / 2))
    change _ = (X : ℝ) + 1 - ∫ β in (-r)..r, ‖kernel X β‖ ^ 2
    linarith
  have hloss := (mass_loss X hr (hr1.trans hβ₁)).2
  linarith


end GoldbachShortWindow

end GoldbachShortWindowSection

section GoldbachShortWindowThinBasisSection

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace GoldbachShortWindowThin

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachGRHKernel (kernel mass kernel_continuous kernel_periodic kernel_eq_sum
  full_parseval mass_nonneg mass_mono mass_loss phase_nat)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)
open GoldbachWindow (poly)
open GoldbachShortWindow (sum_sqfree_q_div_totient_le sum_sqfree_inv_totient_sq_le
  rat_div_nat_eq_mk rat_div_nat_den rat_div_nat_num
  fareyRatSet mem_fareyRatSet_iff fareyList fareyExt fareyPt fareyPt_end fareyPt_bounds
  farey_integral_split farey_sum_reindex
  intervalIntegral_cauchy_schwarz short_window_sobolev_envelope intervalIntegral_finset_sum
  mode_integral_unit kernel_sq_full_integral kernel_sq_tail_norm_le)

/-! ### Subsection 5.1: Singular-series truncated lower bound -/

private theorem singular_series_prefix_floor :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀, ∀ n : ℕ, Even n →
      (1 / 32 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, (coefficient q n).re := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (GoldbachGRHSignedModel.correction_prefix_eighth.and
      (GoldbachGRHSignedModel.uniform_log_tail (1 / 64) (by norm_num)))
  obtain ⟨hJ₀, _⟩ := (hJ J le_rfl).1
  obtain ⟨m, hm⟩ := exists_nat_ge (32 * ((J : ℝ) * BandTail.universal))
  let L := m + 1
  let T : ℕ := 2 ^ L
  have hT : 0 < T := pow_pos (by decide) _
  have hC : (1 : ℝ) ≤ 2 * (T : ℝ) := by
    have ht' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.zero_lt_succ m
  have hLJ : (J : ℝ) * BandTail.universal ≤ (L : ℝ) / 32 := by
    change (J : ℝ) * BandTail.universal ≤ ((m + 1 : ℕ) : ℝ) / 32
    push_cast
    linarith
  let η := (1 / 64 : ℝ) / (L : ℝ)
  have hη : 0 < η := div_pos (by norm_num) hL
  have hLη : (L : ℝ) * η = 1 / 64 := by dsimp [η]; field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.mp (BandTail.mean_slow (2 * (T : ℝ)) η hC hη)
  refine ⟨max J (max (T * M) (2 * T)), le_trans (by omega : 1 ≤ J) (le_max_left _ _), ?_⟩
  intro Q hQ n hn
  have hJQ : J ≤ Q := (le_max_left _ _).trans hQ
  have hTMQ : T * M ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have h2TQ : 2 * T ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQpos : 0 < Q := hJ₀.trans_le hJQ
  have hMQ : M ≤ Q := le_trans (by simpa using Nat.mul_le_mul_right M (show 1 ≤ T by omega)) hTMQ
  have hReEq : (∑ q ∈ Finset.Icc 1 Q, (coefficient q n).re) = GoldbachGRHSignedModel.harmonicF n Q := by
    unfold GoldbachGRHSignedModel.harmonicF
    refine Finset.sum_congr rfl fun q hq => ?_
    exact GoldbachGRHSignedModel.coefficient_re_eq n q (Finset.mem_Icc.mp hq).1
  rw [hReEq, GoldbachGRHSignedModel.harmonicF_convolution n Q]
  let G := GoldbachGRHSignedModel.harmonicG n Q
  let D (d : ℕ) := G - GoldbachGRHSignedModel.harmonicG n (Q / d)
  have hG1 : (1 : ℝ) ≤ G := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨le_rfl, hQpos⟩
    have hterm1 : BandTail.g n 1 / (1 : ℝ) = 1 := by simp [BandTail.g_one]
    have hle := Finset.single_le_sum
      (f := fun k => BandTail.g n k / (k : ℝ))
      (fun k _ => div_nonneg (GoldbachGRHSignedModel.g_unit_interval n k).1 (Nat.cast_nonneg k))
      h1mem
    simpa [G, GoldbachGRHSignedModel.harmonicG, hterm1] using hle
  have hDnonneg (d : ℕ) : 0 ≤ D d :=
    sub_nonneg.mpr (GoldbachGRHSignedModel.harmonicG_mono n (Nat.div_le_self Q d))
  have hZ : (1 / 8 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 Q, BandTail.z n d := (hJ Q hJQ).1.2 n hn
  have hLogTail : (∑ d ∈ Finset.Ioc J Q, |BandTail.z n d| * (1 + Real.log d)) ≤ 1 / 64 :=
    (hJ J le_rfl).2.2 n (Finset.Ioc J Q) (fun d hd => (Finset.mem_Ioc.mp hd).1.le)
  have hSmall : (∑ d ∈ Finset.Icc 1 J, BandTail.z n d * D d) ≤
      (J : ℝ) * BandTail.universal * BandTail.gAvg n Q := by
    have hU : (∑ d ∈ Finset.Icc 1 J, |BandTail.z n d|) ≤ BandTail.universal := by
      simpa using BandTail.uniformTail n 1 (Finset.Icc 1 J) (by decide)
        (fun d hd => (Finset.mem_Icc.mp hd).1)
    have hgAvg0 : 0 ≤ BandTail.gAvg n Q := by
      unfold BandTail.gAvg BandTail.gSum
      exact div_nonneg (Finset.sum_nonneg fun k _ => (GoldbachGRHSignedModel.g_unit_interval n k).1)
        (by positivity)
    calc
      (∑ d ∈ Finset.Icc 1 J, BandTail.z n d * D d)
          ≤ ∑ d ∈ Finset.Icc 1 J, |BandTail.z n d| * ((J : ℝ) * BandTail.gAvg n Q) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 := (Finset.mem_Icc.mp hd).1
        have hdJ : (d : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have hDd : D d ≤ (J : ℝ) * BandTail.gAvg n Q :=
          (GoldbachGRHSignedModel.g_boundary_le_mean n Q d hQpos hd0).trans
            (mul_le_mul_of_nonneg_right hdJ hgAvg0)
        exact (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (hDnonneg d)]
          exact mul_le_mul_of_nonneg_left hDd (abs_nonneg _))
      _ = (∑ d ∈ Finset.Icc 1 J, |BandTail.z n d|) * ((J : ℝ) * BandTail.gAvg n Q) := by
        rw [← Finset.sum_mul]
      _ ≤ BandTail.universal * ((J : ℝ) * BandTail.gAvg n Q) :=
        mul_le_mul_of_nonneg_right hU (mul_nonneg (Nat.cast_nonneg J) hgAvg0)
      _ = (J : ℝ) * BandTail.universal * BandTail.gAvg n Q := by ring
  have hLarge : (∑ d ∈ Finset.Ioc J Q, BandTail.z n d * D d) ≤ 1 / 64 := by
    calc
      (∑ d ∈ Finset.Ioc J Q, BandTail.z n d * D d)
          ≤ ∑ d ∈ Finset.Ioc J Q, |BandTail.z n d| * (1 + Real.log d) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := (Nat.zero_le J).trans_lt (Finset.mem_Ioc.mp hd).1
        have hDd : D d ≤ 1 + Real.log d := GoldbachGRHSignedModel.g_boundary_le_log n Q d hd0
        exact (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (hDnonneg d)]
          exact mul_le_mul_of_nonneg_left hDd (abs_nonneg _))
      _ ≤ 1 / 64 := hLogTail
  let B := Q / T
  have hB : 0 < B := by
    have : 2 ≤ B := (Nat.le_div_iff_mul_le hT).2 (by omega)
    omega
  have hTB : T * B ≤ Q := Nat.mul_div_le Q T
  have hQT : Q ≤ 2 * T * B := by
    have hmod := Nat.mod_lt Q hT
    have hdiv : Q % T + T * B = Q := Nat.mod_add_div Q T
    have hTB1 : T ≤ T * B := by simpa using Nat.mul_le_mul_left T (show 1 ≤ B by omega)
    have he : 2 * T * B = T * B + T * B := by ring
    rw [he]
    omega
  have hslow (j : ℕ) (hj : j ≤ L) :
      |BandTail.gAvg n (2 ^ j * B) - BandTail.gAvg n Q| ≤ η := by
    rw [abs_sub_comm]
    have hdT : 2 ^ j ≤ T := Nat.pow_le_pow_right (by decide) hj
    have hd1 : 1 ≤ 2 ^ j := pow_pos (by decide : 0 < 2) j
    have hBm : B ≤ 2 ^ j * B := by simpa using Nat.mul_le_mul_right B hd1
    apply hM Q hMQ (2 ^ j * B) (hB.trans_le hBm)
      ((Nat.mul_le_mul_right B hdT).trans hTB) _ n
    have hQj : Q ≤ 2 * T * (2 ^ j * B) := hQT.trans (Nat.mul_le_mul_left (2 * T) hBm)
    exact_mod_cast hQj
  have hdyad := GoldbachGRHSignedModel.harmonic_dyadic_lower n (BandTail.gAvg n Q) η L B hB hslow
  change (L : ℝ) * (BandTail.gAvg n Q / 2 - (3 / 2) * η) ≤
    GoldbachGRHSignedModel.harmonicG n (T * B) - GoldbachGRHSignedModel.harmonicG n B at hdyad
  have hGB0 : 0 ≤ GoldbachGRHSignedModel.harmonicG n B :=
    Finset.sum_nonneg fun k _ =>
      div_nonneg (GoldbachGRHSignedModel.g_unit_interval n k).1 (Nat.cast_nonneg k)
  have hGmono : GoldbachGRHSignedModel.harmonicG n (T * B) ≤ G :=
    GoldbachGRHSignedModel.harmonicG_mono n hTB
  have hgAvg0 : 0 ≤ BandTail.gAvg n Q := by
    unfold BandTail.gAvg BandTail.gSum
    exact div_nonneg (Finset.sum_nonneg fun k _ => (GoldbachGRHSignedModel.g_unit_interval n k).1)
      (by positivity)
  have hGlower : (L : ℝ) / 2 * BandTail.gAvg n Q - 3 / 128 ≤ G := by
    have h1 : (L : ℝ) * (BandTail.gAvg n Q / 2 - (3 / 2) * η) =
        (L : ℝ) / 2 * BandTail.gAvg n Q - (3 / 2) * ((L : ℝ) * η) := by ring
    rw [h1, hLη] at hdyad
    linarith
  have hdom : (J : ℝ) * BandTail.universal * BandTail.gAvg n Q ≤ (1 / 16 : ℝ) * ((L : ℝ) / 2 * BandTail.gAvg n Q) := by
    have := mul_le_mul_of_nonneg_right hLJ hgAvg0
    linarith
  have hrew : (∑ d ∈ Finset.Icc 1 Q, BandTail.z n d * GoldbachGRHSignedModel.harmonicG n (Q / d)) =
      (∑ d ∈ Finset.Icc 1 Q, BandTail.z n d) * G -
        ∑ d ∈ Finset.Icc 1 Q, BandTail.z n d * D d := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [D]
    ring
  rw [hrew, BandTail.prefix_split (fun d => BandTail.z n d * D d) hJQ]
  have hmain : (1 / 8 : ℝ) * G ≤ (∑ d ∈ Finset.Icc 1 Q, BandTail.z n d) * G :=
    mul_le_mul_of_nonneg_right hZ (by linarith)
  linarith


private theorem main_term_single_lower {X H Q Q₀ n : ℕ}
    (hQ₀ : ∀ q' ≥ Q₀, ∀ m : ℕ, Even m →
      (1 / 32 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 q', (coefficient q m).re)
    (hQQ₀ : Q₀ ≤ Q) (hQ2 : 2 ≤ Q) (hQsq : Q ^ 2 ≤ H)
    (hHX : 1000 * H ≤ X) (hn_lo : X - H ≤ n) (hn_hi : n ≤ X) (hn_even : Even n) :
    (1 / 128 : ℝ) * (X : ℝ) ≤
      (∑ k ∈ Finset.range (fareyList Q).length,
        ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
          model X ((fareyExt Q k).den, (fareyExt Q k).num.toNat) t ^ 2 *
            phase (-(n : ℝ) * t)).re := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let I (k : ℕ) : ℂ :=
    ∫ β in (-(↑(fareyExt Q k) - fareyPt Q k))..(fareyPt Q (k + 1) - ↑(fareyExt Q k)),
      kernel X β ^ 2 * phase (-(n : ℝ) * β)
  let W (k : ℕ) : ℂ :=
    ((ArithmeticFunction.moebius (fareyExt Q k).den : ℂ) /
      ((fareyExt Q k).den.totient : ℂ)) ^ 2 *
      phase (-(n : ℝ) * (fareyExt Q k : ℝ))
  have hterm_eq (k : ℕ) (hk : k < (fareyList Q).length) :
      (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
        model X ((fareyExt Q k).den, (fareyExt Q k).num.toNat) t ^ 2 * phase (-(n : ℝ) * t)) =
      W k * I k := by
    let r := fareyExt Q k
    have hr_mem : r ∈ fareyRatSet Q := by
      simp only [r, fareyExt, hk, dite_true]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
    have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr (mem_fareyRatSet_iff.mp hr_mem).1
    have hcenter : GoldbachGRHArcs.center (r.den, r.num.toNat) = (r : ℝ) := by
      unfold GoldbachGRHArcs.center
      rw [Rat.cast_def]
      congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum0]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t => model X (r.den, r.num.toNat) t ^ 2 * phase (-(n : ℝ) * t))
      (r : ℝ) (a := -(↑r - fareyPt Q k)) (b := fareyPt Q (k + 1) - ↑r)
    have ha : (r : ℝ) + -(↑r - fareyPt Q k) = fareyPt Q k := by ring
    have hb : (r : ℝ) + (fareyPt Q (k + 1) - ↑r) = fareyPt Q (k + 1) := by ring
    rw [ha, hb] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [W, model]
    rw [hcenter, add_sub_cancel_left]
    rw [mul_add, phase_add]
    ring
  have hsum_eq :
      (∑ k ∈ Finset.range (fareyList Q).length,
        ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
          model X ((fareyExt Q k).den, (fareyExt Q k).num.toNat) t ^ 2 * phase (-(n : ℝ) * t)) =
      (∑ k ∈ Finset.range (fareyList Q).length, W k * ((n + 1 : ℕ) : ℂ)) +
        ∑ k ∈ Finset.range (fareyList Q).length, W k * (I k - ((n + 1 : ℕ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hterm_eq k (Finset.mem_range.mp hk)]
    ring
  rw [hsum_eq, Complex.add_re]
  have hmain_sum :
      (∑ k ∈ Finset.range (fareyList Q).length, W k * ((n + 1 : ℕ) : ℂ)).re =
        ((n + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (coefficient q n).re := by
    rw [← Finset.sum_mul]
    have hW_sum : (∑ k ∈ Finset.range (fareyList Q).length, W k) =
        ∑ q ∈ Finset.Icc 1 Q, coefficient q n := by
      let fW : ℚ → ℂ := fun r =>
        ((ArithmeticFunction.moebius r.den : ℂ) / (r.den.totient : ℂ)) ^ 2 *
          phase (-(n : ℝ) * (r : ℝ))
      change (∑ k ∈ Finset.range (fareyList Q).length, fW (fareyExt Q k)) = _
      rw [farey_sum_reindex Q fW]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hterm_a (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
          fW ((a : ℚ) / (q : ℚ)) =
            ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
              conj (phase ((n : ℝ) * (a : ℝ) / (q : ℝ))) := by
        have hcop := (Finset.mem_filter.mp ha).2
        have hden : ((a : ℚ) / (q : ℚ)).den = q := rat_div_nat_den hqpos hcop
        have hcast : (((a : ℚ) / (q : ℚ) : ℚ) : ℝ) = (a : ℝ) / (q : ℝ) := by push_cast; rfl
        dsimp only [fW]
        rw [hden, hcast]
        congr 1
        symm
        unfold phase
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm_a, ← Finset.mul_sum, ← map_sum]
      unfold coefficient
      rw [ram_one_eq_moebius q]
      rfl
    rw [hW_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      mul_comm, Complex.re_sum]
  have htail_bound :
      ‖∑ k ∈ Finset.range (fareyList Q).length, W k * (I k - ((n + 1 : ℕ) : ℂ))‖ ≤
        3 * (Q : ℝ) ^ 2 := by
    have hstep1 : ‖∑ k ∈ Finset.range (fareyList Q).length, W k * (I k - ((n + 1 : ℕ) : ℂ))‖ ≤
        ∑ k ∈ Finset.range (fareyList Q).length,
          ((ArithmeticFunction.moebius (fareyExt Q k).den : ℝ) ^ 2 /
            (((fareyExt Q k).den.totient : ℝ) ^ 2)) * ((fareyExt Q k).den : ℝ) * (Q : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      obtain ⟨hβ₁_lo, hβ₁_hi, hβ₂_lo, hβ₂_hi⟩ := fareyPt_bounds hQ2 hk'
      let r := fareyExt Q k
      have hr_den_pos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
      have hrad : (0 : ℝ) < 1 / (2 * (r.den : ℝ) * (Q : ℝ)) := by positivity
      have hβ₁_half : (r : ℝ) - fareyPt Q k ≤ 1 / 2 := by
        refine hβ₁_hi.trans ?_
        have h1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
        have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
        refine one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have hβ₂_half : fareyPt Q (k + 1) - (r : ℝ) ≤ 1 / 2 := by
        refine hβ₂_hi.trans ?_
        have h1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
        have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
        refine one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have hI_err := kernel_sq_tail_norm_le hn_hi hrad hβ₁_lo hβ₂_lo hβ₁_half hβ₂_half
      have hsimp : 1 / (2 * (1 / (2 * (r.den : ℝ) * (Q : ℝ)))) = (r.den : ℝ) * (Q : ℝ) := by
        field_simp [hr_den_pos.ne', hQpos.ne']
      rw [hsimp] at hI_err
      have hW_norm : ‖W k‖ =
          ((ArithmeticFunction.moebius r.den : ℝ) ^ 2 / ((r.den.totient : ℝ) ^ 2)) := by
        dsimp only [W]
        rw [norm_mul, norm_pow, norm_div]
        have hu : ‖phase (-(n : ℝ) * (r : ℝ))‖ = 1 := by
          unfold phase; exact Complex.norm_exp_ofReal_mul_I _
        rw [hu, mul_one, Complex.norm_intCast, Complex.norm_natCast, div_pow, sq_abs]
      rw [norm_mul, hW_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hI_err (by positivity)
    have hstep2 : (∑ k ∈ Finset.range (fareyList Q).length,
          ((ArithmeticFunction.moebius (fareyExt Q k).den : ℝ) ^ 2 /
            (((fareyExt Q k).den.totient : ℝ) ^ 2)) * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) =
        (Q : ℝ) * ∑ q ∈ Finset.Icc 1 Q,
          if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0 := by
      let fT : ℚ → ℝ := fun r =>
        ((ArithmeticFunction.moebius r.den : ℝ) ^ 2 / ((r.den.totient : ℝ) ^ 2)) *
          (r.den : ℝ) * (Q : ℝ)
      change (∑ k ∈ Finset.range (fareyList Q).length, fT (fareyExt Q k)) = _
      rw [farey_sum_reindex Q fT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hden_a (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
          fT ((a : ℚ) / (q : ℚ)) =
            ((ArithmeticFunction.moebius q : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2)) * (q : ℝ) * (Q : ℝ) := by
        have hcop := (Finset.mem_filter.mp ha).2
        have hden : ((a : ℚ) / (q : ℚ)).den = q := rat_div_nat_den hqpos hcop
        simp [fT, hden]
      rw [Finset.sum_congr rfl hden_a, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
      rw [hcard]
      have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
      by_cases hsf : Squarefree q
      · rw [ite_eq_left hsf]
        have hμsq : (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
          push_cast
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [hμsq]; field_simp [hφpos.ne']
      · rw [ite_eq_right hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        simp
    have hEuler := sum_sqfree_q_div_totient_le Q (by omega)
    calc
      ‖∑ k ∈ Finset.range (fareyList Q).length, W k * (I k - ((n + 1 : ℕ) : ℂ))‖
          ≤ (Q : ℝ) * ∑ q ∈ Finset.Icc 1 Q,
              if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0 := hstep1.trans_eq hstep2
      _ ≤ (Q : ℝ) * (3 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hEuler hQpos.le
      _ = 3 * (Q : ℝ) ^ 2 := by ring
  have hmain_ge : (1 / 64 : ℝ) * (X : ℝ) ≤
      (∑ k ∈ Finset.range (fareyList Q).length, W k * ((n + 1 : ℕ) : ℂ)).re := by
    rw [hmain_sum]
    have hss := hQ₀ Q hQQ₀ n hn_even
    have hn_half : (X : ℝ) / 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      have h1 : X ≤ 2 * n := by omega
      have h1R : (X : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
      push_cast; linarith
    calc
      (1 / 64 : ℝ) * (X : ℝ) = ((X : ℝ) / 2) * (1 / 32 : ℝ) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (coefficient q n).re :=
        mul_le_mul hn_half hss (by norm_num) (by positivity)
  have htail_re : -(3 * (Q : ℝ) ^ 2) ≤
      (∑ k ∈ Finset.range (fareyList Q).length, W k * (I k - ((n + 1 : ℕ) : ℂ))).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_bound)).1
  have hQsq_X : 3 * (Q : ℝ) ^ 2 ≤ (1 / 128 : ℝ) * (X : ℝ) := by
    have h1 : (Q : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hQsq
    have h2 : 1000 * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hHX
    linarith
  linarith

/-! ### Subsection 5.6: Core short-window bound for `1 ≤ H ≤ X / 1000` -/

private theorem farey_error_and_cross_sums {Ce : ℝ} (hCe : 0 < Ce)
    (hEnergy : ∀ (n q H : ℕ) [NeZero q], 64 ≤ n → q ≤ n →
      let δ := (H : ℝ) / ((q : ℝ) * (n : ℝ))
      0 < δ → δ ≤ 1 / 24 → 1 ≤ ((n + 1 : ℕ) : ℝ) * δ →
      (∑ a : ZMod q, ∫ β in (-δ)..δ,
        ‖poly (n + 1) (errorCoeff a) β‖ ^ 2) ≤ Ce * (H : ℝ) * (Real.log (n : ℝ)) ^ 4)
    {X Q : ℕ} (hX64 : 64 ≤ X) (hQ48 : 48 ≤ Q) (hQ2X : Q ^ 2 ≤ X) :
    let mk (k : ℕ) (t : ℝ) : ℂ :=
      model X ((fareyExt Q k).den, (fareyExt Q k).num.toNat) t
    let errk (k : ℕ) (t : ℝ) : ℂ := primeSum X t - mk k t
    let Ek (k : ℕ) : ℝ := ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖errk k t‖ ^ 2
    let Ak (k : ℕ) : ℝ := ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖mk k t‖ ^ 2
    (∑ k ∈ Finset.range (fareyList Q).length, Ek k ^ 2) ≤
      4 * Ce ^ 2 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 8 / (Q : ℝ) ∧
    (∑ k ∈ Finset.range (fareyList Q).length, Ak k * Ek k) ≤
      32 * Ce * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ) := by
  intro mk errk Ek Ak
  have hQ2 : 2 ≤ Q := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hlen_le (k : ℕ) (hk : k < (fareyList Q).length) : fareyPt Q k ≤ fareyPt Q (k + 1) := by
    obtain ⟨h1, _, h2, _⟩ := fareyPt_bounds hQ2 hk
    have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
      have := (fareyExt Q k).den_pos; positivity
    linarith
  have hEk0 (k : ℕ) (hk : k < (fareyList Q).length) : 0 ≤ Ek k :=
    intervalIntegral.integral_nonneg (hlen_le k hk) fun _ _ => sq_nonneg _
  let Hpar := X / Q + 1
  have hHpar_lo : (X : ℝ) / (Q : ℝ) < (Hpar : ℝ) := by
    have h1 : X < Q * (X / Q + 1) := by
      have := Nat.lt_mul_div_succ X (show 0 < Q by omega)
      linarith
    exact (div_lt_iff₀ hQpos).2 (by exact_mod_cast (by simpa [mul_comm] using h1))
  have hHpar_hi : (Hpar : ℝ) ≤ 2 * (X : ℝ) / (Q : ℝ) := by
    have hQleX : (Q : ℝ) ≤ (X : ℝ) := by
      have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
      exact_mod_cast (this.trans hQ2X)
    have hdiv : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / (Q : ℝ) :=
      (le_div_iff₀ hQpos).2 (by exact_mod_cast Nat.div_mul_le_self X Q)
    have h1le : (1 : ℝ) ≤ (X : ℝ) / (Q : ℝ) := (le_div_iff₀ hQpos).2 (by linarith)
    dsimp only [Hpar]; push_cast; rw [mul_div_assoc]; linarith
  let eRat (r : ℚ) : ℝ :=
    let δ := (Hpar : ℝ) / ((r.den : ℝ) * (X : ℝ))
    let : NeZero r.den := ⟨r.den_pos.ne'⟩
    ∫ β in (-δ)..δ, ‖poly (X + 1) (errorCoeff ((r.num.toNat : ℕ) : ZMod r.den)) β‖ ^ 2
  have heRat0 (r : ℚ) : 0 ≤ eRat r := by
    dsimp only [eRat]
    have hpos : (0 : ℝ) ≤ (Hpar : ℝ) / ((r.den : ℝ) * (X : ℝ)) := by positivity
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hEk_le_eRat (k : ℕ) (hk : k < (fareyList Q).length) : Ek k ≤ eRat (fareyExt Q k) := by
    let r := fareyExt Q k
    have hr_mem : r ∈ fareyRatSet Q := by
      simp only [r, fareyExt, hk, dite_true]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
    have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr (mem_fareyRatSet_iff.mp hr_mem).1
    have hcop : Nat.Coprime r.num.toNat r.den := by
      have hred := r.reduced
      have : r.num.natAbs = r.num.toNat := by omega
      rwa [this] at hred
    let : NeZero r.den := ⟨r.den_pos.ne'⟩
    have hunit : IsUnit ((r.num.toNat : ℕ) : ZMod r.den) :=
      (ZMod.isUnit_iff_coprime _ _).2 hcop
    have hcenter : GoldbachGRHArcs.center (r.den, r.num.toNat) = (r : ℝ) := by
      unfold GoldbachGRHArcs.center
      rw [Rat.cast_def]
      congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum0]
    obtain ⟨hβ₁_lo, hβ₁_hi, hβ₂_lo, hβ₂_hi⟩ := fareyPt_bounds hQ2 hk
    let δ := (Hpar : ℝ) / ((r.den : ℝ) * (X : ℝ))
    have hr_den_pos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hinv_le_δ : (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) ≤ δ := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (X : ℝ) ≤ (Hpar : ℝ) * (Q : ℝ) := ((div_lt_iff₀ hQpos).1 hHpar_lo).le
      have := mul_le_mul_of_nonneg_left hmul hr_den_pos.le
      linarith
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t => ‖errk k t‖ ^ 2) (r : ℝ)
      (a := -(↑r - fareyPt Q k)) (b := fareyPt Q (k + 1) - ↑r)
    have ha : (r : ℝ) + -(↑r - fareyPt Q k) = fareyPt Q k := by ring
    have hb : (r : ℝ) + (fareyPt Q (k + 1) - ↑r) = fareyPt Q (k + 1) := by ring
    rw [ha, hb] at hshift
    have hpw (β : ℝ) : ‖errk k ((r : ℝ) + β)‖ ^ 2 =
        ‖poly (X + 1) (errorCoeff ((r.num.toNat : ℕ) : ZMod r.den)) β‖ ^ 2 := by
      rw [shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
      dsimp only [errk, mk, model]
      rw [hcenter, add_sub_cancel_left]
      have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := hcenter
      rw [hcast]
    have hEq : Ek k = ∫ β in (-(↑r - fareyPt Q k))..(fareyPt Q (k + 1) - ↑r),
        ‖poly (X + 1) (errorCoeff ((r.num.toNat : ℕ) : ZMod r.den)) β‖ ^ 2 := by
      dsimp only [Ek]
      rw [← hshift]
      exact intervalIntegral.integral_congr fun β _ => hpw β
    rw [hEq]
    have hGc : Continuous (fun β =>
        ‖poly (X + 1) (errorCoeff ((r.num.toNat : ℕ) : ZMod r.den)) β‖ ^ 2) := by
      unfold poly phase; fun_prop
    have hpos : (0 : ℝ) < 1 / (2 * (r.den : ℝ) * (Q : ℝ)) := by positivity
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hGc.intervalIntegrable (-δ) δ)
  have hq_energy (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eRat ((a : ℚ) / (q : ℚ))) ≤
        2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ) := by
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqX : q ≤ X := by
      have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
      omega
    let δ := (Hpar : ℝ) / ((q : ℝ) * (X : ℝ))
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδsmall : δ ≤ 1 / 24 := by
      dsimp [δ]
      have h48 : (48 : ℝ) ≤ Q := by exact_mod_cast hQ48
      have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hH24 : (Hpar : ℝ) ≤ (X : ℝ) / 24 := by
        refine hHpar_hi.trans ?_
        rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 24)]
        have := mul_le_mul_of_nonneg_left h48 hXpos.le
        linarith
      rw [div_le_iff₀ (mul_pos hqpos hXpos)]
      have h1 : (X : ℝ) / 24 ≤ (1 / 24 : ℝ) * ((q : ℝ) * (X : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hq1R hXpos.le
        linarith
      exact hH24.trans h1
    have hδlarge : 1 ≤ ((X + 1 : ℕ) : ℝ) * δ := by
      dsimp [δ]
      have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hQ2X_R : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hQ2X
      rw [← mul_div_assoc, one_le_div (mul_pos hqpos hXpos)]
      have hHlo : (X : ℝ) ≤ (Hpar : ℝ) * (Q : ℝ) := ((div_lt_iff₀ hQpos).1 hHpar_lo).le
      have h1 : (q : ℝ) * (X : ℝ) ≤ (Q : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hqQ_R hXpos.le
      have h2 : (Q : ℝ) * (X : ℝ) ≤ (X : ℝ) * (Hpar : ℝ) := by
        have hm1 : (Q : ℝ) ^ 2 * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hQ2X_R hXpos.le
        have hm2 : (X : ℝ) * (X : ℝ) ≤ (X : ℝ) * ((Hpar : ℝ) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hHlo hXpos.le
        have hcomb : (Q : ℝ) * (X : ℝ) * (Q : ℝ) ≤ (X : ℝ) * (Hpar : ℝ) * (Q : ℝ) := by
          linarith only [hm1, hm2, show (Q : ℝ) * (X : ℝ) * (Q : ℝ) = (Q : ℝ) ^ 2 * (X : ℝ) by ring,
            show (X : ℝ) * (Hpar : ℝ) * (Q : ℝ) = (X : ℝ) * ((Hpar : ℝ) * (Q : ℝ)) by ring]
        exact le_of_mul_le_mul_right hcomb hQpos
      have h3 : (X : ℝ) * (Hpar : ℝ) ≤ ((X + 1 : ℕ) : ℝ) * (Hpar : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        push_cast; linarith
      exact (h1.trans h2).trans h3
    have hperq := hEnergy X q Hpar hX64 hqX hδpos hδsmall hδlarge
    have hrew (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
        eRat ((a : ℚ) / (q : ℚ)) =
          ∫ β in (-δ)..δ, ‖poly (X + 1) (errorCoeff (a : ZMod q)) β‖ ^ 2 := by
      have hcop := (Finset.mem_filter.mp ha).2
      have hred := rat_div_nat_eq_mk hq1 hcop
      dsimp only [eRat, δ]
      rw [hred]
      simp
    rw [Finset.sum_congr rfl hrew]
    have hinj : Set.InjOn (fun a : ℕ => (a : ZMod q))
        (↑((Finset.range q).filter (fun a => a.Coprime q)) : Set ℕ) := by
      intro a ha b hb hab
      have haq := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbq := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt haq, ZMod.val_natCast_of_lt hbq] at this
      exact this
    have hsub : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-δ)..δ, ‖poly (X + 1) (errorCoeff (a : ZMod q)) β‖ ^ 2) ≤
        ∑ a : ZMod q, ∫ β in (-δ)..δ, ‖poly (X + 1) (errorCoeff a) β‖ ^ 2 := by
      let ψ : ZMod q → ℝ := fun a => ∫ β in (-δ)..δ, ‖poly (X + 1) (errorCoeff a) β‖ ^ 2
      change (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ψ (a : ZMod q)) ≤
        ∑ a : ZMod q, ψ a
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    calc
      _ ≤ Ce * (Hpar : ℝ) * (Real.log (X : ℝ)) ^ 4 := hsub.trans hperq
      _ ≤ Ce * (2 * (X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by gcongr
      _ = 2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ) := by ring
  have hEsq_sum : (∑ k ∈ Finset.range (fareyList Q).length, Ek k ^ 2) ≤
      4 * Ce ^ 2 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 8 / (Q : ℝ) := by
    calc
      (∑ k ∈ Finset.range (fareyList Q).length, Ek k ^ 2)
          ≤ ∑ k ∈ Finset.range (fareyList Q).length, eRat (fareyExt Q k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact pow_le_pow_left₀ (hEk0 k (Finset.mem_range.mp hk))
          (hEk_le_eRat k (Finset.mem_range.mp hk)) 2
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              eRat ((a : ℚ) / (q : ℚ)) ^ 2 := farey_sum_reindex Q (fun r => eRat r ^ 2)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              eRat ((a : ℚ) / (q : ℚ))) ^ 2 :=
        Finset.sum_le_sum fun q _ => Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => heRat0 _
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q,
            (2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => heRat0 _) (hq_energy q hq) 2
      _ = (Q : ℝ) * (2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 4 * Ce ^ 2 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 8 / (Q : ℝ) := by
        field_simp [hQpos.ne']; ring
  have hAk_le (k : ℕ) (hk : k < (fareyList Q).length) :
      Ak k ≤ ((ArithmeticFunction.moebius (fareyExt Q k).den : ℝ) ^ 2 /
        (((fareyExt Q k).den.totient : ℝ) ^ 2)) * (2 * (X : ℝ)) := by
    let r := fareyExt Q k
    have hr_mem : r ∈ fareyRatSet Q := by
      simp only [r, fareyExt, hk, dite_true]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
    have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr (mem_fareyRatSet_iff.mp hr_mem).1
    have hcenter : GoldbachGRHArcs.center (r.den, r.num.toNat) = (r : ℝ) := by
      unfold GoldbachGRHArcs.center
      rw [Rat.cast_def]
      congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum0]
    obtain ⟨hβ₁_lo, hβ₁_hi, hβ₂_lo, hβ₂_hi⟩ := fareyPt_bounds hQ2 hk
    have h1r : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have h2Q : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hβ₁_half : (r : ℝ) - fareyPt Q k ≤ 1 / 2 :=
      hβ₁_hi.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [h1r, h2Q]))
    have hβ₂_half : fareyPt Q (k + 1) - (r : ℝ) ≤ 1 / 2 :=
      hβ₂_hi.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [h1r, h2Q]))
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t => ‖mk k t‖ ^ 2) (r : ℝ)
      (a := -(↑r - fareyPt Q k)) (b := fareyPt Q (k + 1) - ↑r)
    have ha : (r : ℝ) + -(↑r - fareyPt Q k) = fareyPt Q k := by ring
    have hb : (r : ℝ) + (fareyPt Q (k + 1) - ↑r) = fareyPt Q (k + 1) := by ring
    rw [ha, hb] at hshift
    have hpw (β : ℝ) : ‖mk k ((r : ℝ) + β)‖ ^ 2 =
        ((ArithmeticFunction.moebius r.den : ℝ) ^ 2 / ((r.den.totient : ℝ) ^ 2)) *
          ‖kernel X β‖ ^ 2 := by
      dsimp only [mk, model]
      rw [hcenter, add_sub_cancel_left, norm_mul, norm_div, mul_pow, div_pow,
        Complex.norm_intCast, Complex.norm_natCast, sq_abs]
    have hEq : Ak k =
        ((ArithmeticFunction.moebius r.den : ℝ) ^ 2 / ((r.den.totient : ℝ) ^ 2)) *
          ∫ β in (-(↑r - fareyPt Q k))..(fareyPt Q (k + 1) - ↑r), ‖kernel X β‖ ^ 2 := by
      dsimp only [Ak]
      rw [← hshift, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun β _ => hpw β
    rw [hEq]
    have hkc : Continuous (fun β => ‖kernel X β‖ ^ 2) := (kernel_continuous X).norm.pow 2
    have hpos : (0 : ℝ) < 1 / (2 * (r.den : ℝ) * (Q : ℝ)) := by positivity
    have hint_le : (∫ β in (-(↑r - fareyPt Q k))..(fareyPt Q (k + 1) - ↑r), ‖kernel X β‖ ^ 2) ≤
        (X : ℝ) + 1 := by
      have hm := intervalIntegral.integral_mono_interval
        (by linarith : (-1 / 2 : ℝ) ≤ -(↑r - fareyPt Q k))
        (by linarith) hβ₂_half
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hkc.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
      have hperK : Function.Periodic (fun β => ‖kernel X β‖ ^ 2) 1 := fun β => by
        simp [kernel_periodic X β]
      have hfullK : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖kernel X β‖ ^ 2) = (X : ℝ) + 1 := by
        have h := hperK.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
        have he1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [he1, zero_add] at h
        exact h.trans (full_parseval X)
      exact hm.trans_eq hfullK
    have hX1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
    exact mul_le_mul_of_nonneg_left (hint_le.trans hX1) (by positivity)
  have hAE_sum : (∑ k ∈ Finset.range (fareyList Q).length, Ak k * Ek k) ≤
      32 * Ce * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ) := by
    let fAE : ℚ → ℝ := fun r =>
      ((ArithmeticFunction.moebius r.den : ℝ) ^ 2 / ((r.den.totient : ℝ) ^ 2)) *
        (2 * (X : ℝ)) * eRat r
    calc
      (∑ k ∈ Finset.range (fareyList Q).length, Ak k * Ek k)
          ≤ ∑ k ∈ Finset.range (fareyList Q).length, fAE (fareyExt Q k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        exact mul_le_mul (hAk_le k hk') (hEk_le_eRat k hk') (hEk0 k hk') (by positivity)
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), fAE ((a : ℚ) / (q : ℚ)) :=
        farey_sum_reindex Q fAE
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            (if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0) * (2 * (X : ℝ)) *
              (2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
        have hcoef_a (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
            fAE ((a : ℚ) / (q : ℚ)) =
              ((if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0) * (2 * (X : ℝ))) *
                eRat ((a : ℚ) / (q : ℚ)) := by
          have hcop := (Finset.mem_filter.mp ha).2
          have hden : ((a : ℚ) / (q : ℚ)).den = q := rat_div_nat_den hqpos hcop
          dsimp only [fAE]
          rw [hden]
          by_cases hsf : Squarefree q
          · rw [ite_eq_left hsf]
            have hμsq : (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
              push_cast
              rw [← pow_mul, mul_comm, pow_mul]
              norm_num
            rw [hμsq]
          · rw [ite_eq_right hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
            simp
        rw [Finset.sum_congr rfl hcoef_a, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hq_energy q hq) (by split_ifs <;> positivity)
      _ = (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0) *
            ((2 * (X : ℝ)) * (2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ 8 * ((2 * (X : ℝ)) * (2 * Ce * (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ))) :=
        mul_le_mul_of_nonneg_right (sum_sqfree_inv_totient_sq_le Q (by omega)) (by positivity)
      _ = 32 * Ce * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ) := by ring
  exact ⟨hEsq_sum, hAE_sum⟩

/-! ### Subsection T2: Short-window bound for low-representation even numbers -/

private noncomputable def goldbachReps (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

private noncomputable def badGoldbachLow (X H : ℕ) : Finset ℕ :=
  (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
    (goldbachReps n : ℝ) < (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2))

private theorem primeSum_sq_integral_re_le {X n : ℕ} (hn4 : 4 ≤ n) (hnX : n ≤ X) :
    (∫ t in (0 : ℝ)..1, primeSum X t ^ 2 * phase (-(n : ℝ) * t)).re ≤
      (goldbachReps n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hexp (t : ℝ) : primeSum X t ^ 2 * phase (-(n : ℝ) * t) =
      ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (X + 1),
        ((primeWeight a * primeWeight b : ℝ) : ℂ) *
          phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    rw [sq, primeSum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcast : ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
        (a : ℝ) * t + ((b : ℝ) * t + -(n : ℝ) * t) := by push_cast; ring
    rw [hcast, phase_add, phase_add]
    push_cast
    ring
  simp_rw [hexp]
  have hcont (a b : ℕ) : Continuous (fun t : ℝ =>
      ((primeWeight a * primeWeight b : ℝ) : ℂ) *
        phase ((((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    unfold phase; fun_prop
  rw [intervalIntegral_finset_sum fun a _ =>
    (continuous_finsetSum _ fun b _ => hcont a b).intervalIntegrable 0 1]
  simp_rw [intervalIntegral_finset_sum fun b _ => (hcont _ b).intervalIntegrable 0 1,
    intervalIntegral.integral_const_mul, mode_integral_unit]
  have hinner (a : ℕ) :
      (∑ b ∈ Finset.range (X + 1),
        ((primeWeight a * primeWeight b : ℝ) : ℂ) *
          (if (a : ℤ) + (b : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0)) =
        if a ≤ n then ((primeWeight a * primeWeight (n - a) : ℝ) : ℂ) else 0 := by
    by_cases han : a ≤ n
    · rw [ite_eq_left han]
      have hbmem : n - a ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (n - a)]
      · simp [show (a : ℤ) + ((n - a : ℕ) : ℤ) - (n : ℤ) = 0 by omega]
      · intro b _ hne
        simp [show (a : ℤ) + (b : ℤ) - (n : ℤ) ≠ 0 by omega]
      · intro hnot; exact absurd hbmem hnot
    · rw [ite_eq_right han]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [show (a : ℤ) + (b : ℤ) - (n : ℤ) ≠ 0 by omega]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hfil : (Finset.range (X + 1)).filter (fun a => a ≤ n) = Finset.range (n + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil, Complex.re_sum]
  have hre : (∑ a ∈ Finset.range (n + 1), (((primeWeight a * primeWeight (n - a) : ℝ) : ℂ)).re) =
      ∑ a ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)),
        primeWeight a * primeWeight (n - a) := by
    simp only [Complex.ofReal_re]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
    have hnb : ¬ (Nat.Prime a ∧ Nat.Prime (n - a)) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    unfold primeWeight
    by_cases hpa : Nat.Prime a
    · have hpb : ¬ Nat.Prime (n - a) := fun h => hnb ⟨hpa, h⟩
      simp [hpb]
    · simp [hpa]
  rw [hre]
  calc
    (∑ a ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)),
        primeWeight a * primeWeight (n - a))
        ≤ ∑ _a ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)),
            (Real.log (n : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨haR, hpa, hpb⟩ := Finset.mem_filter.mp ha
      have han : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp haR)
      have h1 : primeWeight a ≤ Real.log (n : ℝ) := by
        unfold primeWeight
        rw [ite_eq_left hpa]
        exact Real.log_le_log (by exact_mod_cast hpa.pos) (by exact_mod_cast han)
      have h2 : primeWeight (n - a) ≤ Real.log (n : ℝ) := by
        unfold primeWeight
        rw [ite_eq_left hpb]
        exact Real.log_le_log (by exact_mod_cast hpb.pos) (by exact_mod_cast Nat.sub_le n a)
      have h10 : 0 ≤ primeWeight a := by
        unfold primeWeight; rw [ite_eq_left hpa]; exact Real.log_natCast_nonneg a
      have h20 : 0 ≤ primeWeight (n - a) := by
        unfold primeWeight; rw [ite_eq_left hpb]; exact Real.log_natCast_nonneg (n - a)
      rw [sq]
      exact mul_le_mul h1 h2 h20 (Real.log_natCast_nonneg n)
    _ = (goldbachReps n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      unfold goldbachReps; rw [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
private theorem short_window_low_small_H :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ X₀ : ℕ, 64 ≤ X₀ ∧
      ∀ X H : ℕ, X₀ ≤ X → 1 ≤ H → 1000 * H ≤ X →
        ((badGoldbachLow X H).card : ℝ) ≤
          C₀ * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
  obtain ⟨Ce, hCe, hEnergy⟩ := GoldbachFrontierSqrt.per_denominator_energy_sqrt
  obtain ⟨Q₀, hQ₀1, hSS⟩ := singular_series_prefix_floor
  let Qmin := max 48 Q₀
  let Hmin := Qmin ^ 2
  let Ccore : ℝ := (256 * (12 * Ce + 66 * Real.sqrt Ce)) ^ 2
  let C₀ : ℝ := max Ccore ((Hmin : ℝ) + 1)
  refine ⟨C₀, lt_of_lt_of_le (by positivity : (0 : ℝ) < (Hmin : ℝ) + 1) (le_max_right _ _),
    max 100000 (1000 * Hmin), by omega, ?_⟩
  intro X H hX hH1 hHX
  have hX64 : 64 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
    exact (Real.le_log_iff_exp_le hXpos).2 (by linarith [Real.exp_one_lt_d9])
  let E := badGoldbachLow X H
  change (E.card : ℝ) ≤ C₀ * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8
  by_cases hHsmall : H < Hmin
  · have hcard : (E.card : ℝ) ≤ (Hmin : ℝ) + 1 := by
      have hsub : E.card ≤ (Finset.Icc (X - H) X).card := Finset.card_filter_le _ _
      have hicc : (Finset.Icc (X - H) X).card ≤ H + 1 := by rw [Nat.card_Icc]; omega
      exact_mod_cast (hsub.trans hicc).trans (by omega : H + 1 ≤ Hmin + 1)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt zero_le_one hHpos.le]; norm_num; exact_mod_cast hH1
    have hlog8 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 8 := one_le_pow₀ hlog1
    have hCge : (Hmin : ℝ) + 1 ≤ C₀ := le_max_right _ _
    calc
      (E.card : ℝ) ≤ (Hmin : ℝ) + 1 := hcard
      _ ≤ C₀ * 1 * 1 := by linarith
      _ ≤ C₀ * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by gcongr
  · push Not at hHsmall
    let Q := Nat.sqrt H
    have hQmin : Qmin ≤ Q := Nat.le_sqrt.mpr (by simpa [Hmin, sq] using hHsmall)
    have hQ48 : 48 ≤ Q := (le_max_left 48 Q₀).trans hQmin
    have hQQ₀ : Q₀ ≤ Q := (le_max_right 48 Q₀).trans hQmin
    have hQ2 : 2 ≤ Q := by omega
    have hQsq : Q ^ 2 ≤ H := by simpa [sq] using Nat.sqrt_le H
    have hQhi : H < (Q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt H
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hQge_half : Real.sqrt (H : ℝ) / 2 ≤ (Q : ℝ) := by
      have h1 : (H : ℝ) < ((Q : ℝ) + 1) ^ 2 := by exact_mod_cast hQhi
      have h2 : Real.sqrt (H : ℝ) ≤ (Q : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]; linarith
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
      linarith
    have hH_div_Q : (H : ℝ) / (Q : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      rw [div_le_iff₀ hQpos]
      have hmul := mul_le_mul_of_nonneg_left hQge_half (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (H : ℝ))
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      linarith only [hmul, hsq, show 2 * Real.sqrt (H : ℝ) * (Real.sqrt (H : ℝ) / 2) =
        Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) by ring]
    have hEsub : E ⊆ Finset.Icc (X - H) X := Finset.filter_subset _ _
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    have hKc : Continuous K := by
      unfold K phase; exact continuous_finsetSum _ fun _ _ => by fun_prop
    have hSc : Continuous (primeSum X) := by
      unfold primeSum phase; exact continuous_finsetSum _ fun _ _ => continuous_const.mul (by fun_prop)
    let TotalSum : ℂ := ∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), primeSum X t ^ 2 * K t
    have hTotal_re : TotalSum.re ≤ (1 / 256 : ℝ) * (E.card : ℝ) * (X : ℝ) := by
      have hper : Function.Periodic (fun t => primeSum X t ^ 2 * K t) 1 := by
        intro t
        have hSp : primeSum X (t + 1) = primeSum X t := by
          unfold primeSum
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
        have hKp : K (t + 1) = K t := by
          dsimp only [K]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_add, mul_one, phase_add]
          have h1 : phase (-(n : ℝ)) = 1 := by
            have := phase_nat n
            have h0 : phase (n : ℝ) * phase (-(n : ℝ)) = 1 := by
              rw [← phase_add, add_neg_cancel]; simp [phase]
            rw [this, one_mul] at h0; exact h0
          rw [h1, mul_one]
        dsimp only
        rw [hSp, hKp]
      have hsh : TotalSum = ∫ t in (0 : ℝ)..1, primeSum X t ^ 2 * K t := by
        simpa [TotalSum] using hper.intervalIntegral_add_eq (fareyPt Q 0) 0
      rw [hsh]
      have hexp : (fun t => primeSum X t ^ 2 * K t) =
          fun t => ∑ n ∈ E, primeSum X t ^ 2 * phase (-(n : ℝ) * t) := by
        funext t; dsimp [K]; rw [Finset.mul_sum]
      have hterm_c (n : ℕ) : Continuous (fun t => primeSum X t ^ 2 * phase (-(n : ℝ) * t)) :=
        (hSc.pow 2).mul (by unfold phase; fun_prop)
      rw [hexp, intervalIntegral_finset_sum
        (f := fun (n : ℕ) (t : ℝ) => primeSum X t ^ 2 * phase (-(n : ℝ) * t))
        fun n _ => (hterm_c n).intervalIntegrable 0 1, Complex.re_sum]
      calc
        (∑ n ∈ E, (∫ t in (0 : ℝ)..1, primeSum X t ^ 2 * phase (-(n : ℝ) * t)).re)
            ≤ ∑ _n ∈ E, (1 / 256 : ℝ) * (X : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnI, hn4, _, hnlow⟩ := Finset.mem_filter.mp hn
          obtain ⟨_, hnX⟩ := Finset.mem_Icc.mp hnI
          have hlog_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          have hlog2_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
          have h1 := primeSum_sq_integral_re_le hn4 hnX
          have h2 : (goldbachReps n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
              ((n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2)) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hnlow.le hlog2_pos.le
          have h3 : ((n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2)) * (Real.log (n : ℝ)) ^ 2 =
              (1 / 256 : ℝ) * (n : ℝ) := by
            field_simp [hlog2_pos.ne']
          have h4 : (1 / 256 : ℝ) * (n : ℝ) ≤ (1 / 256 : ℝ) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hnX) (by norm_num)
          linarith only [h1, h2, h3, h4]
        _ = (1 / 256 : ℝ) * (E.card : ℝ) * (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    let mk (k : ℕ) (t : ℝ) : ℂ :=
      model X ((fareyExt Q k).den, (fareyExt Q k).num.toNat) t
    let errk (k : ℕ) (t : ℝ) : ℂ := primeSum X t - mk k t
    have hmk_c (k : ℕ) : Continuous (mk k) := model_continuous X _
    have herrk_c (k : ℕ) : Continuous (errk k) := hSc.sub (hmk_c k)
    let MainSum : ℂ := ∑ k ∈ Finset.range (fareyList Q).length,
      ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), mk k t ^ 2 * K t
    let ErrSum : ℂ := ∑ k ∈ Finset.range (fareyList Q).length,
      ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), (2 * mk k t * errk k t + errk k t ^ 2) * K t
    have hdecomp : MainSum + ErrSum = TotalSum := by
      have hsplit := farey_integral_split hQ2 (F := fun t => primeSum X t ^ 2 * K t)
        ((hSc.pow 2).mul hKc)
      change TotalSum = _ at hsplit
      rw [hsplit]
      dsimp only [MainSum, ErrSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc1 : Continuous (fun t => mk k t ^ 2 * K t) := ((hmk_c k).pow 2).mul hKc
      have hc2 : Continuous (fun t => (2 * mk k t * errk k t + errk k t ^ 2) * K t) :=
        ((((continuous_const.mul (hmk_c k)).mul (herrk_c k)).add ((herrk_c k).pow 2)).mul hKc)
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [errk]; ring
    have hMain_ge : (1 / 128 : ℝ) * (E.card : ℝ) * (X : ℝ) ≤ MainSum.re := by
      have hswap : MainSum = ∑ n ∈ E, ∑ k ∈ Finset.range (fareyList Q).length,
          ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), mk k t ^ 2 * phase (-(n : ℝ) * t) := by
        dsimp only [MainSum]
        have hinner (k : ℕ) :
            (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), mk k t ^ 2 * K t) =
              ∑ n ∈ E, ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
                mk k t ^ 2 * phase (-(n : ℝ) * t) := by
          have hexp : (fun t => mk k t ^ 2 * K t) =
              fun t => ∑ n ∈ E, mk k t ^ 2 * phase (-(n : ℝ) * t) := by
            funext t; dsimp [K]; rw [Finset.mul_sum]
          have hterm_c (n : ℕ) : Continuous (fun t => mk k t ^ 2 * phase (-(n : ℝ) * t)) :=
            ((hmk_c k).pow 2).mul (by unfold phase; fun_prop)
          rw [hexp, intervalIntegral_finset_sum
            (f := fun (n : ℕ) (t : ℝ) => mk k t ^ 2 * phase (-(n : ℝ) * t))
            fun n _ => (hterm_c n).intervalIntegrable _ _]
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hswap, Complex.re_sum]
      calc
        (1 / 128 : ℝ) * (E.card : ℝ) * (X : ℝ)
            = ∑ _n ∈ E, (1 / 128 : ℝ) * (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ E, (∑ k ∈ Finset.range (fareyList Q).length,
              ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
                mk k t ^ 2 * phase (-(n : ℝ) * t)).re := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_filter.mp hn
          obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn'.1
          exact main_term_single_lower hSS hQQ₀ hQ2 hQsq hHX hnlo hnhi hn'.2.2.1
    obtain ⟨M, hM0, hMpw, hMsq⟩ := short_window_sobolev_envelope hH1 hQ2 hQsq hEsub
    let Ek (k : ℕ) : ℝ := ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖errk k t‖ ^ 2
    let Ak (k : ℕ) : ℝ := ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖mk k t‖ ^ 2
    have hlen_le (k : ℕ) (hk : k < (fareyList Q).length) : fareyPt Q k ≤ fareyPt Q (k + 1) := by
      obtain ⟨h1, _, h2, _⟩ := fareyPt_bounds hQ2 hk
      have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos; positivity
      linarith
    have hEk0 (k : ℕ) (hk : k < (fareyList Q).length) : 0 ≤ Ek k :=
      intervalIntegral.integral_nonneg (hlen_le k hk) fun _ _ => sq_nonneg _
    have hAk0 (k : ℕ) (hk : k < (fareyList Q).length) : 0 ≤ Ak k :=
      intervalIntegral.integral_nonneg (hlen_le k hk) fun _ _ => sq_nonneg _
    have hErr_le : ‖ErrSum‖ ≤
        (∑ k ∈ Finset.range (fareyList Q).length, M k * Ek k) +
          2 * (∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      have hle := hlen_le k hk'
      have hcA : Continuous (fun t => M k * ‖errk k t‖ ^ 2) :=
        continuous_const.mul ((herrk_c k).norm.pow 2)
      have hcB : Continuous (fun t => 2 * M k * (‖mk k t‖ * ‖errk k t‖)) :=
        continuous_const.mul ((hmk_c k).norm.mul (herrk_c k).norm)
      have hcAB : Continuous (fun t => M k * ‖errk k t‖ ^ 2 + 2 * M k * (‖mk k t‖ * ‖errk k t‖)) :=
        hcA.add hcB
      have hcE : Continuous (fun t => ‖(2 * mk k t * errk k t + errk k t ^ 2) * K t‖) :=
        ((((continuous_const.mul (hmk_c k)).mul (herrk_c k)).add ((herrk_c k).pow 2)).mul hKc).norm
      have h1 : ‖∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
            (2 * mk k t * errk k t + errk k t ^ 2) * K t‖ ≤
          ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
            (M k * ‖errk k t‖ ^ 2 + 2 * M k * (‖mk k t‖ * ‖errk k t‖)) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        refine intervalIntegral.integral_mono_on hle (hcE.intervalIntegrable _ _)
          (hcAB.intervalIntegrable _ _) fun t ht => ?_
        have hKt := hMpw k hk' t ht
        have htri : ‖(2 * mk k t * errk k t + errk k t ^ 2) * K t‖ ≤
            (2 * ‖mk k t‖ * ‖errk k t‖ + ‖errk k t‖ ^ 2) * M k := by
          rw [norm_mul]
          refine mul_le_mul ?_ hKt (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_pow]))
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith only [htri]
      have h2 : (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)),
            (M k * ‖errk k t‖ ^ 2 + 2 * M k * (‖mk k t‖ * ‖errk k t‖))) =
          M k * Ek k + 2 * M k * (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖mk k t‖ * ‖errk k t‖) := by
        rw [intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hcs : (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖mk k t‖ * ‖errk k t‖) ≤
          Real.sqrt (Ak k * Ek k) :=
        Real.le_sqrt_of_sq_le (intervalIntegral_cauchy_schwarz hle (hmk_c k).norm (herrk_c k).norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hM0 k))
      linarith only [h1, hmul]
    obtain ⟨hEsq_sum, hAE_sum⟩ :=
      farey_error_and_cross_sums hCe hEnergy hX64 hQ48 (by omega : Q ^ 2 ≤ X)
    have hPureErr : (∑ k ∈ Finset.range (fareyList Q).length, M k * Ek k) ≤
        12 * Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
          (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (fareyList Q).length) M Ek
      have hprod : (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) *
            (∑ k ∈ Finset.range (fareyList Q).length, Ek k ^ 2) ≤
          (12 * Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ 4) ^ 2 := by
        calc
          (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) *
              (∑ k ∈ Finset.range (fareyList Q).length, Ek k ^ 2)
              ≤ (17 * (H : ℝ) * (E.card : ℝ)) *
                (4 * Ce ^ 2 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 8 / (Q : ℝ)) :=
            mul_le_mul hMsq hEsq_sum
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = 68 * Ce ^ 2 * ((H : ℝ) / (Q : ℝ)) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by ring
          _ ≤ 68 * Ce ^ 2 * (2 * Real.sqrt (H : ℝ)) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by gcongr
          _ ≤ 144 * Ce ^ 2 * Real.sqrt (H : ℝ) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by
            have hnon : 0 ≤ Ce ^ 2 * Real.sqrt (H : ℝ) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by positivity
            linarith only [hnon]
          _ = (12 * Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
                (X : ℝ) * (Real.log (X : ℝ)) ^ 4) ^ 2 := by
            have hs1 : Real.sqrt (Real.sqrt (H : ℝ)) ^ 2 = Real.sqrt (H : ℝ) :=
              Real.sq_sqrt (Real.sqrt_nonneg _)
            have hs2 : Real.sqrt (E.card : ℝ) ^ 2 = (E.card : ℝ) :=
              Real.sq_sqrt (Nat.cast_nonneg _)
            ring_nf; rw [hs1, hs2]; ring
      have hle := sq_le_sq.mp (hcs.trans hprod)
      have hL0 : 0 ≤ ∑ k ∈ Finset.range (fareyList Q).length, M k * Ek k :=
        Finset.sum_nonneg fun k hk => mul_nonneg (hM0 k) (hEk0 k (Finset.mem_range.mp hk))
      have hR0 : 0 ≤ 12 * Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
          (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by positivity
      rwa [abs_of_nonneg hL0, abs_of_nonneg hR0] at hle
    have hCrossErr : 2 * (∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k)) ≤
        66 * Real.sqrt Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
          (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (fareyList Q).length)
        M (fun k => Real.sqrt (Ak k * Ek k))
      have hsq_rhs : (∑ k ∈ Finset.range (fareyList Q).length, Real.sqrt (Ak k * Ek k) ^ 2) =
          ∑ k ∈ Finset.range (fareyList Q).length, Ak k * Ek k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        exact Real.sq_sqrt (mul_nonneg (hAk0 k hk') (hEk0 k hk'))
      rw [hsq_rhs] at hcs
      have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 8 := by
        have h4 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := one_le_pow₀ hlog1
        have h40 : 0 ≤ (Real.log (X : ℝ)) ^ 4 := by linarith
        have := mul_le_mul_of_nonneg_left h4 h40
        linarith only [this, show (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 4 =
          (Real.log (X : ℝ)) ^ 8 by ring]
      have hprod : (2 * ∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k)) ^ 2 ≤
          (66 * Real.sqrt Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ 4) ^ 2 := by
        calc
          (2 * ∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k)) ^ 2
              = 4 * (∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k)) ^ 2 := by ring
          _ ≤ 4 * ((∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) *
                (∑ k ∈ Finset.range (fareyList Q).length, Ak k * Ek k)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ ≤ 4 * ((17 * (H : ℝ) * (E.card : ℝ)) *
                (32 * Ce * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 / (Q : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hMsq hAE_sum
              (Finset.sum_nonneg fun k hk =>
                mul_nonneg (hAk0 k (Finset.mem_range.mp hk)) (hEk0 k (Finset.mem_range.mp hk)))
              (by positivity)) (by norm_num)
          _ = 2176 * Ce * ((H : ℝ) / (Q : ℝ)) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 4 := by ring
          _ ≤ 2176 * Ce * (2 * Real.sqrt (H : ℝ)) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by
            have h1 := mul_le_mul hH_div_Q hlog4 (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1
              (by positivity : 0 ≤ 2176 * Ce * (E.card : ℝ) * (X : ℝ) ^ 2)
            linarith only [h2]
          _ ≤ 4356 * Ce * Real.sqrt (H : ℝ) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by
            have hnon : 0 ≤ Ce * Real.sqrt (H : ℝ) * (E.card : ℝ) * (X : ℝ) ^ 2 *
                (Real.log (X : ℝ)) ^ 8 := by positivity
            linarith only [hnon]
          _ = (66 * Real.sqrt Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
                (X : ℝ) * (Real.log (X : ℝ)) ^ 4) ^ 2 := by
            have hs0 : Real.sqrt Ce ^ 2 = Ce := Real.sq_sqrt hCe.le
            have hs1 : Real.sqrt (Real.sqrt (H : ℝ)) ^ 2 = Real.sqrt (H : ℝ) :=
              Real.sq_sqrt (Real.sqrt_nonneg _)
            have hs2 : Real.sqrt (E.card : ℝ) ^ 2 = (E.card : ℝ) :=
              Real.sq_sqrt (Nat.cast_nonneg _)
            ring_nf; rw [hs0, hs1, hs2]; ring
      have hle := sq_le_sq.mp hprod
      have hL0 : 0 ≤ 2 * ∑ k ∈ Finset.range (fareyList Q).length, M k * Real.sqrt (Ak k * Ek k) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (hM0 k) (Real.sqrt_nonneg _))
      have hR0 : 0 ≤ 66 * Real.sqrt Ce * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
          (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by positivity
      rwa [abs_of_nonneg hL0, abs_of_nonneg hR0] at hle
    have hMain_sub_le_Err : MainSum.re - TotalSum.re ≤ ‖ErrSum‖ := by
      have hre : MainSum.re + ErrSum.re = TotalSum.re := by
        have := congrArg Complex.re hdecomp; simpa using this
      have h1 : MainSum.re - TotalSum.re = -ErrSum.re := by linarith
      rw [h1]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hcomb : (1 / 256 : ℝ) * (E.card : ℝ) * (X : ℝ) ≤
        (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) *
          (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
      linarith only [hMain_ge, hTotal_re, hMain_sub_le_Err, hErr_le, hPureErr, hCrossErr]
    have hcancelX : (E.card : ℝ) ≤
        256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
          Real.sqrt (E.card : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
      exact le_of_mul_le_mul_right (show (E.card : ℝ) * (X : ℝ) ≤
        (256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
          Real.sqrt (E.card : ℝ) * (Real.log (X : ℝ)) ^ 4) * (X : ℝ) by linarith only [hcomb]) hXpos
    by_cases hE0 : E.card = 0
    · rw [hE0, Nat.cast_zero]; positivity
    · have hEpos : (0 : ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hE0
      have hrtE : 0 < Real.sqrt (E.card : ℝ) := Real.sqrt_pos.mpr hEpos
      have hdivE : Real.sqrt (E.card : ℝ) ≤
          256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
            (Real.log (X : ℝ)) ^ 4 := by
        have hsqE : (E.card : ℝ) = Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ) :=
          (Real.mul_self_sqrt hEpos.le).symm
        have hstep : Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ) ≤
            (256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
              (Real.log (X : ℝ)) ^ 4) * Real.sqrt (E.card : ℝ) := by
          linarith only [hcancelX, hsqE, show 256 * (12 * Ce + 66 * Real.sqrt Ce) *
            Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (E.card : ℝ) * (Real.log (X : ℝ)) ^ 4 =
            (256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
              (Real.log (X : ℝ)) ^ 4) * Real.sqrt (E.card : ℝ) by ring]
        exact le_of_mul_le_mul_right hstep hrtE
      have hsq_final := pow_le_pow_left₀ hrtE.le hdivE 2
      rw [Real.sq_sqrt hEpos.le] at hsq_final
      have hrew : (256 * (12 * Ce + 66 * Real.sqrt Ce) * Real.sqrt (Real.sqrt (H : ℝ)) *
            (Real.log (X : ℝ)) ^ 4) ^ 2 =
          Ccore * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
        dsimp only [Ccore]
        have hs1 : Real.sqrt (Real.sqrt (H : ℝ)) ^ 2 = Real.sqrt (H : ℝ) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        ring_nf; rw [hs1]; ring
      rw [hrew] at hsq_final
      exact hsq_final.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (by positivity))

private theorem short_window_low_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 64 ≤ X₀ ∧
      ∀ X H : ℕ, X₀ ≤ X → 1 ≤ H → H ≤ X →
        ((badGoldbachLow X H).card : ℝ) ≤
          C * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
  obtain ⟨C₀, hC₀, X₁, hX₁, hSmall⟩ := short_window_low_small_H
  let X₀ := max X₁ 100000
  let C₁ := max (8000 * C₀) (3 * (X₀ : ℝ) + 1)
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hFull : ∀ X : ℕ, X₀ ≤ X →
      ((badGoldbachLow X X).card : ℝ) ≤ C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
    intro X
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      intro hXX₀
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
        exact (Real.le_log_iff_exp_le hXpos).2 (by linarith [Real.exp_one_lt_d9])
      by_cases hX3 : X < 3 * X₀
      · have hcard : ((badGoldbachLow X X).card : ℝ) ≤ 3 * (X₀ : ℝ) + 1 := by
          have h1 : (badGoldbachLow X X).card ≤ (Finset.Icc 0 X).card := by
            unfold badGoldbachLow; rw [Nat.sub_self]; exact Finset.card_filter_le _ _
          have h2 : (Finset.Icc 0 X).card = X + 1 := by rw [Nat.card_Icc]; omega
          exact_mod_cast (h1.trans_eq h2).trans (by omega : X + 1 ≤ 3 * X₀ + 1)
        have hrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt zero_le_one hXpos.le]; norm_num; exact_mod_cast (show 1 ≤ X by omega)
        have hlg1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 8 := one_le_pow₀ hlog1
        calc
          ((badGoldbachLow X X).card : ℝ) ≤ 3 * (X₀ : ℝ) + 1 := hcard
          _ ≤ C₁ * 1 * 1 := by linarith [le_max_right (8000 * C₀) (3 * (X₀ : ℝ) + 1)]
          _ ≤ C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by gcongr
      · push Not at hX3
        let h := X / 4000 + 1
        have hcover : badGoldbachLow X X ⊆
            badGoldbachLow (X / 2) (X / 2) ∪
              (Finset.range 2000).biUnion (fun j => badGoldbachLow (X - j * h) h) := by
          intro n hn
          rw [Finset.mem_union, Finset.mem_biUnion]
          obtain ⟨hnI, hprop⟩ := Finset.mem_filter.mp hn
          obtain ⟨_, hnX⟩ := Finset.mem_Icc.mp hnI
          by_cases hhalf : n ≤ X / 2
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, hprop⟩
          · right
            let j := (X - n) / h
            have hhpos : 0 < h := by omega
            have hj2000 : j < 2000 := by
              have : 2000 * h > X / 2 := by dsimp [h]; omega
              have : X - n < 2000 * h := by omega
              exact (Nat.div_lt_iff_lt_mul hhpos).2 (by simpa [mul_comm] using this)
            refine ⟨j, Finset.mem_range.mpr hj2000, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hprop⟩⟩
            · have hlt : X - n < j * h + h := by
                have hraw := Nat.lt_mul_div_succ (X - n) hhpos
                dsimp [j]; linarith
              omega
            · have hmul : j * h ≤ X - n := by simpa [mul_comm] using Nat.div_mul_le_self (X - n) h
              omega
        have hcard_le : ((badGoldbachLow X X).card : ℝ) ≤
            ((badGoldbachLow (X / 2) (X / 2)).card : ℝ) +
              ∑ j ∈ Finset.range 2000, ((badGoldbachLow (X - j * h) h).card : ℝ) := by
          have hN : (badGoldbachLow X X).card ≤
              (badGoldbachLow (X / 2) (X / 2)).card +
                ∑ j ∈ Finset.range 2000, (badGoldbachLow (X - j * h) h).card :=
            (Finset.card_le_card hcover).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
          exact_mod_cast hN
        have hih := ih (X / 2) (by omega) (by omega)
        have hhalf_le : ((badGoldbachLow (X / 2) (X / 2)).card : ℝ) ≤
            (3 / 4 : ℝ) * C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
          have hrt : Real.sqrt ((X / 2 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (X : ℝ) := by
            have h1 : ((X / 2 : ℕ) : ℝ) ≤ (9 / 16 : ℝ) * (X : ℝ) := by
              have hdiv : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
                have : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.mul_div_le X 2
                linarith
              linarith
            have hrt_eq : (3 / 4 : ℝ) * Real.sqrt (X : ℝ) = Real.sqrt ((9 / 16 : ℝ) * (X : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
            rw [hrt_eq]; exact Real.sqrt_le_sqrt h1
          have hlg : (Real.log ((X / 2 : ℕ) : ℝ)) ^ 8 ≤ (Real.log (X : ℝ)) ^ 8 := by
            have hX2pos : (0 : ℝ) < (X / 2 : ℕ) := by exact_mod_cast (show 0 < X / 2 by omega)
            have hlog20 : 0 ≤ Real.log ((X / 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ X / 2 by omega))
            exact pow_le_pow_left₀ hlog20
              (Real.log_le_log hX2pos (by exact_mod_cast Nat.div_le_self X 2)) 8
          calc
            ((badGoldbachLow (X / 2) (X / 2)).card : ℝ)
                ≤ C₁ * Real.sqrt ((X / 2 : ℕ) : ℝ) * (Real.log ((X / 2 : ℕ) : ℝ)) ^ 8 := hih
            _ ≤ C₁ * ((3 / 4 : ℝ) * Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 8 := by gcongr
            _ = (3 / 4 : ℝ) * C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by ring
        have hwin_le : (∑ j ∈ Finset.range 2000, ((badGoldbachLow (X - j * h) h).card : ℝ)) ≤
            2000 * C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
          have heach (j : ℕ) (hj : j ∈ Finset.range 2000) :
              ((badGoldbachLow (X - j * h) h).card : ℝ) ≤
                C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
            have hjlt := Finset.mem_range.mp hj
            have hXj_ge : X₁ ≤ X - j * h := by
              have h1 : j * h ≤ 2000 * h := Nat.mul_le_mul_right h hjlt.le
              have h2 : 2000 * h ≤ X / 2 + 2000 := by dsimp [h]; omega
              omega
            have h1000 : 1000 * h ≤ X - j * h := by
              have h1 : j * h ≤ 2000 * h := Nat.mul_le_mul_right h hjlt.le
              have h2 : 3000 * h ≤ X := by dsimp [h]; omega
              omega
            have hsm := hSmall (X - j * h) h hXj_ge (by omega) h1000
            have hhX : (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show h ≤ X by dsimp [h]; omega)
            have hXj_pos : (0 : ℝ) < ((X - j * h : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < X - j * h by omega)
            have hXj_le : ((X - j * h : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X (j * h)
            have hlog0 : 0 ≤ Real.log ((X - j * h : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - j * h by omega))
            calc
              ((badGoldbachLow (X - j * h) h).card : ℝ)
                  ≤ C₀ * Real.sqrt (h : ℝ) * (Real.log ((X - j * h : ℕ) : ℝ)) ^ 8 := hsm
              _ ≤ C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by gcongr
          calc
            (∑ j ∈ Finset.range 2000, ((badGoldbachLow (X - j * h) h).card : ℝ))
                ≤ ∑ _j ∈ Finset.range 2000, C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 :=
              Finset.sum_le_sum heach
            _ = 2000 * C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        have hC1_ge : 8000 * C₀ ≤ C₁ := le_max_left _ _
        have hnon : 0 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by positivity
        have hdom : 2000 * C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 ≤
            (1 / 4 : ℝ) * C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
          have := mul_le_mul_of_nonneg_right hC1_ge hnon
          linarith only [this,
            show 2000 * C₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 =
              (1 / 4 : ℝ) * (8000 * C₀ * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8)) by ring,
            show (1 / 4 : ℝ) * C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 =
              (1 / 4 : ℝ) * (C₁ * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8)) by ring]
        linarith only [hcard_le, hhalf_le, hwin_le, hdom]
  refine ⟨max C₀ (32 * C₁), lt_of_lt_of_le hC₀ (le_max_left _ _), X₀, by omega, ?_⟩
  intro X H hX hH1 hHX
  by_cases hsmall : 1000 * H ≤ X
  · exact (hSmall X H ((le_max_left X₁ 100000).trans hX) hH1 hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (by positivity))
  · have hsub : badGoldbachLow X H ⊆ badGoldbachLow X X := by
      intro n hn
      obtain ⟨hnI, hprop⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hnI).2⟩, hprop⟩
    have hcard : ((badGoldbachLow X H).card : ℝ) ≤ ((badGoldbachLow X X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hrt : Real.sqrt (X : ℝ) ≤ 32 * Real.sqrt (H : ℝ) := by
      have h1 : (X : ℝ) ≤ 1024 * (H : ℝ) := by
        have : X ≤ 1000 * H := by omega
        have : (X : ℝ) ≤ 1000 * (H : ℝ) := by exact_mod_cast this
        linarith
      have hrt_eq : 32 * Real.sqrt (H : ℝ) = Real.sqrt (1024 * (H : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), show (1024 : ℝ) = 32 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hrt_eq]; exact Real.sqrt_le_sqrt h1
    have hlog0 : 0 ≤ (Real.log (X : ℝ)) ^ 8 := by
      have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
      positivity
    calc
      ((badGoldbachLow X H).card : ℝ)
          ≤ C₁ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 8 := hcard.trans (hFull X hX)
      _ ≤ C₁ * (32 * Real.sqrt (H : ℝ)) * (Real.log (X : ℝ)) ^ 8 := by gcongr
      _ = (32 * C₁) * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by ring
      _ ≤ max C₀ (32 * C₁) * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by gcongr; exact le_max_right _ _

/-! ### Subsection T3: Elementary greedy hitting-set lemma -/

private theorem greedy_hitting_set {U F : Finset ℕ} (S : ℕ → Finset ℕ)
    (hsub : ∀ n ∈ F, S n ⊆ U)
    {d : ℕ} (hd : 0 < d) (hdU : d ≤ U.card) (hsize : ∀ n ∈ F, d ≤ (S n).card)
    (hU : 0 < U.card) (t : ℕ) :
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ t ∧
      ((F.filter (fun n => Disjoint B (S n))).card : ℝ) ≤
        (F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ t := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hfac0 : 0 ≤ 1 - (d : ℝ) / (U.card : ℝ) := by
    have h1 : (d : ℝ) / (U.card : ℝ) ≤ 1 := (div_le_one hUpos).2 (by exact_mod_cast hdU)
    linarith
  induction t with
  | zero =>
    refine ⟨∅, Finset.empty_subset U, le_rfl, ?_⟩
    simp only [pow_zero, mul_one]
    exact_mod_cast Finset.card_filter_le F _
  | succ m ih =>
    obtain ⟨B, hBU, hBcard, hRle⟩ := ih
    let R := F.filter (fun n => Disjoint B (S n))
    have hdc : (∑ p ∈ U, (R.filter (fun n => p ∈ S n)).card) = ∑ n ∈ R, (S n).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub n (Finset.mem_filter.mp hn).1)]
    have hex : ∃ p₀ ∈ U, R.card * d ≤ U.card * (R.filter (fun n => p₀ ∈ S n)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ p ∈ U, U.card * (R.filter (fun n => p ∈ S n)).card < ∑ _p ∈ U, R.card * d :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hU) fun p hp => hall p hp
      rw [← Finset.mul_sum, hdc, Finset.sum_const, smul_eq_mul] at hlt
      have hge : R.card * d ≤ ∑ n ∈ R, (S n).card := by
        calc
          R.card * d = ∑ _n ∈ R, d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ n ∈ R, (S n).card := Finset.sum_le_sum fun n hn => hsize n (Finset.mem_filter.mp hn).1
      have hmul := Nat.mul_le_mul_left U.card hge
      omega
    obtain ⟨p₀, hp₀U, hp₀hit⟩ := hex
    let B' := insert p₀ B
    refine ⟨B', Finset.insert_subset hp₀U hBU, (Finset.card_insert_le p₀ B).trans (by omega), ?_⟩
    let R' := F.filter (fun n => Disjoint B' (S n))
    have hsubR' : R' ⊆ R.filter (fun n => p₀ ∉ S n) := by
      intro n hn
      obtain ⟨hnF, hdisj⟩ := Finset.mem_filter.mp hn
      have hdisjB : Disjoint B (S n) := hdisj.mono_left (Finset.subset_insert p₀ B)
      have hp0_not : p₀ ∉ S n := fun hp0 =>
        (Finset.disjoint_left.mp hdisj) (Finset.mem_insert_self p₀ B) hp0
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnF, hdisjB⟩, hp0_not⟩
    have hsplit : (R.filter (fun n => p₀ ∈ S n)).card + (R.filter (fun n => p₀ ∉ S n)).card = R.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hR'nat : R'.card + (R.filter (fun n => p₀ ∈ S n)).card ≤ R.card := by
      have := Finset.card_le_card hsubR'
      omega
    have hR'step : (R'.card : ℝ) ≤ (R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) := by
      have h1 : (R'.card : ℝ) * (U.card : ℝ) +
          ((R.filter (fun n => p₀ ∈ S n)).card : ℝ) * (U.card : ℝ) ≤
          (R.card : ℝ) * (U.card : ℝ) := by
        have hnat : (R'.card + (R.filter (fun n => p₀ ∈ S n)).card) * U.card ≤ R.card * U.card :=
          Nat.mul_le_mul_right U.card hR'nat
        have hR : ((R'.card : ℝ) + ((R.filter (fun n => p₀ ∈ S n)).card : ℝ)) * (U.card : ℝ) ≤
            (R.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (R.card : ℝ) * (d : ℝ) ≤ ((R.filter (fun n => p₀ ∈ S n)).card : ℝ) * (U.card : ℝ) := by
        have : R.card * d ≤ (R.filter (fun n => p₀ ∈ S n)).card * U.card := by
          simpa [mul_comm] using hp₀hit
        exact_mod_cast this
      have h3 : (R'.card : ℝ) * (U.card : ℝ) ≤ (R.card : ℝ) * ((U.card : ℝ) - (d : ℝ)) := by
        linarith
      have h4 := le_of_mul_le_mul_right (show (R'.card : ℝ) * (U.card : ℝ) ≤
        ((R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ))) * (U.card : ℝ) by
        have hrew : ((R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ))) * (U.card : ℝ) =
            (R.card : ℝ) * ((U.card : ℝ) - (d : ℝ)) := by field_simp [hUpos.ne']
        linarith) hUpos
      exact h4
    calc
      (R'.card : ℝ) ≤ (R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) := hR'step
      _ ≤ ((F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ m) * (1 - (d : ℝ) / (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hRle hfac0
      _ = (F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ (m + 1) := by rw [pow_succ]; ring

/-! ### Subsection T4: Thin prime basis construction and final theorem -/

private theorem two_pow_half_ge_poly (k : ℕ) (hk : 46 ≤ k) :
    2000 * (k + 1) ^ 2 ≤ 2 ^ (k / 2) := by
  have haux : ∀ m : ℕ, 23 ≤ m → 2000 * (2 * m + 2) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have hstep : (2 * (r + 1) + 2) ^ 2 ≤ 2 * (2 * r + 2) ^ 2 := by nlinarith
      have hmul : 2000 * (2 * (r + 1) + 2) ^ 2 ≤ 2 * (2000 * (2 * r + 2) ^ 2) := by nlinarith
      calc
        2000 * (2 * (r + 1) + 2) ^ 2 ≤ 2 * (2000 * (2 * r + 2) ^ 2) := hmul
        _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 1) := by rw [pow_succ]; ring
  have hm : 23 ≤ k / 2 := by omega
  have hle : k + 1 ≤ 2 * (k / 2) + 2 := by omega
  exact (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hle 2)).trans (haux (k / 2) hm)

private theorem exists_dyadic_hitting_primes (k : ℕ) (hk : 46 ≤ k) :
    ∃ Bk : Finset ℕ,
      (∀ p ∈ Bk, Nat.Prime p ∧ 2 ^ (k / 2) ≤ p) ∧
      Bk.card ≤ 2000 * (k + 1) ^ 3 ∧
      ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        Even n → (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2) ≤ (goldbachReps n : ℝ) →
        ∃ p ∈ Bk, p ≤ n ∧ Nat.Prime (n - p) := by
  let L := 2 ^ k / (1000 * (k + 1) ^ 2)
  have hpoly := two_pow_half_ge_poly k hk
  have h2half_le_L : 2 ^ (k / 2) ≤ L := by
    have hpos : 0 < 1000 * (k + 1) ^ 2 := by positivity
    rw [Nat.le_div_iff_mul_le hpos]
    have h1 : 2 ^ (k / 2) * (1000 * (k + 1) ^ 2) ≤ 2 ^ (k / 2) * 2 ^ (k / 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (2 * (k / 2)) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * (k / 2)) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.trans (h2.le.trans h3)
  let U : Finset ℕ := (Finset.Icc L (2 ^ (k + 1))).filter Nat.Prime
  let F : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n : ℕ =>
    Even n ∧ (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2) ≤ (goldbachReps n : ℝ))
  let S : ℕ → Finset ℕ := fun n =>
    (Finset.Icc L (2 ^ (k + 1))).filter (fun p => Nat.Prime p ∧ p ≤ n ∧ Nat.Prime (n - p))
  by_cases hFempty : F = ∅
  · refine ⟨∅, by simp, Nat.zero_le _, fun n hn hev hreps => ?_⟩
    have : n ∈ F := Finset.mem_filter.mpr ⟨hn, hev, hreps⟩
    rw [hFempty] at this
    exact absurd this (Finset.notMem_empty n)
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
    let d := 2 ^ k / (500 * (k + 1) ^ 2)
    have hd_pos : 0 < d := by
      have hpos : 0 < 500 * (k + 1) ^ 2 := by positivity
      have h1 : 500 * (k + 1) ^ 2 ≤ 2 ^ k := by
        have h2 : 2 ^ (k / 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.div_pos h1 hpos
    have hsub : ∀ n ∈ F, S n ⊆ U := by
      intro n _ p hp
      obtain ⟨hpI, hpp, _, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpI, hpp⟩
    have hsize : ∀ n ∈ F, d ≤ (S n).card := by
      intro n hn
      obtain ⟨hnI, _, hreps⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hnI
      have hlog_le : Real.log (n : ℝ) ≤ (k + 1 : ℝ) := by
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_hi.le
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by decide) k) hn_lo)
        have h2 := Real.log_le_log hn_pos h1
        rw [Real.log_pow] at h2
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hk1 : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
        push_cast at h2
        nlinarith only [h2, hl2, hk1]
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        have hn2 : 2 ≤ n := (show 2 ≤ 2 ^ k from le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))).trans hn_lo
        exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hlogsq : (Real.log (n : ℝ)) ^ 2 ≤ (k + 1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      have hreps_lo : (2 ^ k : ℝ) / (256 * (k + 1 : ℝ) ^ 2) ≤ (goldbachReps n : ℝ) := by
        have h1 : (2 ^ k : ℝ) / (256 * (k + 1 : ℝ) ^ 2) ≤ (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2) := by
          refine div_le_div₀ (by positivity) (by exact_mod_cast hn_lo) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hlogsq (by norm_num)
        exact h1.trans hreps
      have hcover : (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) ⊆
          S n ∪ Finset.range L := by
        intro p hp
        obtain ⟨hpR, hpp, hnp⟩ := Finset.mem_filter.mp hp
        have hpn : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
        rw [Finset.mem_union]
        by_cases hpL : p < L
        · right; exact Finset.mem_range.mpr hpL
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpp, hpn, hnp⟩
      have hcard_le : (goldbachReps n : ℝ) ≤ ((S n).card : ℝ) + (L : ℝ) := by
        have hN : goldbachReps n ≤ (S n).card + L := by
          unfold goldbachReps
          have := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
          simpa using this
        exact_mod_cast hN
      have hL_le : (L : ℝ) ≤ (2 ^ k : ℝ) / (1000 * (k + 1 : ℝ) ^ 2) := by
        have hpos : (0 : ℝ) < 1000 * (k + 1 : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hpos]
        have hnat : L * (1000 * (k + 1) ^ 2) ≤ 2 ^ k := Nat.div_mul_le_self _ _
        have hR : (L : ℝ) * ((1000 * (k + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; exact hR
      have hd_le : (d : ℝ) ≤ (2 ^ k : ℝ) / (500 * (k + 1 : ℝ) ^ 2) := by
        have hpos : (0 : ℝ) < 500 * (k + 1 : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hpos]
        have hnat : d * (500 * (k + 1) ^ 2) ≤ 2 ^ k := Nat.div_mul_le_self _ _
        have hR : (d : ℝ) * ((500 * (k + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; exact hR
      have hgap : (2 ^ k : ℝ) / (500 * (k + 1 : ℝ) ^ 2) + (2 ^ k : ℝ) / (1000 * (k + 1 : ℝ) ^ 2) ≤
          (2 ^ k : ℝ) / (256 * (k + 1 : ℝ) ^ 2) := by
        have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
        have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        have hrew : (2 ^ k : ℝ) / (256 * (k + 1 : ℝ) ^ 2) -
            ((2 ^ k : ℝ) / (500 * (k + 1 : ℝ) ^ 2) + (2 ^ k : ℝ) / (1000 * (k + 1 : ℝ) ^ 2)) =
            (29 / 32000 : ℝ) * ((2 ^ k : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
          field_simp [hpos.ne']; ring
        have hnn : 0 ≤ (29 / 32000 : ℝ) * ((2 ^ k : ℝ) / ((k + 1 : ℝ) ^ 2)) := by positivity
        linarith only [hrew, hnn]
      exact_mod_cast (show (d : ℝ) ≤ ((S n).card : ℝ) by linarith only [hreps_lo, hcard_le, hL_le, hd_le, hgap])
    obtain ⟨n₀, hn₀⟩ := hFne
    have hdU : d ≤ U.card := (hsize n₀ hn₀).trans (Finset.card_le_card (hsub n₀ hn₀))
    have hUpos_nat : 0 < U.card := lt_of_lt_of_le hd_pos hdU
    let t := 2000 * (k + 1) ^ 3
    obtain ⟨Bk, hBkU, hBkcard, hRbound⟩ := greedy_hitting_set S hsub hd_pos hdU hsize hUpos_nat t
    have hRlt1 : ((F.filter (fun n => Disjoint Bk (S n))).card : ℝ) < 1 := by
      have hU_le : (U.card : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
        have h1 : U.card ≤ (Finset.Icc 0 (2 ^ (k + 1))).card :=
          Finset.card_le_card (fun p hp =>
            Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
        rw [Nat.card_Icc, Nat.sub_zero] at h1
        have h2 : 2 ^ (k + 1) + 1 ≤ 3 * 2 ^ k := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]; omega
        exact_mod_cast (h1.trans h2)
      have hd_ge : (2 : ℝ) ^ k / (600 * (k + 1 : ℝ) ^ 2) ≤ (d : ℝ) := by
        have hpos : (0 : ℝ) < 500 * (k + 1 : ℝ) ^ 2 := by positivity
        have hlt : (2 : ℝ) ^ k / (500 * (k + 1 : ℝ) ^ 2) - 1 < (d : ℝ) := by
          have hnat : 2 ^ k < (d + 1) * (500 * (k + 1) ^ 2) := by
            have := Nat.lt_mul_div_succ (2 ^ k) (by positivity : 0 < 500 * (k + 1) ^ 2)
            dsimp [d]; linarith
          have hR : ((2 ^ k : ℕ) : ℝ) < ((d : ℝ) + 1) * ((500 * (k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR
          have := (div_lt_iff₀ hpos).2 hR
          linarith
        have hbig : (6 : ℝ) ≤ (2 : ℝ) ^ k / (500 * (k + 1 : ℝ) ^ 2) := by
          rw [le_div_iff₀ hpos]
          have h1 : 3000 * (k + 1) ^ 2 ≤ 2 ^ k := by
            have h2k : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
            have h2ge2 : 2 ≤ 2 ^ (k / 2) :=
              le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
            nlinarith only [hpoly, h2k, h2ge2]
          have hR : ((3000 * (k + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at hR; linarith
        have hrew : (2 : ℝ) ^ k / (500 * (k + 1 : ℝ) ^ 2) - (2 : ℝ) ^ k / (600 * (k + 1 : ℝ) ^ 2) =
            (1 / 6 : ℝ) * ((2 : ℝ) ^ k / (500 * (k + 1 : ℝ) ^ 2)) := by
          field_simp [hpos.ne']; ring
        linarith only [hlt, hbig, hrew]
      have hratio : (1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2) ≤ (d : ℝ) / (U.card : ℝ) := by
        have hUposR : (0 : ℝ) < U.card := by exact_mod_cast hUpos_nat
        calc
          (1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2)
              = ((2 : ℝ) ^ k / (600 * (k + 1 : ℝ) ^ 2)) / (3 * (2 : ℝ) ^ k) := by
            have h2k0 : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hk0 : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [h2k0, hk0]; ring
          _ ≤ (d : ℝ) / (U.card : ℝ) := div_le_div₀ (by positivity) hd_ge hUposR hU_le
      have h1sub_le : 1 - (d : ℝ) / (U.card : ℝ) ≤ Real.exp (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2)) := by
        have h1 : 1 - (d : ℝ) / (U.card : ℝ) ≤ 1 + (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2)) := by
          rw [neg_div]; linarith only [hratio]
        exact h1.trans (by linarith [Real.add_one_le_exp (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2))])
      have h1sub_nn : 0 ≤ 1 - (d : ℝ) / (U.card : ℝ) := by
        have hUposR : (0 : ℝ) < U.card := by exact_mod_cast hUpos_nat
        have : (d : ℝ) / (U.card : ℝ) ≤ 1 := (div_le_one hUposR).2 (by exact_mod_cast hdU)
        linarith
      have hpow_le : (1 - (d : ℝ) / (U.card : ℝ)) ^ t ≤ Real.exp (-((k + 1 : ℝ))) := by
        calc
          (1 - (d : ℝ) / (U.card : ℝ)) ^ t
              ≤ (Real.exp (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2))) ^ t :=
                pow_le_pow_left₀ h1sub_nn h1sub_le t
          _ = Real.exp ((t : ℝ) * (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-((k + 1 : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have hk0 : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
                have hsimp : (t : ℝ) * (-(1 : ℝ) / (1800 * (k + 1 : ℝ) ^ 2)) =
                    -(10 / 9 : ℝ) * (k + 1 : ℝ) := by
                  dsimp only [t]; push_cast; field_simp [hk0]; ring
                rw [hsimp]
                have hk1 : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
                linarith only [hk1]
      have hFcard_le : (F.card : ℝ) ≤ (2 : ℝ) ^ k := by
        have h1 : F.card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
        rw [Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega] at h1
        exact_mod_cast h1
      have hprod_lt1 : (2 : ℝ) ^ k * Real.exp (-((k + 1 : ℝ))) < 1 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow_lt : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he1.le k
        have hexp_eq : Real.exp (-((k + 1 : ℝ))) = ((Real.exp 1) ^ k)⁻¹ * (Real.exp 1)⁻¹ := by
          rw [show -((k + 1 : ℝ)) = -(k : ℝ) + (-1 : ℝ) by ring, Real.exp_add,
            Real.exp_neg, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
        rw [hexp_eq]
        have hpos_ek : 0 < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
        have hdiv1 : (2 : ℝ) ^ k * ((Real.exp 1) ^ k)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hpos_ek]; exact hpow_lt
        have hinv_lt1 : (Real.exp 1)⁻¹ < 1 := by
          rw [inv_lt_one_iff₀]; right; linarith [Real.exp_one_gt_d9]
        have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
        calc
          (2 : ℝ) ^ k * (((Real.exp 1) ^ k)⁻¹ * (Real.exp 1)⁻¹)
              = ((2 : ℝ) ^ k * ((Real.exp 1) ^ k)⁻¹) * (Real.exp 1)⁻¹ := by ring
          _ ≤ 1 * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_right hdiv1 hinv_pos.le
          _ < 1 := by linarith
      calc
        ((F.filter (fun n => Disjoint Bk (S n))).card : ℝ)
            ≤ (F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ t := hRbound
        _ ≤ (2 : ℝ) ^ k * Real.exp (-((k + 1 : ℝ))) :=
            mul_le_mul hFcard_le hpow_le (pow_nonneg h1sub_nn t) (by positivity)
        _ < 1 := hprod_lt1
    have hRzero : (F.filter (fun n => Disjoint Bk (S n))).card = 0 := by
      have : (F.filter (fun n => Disjoint Bk (S n))).card < 1 := by exact_mod_cast hRlt1
      omega
    refine ⟨Bk, ?_, hBkcard, ?_⟩
    · intro p hp
      have hpU := Finset.mem_filter.mp (hBkU hp)
      exact ⟨hpU.2, h2half_le_L.trans (Finset.mem_Icc.mp hpU.1).1⟩
    · intro n hn hev hreps
      have hnF : n ∈ F := Finset.mem_filter.mpr ⟨hn, hev, hreps⟩
      have hndisj : ¬ Disjoint Bk (S n) := by
        intro hdisj
        have hmem : n ∈ F.filter (fun m => Disjoint Bk (S m)) := Finset.mem_filter.mpr ⟨hnF, hdisj⟩
        have hpos : 0 < (F.filter (fun m => Disjoint Bk (S m))).card := Finset.card_pos.mpr ⟨n, hmem⟩
        omega
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨p, hpBk, hpSn⟩ := hndisj
      obtain ⟨_, _, hpn, hnp⟩ := Finset.mem_filter.mp hpSn
      exact ⟨p, hpBk, hpn, hnp⟩

theorem window_thin_basis_main :
    ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card : ℝ) ≤ C * Real.sqrt (X : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ,
        T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
        (((Finset.Icc (X - H) X).filter (fun n : ℕ =>
          Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  let Bseq : ℕ → Finset ℕ := fun k =>
    if hk : 46 ≤ k then Classical.choose (exists_dyadic_hitting_primes k hk) else ∅
  have hBseq_spec (k : ℕ) (hk : 46 ≤ k) :
      (∀ p ∈ Bseq k, Nat.Prime p ∧ 2 ^ (k / 2) ≤ p) ∧
      (Bseq k).card ≤ 2000 * (k + 1) ^ 3 ∧
      ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        Even n → (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2) ≤ (goldbachReps n : ℝ) →
        ∃ p ∈ Bseq k, p ≤ n ∧ Nat.Prime (n - p) := by
    simp only [Bseq, dif_pos hk]
    exact Classical.choose_spec (exists_dyadic_hitting_primes k hk)
  let B : Set ℕ := {p : ℕ | ∃ k : ℕ, p ∈ Bseq k}
  refine ⟨B, ?_, ?_, ?_⟩
  · -- Part 1: every p ∈ B is prime
    rintro p ⟨k, hpk⟩
    by_cases hk : 46 ≤ k
    · exact ((hBseq_spec k hk).1 p hpk).1
    · simp only [Bseq, dif_neg hk] at hpk
      exact absurd hpk (Finset.notMem_empty p)
  · -- Part 2: |B ∩ [1, X]| ≤ C * √X for all X ≥ 2
    refine ⟨2000 * (64 : ℝ) ^ 4, by positivity, ?_⟩
    intro X hX2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    let K := 2 * Nat.log 2 X + 2
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B) ⊆
        (Finset.range K).biUnion Bseq := by
      intro p hp
      obtain ⟨hpI, k, hpk⟩ := Finset.mem_filter.mp hp
      have hpX : p ≤ X := (Finset.mem_Icc.mp hpI).2
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_range.mpr ?_, hpk⟩
      by_cases hk : 46 ≤ k
      · have h2p : 2 ^ (k / 2) ≤ X := ((hBseq_spec k hk).1 p hpk).2.trans hpX
        have hlog : k / 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) h2p
        dsimp [K]; omega
      · simp only [Bseq, dif_neg hk] at hpk
        exact absurd hpk (Finset.notMem_empty p)
    have hcard_nat : ((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card ≤ 2000 * K ^ 4 := by
      calc
        ((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card
            ≤ ((Finset.range K).biUnion Bseq).card := Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Finset.range K, (Bseq k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.range K, 2000 * K ^ 3 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
            by_cases hk46 : 46 ≤ k
            · exact (hBseq_spec k hk46).2.1.trans (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hkK 3))
            · simp only [Bseq, dif_neg hk46, Finset.card_empty]; exact Nat.zero_le _
        _ = 2000 * K ^ 4 := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    have hlog2X : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [h1, hl2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    have hlogX_ge : (1 / 2 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hX2 : (2 : ℝ) ≤ X)
      linarith [Real.log_two_gt_d9]
    have hK_le : (K : ℝ) ≤ 8 * Real.log (X : ℝ) := by
      dsimp only [K]; push_cast; linarith only [hlog2X, hlogX_ge]
    have hlog_rpow : Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 := Real.add_one_le_exp (Real.log (X : ℝ) / 8)
      have h2 : Real.exp (Real.log (X : ℝ) / 8) = (X : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
      linarith only [h1, h2]
    have hK_rpow : (K : ℝ) ≤ 64 * (X : ℝ) ^ ((1 : ℝ) / 8) := by linarith only [hK_le, hlog_rpow]
    have hK4 : (K : ℝ) ^ 4 ≤ (64 : ℝ) ^ 4 * Real.sqrt (X : ℝ) := by
      calc
        (K : ℝ) ^ 4 ≤ (64 * (X : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg K) hK_rpow 4
        _ = (64 : ℝ) ^ 4 * ((X : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 := mul_pow _ _ _
        _ = (64 : ℝ) ^ 4 * Real.sqrt (X : ℝ) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 8)) 4, ← Real.rpow_mul hXpos.le]
          norm_num
    have hcard_R : (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card : ℝ) ≤ 2000 * (K : ℝ) ^ 4 := by
      exact_mod_cast hcard_nat
    calc
      (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card : ℝ)
          ≤ 2000 * (K : ℝ) ^ 4 := hcard_R
      _ ≤ 2000 * ((64 : ℝ) ^ 4 * Real.sqrt (X : ℝ)) := mul_le_mul_of_nonneg_left hK4 (by norm_num)
      _ = 2000 * (64 : ℝ) ^ 4 * Real.sqrt (X : ℝ) := by ring
  · -- Part 3: short-window exception bound
    obtain ⟨C, hC, X₁, hX₁, hBound⟩ := short_window_low_bound
    intro ε hε A
    let M₀ : ℕ := 2 ^ 46
    refine ⟨(C + (M₀ : ℝ)) * (2 : ℝ) ^ A, by positivity, ?_⟩
    have hlo := (isLittleO_log_rpow_rpow_atTop ((A : ℝ) + 8) (by norm_num : (0 : ℝ) < 7 / 240)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hev := (hlo.bound zero_lt_one).and (eventually_ge_atTop (max X₁ 10))
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    refine ⟨T, ?_⟩
    intro X H hX hHX hHlo
    obtain ⟨hlit, hbig⟩ := hT X hX
    have hX1 : X₁ ≤ X := (le_max_left _ _).trans hbig
    have hX10 : 10 ≤ X := (le_max_right _ _).trans hbig
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hXge1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
      exact (Real.le_log_iff_exp_le hXpos).2 (by linarith [Real.exp_one_lt_d9])
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hHge_pow : (X : ℝ) ^ ((7 : ℝ) / 120) ≤ (H : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)).trans hHlo
    have hH1 : 1 ≤ H := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / 120) := Real.one_le_rpow hXge1 (by norm_num)
      exact_mod_cast (this.trans hHge_pow)
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
    have hsub : (Finset.Icc (X - H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n) ⊆
        badGoldbachLow X H ∪ Finset.range M₀ := by
      intro n hn
      obtain ⟨hnI, hEven, hno⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_union]
      by_cases hbig_n : M₀ ≤ n
      · left
        have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ M₀) hbig_n
        refine Finset.mem_filter.mpr ⟨hnI, hn4, hEven, ?_⟩
        by_contra hnotlt
        have hnotlt' : (n : ℝ) / (256 * (Real.log (n : ℝ)) ^ 2) ≤ (goldbachReps n : ℝ) := not_lt.mp hnotlt
        let k := Nat.log 2 n
        have hk46 : 46 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hbig_n
        have hn_Ico : n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) :=
          Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩
        obtain ⟨p, hpBk, hpn, hnp⟩ := (hBseq_spec k hk46).2.2 n hn_Ico hEven hnotlt'
        exact hno ⟨p, n - p, ⟨k, hpBk⟩, hnp, Nat.add_sub_of_le hpn⟩
      · right
        exact Finset.mem_range.mpr (by omega)
    have hcard_le : (((Finset.Icc (X - H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤
        (C + (M₀ : ℝ)) * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
      have hN : ((Finset.Icc (X - H) X).filter (fun n : ℕ =>
          Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)).card ≤
          (badGoldbachLow X H).card + M₀ := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simpa using h1
      have hR : (((Finset.Icc (X - H) X).filter (fun n : ℕ =>
          Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤
          ((badGoldbachLow X H).card : ℝ) + (M₀ : ℝ) := by exact_mod_cast hN
      have hbd := hBound X H hX1 hH1 hHX
      have hrt1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
        rw [Real.le_sqrt zero_le_one hHpos.le]; norm_num; exact_mod_cast hH1
      have hlg1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 8 := one_le_pow₀ hlog1
      have hMle : (M₀ : ℝ) ≤ (M₀ : ℝ) * Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 := by nlinarith only [hrt1, hlg1]
        have hM0 : (0 : ℝ) ≤ (M₀ : ℝ) := by positivity
        nlinarith only [h1, hM0]
      linarith
    have hlog_le_X : (Real.log (X : ℝ)) ^ (A + 8) ≤ (X : ℝ) ^ ((7 : ℝ) / 240) := by
      change ‖(Real.log (X : ℝ)) ^ ((A : ℝ) + 8)‖ ≤ 1 * ‖(X : ℝ) ^ ((7 : ℝ) / 240)‖ at hlit
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hlit
      have hpow : (Real.log (X : ℝ)) ^ ((A : ℝ) + 8) = (Real.log (X : ℝ)) ^ (A + 8) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rwa [hpow] at hlit
    have hX_le_rtH : (X : ℝ) ^ ((7 : ℝ) / 240) ≤ Real.sqrt (H : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (X : ℝ) ^ ((7 : ℝ) / 240) = ((X : ℝ) ^ ((7 : ℝ) / 120)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hHge_pow (by norm_num)
    have h1log : (1 + Real.log (X : ℝ)) ^ A ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) A
    have hden_pos : 0 < (1 + Real.log (X : ℝ)) ^ A := by positivity
    have hstep : Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 ≤
        (2 : ℝ) ^ A * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ hden_pos]
      have hprod : (1 + Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 8 ≤
          (2 : ℝ) ^ A * Real.sqrt (H : ℝ) := by
        calc
          (1 + Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 8
              ≤ ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A) * (Real.log (X : ℝ)) ^ 8 :=
            mul_le_mul_of_nonneg_right h1log (by positivity)
          _ = (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (A + 8) := by rw [mul_assoc, ← pow_add]
          _ ≤ (2 : ℝ) ^ A * Real.sqrt (H : ℝ) :=
            mul_le_mul_of_nonneg_left (hlog_le_X.trans hX_le_rtH) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (H : ℝ))
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      calc
        Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8 * (1 + Real.log (X : ℝ)) ^ A
            = Real.sqrt (H : ℝ) * ((1 + Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 8) := by ring
        _ ≤ Real.sqrt (H : ℝ) * ((2 : ℝ) ^ A * Real.sqrt (H : ℝ)) := h1
        _ = (2 : ℝ) ^ A * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
        _ = (2 : ℝ) ^ A * (H : ℝ) := by rw [hsq]
    calc
      (((Finset.Icc (X - H) X).filter (fun n : ℕ =>
          Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)).card : ℝ)
          ≤ (C + (M₀ : ℝ)) * (Real.sqrt (H : ℝ) * (Real.log (X : ℝ)) ^ 8) := by linarith
      _ ≤ (C + (M₀ : ℝ)) * ((2 : ℝ) ^ A * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((C + (M₀ : ℝ)) * (2 : ℝ) ^ A) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring

end GoldbachShortWindowThin

end GoldbachShortWindowThinBasisSection

theorem Conjectures.Goldbach.WindowThinBasis : (by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card:ℝ)≤C*Real.sqrt (X:ℝ)) ∧ ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  simpa using GoldbachShortWindowThin.window_thin_basis_main
