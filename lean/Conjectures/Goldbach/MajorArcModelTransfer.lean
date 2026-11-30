import Mathlib
import Conjectures.Goldbach.MajorArcRamanujanExpansion
import Conjectures.Goldbach.SquareModelLoss

/-!
# Transfer from the Ramanujan model to a local model

`Conjectures.Goldbach.MajorArcRamanujanExpansion` writes the major-arc integral as the
principal window plus, for every denominator `2 ≤ q ≤ Q n`, the integral over the
symmetric window `|β| ≤ Q n / (q * n)` of the Ramanujan model

`ramModel n q u β = ∑ r < q, ∑ s < q, cRZ q (r + s - n) * Sres r β * Sres s β * E (-n β)`.

This module performs the next step of the circle method: it replaces the exponential sum on
each arc by a model `M q β` and shows that the Ramanujan model becomes the model term
`cR q n * (M q β) ^ 2 * E (-n β)`, up to an explicit error. The coefficient `cR q n` is the
Ramanujan sum at `n`, so with the classical local model `M q β = (μ q / φ q) * S n 1 β` the
main term of the denominator `q` is `(μ q / φ q) ^ 2 * cR q n` times the integral of the
squared kernel, which is the singular series in its usual form.

The reusable statements live in `Conjectures.Goldbach.MajorArcModelTransfer_aux`:

* `modelTerm`, `localModel`: the model term of one denominator and the classical local
  model with a real coefficient.
* `sum_phase_neg`, `modelTerm_eq_sum`, `ramModel_sub_modelTerm`: the model term is the sum
  over the reduced numerators of the model, so the difference of the Ramanujan model and
  the model term is the sum over the reduced numerators of the difference of the squares.
* `norm_ramModel_sub_modelTerm_le`: the pointwise bound
  `‖ramModel - model term‖ ≤ φ q * (2 ‖M β‖ e + e ^ 2)` whenever the exponential sum on
  every arc with denominator `q` is within `e` of `M β`.
* `norm_integral_ramModel_sub_modelTerm_le`: the same bound after integration over a
  window, with uniform bounds `‖M β‖ ≤ B` and error `E`.
* `norm_majorU_sub_model_le`: the transfer for the whole major-arc integral, for an
  arbitrary family of models.
* `norm_majorU_sub_singular_le`: the transfer for the classical local model
  `c q * S n 1 β`, with the error
  `∑ q, (2 Q n / (q n)) * φ q * (2 |c q| (n + 1) E q + E q ^ 2)`.

Caveat. The hypotheses are assumptions on the exponential sum on the arcs; they are not
proved here. For the prime weight they are the content of the prime number theorem in
arithmetic progressions with a uniform error, which is the analytic input the major-arc
floor still needs. Nothing in this module evaluates the integrals of the squared kernel or
the singular series.
-/

open MeasureTheory
open Conjectures.Goldbach.MajorArcResidueSplit_aux (E S Sres)
open Conjectures.Goldbach.WeightArcSplit_aux (Q fU majorU)
open Conjectures.Goldbach.MajorArcLocalModel_aux (redRange)
open Conjectures.Goldbach.MajorArcRamanujanExpansion_aux
  (cRZ ramModel principalWindow)
open Conjectures.Goldbach.RamanujanSumBasics_aux (cR)

namespace Conjectures.Goldbach.MajorArcModelTransfer_aux

/-- The model main term of the denominator `q`. -/
noncomputable def modelTerm (n q : ℕ) (M : ℝ → ℂ) (β : ℝ) : ℂ :=
  cR q n * (M β) ^ 2 * E (-(n : ℝ) * β)

/-- The model of the exponential sum on the arcs with denominator `q`, with a real
coefficient `c` and the kernel `S n 1`. -/
noncomputable def localModel (n _q : ℕ) (c : ℝ) (β : ℝ) : ℂ :=
  (c : ℂ) * S n (fun _ => 1) β

lemma continuous_E : Continuous E := by
  unfold E
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma continuous_ramModel (n q : ℕ) (u : ℕ → ℝ) : Continuous (ramModel n q u) := by
  unfold ramModel
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => ?_
  exact continuous_const.mul
    (((Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.continuous_Sres n q r u).mul
      (Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.continuous_Sres n q s u)).mul
      (continuous_E.comp (by fun_prop)))

lemma continuous_S_one (n : ℕ) : Continuous (S n (fun _ => 1)) := by
  unfold S
  exact continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id)))

lemma norm_S_one_le (n : ℕ) (β : ℝ) : ‖S n (fun _ => 1) β‖ ≤ (n : ℝ) + 1 := by
  have h := Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_S_le n (fun _ => 1) β
  have hsum : (∑ k ∈ Finset.range (n + 1), |(1 : ℝ)|) = (n : ℝ) + 1 := by
    simp
  rw [hsum] at h
  exact h

/-- The phase sum over the reduced numerators at the frequency `-n` is the Ramanujan sum
at `n`. -/
lemma sum_phase_neg (q n : ℕ) (hq : 2 ≤ q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ))) = cR q n := by
  rw [← Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.cRZ_neg_nat q n hq]
  unfold cRZ
  refine Finset.sum_congr rfl fun a _ => ?_
  have harg : ((-(n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (q : ℝ) = -(n : ℝ) * (a : ℝ) / (q : ℝ) := by
    push_cast
    ring
  rw [harg]

/-- The model term is the sum over the reduced numerators of the model. -/
theorem modelTerm_eq_sum (n q : ℕ) (M : ℝ → ℂ) (β : ℝ) (hq : 2 ≤ q) :
    modelTerm n q M β = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) * ((M β) ^ 2 * E (-(n : ℝ) * β)) := by
  unfold modelTerm
  rw [← sum_phase_neg q n hq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The difference between the Ramanujan model and the model term is the sum over the
reduced numerators of the difference of the squares. -/
theorem ramModel_sub_modelTerm (n q : ℕ) (u : ℕ → ℝ) (M : ℝ → ℂ) (β : ℝ) (hq : 2 ≤ q) :
    ramModel n q u β - modelTerm n q M β =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          ((S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 - (M β) ^ 2) * E (-(n : ℝ) * β) := by
  rw [Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.ramModel_eq_sum_S_sq n q u β hq,
    modelTerm_eq_sum n q M β hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, sq]
  ring

/-- Pointwise transfer: if the exponential sum on every arc with denominator `q` is within
`e` of the model `M β`, the Ramanujan model is within `φ q` times `2 ‖M‖ e + e ^ 2` of the
model term. -/
theorem norm_ramModel_sub_modelTerm_le (n q : ℕ) (u : ℕ → ℝ) (M : ℝ → ℂ) (β : ℝ) (e : ℝ)
    (hq : 2 ≤ q) (he : 0 ≤ e)
    (hM : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖ ≤ e) :
    ‖ramModel n q u β - modelTerm n q M β‖ ≤
      (Nat.totient q : ℝ) * (2 * ‖M β‖ * e + e ^ 2) := by
  rw [ramModel_sub_modelTerm n q u M β hq]
  have h1 : ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          ((S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 - (M β) ^ 2) * E (-(n : ℝ) * β)‖ ≤
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (2 * ‖M β‖ * e + e ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun a ha => ?_
    have hnorm : ‖E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
        ((S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 - (M β) ^ 2) * E (-(n : ℝ) * β)‖ =
        ‖(S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 - (M β) ^ 2‖ := by
      rw [norm_mul, norm_mul]
      simp only [Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E, mul_one, one_mul]
    rw [hnorm]
    have hsq := Conjectures.Goldbach.SquareModelLoss
      (S n u ((a : ℝ) / (q : ℝ) + β)) (M β)
    have hnn : 0 ≤ 2 * ‖M β‖ + ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖ := by positivity
    have hle := mul_le_mul_of_nonneg_right (hM a ha) hnn
    have hle2 : e * (2 * ‖M β‖ + ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖) ≤
        e * (2 * ‖M β‖ + e) :=
      mul_le_mul_of_nonneg_left (by linarith [hM a ha]) he
    have heq : e * (2 * ‖M β‖ + e) = 2 * ‖M β‖ * e + e ^ 2 := by ring
    linarith
  refine h1.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) =
      (Nat.totient q : ℝ) := by
    have hset : (Finset.range q).filter (fun a => Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime q a) :=
      Finset.filter_congr (fun a _ => Nat.coprime_comm)
    have hnat : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      rw [hset, ← Nat.totient_eq_card_coprime]
    exact_mod_cast hnat
  rw [hcard]

/-- Integrated transfer on one denominator, with uniform bounds on the model and on the
error over the window. -/
theorem norm_integral_ramModel_sub_modelTerm_le (n q : ℕ) (u : ℕ → ℝ) (M : ℝ → ℂ)
    (B Ee : ℝ) (c d : ℝ) (hq : 2 ≤ q) (hcd : c ≤ d) (hcont : Continuous M) (hEe : 0 ≤ Ee)
    (hM : ∀ β ∈ Set.uIcc c d, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖ ≤ Ee)
    (hB : ∀ β ∈ Set.uIcc c d, ‖M β‖ ≤ B) :
    ‖intervalIntegral (ramModel n q u) c d volume -
        cR q n * intervalIntegral (fun β => (M β) ^ 2 * E (-(n : ℝ) * β)) c d volume‖ ≤
      (d - c) * (Nat.totient q : ℝ) * (2 * B * Ee + Ee ^ 2) := by
  have hcontE : Continuous (fun β : ℝ => E (-(n : ℝ) * β)) :=
    continuous_E.comp (continuous_const.mul continuous_id)
  have hint1 : IntervalIntegrable (ramModel n q u) volume c d :=
    (continuous_ramModel n q u).intervalIntegrable (μ := volume) c d
  have hint3 : IntervalIntegrable (modelTerm n q M) volume c d := by
    have hcont3 : Continuous (modelTerm n q M) := by
      unfold modelTerm
      have h1 : Continuous (fun β : ℝ => (M β) ^ 2 * E (-(n : ℝ) * β)) := (hcont.pow 2).mul hcontE
      refine ((continuous_const : Continuous (fun _ : ℝ => cR q n)).mul h1).congr (fun β => ?_)
      have harg : (-(n : ℝ) * β) = -(n * β) := by ring
      rw [harg]
      simp only [Pi.mul_apply]
      ring
    exact hcont3.intervalIntegrable (μ := volume) c d
  have hsub : intervalIntegral (ramModel n q u) c d volume -
      cR q n * intervalIntegral (fun β => (M β) ^ 2 * E (-(n : ℝ) * β)) c d volume =
      intervalIntegral (fun β => ramModel n q u β - modelTerm n q M β) c d volume := by
    rw [intervalIntegral.integral_sub hint1 hint3, ← intervalIntegral.integral_const_mul]
    have hfun : (fun x : ℝ => cR q n * (M x ^ 2 * E (-(n : ℝ) * x))) = modelTerm n q M := by
      ext β
      simp only [modelTerm]
      ring
    rw [hfun]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (Nat.totient q : ℝ) * (2 * B * Ee + Ee ^ 2)) ?_).trans_eq ?_
  · intro β hβ
    have hβ' : β ∈ Set.uIcc c d := Set.uIoc_subset_uIcc hβ
    have hpt := norm_ramModel_sub_modelTerm_le n q u M β Ee hq hEe (hM β hβ')
    have hBβ := hB β hβ'
    have hφ : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
    have hstep : 2 * ‖M β‖ * Ee + Ee ^ 2 ≤ 2 * B * Ee + Ee ^ 2 := by
      have h2 : 2 * ‖M β‖ * Ee ≤ 2 * B * Ee :=
        mul_le_mul_of_nonneg_right (by linarith) hEe
      linarith
    exact hpt.trans (mul_le_mul_of_nonneg_left hstep hφ)
  · rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
    ring

/-- The transfer for the whole major-arc integral, for an arbitrary family of models. -/
theorem norm_majorU_sub_model_le (n : ℕ) (u : ℕ → ℝ) (M : ℕ → ℝ → ℂ) (B Ee : ℕ → ℝ)
    (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n)
    (hcont : ∀ q ∈ Finset.Icc 2 (Q n), Continuous (M q))
    (hEe : ∀ q ∈ Finset.Icc 2 (Q n), 0 ≤ Ee q)
    (hM : ∀ q ∈ Finset.Icc 2 (Q n),
      ∀ β ∈ Set.uIcc (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖S n u ((a : ℝ) / (q : ℝ) + β) - M q β‖ ≤ Ee q)
    (hB : ∀ q ∈ Finset.Icc 2 (Q n),
      ∀ β ∈ Set.uIcc (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖M q β‖ ≤ B q) :
    ‖majorU n u - principalWindow n u -
        ∑ q ∈ Finset.Icc 2 (Q n),
          cR q n * intervalIntegral (fun β => (M q β) ^ 2 * E (-(n : ℝ) * β))
            (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume‖ ≤
      ∑ q ∈ Finset.Icc 2 (Q n),
        2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
          (2 * B q * Ee q + (Ee q) ^ 2) := by
  rw [Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.majorU_eq_ramanujan n u hn1 hn]
  have hrew : principalWindow n u +
        (∑ q ∈ Finset.Icc 2 (Q n),
          intervalIntegral (ramModel n q u) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) -
      principalWindow n u -
      ∑ q ∈ Finset.Icc 2 (Q n),
        cR q n * intervalIntegral (fun β => (M q β) ^ 2 * E (-(n : ℝ) * β))
          (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume =
      ∑ q ∈ Finset.Icc 2 (Q n),
        (intervalIntegral (ramModel n q u) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume -
          cR q n * intervalIntegral (fun β => (M q β) ^ 2 * E (-(n : ℝ) * β))
            (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) := by
    rw [add_sub_cancel_left, Finset.sum_sub_distrib]
  rw [hrew]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have hcd : -(Q n : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
    rw [neg_div]
    linarith [show (0 : ℝ) ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) by positivity]
  have h := norm_integral_ramModel_sub_modelTerm_le n q u (M q) (B q) (Ee q)
    (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
    hq2 hcd (hcont q hq) (hEe q hq) (hM q hq) (hB q hq)
  have hlen : ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) - -(Q n : ℝ) / ((q : ℝ) * (n : ℝ)) =
      2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by ring
  rw [hlen] at h
  exact h

/-- The transfer for the classical local model `c q * S n 1 β`: the major-arc integral is
the principal window plus the singular-series terms `(c q) ^ 2 * cR q n` times the
integrals of the squared kernel, up to the explicit error. -/
theorem norm_majorU_sub_singular_le (n : ℕ) (u : ℕ → ℝ) (c Ee : ℕ → ℝ)
    (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n)
    (hEe : ∀ q ∈ Finset.Icc 2 (Q n), 0 ≤ Ee q)
    (hM : ∀ q ∈ Finset.Icc 2 (Q n),
      ∀ β ∈ Set.uIcc (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖S n u ((a : ℝ) / (q : ℝ) + β) - localModel n q (c q) β‖ ≤ Ee q) :
    ‖majorU n u - principalWindow n u -
        ∑ q ∈ Finset.Icc 2 (Q n),
          ((c q : ℂ) ^ 2 * cR q n) *
            intervalIntegral (fun β => (S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β))
              (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume‖ ≤
      ∑ q ∈ Finset.Icc 2 (Q n),
        2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
          (2 * (|c q| * ((n : ℝ) + 1)) * Ee q + (Ee q) ^ 2) := by
  have hcont : ∀ q ∈ Finset.Icc 2 (Q n), Continuous (localModel n q (c q)) := by
    intro q _
    unfold localModel
    exact continuous_const.mul (continuous_S_one n)
  have hB : ∀ q ∈ Finset.Icc 2 (Q n),
      ∀ β ∈ Set.uIcc (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖localModel n q (c q) β‖ ≤ |c q| * ((n : ℝ) + 1) := by
    intro q _ β _
    unfold localModel
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_S_one_le n β) (abs_nonneg _)
  have h := norm_majorU_sub_model_le n u (fun q => localModel n q (c q))
    (fun q => |c q| * ((n : ℝ) + 1)) Ee hn1 hn hcont hEe hM hB
  have hterm : ∀ q ∈ Finset.Icc 2 (Q n),
      cR q n * intervalIntegral (fun β => (localModel n q (c q) β) ^ 2 * E (-(n : ℝ) * β))
          (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume =
        ((c q : ℂ) ^ 2 * cR q n) *
          intervalIntegral (fun β => (S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β))
            (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume := by
    intro q _
    have hint : IntervalIntegrable (fun β => (S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β))
        volume (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) :=
      ((continuous_S_one n).pow 2).mul
        (continuous_E.comp (continuous_const.mul continuous_id)) |>.intervalIntegrable
        (μ := volume) _ _
    have hcongr : (fun β => (localModel n q (c q) β) ^ 2 * E (-(n : ℝ) * β)) =
        fun β => (c q : ℂ) ^ 2 * ((S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β)) := by
      ext β
      unfold localModel
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  have hsum : (∑ q ∈ Finset.Icc 2 (Q n),
        cR q n * intervalIntegral (fun β => (localModel n q (c q) β) ^ 2 * E (-(n : ℝ) * β))
          (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) =
      ∑ q ∈ Finset.Icc 2 (Q n),
        ((c q : ℂ) ^ 2 * cR q n) *
          intervalIntegral (fun β => (S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β))
            (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume :=
    Finset.sum_congr rfl fun q hq => hterm q hq
  rw [hsum] at h
  exact h.trans le_rfl

end Conjectures.Goldbach.MajorArcModelTransfer_aux

open Conjectures.Goldbach.MajorArcModelTransfer_aux

/-- The transfer from the Ramanujan model of the major arcs to a local model: a uniform
approximation of the exponential sum on the arcs with denominator `q` by `M β` makes the
Ramanujan model equal to `cR q n * (M β) ^ 2 * E (-n β)` up to `φ q * (2 ‖M β‖ e + e ^ 2)`,
and for the classical local model `c q * S n 1 β` the whole major-arc integral is the
principal window plus the singular-series terms up to an explicit error. -/
theorem Conjectures.Goldbach.MajorArcModelTransfer :
    (∀ (n q : ℕ) (u : ℕ → ℝ) (M : ℝ → ℂ) (β : ℝ) (e : ℝ), 2 ≤ q → 0 ≤ e →
      (∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖ ≤ e) →
      ‖ramModel n q u β - cR q n * (M β) ^ 2 * E (-(n : ℝ) * β)‖ ≤
        (Nat.totient q : ℝ) * (2 * ‖M β‖ * e + e ^ 2)) ∧
    (∀ (n : ℕ) (u : ℕ → ℝ) (c Ee : ℕ → ℝ), 1 ≤ n → 2 * ((Nat.log 2 (n + 2)) ^ 2) ^ 2 < n →
      (∀ q ∈ Finset.Icc 2 (Q n), 0 ≤ Ee q) →
      (∀ q ∈ Finset.Icc 2 (Q n),
        ∀ β ∈ Set.uIcc (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))),
          ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖S n u ((a : ℝ) / (q : ℝ) + β) - (c q : ℂ) * S n (fun _ => 1) β‖ ≤ Ee q) →
      ‖majorU n u - principalWindow n u -
          ∑ q ∈ Finset.Icc 2 (Q n),
            ((c q : ℂ) ^ 2 * cR q n) *
              intervalIntegral (fun β => (S n (fun _ => 1) β) ^ 2 * E (-(n : ℝ) * β))
                (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume‖ ≤
        ∑ q ∈ Finset.Icc 2 (Q n),
          2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
            (2 * (|c q| * ((n : ℝ) + 1)) * Ee q + (Ee q) ^ 2)) := by
  refine ⟨fun n q u M β e hq he hM => norm_ramModel_sub_modelTerm_le n q u M β e hq he hM,
    fun n u c Ee hn1 hn hEe hM => norm_majorU_sub_singular_le n u c Ee hn1 hn hEe hM⟩
