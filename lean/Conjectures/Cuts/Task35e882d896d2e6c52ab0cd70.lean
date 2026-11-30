import Conjectures.Cuts.Task0932c9cf2f5aa50224940efd
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Main
import Mathlib
import Mathlib.NumberTheory.DiophantineApproximation.Basic

section BundlePart0
open Finset MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Conjectures.Goldbach.LocalizedConvolutionEnergy

noncomputable section


theorem sub_le_integral_abs_deriv_right {f f' : ℝ → ℝ} {a x b : ℝ}
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f')
    (hax : a ≤ x) (hxb : x ≤ b) :
    f b - f x ≤ ∫ y in a..b, |f' y| := by
  have he : (∫ y in x..b, f' y) = f b - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hc.intervalIntegrable x b)
  rw [← he]
  exact (le_abs_self _).trans
    ((intervalIntegral.abs_integral_le_integral_abs hxb).trans
      (intervalIntegral.integral_mono_interval hax hxb le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hc.abs.intervalIntegrable a b)))


theorem sub_le_integral_abs_deriv_left {f f' : ℝ → ℝ} {a x b : ℝ}
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f')
    (hax : a ≤ x) (hxb : x ≤ b) :
    f a - f x ≤ ∫ y in a..b, |f' y| := by
  have he : (∫ y in a..x, f' y) = f x - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hc.intervalIntegrable a x)
  rw [show f a - f x = -∫ y in a..x, f' y by rw [he]; ring]
  exact (neg_le_abs _).trans
    ((intervalIntegral.abs_integral_le_integral_abs hax).trans
      (intervalIntegral.integral_mono_interval le_rfl hax hxb
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hc.abs.intervalIntegrable a b)))


theorem sub_le_total_variation {f f' : ℝ → ℝ} {a b x y : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x - f y ≤ ∫ t in a..b, |f' t| := by
  rcases le_total y x with hyx | hxy
  · exact (sub_le_integral_abs_deriv_right hd hc hy.1 hyx).trans
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hc.abs.intervalIntegrable a b))
  · exact (sub_le_integral_abs_deriv_left hd hc hxy hy.2).trans
      (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hc.abs.intervalIntegrable a b))


theorem interval_length_mul_value_le {f f' : ℝ → ℝ} {a b x : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hx : x ∈ Icc a b) :
    (b - a) * f x ≤ (∫ t in a..b, f t) +
      (b - a) * ∫ t in a..b, |f' t| := by
  have hf : Continuous f := (show Differentiable ℝ f from
    fun t => (hd t).differentiableAt).continuous
  let v : ℝ := ∫ t in a..b, |f' t|
  have hp (y : ℝ) (hy : y ∈ Icc a b) : f x ≤ f y + v := by
    have := sub_le_total_variation hd hc hx hy
    dsimp [v]
    linarith
  have hi : (∫ _t in a..b, f x) ≤ ∫ t in a..b, f t + v :=
    intervalIntegral.integral_mono_on (hx.1.trans hx.2)
      (continuous_const.intervalIntegrable a b)
      ((hf.add continuous_const).intervalIntegrable a b) hp
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hf.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const] at hi
  simpa only [v, smul_eq_mul] using hi



theorem weighted_interval_length_mul_le {f f' w : ℝ → ℝ} {a b Theta : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hw : Continuous w) (hab : a ≤ b)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hmass : (∫ t in a..b, w t) ≤ Theta) :
    (b - a) * (∫ t in a..b, w t * f t) ≤
      Theta * ((∫ t in a..b, f t) + (b - a) * ∫ t in a..b, |f' t|) := by
  have hf : Continuous f := (show Differentiable ℝ f from
    fun t => (hd t).differentiableAt).continuous
  let B : ℝ := (∫ t in a..b, f t) + (b - a) * ∫ t in a..b, |f' t|
  have hB : 0 ≤ B := by
    apply add_nonneg
    · exact intervalIntegral.integral_nonneg hab hf0
    · exact mul_nonneg (sub_nonneg.mpr hab)
        (intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _))
  have hi : (∫ t in a..b, (b-a) * (w t * f t)) ≤
      ∫ t in a..b, w t * B := by
    apply intervalIntegral.integral_mono_on hab
    · exact (continuous_const.mul (hw.mul hf)).intervalIntegrable a b
    · exact (hw.mul continuous_const).intervalIntegrable a b
    · intro t ht
      have hp := mul_le_mul_of_nonneg_left
        (interval_length_mul_value_le hd hc ht) (hw0 t ht)
      dsimp [B] at *
      nlinarith only [hp]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hi
  exact hi.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmass hB)



theorem weighted_cell_le {f f' w : ℝ → ℝ} {a b Theta H : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hw : Continuous w) (hab : a ≤ b) (hH : 0 < H)
    (hlen : H * (b-a) = 1)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hmass : (∫ t in a..b, w t) ≤ Theta) :
    (∫ t in a..b, w t * f t) ≤
      Theta * (H * (∫ t in a..b, f t) + ∫ t in a..b, |f' t|) := by
  have hi := mul_le_mul_of_nonneg_left
    (weighted_interval_length_mul_le hd hc hw hab hf0 hw0 hmass) hH.le
  calc
    (∫ t in a..b, w t * f t) = H * ((b-a) * (∫ t in a..b, w t * f t)) := by
      rw [← mul_assoc, hlen, one_mul]
    _ ≤ H * (Theta * ((∫ t in a..b, f t) + (b-a) * ∫ t in a..b, |f' t|)) := hi
    _ = Theta * (H * (∫ t in a..b, f t) + (H * (b-a)) * ∫ t in a..b, |f' t|) := by ring
    _ = _ := by rw [hlen, one_mul]



theorem weighted_uniform_partition_le {f f' w : ℝ → ℝ} {Theta : ℝ}
    (h : ℕ) (hh : 0 < h)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hw : Continuous w) (hf0 : ∀ t, 0 ≤ f t) (hw0 : ∀ t, 0 ≤ w t)
    (hmass : ∀ k < h,
      (∫ t in (k:ℝ)/(h:ℝ)..((k+1:ℕ):ℝ)/(h:ℝ), w t) ≤ Theta) :
    (∫ t in (0:ℝ)..1, w t * f t) ≤
      Theta * ((h:ℝ) * (∫ t in (0:ℝ)..1, f t) + ∫ t in (0:ℝ)..1, |f' t|) := by
  have hH : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hf : Continuous f := (show Differentiable ℝ f from
    fun t => (hd t).differentiableAt).continuous
  let a : ℕ → ℝ := fun k => (k:ℝ)/(h:ℝ)
  have hs (g : ℝ → ℝ) (hg : Continuous g) :
      (∑ k ∈ range h, ∫ t in a k..a (k+1), g t) = ∫ t in (0:ℝ)..1, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hg.intervalIntegrable (a k) (a (k+1)))]
    simp [a, ne_of_gt hH]
  have hcell (k : ℕ) (hk : k ∈ range h) :
      (∫ t in a k..a (k+1), w t * f t) ≤
        Theta * ((h:ℝ) * (∫ t in a k..a (k+1), f t) +
          ∫ t in a k..a (k+1), |f' t|) := by
    apply weighted_cell_le hd hc hw
    · dsimp [a]
      apply div_le_div_of_nonneg_right _ hH.le
      exact_mod_cast Nat.le_succ k
    · exact hH
    · dsimp [a]
      push_cast
      field_simp
      ring
    · exact fun t _ => hf0 t
    · exact fun t _ => hw0 t
    · exact hmass k (mem_range.mp hk)
  have hi := Finset.sum_le_sum hcell
  rw [hs (fun t => w t * f t) (hw.mul hf)] at hi
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs f hf, hs (fun t => |f' t|) hc.abs] at hi
  exact hi


theorem norm_sq_hasDerivAt {P P' : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt P (P' t) t) (t : ℝ) :
    HasDerivAt (fun x => ‖P x‖ ^ 2) (2 * inner ℝ (P t) (P' t)) t :=
  (hd t).norm_sq


theorem norm_sq_gradient_bound (z v : ℂ) :
    |2 * inner ℝ z v| ≤ 2 * (‖z‖ * ‖v‖) := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)



theorem weighted_norm_sq_le {P P' : ℝ → ℂ} {w : ℝ → ℝ} {Theta : ℝ}
    (h : ℕ) (hh : 0 < h)
    (hd : ∀ t, HasDerivAt P (P' t) t) (hc : Continuous P')
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hmass : ∀ k < h,
      (∫ t in (k:ℝ)/(h:ℝ)..((k+1:ℕ):ℝ)/(h:ℝ), w t) ≤ Theta)
    (hTheta : 0 ≤ Theta) :
    (∫ t in (0:ℝ)..1, w t * ‖P t‖ ^ 2) ≤
      Theta * ((h:ℝ) * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) +
        2 * ∫ t in (0:ℝ)..1, ‖P t‖ * ‖P' t‖) := by
  have hp : Continuous P := (show Differentiable ℝ P from
    fun t => (hd t).differentiableAt).continuous
  have hg : Continuous (fun t => 2 * inner ℝ (P t) (P' t)) :=
    continuous_const.mul (hp.inner hc)
  have hi := weighted_uniform_partition_le h hh (norm_sq_hasDerivAt hd) hg hw
    (fun _ => sq_nonneg _) hw0 hmass
  have hv : (∫ t in (0:ℝ)..1, |2 * inner ℝ (P t) (P' t)|) ≤
      2 * ∫ t in (0:ℝ)..1, ‖P t‖ * ‖P' t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hg.abs.intervalIntegrable 0 1)
      ((continuous_const.mul (hp.norm.mul hc.norm)).intervalIntegrable 0 1)
      (fun t _ => norm_sq_gradient_bound _ _)
  exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hTheta)





theorem norm_product_le_of_derivative_energy {P P' : ℝ → ℂ} {K : ℝ}
    (hp : Continuous P) (hp' : Continuous P') (hK : 0 < K)
    (hBernstein : (∫ t in (0:ℝ)..1, ‖P' t‖ ^ 2) ≤
      K ^ 2 * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) :
    2 * (∫ t in (0:ℝ)..1, ‖P t‖ * ‖P' t‖) ≤
      2 * K * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) := by
  have hi : (∫ t in (0:ℝ)..1, (2*K) * (‖P t‖ * ‖P' t‖)) ≤
      ∫ t in (0:ℝ)..1, K^2 * ‖P t‖^2 + ‖P' t‖^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (continuous_const.mul (hp.norm.mul hp'.norm)).intervalIntegrable 0 1
    · exact ((continuous_const.mul (hp.norm.pow 2)).add
        (hp'.norm.pow 2)).intervalIntegrable 0 1
    · intro t _
      nlinarith only [sq_nonneg (K * ‖P t‖ - ‖P' t‖)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (f := fun t : ℝ => K^2 * ‖P t‖^2) (g := fun t : ℝ => ‖P' t‖^2)
      ((continuous_const.mul (hp.norm.pow 2)).intervalIntegrable 0 1)
      ((hp'.norm.pow 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hi
  apply (mul_le_mul_iff_right₀ hK).mp
  nlinarith only [hi, hBernstein]




theorem weighted_norm_sq_le_of_derivative_energy
    {P P' : ℝ → ℂ} {w : ℝ → ℝ} {Theta K : ℝ}
    (h : ℕ) (hh : 0 < h)
    (hd : ∀ t, HasDerivAt P (P' t) t) (hc : Continuous P')
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hmass : ∀ k < h,
      (∫ t in (k:ℝ)/(h:ℝ)..((k+1:ℕ):ℝ)/(h:ℝ), w t) ≤ Theta)
    (hTheta : 0 ≤ Theta) (hK : 0 < K)
    (hBernstein : (∫ t in (0:ℝ)..1, ‖P' t‖ ^ 2) ≤
      K ^ 2 * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) :
    (∫ t in (0:ℝ)..1, w t * ‖P t‖ ^ 2) ≤
      Theta * (((h:ℝ) + 2*K) * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) := by
  have hp : Continuous P := (show Differentiable ℝ P from
    fun t => (hd t).differentiableAt).continuous
  have hi := weighted_norm_sq_le h hh hd hc hw hw0 hmass hTheta
  have hprod := norm_product_le_of_derivative_energy hp hc hK hBernstein
  calc
    _ ≤ Theta * ((h:ℝ) * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) +
      2 * (∫ t in (0:ℝ)..1, ‖P t‖ * ‖P' t‖)) := hi
    _ ≤ Theta * ((h:ℝ) * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) +
      2*K * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod) hTheta
    _ = _ := by ring



theorem weighted_norm_sq_le_one_add_four_pi
    {P P' : ℝ → ℂ} {w : ℝ → ℝ} {Theta : ℝ}
    (h : ℕ) (hh : 0 < h)
    (hd : ∀ t, HasDerivAt P (P' t) t) (hc : Continuous P')
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hmass : ∀ k < h,
      (∫ t in (k:ℝ)/(h:ℝ)..((k+1:ℕ):ℝ)/(h:ℝ), w t) ≤ Theta)
    (hTheta : 0 ≤ Theta)
    (hBernstein : (∫ t in (0:ℝ)..1, ‖P' t‖ ^ 2) ≤
      (2 * Real.pi * (h:ℝ)) ^ 2 * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) :
    (∫ t in (0:ℝ)..1, w t * ‖P t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * (h:ℝ) * Theta * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) := by
  have hH : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hK : 0 < 2 * Real.pi * (h:ℝ) := by positivity
  have hi := weighted_norm_sq_le_of_derivative_energy h hh hd hc hw hw0
    hmass hTheta hK hBernstein
  convert hi using 1
  ring



theorem cell_mass_le_of_symmetric_windows {w : ℝ → ℝ} {Theta : ℝ}
    (h : ℕ) (hh : 0 < h) (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hWindow : ∀ alpha : ℝ,
      (∫ t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)), w t) ≤ Theta) :
    ∀ k < h, (∫ t in (k:ℝ)/(h:ℝ)..((k+1:ℕ):ℝ)/(h:ℝ), w t) ≤ Theta := by
  intro k hk
  have hH : (0 : ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hleft : (k:ℝ)/(h:ℝ) - 1/(h:ℝ) ≤ (k:ℝ)/(h:ℝ) := by
    linarith [one_div_nonneg.mpr hH.le]
  have hmid : (k:ℝ)/(h:ℝ) ≤ ((k+1:ℕ):ℝ)/(h:ℝ) := by
    apply div_le_div_of_nonneg_right _ hH.le
    exact_mod_cast Nat.le_succ k
  have hright : ((k+1:ℕ):ℝ)/(h:ℝ) ≤ (k:ℝ)/(h:ℝ) + 1/(h:ℝ) := by
    push_cast
    rw [add_div]
  exact (intervalIntegral.integral_mono_interval hleft hmid hright
    (Filter.Eventually.of_forall hw0)
    (hw.intervalIntegrable _ _)).trans (hWindow _)


def convolution (a b : ℤ →₀ ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ a.support, a k * b (n-k)


def localizedEnergy (a b : ℤ →₀ ℂ) (M : ℤ) (h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc M (M + (h:ℤ)), ‖convolution a b n‖ ^ 2


def fourierPolynomial (b : ℤ →₀ ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ b.support, b k * Complex.exp ((2 * Real.pi * (k:ℝ) * t : ℝ) * Complex.I)



def theta (h : ℕ) (b : ℤ →₀ ℂ) : ℝ :=
  sSup (Set.range (fun alpha : ℝ =>
    ∫ t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)), ‖fourierPolynomial b t‖ ^ 2))



theorem continuous_fourierPolynomial (b : ℤ →₀ ℂ) :
    Continuous (fourierPolynomial b) := by
  unfold fourierPolynomial
  fun_prop


theorem norm_fourierPolynomial_le (b : ℤ →₀ ℂ) (t : ℝ) :
    ‖fourierPolynomial b t‖ ≤ ∑ k ∈ b.support, ‖b k‖ := by
  unfold fourierPolynomial
  calc
    _ ≤ ∑ k ∈ b.support,
        ‖b k * Complex.exp ((2 * Real.pi * (k:ℝ) * t : ℝ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]


theorem fourier_window_mass_le (h : ℕ) (hh : 0 < h) (b : ℤ →₀ ℂ) (alpha : ℝ) :
    (∫ t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)), ‖fourierPolynomial b t‖ ^ 2) ≤
      (2/(h:ℝ)) * (∑ k ∈ b.support, ‖b k‖)^2 := by
  have hH : (0 : ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hab : alpha - 1/(h:ℝ) ≤ alpha + 1/(h:ℝ) := by
    have : (0 : ℝ) ≤ 1/(h:ℝ) := by positivity
    linarith
  have hB : (0:ℝ) ≤ ∑ k ∈ b.support, ‖b k‖ := by positivity
  have hs (t : ℝ) : ‖fourierPolynomial b t‖^2 ≤ (∑ k ∈ b.support, ‖b k‖)^2 := by
    have := norm_fourierPolynomial_le b t
    have := norm_nonneg (fourierPolynomial b t)
    nlinarith
  calc
    _ ≤ ∫ _t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)),
        (∑ k ∈ b.support, ‖b k‖)^2 :=
      intervalIntegral.integral_mono_on hab
        (((continuous_fourierPolynomial b).norm.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => hs t)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring


theorem bddAbove_fourier_window_mass (h : ℕ) (hh : 0 < h) (b : ℤ →₀ ℂ) :
    BddAbove (Set.range (fun alpha : ℝ =>
      ∫ t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)), ‖fourierPolynomial b t‖ ^ 2)) := by
  refine ⟨(2/(h:ℝ)) * (∑ k ∈ b.support, ‖b k‖)^2, ?_⟩
  rintro y ⟨alpha, rfl⟩
  exact fourier_window_mass_le h hh b alpha


theorem fourier_window_mass_le_theta (h : ℕ) (hh : 0 < h) (b : ℤ →₀ ℂ) (alpha : ℝ) :
    (∫ t in (alpha - 1/(h:ℝ))..(alpha + 1/(h:ℝ)), ‖fourierPolynomial b t‖ ^ 2) ≤
      theta h b :=
  le_csSup (bddAbove_fourier_window_mass h hh b) (Set.mem_range_self alpha)


theorem theta_nonneg (h : ℕ) (hh : 0 < h) (b : ℤ →₀ ℂ) : 0 ≤ theta h b := by
  have hH : (0 : ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hab : (0:ℝ) - 1/(h:ℝ) ≤ 0 + 1/(h:ℝ) := by
    have : (0 : ℝ) ≤ 1/(h:ℝ) := by positivity
    linarith
  exact (intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)).trans
    (fourier_window_mass_le_theta h hh b 0)




theorem fourier_weighted_norm_sq_le_one_add_four_pi
    {P P' : ℝ → ℂ} (h : ℕ) (hh : 0 < h) (b : ℤ →₀ ℂ)
    (hd : ∀ t, HasDerivAt P (P' t) t) (hc : Continuous P')
    (hBernstein : (∫ t in (0:ℝ)..1, ‖P' t‖ ^ 2) ≤
      (2 * Real.pi * (h:ℝ)) ^ 2 * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2)) :
    (∫ t in (0:ℝ)..1, ‖fourierPolynomial b t‖ ^ 2 * ‖P t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * (h:ℝ) * theta h b * (∫ t in (0:ℝ)..1, ‖P t‖ ^ 2) := by
  apply weighted_norm_sq_le_one_add_four_pi h hh hd hc
    ((continuous_fourierPolynomial b).norm.pow 2) (fun _ => sq_nonneg _)
  · exact cell_mass_le_of_symmetric_windows h hh
      ((continuous_fourierPolynomial b).norm.pow 2) (fun _ => sq_nonneg _)
      (fourier_window_mass_le_theta h hh b)
  · exact theta_nonneg h hh b
  · exact hBernstein


noncomputable def Ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Ex_int (m : ℤ) : Ex (m : ℝ) = 1 := by
  unfold Ex
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, h2, Complex.exp_int_mul_two_pi_mul_I]

lemma Ex_conj (x : ℝ) : (starRingEnd ℂ) (Ex x) = Ex (-x) := by
  unfold Ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  unfold Ex
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_Ex : Continuous Ex := by
  unfold Ex
  fun_prop

lemma orth (m : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), Ex ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrewrite : (∫ t in a..(a + 1), Ex ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold Ex
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmr : (m : ℝ) ≠ 0 := by
      intro hzero
      exact hm (by exact_mod_cast hzero)
    have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_eq_zero] using h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hval : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have h := Ex_int m
      unfold Ex at h
      exact h
    have hexp : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) := by
      have hcast : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, mul_add, Complex.exp_add, mul_one, hval, mul_one]
    rw [hexp, sub_self, zero_div]
    simp [hm]

lemma parseval (s : Finset ℤ) (z : ℤ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ k ∈ s, z k * Ex ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, ‖z k‖ ^ 2 := by
  classical
  set S : ℝ → ℂ := fun t => ∑ k ∈ s, z k * Ex ((k : ℝ) * t) with hSdef
  set W : ℝ → ℂ := fun t => ∑ k ∈ s, ∑ j ∈ s,
    ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) with hWdef
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = W t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [hSdef, hWdef]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Ex_conj]
    have hmul : Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t) = Ex (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← Ex_add]
      congr 1
      ring
    calc
      ((starRingEnd ℂ) (z k) * Ex (-((k : ℝ) * t))) * (z j * Ex ((j : ℝ) * t)) =
          ((starRingEnd ℂ) (z k) * z j) * (Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t)) := by ring
      _ = ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) := by rw [hmul]
  have hint_single : ∀ (c : ℂ) (b : ℝ),
      IntervalIntegrable (fun t : ℝ => c * Ex (b * t)) volume a (a + 1) := by
    intro c b
    exact (continuous_const.mul (continuous_Ex.comp (by fun_prop))).intervalIntegrable _ _
  have hint_W : IntervalIntegrable W volume a (a + 1) := by
    simp only [hWdef]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (continuous_Ex.comp (by fun_prop))))).intervalIntegrable _ _
  have hmain : (∫ t in a..(a + 1), W t) = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hWdef]
    have houter (k : ℤ) (hk : k ∈ s) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) volume a (a + 1) := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (continuous_Ex.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ s, (∫ t in a..(a + 1), ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) = ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      have hii : ∀ j ∈ s, IntervalIntegrable
          (fun t : ℝ => ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t))
          volume a (a + 1) := fun j hj => hint_single _ _
      rw [intervalIntegral.integral_finsetSum hii]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      have ho : (∫ t in a..(a + 1), Ex (((j : ℝ) - (k : ℝ)) * t))
          = (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
        rw [hm]
        exact orth _ a
      rw [ho]
    calc
      (∑ k ∈ s, ∫ t in a..(a + 1), ∑ j ∈ s,
          ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) =
          ∑ k ∈ s, ∑ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ∑ k ∈ s, (starRingEnd ℂ) (z k) * z k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hdiag : ∀ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) =
            (if j = k then (starRingEnd ℂ) (z k) * z j else 0) := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            simp
          · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
              intro hz
              exact hjk (by omega)
            simp [hne, hjk]
        rw [Finset.sum_congr rfl hdiag,
          Finset.sum_eq_single k (fun b hb hbk => by simp [hbk]) (fun hk' => absurd hk hk')]
        simp
      _ = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro k hk
        have hz : (starRingEnd ℂ) (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
          have h := Complex.normSq_eq_conj_mul_self (z := z k)
          rw [Complex.normSq_eq_norm_sq] at h
          exact h.symm
        rw [hz]
        push_cast
        ring
  have hre : (∫ t in a..(a + 1), (W t).re) = (∫ t in a..(a + 1), W t).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show a ≤ a + 1 by linarith, ite_true, one_smul]
    exact integral_re hint_W.def'
  calc
    (∫ t in a..(a + 1), ‖S t‖ ^ 2) = ∫ t in a..(a + 1), (W t).re := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (∫ t in a..(a + 1), W t).re := hre
    _ = ∑ k ∈ s, ‖z k‖ ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

lemma hasDerivAt_Ex (lam t : ℝ) :
    HasDerivAt (fun s : ℝ => Ex (lam * s))
      (Ex (lam * t) * (((2 * Real.pi * lam : ℝ) : ℂ) * Complex.I)) t := by
  have hreal : HasDerivAt (fun s : ℝ => 2 * Real.pi * (lam * s)) (2 * Real.pi * lam) t := by
    have h1 : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 : HasDerivAt (fun s : ℝ => Real.pi * (lam * s)) (Real.pi * lam) t := by
      simpa using h1.const_mul Real.pi
    simpa [mul_assoc] using h2.const_mul 2
  have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * (lam * s) : ℝ) : ℂ))
      ((2 * Real.pi * lam : ℝ) : ℂ) t := hreal.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * (lam * s) : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * lam : ℝ) : ℂ) * Complex.I) t := h1.mul_const Complex.I
  have h3 := h2.cexp
  simpa only [Ex] using h3


lemma fourierPolynomial_eq_sum_Ex_aux (b : ℤ →₀ ℂ) (t : ℝ) :
    fourierPolynomial b t = ∑ k ∈ b.support, b k * Ex ((k:ℝ)*t) := by
  simp only [fourierPolynomial, Ex, mul_assoc]

lemma integral_fourierPolynomial_mul_Ex_neg_aux (b : ℤ →₀ ℂ) (n : ℤ) :
    (∫ t in (0:ℝ)..1, fourierPolynomial b t * Ex (-((n:ℝ)*t))) = b n := by
  classical
  have hp (t : ℝ) : fourierPolynomial b t * Ex (-((n:ℝ)*t)) =
      ∑ k ∈ b.support, b k * Ex (((k-n:ℤ):ℝ)*t) := by
    rw [fourierPolynomial_eq_sum_Ex_aux, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_assoc, ← Ex_add]
    congr 2
    push_cast
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k t => b k * Ex (((k-n:ℤ):ℝ)*t)) (fun k hk =>
      (continuous_const.mul (continuous_Ex.comp (by fun_prop))).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  have ho (k : ℤ) : (∫ t in (0:ℝ)..1, Ex (((k-n:ℤ):ℝ)*t)) =
      if k = n then 1 else 0 := by
    simpa only [zero_add, sub_eq_zero] using orth (k-n) 0
  simp_rw [ho]
  by_cases hn : n ∈ b.support
  · rw [Finset.sum_eq_single n (fun k hk hkn => by simp [hkn])
      (fun hnot => (hnot hn).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun k hk => by
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      simp [hkn])]
    exact (Finsupp.notMem_support_iff.mp hn).symm

lemma integral_fourier_product_mul_Ex_neg_aux (a b : ℤ →₀ ℂ) (n : ℤ) :
    (∫ t in (0:ℝ)..1,
      fourierPolynomial a t * fourierPolynomial b t * Ex (-((n:ℝ)*t))) =
      convolution a b n := by
  classical
  have hp (t : ℝ) :
      fourierPolynomial a t * fourierPolynomial b t * Ex (-((n:ℝ)*t)) =
      ∑ k ∈ a.support, a k * (fourierPolynomial b t * Ex (-(((n-k:ℤ):ℝ)*t))) := by
    rw [fourierPolynomial_eq_sum_Ex_aux, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hx : Ex ((k:ℝ)*t) * Ex (-((n:ℝ)*t)) = Ex (-(((n-k:ℤ):ℝ)*t)) := by
      rw [← Ex_add]
      congr 1
      push_cast
      ring
    calc
      a k * Ex ((k:ℝ)*t) * fourierPolynomial b t * Ex (-((n:ℝ)*t)) =
          a k * (fourierPolynomial b t * (Ex ((k:ℝ)*t) * Ex (-((n:ℝ)*t)))) := by ring
      _ = _ := by rw [hx]
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k t => a k * (fourierPolynomial b t * Ex (-(((n-k:ℤ):ℝ)*t))))
    (fun k hk =>
    (continuous_const.mul ((continuous_fourierPolynomial b).mul
      (continuous_Ex.comp (by fun_prop)))).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul,
    integral_fourierPolynomial_mul_Ex_neg_aux]
  rfl

lemma integral_fourier_convolution_pairing_aux
    (a b : ℤ →₀ ℂ) (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ t in (0:ℝ)..1,
      fourierPolynomial a t * fourierPolynomial b t *
        (∑ n ∈ s, (starRingEnd ℂ) (c n) * Ex (-((n:ℝ)*t)))) =
      ∑ n ∈ s, convolution a b n * (starRingEnd ℂ) (c n) := by
  classical
  have hp (t : ℝ) :
      fourierPolynomial a t * fourierPolynomial b t *
        (∑ n ∈ s, (starRingEnd ℂ) (c n) * Ex (-((n:ℝ)*t))) =
      ∑ n ∈ s, (fourierPolynomial a t * fourierPolynomial b t *
        Ex (-((n:ℝ)*t))) * (starRingEnd ℂ) (c n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum
    (f := fun (n : ℤ) (t : ℝ) => (fourierPolynomial a t * fourierPolynomial b t *
      Ex (-((n:ℝ)*t))) * (starRingEnd ℂ) (c n)) (fun n hn =>
        ((((continuous_fourierPolynomial a).mul (continuous_fourierPolynomial b)).mul
          (continuous_Ex.comp (by fun_prop))).mul continuous_const).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_mul_const, integral_fourier_product_mul_Ex_neg_aux]

lemma integral_fourier_convolution_self_pairing_aux
    (a b : ℤ →₀ ℂ) (s : Finset ℤ) :
    (∫ t in (0:ℝ)..1,
      fourierPolynomial a t * fourierPolynomial b t *
        (∑ n ∈ s, (starRingEnd ℂ) (convolution a b n) * Ex (-((n:ℝ)*t)))) =
      ((∑ n ∈ s, ‖convolution a b n‖^2 : ℝ):ℂ) := by
  rw [integral_fourier_convolution_pairing_aux]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  exact Complex.mul_conj' _

lemma norm_shifted_fourier_sum_aux (s : Finset ℤ) (z : ℤ → ℂ) (M : ℤ) (t : ℝ) :
    ‖∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t)‖ =
      ‖∑ n ∈ s, z n * Ex ((n:ℝ)*t)‖ := by
  have hp : (∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t)) =
      Ex (-((M:ℝ)*t)) * (∑ n ∈ s, z n * Ex ((n:ℝ)*t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hx : Ex (((n-M:ℤ):ℝ)*t) = Ex (-((M:ℝ)*t)) * Ex ((n:ℝ)*t) := by
      rw [← Ex_add]
      congr 1
      push_cast
      ring
    rw [hx]
    ring
  rw [hp, norm_mul, norm_Ex, one_mul]

lemma shifted_parseval_aux (s : Finset ℤ) (z : ℤ → ℂ) (M : ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t)‖^2) =
      ∑ n ∈ s, ‖z n‖^2 := by
  simp_rw [norm_shifted_fourier_sum_aux]
  simpa only [zero_add] using parseval s z 0

lemma shifted_fourier_sum_hasDerivAt_aux
    (s : Finset ℤ) (z : ℤ → ℂ) (M : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t))
      (∑ n ∈ s, (z n * (((2*Real.pi*((n-M:ℤ):ℝ):ℝ):ℂ) * Complex.I)) *
        Ex (((n-M:ℤ):ℝ)*t)) t := by
  convert HasDerivAt.fun_sum (u := s)
    (fun n hn => (hasDerivAt_Ex ((n-M:ℤ):ℝ) t).const_mul (z n)) using 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

lemma shifted_derivative_energy_aux (s : Finset ℤ) (z : ℤ → ℂ)
    (M : ℤ) (h : ℕ)
    (hs : ∀ n ∈ s, M ≤ n ∧ n ≤ M+(h:ℤ)) :
    (∫ t in (0:ℝ)..1,
      ‖∑ n ∈ s, (z n * (((2*Real.pi*((n-M:ℤ):ℝ):ℝ):ℂ) * Complex.I)) *
        Ex (((n-M:ℤ):ℝ)*t)‖^2) ≤
      (2*Real.pi*(h:ℝ))^2 *
        (∫ t in (0:ℝ)..1, ‖∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t)‖^2) := by
  rw [shifted_parseval_aux, shifted_parseval_aux, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnm : (0:ℝ) ≤ ((n-M:ℤ):ℝ) := by exact_mod_cast sub_nonneg.mpr (hs n hn).1
  have hnupper := (hs n hn).2
  have hnh : ((n-M:ℤ):ℝ) ≤ (h:ℝ) := by exact_mod_cast (by omega : n-M ≤ (h:ℤ))
  have hc : 0 ≤ 2*Real.pi*((n-M:ℤ):ℝ) := by positivity
  have hc' : 0 ≤ 2*Real.pi*(h:ℝ) := by positivity
  have hle : 2*Real.pi*((n-M:ℤ):ℝ) ≤ 2*Real.pi*(h:ℝ) :=
    mul_le_mul_of_nonneg_left hnh (by positivity)
  have hsq := (sq_le_sq₀ hc hc').2 hle
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, mul_pow, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z n‖)]

theorem short_fourier_weighted_norm_sq_le_aux
    (b : ℤ →₀ ℂ) (s : Finset ℤ) (z : ℤ → ℂ)
    (M : ℤ) (h : ℕ) (hh : 0 < h)
    (hs : ∀ n ∈ s, M ≤ n ∧ n ≤ M+(h:ℤ)) :
    (∫ t in (0:ℝ)..1,
      ‖fourierPolynomial b t‖^2 * ‖∑ n ∈ s, z n * Ex ((n:ℝ)*t)‖^2) ≤
      (1+4*Real.pi)*(h:ℝ)*theta h b*(∑ n ∈ s, ‖z n‖^2) := by
  have hi := fourier_weighted_norm_sq_le_one_add_four_pi
    (P := fun t : ℝ => ∑ n ∈ s, z n * Ex (((n-M:ℤ):ℝ)*t))
    (P' := fun t : ℝ => ∑ n ∈ s,
      (z n * (((2*Real.pi*((n-M:ℤ):ℝ):ℝ):ℂ) * Complex.I)) *
        Ex (((n-M:ℤ):ℝ)*t))
    h hh b (shifted_fourier_sum_hasDerivAt_aux s z M)
    (by
      apply continuous_finsetSum
      intro n hn
      exact continuous_const.mul (continuous_Ex.comp (by fun_prop)))
    (shifted_derivative_energy_aux s z M h hs)
  simp_rw [norm_shifted_fourier_sum_aux] at hi
  rw [show (∫ t in (0:ℝ)..1, ‖∑ n ∈ s, z n * Ex ((n:ℝ)*t)‖^2) =
      ∑ n ∈ s, ‖z n‖^2 from by simpa only [zero_add] using parseval s z 0] at hi
  exact hi

theorem continuous_integral_mul_sq_le (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0:ℝ)..1, f t * g t)^2 ≤
      (∫ t in (0:ℝ)..1, (f t)^2) * (∫ t in (0:ℝ)..1, (g t)^2) := by
  let A := ∫ t in (0:ℝ)..1, (f t)^2
  let B := ∫ t in (0:ℝ)..1, (g t)^2
  let J := ∫ t in (0:ℝ)..1, f t * g t
  have hp (r : ℝ) : 0 ≤ A * (r*r) + (-2*J)*r + B := by
    have hi : 0 ≤ ∫ t in (0:ℝ)..1,
        r^2 * (f t)^2 + (-2*r)*(f t * g t) + (g t)^2 :=
      intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => by
        nlinarith only [sq_nonneg (r * f t - g t)])
    rw [intervalIntegral.integral_add
        (f := fun t : ℝ => r^2 * (f t)^2 + (-2*r)*(f t * g t))
        (g := fun t : ℝ => (g t)^2)
        (((continuous_const.mul (hf.pow 2)).add
          (continuous_const.mul (hf.mul hg))).intervalIntegrable 0 1)
        ((hg.pow 2).intervalIntegrable 0 1),
      intervalIntegral.integral_add
        (f := fun t : ℝ => r^2 * (f t)^2)
        (g := fun t : ℝ => (-2*r)*(f t * g t))
        ((continuous_const.mul (hf.pow 2)).intervalIntegrable 0 1)
        ((continuous_const.mul (hf.mul hg)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hi
    dsimp [A, B, J]
    nlinarith only [hi]
  have hd := discrim_le_zero hp
  dsimp [discrim] at hd
  dsimp [A, B, J] at hd
  nlinarith only [hd]


theorem continuous_norm_integral_mul_sq_le (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ t in (0:ℝ)..1, F t * G t‖^2 ≤
      (∫ t in (0:ℝ)..1, ‖F t‖^2) * (∫ t in (0:ℝ)..1, ‖G t‖^2) := by
  have hn : ‖∫ t in (0:ℝ)..1, F t * G t‖ ≤
      ∫ t in (0:ℝ)..1, ‖F t‖ * ‖G t‖ := by
    simpa only [norm_mul] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun t : ℝ => F t * G t) (by norm_num : (0:ℝ) ≤ 1))
  have hi : 0 ≤ ∫ t in (0:ℝ)..1, ‖F t‖ * ‖G t‖ :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => by positivity)
  exact ((sq_le_sq₀ (norm_nonneg _) hi).2 hn).trans
    (continuous_integral_mul_sq_le (fun t => ‖F t‖) (fun t => ‖G t‖) hF.norm hG.norm)

lemma norm_conj_fourier_sum_aux (s : Finset ℤ) (z : ℤ → ℂ) (t : ℝ) :
    ‖∑ n ∈ s, (starRingEnd ℂ) (z n) * Ex (-((n:ℝ)*t))‖ =
      ‖∑ n ∈ s, z n * Ex ((n:ℝ)*t)‖ := by
  rw [show (∑ n ∈ s, (starRingEnd ℂ) (z n) * Ex (-((n:ℝ)*t))) =
      (starRingEnd ℂ) (∑ n ∈ s, z n * Ex ((n:ℝ)*t)) by
    simp only [map_sum, map_mul, Ex_conj]]
  exact Complex.norm_conj _



theorem localized_convolution_energy_le
    (a b : ℤ →₀ ℂ) (M : ℤ) (h : ℕ) (hh : 0 < h) :
    localizedEnergy a b M h ≤
      (1+4*Real.pi)*(h:ℝ)*(∑ k ∈ a.support, ‖a k‖^2)*theta h b := by
  classical
  let s : Finset ℤ := Finset.Icc M (M+(h:ℤ))
  let E : ℝ := ∑ n ∈ s, ‖convolution a b n‖^2
  let A : ℝ := ∑ k ∈ a.support, ‖a k‖^2
  let C : ℝ := (1+4*Real.pi)*(h:ℝ)*theta h b
  let Q : ℝ → ℂ := fun t =>
    ∑ n ∈ s, (starRingEnd ℂ) (convolution a b n) * Ex (-((n:ℝ)*t))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by
    have ht := theta_nonneg h hh b
    dsimp [C]
    positivity
  have hQ : Continuous Q := by
    dsimp [Q]
    apply continuous_finsetSum
    intro n hn
    exact continuous_const.mul (continuous_Ex.comp (by fun_prop))
  have hpair : (∫ t in (0:ℝ)..1,
      fourierPolynomial a t * (fourierPolynomial b t * Q t)) = (E:ℂ) := by
    simpa only [Q, E, mul_assoc] using
      integral_fourier_convolution_self_pairing_aux a b s
  have hparseval : (∫ t in (0:ℝ)..1, ‖fourierPolynomial a t‖^2) = A := by
    simp_rw [fourierPolynomial_eq_sum_Ex_aux]
    simpa only [zero_add, A] using parseval a.support a 0
  have hcs := continuous_norm_integral_mul_sq_le
    (fourierPolynomial a) (fun t => fourierPolynomial b t * Q t)
    (continuous_fourierPolynomial a) ((continuous_fourierPolynomial b).mul hQ)
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, sq_abs, hparseval] at hcs
  have hw : (∫ t in (0:ℝ)..1, ‖fourierPolynomial b t * Q t‖^2) ≤ C*E := by
    have hi := short_fourier_weighted_norm_sq_le_aux b s (convolution a b) M h hh
      (fun n hn => Finset.mem_Icc.mp hn)
    simpa only [Q, norm_mul, mul_pow, norm_conj_fourier_sum_aux, C, E] using hi
  have he2 : E^2 ≤ A*(C*E) :=
    hcs.trans (mul_le_mul_of_nonneg_left hw hA)
  have hf : E ≤ C*A := by
    by_cases he : E = 0
    · rw [he]
      exact mul_nonneg hC hA
    · have hepos : 0 < E := lt_of_le_of_ne hE (Ne.symm he)
      apply (mul_le_mul_iff_right₀ hepos).mp
      nlinarith only [he2]
  change E ≤ _
  dsimp [C, A] at hf
  nlinarith only [hf]

end

end Conjectures.Goldbach.LocalizedConvolutionEnergy
end BundlePart0

section BundlePart1
open Finset
open scoped BigOperators

namespace GoldbachExceptionalEnergy

theorem norm_sub_ge_of_re_gap {z w : ℂ} {m : ℝ}
    (hw : m ≤ w.re) (hz : z.re ≤ m / 2) : m / 2 ≤ ‖z - w‖ := by
  have h := Complex.re_le_norm (w - z)
  rw [Complex.sub_re, norm_sub_rev] at h
  linarith

theorem card_mul_sq_le_energy {ι : Type*} [DecidableEq ι]
    (I B : Finset ι) (E : ι → ℂ) (m : ℝ) (hm : 0 ≤ m)
    (hBI : B ⊆ I) (hgap : ∀ n ∈ B, m ≤ ‖E n‖) :
    (B.card : ℝ) * m ^ 2 ≤ ∑ n ∈ I, ‖E n‖ ^ 2 := by
  calc
    _ = ∑ _n ∈ B, m ^ 2 := by simp
    _ ≤ ∑ n ∈ B, ‖E n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ hm (hgap n hn) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBI (fun _ _ _ => sq_nonneg _)

theorem card_le_energy_div_sq {ι : Type*} [DecidableEq ι]
    (I B : Finset ι) (E : ι → ℂ) (m A : ℝ) (hm : 0 < m)
    (hBI : B ⊆ I) (hgap : ∀ n ∈ B, m ≤ ‖E n‖)
    (henergy : (∑ n ∈ I, ‖E n‖ ^ 2) ≤ A) :
    (B.card : ℝ) ≤ A / m ^ 2 := by
  exact (le_div_iff₀ (sq_pos_of_pos hm)).mpr
    ((card_mul_sq_le_energy I B E m hm.le hBI hgap).trans henergy)

theorem exceptional_card_le_from_models {ι : Type*} [DecidableEq ι]
    (I B : Finset ι) (actual model : ι → ℂ) (m A : ℝ) (hm : 0 < m)
    (hBI : B ⊆ I) (hmodel : ∀ n ∈ B, m ≤ (model n).re)
    (hactual : ∀ n ∈ B, (actual n).re ≤ m / 2)
    (henergy : (∑ n ∈ I, ‖actual n - model n‖ ^ 2) ≤ A) :
    (B.card : ℝ) ≤ 4 * A / m ^ 2 := by
  have hc := card_le_energy_div_sq I B (fun n => actual n - model n)
    (m / 2) A (by positivity) hBI
    (fun n hn => norm_sub_ge_of_re_gap (hmodel n hn) (hactual n hn)) henergy
  convert hc using 1
  field_simp
  ring

end GoldbachExceptionalEnergy
end BundlePart1

section BundlePart2
open Finset
open scoped BigOperators

namespace GoldbachLocalExceptionalAssembly

open Conjectures.Goldbach.LocalizedConvolutionEnergy

def natIntEmbedding : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), by
  intro a b h
  exact Int.ofNat_injective h⟩

theorem convolution_sub (a b c : ℤ →₀ ℂ) (n : ℤ) :
    convolution a (b - c) n = convolution a b n - convolution a c n := by
  simp only [Conjectures.Goldbach.LocalizedConvolutionEnergy.convolution,
    Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem exceptional_short_count
    (a b model : ℤ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P]
    (N h : ℕ) (hh : 0 < h) (hhN : h ≤ N) (m : ℝ) (hm : 0 < m)
    (hmodel : ∀ n ∈ Finset.Icc (N - h + 1) N, P n →
      m ≤ (convolution a model (n : ℤ)).re)
    (hactual : ∀ n ∈ Finset.Icc (N - h + 1) N, P n →
      (convolution a b (n : ℤ)).re ≤ m / 2) :
    (((Finset.Icc (N - h + 1) N).filter P).card : ℝ) ≤
      4 * ((1 + 4 * Real.pi) * (h : ℝ) *
        (∑ k ∈ a.support, ‖a k‖ ^ 2) * theta h (b - model)) / m ^ 2 := by
  classical
  let I : Finset ℤ := Finset.Icc ((N : ℤ) - h) N
  let B := ((Finset.Icc (N - h + 1) N).filter P).map natIntEmbedding
  have hBI : B ⊆ I := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hnI, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
    apply Finset.mem_Icc.mpr
    change (N : ℤ) - (h : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ)
    constructor <;> omega
  have hmB : ∀ n ∈ B, m ≤ (convolution a model n).re := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
    exact hmodel n hnI hnP
  have haB : ∀ n ∈ B, (convolution a b n).re ≤ m / 2 := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
    exact hactual n hnI hnP
  have he := localized_convolution_energy_le a (b - model) ((N : ℤ) - h) h hh
  have hE : (∑ n ∈ I, ‖convolution a b n - convolution a model n‖ ^ 2) ≤
      (1 + 4 * Real.pi) * (h : ℝ) *
        (∑ k ∈ a.support, ‖a k‖ ^ 2) * theta h (b - model) := by
    simpa only [localizedEnergy, convolution_sub,
      sub_add_cancel, I] using he
  have hc := GoldbachExceptionalEnergy.exceptional_card_le_from_models I B
    (convolution a b) (convolution a model) m _ hm hBI hmB haB hE
  simpa only [B, Finset.card_map] using hc

theorem exceptional_short_count_of_normalized_energy
    (a b model : ℤ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P]
    (N h : ℕ) (hh : 0 < h) (hhN : h ≤ N) (m D σ : ℝ) (hm : 0 < m)
    (hmodel : ∀ n ∈ Finset.Icc (N - h + 1) N, P n →
      m ≤ (convolution a model (n : ℤ)).re)
    (hactual : ∀ n ∈ Finset.Icc (N - h + 1) N, P n →
      (convolution a b (n : ℤ)).re ≤ m / 2)
    (henergy : (∑ k ∈ a.support, ‖a k‖ ^ 2) * theta h (b - model) ≤
      D * m ^ 2 * (h : ℝ) ^ (-σ)) :
    (((Finset.Icc (N - h + 1) N).filter P).card : ℝ) ≤
      (4 * (1 + 4 * Real.pi) * D) * (h : ℝ) ^ (1 - σ) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hc := exceptional_short_count a b model P N h hh hhN m hm hmodel hactual
  calc
    _ ≤ 4 * ((1 + 4 * Real.pi) * (h : ℝ) *
        ((∑ k ∈ a.support, ‖a k‖ ^ 2) * theta h (b - model))) / m ^ 2 := by
      simpa only [mul_assoc] using hc
    _ ≤ 4 * ((1 + 4 * Real.pi) * (h : ℝ) *
        (D * m ^ 2 * (h : ℝ) ^ (-σ))) / m ^ 2 := by
      gcongr
    _ = _ := by
      rw [show 1 - σ = 1 + (-σ) by ring, Real.rpow_add hhpos, Real.rpow_one]
      field_simp

end GoldbachLocalExceptionalAssembly
end BundlePart2

section BundlePart3
open Complex Finset

namespace GoldbachTwistedMellin

theorem exceptionalZeros_empty_of_grh (hGRH : Goldbach.GRH)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℝ) :
    exceptionalZeros χ B = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hr, _, hz⟩ := (mem_exceptionalZeros χ B z).mp hz
  have hline := Goldbach.regularizedL_zero_line χ hGRH (by linarith) hz
  linarith

theorem fixedZeroTerm_zero_of_grh (hGRH : Goldbach.GRH)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b X β : ℝ) :
    fixedZeroTerm χ a b X β = 0 := by
  simp [fixedZeroTerm, exceptionalZeros_empty_of_grh hGRH]

theorem canonicalCorrection_zero_of_grh (hGRH : Goldbach.GRH)
    {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q) (β : ℝ) :
    canonicalCorrection n v β = 0 := by
  simp [canonicalCorrection, fixedZeroTerm_zero_of_grh hGRH]

theorem rational_prime_model_of_grh (hGRH : Goldbach.GRH)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 64 ≤ n →
      ∀ (a q : ℕ) [NeZero q], a.Coprime q →
      (q : ℝ) ≤ Real.sqrt n → ∀ β : ℝ,
      |β| ≤ 1 / ((q : ℝ) * Real.sqrt n) →
      ‖DeepThreeQuarters.weightedSum n DeepThreeQuarters.primeWeight
          ((a : ℝ) / q + β) - DeepThreeQuarters.rationalModel n q β‖ ≤
        K * (n : ℝ) ^ (3 / 4 + 2 * d) * GoldbachTwistedMellin.logScale n ^ 4 := by
  obtain ⟨K, hK, hbound⟩ := rational_canonical_model hd hd'
  refine ⟨K, hK, ?_⟩
  intro n hn a q _ hcop hq β hβ
  simpa only [canonicalCorrection_zero_of_grh hGRH, add_zero] using
    hbound n hn a q hcop hq β hβ

theorem rational_prime_window_model_of_grh (hGRH : Goldbach.GRH)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L U : ℕ), 64 ≤ L → L ≤ U →
      ∀ (a q : ℕ) [NeZero q], a.Coprime q →
      (q : ℝ) ≤ Real.sqrt L → ∀ β : ℝ,
      |β| ≤ 1 / ((q : ℝ) * Real.sqrt U) →
      ‖(DeepThreeQuarters.weightedSum U DeepThreeQuarters.primeWeight
            ((a : ℝ) / q + β) -
          DeepThreeQuarters.weightedSum L DeepThreeQuarters.primeWeight
            ((a : ℝ) / q + β)) -
        (DeepThreeQuarters.rationalModel U q β -
          DeepThreeQuarters.rationalModel L q β)‖ ≤
        2 * K * (U : ℝ) ^ (3 / 4 + 2 * d) * GoldbachTwistedMellin.logScale U ^ 4 := by
  obtain ⟨K, hK, hbound⟩ := rational_prime_model_of_grh hGRH hd hd'
  refine ⟨K, hK, ?_⟩
  intro L U hL hLU a q _ hcop hq β hβ
  have hUL : Real.sqrt L ≤ Real.sqrt U := Real.sqrt_le_sqrt (by exact_mod_cast hLU)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hβL : |β| ≤ 1 / ((q : ℝ) * Real.sqrt L) :=
    hβ.trans (one_div_le_one_div_of_le (mul_pos hqpos hroot)
      (mul_le_mul_of_nonneg_left hUL hqpos.le))
  have hU := hbound U (hL.trans hLU) a q hcop (hq.trans hUL) β hβ
  have hLo := hbound L hL a q hcop hq β hβL
  have hPow : (L : ℝ) ^ (3 / 4 + 2 * d) ≤ (U : ℝ) ^ (3 / 4 + 2 * d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg L) (by exact_mod_cast hLU) (by linarith)
  have hLog : GoldbachTwistedMellin.logScale L ≤ GoldbachTwistedMellin.logScale U := by
    unfold GoldbachTwistedMellin.logScale
    have hcast : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hLU
    have harg : 2 * (L : ℝ) ≤ 2 * (U : ℝ) := by linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (L : ℝ)) harg
    linarith
  have hLo' : K * (L : ℝ) ^ (3 / 4 + 2 * d) * GoldbachTwistedMellin.logScale L ^ 4 ≤
      K * (U : ℝ) ^ (3 / 4 + 2 * d) * GoldbachTwistedMellin.logScale U ^ 4 := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hPow hK.le
    · exact pow_le_pow_left₀ (by
        have := GoldbachTwistedMellin.logScale_one (show (1 : ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega))
        linarith) hLog 4
    · positivity
    · positivity
  have htri := norm_sub_le
    (DeepThreeQuarters.weightedSum U DeepThreeQuarters.primeWeight ((a : ℝ) / q + β) -
      DeepThreeQuarters.rationalModel U q β)
    (DeepThreeQuarters.weightedSum L DeepThreeQuarters.primeWeight ((a : ℝ) / q + β) -
      DeepThreeQuarters.rationalModel L q β)
  have heq : (DeepThreeQuarters.weightedSum U DeepThreeQuarters.primeWeight ((a : ℝ) / q + β) -
      DeepThreeQuarters.rationalModel U q β) -
      (DeepThreeQuarters.weightedSum L DeepThreeQuarters.primeWeight ((a : ℝ) / q + β) -
      DeepThreeQuarters.rationalModel L q β) =
      (DeepThreeQuarters.weightedSum U DeepThreeQuarters.primeWeight ((a : ℝ) / q + β) -
      DeepThreeQuarters.weightedSum L DeepThreeQuarters.primeWeight ((a : ℝ) / q + β)) -
      (DeepThreeQuarters.rationalModel U q β - DeepThreeQuarters.rationalModel L q β) := by ring
  rw [heq] at htri
  linarith [hLo.trans hLo']

end GoldbachTwistedMellin
end BundlePart3

section BundlePart4
open Complex Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators

namespace TruncatedSingularSeriesFloor



theorem even_truncated_coefficient_floor {Q n : ℕ} (hQ : 1 ≤ Q) (hn : Even n) :
    (1 / 3 : ℝ) ≤ ∑ q ∈ Icc 1 Q, (GoldbachMajorArc.coefficient q n).re := by
  classical
  let W (q : ℕ) : ℝ := if q ≤ Q then 1 else 0
  have hnonneg : ∀ q, 0 ≤ W q := by intro q; dsimp [W]; split <;> norm_num
  have hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i := by
    intro i j _ hij
    by_cases hj : j ≤ Q
    · have hi : i ≤ Q := hij.trans hj
      simp [W, hi, hj]
    · simpa only [W, ite_eq_right hj] using hnonneg i
  have hcut : ∀ q, Q < q → W q = 0 := by
    intro q hq
    simp [W, Nat.not_le.mpr hq]
  have hf := GoldbachMajorArc.arithmetic_floor hn W hnonneg hmono hcut
  have heq : (∑ q ∈ Icc 1 Q, (GoldbachMajorArc.coefficient q n).re * W q) =
      ∑ q ∈ Icc 1 Q, (GoldbachMajorArc.coefficient q n).re := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [W, (Finset.mem_Icc.mp hq).2]
  rw [heq] at hf
  simpa [W, hQ] using hf


theorem even_truncated_singular_series_floor {Q n : ℕ} (hQ : 1 ≤ Q) (hn : Even n) :
    (1 / 3 : ℝ) ≤ (∑ q ∈ Icc 1 Q, GoldbachMajorArc.coefficient q n).re := by
  simpa only [Complex.re_sum] using even_truncated_coefficient_floor hQ hn

end TruncatedSingularSeriesFloor
end BundlePart4

section BundlePart5
open Complex Finset
open scoped BigOperators

namespace RamanujanPrimeWindowMain

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unitMean_eq_moebius {q a : ℕ} (ha : a.Coprime q) :
    unitMean q a = (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
  rw [unitMean_eq_ram ha]
  have he : ram q 1 = GoldbachExplicitModeledMajor.ram q 1 := rfl
  rw [he, GoldbachExplicitModeledMajor.ram_one_eq_moebius]

theorem unitMean_norm_le_one {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ‖unitMean q a‖ ≤ 1 := by
  rw [unitMean_eq_moebius ha, norm_div, Complex.norm_natCast]
  have hmu : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_le_one (by linarith : (0 : ℝ) < q.totient)).mpr (hmu.trans hφ)

theorem positiveGeometricSum_zero (n : ℕ) :
    DeepThreeQuarters.positiveGeometricSum n 0 = (n : ℂ) := by
  simp [DeepThreeQuarters.positiveGeometricSum, DeepThreeQuarters.geometricPhase]

theorem rationalModel_zero {q a : ℕ} (ha : a.Coprime q) (n : ℕ) :
    DeepThreeQuarters.rationalModel n q 0 = unitMean q a * (n : ℂ) := by
  rw [DeepThreeQuarters.rationalModel, positiveGeometricSum_zero, unitMean_eq_moebius ha]

theorem primeSum_eq_weightedSum (n : ℕ) (t : ℝ) :
    primeSum n t = DeepThreeQuarters.weightedSum n DeepThreeQuarters.primeWeight t := rfl


theorem prime_window_center_of_grh (hGRH : Goldbach.GRH)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L U : ℕ), 64 ≤ L → L ≤ U →
      ∀ (a q : ℕ) [NeZero q], a.Coprime q → (q : ℝ) ≤ Real.sqrt L →
      ‖(primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) -
        unitMean q a * ((U : ℂ) - (L : ℂ))‖ ≤
        2 * K * (U : ℝ) ^ (3 / 4 + 2 * d) * GoldbachTwistedMellin.logScale U ^ 4 := by
  obtain ⟨K, hK, hb⟩ := GoldbachTwistedMellin.rational_prime_window_model_of_grh hGRH hd hd'
  refine ⟨K, hK, ?_⟩
  intro L U hL hLU a q _ ha hq
  have h := hb L U hL hLU a q ha hq 0 (by positivity)
  rw [rationalModel_zero ha U, rationalModel_zero ha L] at h
  simpa only [add_zero, ← primeSum_eq_weightedSum, ← mul_sub] using h


noncomputable def RamanujanT (Q : ℕ) (m : ℤ) : ℂ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    unitMean q a * phase (-(m : ℝ) * ((a : ℝ) / q))

noncomputable def primeWindowConvolution (Q L U n : ℕ) : ℂ :=
  ∑ k ∈ Ioc L U, (primeWeight k : ℂ) * RamanujanT Q ((n : ℤ) - (k : ℤ))

private theorem window_sum_eq (L U : ℕ) (hLU : L ≤ U) (f : ℕ → ℂ) :
    (∑ k ∈ Ioc L U, f k) = (∑ k ∈ range (U + 1), f k) -
      ∑ k ∈ range (L + 1), f k := by
  rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hLU)]
  congr 1
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega


theorem primeWindowConvolution_eq_centers (Q L U n : ℕ) (hLU : L ≤ U) :
    primeWindowConvolution Q L U n =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        unitMean q a * phase (-(n : ℝ) * ((a : ℝ) / q)) *
          (primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) := by
  unfold primeWindowConvolution RamanujanT
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hsum : (∑ k ∈ Ioc L U, (primeWeight k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q))) =
      primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q) :=
    window_sum_eq L U hLU _
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hp : -(((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((a : ℝ) / q) =
      -(n : ℝ) * ((a : ℝ) / q) + (k : ℝ) * ((a : ℝ) / q) := by push_cast; ring
  rw [hp, phase_add]
  ring


theorem sum_model_centers (Q L U n : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      unitMean q a * phase (-(n : ℝ) * ((a : ℝ) / q)) *
        (unitMean q a * ((U : ℂ) - (L : ℂ)))) =
      ((U : ℂ) - (L : ℂ)) * ∑ q ∈ Icc 1 Q, coefficient q n := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← sum_centers_eq_coefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring




theorem primeWindowConvolution_error {Q L U n : ℕ} (hLU : L ≤ U)
    {E : ℝ} (hE : 0 ≤ E)
    (hcenter : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖(primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) -
        unitMean q a * ((U : ℂ) - (L : ℂ))‖ ≤ E) :
    ‖primeWindowConvolution Q L U n -
      ((U : ℂ) - (L : ℂ)) * ∑ q ∈ Icc 1 Q, coefficient q n‖ ≤ (Q : ℝ) ^ 2 * E := by
  have heq : primeWindowConvolution Q L U n -
      ((U : ℂ) - (L : ℂ)) * ∑ q ∈ Icc 1 Q, coefficient q n =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        (unitMean q a * phase (-(n : ℝ) * ((a : ℝ) / q))) *
          ((primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) -
            unitMean q a * ((U : ℂ) - (L : ℂ))) := by
    rw [primeWindowConvolution_eq_centers Q L U n hLU, ← sum_model_centers Q L U n]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q), E := by
      apply Finset.sum_le_sum
      intro q hq
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      have hu := unitMean_norm_le_one (show 0 < q by have := (mem_Icc.mp hq).1; omega)
        (mem_filter.mp ha).2
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      exact (mul_le_mul hu (hcenter q hq a ha) (norm_nonneg _) (by norm_num)).trans_eq (one_mul E)
    _ ≤ ∑ _q ∈ Icc 1 Q, (Q : ℝ) * E := by
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      have hc := Finset.card_le_card ((range q).filter_subset (fun a => a.Coprime q))
      have hqQ := (mem_Icc.mp hq).2
      exact_mod_cast hc.trans (by simpa using hqQ)
    _ = (Q : ℝ) ^ 2 * E := by simp; ring



theorem primeWindowConvolution_lower {Q L U n : ℕ} (hQ : 1 ≤ Q) (hLU : L ≤ U)
    (hn : Even n) {E : ℝ} (hE : 0 ≤ E)
    (hcenter : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖(primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) -
        unitMean q a * ((U : ℂ) - (L : ℂ))‖ ≤ E) :
    ((U : ℝ) - (L : ℝ)) / 3 - (Q : ℝ) ^ 2 * E ≤
      (primeWindowConvolution Q L U n).re := by
  have he := primeWindowConvolution_error hLU hE hcenter (n := n)
  have hr := Complex.re_le_norm
    (((U : ℂ) - (L : ℂ)) * (∑ q ∈ Icc 1 Q, coefficient q n) - primeWindowConvolution Q L U n)
  rw [norm_sub_rev] at hr
  have hr' := hr.trans he
  have hf := TruncatedSingularSeriesFloor.even_truncated_singular_series_floor hQ hn
  have hlen : 0 ≤ (U : ℝ) - (L : ℝ) := sub_nonneg.mpr (by exact_mod_cast hLU)
  have hmain := mul_le_mul_of_nonneg_left hf hlen
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    sub_self, zero_mul, sub_zero] at hr'
  nlinarith



theorem primeWindowConvolution_positive {Q L U n : ℕ} (hQ : 1 ≤ Q) (hLU : L ≤ U)
    (hn : Even n) {E : ℝ} (hE : 0 ≤ E)
    (hcenter : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖(primeSum U ((a : ℝ) / q) - primeSum L ((a : ℝ) / q)) -
        unitMean q a * ((U : ℂ) - (L : ℂ))‖ ≤ E)
    (hbudget : (Q : ℝ) ^ 2 * E ≤ ((U : ℝ) - (L : ℝ)) / 6) :
    ((U : ℝ) - (L : ℝ)) / 6 ≤ (primeWindowConvolution Q L U n).re := by
  linarith [primeWindowConvolution_lower hQ hLU hn hE hcenter]




theorem primeWindowConvolution_positive_of_grh (hGRH : Goldbach.GRH)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q L U n : ℕ), 1 ≤ Q → 64 ≤ L → L ≤ U → Even n →
      (Q : ℝ) ≤ Real.sqrt L →
      (Q : ℝ) ^ 2 * (2 * K * (U : ℝ) ^ (3 / 4 + 2 * d) *
        GoldbachTwistedMellin.logScale U ^ 4) ≤ ((U : ℝ) - (L : ℝ)) / 6 →
      ((U : ℝ) - (L : ℝ)) / 6 ≤ (primeWindowConvolution Q L U n).re := by
  obtain ⟨K, hK, hc⟩ := prime_window_center_of_grh hGRH hd hd'
  refine ⟨K, hK, ?_⟩
  intro Q L U n hQ hL hLU hn hroot hbudget
  apply primeWindowConvolution_positive hQ hLU hn (by positivity) _ hbudget
  intro q hq a ha
  have hq0 : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
  have : NeZero q := ⟨hq0.ne'⟩
  have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
  exact hc L U hL hLU a q (Finset.mem_filter.mp ha).2 (hqQ.trans hroot)




theorem long_window_error_budget {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, ∀ (Q L U : ℕ), N ≤ U →
      (Q : ℝ) ≤ (U : ℝ) ^ (1 / 100 : ℝ) →
      (U : ℝ) ^ (9 / 10 : ℝ) ≤ (U : ℝ) - (L : ℝ) →
      (Q : ℝ) ^ 2 * (2 * K * (U : ℝ) ^ (3 / 4 + 2 * (1 / 1000 : ℝ)) *
        GoldbachTwistedMellin.logScale U ^ 4) ≤ ((U : ℝ) - (L : ℝ)) / 6 := by
  obtain ⟨D, hD, hlog⟩ := GoldbachTwistedMellin.quartic_log_scale (e := 1 / 100) (by norm_num)
  have hlim : Filter.Tendsto (fun U : ℕ => (U : ℝ) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (12 * K * D))
  refine ⟨max N 1, ?_⟩
  intro Q L U hU hQ hlen
  have hUN : N ≤ U := (le_max_left N 1).trans hU
  have hU1 : 1 ≤ (U : ℝ) := by exact_mod_cast (le_max_right N 1).trans hU
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU1
  have hconst := hN U hUN
  have hqpow : (Q : ℝ) ^ 2 ≤ ((U : ℝ) ^ (1 / 100 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
  have hprod : ((U : ℝ) ^ (1 / 100 : ℝ)) ^ 2 *
      ((U : ℝ) ^ (3 / 4 + 2 * (1 / 1000 : ℝ))) * (U : ℝ) ^ (1 / 100 : ℝ) =
      (U : ℝ) ^ (391 / 500 : ℝ) := by
    rw [← Real.rpow_mul_natCast hU0.le, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
    norm_num
  have hnext : (U : ℝ) ^ (1 / 10 : ℝ) * (U : ℝ) ^ (391 / 500 : ℝ) =
      (U : ℝ) ^ (441 / 500 : ℝ) := by rw [← Real.rpow_add hU0]; norm_num
  have herr : 6 * ((Q : ℝ) ^ 2 *
      (2 * K * (U : ℝ) ^ (3 / 4 + 2 * (1 / 1000 : ℝ)) *
        GoldbachTwistedMellin.logScale U ^ 4)) ≤ (U : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ ≤ 6 * (((U : ℝ) ^ (1 / 100 : ℝ)) ^ 2 *
          (2 * K * (U : ℝ) ^ (3 / 4 + 2 * (1 / 1000 : ℝ)) *
            (D * (U : ℝ) ^ (1 / 100 : ℝ)))) := by
        gcongr
        exact hlog U hU1
      _ = (12 * K * D) * (U : ℝ) ^ (391 / 500 : ℝ) := by rw [← hprod]; ring
      _ ≤ (U : ℝ) ^ (1 / 10 : ℝ) * (U : ℝ) ^ (391 / 500 : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hU0.le _)
      _ = (U : ℝ) ^ (441 / 500 : ℝ) := hnext
      _ ≤ (U : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  linarith [herr.trans hlen]



theorem long_primeWindowConvolution_positive_of_grh (hGRH : Goldbach.GRH) :
    ∃ N : ℕ, ∀ (Q L U n : ℕ), N ≤ U → 1 ≤ Q → 64 ≤ L → L ≤ U → Even n →
      (Q : ℝ) ≤ Real.sqrt L → (Q : ℝ) ≤ (U : ℝ) ^ (1 / 100 : ℝ) →
      (U : ℝ) ^ (9 / 10 : ℝ) ≤ (U : ℝ) - (L : ℝ) →
      ((U : ℝ) - (L : ℝ)) / 6 ≤ (primeWindowConvolution Q L U n).re := by
  obtain ⟨K, hK, hm⟩ := primeWindowConvolution_positive_of_grh hGRH
    (d := 1 / 1000) (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := long_window_error_budget hK
  refine ⟨N, ?_⟩
  intro Q L U n hU hQ hL hLU hn hroot hcut hlen
  exact hm Q L U n hQ hL hLU hn hroot (hN Q L U hU hcut hlen)




theorem small_cutoff_le_sqrt_left {Q L U : ℕ} (hU : 4 ≤ U) (hcomp : U ≤ 2 * L)
    (hQ : (Q : ℝ) ≤ (U : ℝ) ^ (1 / 100 : ℝ)) :
    (Q : ℝ) ≤ Real.sqrt L := by
  have hU4 : (4 : ℝ) ≤ U := by exact_mod_cast hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hU0 : (0 : ℝ) < U := by linarith
  have hL : (U : ℝ) / 2 ≤ L := by
    have hc : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hcomp
    linarith
  have hQsq : (Q : ℝ) ^ 2 ≤ (U : ℝ) ^ (1 / 50 : ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    rw [← Real.rpow_mul_natCast hU0.le] at h
    norm_num at h ⊢
    exact h
  have hrpow : (U : ℝ) ^ (1 / 50 : ℝ) ≤ Real.sqrt U := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  have hsqrt : Real.sqrt U ≤ (U : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg hU0.le (show 0 ≤ (U : ℝ) - 4 by linarith)]
  exact (Real.le_sqrt (Nat.cast_nonneg Q) (Nat.cast_nonneg L)).mpr
    (hQsq.trans (hrpow.trans (hsqrt.trans hL)))



theorem comparable_long_primeWindowConvolution_positive_of_grh (hGRH : Goldbach.GRH) :
    ∃ N : ℕ, ∀ (Q L U n : ℕ), N ≤ U → 1 ≤ Q → 64 ≤ L → L ≤ U → U ≤ 2 * L →
      Even n → (Q : ℝ) ≤ (U : ℝ) ^ (1 / 100 : ℝ) →
      (U : ℝ) ^ (9 / 10 : ℝ) ≤ (U : ℝ) - (L : ℝ) →
      ((U : ℝ) - (L : ℝ)) / 6 ≤ (primeWindowConvolution Q L U n).re := by
  obtain ⟨N, hN⟩ := long_primeWindowConvolution_positive_of_grh hGRH
  refine ⟨max N 4, ?_⟩
  intro Q L U n hU hQ hL hLU hcomp hn hcut hlen
  exact hN Q L U n ((le_max_left N 4).trans hU) hQ hL hLU hn
    (small_cutoff_le_sqrt_left ((le_max_right N 4).trans hU) hcomp hcut) hcut hlen

end RamanujanPrimeWindowMain
end BundlePart5

section BundlePart6
open Complex Finset
open scoped BigOperators

namespace ReservoirPrimeMain

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc
open RamanujanPrimeWindowMain


def outerSupport (N h Y : ℕ) : Finset ℕ :=
  Icc (N - h - 2 * Y + 1) (N - Y - 1)


def innerSupport (Y : ℕ) : Finset ℕ := Ioc Y (2 * Y - 1)

noncomputable def outerPrime (N h Y k : ℕ) : ℂ :=
  if k ∈ outerSupport N h Y then (primeWeight k : ℂ) else 0

noncomputable def innerModel (Q Y b : ℕ) : ℂ :=
  if b ∈ innerSupport Y then RamanujanT Q (b : ℤ) else 0


noncomputable def reservoirConvolution (Q N h Y n : ℕ) : ℂ :=
  ∑ k ∈ outerSupport N h Y, (primeWeight k : ℂ) * innerModel Q Y (n - k)

theorem effective_support_iff {N h Y n k : ℕ} (hY : 1 ≤ Y) (hgeom : h + 2 * Y ≤ N)
    (hnlo : N - h + 1 ≤ n) (hnhi : n ≤ N) :
    k ∈ Ioc (n - 2 * Y) (n - Y - 1) ↔
      k ∈ outerSupport N h Y ∧ n - k ∈ innerSupport Y := by
  simp only [outerSupport, innerSupport, Finset.mem_Ioc, Finset.mem_Icc]
  omega


theorem reservoirConvolution_eq_primeWindow {Q N h Y n : ℕ}
    (hY : 1 ≤ Y) (hgeom : h + 2 * Y ≤ N)
    (hnlo : N - h + 1 ≤ n) (hnhi : n ≤ N) :
    reservoirConvolution Q N h Y n =
      primeWindowConvolution Q (n - 2 * Y) (n - Y - 1) n := by
  classical
  have hs : Ioc (n - 2 * Y) (n - Y - 1) ⊆ outerSupport N h Y := by
    intro k hk
    exact ((effective_support_iff hY hgeom hnlo hnhi).mp hk).1
  unfold reservoirConvolution primeWindowConvolution
  symm
  calc
    _ = ∑ k ∈ Ioc (n - 2 * Y) (n - Y - 1),
        (primeWeight k : ℂ) * innerModel Q Y (n - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hm := ((effective_support_iff hY hgeom hnlo hnhi).mp hk).2
      have hkn : k ≤ n := by have := (Finset.mem_Ioc.mp hk).2; omega
      simp only [innerModel, ite_eq_left hm, Int.natCast_sub hkn]
    _ = _ := Finset.sum_subset hs (fun k hks hknot => by
      have hm : n - k ∉ innerSupport Y := by
        intro hm
        exact hknot ((effective_support_iff hY hgeom hnlo hnhi).mpr ⟨hks, hm⟩)
      simp [innerModel, hm])



theorem reservoirConvolution_eq_prefix {Q N h Y n : ℕ}
    (hY : 1 ≤ Y) (hgeom : h + 2 * Y ≤ N)
    (hnlo : N - h + 1 ≤ n) (hnhi : n ≤ N) :
    reservoirConvolution Q N h Y n =
      ∑ k ∈ range (n + 1), outerPrime N h Y k * innerModel Q Y (n - k) := by
  classical
  have ht : Ioc (n - 2 * Y) (n - Y - 1) ⊆ range (n + 1) := by
    intro k hk
    have := (Finset.mem_Ioc.mp hk).2
    simp only [Finset.mem_range]
    omega
  rw [reservoirConvolution_eq_primeWindow hY hgeom hnlo hnhi]
  unfold primeWindowConvolution
  calc
    _ = ∑ k ∈ Ioc (n - 2 * Y) (n - Y - 1),
        outerPrime N h Y k * innerModel Q Y (n - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨ho, hi⟩ := (effective_support_iff hY hgeom hnlo hnhi).mp hk
      have hkn : k ≤ n := by have := (Finset.mem_Ioc.mp hk).2; omega
      simp only [outerPrime, ite_eq_left ho, innerModel, ite_eq_left hi, Int.natCast_sub hkn]
    _ = _ := Finset.sum_subset ht (fun k _ hknot => by
      by_cases ho : k ∈ outerSupport N h Y
      · have hi : n - k ∉ innerSupport Y := by
          intro hi
          exact hknot ((effective_support_iff hY hgeom hnlo hnhi).mpr ⟨ho, hi⟩)
        simp [innerModel, hi]
      · simp [outerPrime, ho])


theorem effective_window_length {Y n : ℕ} (hY : 1 ≤ Y) (hn : 2 * Y ≤ n) :
    ((n - Y - 1 : ℕ) : ℝ) - ((n - 2 * Y : ℕ) : ℝ) = (Y : ℝ) - 1 := by
  have h1 : Y + 1 ≤ n := by omega
  rw [show n - Y - 1 = n - (Y + 1) by omega, Nat.cast_sub h1, Nat.cast_sub hn]
  push_cast
  ring



theorem reservoirConvolution_lower_of_grh (hGRH : Goldbach.GRH) :
    ∃ T : ℕ, ∀ (Q N h Y n : ℕ), 1 ≤ Q → 1 ≤ Y → h + 2 * Y ≤ N →
      N - h + 1 ≤ n → n ≤ N → Even n →
      T ≤ n - Y - 1 → 64 ≤ n - 2 * Y →
      n - Y - 1 ≤ 2 * (n - 2 * Y) →
      (Q : ℝ) ≤ ((n - Y - 1 : ℕ) : ℝ) ^ (1 / 100 : ℝ) →
      ((n - Y - 1 : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤ (Y : ℝ) - 1 →
      ((Y : ℝ) - 1) / 6 ≤ (reservoirConvolution Q N h Y n).re := by
  obtain ⟨T, hT⟩ := comparable_long_primeWindowConvolution_positive_of_grh hGRH
  refine ⟨T, ?_⟩
  intro Q N h Y n hQ hY hgeom hnlo hnhi hn hthreshold hleft hcomp hcut hlength
  have hnY : 2 * Y ≤ n := by omega
  have hLU : n - 2 * Y ≤ n - Y - 1 := by omega
  have hlen := effective_window_length hY hnY
  rw [reservoirConvolution_eq_primeWindow hY hgeom hnlo hnhi]
  have hmain := hT Q (n - 2 * Y) (n - Y - 1) n hthreshold hQ hleft hLU hcomp hn hcut
    (by rw [hlen]; exact hlength)
  rwa [hlen] at hmain




theorem fixed_reservoir_main_of_grh (hGRH : Goldbach.GRH) :
    ∃ T : ℕ, ∀ (Q N h Y : ℕ), 1 ≤ Q → 1 ≤ Y → h ≤ Y → 10 * Y + h ≤ N →
      64 ≤ N - h - 2 * Y → 2 * T ≤ N →
      (Q : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) →
      (N : ℝ) ^ (9 / 10 : ℝ) ≤ (Y : ℝ) - 1 →
      ∀ n ∈ Icc (N - h + 1) N, Even n →
        ((Y : ℝ) - 1) / 6 ≤ (reservoirConvolution Q N h Y n).re := by
  obtain ⟨T, hT⟩ := reservoirConvolution_lower_of_grh hGRH
  refine ⟨T, ?_⟩
  intro Q N h Y hQ hY hh hgeom hleft hthreshold hcut hlength n hn hEven
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  have hgeom' : h + 2 * Y ≤ N := by omega
  have hUhalf : (N : ℝ) / 2 ≤ ((n - Y - 1 : ℕ) : ℝ) := by
    have hnY : Y + 1 ≤ n := by omega
    rw [show n - Y - 1 = n - (Y + 1) by omega, Nat.cast_sub hnY]
    have hcast : (N : ℝ) ≤ 2 * (((n - (Y + 1) : ℕ) : ℝ)) := by
      exact_mod_cast (show N ≤ 2 * (n - (Y + 1)) by omega)
    rw [Nat.cast_sub hnY] at hcast
    push_cast at *
    linarith
  have hNU : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  have hUle : ((n - Y - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show n - Y - 1 ≤ N by omega)
  apply hT Q N h Y n hQ hY hgeom' hnlo hnhi hEven
  · omega
  · omega
  · omega
  · exact hcut.trans (Real.rpow_le_rpow hNU hUhalf (by norm_num))
  · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hUle (by norm_num)).trans hlength




def natIntEmbedding : ℕ ↪ ℤ := ⟨fun k => (k : ℤ), by
  intro a b h
  change (a : ℤ) = (b : ℤ) at h
  omega⟩

@[simp] theorem natIntEmbedding_apply (k : ℕ) : natIntEmbedding k = (k : ℤ) := rfl

noncomputable def supportedNat (s : Finset ℕ) (f : ℕ → ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (s.map natIntEmbedding)
    (fun z => if z ∈ s.map natIntEmbedding then f z.toNat else 0)
    (by intro z hz; by_contra hn; simp [hn] at hz)

theorem supportedNat_nat (s : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) :
    supportedNat s f (k : ℤ) = if k ∈ s then f k else 0 := by
  classical
  have hmem : (k : ℤ) ∈ s.map natIntEmbedding ↔ k ∈ s := by
    constructor
    · intro hm
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hm
      have hak : a = k := natIntEmbedding.injective he
      simpa [hak] using ha
    · intro hk
      exact Finset.mem_map.mpr ⟨k, hk, rfl⟩
  simp only [supportedNat, Finsupp.onFinset_apply, hmem, Int.toNat_natCast]

theorem supportedNat_support_subset (s : Finset ℕ) (f : ℕ → ℂ) :
    (supportedNat s f).support ⊆ s.map natIntEmbedding := by
  classical
  intro z hz
  have hz' := Finsupp.mem_support_iff.mp hz
  simp only [supportedNat, Finsupp.onFinset_apply] at hz'
  by_contra hn
  simp [hn] at hz'

noncomputable def outerFinsupp (N h Y : ℕ) : ℤ →₀ ℂ :=
  supportedNat (outerSupport N h Y) (fun k => (primeWeight k : ℂ))

noncomputable def innerFinsupp (Q Y : ℕ) : ℤ →₀ ℂ :=
  supportedNat (innerSupport Y) (fun b => RamanujanT Q (b : ℤ))

theorem outerFinsupp_nat (N h Y k : ℕ) :
    outerFinsupp N h Y (k : ℤ) = outerPrime N h Y k := by
  simp only [outerFinsupp, supportedNat_nat, outerPrime]

theorem innerFinsupp_nat (Q Y k : ℕ) :
    innerFinsupp Q Y (k : ℤ) = innerModel Q Y k := by
  simp only [innerFinsupp, supportedNat_nat, innerModel]



theorem innerFinsupp_sub (Q Y n k : ℕ) (_hY : 1 ≤ Y) :
    innerFinsupp Q Y ((n : ℤ) - (k : ℤ)) = innerModel Q Y (n - k) := by
  classical
  by_cases hkn : k ≤ n
  · rw [← Int.natCast_sub hkn, innerFinsupp_nat]
  · have hneg : (n : ℤ) - (k : ℤ) < 0 := by omega
    have hnot : (n : ℤ) - (k : ℤ) ∉ (innerSupport Y).map natIntEmbedding := by
      intro hm
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hm
      have hb0 : (0 : ℤ) ≤ natIntEmbedding b := by
        change (0 : ℤ) ≤ (b : ℤ)
        exact Int.natCast_nonneg b
      omega
    have hnat : n - k = 0 := by omega
    simp only [innerFinsupp, supportedNat, Finsupp.onFinset_apply, ite_eq_right hnot]
    simp [hnat, innerModel, innerSupport]



noncomputable def integerReservoirConvolution (Q N h Y : ℕ) (n : ℤ) : ℂ :=
  (outerFinsupp N h Y).sum (fun k ak => ak * innerFinsupp Q Y (n - k))

theorem integerReservoirConvolution_eq (Q N h Y n : ℕ) (hY : 1 ≤ Y) :
    integerReservoirConvolution Q N h Y (n : ℤ) = reservoirConvolution Q N h Y n := by
  classical
  unfold integerReservoirConvolution
  rw [Finsupp.sum_of_support_subset (outerFinsupp N h Y)
    (supportedNat_support_subset (outerSupport N h Y) (fun k => (primeWeight k : ℂ)))
    (fun k ak => ak * innerFinsupp Q Y ((n : ℤ) - k)) (by intros; simp)]
  rw [Finset.sum_map]
  unfold reservoirConvolution
  apply Finset.sum_congr rfl
  intro k hk
  change outerFinsupp N h Y (k : ℤ) * innerFinsupp Q Y ((n : ℤ) - (k : ℤ)) = _
  rw [outerFinsupp_nat, innerFinsupp_sub Q Y n k hY]
  simp [outerPrime, hk]


theorem fixed_integer_reservoir_main_of_grh (hGRH : Goldbach.GRH) :
    ∃ T : ℕ, ∀ (Q N h Y : ℕ), 1 ≤ Q → 1 ≤ Y → h ≤ Y → 10 * Y + h ≤ N →
      64 ≤ N - h - 2 * Y → 2 * T ≤ N →
      (Q : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) →
      (N : ℝ) ^ (9 / 10 : ℝ) ≤ (Y : ℝ) - 1 →
      ∀ n ∈ Icc (N - h + 1) N, Even n →
        ((Y : ℝ) - 1) / 6 ≤ (integerReservoirConvolution Q N h Y (n : ℤ)).re := by
  obtain ⟨T, hT⟩ := fixed_reservoir_main_of_grh hGRH
  refine ⟨T, ?_⟩
  intro Q N h Y hQ hY hh hgeom hleft hthreshold hcut hlength n hn hEven
  rw [integerReservoirConvolution_eq Q N h Y n hY]
  exact hT Q N h Y hQ hY hh hgeom hleft hthreshold hcut hlength n hn hEven



noncomputable def reservoirScale (N : ℕ) : ℕ :=
  ⌈2 * (N : ℝ) ^ (9 / 10 : ℝ)⌉₊ + 2

theorem reservoirScale_bounds (N : ℕ) :
    2 * (N : ℝ) ^ (9 / 10 : ℝ) + 2 ≤ (reservoirScale N : ℝ) ∧
      (reservoirScale N : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) + 3 := by
  have hlo := Nat.le_ceil (2 * (N : ℝ) ^ (9 / 10 : ℝ))
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) by positivity)
  simp only [reservoirScale, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> linarith



theorem eventually_reservoirScale_geometry :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ h : ℕ, (h : ℝ) ≤ Real.sqrt N →
      1 ≤ reservoirScale N ∧ h ≤ reservoirScale N ∧
      10 * reservoirScale N + h ≤ N ∧ 64 ≤ N - h - 2 * reservoirScale N ∧
      (N : ℝ) ^ (9 / 10 : ℝ) ≤ (reservoirScale N : ℝ) - 1 := by
  have hlim : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 55)
  refine ⟨max M 128, ?_⟩
  intro N hN h hh
  have hNM : M ≤ N := (le_max_left M 128).trans hN
  have hN128 : 128 ≤ N := (le_max_right M 128).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  obtain ⟨hlo, hhi⟩ := reservoirScale_bounds N
  have hp : 1 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hY : 1 ≤ reservoirScale N := by unfold reservoirScale; omega
  have hroot : Real.sqrt N ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hhY : h ≤ reservoirScale N := by
    have hcast : (h : ℝ) ≤ reservoirScale N := (hh.trans hroot).trans (by linarith)
    exact_mod_cast hcast
  have hYfive : (reservoirScale N : ℝ) ≤ 5 * (N : ℝ) ^ (9 / 10 : ℝ) := by linarith
  have hpower : (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) = N := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hlarge : 55 * (N : ℝ) ^ (9 / 10 : ℝ) ≤ N := by
    have hx := mul_le_mul_of_nonneg_right (hM N hNM) (Real.rpow_nonneg hN0.le (9 / 10))
    rwa [hpower] at hx
  have hYeleven : 11 * reservoirScale N ≤ N := by
    have hx : 11 * (reservoirScale N : ℝ) ≤ N := by linarith
    exact_mod_cast hx
  refine ⟨hY, hhY, by omega, by omega, ?_⟩
  linarith



theorem scaled_integer_reservoir_main_of_grh (hGRH : Goldbach.GRH) :
    ∃ N₀ : ℕ, ∀ (Q N h : ℕ), N₀ ≤ N → 1 ≤ Q →
      (h : ℝ) ≤ Real.sqrt N →
      (Q : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) →
      ∀ n ∈ Icc (N - h + 1) N, Even n →
        ((reservoirScale N : ℝ) - 1) / 6 ≤
          (integerReservoirConvolution Q N h (reservoirScale N) (n : ℤ)).re := by
  obtain ⟨T, hT⟩ := fixed_integer_reservoir_main_of_grh hGRH
  obtain ⟨M, hM⟩ := eventually_reservoirScale_geometry
  refine ⟨max M (2 * T), ?_⟩
  intro Q N h hN hQ hh hcut n hn hEven
  obtain ⟨hY, hhY, hgeom, hleft, hlength⟩ := hM N ((le_max_left M (2 * T)).trans hN) h hh
  exact hT Q N h (reservoirScale N) hQ hY hhY hgeom hleft
    ((le_max_right M (2 * T)).trans hN) hcut hlength n hn hEven

end ReservoirPrimeMain
end BundlePart6

section BundlePart7
open Finset
open scoped BigOperators

namespace GoldbachExceptionalPrimePower

theorem primeWeight_nonneg (k : ℕ) :
    0 ≤ DeepThreeQuarters.primeWeight k := by
  unfold DeepThreeQuarters.primeWeight
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

theorem primeWeight_le_log {k n : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    DeepThreeQuarters.primeWeight k ≤ Real.log (n : ℝ) := by
  unfold DeepThreeQuarters.primeWeight
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hkn)
  · exact Real.log_nonneg (by exact_mod_cast hn)

theorem nonprime_mangoldt_mass (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    Finset.sum_filter, ← Finset.sum_sub_distrib, Nat.range_succ_eq_Icc_zero]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.Prime <;> simp [hk, ArithmeticFunction.vonMangoldt_apply_prime]

theorem nonGoldbach_prime_complement_zero {n b : ℕ} (hbn : b ≤ n)
    (hbad : ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))
    (hb : Nat.Prime b) : DeepThreeQuarters.primeWeight (n - b) = 0 := by
  have hnp : ¬ Nat.Prime (n - b) := by
    intro hp
    apply hbad (n - b) (Finset.mem_range.mpr (by omega))
    exact ⟨hp, by simpa only [Nat.sub_sub_self hbn] using hb⟩
  simp only [DeepThreeQuarters.primeWeight, ite_eq_right hnp]

theorem nonGoldbach_mangoldt_convolution_le
    (I : Finset ℕ) (a : ℕ → ℝ) (n B : ℕ) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hBn : B ≤ n) (hI : ∀ b ∈ I, b ≤ B)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ DeepThreeQuarters.primeWeight k)
    (hbad : ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) :
    (∑ b ∈ I, a (n - b) * ArithmeticFunction.vonMangoldt b) ≤
      Real.log (n : ℝ) * (2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ ∑ b ∈ I, Real.log (n : ℝ) *
        (if b.Prime then 0 else ArithmeticFunction.vonMangoldt b) := by
      apply Finset.sum_le_sum
      intro b hb
      by_cases hp : b.Prime
      · have hz := nonGoldbach_prime_complement_zero ((hI b hb).trans hBn) hbad hp
        have hzero : a (n - b) = 0 := le_antisymm ((ha _).2.trans_eq hz) (ha _).1
        simp only [hp, ite_eq_left, hzero, zero_mul, mul_zero, le_refl]
      · simp only [hp, ite_false]
        exact mul_le_mul_of_nonneg_right
          ((ha _).2.trans (primeWeight_le_log (Nat.sub_le _ _) hn))
          ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log (n : ℝ) * ∑ b ∈ I,
        (if b.Prime then 0 else ArithmeticFunction.vonMangoldt b) := by
      rw [Finset.mul_sum]
    _ ≤ Real.log (n : ℝ) * ∑ b ∈ Finset.range (B + 1),
        (if b.Prime then 0 else ArithmeticFunction.vonMangoldt b) := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        exact Finset.mem_range.mpr (by have := hI b hb; omega)
      · intro b _ _
        split_ifs <;> positivity
    _ ≤ _ := by
      rw [nonprime_mangoldt_mass]
      exact mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le (by exact_mod_cast hB)) hlog

end GoldbachExceptionalPrimePower
end BundlePart7

section BundlePart8
open Complex Finset
open scoped BigOperators

namespace ReservoirWeightBounds

open ReservoirPrimeMain
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc


noncomputable def innerMangoldtFinsupp (Y : ℕ) : ℤ →₀ ℂ :=
  supportedNat (innerSupport Y) (fun b => (ArithmeticFunction.vonMangoldt b : ℂ))

noncomputable def outerReal (N h Y k : ℕ) : ℝ :=
  if k ∈ outerSupport N h Y then primeWeight k else 0

noncomputable def innerMangoldt (Y b : ℕ) : ℝ :=
  if b ∈ innerSupport Y then ArithmeticFunction.vonMangoldt b else 0

noncomputable def integerMangoldtConvolution (N h Y : ℕ) (n : ℤ) : ℂ :=
  (outerFinsupp N h Y).sum (fun k ak => ak * innerMangoldtFinsupp Y (n - k))

theorem innerMangoldtFinsupp_nat (Y b : ℕ) :
    innerMangoldtFinsupp Y (b : ℤ) = (innerMangoldt Y b : ℂ) := by
  classical
  simp only [innerMangoldtFinsupp, supportedNat_nat, innerMangoldt]
  split_ifs <;> simp

theorem innerMangoldtFinsupp_sub (Y n k : ℕ) :
    innerMangoldtFinsupp Y ((n : ℤ) - (k : ℤ)) = (innerMangoldt Y (n - k) : ℂ) := by
  classical
  by_cases hkn : k ≤ n
  · rw [← Int.natCast_sub hkn, innerMangoldtFinsupp_nat]
  · have hneg : (n : ℤ) - (k : ℤ) < 0 := by omega
    have hnot : (n : ℤ) - (k : ℤ) ∉ (innerSupport Y).map natIntEmbedding := by
      intro hm
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hm
      have hb0 : (0 : ℤ) ≤ natIntEmbedding b := Int.natCast_nonneg b
      omega
    have hnat : n - k = 0 := by omega
    simp only [innerMangoldtFinsupp, supportedNat, Finsupp.onFinset_apply,
      ite_eq_right hnot]
    simp [hnat, innerMangoldt, innerSupport]

theorem outerReal_bounds (N h Y k : ℕ) :
    0 ≤ outerReal N h Y k ∧ outerReal N h Y k ≤ DeepThreeQuarters.primeWeight k := by
  have hnon : 0 ≤ primeWeight k := GoldbachExceptionalPrimePower.primeWeight_nonneg k
  unfold outerReal
  split_ifs
  · exact ⟨hnon, le_rfl⟩
  · exact ⟨le_rfl, GoldbachExceptionalPrimePower.primeWeight_nonneg k⟩


theorem integerMangoldtConvolution_re (N h Y n : ℕ)
    (hh : h ≤ Y) (hgeom : h + 2 * Y ≤ N)
    (hnlo : N - h + 1 ≤ n) :
    (integerMangoldtConvolution N h Y (n : ℤ)).re =
      ∑ b ∈ innerSupport Y, outerReal N h Y (n - b) * ArithmeticFunction.vonMangoldt b := by
  classical
  have ho : outerSupport N h Y ⊆ range (n + 1) := by
    intro k hk
    obtain ⟨hkl, hku⟩ := Finset.mem_Icc.mp hk
    simp only [Finset.mem_range]
    omega
  have hi : innerSupport Y ⊆ range (n + 1) := by
    intro b hb
    obtain ⟨hbl, hbu⟩ := Finset.mem_Ioc.mp hb
    simp only [Finset.mem_range]
    omega
  have he : (integerMangoldtConvolution N h Y (n : ℤ)).re =
      ∑ k ∈ outerSupport N h Y, primeWeight k * innerMangoldt Y (n - k) := by
    unfold integerMangoldtConvolution
    rw [Finsupp.sum_of_support_subset (outerFinsupp N h Y)
      (supportedNat_support_subset (outerSupport N h Y) (fun k => (primeWeight k : ℂ)))
      (fun k ak => ak * innerMangoldtFinsupp Y ((n : ℤ) - k)) (by intros; simp)]
    rw [Finset.sum_map, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change (outerFinsupp N h Y (k : ℤ) *
      innerMangoldtFinsupp Y ((n : ℤ) - (k : ℤ))).re = _
    rw [outerFinsupp_nat, innerMangoldtFinsupp_sub]
    simp [outerPrime, hk]
  rw [he]
  calc
    _ = ∑ k ∈ range (n + 1), outerReal N h Y k * innerMangoldt Y (n - k) := by
      calc
        _ = ∑ k ∈ outerSupport N h Y, outerReal N h Y k * innerMangoldt Y (n - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [outerReal, hk]
        _ = _ := Finset.sum_subset ho (by intro k hk hko; simp [outerReal, hko])
    _ = ∑ b ∈ range (n + 1), outerReal N h Y (n - b) * innerMangoldt Y b := by
      rw [← Finset.sum_range_reflect
        (fun k => outerReal N h Y k * innerMangoldt Y (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro b hb
      have hbn : b ≤ n := by have := Finset.mem_range.mp hb; omega
      simp [Nat.add_sub_cancel, Nat.sub_sub_self hbn]
    _ = _ := by
      symm
      calc
        _ = ∑ b ∈ innerSupport Y, outerReal N h Y (n - b) * innerMangoldt Y b := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [innerMangoldt, hb]
        _ = _ := Finset.sum_subset hi (by intro b hb hbo; simp [innerMangoldt, hbo])

theorem nonGoldbach_integerMangoldtConvolution_le (N h Y n : ℕ)
    (hY : 1 ≤ Y) (hh : h ≤ Y) (hgeom : h + 2 * Y ≤ N)
    (hnlo : N - h + 1 ≤ n)
    (hbad : ∀ p ∈ range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) :
    (integerMangoldtConvolution N h Y (n : ℤ)).re ≤
      Real.log (n : ℝ) * (2 * Real.sqrt (2 * Y : ℕ) * Real.log (2 * Y : ℕ)) := by
  rw [integerMangoldtConvolution_re N h Y n hh hgeom hnlo]
  apply GoldbachExceptionalPrimePower.nonGoldbach_mangoldt_convolution_le
    (innerSupport Y) (outerReal N h Y) n (2 * Y) (by omega) (by omega) (by omega)
    (by intro b hb; have := (Finset.mem_Ioc.mp hb).2; omega)
    (outerReal_bounds N h Y) hbad


theorem outerSupport_card_le (N h Y : ℕ) (hh : h ≤ Y)
    (hgeom : h + 2 * Y ≤ N) : (outerSupport N h Y).card ≤ 3 * Y := by
  simp only [outerSupport, Nat.card_Icc]
  omega


theorem outerFinsupp_energy_le (N h Y : ℕ) (hN : 1 ≤ N) (hh : h ≤ Y)
    (hgeom : h + 2 * Y ≤ N) :
    (∑ k ∈ (outerFinsupp N h Y).support, ‖outerFinsupp N h Y k‖ ^ 2) ≤
      3 * (Y : ℝ) * Real.log (N : ℝ) ^ 2 := by
  classical
  have he : (∑ k ∈ (outerFinsupp N h Y).support, ‖outerFinsupp N h Y k‖ ^ 2) =
      ∑ k ∈ outerSupport N h Y, primeWeight k ^ 2 := by
    change (outerFinsupp N h Y).sum (fun _ ak => ‖ak‖ ^ 2) = _
    rw [Finsupp.sum_of_support_subset (outerFinsupp N h Y)
      (supportedNat_support_subset (outerSupport N h Y) (fun k => (primeWeight k : ℂ)))
      (fun _ ak => ‖ak‖ ^ 2) (by intros; simp), Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k hk
    change ‖outerFinsupp N h Y (k : ℤ)‖ ^ 2 = _
    rw [outerFinsupp_nat]
    simp [outerPrime, hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he]
  calc
    _ ≤ (outerSupport N h Y).card * Real.log (N : ℝ) ^ 2 := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (outerSupport N h Y)
        (fun k => primeWeight k ^ 2) (Real.log (N : ℝ) ^ 2) (by
          intro k hk
          have hkn : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
          exact pow_le_pow_left₀ (GoldbachExceptionalPrimePower.primeWeight_nonneg k)
            (GoldbachExceptionalPrimePower.primeWeight_le_log hkn hN) 2)
    _ ≤ _ := by
      have hc : ((outerSupport N h Y).card : ℝ) ≤ 3 * (Y : ℝ) := by
        exact_mod_cast outerSupport_card_le N h Y hh hgeom
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)



theorem eventually_log_sq_le_sqrt_reservoirScale :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      Real.log (N : ℝ) ^ 2 ≤ Real.sqrt (reservoirScale N : ℝ) / 96 := by
  have he : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x ^ (2 : ℝ)‖ ≤ (1 / 96 : ℝ) * ‖x ^ (9 / 20 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 9 / 20)).bound
      (by norm_num)
  have hn : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤
        (1 / 96 : ℝ) * ‖(N : ℝ) ^ (9 / 20 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hn
  refine ⟨M, ?_⟩
  intro N hN
  have hb := hM N hN
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hb
  have hscale : (N : ℝ) ^ (9 / 10 : ℝ) ≤ reservoirScale N := by
    have hs := (reservoirScale_bounds N).1
    have hp : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
    linarith
  have hsqrt : (N : ℝ) ^ (9 / 20 : ℝ) ≤ Real.sqrt (reservoirScale N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = ((N : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale (by norm_num)
  linarith


theorem mangoldt_upper_le_reservoir_gap (N Y n : ℕ)
    (hY : 2 ≤ Y) (hYn : 2 * Y ≤ n) (hnN : n ≤ N)
    (hlog : Real.log (N : ℝ) ^ 2 ≤ Real.sqrt (Y : ℝ) / 96) :
    Real.log (n : ℝ) * (2 * Real.sqrt (2 * Y : ℕ) * Real.log (2 * Y : ℕ)) ≤
      ((Y : ℝ) - 1) / 12 := by
  have hn : 1 ≤ n := by omega
  have hN : 1 ≤ N := by omega
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlogn : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnN)
  have hlogY : Real.log ((2 * Y : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hYn.trans hnN)
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogY0 : 0 ≤ Real.log ((2 * Y : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * Y by omega))
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsqrt : Real.sqrt ((2 * Y : ℕ) : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · push_cast
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg Y)]
  calc
    _ ≤ Real.log (N : ℝ) * (2 * (2 * Real.sqrt (Y : ℝ)) * Real.log (N : ℝ)) := by
      gcongr
    _ = 4 * Real.sqrt (Y : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
    _ ≤ 4 * Real.sqrt (Y : ℝ) * (Real.sqrt (Y : ℝ) / 96) := by
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (Y : ℝ) / 24 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg Y)]
    _ ≤ _ := by linarith



theorem eventually_nonGoldbach_integerMangoldtConvolution_le :
    ∃ M : ℕ, ∀ (N h : ℕ), M ≤ N → (h : ℝ) ≤ Real.sqrt N →
      ∀ n ∈ Icc (N - h + 1) N,
      (∀ p ∈ range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) →
      (integerMangoldtConvolution N h (reservoirScale N) (n : ℤ)).re ≤
        ((reservoirScale N : ℝ) - 1) / 12 := by
  obtain ⟨M₁, hM₁⟩ := eventually_reservoirScale_geometry
  obtain ⟨M₂, hM₂⟩ := eventually_log_sq_le_sqrt_reservoirScale
  refine ⟨max M₁ M₂, ?_⟩
  intro N h hN hh n hn hbad
  obtain ⟨hY, hhY, hgeom, hleft, hlength⟩ :=
    hM₁ N ((le_max_left M₁ M₂).trans hN) h hh
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  have hY2 : 2 ≤ reservoirScale N := by unfold reservoirScale; omega
  have hg : h + 2 * reservoirScale N ≤ N := by omega
  have hYn : 2 * reservoirScale N ≤ n := by omega
  exact (nonGoldbach_integerMangoldtConvolution_le N h (reservoirScale N) n
    hY hhY hg hnlo hbad).trans (mangoldt_upper_le_reservoir_gap N (reservoirScale N) n
    hY2 hYn hnhi (hM₂ N ((le_max_right M₁ M₂).trans hN)))

end ReservoirWeightBounds
end BundlePart8

section BundlePart9
open Finset
open Filter
open scoped BigOperators

namespace GoldbachShortWindowCover

theorem interval_subset_blocks (M N h : ℕ) (hM : 1 ≤ M) (hh : 0 < h) :
    Finset.Icc M N ⊆
      (Finset.range ((N - M) / h + 1)).biUnion
        (fun j => Finset.Icc (N - j * h - h + 1) (N - j * h)) := by
  intro n hn
  obtain ⟨hMn, hnN⟩ := Finset.mem_Icc.mp hn
  let j := (N - n) / h
  have hj : j ≤ (N - M) / h :=
    Nat.div_le_div_right (Nat.sub_le_sub_left hMn N)
  have hjh : j * h ≤ N - n := by
    dsimp [j]
    exact Nat.div_mul_le_self _ _
  have hrem : Nat.mod (N - n) h < h := Nat.mod_lt (N - n) hh
  have hsplit' : Nat.mod (N - n) h + h * ((N - n) / h) = N - n :=
    Nat.mod_add_div (N - n) h
  have hsplit : Nat.mod (N - n) h + j * h = N - n := by
    simpa only [j, Nat.mul_comm] using hsplit'
  have hn : 1 ≤ n := hM.trans hMn
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ?_⟩
  constructor
  · dsimp [j] at *
    omega
  · omega

theorem card_filter_interval_le_sum_blocks (P : ℕ → Prop) [DecidablePred P]
    (M N h : ℕ) (hM : 1 ≤ M) (hh : 0 < h) :
    ((Finset.Icc M N).filter P).card ≤
      ∑ j ∈ Finset.range ((N - M) / h + 1),
        ((Finset.Icc (N - j * h - h + 1) (N - j * h)).filter P).card := by
  have hsub : (Finset.Icc M N).filter P ⊆
      (Finset.range ((N - M) / h + 1)).biUnion
        (fun j => (Finset.Icc (N - j * h - h + 1) (N - j * h)).filter P) := by
    intro n hn
    obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp
      (interval_subset_blocks M N h hM hh hnI)
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hnj, hnP⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)

theorem real_card_filter_interval_le_blocks (P : ℕ → Prop) [DecidablePred P]
    (M N h : ℕ) (hM : 1 ≤ M) (hh : 0 < h) (E : ℝ)
    (hE : ∀ j < (N - M) / h + 1,
      (((Finset.Icc (N - j * h - h + 1) (N - j * h)).filter P).card : ℝ) ≤ E) :
    (((Finset.Icc M N).filter P).card : ℝ) ≤
      (((N - M) / h + 1 : ℕ) : ℝ) * E := by
  have hcard := card_filter_interval_le_sum_blocks P M N h hM hh
  calc
    _ ≤ ((∑ j ∈ Finset.range ((N - M) / h + 1),
        ((Finset.Icc (N - j * h - h + 1) (N - j * h)).filter P).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ = ∑ j ∈ Finset.range ((N - M) / h + 1),
        (((Finset.Icc (N - j * h - h + 1) (N - j * h)).filter P).card : ℝ) := by
      push_cast
      rfl
    _ ≤ ∑ _j ∈ Finset.range ((N - M) / h + 1), E :=
      Finset.sum_le_sum (fun j hj => hE j (Finset.mem_range.mp hj))
    _ = _ := by simp

theorem block_power_saving {K h H A B c s δ : ℝ}
    (_hK : 0 ≤ K) (hh : 0 < h) (hH : 0 < H) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hcover : K * h ≤ A * H) (hscale : c * H ^ s ≤ h) :
    K * (B * h ^ (1 - δ)) ≤
      A * B * c ^ (-δ) * H ^ (1 - s * δ) := by
  have hdec : h ^ (-δ) ≤ (c * H ^ s) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.rpow_pos_of_pos hH s))
      hscale (neg_nonpos.mpr hδ)
  calc
    _ = B * (K * h) * h ^ (-δ) := by
      rw [show 1 - δ = 1 + (-δ) by ring, Real.rpow_add hh, Real.rpow_one]
      ring
    _ ≤ B * (A * H) * (c * H ^ s) ^ (-δ) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcover hB
      · exact hdec
      · positivity
      · positivity
    _ = _ := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hH.le s),
        ← Real.rpow_mul hH.le, show s * (-δ) = -(s * δ) by ring]
      rw [show 1 - s * δ = 1 + (-(s * δ)) by ring,
        Real.rpow_add hH, Real.rpow_one]
      ring

theorem right_half_block_geometry (X H h j : ℕ)
    (hHX : H ≤ X) (_hH : 2 ≤ H) (hh : 0 < h) (hhH : h ≤ H / 2)
    (hj : j < (X - (X - H / 2 + 1)) / h + 1) :
    H / 2 ≤ X - j * h ∧ X - j * h ≤ X ∧
      X ≤ 2 * (X - j * h) ∧ h ≤ X - j * h := by
  have hhalf : H / 2 ≤ X := (Nat.div_le_self H 2).trans hHX
  have hM : X - H / 2 + 1 ≤ X := by omega
  have hj' : j ≤ (X - (X - H / 2 + 1)) / h := by omega
  have hprod := (Nat.mul_le_mul_right h hj').trans
    (Nat.div_mul_le_self (X - (X - H / 2 + 1)) h)
  have hupper : j * h ≤ H / 2 - 1 := by omega
  omega

theorem right_half_blocks_mul_le (X H h : ℕ)
    (hHX : H ≤ X) (_hH : 2 ≤ H) (hh : 0 < h) (hhH : h ≤ H / 2) :
    ((X - (X - H / 2 + 1)) / h + 1) * h ≤ H := by
  have hhalf : H / 2 ≤ X := (Nat.div_le_self H 2).trans hHX
  have hM : X - H / 2 + 1 ≤ X := by omega
  have hprod := Nat.div_mul_le_self (X - (X - H / 2 + 1)) h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem sqrt_block_scale (X H : ℕ) (hX : 64 ≤ X) (hH : 2 ≤ H) (hHX : H ≤ X) :
    let h := min (H / 2) ⌊Real.sqrt (X : ℝ) / 4⌋₊
    0 < h ∧ h ≤ H / 2 ∧ 2 * h ^ 2 ≤ X ∧
      (1 / 8 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) ≤ (h : ℝ) := by
  let k := ⌊Real.sqrt (X : ℝ) / 4⌋₊
  let h := min (H / 2) k
  have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hs8 : (8 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hs := Real.sq_sqrt hX0
    have h64 : (64 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hkU : (k : ℝ) ≤ Real.sqrt (X : ℝ) / 4 :=
    Nat.floor_le (by positivity)
  have hkL : Real.sqrt (X : ℝ) / 8 ≤ (k : ℝ) := by
    have hf := Nat.lt_floor_add_one (Real.sqrt (X : ℝ) / 4)
    dsimp [k]
    nlinarith
  have hhalfL : Real.sqrt (H : ℝ) / 8 ≤ ((H / 2 : ℕ) : ℝ) := by
    have hnat : H ≤ 2 * (H / 2) + 1 := by omega
    have hhalf : (1 : ℝ) ≤ ((H / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ H / 2)
    have hreal : (H : ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    have hs : Real.sqrt (H : ℝ) ≤ H := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg H), Real.sqrt_nonneg (H : ℝ)]
    linarith
  have hhL : Real.sqrt (H : ℝ) / 8 ≤ (h : ℝ) := by
    dsimp only [h]
    rw [Nat.cast_min]
    exact le_min hhalfL ((div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast hHX)) (by norm_num)).trans hkL)
  have hhk : (h : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (min_le_right (H / 2) k)
  have hhU : (h : ℝ) ≤ Real.sqrt (X : ℝ) / 4 := hhk.trans hkU
  have hsq : 2 * h ^ 2 ≤ X := by
    have hsqR : (2 : ℝ) * (h : ℝ) ^ 2 ≤ X := by
      have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * h)
        (by linarith : (4 : ℝ) * h ≤ Real.sqrt (X : ℝ)) 2
      rw [Real.sq_sqrt hX0] at hs
      nlinarith [sq_nonneg (h : ℝ)]
    exact_mod_cast hsqR
  have hpos : 0 < h := by
    have hspos : 0 < Real.sqrt (H : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < H))
    have hp : (0 : ℝ) < h := lt_of_lt_of_le (by positivity : 0 < Real.sqrt (H : ℝ) / 8) hhL
    exact_mod_cast hp
  change 0 < h ∧ h ≤ H / 2 ∧ 2 * h ^ 2 ≤ X ∧ _
  refine ⟨hpos, min_le_left _ _, hsq, ?_⟩
  rw [← Real.sqrt_eq_rpow]
  linarith

theorem right_half_power_of_short_windows (P : ℕ → Prop) [DecidablePred P]
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hlocal : ∃ T : ℕ, ∀ N h : ℕ, T ≤ N → h ≤ N → h ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) →
      (((Finset.Icc (N - h + 1) N).filter P).card : ℝ) ≤ C * (h : ℝ) ^ (1 - δ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X H : ℕ,
      T ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + ε) < (H : ℝ) →
      (((Finset.Icc (X - H / 2 + 1) X).filter P).card : ℝ) ≤
        D * (H : ℝ) ^ (1 - δ / 2) := by
  obtain ⟨T, hlocal⟩ := hlocal
  have hpowε : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 4
  have hpowgap : ∀ᶠ X : ℕ in atTop,
      (8 : ℝ) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) - 7 / 120) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) - 7 / 120)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 8
  obtain ⟨Tε, hTε⟩ := eventually_atTop.mp hpowε
  obtain ⟨Tgap, hTgap⟩ := eventually_atTop.mp hpowgap
  refine ⟨C * (1 / 8 : ℝ) ^ (-δ), by positivity,
    max 64 (max (2 * T) (max Tε Tgap)), ?_⟩
  intro X H hX hHX hstrict
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hXT : 2 * T ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXε : Tε ≤ X := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXgap : Tgap ≤ X := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have ha1 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) :=
    Real.one_le_rpow hXone (by norm_num)
  have hpε := hTε X hXε
  have hgap := hTgap X hXgap
  have hstrict' : 4 * (X : ℝ) ^ (7 / 120 : ℝ) < H := by
    rw [Real.rpow_add hXpos] at hstrict
    nlinarith [Real.rpow_nonneg hXpos.le (7 / 120 : ℝ)]
  have hH2 : 2 ≤ H := by
    have hHreal : (4 : ℝ) < H := by linarith
    exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  let k := ⌊Real.sqrt (X : ℝ) / 4⌋₊
  let h := min (H / 2) k
  obtain ⟨hhpos, hhH, hhsq, hhscale⟩ := sqrt_block_scale X H hX64 hH2 hHX
  change 0 < h at hhpos
  change h ≤ H / 2 at hhH
  change 2 * h ^ 2 ≤ X at hhsq
  change (1 / 8 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) ≤ (h : ℝ) at hhscale
  have hhalf : (X : ℝ) ^ (7 / 120 : ℝ) ≤ ((H / 2 : ℕ) : ℝ) := by
    have hnat : H ≤ 2 * (H / 2) + 1 := by omega
    have hreal : (H : ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hk : (X : ℝ) ^ (7 / 120 : ℝ) ≤ (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hgap
      (Real.rpow_nonneg hXpos.le (7 / 120 : ℝ))
    rw [← Real.rpow_add hXpos] at hmul
    have hexp : (7 / 120 : ℝ) + ((1 / 2 : ℝ) - 7 / 120) = 1 / 2 := by ring
    rw [hexp, ← Real.sqrt_eq_rpow] at hmul
    have hf := Nat.lt_floor_add_one (Real.sqrt (X : ℝ) / 4)
    dsimp [k]
    nlinarith
  have hhpow : (X : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) := by
    dsimp only [h]
    rw [Nat.cast_min]
    exact le_min hhalf hk
  let K := (X - (X - H / 2 + 1)) / h + 1
  have hlocalBlocks : ∀ j < K,
      (((Finset.Icc (X - j * h - h + 1) (X - j * h)).filter P).card : ℝ) ≤
        C * (h : ℝ) ^ (1 - δ) := by
    intro j hj
    have hgeom := right_half_block_geometry X H h j hHX hH2 hhpos hhH hj
    apply hlocal (X - j * h) h (by omega) hgeom.2.2.2 (by omega)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgeom.2.1)
      (by norm_num)).trans hhpow
  have hcount := real_card_filter_interval_le_blocks P (X - H / 2 + 1) X h
    (by omega) hhpos (C * (h : ℝ) ^ (1 - δ)) hlocalBlocks
  have hcover : (K : ℝ) * (h : ℝ) ≤ H := by
    exact_mod_cast right_half_blocks_mul_le X H h hHX hH2 hhpos hhH
  have hsave := block_power_saving (Nat.cast_nonneg K)
    (by exact_mod_cast hhpos) (by exact_mod_cast (by omega : 0 < H))
    (show (0 : ℝ) ≤ 1 by norm_num) hC.le (show (0 : ℝ) < 1 / 8 by norm_num)
    hδ.le (by simpa only [one_mul] using hcover) hhscale
  have hsave' : (K : ℝ) * (C * (h : ℝ) ^ (1 - δ)) ≤
      (C * (1 / 8 : ℝ) ^ (-δ)) * (H : ℝ) ^ (1 - δ / 2) := by
    convert hsave using 1 <;> ring
  exact hcount.trans hsave'

theorem frozen_right_half_of_local_bound
    (δ C : ℝ) (hδ : 0 < δ) (hδone : δ < 1) (hC : 0 < C)
    (hlocal : ∃ T : ℕ, ∀ N h : ℕ, T ≤ N → h ≤ N → h ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) →
      (({n ∈ Finset.Icc (N - h + 1) N | 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))}).card : ℝ) ≤
        C * (h : ℝ) ^ (1 - δ)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ),
      (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ),
      ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 →
      (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) →
      (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 |
        (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)),
        ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤
          x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) := by
  classical
  intro ε hε
  obtain ⟨D, hD, T, hbound⟩ := right_half_power_of_short_windows
    (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n + 1),
      ¬(Nat.Prime p ∧ Nat.Prime (n - p))) δ C hδ hC hlocal ε hε
  exact ⟨δ / 2, D, by linarith, by linarith, hD, T, hbound⟩

end GoldbachShortWindowCover
end BundlePart9

section BundlePart10
open Finset
open scoped BigOperators

namespace GoldbachLocalReduction

open ReservoirPrimeMain ReservoirWeightBounds
open Conjectures.Goldbach.LocalizedConvolutionEnergy

theorem local_bound_of_reservoir_energy
    (hGRH : Goldbach.GRH) (D σ : ℝ) (hD : 0 < D)
    (henergy : ∃ T : ℕ, ∀ N h : ℕ, T ≤ N → h ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) ∧
        (∑ k ∈ (outerFinsupp N h (reservoirScale N)).support,
          ‖outerFinsupp N h (reservoirScale N) k‖ ^ 2) *
            theta h (innerMangoldtFinsupp (reservoirScale N) -
              innerFinsupp Q (reservoirScale N)) ≤
          D * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 * (h : ℝ) ^ (-σ)) :
    ∃ T : ℕ, ∀ N h : ℕ, T ≤ N → h ≤ N → h ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) →
      (({n ∈ Finset.Icc (N - h + 1) N | 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))}).card : ℝ) ≤
        (4 * (1 + 4 * Real.pi) * D) * (h : ℝ) ^ (1 - σ) := by
  classical
  obtain ⟨T₁, hT₁⟩ := henergy
  obtain ⟨T₂, hT₂⟩ := scaled_integer_reservoir_main_of_grh hGRH
  obtain ⟨T₃, hT₃⟩ := eventually_nonGoldbach_integerMangoldtConvolution_le
  refine ⟨max 1 (max T₁ (max T₂ T₃)), ?_⟩
  intro N h hN hhN hhsq hscale
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNT : max T₁ (max T₂ T₃) ≤ N := (le_max_right _ _).trans hN
  have hNT₁ : T₁ ≤ N := (le_max_left _ _).trans hNT
  have hNT₂₃ : max T₂ T₃ ≤ N := (le_max_right _ _).trans hNT
  have hNT₂ : T₂ ≤ N := (le_max_left _ _).trans hNT₂₃
  have hNT₃ : T₃ ≤ N := (le_max_right _ _).trans hNT₂₃
  have hhroot : (h : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (Nat.cast_nonneg h) (Nat.cast_nonneg N)).mpr
    exact_mod_cast hhsq
  have hh : 0 < h := by
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 120 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    have hhr : (1 : ℝ) ≤ h := hpow.trans hscale
    exact_mod_cast (show (0 : ℝ) < h by linarith)
  obtain ⟨Q, hQ, hcut, hE⟩ := hT₁ N h hNT₁ hhsq hscale
  have hm : 0 < ((reservoirScale N : ℝ) - 1) / 6 := by
    have hY : 2 ≤ reservoirScale N := by unfold reservoirScale; omega
    have hYr : (2 : ℝ) ≤ reservoirScale N := by exact_mod_cast hY
    linarith
  apply GoldbachLocalExceptionalAssembly.exceptional_short_count_of_normalized_energy
    (outerFinsupp N h (reservoirScale N))
    (innerMangoldtFinsupp (reservoirScale N)) (innerFinsupp Q (reservoirScale N))
    (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n + 1),
      ¬(Nat.Prime p ∧ Nat.Prime (n - p)))
    N h hh hhN (((reservoirScale N : ℝ) - 1) / 6) D σ hm
  · intro n hn hnP
    exact hT₂ Q N h hNT₂ hQ hhroot hcut n hn hnP.2.1
  · intro n hn hnP
    have hbad := hT₃ N h hNT₃ hhroot n hn hnP.2.2
    change (integerMangoldtConvolution N h (reservoirScale N) (n : ℤ)).re ≤ _
    linarith only [hbad]
  · exact hE

theorem frozen_bound_of_reservoir_energy
    (hGRH : Goldbach.GRH) (D σ : ℝ) (hD : 0 < D)
    (hσ : 0 < σ) (hσone : σ < 1)
    (henergy : ∃ T : ℕ, ∀ N h : ℕ, T ≤ N → h ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ (h : ℝ) →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) ∧
        (∑ k ∈ (outerFinsupp N h (reservoirScale N)).support,
          ‖outerFinsupp N h (reservoirScale N) k‖ ^ 2) *
            theta h (innerMangoldtFinsupp (reservoirScale N) -
              innerFinsupp Q (reservoirScale N)) ≤
          D * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 * (h : ℝ) ^ (-σ)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ),
      (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ),
      ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 →
      (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) →
      (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 |
        (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)),
        ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤
          x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) := by
  have hC : 0 < 4 * (1 + 4 * Real.pi) * D := by positivity
  exact GoldbachShortWindowCover.frozen_right_half_of_local_bound
    σ (4 * (1 + 4 * Real.pi) * D) hσ hσone hC
    (local_bound_of_reservoir_energy hGRH D σ hD henergy)

end GoldbachLocalReduction
end BundlePart10

section BundlePart11
open Filter Asymptotics
open ReservoirPrimeMain
open scoped BigOperators

namespace ReservoirParameterAbsorption


noncomputable def cutoff (h : ℕ) : ℕ := ⌊(h : ℝ) ^ (1 / 100 : ℝ)⌋₊


theorem eventually_log_pow_le (m : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ m ≤ (N : ℝ) ^ s := by
  have he := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hs).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
  filter_upwards [hn] with N hN
  have hh : |Real.log (N : ℝ) ^ m| ≤ (N : ℝ) ^ s := by
    simpa only [Real.rpow_natCast, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) s)] using hN
  exact (le_abs_self _).trans hh


theorem residual_bracket_le (h Y : ℝ) (Q : ℕ)
    (hh : 1 ≤ h) (hY : h ≤ Y) (hYpow : Y ^ (1 / 100 : ℝ) ≤ h ^ (1 / 4 : ℝ))
    (hQlo : h ^ (1 / 100 : ℝ) / 2 ≤ Q) (hQhi : (Q : ℝ) ≤ h ^ (1 / 100 : ℝ)) :
    Y ^ (101 / 100 : ℝ) / Real.sqrt h + Y / Q + (Q : ℝ) ^ 6 + 1 / h ≤
      5 * Y * h ^ (-(1 / 100) : ℝ) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hY0 : 0 ≤ Y := (zero_lt_one.trans_le hh).le.trans hY
  have hp0 : 0 < h ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hh0 _
  have hQ0 : 0 < (Q : ℝ) := by linarith
  have hfirst : Y ^ (101 / 100 : ℝ) / Real.sqrt h ≤
      Y * h ^ (-(1 / 100) : ℝ) := by
    calc
      _ = Y * Y ^ (1 / 100 : ℝ) / h ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num,
          Real.rpow_add (lt_of_lt_of_le hh0 hY), Real.rpow_one]
      _ ≤ Y * h ^ (1 / 4 : ℝ) / h ^ (1 / 2 : ℝ) := by gcongr
      _ = Y * h ^ (-(1 / 4) : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub hh0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)) hY0
  have hsecond : Y / Q ≤ 2 * Y * h ^ (-(1 / 100) : ℝ) := by
    calc
      _ ≤ Y / (h ^ (1 / 100 : ℝ) / 2) :=
        div_le_div_of_nonneg_left hY0 (by positivity) hQlo
      _ = _ := by rw [Real.rpow_neg hh0.le]; ring
  have hthird : (Q : ℝ) ^ 6 ≤ Y * h ^ (-(1 / 100) : ℝ) := by
    calc
      _ ≤ (h ^ (1 / 100 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQhi 6
      _ = h ^ (6 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
      _ ≤ h ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ = h * h ^ (-(1 / 100) : ℝ) := by
        rw [show (99 / 100 : ℝ) = 1 + -(1 / 100) by norm_num,
          Real.rpow_add hh0, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hh0.le _)
  have hfourth : 1 / h ≤ Y * h ^ (-(1 / 100) : ℝ) := by
    calc
      _ = h ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; simp
      _ ≤ h ^ (-(1 / 100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ ≤ Y * h ^ (-(1 / 100) : ℝ) := by
        have : 1 ≤ Y := hh.trans hY
        nlinarith [Real.rpow_nonneg hh0.le (-(1 / 100) : ℝ)]
  linarith


theorem eventually_numeric_inputs :
    ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → (h : ℝ) ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      1 ≤ (h : ℝ) ∧ 8 ≤ (h : ℝ) ^ (1 / 100 : ℝ) ∧
      Real.log (N : ℝ) ^ 10 ≤ (h : ℝ) ^ (1 / 200 : ℝ) ∧
      h ≤ reservoirScale N ∧ reservoirScale N ≤ N ∧ 2 ≤ reservoirScale N ∧
      (reservoirScale N : ℝ) ^ (1 / 100 : ℝ) ≤ (h : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_reservoirScale_geometry
  have hg : ∀ᶠ N : ℕ in atTop, 8 ≤ (N : ℝ) ^ (7 / 12000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  obtain ⟨K, hK⟩ := eventually_atTop.mp hg
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (eventually_log_pow_le 10 (7 / 24000) (by norm_num))
  refine ⟨max (max M K) (max L 128), ?_⟩
  intro N h hN hh2 hlow
  have hNM : M ≤ N := (le_trans (le_max_left M K) (le_max_left _ _)).trans hN
  have hNK : K ≤ N := (le_trans (le_max_right M K) (le_max_left _ _)).trans hN
  have hNL : L ≤ N := (le_trans (le_max_left L 128) (le_max_right _ _)).trans hN
  have hN128 : 128 ≤ N := (le_trans (le_max_right L 128) (le_max_right _ _)).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hh1 : 1 ≤ (h : ℝ) := (Real.one_le_rpow hN1 (by norm_num)).trans hlow
  have hhsqrt : (h : ℝ) ≤ Real.sqrt N := (Real.le_sqrt (Nat.cast_nonneg h) hN0).mpr hh2
  obtain ⟨hY1, hhY, hgeom, hleft, hlength⟩ := hM N hNM h hhsqrt
  have hYN : reservoirScale N ≤ N := by omega
  have hY2 : 2 ≤ reservoirScale N := by unfold reservoirScale; omega
  have hp : ∀ r : ℝ, 0 ≤ r →
      (N : ℝ) ^ ((7 / 120 : ℝ) * r) ≤ (h : ℝ) ^ r := by
    intro r hr
    rw [Real.rpow_mul hN0]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) hlow hr
  refine ⟨hh1, ?_, ?_, hhY, hYN, hY2, ?_⟩
  · exact (hK N hNK).trans (by convert hp (1 / 100) (by norm_num) using 1; norm_num)
  · exact (hL N hNL).trans (by convert hp (1 / 200) (by norm_num) using 1; norm_num)
  · calc
      _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow
        (Nat.cast_nonneg _) (by exact_mod_cast hYN) (by norm_num)
      _ ≤ (N : ℝ) ^ ((7 / 120 : ℝ) * (1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ ≤ _ := hp (1 / 4) (by norm_num)


theorem eventually_cutoff_admissible :
    ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → (h : ℝ) ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      1 ≤ cutoff h ∧ 8 * (cutoff h : ℝ) ≤ Real.sqrt h ∧
      (cutoff h : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 100 : ℝ) ∧
      h ≤ reservoirScale N := by
  obtain ⟨N₀, hN₀⟩ := eventually_numeric_inputs
  refine ⟨N₀, ?_⟩
  intro N h hN hh2 hlow
  obtain ⟨hh1, hp8, hlog, hhY, hYN, hY2, hYpow⟩ := hN₀ N h hN hh2 hlow
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hQhi : (cutoff h : ℝ) ≤ (h : ℝ) ^ (1 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg h) _)
  have hh8 : (8 : ℝ) ≤ h := hp8.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hh1 (show (1 / 100 : ℝ) ≤ 1 by norm_num))
  refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith), ?_, ?_, hhY⟩
  · calc
      _ ≤ 8 * (h : ℝ) ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hQhi (by norm_num)
      _ ≤ (h : ℝ) ^ (49 / 100 : ℝ) * (h : ℝ) ^ (1 / 100 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg h) _)
        exact hp8.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
      _ = Real.sqrt h := by rw [← Real.rpow_add hh0, Real.sqrt_eq_rpow]; norm_num
  · have hhhalf : (h : ℝ) ≤ (N : ℝ) / 2 := by nlinarith
    exact hQhi.trans (Real.rpow_le_rpow (Nat.cast_nonneg h) hhhalf (by norm_num))



theorem eventually_residual_energy_absorption (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, ∀ N h : ℕ,
      N₀ ≤ N → (h : ℝ) ^ 2 ≤ N → (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      ∀ theta : ℝ,
      theta ≤ C * (((reservoirScale N : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
        (reservoirScale N : ℝ) / (cutoff h : ℝ) + (cutoff h : ℝ) ^ 6 + 1 / (h : ℝ)) *
        Real.log (N : ℝ) ^ 8) →
      3 * (reservoirScale N : ℝ) * Real.log (N : ℝ) ^ 2 * theta ≤
        D * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 *
          (h : ℝ) ^ (-(1 / 2000) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_numeric_inputs
  refine ⟨2160 * C + 1, by positivity, N₀, ?_⟩
  intro N h hN hh2 hlow theta htheta
  obtain ⟨hh1, hp8, hlog, hhY, hYN, hY2, hYpow⟩ := hN₀ N h hN hh2 hlow
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hYr : (2 : ℝ) ≤ reservoirScale N := by exact_mod_cast hY2
  have hhYr : (h : ℝ) ≤ reservoirScale N := by exact_mod_cast hhY
  have hQlo : (h : ℝ) ^ (1 / 100 : ℝ) / 2 ≤ (cutoff h : ℝ) := by
    have hf := Nat.lt_floor_add_one ((h : ℝ) ^ (1 / 100 : ℝ))
    change (h : ℝ) ^ (1 / 100 : ℝ) < (cutoff h : ℝ) + 1 at hf
    linarith
  have hQhi : (cutoff h : ℝ) ≤ (h : ℝ) ^ (1 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg h) _)
  have hb := residual_bracket_le (h : ℝ) (reservoirScale N : ℝ) (cutoff h)
    hh1 hhYr hYpow hQlo hQhi
  have htheta' : theta ≤ 5 * C * (reservoirScale N : ℝ) *
      (h : ℝ) ^ (-(1 / 100) : ℝ) * Real.log (N : ℝ) ^ 8 := by
    calc
      _ ≤ _ := htheta
      _ ≤ C * (5 * (reservoirScale N : ℝ) * (h : ℝ) ^ (-(1 / 100) : ℝ) *
          Real.log (N : ℝ) ^ 8) := by gcongr
      _ = _ := by ring
  have hdecay : (h : ℝ) ^ (-(1 / 100) : ℝ) * Real.log (N : ℝ) ^ 10 ≤
      (h : ℝ) ^ (-(1 / 2000) : ℝ) := by
    calc
      _ ≤ (h : ℝ) ^ (-(1 / 100) : ℝ) * (h : ℝ) ^ (1 / 200 : ℝ) := by gcongr
      _ = (h : ℝ) ^ (-(1 / 200) : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  calc
    _ ≤ 3 * (reservoirScale N : ℝ) * Real.log (N : ℝ) ^ 2 *
        (5 * C * (reservoirScale N : ℝ) * (h : ℝ) ^ (-(1 / 100) : ℝ) *
          Real.log (N : ℝ) ^ 8) := by gcongr
    _ = 15 * C * (reservoirScale N : ℝ) ^ 2 *
        ((h : ℝ) ^ (-(1 / 100) : ℝ) * Real.log (N : ℝ) ^ 10) := by ring
    _ ≤ 15 * C * (reservoirScale N : ℝ) ^ 2 *
        (h : ℝ) ^ (-(1 / 2000) : ℝ) := by gcongr
    _ ≤ (2160 * C + 1) * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 *
        (h : ℝ) ^ (-(1 / 2000) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg h) _)
      have hsq : (reservoirScale N : ℝ) ^ 2 ≤
          144 * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 15 * C by positivity),
        sq_nonneg (((reservoirScale N : ℝ) - 1) / 6)]


theorem eventually_outer_energy_residual_absorption (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, ∀ N h : ℕ,
      N₀ ≤ N → (h : ℝ) ^ 2 ≤ N → (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      ∀ theta : ℝ, 0 ≤ theta →
      theta ≤ C * (((reservoirScale N : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
        (reservoirScale N : ℝ) / (cutoff h : ℝ) + (cutoff h : ℝ) ^ 6 + 1 / (h : ℝ)) *
        Real.log (N : ℝ) ^ 8) →
      (∑ k ∈ (outerFinsupp N h (reservoirScale N)).support,
        ‖outerFinsupp N h (reservoirScale N) k‖ ^ 2) * theta ≤
        D * (((reservoirScale N : ℝ) - 1) / 6) ^ 2 *
          (h : ℝ) ^ (-(1 / 2000) : ℝ) := by
  obtain ⟨D, hD, N₀, hN₀⟩ := eventually_residual_energy_absorption C hC
  obtain ⟨M, hM⟩ := eventually_reservoirScale_geometry
  refine ⟨D, hD, max N₀ M, ?_⟩
  intro N h hN hh2 hlow theta htheta0 htheta
  have hhsqrt : (h : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (Nat.cast_nonneg h) (Nat.cast_nonneg N)).mpr hh2
  obtain ⟨hY, hhY, hgeom, hleft, hlength⟩ :=
    hM N ((le_max_right N₀ M).trans hN) h hhsqrt
  have hN1 : 1 ≤ N := by omega
  have henergy := ReservoirWeightBounds.outerFinsupp_energy_le N h (reservoirScale N)
    hN1 hhY (by omega)
  exact (mul_le_mul_of_nonneg_right henergy htheta0).trans
    (hN₀ N h ((le_max_left N₀ M).trans hN) hh2 hlow theta htheta)

end ReservoirParameterAbsorption
end BundlePart11

section BundlePart12
open Finset
open scoped BigOperators

namespace GoldbachFromResidual

open ReservoirPrimeMain ReservoirWeightBounds ReservoirParameterAbsorption
open Conjectures.Goldbach.LocalizedConvolutionEnergy

theorem frozen_bound_of_uniform_residual (hGRH : Goldbach.GRH)
    (hresidual : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N h : ℕ,
      T ≤ N → (h : ℝ) ^ 2 ≤ N → (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      theta h (innerMangoldtFinsupp (reservoirScale N) -
        innerFinsupp (cutoff h) (reservoirScale N)) ≤
      C * (((reservoirScale N : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
        (reservoirScale N : ℝ) / (cutoff h : ℝ) + (cutoff h : ℝ) ^ 6 +
        1 / (h : ℝ)) * Real.log (N : ℝ) ^ 8)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ),
      (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ),
      ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 →
      (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) →
      (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 |
        (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)),
        ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤
          x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) := by
  obtain ⟨C, hC, T₁, hT₁⟩ := hresidual
  obtain ⟨D, hD, T₂, hT₂⟩ := eventually_outer_energy_residual_absorption C hC.le
  obtain ⟨T₃, hT₃⟩ := eventually_cutoff_admissible
  apply GoldbachLocalReduction.frozen_bound_of_reservoir_energy
    hGRH D (1 / 2000) hD (by norm_num) (by norm_num)
  refine ⟨max 1 (max T₁ (max T₂ T₃)), ?_⟩
  intro N h hN hhsq hscale
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNT : max T₁ (max T₂ T₃) ≤ N := (le_max_right _ _).trans hN
  have hNT₁ : T₁ ≤ N := (le_max_left _ _).trans hNT
  have hNT₂₃ : max T₂ T₃ ≤ N := (le_max_right _ _).trans hNT
  have hNT₂ : T₂ ≤ N := (le_max_left _ _).trans hNT₂₃
  have hNT₃ : T₃ ≤ N := (le_max_right _ _).trans hNT₂₃
  have hh2 : (h : ℝ) ^ 2 ≤ N := by exact_mod_cast hhsq
  obtain ⟨hQ, hQsqrt, hcut, hhY⟩ := hT₃ N h hNT₃ hh2 hscale
  refine ⟨cutoff h, hQ, hcut, ?_⟩
  have hh : 0 < h := by
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 120 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    have hhr : (1 : ℝ) ≤ h := hpow.trans hscale
    exact_mod_cast (show (0 : ℝ) < h by linarith)
  exact hT₂ N h hNT₂ hh2 hscale _ (theta_nonneg h hh _)
    (hT₁ N h hNT₁ hh2 hscale)

end GoldbachFromResidual
end BundlePart12

section BundlePart13
open Finset MeasureTheory Set
open scoped BigOperators

namespace GoldbachTwistedMellin

theorem boxZeros_eq_empty_of_grh
    (hGRH : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ T : ℝ} (hσ : 1 / 2 < σ) :
    boxZeros χ σ 2 (-T) T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hbox, hzero⟩ := (mem_boxZeros χ σ 2 (-T) T z).mp hz
  have hleft : σ ≤ z.re := (Complex.mem_reProdIm.mp hbox).1.1
  have hpos : 0 < z.re := by linarith
  have hline := Goldbach.regularizedL_zero_line χ hGRH hpos hzero
  linarith

theorem zeroContribution_eq_zero_of_grh
    (hGRH : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a b β σ T : ℝ) (hσ : 1 / 2 < σ) :
    zeroContribution χ a b β σ T = 0 := by
  unfold zeroContribution
  rw [boxZeros_eq_empty_of_grh hGRH χ hσ]
  simp

theorem exceptionalZeros_eq_empty_of_grh
    (hGRH : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℝ) :
    exceptionalZeros χ B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hleft, _, hzero⟩ := (mem_exceptionalZeros χ B z).mp hz
  have hpos : 0 < z.re := by linarith
  have hline := Goldbach.regularizedL_zero_line χ hGRH hpos hzero
  linarith

theorem fixed_dyadic_model_grh (hGRH : Goldbach.GRH)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (a b : ℕ) (X β : ℝ),
      1 ≤ X → X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X →
      |β| ≤ 1 →
      ‖(∑ k ∈ Finset.Ioc a b,
          GoldbachSmoothing.twistedCoefficient χ k * phase β k) -
        Goldbach.principalFlag χ * transform a b β 1‖ ≤
        C * X ^ (1 / 2 + 2 * d) * (logBudget q X) ^ 2 *
          (1 + Real.sqrt (1 + 4 * |β| * X) + Real.log (heightCut X)) := by
  obtain ⟨C, hC, hbound⟩ := fixed_dyadic_model hd hd'
  refine ⟨C, hC, ?_⟩
  intro q _ χ a b X β hX ha hab hb hβ
  simpa only [fixedZeroTerm, exceptionalZeros_eq_empty_of_grh hGRH χ _,
    Finset.sum_empty, sub_zero] using hbound q χ a b X β hX ha hab hb hβ

theorem twistedBlock_gauss_decomposition {q : ℕ} [NeZero q]
    (r : ZMod q) (a b : ℕ) (β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
      ((∑ k ∈ Finset.Ioc a b,
        GoldbachSmoothing.twistedCoefficient χ k * phase β k) -
          Goldbach.principalFlag χ * transform a b β 1) * additiveWeight r χ) =
      (∑ k ∈ Finset.Ioc a b,
        (ArithmeticFunction.vonMangoldt k : ℂ) * phase β k *
          ZMod.stdAddChar (r * (k : ZMod q))) -
        GoldbachGRHWindow.additiveModel q r * transform a b β 1 -
      ∑ k ∈ (Finset.Ioc a b).filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)),
        (ArithmeticFunction.vonMangoldt k : ℂ) * phase β k *
          ZMod.stdAddChar (r * (k : ZMod q)) := by
  classical
  let I := Finset.Ioc a b
  let w (k : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt k : ℂ) * phase β k
  have hcoeff (χ : DirichletCharacter ℂ q) :
      (∑ k ∈ Finset.Ioc a b,
        GoldbachSmoothing.twistedCoefficient χ k * phase β k) =
        ∑ k ∈ I, w k * χ (k : ZMod q) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [GoldbachSmoothing.twistedCoefficient, Pi.mul_apply, w]
    ring
  have hflag :
      (∑ χ : DirichletCharacter ℂ q,
        (Goldbach.principalFlag χ * transform a b β 1) * additiveWeight r χ) =
        GoldbachGRHWindow.additiveModel q r * transform a b β 1 := by
    simp [Goldbach.principalFlag, additiveWeight_one, mul_comm]
  have htransfer := sum_character_transfer I w r
  have hcomm :
      (∑ χ : DirichletCharacter ℂ q,
        (∑ k ∈ I, w k * χ (k : ZMod q)) * additiveWeight r χ) =
      ∑ χ : DirichletCharacter ℂ q,
        additiveWeight r χ * (∑ k ∈ I, w k * χ (k : ZMod q)) := by
    apply Finset.sum_congr rfl
    intro χ _
    ring
  simp_rw [sub_mul, Finset.sum_sub_distrib, hcoeff]
  rw [hflag, hcomm]
  change _ = (∑ k ∈ I, w k * ZMod.stdAddChar (r * (k : ZMod q))) -
    GoldbachGRHWindow.additiveModel q r * transform a b β 1 -
    ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)),
      w k * ZMod.stdAddChar (r * (k : ZMod q))
  rw [htransfer]
  abel

end GoldbachTwistedMellin

namespace GoldbachOuterMellin

open Goldbach GoldbachSmoothing GoldbachTwistedMellin GoldbachOuterConductor

theorem contourWindow_energy_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X a b : ℕ) (R : ℝ), 1 ≤ X → X ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * X →
      0 ≤ R → R ≤ 1 →
      (∫ β in Set.Icc (-R) R,
        ‖(∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase β k) -
          principalFlag χ * transform a b β 1‖ ^ 2) ≤
        C * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
          (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 := by
  obtain ⟨C, hC, hbound⟩ := contourWindow_energy
  refine ⟨C, hC, ?_⟩
  intro q _ χ X a b R hX ha hab hb hR hR'
  obtain ⟨σ, hσ, T, _, henergy⟩ := hbound q χ X a b R hX ha hab hb hR hR'
  have hs : 1 / 2 < σ := by linarith [hσ.1]
  simpa only [contourWindowError,
    GoldbachTwistedMellin.zeroContribution_eq_zero_of_grh hGRH χ _ _ _ σ T hs,
    sub_zero] using henergy

theorem gauss_bandEnergy_le {q : ℕ} [NeZero q]
    (F : DirichletCharacter ℂ q → ℝ → ℂ) (hF : ∀ χ, Continuous (F χ))
    (R E : ℝ) (hE : ∀ χ, bandEnergy (F χ) R ≤ E) (u : (ZMod q)ˣ) :
    bandEnergy
      (fun β => ∑ χ : DirichletCharacter ℂ q,
        F χ β * additiveWeight (u : ZMod q) χ) R ≤ (q : ℝ) * E := by
  classical
  have hsum :
      (∑ v : (ZMod q)ˣ, bandEnergy
        (fun β => ∑ χ : DirichletCharacter ℂ q,
          F χ β * additiveWeight (v : ZMod q) χ) R) ≤
        ∑ χ : DirichletCharacter ℂ q,
          (χ.conductor : ℝ) / q.totient * bandEnergy (F χ) R := by
    simp only [bandEnergy, ← integral_const_mul]
    rw [← integral_finsetSum, ← integral_finsetSum]
    · apply integral_mono
      · exact integrable_finsetSum _ (fun v _ =>
          ((continuous_finsetSum _ (fun χ _ =>
            (hF χ).mul_const _)).norm.pow 2).integrableOn_Icc)
      · exact integrable_finsetSum _ (fun χ _ =>
          (((hF χ).norm.pow 2).const_mul _).integrableOn_Icc)
      · intro β
        exact GoldbachOuterSkirt.outer_arc_character_energy (fun χ => F χ β)
    · intro χ _
      exact (((hF χ).norm.pow 2).const_mul _).integrableOn_Icc
    · intro v _
      exact ((continuous_finsetSum _ (fun χ _ =>
        (hF χ).mul_const _)).norm.pow 2).integrableOn_Icc
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc
    _ ≤ ∑ v : (ZMod q)ˣ, bandEnergy
        (fun β => ∑ χ : DirichletCharacter ℂ q,
          F χ β * additiveWeight (v : ZMod q) χ) R :=
      Finset.single_le_sum (fun v _ => bandEnergy_nonneg _ _) (Finset.mem_univ u)
    _ ≤ _ := hsum
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, ((q : ℝ) / q.totient) * E := by
      apply Finset.sum_le_sum
      intro χ _
      have hc : (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      exact mul_le_mul (div_le_div_of_nonneg_right hc hφ.le) (hE χ)
        (bandEnergy_nonneg _ _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      field_simp

theorem additive_contourWindow_energy_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (u : (ZMod q)ˣ)
      (X a b : ℕ) (R : ℝ), 1 ≤ X → X ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * X →
      0 ≤ R → R ≤ 1 →
      (∫ β in Set.Icc (-R) R,
        ‖∑ χ : DirichletCharacter ℂ q,
          ((∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase β k) -
            principalFlag χ * transform a b β 1) * additiveWeight (u : ZMod q) χ‖ ^ 2) ≤
        C * (q : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
          (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 := by
  obtain ⟨C, hC, hbound⟩ := contourWindow_energy_grh hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ u X a b R hX ha hab hb hR hR'
  let F (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
    (∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase β k) -
      principalFlag χ * transform a b β 1
  have hF (χ : DirichletCharacter ℂ q) : Continuous (F χ) := by
    apply Continuous.sub
    · exact continuous_finsetSum _ (fun k _ =>
        (by unfold phase; fun_prop : Continuous (fun β : ℝ => phase β k)).const_mul _)
    · have ha' : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < X) ha
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact (continuous_block_transform ha' hab' 1).const_mul _
  have hE (χ : DirichletCharacter ℂ q) : bandEnergy (F χ) R ≤
      C * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
        (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 := by
    exact hbound q χ X a b R hX ha hab hb hR hR'
  have he := gauss_bandEnergy_le F hF R _ hE u
  change (∫ β in Set.Icc (-R) R,
    ‖∑ χ : DirichletCharacter ℂ q, F χ β * additiveWeight (u : ZMod q) χ‖ ^ 2) ≤ _ at he
  convert he using 1
  ring

end GoldbachOuterMellin
end BundlePart13

section BundlePart14
open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace GoldbachTwistedMellin

theorem phase_add_eq (β x y : ℝ) :
    phase β (x + y) = phase β x * phase β y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sharp_phase_sum_shift (a b : ℕ) (hab : a ≤ b) (β : ℝ) :
    (∑ k ∈ Finset.Ioc a b, phase β k) =
      phase β ((a : ℝ) + 1) * ∑ j ∈ Finset.range (b - a), phase β j := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun j _ => a + 1 + j)
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioc.mp hk
    exact ⟨k - (a + 1), Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simpa only [Nat.cast_add, Nat.cast_one] using
      (phase_add_eq β ((a : ℝ) + 1) (j : ℝ)).symm

theorem abs_mul_norm_sharp_phase_sum_le (a b : ℕ) (hab : a ≤ b)
    {β : ℝ} (hβ : |β| ≤ 1) :
    |β| * ‖∑ k ∈ Finset.Ioc a b, phase β k‖ ≤ Real.pi := by
  have hp : 0 < 2 * Real.pi := by positivity
  have heq : DeepThreeQuarters.geometricSum (b - a) (β / (2 * Real.pi)) =
      ∑ j ∈ Finset.range (b - a), phase β j := by
    unfold DeepThreeQuarters.geometricSum
    apply Finset.sum_congr rfl
    intro j _
    unfold DeepThreeQuarters.geometricPhase phase
    congr 1
    push_cast
    field_simp
  have hnorm : ‖∑ k ∈ Finset.Ioc a b, phase β k‖ =
      ‖DeepThreeQuarters.geometricSum (b - a) (β / (2 * Real.pi))‖ := by
    rw [heq, sharp_phase_sum_shift a b hab, norm_mul, norm_phase, one_mul]
  have hhalf : |β / (2 * Real.pi)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hβ, Real.pi_gt_three]
  have hg := DeepThreeQuarters.abs_mul_norm_geometricSum_le_half (b - a) hhalf
  rw [abs_div, abs_of_pos hp, ← hnorm] at hg
  calc
    |β| * ‖∑ k ∈ Finset.Ioc a b, phase β k‖ =
        (2 * Real.pi) * ((|β| / (2 * Real.pi)) *
          ‖∑ k ∈ Finset.Ioc a b, phase β k‖) := by field_simp
    _ ≤ (2 * Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left hg hp.le
    _ = Real.pi := by ring

theorem phase_cell_integral_factor (β u : ℝ) (k : ℕ) :
    (∫ x in ((k : ℝ) + u)..((k : ℝ) + 1 + u), phase β x) =
      phase β ((k : ℝ) + 1) * ∫ v in (u - 1)..u, phase β v := by
  have h := intervalIntegral.integral_comp_add_left
    (f := phase β) (a := u - 1) (b := u) ((k : ℝ) + 1)
  have hl : (k : ℝ) + 1 + (u - 1) = (k : ℝ) + u := by ring
  rw [hl] at h
  rw [← h]
  simp_rw [phase_add_eq]
  exact intervalIntegral.integral_const_mul _ _

theorem phase_cells_integral_factor (β u : ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∫ x in ((a : ℝ) + u)..((b : ℝ) + u), phase β x) =
      (∑ k ∈ Finset.Ioc a b, phase β k) * ∫ v in (u - 1)..u, phase β v := by
  induction b, hab using Nat.le_induction with
  | base => simp only [Finset.Ioc_self, Finset.sum_empty, zero_mul,
      intervalIntegral.integral_same]
  | succ b hab ih =>
    have hI : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk : b + 1 ∉ Finset.Ioc a b := by simp
    rw [hI, Finset.sum_insert hk, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_phase β).intervalIntegrable _ ((b : ℝ) + u))
        ((continuous_phase β).intervalIntegrable _ _), ih,
      phase_cell_integral_factor]
    ring

theorem phase_unit_cell_error_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) :
    ‖(∫ v in (u - 1)..u, phase β v) - 1‖ ≤ |β| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u - 1) (b := u) (f := fun v => phase β v - 1) (C := |β|) (by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      have hv' : |v| ≤ 1 := abs_le.mpr
        ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
      have hd := phase_dist β v 0
      simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        sub_zero] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left hv' (abs_nonneg β)).trans_eq (mul_one _)))
  rw [intervalIntegral.integral_sub ((continuous_phase β).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const] at h
  simpa only [show u - (u - 1) = 1 by ring, abs_one, one_smul, mul_one] using h

theorem phase_cells_error_uniform {u β : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hβ : |β| ≤ 1) (a b : ℕ) (hab : a ≤ b) :
    ‖(∫ x in ((a : ℝ) + u)..((b : ℝ) + u), phase β x) -
      ∑ k ∈ Finset.Ioc a b, phase β k‖ ≤ Real.pi := by
  rw [phase_cells_integral_factor β u a b hab]
  have heq (S J : ℂ) : S * J - S = S * (J - 1) := by ring
  rw [heq, norm_mul]
  calc
    _ ≤ ‖∑ k ∈ Finset.Ioc a b, phase β k‖ * |β| :=
      mul_le_mul_of_nonneg_left (phase_unit_cell_error_le hu β) (norm_nonneg _)
    _ = |β| * ‖∑ k ∈ Finset.Ioc a b, phase β k‖ := by ring
    _ ≤ Real.pi := abs_mul_norm_sharp_phase_sum_le a b hab hβ

theorem principal_transform_sharp_error_le {a b : ℕ} (ha : 0 < a)
    (hab : a + 1 ≤ b) {β : ℝ} (hβ : |β| ≤ 1) :
    ‖transform a b β 1 - ∑ k ∈ Finset.Ioc a b, phase β k‖ ≤ Real.pi := by
  let S := ∑ k ∈ Finset.Ioc a b, phase β k
  let H := fun u : ℝ => ∫ x in ((a : ℝ) + u)..((b : ℝ) + u), phase β x
  have hi (x y : ℝ) := (continuous_phase β).intervalIntegrable x y (μ := volume)
  have hc : Continuous H := by
    let P := fun v : ℝ => ∫ x in (0 : ℝ)..v, phase β x
    have cp : Continuous P := intervalIntegral.continuous_primitive hi 0
    have eqH : H = fun u => P ((b : ℝ) + u) - P ((a : ℝ) + u) := by
      funext u
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hi 0 ((a : ℝ) + u)) (hi ((a : ℝ) + u) ((b : ℝ) + u))))
    rw [eqH]
    exact (cp.comp (continuous_const.add continuous_id)).sub
      (cp.comp (continuous_const.add continuous_id))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun u => H u - S) (C := Real.pi) (by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact phase_cells_error_uniform ⟨hu.1.le, hu.2⟩ hβ a b (by omega))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  rw [transform_eq_average (by exact_mod_cast ha) (by exact_mod_cast hab)]
  simpa [H, S, density] using h

end GoldbachTwistedMellin

namespace GoldbachOuterMellin

open Goldbach GoldbachSmoothing GoldbachTwistedMellin GoldbachGRHWindow

theorem norm_three_error_sq_le (f d p : ℂ) (M K : ℝ)
    (hd : ‖d‖ ≤ M) (hp : ‖p‖ ≤ K) :
    ‖f + d + p‖ ^ 2 ≤ 3 * ‖f‖ ^ 2 + (3 * M ^ 2 + 3 * K ^ 2) := by
  have hn : ‖f + d + p‖ ≤ ‖f‖ + M + K := by
    calc
      _ ≤ ‖f + d‖ + ‖p‖ := norm_add_le (f + d) p
      _ ≤ (‖f‖ + ‖d‖) + ‖p‖ := add_le_add (norm_add_le f d) (le_refl ‖p‖)
      _ ≤ ‖f‖ + M + K := add_le_add (add_le_add (le_refl ‖f‖) hd) hp
  have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hn2, sq_nonneg (‖f‖ - M), sq_nonneg (‖f‖ - K), sq_nonneg (M - K)]

theorem sharp_error_decomposition (A m T S D F : ℂ) (h : F = A - m * T - D) :
    A - m * S = F + D + m * (T - S) := by
  rw [h]
  ring

noncomputable def actualAdditiveBlock {q : ℕ} [NeZero q]
    (r : ZMod q) (a b : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc a b,
    (ArithmeticFunction.vonMangoldt k : ℂ) * phase β k *
      ZMod.stdAddChar (r * (k : ZMod q))

noncomputable def sharpAdditiveBlockError {q : ℕ} [NeZero q]
    (r : ZMod q) (a b : ℕ) (β : ℝ) : ℂ :=
  actualAdditiveBlock r a b β -
    additiveModel q r * ∑ k ∈ Finset.Ioc a b, phase β k

theorem continuous_actualAdditiveBlock {q : ℕ} [NeZero q]
    (r : ZMod q) (a b : ℕ) : Continuous (actualAdditiveBlock r a b) := by
  apply continuous_finsetSum
  intro k _
  exact ((by unfold phase; fun_prop : Continuous (fun β : ℝ => phase β k)).const_mul
    (ArithmeticFunction.vonMangoldt k : ℂ)).mul_const _

theorem continuous_sharpAdditiveBlockError {q : ℕ} [NeZero q]
    (r : ZMod q) (a b : ℕ) : Continuous (sharpAdditiveBlockError r a b) := by
  apply (continuous_actualAdditiveBlock r a b).sub
  exact (continuous_finsetSum (Finset.Ioc a b) (fun k _ =>
    (by unfold phase; fun_prop : Continuous (fun β : ℝ => phase β k)))).const_mul _

set_option maxHeartbeats 2000000 in
theorem actual_additive_block_energy_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (u : (ZMod q)ˣ)
      (X a b : ℕ) (R : ℝ),
      1 ≤ X → X ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * X → 0 ≤ R → R ≤ 1 →
      (∫ β in Set.Icc (-R) R, ‖sharpAdditiveBlockError (u : ZMod q) a b β‖ ^ 2) ≤
        C * (q : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
          (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 +
        6 * R * ((Nat.log 2 b : ℝ) * Real.log q) ^ 2 +
        6 * Real.pi ^ 2 * R := by
  obtain ⟨C, hC, hbound⟩ := additive_contourWindow_energy_grh hGRH
  refine ⟨3 * C, by positivity, ?_⟩
  intro q _ u X a b R hX ha hab hb hR hR'
  let r : ZMod q := (u : ZMod q)
  let F (β : ℝ) : ℂ := ∑ χ : DirichletCharacter ℂ q,
    ((∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase β k) -
      principalFlag χ * transform a b β 1) * additiveWeight r χ
  let D (β : ℝ) : ℂ :=
    ∑ k ∈ (Finset.Ioc a b).filter (fun k : ℕ => ¬IsUnit (k : ZMod q)),
      (ArithmeticFunction.vonMangoldt k : ℂ) * phase β k *
        ZMod.stdAddChar (r * (k : ZMod q))
  let P (β : ℝ) : ℂ := additiveModel q r *
    (transform a b β 1 - ∑ k ∈ Finset.Ioc a b, phase β k)
  let M : ℝ := (Nat.log 2 b : ℝ) * Real.log q
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have ha0 : 0 < a := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro χ _
    apply Continuous.mul_const
    apply Continuous.sub
    · exact continuous_finsetSum _ (fun k _ =>
        (by unfold phase; fun_prop : Continuous (fun β : ℝ => phase β k)).const_mul _)
    · exact (continuous_block_transform ha' hab' 1).const_mul _
  have hD (β : ℝ) : ‖D β‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    have hm := GoldbachOuterSkirt.mangoldt_nonunit_mass (q := q)
      (Finset.Ioc a b) (fun k hk => (Finset.mem_Ioc.mp hk).2)
    simpa only [D, M, norm_mul, norm_phase, ZMod.stdAddChar_apply,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hm
  have hP (β : ℝ) (hβ : β ∈ Set.Icc (-R) R) : ‖P β‖ ≤ Real.pi := by
    have hβ' : |β| ≤ 1 := (abs_le.mpr hβ).trans hR'
    rw [norm_mul]
    exact (mul_le_mul (norm_unit_model r)
      (principal_transform_sharp_error_le ha0 hab hβ') (norm_nonneg _)
      (by positivity : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  have heq (β : ℝ) : sharpAdditiveBlockError r a b β = F β + D β + P β := by
    exact sharp_error_decomposition _ _ _ _ _ _
      (twistedBlock_gauss_decomposition r a b β)
  have hp (β : ℝ) (hβ : β ∈ Set.Icc (-R) R) :
      ‖sharpAdditiveBlockError r a b β‖ ^ 2 ≤
        3 * ‖F β‖ ^ 2 + (3 * M ^ 2 + 3 * Real.pi ^ 2) := by
    rw [heq]
    exact norm_three_error_sq_le (F β) (D β) (P β) M Real.pi (hD β) (hP β hβ)
  have hiA : IntegrableOn (fun β => ‖sharpAdditiveBlockError r a b β‖ ^ 2)
      (Set.Icc (-R) R) :=
    ((continuous_sharpAdditiveBlockError r a b).norm.pow 2).integrableOn_Icc
  have hiF : IntegrableOn (fun β => ‖F β‖ ^ 2) (Set.Icc (-R) R) :=
    (hF.norm.pow 2).integrableOn_Icc
  have hiC : IntegrableOn (fun _ : ℝ => 3 * M ^ 2 + 3 * Real.pi ^ 2)
      (Set.Icc (-R) R) := integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)
  have hi := setIntegral_mono_on hiA ((hiF.const_mul 3).add hiC) measurableSet_Icc hp
  change (∫ β in Set.Icc (-R) R, ‖sharpAdditiveBlockError r a b β‖ ^ 2) ≤
    ∫ β in Set.Icc (-R) R, 3 * ‖F β‖ ^ 2 + (3 * M ^ 2 + 3 * Real.pi ^ 2) at hi
  rw [integral_add (hiF.const_mul 3) hiC, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hi
  have hE := hbound q u X a b R hX ha hab hb hR hR'
  change (∫ β in Set.Icc (-R) R, ‖F β‖ ^ 2) ≤ _ at hE
  exact hi.trans ((add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 3))
    (le_refl ((R - -R) * (3 * M ^ 2 + 3 * Real.pi ^ 2)))).trans_eq
      (by dsimp only [M]; ring))

theorem nat_log2_block_le {X b : ℕ} (_hX : 1 ≤ X) (hb0 : 0 < b)
    (hb : b ≤ 2 * X) :
    (Nat.log 2 b : ℝ) ≤ Real.log (2 * (X : ℝ)) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := Real.natLog_le_logb b 2
  rw [Real.logb] at hn
  refine hn.trans (div_le_div_of_nonneg_right ?_ hl2.le)
  apply Real.log_le_log (by exact_mod_cast hb0)
  exact_mod_cast hb

theorem actual_additive_block_energy_log_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (u : (ZMod q)ˣ)
      (X a b : ℕ) (R : ℝ),
      1 ≤ X → X ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * X → 0 ≤ R → R ≤ 1 →
      (∫ β in Set.Icc (-R) R, ‖sharpAdditiveBlockError (u : ZMod q) a b β‖ ^ 2) ≤
        C * (q : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
          (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 +
        (6 / (Real.log 2) ^ 2) * R * (Real.log q) ^ 2 *
          (Real.log (2 * (X : ℝ))) ^ 2 + 6 * Real.pi ^ 2 * R := by
  obtain ⟨C, hC, hbound⟩ := actual_additive_block_energy_grh hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ u X a b R hX ha hab hb hR hR'
  have hn := nat_log2_block_le hX (by omega : 0 < b) (by omega : b ≤ 2 * X)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hm := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg (Nat.log 2 b)) hlq)
    (mul_le_mul_of_nonneg_right hn hlq) 2
  have hErr : 6 * R * ((Nat.log 2 b : ℝ) * Real.log q) ^ 2 ≤
      (6 / (Real.log 2) ^ 2) * R * (Real.log q) ^ 2 *
        (Real.log (2 * (X : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 6 * R)).trans_eq ?_
    field_simp
  exact (hbound q u X a b R hX ha hab hb hR hR').trans
    (add_le_add (add_le_add (le_refl _) hErr) (le_refl _))

theorem actualAdditiveBlock_rational {q : ℕ} [NeZero q]
    (s a b : ℕ) (β : ℝ) :
    actualAdditiveBlock (s : ZMod q) a b (2 * Real.pi * β) =
      GoldbachOuterSkirt.outerMangoldtBlock (Finset.Ioc a b) ((s : ℝ) / q + β) := by
  unfold actualAdditiveBlock GoldbachOuterSkirt.outerMangoldtBlock
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, rational_phase]

end GoldbachOuterMellin
end BundlePart14

section BundlePart15
open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace GoldbachOuterMellin

open Goldbach GoldbachSmoothing GoldbachTwistedMellin GoldbachGRHWindow

theorem affine_full_band_integral_eq (g : ℝ → ℝ) (K c R : ℝ)
    (hK : 0 < K) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (c - R / K) (c + R / K), g (K * (t - c))) =
      K⁻¹ * ∫ β in Set.Icc (-R) R, g β := by
  have hl : K * (c - R / K) - K * c = -R := by field_simp [hK.ne']; ring
  have hr : K * (c + R / K) - K * c = R := by field_simp [hK.ne']; ring
  have hcyc : c - R / K ≤ c + R / K := by
    have := div_nonneg hR hK.le
    linarith
  have hrad : -R ≤ R := by linarith
  have hi := intervalIntegral.integral_comp_mul_sub (f := g)
    (a := c - R / K) (b := c + R / K) hK.ne' (K * c)
  have hf : (fun t => g (K * t - K * c)) = (fun t => g (K * (t - c))) := by
    funext t
    congr 1
    ring
  rw [hl, hr, hf, intervalIntegral.integral_of_le hcyc,
    intervalIntegral.integral_of_le hrad] at hi
  simpa only [integral_Icc_eq_integral_Ioc, smul_eq_mul] using hi

theorem affine_subband_integral_le (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (K c R α s : ℝ) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hcover : ∀ t ∈ Set.Icc (α - s) (α + s), K * (t - c) ∈ Set.Icc (-R) R) :
    (∫ t in Set.Icc (α - s) (α + s), g (K * (t - c))) ≤
      ∫ β in Set.Icc (-R) R, g β := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsub : Set.Icc (α - s) (α + s) ⊆ Set.Icc (c - R / K) (c + R / K) := by
    intro t ht
    have hc := hcover t ht
    have hdiv : K * (R / K) = R := mul_div_cancel₀ R hK0.ne'
    constructor <;> nlinarith only [hc.1, hc.2, hdiv, hK0]
  have hcont : Continuous (fun t => g (K * (t - c))) :=
    hg.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hInt : IntegrableOn (fun t => g (K * (t - c)))
      (Set.Icc (c - R / K) (c + R / K)) := hcont.integrableOn_Icc
  have hmono := setIntegral_mono_set hInt
    (Filter.Eventually.of_forall fun t => hg0 (K * (t - c)))
    (Filter.Eventually.of_forall hsub)
  rw [affine_full_band_integral_eq g K c R hK0 hR] at hmono
  have hinv : K⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hK0).mpr (by simpa only [one_mul] using hK)
  exact hmono.trans (mul_le_of_le_one_left (integral_nonneg (fun β => hg0 β)) hinv)

theorem dirichlet_band_cover {q h : ℕ} (hq : 0 < q) (hh : 1024 ≤ h)
    (hq' : (q : ℝ) ≤ Real.sqrt h) {α c : ℝ}
    (happrox : |α - c| ≤ 1 / ((q : ℝ) * Real.sqrt h)) :
    let R : ℝ := 4 * Real.pi / ((q : ℝ) * Real.sqrt h)
    0 ≤ R ∧ R ≤ 1 ∧ ∀ t ∈ Set.Icc (α - 1 / (h : ℝ)) (α + 1 / (h : ℝ)),
      2 * Real.pi * (t - c) ∈ Set.Icc (-R) R := by
  dsimp only
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 32 ≤ Real.sqrt (h : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hh
  have hs0 : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh0
  have hden : 32 ≤ (q : ℝ) * Real.sqrt h := by
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hq1) hs0.le]
  have hden0 : 0 < (q : ℝ) * Real.sqrt h := by positivity
  have hdenh : (q : ℝ) * Real.sqrt h ≤ h := by
    have hm := mul_le_mul_of_nonneg_right hq' (Real.sqrt_nonneg (h : ℝ))
    simpa only [Real.mul_self_sqrt hh0.le] using hm
  have hinv : 1 / (h : ℝ) ≤ 1 / ((q : ℝ) * Real.sqrt h) :=
    one_div_le_one_div_of_le hden0 hdenh
  refine ⟨by positivity, (div_le_one hden0).mpr ?_, ?_⟩
  · linarith only [Real.pi_lt_four, hden]
  · intro t ht
    have ht' : |t - α| ≤ 1 / (h : ℝ) := abs_le.mpr
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have htc : |t - c| ≤ 2 / ((q : ℝ) * Real.sqrt h) := by
      calc
        _ = |(t - α) + (α - c)| := by congr 1; ring
        _ ≤ |t - α| + |α - c| := abs_add_le _ _
        _ ≤ 1 / (h : ℝ) + 1 / ((q : ℝ) * Real.sqrt h) := add_le_add ht' happrox
        _ ≤ 1 / ((q : ℝ) * Real.sqrt h) + 1 / ((q : ℝ) * Real.sqrt h) :=
          by exact add_le_add hinv (le_refl _)
        _ = _ := by ring
    apply abs_le.mp
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_left htc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).trans_eq
      (by ring)

theorem actual_shifted_band_energy_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (s : ℕ) (_hs : s.Coprime q)
      (X a b h : ℕ) (α : ℝ),
      1 ≤ X → X ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * X → 1024 ≤ h →
      (q : ℝ) ≤ Real.sqrt h → |α - (s : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt h) →
      let R : ℝ := 4 * Real.pi / ((q : ℝ) * Real.sqrt h)
      (∫ t in Set.Icc (α - 1 / (h : ℝ)) (α + 1 / (h : ℝ)),
        ‖GoldbachOuterSkirt.outerMangoldtBlock (Finset.Ioc a b) t -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
            ∑ k ∈ Finset.Ioc a b, phase (2 * Real.pi * (t - (s : ℝ) / q)) k‖ ^ 2) ≤
        C * (q : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) * (1 + R * X) *
          (logHeight q ((2 * (X : ℝ)) ^ 8 + 3)) ^ 6 +
        (6 / (Real.log 2) ^ 2) * R * (Real.log q) ^ 2 *
          (Real.log (2 * (X : ℝ))) ^ 2 + 6 * Real.pi ^ 2 * R := by
  obtain ⟨C, hC, hbound⟩ := actual_additive_block_energy_log_grh hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ s hs X a b h α hX ha hab hb hh hq happrox
  let R : ℝ := 4 * Real.pi / ((q : ℝ) * Real.sqrt h)
  let c : ℝ := (s : ℝ) / q
  let K : ℝ := 2 * Real.pi
  let g (β : ℝ) : ℝ := ‖sharpAdditiveBlockError (s : ZMod q) a b β‖ ^ 2
  have hg : Continuous g := (continuous_sharpAdditiveBlockError (s : ZMod q) a b).norm.pow 2
  have hg0 : ∀ β, 0 ≤ g β := fun _ => sq_nonneg _
  obtain ⟨hR, hR', hcover⟩ := dirichlet_band_cover (NeZero.pos q) hh hq happrox
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [Real.pi_gt_three]
  have hsub := affine_subband_integral_le g hg hg0 K c R α (1 / (h : ℝ)) hK hR hcover
  have hE := hbound q (ZMod.unitOfCoprime s hs) X a b R hX ha hab hb hR hR'
  simp only [ZMod.coe_unitOfCoprime] at hE
  have hmodel := additiveModel_eq_moebius (s : ZMod q)
    ((ZMod.isUnit_iff_coprime s q).mpr hs)
  have hident (t : ℝ) : sharpAdditiveBlockError (s : ZMod q) a b (K * (t - c)) =
      GoldbachOuterSkirt.outerMangoldtBlock (Finset.Ioc a b) t -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          ∑ k ∈ Finset.Ioc a b, phase (2 * Real.pi * (t - (s : ℝ) / q)) k := by
    dsimp only [sharpAdditiveBlockError, K, c]
    rw [actualAdditiveBlock_rational, hmodel,
      show (s : ℝ) / q + (t - (s : ℝ) / q) = t by ring]
  have hout := hsub.trans hE
  dsimp only [g] at hout
  simp_rw [hident] at hout
  exact hout

end GoldbachOuterMellin
end BundlePart15

section BundlePart16
open Complex Finset
open scoped BigOperators

namespace UniformRamanujanFourier

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337.RealPhase
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc


theorem rational_separation (a r k : ℤ) (q d : ℕ)
    (hq : 0 < q) (hd : 0 < d)
    (hne : a * (d : ℤ) - r * (q : ℤ) - k * ((q : ℤ) * d) ≠ 0) :
    1 / ((q : ℝ) * d) ≤ |(a : ℝ) / q - (r : ℝ) / d - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : (1 : ℤ) ≤ |a * (d : ℤ) - r * (q : ℤ) - k * ((q : ℤ) * d)| :=
    by have hh := abs_pos.mpr hne; omega
  have hr : (1 : ℝ) ≤ |(a : ℝ) * d - r * q - k * ((q : ℝ) * d)| := by
    exact_mod_cast hi
  have he : (a : ℝ) * d - r * q - k * ((q : ℝ) * d) =
      ((a : ℝ) / q - (r : ℝ) / d - k) * ((q : ℝ) * d) := by
    field_simp
  rw [he, abs_mul, abs_of_pos (mul_pos hqR hdR)] at hr
  exact (div_le_iff₀ (mul_pos hqR hdR)).mpr hr


theorem perturbed_separation (a r : ℤ) (q d : ℕ) (t ε : ℝ)
    (hq : 0 < q) (hd : 0 < d)
    (hne : ∀ k : ℤ, a * (d : ℤ) - r * (q : ℤ) - k * ((q : ℤ) * d) ≠ 0)
    (ht : |t - (a : ℝ) / q| ≤ ε)
    (hε : ε ≤ 1 / (2 * ((q : ℝ) * d))) :
    1 / (2 * ((q : ℝ) * d)) ≤ integerDistance (t - (r : ℝ) / d) := by
  let k : ℤ := round (t - (r : ℝ) / d)
  have hs := rational_separation a r k q d hq hd (hne k)
  have ht' := abs_add_le (t - (a : ℝ) / q)
    ((a : ℝ) / q - (r : ℝ) / d - k)
  have htri : |(a : ℝ) / q - (r : ℝ) / d - k| ≤
      |t - (r : ℝ) / d - k| + |t - (a : ℝ) / q| := by
    calc
      _ = |(t - (r : ℝ) / d - k) - (t - (a : ℝ) / q)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have he : 1 / ((q : ℝ) * d) = 2 * (1 / (2 * ((q : ℝ) * d))) := by ring
  unfold integerDistance
  change 1 / (2 * ((q : ℝ) * d)) ≤ |t - (r : ℝ) / d - k|
  linarith


theorem norm_geometric_le (x D : ℝ) (N : ℕ) (hD : 0 < D)
    (hx : 1 / (2 * D) ≤ integerDistance x) :
    ‖∑ n ∈ range N, OAI.Problem337.RealPhase.phase ((n : ℝ) * x)‖ ≤ D := by
  have hp : 0 < integerDistance x := lt_of_lt_of_le (by positivity) hx
  have hb := norm_sum_phase_le_envelope x N
  rw [envelope, ite_eq_right (ne_of_gt hp)] at hb
  have hi : 1 / (2 * integerDistance x) ≤ D := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * integerDistance x)).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * D)).mp hx
    nlinarith
  exact (hb.trans (min_le_right _ _)).trans hi



noncomputable def sharpKernel (A B : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Ioc A B, GoldbachMajorArc.phase ((k : ℝ) * x)

theorem norm_sharpKernel_le (A B : ℕ) (hAB : A ≤ B) (x D : ℝ)
    (hD : 0 < D) (hx : 1 / (2 * D) ≤ integerDistance x) :
    ‖sharpKernel A B x‖ ≤ 2 * D := by
  have hp (N : ℕ) :
      ‖∑ n ∈ range N, GoldbachMajorArc.phase ((n : ℝ) * x)‖ ≤ D := by
    convert norm_geometric_le x D N hD hx using 1
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    unfold GoldbachMajorArc.phase OAI.Problem337.RealPhase.phase
    congr 1
    push_cast
    ring
  have he : sharpKernel A B x =
      (∑ n ∈ range (B + 1), GoldbachMajorArc.phase ((n : ℝ) * x)) -
      ∑ n ∈ range (A + 1), GoldbachMajorArc.phase ((n : ℝ) * x) := by
    unfold sharpKernel
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hAB)]
    congr 1
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hp (B + 1), hp (A + 1)])


noncomputable def modelFourier (Q A B : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc A B, RamanujanPrimeWindowMain.RamanujanT Q (k : ℤ) *
    GoldbachMajorArc.phase ((k : ℝ) * t)

theorem modelFourier_expansion (Q A B : ℕ) (t : ℝ) :
    modelFourier Q A B t =
      ∑ d ∈ Icc 1 Q, ∑ r ∈ (range d).filter (fun r => r.Coprime d),
        unitMean d r * sharpKernel A B (t - (r : ℝ) / d) := by
  unfold modelFourier RamanujanPrimeWindowMain.RamanujanT sharpKernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc]
  congr 1
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


def Nonresonant (a : ℤ) (q d r : ℕ) : Prop :=
  ∀ k : ℤ, a * (d : ℤ) - (r : ℤ) * q - k * ((q : ℤ) * d) ≠ 0


noncomputable def offcenter (Q A B : ℕ) (a : ℤ) (q : ℕ) (t : ℝ) : ℂ := by
  classical
  exact ∑ d ∈ Icc 1 Q,
    ∑ r ∈ (range d).filter (fun r => r.Coprime d ∧ Nonresonant a q d r),
      unitMean d r * sharpKernel A B (t - (r : ℝ) / d)


theorem norm_offcenter_le (Q A B : ℕ) (a : ℤ) (q : ℕ) (t ε : ℝ)
    (hQ : 0 < Q) (hq : 0 < q) (hAB : A ≤ B)
    (ht : |t - (a : ℝ) / q| ≤ ε)
    (hε : ε ≤ 1 / (2 * ((q : ℝ) * Q))) :
    ‖offcenter Q A B a q t‖ ≤ 2 * (q : ℝ) * Q ^ 3 := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hconst : 0 ≤ 2 * ((q : ℝ) * Q) := by positivity
  unfold offcenter
  apply (norm_sum_le _ _).trans
  calc
    ∑ d ∈ Icc 1 Q, ‖∑ r ∈ (range d).filter
        (fun r => r.Coprime d ∧ Nonresonant a q d r),
        unitMean d r * sharpKernel A B (t - (r : ℝ) / d)‖
      ≤ ∑ d ∈ Icc 1 Q, (Q : ℝ) * (2 * ((q : ℝ) * Q)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := (mem_Icc.mp hd).1
        have hdQ : d ≤ Q := (mem_Icc.mp hd).2
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
        let S := (range d).filter (fun r => r.Coprime d ∧ Nonresonant a q d r)
        have hcard : (S.card : ℝ) ≤ Q := by
          exact_mod_cast (Finset.card_filter_le (range d) _).trans (by simpa using hdQ)
        have hdist (r : ℕ) (hr : r ∈ S) :
            1 / (2 * ((q : ℝ) * Q)) ≤ integerDistance (t - (r : ℝ) / d) := by
          have hden : 1 / (2 * ((q : ℝ) * Q)) ≤ 1 / (2 * ((q : ℝ) * d)) :=
            one_div_le_one_div_of_le (by positivity) (by
              have hh : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
              nlinarith)
          exact hden.trans (perturbed_separation a (r : ℤ) q d t ε hq hd0
            (mem_filter.mp hr).2.2 ht (hε.trans hden))
        apply (norm_sum_le _ _).trans
        calc
          ∑ r ∈ S, ‖unitMean d r * sharpKernel A B (t - (r : ℝ) / d)‖
              ≤ ∑ r ∈ S, 2 * ((q : ℝ) * Q) := by
                apply Finset.sum_le_sum
                intro r hr
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right
                  (RamanujanPrimeWindowMain.unitMean_norm_le_one hd0 (mem_filter.mp hr).2.1)
                  (norm_nonneg _)).trans (by simpa using (norm_sharpKernel_le A B hAB _ ((q : ℝ) * Q) (by positivity) (hdist r hr)))
          _ = (S.card : ℝ) * (2 * ((q : ℝ) * Q)) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard hconst
    _ = 2 * (q : ℝ) * Q ^ 3 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      push_cast
      ring



theorem reduced_nonresonant (a q r d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (haq : a < q) (hrd : r < d) (ha : a.Coprime q) (hr : r.Coprime d)
    (hne : a ≠ r ∨ q ≠ d) : Nonresonant (a : ℤ) q d r := by
  intro k hk
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have haZ : (a : ℤ) < q := by exact_mod_cast haq
  have hrZ : (r : ℤ) < d := by exact_mod_cast hrd
  have hprod : (0 : ℤ) < (q : ℤ) * d := mul_pos hqZ hdZ
  have hlo : -(q : ℤ) * d < (a : ℤ) * d - (r : ℤ) * q := by
    nlinarith [Int.natCast_nonneg a, Int.natCast_nonneg r]
  have hhi : (a : ℤ) * d - (r : ℤ) * q < (q : ℤ) * d := by
    nlinarith [Int.natCast_nonneg a, Int.natCast_nonneg r]
  have hklo : (-1 : ℤ) < k := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (le_of_lt hprod)
    nlinarith [hk]
  have hkhi : k < (1 : ℤ) := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (le_of_lt hprod)
    nlinarith [hk]
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  have he : a * d = r * q := by exact_mod_cast (by nlinarith [hk] : (a : ℤ) * d = r * q)
  have hqd : q ∣ d := ha.symm.dvd_of_dvd_mul_left ⟨r, by nlinarith [he]⟩
  have hdq : d ∣ q := hr.symm.dvd_of_dvd_mul_left ⟨a, by nlinarith [he]⟩
  have hde : q = d := Nat.dvd_antisymm hqd hdq
  have hae : a = r := by rw [← hde] at he; nlinarith [he]
  exact hne.elim (fun h => h hae) (fun h => h hde)


theorem approximation_error (q Q : ℕ) (h α t : ℝ)
    (hq : 0 < q) (hQ : 0 < Q)
    (hqH : (q : ℝ) ≤ Real.sqrt h) (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h) (a : ℤ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt h)) :
    |t - (a : ℝ) / q| ≤ 1 / (2 * ((q : ℝ) * Q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHpos : 0 < Real.sqrt h := by linarith
  have hh : 0 ≤ h := le_of_lt (Real.sqrt_pos.mp hHpos)
  have hs := Real.sq_sqrt hh
  have hqh : (q : ℝ) * Real.sqrt h ≤ h := by nlinarith
  have h1 : 1 / h ≤ 1 / ((q : ℝ) * Real.sqrt h) :=
    one_div_le_one_div_of_le (by positivity) hqh
  have h2 : 2 * (1 / ((q : ℝ) * Real.sqrt h)) ≤
      1 / (2 * ((q : ℝ) * Q)) := by
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (q : ℝ) * Real.sqrt h)
      (by positivity : 0 < 2 * ((q : ℝ) * Q))).mpr
    nlinarith
  calc
    _ = |(t - α) + (α - (a : ℝ) / q)| := by congr 1; ring
    _ ≤ |t - α| + |α - (a : ℝ) / q| := abs_add_le _ _
    _ ≤ 1 / h + 1 / ((q : ℝ) * Real.sqrt h) := add_le_add ht hα
    _ ≤ _ := by linarith


theorem nonresonant_iff (a q r d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (haq : a < q) (hrd : r < d) (ha : a.Coprime q) (hr : r.Coprime d) :
    Nonresonant (a : ℤ) q d r ↔ a ≠ r ∨ q ≠ d := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases hn with ⟨har, hqd⟩
    subst r
    subst d
    exact h 0 (by ring)
  · exact reduced_nonresonant a q r d hq hd haq hrd ha hr


theorem modelFourier_sub_resonant (Q A B a q : ℕ) (t : ℝ)
    (hq : 0 < q) (haq : a < q) (ha : a.Coprime q) (hqQ : q ≤ Q) :
    modelFourier Q A B t - unitMean q a * sharpKernel A B (t - (a : ℝ) / q) =
      offcenter Q A B (a : ℤ) q t := by
  classical
  let f (d r : ℕ) := unitMean d r * sharpKernel A B (t - (r : ℝ) / d)
  have hs : modelFourier Q A B t = offcenter Q A B (a : ℤ) q t +
      ∑ d ∈ Icc 1 Q, ∑ r ∈ (range d).filter
        (fun r => r.Coprime d ∧ ¬Nonresonant (a : ℤ) q d r), f d r := by
    rw [modelFourier_expansion]
    unfold offcenter
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    symm
    simpa only [Finset.filter_filter] using
      (Finset.sum_filter_add_sum_filter_not ((range d).filter (fun r => r.Coprime d))
        (fun r => Nonresonant (a : ℤ) q d r) (f d))
  have hr : (∑ d ∈ Icc 1 Q, ∑ r ∈ (range d).filter
        (fun r => r.Coprime d ∧ ¬Nonresonant (a : ℤ) q d r), f d r) = f q a := by
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single a]
      · intro r hr hra
        have hr' := mem_filter.mp hr
        exact False.elim (hr'.2.2 ((nonresonant_iff a q r q hq hq haq
          (mem_range.mp hr'.1) ha hr'.2.1).mpr (Or.inl (Ne.symm hra))))
      · intro hn
        exfalso
        apply hn
        exact mem_filter.mpr ⟨mem_range.mpr haq, ha, by
          intro h
          exact h 0 (by ring)⟩
    · intro d hd hdq
      apply Finset.sum_eq_zero
      intro r hr
      have hr' := mem_filter.mp hr
      exact False.elim (hr'.2.2 ((nonresonant_iff a q r d hq (mem_Icc.mp hd).1
        haq (mem_range.mp hr'.1) ha hr'.2.1).mpr (Or.inr (Ne.symm hdq))))
    · intro hn
      exact False.elim (hn (mem_Icc.mpr ⟨hq, hqQ⟩))
  rw [hr] at hs
  dsimp only [f] at hs
  exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hs)


theorem norm_modelFourier_sub_resonant_le (Q A B a q : ℕ) (h α t : ℝ)
    (hQ : 0 < Q) (hq : 0 < q) (hAB : A ≤ B)
    (haq : a < q) (ha : a.Coprime q) (hqQ : q ≤ Q)
    (hqH : (q : ℝ) ≤ Real.sqrt h) (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h)
    (hα : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt h)) :
    ‖modelFourier Q A B t -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        sharpKernel A B (t - (a : ℝ) / q)‖ ≤ 2 * (q : ℝ) * Q ^ 3 := by
  rw [← RamanujanPrimeWindowMain.unitMean_eq_moebius ha,
    modelFourier_sub_resonant Q A B a q t hq haq ha hqQ]
  exact norm_offcenter_le Q A B (a : ℤ) q t _ hQ hq hAB
    (approximation_error q Q h α t hq hQ hqH hH ht (a : ℤ) (by simpa using hα)) le_rfl



theorem modelFourier_eq_offcenter_of_lt (Q A B a q : ℕ) (t : ℝ)
    (hq : 0 < q) (haq : a < q) (ha : a.Coprime q) (hQq : Q < q) :
    modelFourier Q A B t = offcenter Q A B (a : ℤ) q t := by
  classical
  rw [modelFourier_expansion]
  unfold offcenter
  apply Finset.sum_congr rfl
  intro d hd
  have hdQ := (mem_Icc.mp hd).2
  congr 1
  ext r
  simp only [mem_filter]
  constructor
  · intro hr
    exact ⟨hr.1, hr.2, reduced_nonresonant a q r d hq (mem_Icc.mp hd).1
      haq (mem_range.mp hr.1) ha hr.2 (Or.inr (by omega))⟩
  · intro hr
    exact ⟨hr.1, hr.2.1⟩


theorem endpoint_zero (Q A B : ℕ) (h α t : ℝ) (hQ : 0 < Q) (hAB : A ≤ B)
    (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h) (hα : |α| ≤ 1 / Real.sqrt h) :
    ‖modelFourier Q A B t - sharpKernel A B t‖ ≤ 2 * (Q : ℝ) ^ 3 := by
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh := norm_modelFourier_sub_resonant_le Q A B 0 1 h α t hQ (by decide) hAB
    (by decide) (by decide) hQ (by simpa only [Nat.cast_one] using (show (1 : ℝ) ≤ Real.sqrt h by linarith)) hH ht (by simpa using hα)
  simpa using hh


theorem phase_int (j : ℤ) : GoldbachMajorArc.phase (j : ℝ) = 1 := by
  unfold GoldbachMajorArc.phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

theorem phase_nat_mul_sub_one (k : ℕ) (t : ℝ) :
    GoldbachMajorArc.phase ((k : ℝ) * (t - 1)) =
      GoldbachMajorArc.phase ((k : ℝ) * t) := by
  have he : GoldbachMajorArc.phase ((k : ℝ) * (t - 1)) =
      GoldbachMajorArc.phase ((k : ℝ) * t) * GoldbachMajorArc.phase (-(k : ℝ)) := by
    unfold GoldbachMajorArc.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi : GoldbachMajorArc.phase (-(k : ℝ)) = 1 := by
    simpa only [Int.cast_neg, Int.cast_natCast] using phase_int (-(k : ℤ))
  rw [he, hi, mul_one]

theorem modelFourier_sub_one (Q A B : ℕ) (t : ℝ) :
    modelFourier Q A B (t - 1) = modelFourier Q A B t := by
  unfold modelFourier
  simp_rw [phase_nat_mul_sub_one]


theorem endpoint_one (Q A B : ℕ) (h α t : ℝ) (hQ : 0 < Q) (hAB : A ≤ B)
    (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h) (hα : |α - 1| ≤ 1 / Real.sqrt h) :
    ‖modelFourier Q A B t - sharpKernel A B (t - 1)‖ ≤ 2 * (Q : ℝ) ^ 3 := by
  have hh := endpoint_zero Q A B h (α - 1) (t - 1) hQ hAB hH
    (by convert ht using 1; congr 1; ring) hα
  rw [modelFourier_sub_one] at hh
  exact hh



theorem uniform_ramanujan_fourier (Q A B a q : ℕ) (h α t : ℝ)
    (hQ : 0 < Q) (hq : 0 < q) (hAB : A ≤ B)
    (haq : a ≤ q) (ha : a.Coprime q)
    (hqH : (q : ℝ) ≤ Real.sqrt h) (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h)
    (hα : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt h)) :
    ‖modelFourier Q A B t -
      (if q ≤ Q then ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        sharpKernel A B (t - (a : ℝ) / q) else 0)‖ ≤ 2 * (q : ℝ) * Q ^ 3 := by
  by_cases haq' : a < q
  · by_cases hqQ : q ≤ Q
    · rw [ite_eq_left hqQ]
      exact norm_modelFourier_sub_resonant_le Q A B a q h α t
        hQ hq hAB haq' ha hqQ hqH hH ht hα
    · rw [ite_eq_right hqQ, sub_zero,
        modelFourier_eq_offcenter_of_lt Q A B a q t hq haq' ha (by omega)]
      exact norm_offcenter_le Q A B (a : ℤ) q t _ hQ hq hAB
        (approximation_error q Q h α t hq hQ hqH hH ht (a : ℤ) (by simpa using hα)) le_rfl
  · have hae : a = q := by omega
    subst a
    have hq1 : q = 1 := by simpa using ha
    subst q
    rw [ite_eq_left (show 1 ≤ Q by omega)]
    simpa using endpoint_one Q A B h α t hQ hAB hH ht (by simpa using hα)



theorem norm_nonresonant_mode_le (Q A B a q r d : ℕ) (h α t : ℝ)
    (hQ : 0 < Q) (hq : 0 < q) (hd : 0 < d) (hdQ : d ≤ Q) (hAB : A ≤ B)
    (haq : a < q) (hrd : r < d) (ha : a.Coprime q) (hr : r.Coprime d)
    (hne : a ≠ r ∨ q ≠ d)
    (hqH : (q : ℝ) ≤ Real.sqrt h) (hH : 8 * (Q : ℝ) ≤ Real.sqrt h)
    (ht : |t - α| ≤ 1 / h)
    (hα : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt h)) :
    ‖sharpKernel A B (t - (r : ℝ) / d)‖ ≤ 2 * ((q : ℝ) * Q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdQR : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
  have hden : 1 / (2 * ((q : ℝ) * Q)) ≤ 1 / (2 * ((q : ℝ) * d)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  apply norm_sharpKernel_le A B hAB _ ((q : ℝ) * Q) (by positivity)
  exact hden.trans (perturbed_separation (a : ℤ) (r : ℤ) q d t _ hq hd
    (reduced_nonresonant a q r d hq hd haq hrd ha hr hne)
    (approximation_error q Q h α t hq hQ hqH hH ht (a : ℤ) (by simpa using hα)) hden)

end UniformRamanujanFourier
end BundlePart16

section BundlePart17
open Finset MeasureTheory Set
open scoped BigOperators

namespace Conjectures.Goldbach.SharpPrincipalBand
noncomputable section

noncomputable def Ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Ex_int (m : ℤ) : Ex (m : ℝ) = 1 := by
  unfold Ex
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, h2, Complex.exp_int_mul_two_pi_mul_I]

lemma Ex_conj (x : ℝ) : (starRingEnd ℂ) (Ex x) = Ex (-x) := by
  unfold Ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  unfold Ex
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_Ex : Continuous Ex := by
  unfold Ex
  fun_prop

lemma orth (m : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), Ex ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrewrite : (∫ t in a..(a + 1), Ex ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold Ex
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmr : (m : ℝ) ≠ 0 := by
      intro hzero
      exact hm (by exact_mod_cast hzero)
    have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_eq_zero] using h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hval : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have h := Ex_int m
      unfold Ex at h
      exact h
    have hexp : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) := by
      have hcast : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, mul_add, Complex.exp_add, mul_one, hval, mul_one]
    rw [hexp, sub_self, zero_div]
    simp [hm]

lemma parseval (s : Finset ℤ) (z : ℤ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ k ∈ s, z k * Ex ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, ‖z k‖ ^ 2 := by
  classical
  set S : ℝ → ℂ := fun t => ∑ k ∈ s, z k * Ex ((k : ℝ) * t) with hSdef
  set W : ℝ → ℂ := fun t => ∑ k ∈ s, ∑ j ∈ s,
    ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) with hWdef
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = W t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [hSdef, hWdef]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Ex_conj]
    have hmul : Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t) = Ex (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← Ex_add]
      congr 1
      ring
    calc
      ((starRingEnd ℂ) (z k) * Ex (-((k : ℝ) * t))) * (z j * Ex ((j : ℝ) * t)) =
          ((starRingEnd ℂ) (z k) * z j) * (Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t)) := by ring
      _ = ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) := by rw [hmul]
  have hint_single : ∀ (c : ℂ) (b : ℝ),
      IntervalIntegrable (fun t : ℝ => c * Ex (b * t)) volume a (a + 1) := by
    intro c b
    exact (continuous_const.mul (continuous_Ex.comp (by fun_prop))).intervalIntegrable _ _
  have hint_W : IntervalIntegrable W volume a (a + 1) := by
    simp only [hWdef]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (continuous_Ex.comp (by fun_prop))))).intervalIntegrable _ _
  have hmain : (∫ t in a..(a + 1), W t) = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hWdef]
    have houter (k : ℤ) (hk : k ∈ s) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) volume a (a + 1) := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (continuous_Ex.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ s, (∫ t in a..(a + 1), ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) = ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      have hii : ∀ j ∈ s, IntervalIntegrable
          (fun t : ℝ => ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t))
          volume a (a + 1) := fun j hj => hint_single _ _
      rw [intervalIntegral.integral_finsetSum hii]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      have ho : (∫ t in a..(a + 1), Ex (((j : ℝ) - (k : ℝ)) * t))
          = (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
        rw [hm]
        exact orth _ a
      rw [ho]
    calc
      (∑ k ∈ s, ∫ t in a..(a + 1), ∑ j ∈ s,
          ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) =
          ∑ k ∈ s, ∑ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ∑ k ∈ s, (starRingEnd ℂ) (z k) * z k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hdiag : ∀ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) =
            (if j = k then (starRingEnd ℂ) (z k) * z j else 0) := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            simp
          · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
              intro hz
              exact hjk (by omega)
            simp [hne, hjk]
        rw [Finset.sum_congr rfl hdiag,
          Finset.sum_eq_single k (fun b hb hbk => by simp [hbk]) (fun hk' => absurd hk hk')]
        simp
      _ = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro k hk
        have hz : (starRingEnd ℂ) (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
          have h := Complex.normSq_eq_conj_mul_self (z := z k)
          rw [Complex.normSq_eq_norm_sq] at h
          exact h.symm
        rw [hz]
        push_cast
        ring
  have hre : (∫ t in a..(a + 1), (W t).re) = (∫ t in a..(a + 1), W t).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show a ≤ a + 1 by linarith, ite_true, one_smul]
    exact integral_re hint_W.def'
  calc
    (∫ t in a..(a + 1), ‖S t‖ ^ 2) = ∫ t in a..(a + 1), (W t).re := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (∫ t in a..(a + 1), W t).re := hre
    _ = ∑ k ∈ s, ‖z k‖ ^ 2 := by rw [hmain]; exact Complex.ofReal_re _



def sharpSum (s : Finset ℤ) (beta : ℝ) : ℂ :=
  ∑ k ∈ s, Complex.exp (((beta*(k:ℝ):ℝ):ℂ)*Complex.I)

lemma continuous_sharpSum (s : Finset ℤ) : Continuous (sharpSum s) := by
  unfold sharpSum
  fun_prop

lemma sharpSum_normalized (s : Finset ℤ) (t : ℝ) :
    sharpSum s (2*Real.pi*t) = ∑ k ∈ s, (1:ℂ)*Ex ((k:ℝ)*t) := by
  unfold sharpSum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [one_mul, Ex]
  congr 1
  push_cast
  ring


theorem sharpSum_full_period (s : Finset ℤ) :
    (∫ beta in -Real.pi..Real.pi, ‖sharpSum s beta‖^2) =
      2*Real.pi*(s.card:ℝ) := by
  have hp : (∫ t in (-1/2:ℝ)..(1/2:ℝ), ‖sharpSum s (2*Real.pi*t)‖^2) =
      (s.card:ℝ) := by
    simpa only [sharpSum_normalized, show (-1/2:ℝ)+1=1/2 by norm_num,
      norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      parseval s (fun _ => (1:ℂ)) (-1/2)
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := (-1/2:ℝ)) (b := (1/2:ℝ))
    (fun beta : ℝ => ‖sharpSum s beta‖^2) (2*Real.pi)
  have hleft : 2*Real.pi*(-1/2:ℝ) = -Real.pi := by ring
  have hright : 2*Real.pi*(1/2:ℝ) = Real.pi := by ring
  rw [hleft, hright, smul_eq_mul, hp] at hscale
  exact hscale.symm


theorem sharpSum_band_energy_le (s : Finset ℤ) (R : ℝ)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) :
    (∫ beta in Set.Icc (-R) R, ‖sharpSum s beta‖^2) ≤
      2*Real.pi*(s.card:ℝ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  calc
    _ ≤ ∫ beta in -Real.pi..Real.pi, ‖sharpSum s beta‖^2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) hRpi
        (Filter.Eventually.of_forall (fun beta => sq_nonneg ‖sharpSum s beta‖))
        (((continuous_sharpSum s).norm.pow 2).intervalIntegrable _ _)
    _ = _ := sharpSum_full_period s


def sharpBlock (A B : ℤ) (beta : ℝ) : ℂ := sharpSum (Finset.Ioc A B) beta

theorem sharpBlock_band_energy_le (A B : ℤ) (hAB : A ≤ B) (R : ℝ)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) :
    (∫ beta in Set.Icc (-R) R, ‖sharpBlock A B beta‖^2) ≤
      2*Real.pi*((B:ℝ)-(A:ℝ)) := by
  have hc : ((Finset.Ioc A B).card:ℝ) = (B:ℝ)-(A:ℝ) := by
    exact_mod_cast Int.card_Ioc_of_le A B hAB
  simpa only [sharpBlock, hc] using sharpSum_band_energy_le (Finset.Ioc A B) R hR0 hRpi


def sharpNatBlock (A B : ℕ) (beta : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc A B, Complex.exp (((beta*(k:ℝ):ℝ):ℂ)*Complex.I)

lemma sharpNatBlock_eq (A B : ℕ) (beta : ℝ) :
    sharpNatBlock A B beta =
      sharpSum ((Finset.Ioc A B).image (fun k : ℕ => (k:ℤ))) beta := by
  unfold sharpNatBlock sharpSum
  rw [Finset.sum_image]
  · simp only [Int.cast_natCast]
  · intro a ha b hb hab
    change (a:ℤ) = (b:ℤ) at hab
    exact_mod_cast hab

theorem sharpNatBlock_band_energy_le (A B : ℕ) (R : ℝ)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) :
    (∫ beta in Set.Icc (-R) R, ‖sharpNatBlock A B beta‖^2) ≤
      2*Real.pi*((B-A:ℕ):ℝ) := by
  have hi : Function.Injective (fun k : ℕ => (k:ℤ)) := by
    intro a b hab
    change (a:ℤ) = (b:ℤ) at hab
    exact_mod_cast hab
  simpa only [sharpNatBlock_eq, Finset.card_image_of_injective _ hi, Nat.card_Ioc] using
    sharpSum_band_energy_le ((Finset.Ioc A B).image (fun k : ℕ => (k:ℤ))) R hR0 hRpi

theorem modulus_le_256_totient_sq (q : ℕ) (hq : 0 < q) :
    (q:ℝ) ≤ 256*(q.totient:ℝ)^2 := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : (q:ℝ)/(q.totient:ℝ) ≤ 16*Real.sqrt q := by
    have hi := DeepThreeQuarters.totient_ratio_le_rpow
      (ε := (1/2:ℝ)) (by norm_num) q hq
    norm_num at hi
    simpa only [Real.sqrt_eq_rpow] using hi
  have hm := (div_le_iff₀ hphi).mp hr
  have hs : Real.sqrt q ≤ 16*(q.totient:ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hqr)).mp
    nlinarith only [hm, Real.sq_sqrt hqr.le]
  have hs2 := (sq_le_sq₀ (Real.sqrt_nonneg (q:ℝ))
    (by positivity : (0:ℝ) ≤ 16*(q.totient:ℝ))).2 hs
  nlinarith only [hs2, Real.sq_sqrt hqr.le]


def principalCoeff (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)

theorem principalCoeff_norm_sq_le (q : ℕ) (hq : 0 < q) :
    ‖principalCoeff q‖^2 ≤ 256/(q:ℝ) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu : ‖(ArithmeticFunction.moebius q:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hmu2 : ‖(ArithmeticFunction.moebius q:ℂ)‖^2 ≤ 1 := by
    nlinarith only [hmu, norm_nonneg (ArithmeticFunction.moebius q:ℂ)]
  unfold principalCoeff
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hphi) hqr).2
  have hm := mul_le_mul_of_nonneg_right hmu2 hqr.le
  have ht := modulus_le_256_totient_sq q hq
  nlinarith only [hm, ht]

theorem principalCoeff_norm_sq_le_cutoff (q Q : ℕ)
    (hQ : 1 ≤ Q) (hQq : Q < q) :
    ‖principalCoeff q‖^2 ≤ 256/(Q:ℝ) := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq : 0 < q := by omega
  have hQqr : (Q:ℝ) ≤ q := by exact_mod_cast hQq.le
  exact (principalCoeff_norm_sq_le q hq).trans
    (div_le_div_of_nonneg_left (by norm_num) hQr hQqr)



theorem high_denominator_sharpNatBlock_band_energy_le
    (A B q Q : ℕ) (R : ℝ) (hQ : 1 ≤ Q) (hQq : Q < q)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) :
    (∫ beta in Set.Icc (-R) R,
      ‖principalCoeff q * sharpNatBlock A B beta‖^2) ≤
      512*Real.pi*(B:ℝ)/(Q:ℝ) := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hband := sharpNatBlock_band_energy_le A B R hR0 hRpi
  have hcoeff := principalCoeff_norm_sq_le_cutoff q Q hQ hQq
  have hlen : ((B-A:ℕ):ℝ) ≤ (B:ℝ) := by exact_mod_cast Nat.sub_le B A
  calc
    _ = ‖principalCoeff q‖^2 *
        (∫ beta in Set.Icc (-R) R, ‖sharpNatBlock A B beta‖^2) := by
      simp_rw [norm_mul, mul_pow]
      rw [integral_const_mul]
    _ ≤ ‖principalCoeff q‖^2 * (2*Real.pi*((B-A:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hband (sq_nonneg _)
    _ ≤ (256/(Q:ℝ))*(2*Real.pi*(B:ℝ)) := by
      apply mul_le_mul hcoeff
        (mul_le_mul_of_nonneg_left hlen (by positivity)) <;> positivity
    _ = _ := by ring

end
end Conjectures.Goldbach.SharpPrincipalBand
end BundlePart17

section BundlePart18
open ReservoirPrimeMain

namespace ReservoirLogHeightBounds


theorem logHeight_mono_modulus {q h : ℕ} (hq : 1 ≤ q) (hqh : q ≤ h) (t : ℝ) :
    Goldbach.logHeight q t ≤ Goldbach.logHeight h t := by
  unfold Goldbach.logHeight
  apply Real.log_le_log (by positivity)
  gcongr


theorem log_bounds (N h Y : ℕ) (hh : 1024 ≤ h) (hhY : h ≤ Y) (hYN : Y ≤ N) :
    1 ≤ Real.log (N : ℝ) ∧
    0 ≤ Real.log (h : ℝ) ∧ Real.log (h : ℝ) ≤ Real.log (N : ℝ) ∧
    0 ≤ Real.log (2 * (Y : ℝ)) ∧
      Real.log (2 * (Y : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
    1 ≤ Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3) ∧
      Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3) ≤ 20 * Real.log (N : ℝ) := by
  have hhN : h ≤ N := hhY.trans hYN
  have hhr : (1024 : ℝ) ≤ h := by exact_mod_cast hh
  have hYr : (1024 : ℝ) ≤ Y := by exact_mod_cast hh.trans hhY
  have hNr : (1024 : ℝ) ≤ N := by exact_mod_cast hh.trans hhN
  have hh0 : (0 : ℝ) < h := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hYle : (Y : ℝ) ≤ N := by exact_mod_cast hYN
  have hhle : (h : ℝ) ≤ N := by exact_mod_cast hhN
  have hlogtwo : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hlogh : 1 ≤ Real.log (h : ℝ) := by
    have hm : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (h : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num; linarith)
    rw [Real.log_pow] at hm
    have ht := Real.log_two_gt_d9
    norm_num at hm
    linarith
  have hloghN : Real.log (h : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hh0 hhle
  have hlogY : Real.log (Y : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hY0 hYle
  have hlog2Y : Real.log (2 * (Y : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith
  have harg0 : 0 ≤ (2 * (Y : ℝ)) ^ 8 + 3 := by positivity
  have hinner : (2 * (Y : ℝ)) ^ 8 + 5 ≤ (2 * (Y : ℝ)) ^ 9 := by
    have hb : (2 : ℝ) ≤ 2 * Y := by linarith
    have hp : (2 : ℝ) ^ 8 ≤ (2 * (Y : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) hb 8
    have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ (2 * (Y : ℝ)) ^ 8 by positivity)
    rw [pow_succ]
    norm_num at hp
    nlinarith only [hp, hm]
  have hheightlo : Real.log (h : ℝ) ≤ Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3) := by
    unfold Goldbach.logHeight
    apply Real.log_le_log hh0
    rw [abs_of_nonneg harg0]
    nlinarith [show 0 ≤ (2 * (Y : ℝ)) ^ 8 by positivity]
  have hheighthi : Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3) ≤ 20 * Real.log (N : ℝ) := by
    unfold Goldbach.logHeight
    rw [abs_of_nonneg harg0, Real.log_mul (by positivity : 2 * (h : ℝ) ≠ 0) (by positivity)]
    have hi : Real.log (2 + ((2 * (Y : ℝ)) ^ 8 + 3)) ≤ 9 * Real.log (2 * (Y : ℝ)) := by
      calc
        _ ≤ Real.log ((2 * (Y : ℝ)) ^ 9) := Real.log_le_log (by positivity) (by linarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    rw [Real.log_mul (by norm_num) hh0.ne']
    linarith
  exact ⟨hlogh.trans hloghN, by linarith, hloghN,
    Real.log_nonneg (by linarith), hlog2Y, hlogh.trans hheightlo, hheighthi⟩


noncomputable def rawResidualBound (C : ℝ) (Q Y h : ℕ) : ℝ :=
  3 * (C * (1 + 4 * Real.pi) * ((Y : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h) *
      (Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3)) ^ 6 +
    (24 * Real.pi / (Real.log 2) ^ 2) * (Real.log (h : ℝ)) ^ 2 *
      (Real.log (2 * (Y : ℝ))) ^ 2 / Real.sqrt h +
    24 * Real.pi ^ 3 / Real.sqrt h + 8 * (Q : ℝ) ^ 6 + 1024 * Real.pi * (Y : ℝ) / Q)


theorem rawResidualBound_le (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ N h Y Q : ℕ, 1024 ≤ h → h ≤ Y → Y ≤ N →
      rawResidualBound C Q Y h ≤
        K * (((Y : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
          (Y : ℝ) / Q + (Q : ℝ) ^ 6 + 1 / (h : ℝ)) * Real.log (N : ℝ) ^ 8) := by
  let a : ℝ := C * (1 + 4 * Real.pi) * 20 ^ 6
  let b : ℝ := 96 * Real.pi / (Real.log 2) ^ 2
  let c : ℝ := 24 * Real.pi ^ 3
  let d : ℝ := 1024 * Real.pi
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨3 * (a + b + c + 8 + d), by positivity, ?_⟩
  intro N h Y Q hh hhY hYN
  obtain ⟨hlogN, hlogh0, hlogh, hlogY0, hlogY, hL1, hL⟩ := log_bounds N h Y hh hhY hYN
  let A : ℝ := (Y : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h
  let B : ℝ := A + (Y : ℝ) / Q + (Q : ℝ) ^ 6 + 1 / (h : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdivY : 0 ≤ (Y : ℝ) / Q := by positivity
  have hQpow : 0 ≤ (Q : ℝ) ^ 6 := by positivity
  have hdivh : 0 ≤ 1 / (h : ℝ) := by positivity
  have hAB : A ≤ B := by dsimp [B]; linarith
  have hQB : (Q : ℝ) ^ 6 ≤ B := by dsimp [B]; linarith
  have hYQB : (Y : ℝ) / Q ≤ B := by dsimp [B]; linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hpow68 : Real.log (N : ℝ) ^ 6 ≤ Real.log (N : ℝ) ^ 8 :=
    pow_le_pow_right₀ hlogN (by norm_num)
  have hpow48 : Real.log (N : ℝ) ^ 4 ≤ Real.log (N : ℝ) ^ 8 :=
    pow_le_pow_right₀ hlogN (by norm_num)
  have hp8 : 1 ≤ Real.log (N : ℝ) ^ 8 := one_le_pow₀ hlogN
  have hLp : (Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3)) ^ 6 ≤
      20 ^ 6 * Real.log (N : ℝ) ^ 8 := by
    calc
      _ ≤ (20 * Real.log (N : ℝ)) ^ 6 := pow_le_pow_left₀ (by linarith) hL 6
      _ = 20 ^ 6 * Real.log (N : ℝ) ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow68 (by positivity)
  have hlogs : Real.log (h : ℝ) ^ 2 * Real.log (2 * (Y : ℝ)) ^ 2 ≤
      4 * Real.log (N : ℝ) ^ 8 := by
    calc
      _ ≤ Real.log (N : ℝ) ^ 2 * (2 * Real.log (N : ℝ)) ^ 2 := by gcongr
      _ = 4 * Real.log (N : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow48 (by norm_num)
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hYpow : 1 ≤ (Y : ℝ) ^ (101 / 100 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hinv : 1 / Real.sqrt (h : ℝ) ≤ A := by
    dsimp [A]
    exact div_le_div_of_nonneg_right hYpow (Real.sqrt_nonneg _)
  have hmain : C * (1 + 4 * Real.pi) * A *
      (Goldbach.logHeight h ((2 * (Y : ℝ)) ^ 8 + 3)) ^ 6 ≤
      a * B * Real.log (N : ℝ) ^ 8 := by
    calc
      _ ≤ C * (1 + 4 * Real.pi) * B * (20 ^ 6 * Real.log (N : ℝ) ^ 8) := by gcongr
      _ = _ := by dsimp [a]; ring
  have hcorr : (24 * Real.pi / (Real.log 2) ^ 2) * Real.log (h : ℝ) ^ 2 *
      Real.log (2 * (Y : ℝ)) ^ 2 / Real.sqrt h ≤ b * B * Real.log (N : ℝ) ^ 8 := by
    calc
      _ = (24 * Real.pi / (Real.log 2) ^ 2) *
          (Real.log (h : ℝ) ^ 2 * Real.log (2 * (Y : ℝ)) ^ 2) * (1 / Real.sqrt h) := by ring
      _ ≤ (24 * Real.pi / (Real.log 2) ^ 2) * (4 * Real.log (N : ℝ) ^ 8) * B := by
        gcongr
        exact hinv.trans hAB
      _ = _ := by dsimp [b]; ring
  have hconstant : 24 * Real.pi ^ 3 / Real.sqrt h ≤ c * B * Real.log (N : ℝ) ^ 8 := by
    calc
      _ = c * (1 / Real.sqrt h) * 1 := by dsimp [c]; ring
      _ ≤ c * B * Real.log (N : ℝ) ^ 8 := by gcongr; exact hinv.trans hAB
  have hcut : 8 * (Q : ℝ) ^ 6 ≤ 8 * B * Real.log (N : ℝ) ^ 8 := by
    calc
      _ = 8 * (Q : ℝ) ^ 6 * 1 := by ring
      _ ≤ _ := by gcongr
  have htail : 1024 * Real.pi * (Y : ℝ) / Q ≤ d * B * Real.log (N : ℝ) ^ 8 := by
    calc
      _ = d * ((Y : ℝ) / Q) * 1 := by dsimp [d]; ring
      _ ≤ _ := by gcongr
  change 3 * (_ + _ + _ + _ + _) ≤ 3 * (a + b + c + 8 + d) * (B * _)
  nlinarith only [hmain, hcorr, hconstant, hcut, htail]


theorem eventually_scaled_inputs :
    ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → (h : ℝ) ^ 2 ≤ N →
      (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      1024 ≤ h ∧ h ≤ reservoirScale N ∧ reservoirScale N ≤ N := by
  obtain ⟨M, hM⟩ := eventually_reservoirScale_geometry
  have hg : ∀ᶠ N : ℕ in Filter.atTop, (1024 : ℝ) ≤ (N : ℝ) ^ (7 / 120 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 120)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1024
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hg
  refine ⟨max M K, ?_⟩
  intro N h hN hh2 hlow
  have hhsqrt : (h : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (Nat.cast_nonneg h) (Nat.cast_nonneg N)).mpr hh2
  obtain ⟨hY, hhY, hgeom, hleft, hlength⟩ :=
    hM N ((le_max_left M K).trans hN) h hhsqrt
  refine ⟨?_, hhY, by omega⟩
  exact_mod_cast (hK N ((le_max_right M K).trans hN)).trans hlow


theorem eventually_scaled_rawResidualBound_le (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N h Q : ℕ,
      N₀ ≤ N → (h : ℝ) ^ 2 ≤ N → (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      rawResidualBound C Q (reservoirScale N) h ≤
        K * (((reservoirScale N : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
          (reservoirScale N : ℝ) / Q + (Q : ℝ) ^ 6 + 1 / (h : ℝ)) *
          Real.log (N : ℝ) ^ 8) := by
  obtain ⟨K, hK, hb⟩ := rawResidualBound_le C hC
  obtain ⟨N₀, hN₀⟩ := eventually_scaled_inputs
  refine ⟨K, hK, N₀, ?_⟩
  intro N h Q hN hh2 hlow
  obtain ⟨hh, hhY, hYN⟩ := hN₀ N h hN hh2 hlow
  exact hb N h (reservoirScale N) Q hh hhY hYN

end ReservoirLogHeightBounds
end BundlePart18

section BundlePart19
open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace UniformResidualEnergy

open Conjectures.Goldbach.LocalizedConvolutionEnergy
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc
open ReservoirPrimeMain

noncomputable def residual (Q Y : ℕ) : ℤ →₀ ℂ :=
  ReservoirWeightBounds.innerMangoldtFinsupp Y - ReservoirPrimeMain.innerFinsupp Q Y

lemma fourierPolynomial_supportedNat (s : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    fourierPolynomial (supportedNat s f) t =
      ∑ k ∈ s, f k * GoldbachMajorArc.phase ((k : ℝ) * t) := by
  classical
  unfold fourierPolynomial
  rw [Finset.sum_subset (supportedNat_support_subset s f)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k hk
    rw [natIntEmbedding_apply, supportedNat_nat, if_pos hk]
    congr 1
    unfold GoldbachMajorArc.phase
    push_cast
    congr 1
    push_cast
    ring
  · intro z hz hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

lemma fourierPolynomial_sub (b c : ℤ →₀ ℂ) (t : ℝ) :
    fourierPolynomial (b-c) t = fourierPolynomial b t - fourierPolynomial c t := by
  classical
  change (b-c).sum (fun k v => v * _) =
    b.sum (fun k v => v * _) - c.sum (fun k v => v * _)
  exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)

lemma residual_fourier (Q Y : ℕ) (t : ℝ) :
    fourierPolynomial (residual Q Y) t =
      GoldbachOuterSkirt.outerMangoldtBlock (Ioc Y (2*Y-1)) t -
        UniformRamanujanFourier.modelFourier Q Y (2*Y-1) t := by
  unfold residual
  rw [fourierPolynomial_sub]
  unfold ReservoirWeightBounds.innerMangoldtFinsupp innerFinsupp
  rw [fourierPolynomial_supportedNat, fourierPolynomial_supportedNat]
  rfl

lemma fourierPolynomial_add_int (b : ℤ →₀ ℂ) (t : ℝ) (n : ℤ) :
    fourierPolynomial b (t + (n : ℝ)) = fourierPolynomial b t := by
  classical
  simp only [fourierPolynomial_eq_sum_Ex_aux]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (k : ℝ) * (t + (n : ℝ)) = (k : ℝ) * t + ((k*n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, Ex_add, Ex_int, mul_one]

lemma window_mass_fract (b : ℤ →₀ ℂ) (h : ℕ) (α : ℝ) :
    (∫ t in (Int.fract α - 1/(h:ℝ))..(Int.fract α + 1/(h:ℝ)),
      ‖fourierPolynomial b t‖^2) =
    (∫ t in (α - 1/(h:ℝ))..(α + 1/(h:ℝ)), ‖fourierPolynomial b t‖^2) := by
  have hf : (fun t : ℝ => ‖fourierPolynomial b (t + (⌊α⌋ : ℤ))‖^2) =
      (fun t : ℝ => ‖fourierPolynomial b t‖^2) := by
    funext t
    rw [fourierPolynomial_add_int]
  have hi := intervalIntegral.integral_comp_add_right
    (a := Int.fract α - 1/(h:ℝ)) (b := Int.fract α + 1/(h:ℝ))
    (fun t : ℝ => ‖fourierPolynomial b t‖^2) (⌊α⌋ : ℤ)
  rw [hf] at hi
  convert hi using 1 <;> unfold Int.fract <;> congr 1 <;> ring

lemma rational_approximation (h : ℕ) (hh : 1024 ≤ h) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ a q : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
      (q : ℝ) ≤ Real.sqrt h ∧
      |α - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt h) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hs : 1 ≤ Real.sqrt (h:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (by omega : 1 ≤ h)
  let n : ℕ := ⌊Real.sqrt (h:ℝ)⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hs
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : |α-(r:ℝ)| < 1/(r.den:ℝ) :=
    hr.trans_lt (one_div_lt_one_div_of_lt hd0 (by nlinarith))
  rw [Rat.cast_def] at hsmall
  have he : α - (r.num:ℝ)/(r.den:ℝ) =
      (α*(r.den:ℝ) - (r.num:ℝ))/(r.den:ℝ) := by field_simp
  rw [he, abs_div, abs_of_pos hd0, div_lt_iff₀ hd0, one_div_mul_cancel hd0.ne'] at hsmall
  have hnum0 : 0 ≤ r.num := by
    have hnR' : (-1:ℝ) < r.num := by
      have := (abs_lt.mp hsmall).2
      nlinarith [mul_nonneg hα0 hd0.le]
    have hnZ : (-1:ℤ) < r.num := by exact_mod_cast hnR'
    omega
  have hnum1 : r.num ≤ (r.den:ℤ) := by
    have hnR' : (r.num:ℝ) < r.den + 1 := by
      have := (abs_lt.mp hsmall).1
      have := mul_le_mul_of_nonneg_right hα1 hd0.le
      nlinarith
    have hnZ : r.num < (r.den:ℤ) + 1 := by exact_mod_cast hnR'
    omega
  have hcast : (r.num.toNat:ℝ) = (r.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum0
  refine ⟨r.num.toNat, r.den, r.pos, ?_, ?_, ?_, ?_⟩
  · exact Int.toNat_le.mpr hnum1
  · have habs : r.num.natAbs = r.num.toNat := by
      exact_mod_cast (Int.natAbs_of_nonneg hnum0).trans (Int.toNat_of_nonneg hnum0).symm
    simpa only [habs] using r.reduced
  · exact (show (r.den:ℝ) ≤ n by exact_mod_cast hden).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  · rw [hcast, ← Rat.cast_def]
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hs' : Real.sqrt (h:ℝ) ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
    nlinarith

lemma norm_three_sq_le (x y z : ℂ) :
    ‖x-y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have hn : ‖x-y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hn2, sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖y‖-‖z‖),
    sq_nonneg (‖z‖-‖x‖)]

lemma sharpKernel_eq (A B : ℕ) (t : ℝ) :
    UniformRamanujanFourier.sharpKernel A B t =
      Conjectures.Goldbach.SharpPrincipalBand.sharpNatBlock A B (2*Real.pi*t) := by
  unfold UniformRamanujanFourier.sharpKernel
    Conjectures.Goldbach.SharpPrincipalBand.sharpNatBlock GoldbachMajorArc.phase
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  push_cast
  ring

lemma continuous_modelFourier (Q A B : ℕ) :
    Continuous (UniformRamanujanFourier.modelFourier Q A B) := by
  unfold UniformRamanujanFourier.modelFourier GoldbachMajorArc.phase
  fun_prop

lemma continuous_principal (A B q a : ℕ) :
    Continuous (fun t : ℝ => ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
      UniformRamanujanFourier.sharpKernel A B (t-(a:ℝ)/q)) := by
  unfold UniformRamanujanFourier.sharpKernel GoldbachMajorArc.phase
  fun_prop

lemma model_error_window_le (Q A B a q h : ℕ) (α : ℝ)
    (hh : 1024 ≤ h) (hQ : 0 < Q) (hq : 0 < q) (hAB : A ≤ B)
    (haq : a ≤ q) (ha : a.Coprime q)
    (hqH : (q:ℝ) ≤ Real.sqrt h) (hH : 8*(Q:ℝ) ≤ Real.sqrt h)
    (hα : |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt h)) :
    (∫ t in Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)),
      ‖UniformRamanujanFourier.modelFourier Q A B t -
        (if q ≤ Q then ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
          UniformRamanujanFourier.sharpKernel A B (t-(a:ℝ)/q) else 0)‖^2) ≤
      8*(Q:ℝ)^6 := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hab : α-1/(h:ℝ) ≤ α+1/(h:ℝ) := by
    have : 0 ≤ 1/(h:ℝ) := by positivity
    linarith
  have hc : Continuous (fun t : ℝ =>
      UniformRamanujanFourier.modelFourier Q A B t -
        (if q ≤ Q then ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
          UniformRamanujanFourier.sharpKernel A B (t-(a:ℝ)/q) else 0)) := by
    unfold UniformRamanujanFourier.modelFourier
      UniformRamanujanFourier.sharpKernel GoldbachMajorArc.phase
    split_ifs <;> fun_prop
  have hpoint : ∀ t ∈ Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)),
      ‖UniformRamanujanFourier.modelFourier Q A B t -
        (if q ≤ Q then ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
          UniformRamanujanFourier.sharpKernel A B (t-(a:ℝ)/q) else 0)‖^2 ≤
          (2*(q:ℝ)*Q^3)^2 := by
    intro t ht
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact UniformRamanujanFourier.uniform_ramanujan_fourier Q A B a q h α t
      hQ hq hAB haq ha hqH hH (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hα
  have hi := setIntegral_mono_on (hc.norm.pow 2).integrableOn_Icc
    (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ => (2*(q:ℝ)*Q^3)^2)
      (Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)))) measurableSet_Icc hpoint
  have hi' : (∫ t in (α-1/(h:ℝ))..(α+1/(h:ℝ)),
      ‖UniformRamanujanFourier.modelFourier Q A B t -
        (if q ≤ Q then ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
          UniformRamanujanFourier.sharpKernel A B (t-(a:ℝ)/q) else 0)‖^2) ≤
      (2/(h:ℝ))*(2*(q:ℝ)*Q^3)^2 := by
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [integral_Icc_eq_integral_Ioc] at hi
    refine hi.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine hi'.trans ?_
  have hq2 : (q:ℝ)^2 ≤ h := by
    have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ q) hqH 2
    simpa only [Real.sq_sqrt hh0.le] using this
  calc
    _ = (8*(q:ℝ)^2*Q^6)/(h:ℝ) := by ring
    _ ≤ 8*(Q:ℝ)^6 := (div_le_iff₀ hh0).mpr (by
      have := mul_le_mul_of_nonneg_right hq2 (by positivity : 0 ≤ 8*(Q:ℝ)^6)
      nlinarith only [this])

lemma principal_window_le (Q Y a q h : ℕ) (α : ℝ)
    (hh : 1024 ≤ h) (hQ : 1 ≤ Q) (hQq : Q < q)
    (hqH : (q:ℝ) ≤ Real.sqrt h)
    (hα : |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt h)) :
    (∫ t in Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)),
      ‖((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
        UniformRamanujanFourier.sharpKernel Y (2*Y-1) (t-(a:ℝ)/q)‖^2) ≤
      1024*Real.pi*(Y:ℝ)/(Q:ℝ) := by
  have hq : 0 < q := by omega
  let R : ℝ := 4*Real.pi/((q:ℝ)*Real.sqrt h)
  let g : ℝ → ℝ := fun β =>
    ‖Conjectures.Goldbach.SharpPrincipalBand.principalCoeff q *
      Conjectures.Goldbach.SharpPrincipalBand.sharpNatBlock Y (2*Y-1) β‖^2
  have hg : Continuous g := by
    unfold g Conjectures.Goldbach.SharpPrincipalBand.sharpNatBlock
    fun_prop
  obtain ⟨hR0, hR1, hcover⟩ := GoldbachOuterMellin.dirichlet_band_cover hq hh hqH hα
  have he := GoldbachOuterMellin.affine_subband_integral_le g hg
    (fun _ => sq_nonneg _) (2*Real.pi) ((a:ℝ)/q) R α (1/(h:ℝ))
    (by linarith [Real.pi_gt_three]) hR0 hcover
  have hb := Conjectures.Goldbach.SharpPrincipalBand.high_denominator_sharpNatBlock_band_energy_le
    Y (2*Y-1) q Q R hQ hQq hR0 (hR1.trans (by linarith [Real.pi_gt_three]))
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hY : ((2*Y-1:ℕ):ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast (Nat.sub_le (2*Y) 1)
  have hb' : 512*Real.pi*((2*Y-1:ℕ):ℝ)/(Q:ℝ) ≤
      1024*Real.pi*(Y:ℝ)/(Q:ℝ) := by
    apply div_le_div_of_nonneg_right _ hQR.le
    nlinarith only [mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 512*Real.pi)]
  simpa only [g, Conjectures.Goldbach.SharpPrincipalBand.principalCoeff,
    ← sharpKernel_eq] using he.trans (hb.trans hb')

lemma residual_window_le_of_actual (Q Y a q h : ℕ) (α M : ℝ)
    (hh : 1024 ≤ h) (hQ : 0 < Q) (hq : 0 < q) (hY : 2 ≤ Y)
    (haq : a ≤ q) (ha : a.Coprime q)
    (hqH : (q:ℝ) ≤ Real.sqrt h) (hH : 8*(Q:ℝ) ≤ Real.sqrt h)
    (hα : |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt h))
    (hactual : (∫ t in Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)),
      ‖GoldbachOuterSkirt.outerMangoldtBlock (Ioc Y (2*Y-1)) t -
        ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
          UniformRamanujanFourier.sharpKernel Y (2*Y-1) (t-(a:ℝ)/q)‖^2) ≤ M) :
    (∫ t in Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ)),
      ‖fourierPolynomial (residual Q Y) t‖^2) ≤
      3*(M + 8*(Q:ℝ)^6 + 1024*Real.pi*(Y:ℝ)/(Q:ℝ)) := by
  let f := GoldbachOuterSkirt.outerMangoldtBlock (Ioc Y (2*Y-1))
  let m := UniformRamanujanFourier.modelFourier Q Y (2*Y-1)
  let p := fun t => ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) *
    UniformRamanujanFourier.sharpKernel Y (2*Y-1) (t-(a:ℝ)/q)
  let u : ℝ → ℂ := if q ≤ Q then p else 0
  let S := Set.Icc (α-1/(h:ℝ)) (α+1/(h:ℝ))
  have cf : Continuous f := by
    unfold f GoldbachOuterSkirt.outerMangoldtBlock DeepThreeQuarters.geometricPhase
    fun_prop
  have cm : Continuous m := continuous_modelFourier Q Y (2*Y-1)
  have cp : Continuous p := continuous_principal Y (2*Y-1) q a
  have cu : Continuous u := by
    unfold u
    split_ifs <;> first | exact cp | exact continuous_const
  have hiA := ((cf.sub cp).norm.pow 2).integrableOn_Icc (μ := volume)
    (a := α-1/(h:ℝ)) (b := α+1/(h:ℝ))
  have hiB := ((cm.sub cu).norm.pow 2).integrableOn_Icc (μ := volume)
    (a := α-1/(h:ℝ)) (b := α+1/(h:ℝ))
  have hiP := ((cp.sub cu).norm.pow 2).integrableOn_Icc (μ := volume)
    (a := α-1/(h:ℝ)) (b := α+1/(h:ℝ))
  change IntegrableOn (fun t : ℝ => ‖f t-p t‖^2) S at hiA
  change IntegrableOn (fun t : ℝ => ‖m t-u t‖^2) S at hiB
  change IntegrableOn (fun t : ℝ => ‖p t-u t‖^2) S at hiP
  have hpoint (t : ℝ) : ‖fourierPolynomial (residual Q Y) t‖^2 ≤
      3*(‖f t-p t‖^2+‖m t-u t‖^2+‖p t-u t‖^2) := by
    rw [residual_fourier]
    convert norm_three_sq_le (f t-p t) (m t-u t) (p t-u t) using 1
    congr 1
    dsimp [f, m]
    ring
  have hi := setIntegral_mono_on
    ((continuous_fourierPolynomial (residual Q Y)).norm.pow 2).integrableOn_Icc
    (((hiA.add hiB).add hiP).const_mul 3) measurableSet_Icc
    (fun t _ => hpoint t)
  have hB : (∫ t in S, ‖m t-u t‖^2) ≤ 8*(Q:ℝ)^6 := by
    by_cases hqQ : q ≤ Q <;>
      simpa [S, m, u, p, hqQ] using
        model_error_window_le Q Y (2*Y-1) a q h α hh hQ hq
          (by omega) haq ha hqH hH hα
  have hP : (∫ t in S, ‖p t-u t‖^2) ≤ 1024*Real.pi*(Y:ℝ)/(Q:ℝ) := by
    by_cases hqQ : q ≤ Q
    · simp only [u, ite_eq_left hqQ, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
        integral_zero]
      positivity
    · simpa only [S, u, ite_eq_right hqQ, Pi.zero_apply, sub_zero, p] using
        principal_window_le Q Y a q h α hh hQ (by omega) hqH hα
  have hA : (∫ t in S, ‖f t-p t‖^2) ≤ M := hactual
  have he : (∫ t in S, 3*(‖f t-p t‖^2+‖m t-u t‖^2+‖p t-u t‖^2)) =
      3*((∫ t in S, ‖f t-p t‖^2)+(∫ t in S, ‖m t-u t‖^2)+
        (∫ t in S, ‖p t-u t‖^2)) := by
    rw [integral_const_mul]
    congr 1
    calc
      _ = (∫ t in S, ‖f t-p t‖^2+‖m t-u t‖^2) +
          (∫ t in S, ‖p t-u t‖^2) := by
        simpa only [Pi.add_apply] using integral_add (hiA.add hiB) hiP
      _ = _ := by
        congr 1
        simpa only [Pi.add_apply] using integral_add hiA hiB
  exact hi.trans (he.le.trans (by linarith only [hA, hB, hP]))

lemma actual_bound_uniform (C : ℝ) (hC : 0 ≤ C) (q Y h : ℕ)
    (hh : 1024 ≤ h) (hhY : h ≤ Y) (hq : 0 < q)
    (hqH : (q:ℝ) ≤ Real.sqrt h) :
    let R : ℝ := 4*Real.pi/((q:ℝ)*Real.sqrt h)
    C*(q:ℝ)*(Y:ℝ)^(1/100:ℝ)*(1+R*Y)*
        (Goldbach.logHeight q ((2*(Y:ℝ))^8+3))^6 +
      (6/(Real.log 2)^2)*R*(Real.log q)^2*(Real.log (2*(Y:ℝ)))^2 +
      6*Real.pi^2*R ≤
    C*(1+4*Real.pi)*(Y:ℝ)^(101/100:ℝ)/Real.sqrt h *
        (Goldbach.logHeight h ((2*(Y:ℝ))^8+3))^6 +
      (24*Real.pi/(Real.log 2)^2)*(Real.log h)^2*
        (Real.log (2*(Y:ℝ)))^2/Real.sqrt h + 24*Real.pi^3/Real.sqrt h := by
  dsimp only
  letI : NeZero q := ⟨by omega⟩
  have hh0 : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hYh : (h:ℝ) ≤ Y := by exact_mod_cast hhY
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr hh0
  have hs2 := Real.sq_sqrt hh0.le
  have hs1 : 1 ≤ Real.sqrt (h:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (by omega : 1 ≤ h)
  have hqh : (q:ℝ) ≤ h := by nlinarith
  have hlog : Goldbach.logHeight q ((2*(Y:ℝ))^8+3) ≤
      Goldbach.logHeight h ((2*(Y:ℝ))^8+3) := by
    unfold Goldbach.logHeight
    apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqh (by norm_num))
      (by positivity)
  have hLq0 : 0 ≤ Goldbach.logHeight q ((2*(Y:ℝ))^8+3) :=
    zero_le_one.trans (Goldbach.logHeight_ge_one q _)
  have hlog6 := pow_le_pow_left₀ hLq0 hlog 6
  have hqY : (q:ℝ) ≤ (Y:ℝ)/Real.sqrt h := by
    apply (le_div_iff₀ hs0).mpr
    have := mul_le_mul_of_nonneg_right hqH hs0.le
    nlinarith
  have hscale : (q:ℝ)*(Y:ℝ)^(1/100:ℝ)*
      (1+(4*Real.pi/((q:ℝ)*Real.sqrt h))*Y) ≤
      (1+4*Real.pi)*(Y:ℝ)^(101/100:ℝ)/Real.sqrt h := by
    have hp : (Y:ℝ)^(101/100:ℝ) = (Y:ℝ)^(1/100:ℝ)*(Y:ℝ) := by
      rw [show (101/100:ℝ) = 1/100+1 by norm_num,
        Real.rpow_add hY0, Real.rpow_one]
    have he : (q:ℝ)*(Y:ℝ)^(1/100:ℝ)*
        (1+(4*Real.pi/((q:ℝ)*Real.sqrt h))*Y) =
        (Y:ℝ)^(1/100:ℝ)*((q:ℝ)+4*Real.pi*Y/Real.sqrt h) := by
      field_simp
      <;> ring
    rw [he, hp]
    calc
      _ ≤ (Y:ℝ)^(1/100:ℝ)*((Y:ℝ)/Real.sqrt h+4*Real.pi*Y/Real.sqrt h) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqY]) (Real.rpow_nonneg hY0.le _)
      _ = _ := by ring
  have hfirst : C*(q:ℝ)*(Y:ℝ)^(1/100:ℝ)*
      (1+(4*Real.pi/((q:ℝ)*Real.sqrt h))*Y)*
      (Goldbach.logHeight q ((2*(Y:ℝ))^8+3))^6 ≤
      C*(1+4*Real.pi)*(Y:ℝ)^(101/100:ℝ)/Real.sqrt h *
        (Goldbach.logHeight h ((2*(Y:ℝ))^8+3))^6 := by
    calc
      _ = C*((q:ℝ)*(Y:ℝ)^(1/100:ℝ)*
          (1+(4*Real.pi/((q:ℝ)*Real.sqrt h))*Y))*
          (Goldbach.logHeight q ((2*(Y:ℝ))^8+3))^6 := by ring
      _ ≤ C*((1+4*Real.pi)*(Y:ℝ)^(101/100:ℝ)/Real.sqrt h)*
          (Goldbach.logHeight h ((2*(Y:ℝ))^8+3))^6 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hscale hC) hlog6 <;> positivity
      _ = _ := by ring
  have hR : 4*Real.pi/((q:ℝ)*Real.sqrt h) ≤ 4*Real.pi/Real.sqrt h := by
    apply div_le_div_of_nonneg_left (by positivity) hs0
    nlinarith
  have hlq0 : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg hq1
  have hlqh : Real.log (q:ℝ) ≤ Real.log (h:ℝ) := Real.log_le_log hq0 hqh
  have hlog2 := pow_le_pow_left₀ hlq0 hlqh 2
  have hsecond : (6/(Real.log 2)^2)*(4*Real.pi/((q:ℝ)*Real.sqrt h))*
      (Real.log q)^2*(Real.log (2*(Y:ℝ)))^2 ≤
      (24*Real.pi/(Real.log 2)^2)*(Real.log h)^2*
        (Real.log (2*(Y:ℝ)))^2/Real.sqrt h := by
    calc
      _ ≤ (6/(Real.log 2)^2)*(4*Real.pi/Real.sqrt h)*
          (Real.log h)^2*(Real.log (2*(Y:ℝ)))^2 := by
        gcongr
      _ = _ := by ring
  have hthird : 6*Real.pi^2*(4*Real.pi/((q:ℝ)*Real.sqrt h)) ≤
      24*Real.pi^3/Real.sqrt h := by
    have hb := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 6*Real.pi^2)
    convert hb using 1 <;> ring
  linarith only [hfirst, hsecond, hthird]

lemma sharpKernel_twisted (A B : ℕ) (t : ℝ) :
    (∑ k ∈ Ioc A B, GoldbachTwistedMellin.phase (2*Real.pi*t) k) =
      UniformRamanujanFourier.sharpKernel A B t := by
  unfold GoldbachTwistedMellin.phase UniformRamanujanFourier.sharpKernel
    GoldbachMajorArc.phase
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  push_cast
  ring



theorem uniform_residual_theta_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q Y h : ℕ,
      1024 ≤ h → h ≤ Y → 0 < Q → 8*(Q:ℝ) ≤ Real.sqrt h →
      theta h (residual Q Y) ≤
        3*(C*(1+4*Real.pi)*(Y:ℝ)^(101/100:ℝ)/Real.sqrt h *
          (Goldbach.logHeight h ((2*(Y:ℝ))^8+3))^6 +
          (24*Real.pi/(Real.log 2)^2)*(Real.log h)^2*
            (Real.log (2*(Y:ℝ)))^2/Real.sqrt h +
          24*Real.pi^3/Real.sqrt h + 8*(Q:ℝ)^6 +
          1024*Real.pi*(Y:ℝ)/(Q:ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := GoldbachOuterMellin.actual_shifted_band_energy_grh hGRH
  refine ⟨C, hC, ?_⟩
  intro Q Y h hh hhY hQ hH
  unfold theta
  apply csSup_le (Set.range_nonempty _)
  rintro v ⟨α, rfl⟩
  dsimp only
  rw [← window_mass_fract]
  obtain ⟨a, q, hq, haq, ha, hqH, hα⟩ :=
    rational_approximation h hh (Int.fract α) (Int.fract_nonneg _) (Int.fract_lt_one _).le
  letI : NeZero q := ⟨by omega⟩
  have hY : 2 ≤ Y := by omega
  have hactual := hbound q a ha Y Y (2*Y-1) h (Int.fract α)
    (by omega) le_rfl (by omega) (by omega) hh hqH hα
  dsimp only at hactual
  simp_rw [sharpKernel_twisted] at hactual
  have hactual' := hactual.trans (actual_bound_uniform C hC.le q Y h hh hhY hq hqH)
  have hb := residual_window_le_of_actual Q Y a q h (Int.fract α) _
    hh hQ hq hY haq ha hqH hH hα hactual'
  have hh0 : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hab : Int.fract α-1/(h:ℝ) ≤ Int.fract α+1/(h:ℝ) := by
    have : 0 ≤ 1/(h:ℝ) := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hb



theorem uniform_residual_theta_log_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q Y h : ℕ,
      1024 ≤ h → h ≤ Y → Y ≤ N → 0 < Q → 8*(Q:ℝ) ≤ Real.sqrt h →
      theta h (residual Q Y) ≤
        C*(((Y:ℝ)^(101/100:ℝ)/Real.sqrt h + (Y:ℝ)/Q + (Q:ℝ)^6 + 1/(h:ℝ))*
          (Real.log N)^8) := by
  obtain ⟨C, hC, hbound⟩ := uniform_residual_theta_grh hGRH
  obtain ⟨K, hK, habsorb⟩ := ReservoirLogHeightBounds.rawResidualBound_le C hC.le
  refine ⟨K, hK, ?_⟩
  intro N Q Y h hh hhY hYN hQ hH
  refine (hbound Q Y h hh hhY hQ hH).trans ?_
  convert habsorb N h Y Q hh hhY hYN using 1 <;>
    unfold ReservoirLogHeightBounds.rawResidualBound <;> ring

end UniformResidualEnergy
end BundlePart19

section BundlePart20
namespace CompletedResidualBound

open ReservoirPrimeMain ReservoirWeightBounds ReservoirParameterAbsorption
open Conjectures.Goldbach.LocalizedConvolutionEnergy



theorem eventually_residual_theta_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N h : ℕ,
      T ≤ N → (h : ℝ) ^ 2 ≤ N → (N : ℝ) ^ (7 / 120 : ℝ) ≤ h →
      theta h (innerMangoldtFinsupp (reservoirScale N) -
        innerFinsupp (cutoff h) (reservoirScale N)) ≤
      C * (((reservoirScale N : ℝ) ^ (101 / 100 : ℝ) / Real.sqrt h +
        (reservoirScale N : ℝ) / (cutoff h : ℝ) + (cutoff h : ℝ) ^ 6 +
        1 / (h : ℝ)) * Real.log (N : ℝ) ^ 8) := by
  obtain ⟨C, hC, hbound⟩ := UniformResidualEnergy.uniform_residual_theta_log_grh hGRH
  obtain ⟨T₁, hT₁⟩ := ReservoirLogHeightBounds.eventually_scaled_inputs
  obtain ⟨T₂, hT₂⟩ := eventually_cutoff_admissible
  refine ⟨C, hC, max T₁ T₂, ?_⟩
  intro N h hN hh2 hlow
  obtain ⟨hh, hhY, hYN⟩ := hT₁ N h ((le_max_left T₁ T₂).trans hN) hh2 hlow
  obtain ⟨hQ, hQsqrt, hcut, _⟩ := hT₂ N h ((le_max_right T₁ T₂).trans hN) hh2 hlow
  exact hbound N (cutoff h) (reservoirScale N) h hh hhY hYN hQ hQsqrt

end CompletedResidualBound
end BundlePart20

section BundlePart21
namespace CompletedGoldbach

theorem frozen_of_grh (hGRH : Goldbach.GRH) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  exact GoldbachFromResidual.frozen_bound_of_uniform_residual hGRH
    (CompletedResidualBound.eventually_residual_theta_grh hGRH)

end CompletedGoldbach
end BundlePart21

section BundlePart22
theorem Conjectures.Cuts.Task35e882d896d2e6c52ab0cd70 :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  exact CompletedGoldbach.frozen_of_grh LFunction_eq_zero_re
end BundlePart22
