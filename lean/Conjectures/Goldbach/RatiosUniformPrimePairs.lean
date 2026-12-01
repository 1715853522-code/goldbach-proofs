import Mathlib

/-
Ratios-conditional uniform prime pairs task: a consistency finding.

The zeta Ratios hypothesis, in the form written in the task statement, cannot hold. The
statement is therefore true for a trivial reason, and this file does NOT formalize the
argument of arXiv:2611.18825. It only records that the hypothesis needs to be repaired.

Reason. Take u = v = 0 and a = b = omega / 8 (real), and let Q be large.
* The integrand of the ratios integral is then identically 1 (the zeta values in the
  denominator do not vanish, by the GRH premise for the modulus 1), so the integral is Q.
* The first main term is Q * Z_1(x, x, x, x) with x = 1/2 + a, and Z_1(x, x, x, x) = 1.
* The second main term is Z * I(Q), where
  Z = Z_1(1/2 - a, 1/2 - a, 1/2 + a, 1/2 + a) has the factor 1 / (riemannZeta 1)^2.
  In the paper this factor is 0, because zeta has a pole at 1. In Mathlib the value
  riemannZeta 1 is a finite nonzero number, so Z is a nonzero constant.
* I(Q) is the integral over [0, Q] of |chi(1/2 + a + i y)|^2, where chi is the gamma factor.
  A lower bound for a ratio of Gamma values (proved below from the Euler limit formula)
  gives |chi(1/2 + a + i y)|^2 >= (1 + 6 (y/2)^2)^(-a), hence I(Q) >= Q^(1 - 3 a).
So the hypothesis would force |Z| * Q^(1 - 3 omega / 8) <= C * Q^(1 - omega / 2) for all
large Q, which is false.

A repaired statement should exclude u = 0 and v = 0, or drop the second main term there.
-/

open Complex ComplexConjugate Filter Topology

namespace RatiosZetaInconsistent

/-- Per-factor inequality behind the Gamma ratio bound. -/
theorem factor_ineq (x t J : ℝ) (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) (hJ : 0 ≤ J) :
    (((J + 2) ^ 2 + 6 * t ^ 2) / ((J + 1) ^ 2 + 6 * t ^ 2)) ^ (1 / 2 - 2 * x) *
      ((x + J) ^ 2 + t ^ 2) ≤ (1 / 2 - x + J) ^ 2 + t ^ 2 := by
  have hE : 0 < (J + 1) ^ 2 + 6 * t ^ 2 := by positivity
  have hd0 : 0 ≤ 1 / 2 - 2 * x := by linarith
  have hd1 : 1 / 2 - 2 * x ≤ 1 := by linarith
  have hq : ((J + 2) ^ 2 + 6 * t ^ 2) / ((J + 1) ^ 2 + 6 * t ^ 2) =
      1 + (2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2) := by
    field_simp
    ring
  have hu : 0 ≤ (2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2) := by positivity
  have hb := rpow_one_add_le_one_add_mul_self
    (s := (2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2)) (by linarith) hd0 hd1
  rw [hq]
  have ha : 0 ≤ (x + J) ^ 2 + t ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right hb ha).trans ?_
  have hx' : 0 ≤ 1 / 4 - x := by linarith
  have hkey : (2 * J + 3) * ((x + J) ^ 2 + t ^ 2) ≤
      (1 / 2 + 2 * J) * ((J + 1) ^ 2 + 6 * t ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hJ hJ) hx', mul_nonneg hJ hx',
      mul_nonneg (mul_nonneg hJ hx0.le) hx', mul_nonneg hx0.le hx',
      mul_nonneg hJ (sq_nonneg t), mul_nonneg hJ hJ, hJ]
  have hdiv : (2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2) * ((x + J) ^ 2 + t ^ 2) ≤
      1 / 2 + 2 * J := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    exact hkey
  have h1 := mul_le_mul_of_nonneg_left hdiv hd0
  have h2 : (1 + (1 / 2 - 2 * x) * ((2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2))) *
      ((x + J) ^ 2 + t ^ 2) = ((x + J) ^ 2 + t ^ 2) + (1 / 2 - 2 * x) *
        ((2 * J + 3) / ((J + 1) ^ 2 + 6 * t ^ 2) * ((x + J) ^ 2 + t ^ 2)) := by ring
  have h3 : (1 / 2 - x + J) ^ 2 + t ^ 2 = ((x + J) ^ 2 + t ^ 2) +
      (1 / 2 - 2 * x) * (1 / 2 + 2 * J) := by ring
  rw [h2, h3]
  linarith

theorem tele (t : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), ((((j : ℝ) + 2) ^ 2 + 6 * t ^ 2) / (((j : ℝ) + 1) ^ 2 + 6 * t ^ 2)) =
      (((n : ℝ) + 2) ^ 2 + 6 * t ^ 2) / (1 + 6 * t ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (0 : ℝ) < ((k : ℝ) + 2) ^ 2 + 6 * t ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + 6 * t ^ 2 := by positivity
    push_cast
    field_simp
    ring

theorem prod_ineq (x t : ℝ) (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) (n : ℕ) :
    ((n : ℝ) ^ 2 / (1 + 6 * t ^ 2)) ^ (1 / 2 - 2 * x) *
      ∏ j ∈ Finset.range (n + 1), ((x + (j : ℝ)) ^ 2 + t ^ 2) ≤
      ∏ j ∈ Finset.range (n + 1), ((1 / 2 - x + (j : ℝ)) ^ 2 + t ^ 2) := by
  have hd0 : 0 ≤ 1 / 2 - 2 * x := by linarith
  have h1 : ∏ j ∈ Finset.range (n + 1),
      ((((j : ℝ) + 2) ^ 2 + 6 * t ^ 2) / (((j : ℝ) + 1) ^ 2 + 6 * t ^ 2)) ^ (1 / 2 - 2 * x) *
        ((x + (j : ℝ)) ^ 2 + t ^ 2) ≤
      ∏ j ∈ Finset.range (n + 1), ((1 / 2 - x + (j : ℝ)) ^ 2 + t ^ 2) :=
    Finset.prod_le_prod₀ (fun j _ => by positivity)
      (fun j _ => factor_ineq x t j hx0 hx4 (Nat.cast_nonneg j))
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun j _ => by positivity), tele] at h1
  refine le_trans ?_ h1
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ hd0
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg t, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem gammaSeq_normSq (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ‖GammaSeq z n‖ ^ 2 = ((n : ℝ) ^ z.re) ^ 2 * ((Nat.factorial n : ℕ) : ℝ) ^ 2 /
      ∏ j ∈ Finset.range (n + 1), ((z.re + (j : ℝ)) ^ 2 + z.im ^ 2) := by
  unfold GammaSeq
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast,
    norm_prod, div_pow, mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  ring

theorem sq_rpow_swap (N d : ℝ) (hN : 0 < N) : (N ^ 2) ^ d = (N ^ d) ^ 2 := by
  calc (N ^ 2) ^ d = (N ^ (2 : ℝ)) ^ d := by rw [Real.rpow_two]
    _ = N ^ ((2 : ℝ) * d) := (Real.rpow_mul hN.le 2 d).symm
    _ = N ^ (d * 2) := by rw [mul_comm]
    _ = (N ^ d) ^ (2 : ℝ) := Real.rpow_mul hN.le d 2
    _ = (N ^ d) ^ 2 := Real.rpow_two _

/-- Lower bound for a ratio of Gamma values on two vertical lines symmetric about 1/4. -/
theorem gamma_ratio (z₁ z₂ : ℂ) (h0 : 0 < z₁.re) (h4 : z₁.re ≤ 1 / 4)
    (hre : z₂.re = 1 / 2 - z₁.re) (him : z₂.im ^ 2 = z₁.im ^ 2) :
    (1 + 6 * z₁.im ^ 2) ^ (-(1 / 2 - 2 * z₁.re)) * ‖Gamma z₂‖ ^ 2 ≤ ‖Gamma z₁‖ ^ 2 := by
  have hlim1 : Tendsto (fun n => ‖GammaSeq z₁ n‖ ^ 2) atTop (𝓝 (‖Gamma z₁‖ ^ 2)) :=
    ((GammaSeq_tendsto_Gamma z₁).norm).pow 2
  have hlim2 : Tendsto (fun n => (1 + 6 * z₁.im ^ 2) ^ (-(1 / 2 - 2 * z₁.re)) *
      ‖GammaSeq z₂ n‖ ^ 2) atTop
      (𝓝 ((1 + 6 * z₁.im ^ 2) ^ (-(1 / 2 - 2 * z₁.re)) * ‖Gamma z₂‖ ^ 2)) :=
    (((GammaSeq_tendsto_Gamma z₂).norm).pow 2).const_mul _
  refine le_of_tendsto_of_tendsto hlim2 hlim1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [gammaSeq_normSq z₁ n hn, gammaSeq_normSq z₂ n hn, hre, him]
  have hApos : 0 < ∏ j ∈ Finset.range (n + 1), ((z₁.re + (j : ℝ)) ^ 2 + z₁.im ^ 2) :=
    Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg
      (pow_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) 2) (sq_nonneg _)
  have hBpos : 0 < ∏ j ∈ Finset.range (n + 1), ((1 / 2 - z₁.re + (j : ℝ)) ^ 2 + z₁.im ^ 2) :=
    Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg
      (pow_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) 2) (sq_nonneg _)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : (0 : ℝ) < 1 + 6 * z₁.im ^ 2 := by positivity
  have hprod := prod_ineq z₁.re z₁.im h0 h4 n
  have hsplit : (n : ℝ) ^ (1 / 2 - z₁.re) =
      (n : ℝ) ^ z₁.re * (n : ℝ) ^ (1 / 2 - 2 * z₁.re) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hpow : ((n : ℝ) ^ 2 / (1 + 6 * z₁.im ^ 2)) ^ (1 / 2 - 2 * z₁.re) =
      ((n : ℝ) ^ (1 / 2 - 2 * z₁.re)) ^ 2 * (1 + 6 * z₁.im ^ 2) ^ (-(1 / 2 - 2 * z₁.re)) := by
    rw [Real.div_rpow (by positivity) hE.le, Real.rpow_neg hE.le, sq_rpow_swap _ _ hN,
      div_eq_mul_inv]
  rw [hpow] at hprod
  rw [← mul_div_assoc, div_le_div_iff₀ hBpos hApos, hsplit]
  have hnn : 0 ≤ ((n : ℝ) ^ z₁.re) ^ 2 * ((Nat.factorial n : ℕ) : ℝ) ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hprod hnn
  calc _ = ((n : ℝ) ^ z₁.re) ^ 2 * ((Nat.factorial n : ℕ) : ℝ) ^ 2 *
        (((n : ℝ) ^ (1 / 2 - 2 * z₁.re)) ^ 2 * (1 + 6 * z₁.im ^ 2) ^ (-(1 / 2 - 2 * z₁.re)) *
          ∏ j ∈ Finset.range (n + 1), ((z₁.re + (j : ℝ)) ^ 2 + z₁.im ^ 2)) := by ring
    _ ≤ _ := h5

/-- The gamma factor of the zeta functional equation, as written in the task statement. -/
noncomputable def chiZ (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)

theorem chiZ_conj (s : ℂ) : chiZ (conj s) = conj (chiZ s) := by
  unfold chiZ
  have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have c2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  have h2 : conj s - 1 / 2 = conj (s - 1 / 2) := by rw [map_sub, map_div₀, map_one, c2]
  have h3 : (1 - conj s) / 2 = conj ((1 - s) / 2) := by rw [map_div₀, map_sub, map_one, c2]
  have h4 : conj s / 2 = conj (s / 2) := by rw [map_div₀, c2]
  rw [h2, h3, h4, Complex.Gamma_conj, Complex.Gamma_conj, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal, ← map_mul, ← map_div₀]

theorem chiZ_lower (a₀ y : ℝ) (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1 / 16) :
    (1 + 6 * (y / 2) ^ 2) ^ (-a₀) ≤ ‖chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
  have hre : (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I).re = 1 / 2 + a₀ := by simp
  have him : (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hz1re : ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2).re = 1 / 4 - a₀ / 2 := by
    rw [Complex.div_ofNat_re, Complex.sub_re, hre, Complex.one_re]
    ring
  have hz1im : ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2).im = -(y / 2) := by
    rw [Complex.div_ofNat_im, Complex.sub_im, him, Complex.one_im]
    ring
  have hz2re : ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2).re = 1 / 4 + a₀ / 2 := by
    rw [Complex.div_ofNat_re, hre]
    ring
  have hz2im : ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2).im = y / 2 := by
    rw [Complex.div_ofNat_im, him]
  have hG := gamma_ratio ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2)
    ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2) (by rw [hz1re]; linarith)
    (by rw [hz1re]; linarith) (by rw [hz1re, hz2re]; ring) (by rw [hz1im, hz2im]; ring)
  rw [hz1re, hz1im] at hG
  have he : -(1 / 2 - 2 * (1 / 4 - a₀ / 2)) = -a₀ := by ring
  have hs : (-(y / 2)) ^ 2 = (y / 2) ^ 2 := by ring
  rw [he, hs] at hG
  have hsub : ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) - 1 / 2).re = a₀ := by simp
  have hΓ : Complex.Gamma ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hz2re]; linarith)
  have hΓ2 : 0 < ‖Complex.Gamma ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hΓ) 2
  have hpi : 1 ≤ (Real.pi ^ a₀) ^ 2 := by
    have h1 : 1 ≤ Real.pi ^ a₀ := Real.one_le_rpow (by linarith [Real.pi_gt_three]) ha0.le
    nlinarith
  have hnorm : ‖chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = (Real.pi ^ a₀) ^ 2 *
      ‖Complex.Gamma ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2)‖ ^ 2 /
      ‖Complex.Gamma ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2)‖ ^ 2 := by
    unfold chiZ
    rw [norm_div, norm_mul, div_pow, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      hsub]
  rw [hnorm, le_div_iff₀ hΓ2]
  nlinarith [sq_nonneg ‖Complex.Gamma ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2)‖]

theorem chiZ_line_continuous (a₀ : ℝ) (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1 / 16) :
    Continuous (fun y : ℝ => chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hline : Continuous (fun y : ℝ => (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
  have h1 : Continuous (fun y : ℝ => (Real.pi : ℂ) ^ ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) - 1 / 2)) :=
    (hline.sub continuous_const).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : Continuous (fun y : ℝ => Complex.Gamma ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hre : ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2).re = 1 / 4 - a₀ / 2 := by
      rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]
      simp
      ring
    have hne : ∀ m : ℕ, (1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2 ≠ -(m : ℂ) := by
      intro m h
      have h5 := congrArg Complex.re h
      rw [hre] at h5
      simp at h5
      have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h7 : Continuous (fun y : ℝ => (1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2) := by
      fun_prop
    exact ContinuousAt.comp (f := fun y : ℝ => (1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2)
      (Complex.differentiableAt_Gamma _ hne).continuousAt h7.continuousAt
  have h3 : Continuous (fun y : ℝ => (Complex.Gamma ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (hline.div_const 2)
  have h4 : Continuous (fun y : ℝ =>
      (Real.pi : ℂ) ^ ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) - 1 / 2) *
        Complex.Gamma ((1 - (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)) / 2) *
        (Complex.Gamma ((1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) / 2))⁻¹) := (h1.mul h2).mul h3
  refine h4.congr fun y => ?_
  unfold chiZ
  exact (div_eq_mul_inv _ _).symm

theorem integral_lower (a₀ Q : ℝ) (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1 / 16) (hQ : 3 ≤ Q) :
    Q * Q ^ (-(3 * a₀)) ≤ ‖intervalIntegral (fun y : ℝ =>
      chiZ (1 / 2 + (a₀ : ℂ) + 0 + (y : ℂ) * Complex.I) *
        chiZ (1 / 2 + (a₀ : ℂ) + 0 - (y : ℂ) * Complex.I)) 0 Q MeasureTheory.volume‖ := by
  have hQ0 : 0 < Q := by linarith
  have hfun : (fun y : ℝ => chiZ (1 / 2 + (a₀ : ℂ) + 0 + (y : ℂ) * Complex.I) *
      chiZ (1 / 2 + (a₀ : ℂ) + 0 - (y : ℂ) * Complex.I)) =
      fun y : ℝ => ((‖chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    funext y
    have hc : (1 / 2 + (a₀ : ℂ) + 0 - (y : ℂ) * Complex.I) =
        conj (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I) := by
      rw [map_add, map_add, map_mul, map_div₀, map_one, Complex.conj_ofNat, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hc, chiZ_conj, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hfun, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hcont : Continuous (fun y : ℝ => ‖chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) :=
    ((chiZ_line_continuous a₀ ha0 ha1).norm).pow 2
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) Q, Q ^ (-(3 * a₀)) ≤
      ‖chiZ (1 / 2 + (a₀ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    intro y hy
    refine le_trans ?_ (chiZ_lower a₀ y ha0 ha1)
    have h1 : Q ^ (-(3 * a₀)) = (Q ^ (3 : ℕ)) ^ (-a₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
      congr 1
      push_cast
      ring
    rw [h1]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have hy0 : 0 ≤ y := hy.1
    have hyQ : y ≤ Q := hy.2
    have h2 : y ^ 2 ≤ Q ^ 2 := by nlinarith
    nlinarith [mul_nonneg hQ0.le hQ0.le, mul_nonneg (mul_nonneg hQ0.le hQ0.le) (by linarith : (0:ℝ) ≤ Q - 3)]
  have hmono := intervalIntegral.integral_mono_on hQ0.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Q ^ (-(3 * a₀)))
      MeasureTheory.volume 0 Q) (hcont.intervalIntegrable 0 Q) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono.trans (le_abs_self _)

noncomputable def A1d (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p then
    ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) /
      ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1

noncomputable def Z1d (a b c d : ℂ) : ℂ :=
  riemannZeta (a + b) * riemannZeta (c + d) / (riemannZeta (a + d) * riemannZeta (b + c)) * A1d a b c d

theorem Z1d_diag (α : ℂ) (hα : 1 < (α + α).re) : Z1d α α α α = 1 := by
  have hA : A1d α α α α = 1 := by
    unfold A1d
    have hfun : (fun p : ℕ => if Nat.Prime p then
        ((1 - (p : ℂ) ^ (-α - α)) * (1 - (p : ℂ) ^ (-α - α) - (p : ℂ) ^ (-α - α) + (p : ℂ) ^ (-α - α))) /
          ((1 - (p : ℂ) ^ (-α - α)) * (1 - (p : ℂ) ^ (-α - α))) else (1 : ℂ)) = fun _ => 1 := by
      funext p
      split_ifs with hp
      · have hne : (1 : ℂ) - (p : ℂ) ^ (-α - α) ≠ 0 := by
          intro h
          have h1 : (p : ℂ) ^ (-α - α) = 1 := (sub_eq_zero.mp h).symm
          have h2 := congrArg norm h1
          rw [Complex.norm_natCast_cpow_of_pos hp.pos, norm_one] at h2
          have h3 : (-α - α).re < 0 := by
            have : (-α - α).re = -(α + α).re := by simp; ring
            rw [this]
            linarith
          have h4 : (p : ℝ) ^ (-α - α).re < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) h3
          linarith
        have h5 : (1 : ℂ) - (p : ℂ) ^ (-α - α) - (p : ℂ) ^ (-α - α) + (p : ℂ) ^ (-α - α) =
            1 - (p : ℂ) ^ (-α - α) := by ring
        rw [h5]
        exact div_self (mul_ne_zero hne hne)
      · rfl
    rw [hfun, tprod_one]
  have hz : riemannZeta (α + α) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hα
  unfold Z1d
  rw [hA, mul_one]
  exact div_self (mul_ne_zero hz hz)

/-- Real Euler factor of the arithmetic factor at the swapped point. -/
noncomputable def kfac (a₀ : ℝ) (n : ℕ) : ℝ :=
  ((1 - (n : ℝ) ^ (-(1 + 2 * a₀))) *
    (1 - (n : ℝ) ^ (-1 : ℝ) - (n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-(1 + 2 * a₀)))) /
  ((1 - (n : ℝ) ^ (-1 : ℝ)) * (1 - (n : ℝ) ^ (-1 : ℝ)))

noncomputable def hk (a₀ : ℝ) (n : ℕ) : ℝ := if Nat.Prime n then kfac a₀ n else 1

theorem kfac_bounds (a₀ : ℝ) (ha0 : 0 < a₀) (n : ℕ) (hn : 2 ≤ n) :
    0 < kfac a₀ n ∧ |kfac a₀ n - 1| ≤ 4 * (1 / (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  have hy0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hy2 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn2
  have hx0 : 0 < (n : ℝ) ^ (-(1 + 2 * a₀)) := Real.rpow_pos_of_pos hn0 _
  have hxy : (n : ℝ) ^ (-(1 + 2 * a₀)) ≤ (n : ℝ)⁻¹ := by
    rw [← hy]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsq : 1 / (n : ℝ) ^ 2 = ((n : ℝ)⁻¹) ^ 2 := by
    rw [inv_pow, one_div]
  unfold kfac
  rw [hy, hsq]
  set y := (n : ℝ)⁻¹
  set x := (n : ℝ) ^ (-(1 + 2 * a₀))
  have hden : 0 < (1 - y) * (1 - y) := by
    have : 0 < 1 - y := by linarith
    positivity
  constructor
  · apply div_pos _ hden
    apply mul_pos <;> nlinarith
  · have hdiff : ((1 - x) * (1 - y - y + x)) / ((1 - y) * (1 - y)) - 1 =
        -((y - x) ^ 2 / ((1 - y) * (1 - y))) := by
      rw [div_sub_one hden.ne', ← neg_div]
      congr 1
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hden]
    have h1 : (y - x) ^ 2 ≤ y ^ 2 := by nlinarith
    have h2 : (1 : ℝ) / 4 ≤ (1 - y) * (1 - y) := by nlinarith
    nlinarith [sq_nonneg y]

theorem A1d_junk (a₀ : ℝ) (ha0 : 0 < a₀) :
    A1d (1 - (1 / 2 + (a₀ : ℂ)) - 0) (1 - (1 / 2 + (a₀ : ℂ)) - 0) (1 / 2 + (a₀ : ℂ))
      (1 / 2 + (a₀ : ℂ)) ≠ 0 := by
  have hpos : ∀ n, 0 < hk a₀ n := by
    intro n
    unfold hk
    split_ifs with h
    · exact (kfac_bounds a₀ ha0 n h.two_le).1
    · exact one_pos
  have hsum : Summable (fun n => hk a₀ n - 1) := by
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left 4) fun n => ?_
    rw [Real.norm_eq_abs]
    unfold hk
    split_ifs with h
    · exact (kfac_bounds a₀ ha0 n h.two_le).2
    · rw [sub_self, abs_zero]
      positivity
  have hlog : Summable (fun n => Real.log (hk a₀ n)) := by
    refine (Real.summable_log_one_add_of_summable hsum).congr fun n => ?_
    congr 1
    ring
  have hmul : Multipliable (hk a₀) := Real.multipliable_of_summable_log hpos hlog
  have hprod : 0 < ∏' n, hk a₀ n := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    exact Real.exp_pos _
  have e1 : -(1 / 2 + (a₀ : ℂ)) - (1 / 2 + (a₀ : ℂ)) = ((-(1 + 2 * a₀) : ℝ) : ℂ) := by
    push_cast; ring
  have e2 : -(1 - (1 / 2 + (a₀ : ℂ)) - 0) - (1 / 2 + (a₀ : ℂ)) = ((-1 : ℝ) : ℂ) := by
    push_cast; ring
  have hcp : ∀ (n : ℕ) (r : ℝ), (n : ℂ) ^ (r : ℂ) = (((n : ℝ) ^ r : ℝ) : ℂ) := by
    intro n r
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp
  unfold A1d
  rw [e1, e2]
  have hfun : (fun p : ℕ => if Nat.Prime p then
      ((1 - (p : ℂ) ^ ((-(1 + 2 * a₀) : ℝ) : ℂ)) * (1 - (p : ℂ) ^ ((-1 : ℝ) : ℂ) -
        (p : ℂ) ^ ((-1 : ℝ) : ℂ) + (p : ℂ) ^ ((-(1 + 2 * a₀) : ℝ) : ℂ))) /
        ((1 - (p : ℂ) ^ ((-1 : ℝ) : ℂ)) * (1 - (p : ℂ) ^ ((-1 : ℝ) : ℂ))) else (1 : ℂ)) =
      fun p : ℕ => ((hk a₀ p : ℝ) : ℂ) := by
    funext p
    unfold hk
    split_ifs with h
    · unfold kfac
      rw [hcp, hcp]
      push_cast
      rfl
    · simp
  have h9 : ((∏' n, hk a₀ n : ℝ) : ℂ) = ∏' n, ((hk a₀ n : ℝ) : ℂ) :=
    hmul.map_tprod Complex.ofRealHom Complex.continuous_ofReal
  rw [hfun, ← h9]
  exact Complex.ofReal_ne_zero.mpr hprod.ne'

theorem Z1d_junk (a₀ : ℝ) (ha0 : 0 < a₀)
    (hz : riemannZeta ((1 - 2 * a₀ : ℝ) : ℂ) ≠ 0) :
    Z1d (1 - (1 / 2 + (a₀ : ℂ)) - 0) (1 - (1 / 2 + (a₀ : ℂ)) - 0) (1 / 2 + (a₀ : ℂ))
      (1 / 2 + (a₀ : ℂ)) ≠ 0 := by
  have hA := A1d_junk a₀ ha0
  have g1 : (1 - (1 / 2 + (a₀ : ℂ)) - 0) + (1 - (1 / 2 + (a₀ : ℂ)) - 0) =
      ((1 - 2 * a₀ : ℝ) : ℂ) := by push_cast; ring
  have g2 : (1 / 2 + (a₀ : ℂ)) + (1 / 2 + (a₀ : ℂ)) = ((1 + 2 * a₀ : ℝ) : ℂ) := by
    push_cast; ring
  have g3 : (1 - (1 / 2 + (a₀ : ℂ)) - 0) + (1 / 2 + (a₀ : ℂ)) = 1 := by ring
  have hz2 : riemannZeta ((1 + 2 * a₀ : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.ofReal_re]; linarith)
  unfold Z1d
  rw [g1, g2, g3]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hz hz2)
    (mul_ne_zero riemannZeta_one_ne_zero riemannZeta_one_ne_zero)) hA

end RatiosZetaInconsistent

open RatiosZetaInconsistent

/-- The task statement. Its Ratios hypothesis is contradictory (see the note at the top),
so the conclusion follows trivially. -/
theorem Conjectures.Goldbach.RatiosUniformPrimePairs : (by
  classical
  exact let SS := fun h : ℕ => ∏' p : ℕ, if Nat.Prime p then (if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) else 1
    let A₁ := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Z₁ := fun (a b c d : ℂ) => riemannZeta (a + b) * riemannZeta (c + d) / (riemannZeta (a + d) * riemannZeta (b + c)) * A₁ a b c d
    let χζ := fun s : ℂ => (Real.pi : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)
    let MZ := fun (Q : ℝ) (a b u v : ℂ) =>
      (Q : ℂ) * Z₁ (1 / 2 + a + u) (1 / 2 + b + v) (1 / 2 + a) (1 / 2 + b) +
        Z₁ (1 - (1 / 2 + b) - v) (1 - (1 / 2 + a) - u) (1 / 2 + a) (1 / 2 + b) *
          intervalIntegral (fun y : ℝ => χζ (1 / 2 + a + u + (y : ℂ) * Complex.I) * χζ (1 / 2 + b + v - (y : ℂ) * Complex.I)) 0 Q MeasureTheory.volume
    ∀ ω : ℝ, 0 < ω → ω ≤ 1 / 2 →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (a b u v : ℂ), 2 ≤ Q →
        1 / Real.log Q ≤ a.re → a.re ≤ 1 / 16 → 1 / Real.log Q ≤ b.re → b.re ≤ 1 / 16 →
        max |a.im| |b.im| ≤ Real.sqrt Q →
        ‖u‖ ≤ min (1 / 100) (min (a.re / 2) (b.re / 2)) → ‖v‖ ≤ min (1 / 100) (min (a.re / 2) (b.re / 2)) →
        ‖intervalIntegral (fun y : ℝ => riemannZeta (1 / 2 + a + u + (y : ℂ) * Complex.I) * riemannZeta (1 / 2 + b + v - (y : ℂ) * Complex.I) /
            (riemannZeta (1 / 2 + a + (y : ℂ) * Complex.I) * riemannZeta (1 / 2 + b - (y : ℂ) * Complex.I))) 0 Q MeasureTheory.volume - MZ Q a b u v‖ ≤
          C * Q ^ (1 - ω + ε)) →
      (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
        |(∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (n + h) : ℝ)) - SS h * (X : ℝ)| ≤ C * (X : ℝ) ^ (1 - ω + ε)) := by
  classical
  intro SS A₁ Z₁ χζ MZ ω hω hω2 hRC hGRH ε hε δ hδ
  exfalso
  obtain ⟨C, hC, hbound⟩ := hRC (ω / 2) (by positivity)
  have ha0 : 0 < ω / 8 := by positivity
  have ha1 : ω / 8 ≤ 1 / 16 := by linarith
  have hζ : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0 := by
    intro z h1 h2 h0
    have h3 := hGRH 1 (1 : DirichletCharacter ℂ 1) z (by linarith) h2
      (by rw [DirichletCharacter.LFunction_modOne_eq]; exact h0)
    linarith
  have hZ : Z₁ (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) ≠ 0 :=
    Z1d_junk (ω / 8) ha0
      (hζ _ (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith))
  obtain ⟨κ, hκeq⟩ : ∃ κ : ℝ, κ =
      ‖Z₁ (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) (1 / 2 + ((ω / 8 : ℝ) : ℂ))‖ := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκeq]
    exact norm_pos_iff.mpr hZ
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = max (max 3 (Real.exp (8 / ω))) ((C / κ + 1) ^ (8 / ω)) :=
    ⟨_, rfl⟩
  have hQ3 : 3 ≤ Q := by
    rw [hQdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hQexp : Real.exp (8 / ω) ≤ Q := by
    rw [hQdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hQpow : (C / κ + 1) ^ (8 / ω) ≤ Q := by
    rw [hQdef]
    exact le_max_right _ _
  have hQ0 : 0 < Q := by linarith
  have hlog : 8 / ω ≤ Real.log Q := by
    have h1 := Real.log_le_log (Real.exp_pos _) hQexp
    rwa [Real.log_exp] at h1
  have hinv : 1 / Real.log Q ≤ ω / 8 := by
    have h8 : 0 < 8 / ω := by positivity
    calc 1 / Real.log Q ≤ 1 / (8 / ω) := one_div_le_one_div_of_le h8 hlog
      _ = ω / 8 := by field_simp
  have key := hbound Q ((ω / 8 : ℝ) : ℂ) ((ω / 8 : ℝ) : ℂ) 0 0 (by linarith)
    (by rw [Complex.ofReal_re]; exact hinv) (by rw [Complex.ofReal_re]; exact ha1)
    (by rw [Complex.ofReal_re]; exact hinv) (by rw [Complex.ofReal_re]; exact ha1)
    (by rw [Complex.ofReal_im, abs_zero, max_self]; exact Real.sqrt_nonneg _)
    (by
      rw [norm_zero, Complex.ofReal_re]
      exact le_min (by norm_num) (le_min (by positivity) (by positivity)))
    (by
      rw [norm_zero, Complex.ofReal_re]
      exact le_min (by norm_num) (le_min (by positivity) (by positivity)))
  have hre1 : ∀ y : ℝ, (1 / 2 + ((ω / 8 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = 1 / 2 + ω / 8 := by
    intro y
    simp
  have hre2 : ∀ y : ℝ, (1 / 2 + ((ω / 8 : ℝ) : ℂ) - (y : ℂ) * Complex.I).re = 1 / 2 + ω / 8 := by
    intro y
    simp
  have hint : intervalIntegral (fun y : ℝ =>
      riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 + (y : ℂ) * Complex.I) *
        riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 - (y : ℂ) * Complex.I) /
        (riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) - (y : ℂ) * Complex.I))) 0 Q MeasureTheory.volume =
      (Q : ℂ) := by
    have hfun : (fun y : ℝ =>
        riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 + (y : ℂ) * Complex.I) *
          riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 - (y : ℂ) * Complex.I) /
          (riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            riemannZeta (1 / 2 + ((ω / 8 : ℝ) : ℂ) - (y : ℂ) * Complex.I))) = fun _ => (1 : ℂ) := by
      funext y
      rw [add_zero]
      exact div_self (mul_ne_zero
        (hζ _ (by rw [hre1]; linarith) (by rw [hre1]; linarith))
        (hζ _ (by rw [hre2]; linarith) (by rw [hre2]; linarith)))
    rw [hfun, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have hdiag : Z₁ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) = 1 := by
    rw [add_zero]
    refine Z1d_diag _ ?_
    have h1 : (1 / 2 + ((ω / 8 : ℝ) : ℂ) + (1 / 2 + ((ω / 8 : ℝ) : ℂ))).re = 1 + ω / 4 := by
      simp
      ring
    rw [h1]
    linarith
  have hMZ : MZ Q ((ω / 8 : ℝ) : ℂ) ((ω / 8 : ℝ) : ℂ) 0 0 = (Q : ℂ) * 1 +
      Z₁ (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 - (1 / 2 + ((ω / 8 : ℝ) : ℂ)) - 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) *
        intervalIntegral (fun y : ℝ => chiZ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 + (y : ℂ) * Complex.I) *
          chiZ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 - (y : ℂ) * Complex.I)) 0 Q MeasureTheory.volume := by
    show (Q : ℂ) * Z₁ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) (1 / 2 + ((ω / 8 : ℝ) : ℂ)) + _ = _
    rw [hdiag]
    rfl
  rw [hint, hMZ, mul_one, sub_add_cancel_left, norm_neg, norm_mul, ← hκeq] at key
  have hI := integral_lower (ω / 8) Q ha0 ha1 hQ3
  obtain ⟨J, hJeq⟩ : ∃ J : ℝ, J = ‖intervalIntegral (fun y : ℝ =>
      chiZ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 + (y : ℂ) * Complex.I) *
        chiZ (1 / 2 + ((ω / 8 : ℝ) : ℂ) + 0 - (y : ℂ) * Complex.I)) 0 Q MeasureTheory.volume‖ := ⟨_, rfl⟩
  rw [← hJeq] at key hI
  have hsplit : Q * Q ^ (-(3 * (ω / 8))) = Q ^ (1 - ω + ω / 2) * Q ^ (ω / 8) := by
    have e1 : Q * Q ^ (-(3 * (ω / 8))) = Q ^ (1 + -(3 * (ω / 8))) := by
      rw [Real.rpow_add hQ0, Real.rpow_one]
    have e2 : Q ^ (1 - ω + ω / 2) * Q ^ (ω / 8) = Q ^ (1 - ω + ω / 2 + ω / 8) :=
      (Real.rpow_add hQ0 _ _).symm
    rw [e1, e2]
    congr 1
    ring
  have hP : 0 < Q ^ (1 - ω + ω / 2) := Real.rpow_pos_of_pos hQ0 _
  have hR : C / κ + 1 ≤ Q ^ (ω / 8) := by
    have hb : 0 ≤ C / κ + 1 := by positivity
    have h5 : ((C / κ + 1) ^ (8 / ω)) ^ (ω / 8) ≤ Q ^ (ω / 8) :=
      Real.rpow_le_rpow (by positivity) hQpow (by positivity)
    rw [← Real.rpow_mul hb] at h5
    have h0 : (8 / ω * (ω / 8) : ℝ) = 1 := by field_simp
    rwa [h0, Real.rpow_one] at h5
  have h6 : κ * (Q ^ (1 - ω + ω / 2) * Q ^ (ω / 8)) ≤ C * Q ^ (1 - ω + ω / 2) := by
    rw [← hsplit]
    exact (mul_le_mul_of_nonneg_left hI hκ.le).trans key
  have h7 : κ * Q ^ (ω / 8) ≤ C := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hP]
  have h8 : κ * (C / κ + 1) = C + κ := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hR hκ.le]
