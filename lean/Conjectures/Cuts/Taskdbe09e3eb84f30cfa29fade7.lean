import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Taskef49875a7ee0c65bd7013275
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge

open Real Finset MeasureTheory Set Filter
open GoldbachMertensSource
open scoped Topology Interval

namespace MertensReciprocalUpper2

noncomputable section

open WeightedSecondAbel SchoenfeldRH
open Complex (riemannXi riemannXi_eq_mul_completedRiemannZeta Gammaℝ_ne_zero_of_re_pos)

private lemma rh_halfplane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  apply ne_of_gt hs
  refine hRH s hz ?_ hs1
  rintro ⟨n, hn⟩
  rw [hn] at hs
  simp at hs
  linarith [show (0 : ℝ) ≤ n by positivity]

private lemma base_log_bounds : (30 : ℝ) ≤ log (10 ^ (15 : ℕ)) ∧
    log (10 ^ (15 : ℕ)) ≤ 35 := by
  have hlow : exp (2 : ℝ) ≤ 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  have hhigh : (10 : ℝ) ≤ exp (7 / 3) := by linarith
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor
  · have hh := Real.log_le_log (exp_pos 2) hlow
    rw [Real.log_exp] at hh
    linarith
  · have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 10) hhigh
    rw [Real.log_exp] at hh
    linarith

private lemma log_sq_div_sqrt_bound {x : ℝ} (hx : (10 : ℝ) ^ 15 ≤ x) :
    log x ^ 2 / sqrt x ≤ 35 ^ 2 / 31000000 := by
  let a : ℝ := 10 ^ 15
  have ha : 0 < a := by norm_num [a]
  have hx0 : 0 < x := ha.trans_le hx
  let u := log x - log a
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log ha hx)
  have hL : 0 < log a := by linarith [base_log_bounds.1]
  have he : 1 + u / 4 ≤ exp (u / 4) := by
    linarith [Real.add_one_le_exp (u / 4)]
  have hlin : log x ≤ log a * exp (u / 4) := by
    have hl := mul_le_mul_of_nonneg_left he hL.le
    have hm := mul_nonneg hu (show 0 ≤ log a - 4 by linarith [base_log_bounds.1])
    calc
      log x = log a * (1 + u / 4) - u * (log a - 4) / 4 := by
        dsimp [u]
        ring
      _ ≤ log a * (1 + u / 4) := sub_le_self _ (div_nonneg hm (by norm_num))
      _ ≤ _ := hl
  have hsq : log x ^ 2 ≤ 35 ^ 2 * exp (u / 2) := by
    have hlog0 := hL.le.trans (Real.log_le_log ha hx)
    calc
      _ ≤ (log a * exp (u / 4)) ^ 2 := pow_le_pow_left₀ hlog0 hlin 2
      _ ≤ (35 * exp (u / 4)) ^ 2 := by
        gcongr
        exact base_log_bounds.2
      _ = _ := by
        rw [mul_pow, pow_two (exp _), ← Real.exp_add]
        congr 2; ring
  have hsqrt (t : ℝ) (ht : 0 < t) : sqrt t = exp (log t / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
    congr 1
    ring
  have hsplit : sqrt x = sqrt a * exp (u / 2) := by
    rw [hsqrt x hx0, hsqrt a ha, ← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have hbase : (31000000 : ℝ) ≤ sqrt a := by
    apply (Real.le_sqrt (by norm_num) ha.le).2
    norm_num [a]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hx0) (by norm_num)).2
  rw [hsplit]
  calc
    _ ≤ (35 ^ 2 * exp (u / 2)) * 31000000 :=
      mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ = 35 ^ 2 * (31000000 * exp (u / 2)) := by ring
    _ ≤ _ := by gcongr

private lemma psi_endpoint (hRH : RiemannHypothesis) {x : ℝ}
    (hx : (10 : ℝ) ^ 15 ≤ x) :
    WeightedSecondAbel.r x * GoldbachMertensSum.w x ≤ (1.65e-6 : ℝ) / log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hL : 0 < log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi (rh_halfplane hRH) x
    (le_trans (by norm_num) hx)
  rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at hpsi
  have hb : log x ^ 2 / sqrt x / 24 ≤ (1.65e-6 : ℝ) :=
    (div_le_div_of_nonneg_right (log_sq_div_sqrt_bound hx) (by norm_num)).trans (by norm_num)
  have hb' : log x ^ 2 / sqrt x / (8 * π) ≤ (1.65e-6 : ℝ) := hb.trans' (by
    gcongr
    linarith [Real.pi_gt_three])
  have he : sqrt x * log x ^ 2 / (8 * π) = x * (log x ^ 2 / sqrt x / (8 * π)) := by
    field_simp [hL.ne', (Real.sqrt_pos.2 hx0).ne', Real.pi_ne_zero]
    simp [Real.sq_sqrt hx0.le]
  have h := (abs_le.mp hpsi).2
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left hb' hx0.le
  unfold WeightedSecondAbel.r GoldbachMertensSum.w
  rw [mul_one_div, div_le_div_iff₀ (mul_pos hx0 hL) hL]
  have hh : Chebyshev.psi x - x ≤ (1.65e-6 : ℝ) * x := by linarith only [h, hm]
  nlinarith only [mul_le_mul_of_nonneg_right hh hL.le]

-- Bound both terms from the second Abel summation using the same area estimate.
private lemma mangoldt_of_area {a : ℝ} (ha : (10 : ℝ) ^ 15 ≤ a)
    (hr : r a * GoldbachMertensSum.w a ≤ (1.65e-6 : ℝ) / log a)
    (harea : ∀ t ≥ a, |Q t| ≤ 7 * t ^ (3 / 2 : ℝ)) :
    E₂Λ a ≤ (2.89e-6 : ℝ) / log a := by
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 10 ^ 15).trans ha
  have ha0 : 0 < a := by linarith
  have hLa : 30 ≤ log a := base_log_bounds.1.trans (log_le_log (by norm_num) ha)
  have hLa0 : 0 < log a := by linarith
  have hsqrt : (31000000 : ℝ) ≤ sqrt a :=
    (Real.le_sqrt (by norm_num) ha0.le).2 ((by norm_num : (31000000 : ℝ)^2 ≤ 10^15).trans ha)
  have hneg : a ^ (-(1 / 2) : ℝ) ≤ 1 / 31000000 := by
    rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow, ← one_div]
    gcongr
  have hq : Q a * K a ≤ (0.24e-6 : ℝ) / log a := by
    have hk : 0 ≤ K a := by unfold K GoldbachMertensSum.g; positivity
    have hcoef : 1 + 1 / log a ≤ (1.04 : ℝ) := by
      have hh : 1 / log a ≤ (1 : ℝ) / 30 := by gcongr
      linarith
    have hfactor : a ^ (3 / 2 : ℝ) / a^2 = a ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub ha0]
      norm_num
    have hb : 7 * a ^ (3 / 2 : ℝ) * K a =
        (7 * a ^ (-(1 / 2) : ℝ) * (1 + 1 / log a)) / log a := by
      unfold K GoldbachMertensSum.g
      rw [← hfactor]
      field_simp
    have hb' : 7 * a ^ (3 / 2 : ℝ) * K a ≤ (0.24e-6 : ℝ) / log a := by
      rw [hb]
      apply div_le_div_of_nonneg_right _ hLa0.le
      calc
        _ ≤ (7 * (1 / 31000000) * 1.04 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    exact (mul_le_mul_of_nonneg_right (abs_le.mp (harea a le_rfl)).2 hk).trans hb'
  have hint : E₂Λ a ≤ r a * GoldbachMertensSum.w a + Q a * K a + (1.00e-6 : ℝ) / log a := by
    have hi : ∀ b : ℝ, a ≤ b → (∫ t in a..b, Q t * J t) ≤ (1.00e-6 : ℝ) / log a := by
      intro b hb
      let F := fun t : ℝ => (7 * 2.11 / log a) * t ^ (-(3 / 2) : ℝ)
      have hFi : IntervalIntegrable F volume a b := by
        apply ContinuousOn.intervalIntegrable_of_Icc hb
        intro t ht
        have ht0 := ha0.trans_le ht.1
        exact ContinuousAt.continuousWithinAt (by
          dsimp [F]
          fun_prop (disch := positivity))
      have hQi : IntervalIntegrable (fun t => Q t * J t) volume a b :=
        ((Q_cont ha0.le).mul (J_cont ha2)).intervalIntegrable_of_Icc hb
      have horder : (∫ t in a..b, Q t * J t) ≤ ∫ t in a..b, F t := by
        apply intervalIntegral.integral_mono_on hb hQi hFi
        intro t ht
        have ht0 := ha0.trans_le ht.1
        have hlog := log_le_log ha0 ht.1
        have hlt : 0 < log t := hLa0.trans_le hlog
        have h30 : 30 ≤ log t := hLa.trans hlog
        have hc : 2 + 3/log t + 2/(log t)^2 ≤ (2.11 : ℝ) := by
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_right h30 hlt.le, h30]
        have hc' : (2 + 3/log t + 2/(log t)^2) / log t ≤ (2.11 : ℝ) / log a := by
          gcongr
        have hfactor : t ^ (3 / 2 : ℝ) / t^3 = t ^ (-(3 / 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_sub ht0]
          norm_num
        calc
          Q t * J t ≤ -(7 * t ^ (3 / 2 : ℝ)) * J t :=
            mul_le_mul_of_nonpos_right (abs_le.mp (harea t ht.1)).1
              (J_nonpos (ha2.trans ht.1))
          _ = (7 * ((2 + 3/log t + 2/(log t)^2) / log t)) *
              t ^ (-(3 / 2) : ℝ) := by
            unfold J
            rw [← hfactor]
            field_simp
          _ ≤ F t := by
            dsimp [F]
            rw [mul_div_assoc]
            gcongr
      have hFTC : (∫ t in a..b, F t) =
          (7 * 2.11 / log a) *
            ((b ^ (-(1 / 2) : ℝ) - a ^ (-(1 / 2) : ℝ)) / (-(1 / 2) : ℝ)) := by
        dsimp [F]
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
        · norm_num
        · rw [Set.uIcc_of_le hb]
          exact fun h => ha0.not_ge h.1
      have hbpos : 0 ≤ b ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (ha0.trans_le hb).le _
      have hc : (7 * 2.11 / log a) * (2 * a ^ (-(1 / 2) : ℝ)) ≤ (1.00e-6 : ℝ) / log a := by
        calc
          _ ≤ (7 * 2.11 / log a) * (2 * (1 / 31000000)) := by gcongr
          _ = (7 * 2.11 * (2 * (1 / 31000000))) / log a := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hLa0.le
      apply horder.trans
      rw [hFTC]
      apply le_trans _ hc
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hbpos]
    have hl := le_of_tendsto (integral_limit ha2)
      ((eventually_ge_atTop a).mono (fun b hb => hi b hb))
    linarith only [hl]
  have hb : (1.65e-6 : ℝ) / log a + (0.24e-6 : ℝ) / log a +
      (1.00e-6 : ℝ) / log a = (2.89e-6 : ℝ) / log a := by ring
  linarith only [hb, hr, hq, hint]

-- Truncate at height x and use RH to bound each zero contribution.
private lemma area_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    |Q x| ≤ 7 * x ^ (3 / 2 : ℝ) := by
  classical
  have hxi {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1)
      (hz : riemannZeta z = 0) : riemannXi z = 0 := by
    have h0 : z ≠ 0 := by rintro rfl; simp at h₀
    have h1 : z ≠ 1 := by rintro rfl; simp at h₁
    rw [riemannZeta_def_of_ne_zero h0] at hz
    have hΛ := (div_eq_zero_iff.mp hz).resolve_right (Gammaℝ_ne_zero_of_re_pos h₀)
    rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10^15).trans hx
  have hx3 : 3 ≤ x := (by norm_num : (3 : ℝ) ≤ 10^15).trans hx
  have hx0 : 0 < x := by linarith
  obtain ⟨Z, hZ, he⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x x hx2 hx3
  have hγ {z : ℂ} (hz : z ∈ Z) : 3 < |z.im| := by
    obtain ⟨h₀, h₁, _, hz'⟩ := (hZ z).mp hz
    have him := MertensLowZero.xi_im_sq_gt_39 (hxi h₀ h₁ hz')
    by_contra! hh
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hh 2
    rw [sq_abs] at hsq
    linarith
  have hmass : (∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2) ≤ 5 := by
    have h := MertensDyadic.tail_mass 3 (by norm_num) Z (fun z hz => by
      obtain ⟨h₀, h₁, _, hz'⟩ := (hZ z).mp hz
      exact ⟨h₀, h₁, hz', hγ hz⟩)
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  let zeroTerm := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℂ) *
    (x : ℂ) ^ (z + 1) / (z * (z + 1))
  let S := ∑ z ∈ Z, zeroTerm z
  have hs : ‖S‖ ≤ 5 * x ^ (3 / 2 : ℝ) := by
    dsimp only [S]
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass (by positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz0, hz1, _, hz3⟩ := (hZ z).mp hz
    have him := lt_trans (by norm_num : (0 : ℝ) < 3) (hγ hz)
    have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
      rw [sq]
      exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z+1)) him.le (norm_nonneg z)
    have hre : z.re = 1/2 := by
      refine hRH z hz3 ?_ ?_
      · rintro ⟨n, hn⟩
        rw [hn] at hz0
        simp at hz0
        linarith [show (0 : ℝ) ≤ n by positivity]
      · rintro rfl
        norm_num at hz1
    dsimp only [zeroTerm]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, Complex.one_re, hre]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden).trans_eq
    ring
  change ‖(MertensHighPsi.integratedPsi x : ℂ) - (((x^2/2 : ℝ) : ℂ) - S)‖ ≤ _ at he
  have hreal : |Q x| ≤ (2*x^2*(log x+5)/x+4*x) + 5 * x ^ (3 / 2 : ℝ) := by
    unfold Q
    calc
      _ = ‖(MertensHighPsi.integratedPsi x:ℂ)-((x^2/2:ℝ):ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S))-S‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add he hs)
  have hl := base_log_bounds.1.trans (log_le_log (by norm_num) hx)
  have hroot : (31000000 : ℝ) ≤ sqrt x :=
    (Real.le_sqrt (by norm_num) hx0.le).2 ((by norm_num : (31000000 : ℝ)^2 ≤ 10^15).trans hx)
  have hlcap := (div_le_iff₀ (Real.sqrt_pos.2 hx0)).mp (log_sq_div_sqrt_bound hx)
  have hrem : 2 * log x + 14 ≤ sqrt x := by
    nlinarith only [hlcap, hroot, hl, mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ log x by linarith)]
  have h3pow : x ^ (3 / 2 : ℝ) = sqrt x * x := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hx0.ne',
      ← Real.sqrt_eq_rpow]
  have herr : 2*x^2*(log x+5)/x+4*x = (2 * log x + 14) * x := by
    field_simp; ring
  rw [herr, h3pow] at hreal
  rw [h3pow]
  have hmul := mul_le_mul_of_nonneg_right hrem hx0.le
  have hpos : 0 ≤ sqrt x * x := by positivity
  nlinarith only [hreal, hmul, hpos]

-- The difference of the two Abel identities controls the prime-power tail.
private lemma prime_error_le {a : ℝ} (ha : (10 : ℝ) ^ 15 ≤ a) :
    E₂p a - E₂Λ a ≤ (2e-6 : ℝ) / log a := by
  let D := fun t : ℝ => Chebyshev.psi t - Chebyshev.theta t
  have hD0 (t : ℝ) : 0 ≤ D t := sub_nonneg.mpr (Chebyshev.theta_le_psi t)
  have hD (t : ℝ) (ht : a ≤ t) : D t ≤ 18 * sqrt t := by
    have hlog : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb (n : ℕ) (hn : 2 ≤ n) :
        Chebyshev.psi (t ^ (1 / (n : ℝ))) ≤ 6 * sqrt t := by
      have ht1 : 1 ≤ t := ((by norm_num : (1 : ℝ) ≤ 10^15).trans ha).trans ht
      calc
          _ ≤ (log 4 + 4) * t ^ (1 / (n : ℝ)) :=
            Chebyshev.psi_le_const_mul_self (by positivity)
          _ ≤ 6 * sqrt t := by
            rw [Real.sqrt_eq_rpow]
            gcongr
            · linarith
            · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
              gcongr
    dsimp [D]
    linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t,
      hb 2 le_rfl, hb 3 (by decide), hb 5 (by decide)]
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 10 ^ 15).trans ha
  have ha0 : 0 < a := by linarith
  have hLa : 30 ≤ log a := base_log_bounds.1.trans (log_le_log (by norm_num) ha)
  have hLa0 : 0 < log a := by linarith
  have hsmall : a ^ (-(1 / 2) : ℝ) ≤ 1 / 31000000 := by
    rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow, ← one_div]
    have hs : (31000000 : ℝ) ≤ sqrt a :=
      (Real.le_sqrt (by norm_num) ha0.le).2 ((by norm_num : (31000000 : ℝ)^2 ≤ 10^15).trans ha)
    gcongr
  have hfinite (b : ℝ) (hab : a ≤ b) :
      (E₂p a - E₂Λ a) - (E₂p b - E₂Λ b) ≤ (2e-6 : ℝ) / log a := by
    have hb0 := ha0.trans_le hab
    have htheta (t : ℝ) : GoldbachMertensSum.theta t = Chebyshev.theta t :=
      Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev t
    have hp := GoldbachMertensSum.abel_reciprocal_sum ha2 hab
    have hsum :
        (∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ)/p) +
        (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p) =
        ∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p := by
      rw [← sum_union ((Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
        (filter_subset _ _) (filter_subset _ _)), ← filter_union,
        Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hp' : E₂p b - E₂p a =
        (Chebyshev.theta b - b) * GoldbachMertensSum.w b -
        (Chebyshev.theta a - a) * GoldbachMertensSum.w a +
        (∫ t in a..b, GoldbachMertensSum.theta t * K t) -
        ∫ t in a..b, t * K t := by
      have hbase := GoldbachMertensSmooth.baseline ha2 hab
      change b * GoldbachMertensSum.w b - a * GoldbachMertensSum.w a +
        (∫ t in a..b, t * K t) = log (log b) - log (log a) at hbase
      change (∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p) - log (log b) - M -
        ((∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ)/p) - log (log a) - M) = _
      change _ = GoldbachMertensSum.theta b * GoldbachMertensSum.w b -
        GoldbachMertensSum.theta a * GoldbachMertensSum.w a +
        ∫ t in a..b, GoldbachMertensSum.theta t * K t at hp
      rw [htheta, htheta] at hp
      linarith only [hp, hsum, hbase]
    have hm : E₂Λ b - E₂Λ a =
        r b * GoldbachMertensSum.w b - r a * GoldbachMertensSum.w a +
        ∫ t in a..b, r t * K t := by
      linarith only [finite_identity ha2 hab, integrated_by_parts ha2 hab]
    have hc := GoldbachMertensSum.g_continuousOn (b := b) ha2
    have hpi : IntervalIntegrable (fun t => Chebyshev.psi t * K t) volume a b :=
      Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (Set.uIcc_of_le hab ▸ hc)
    have hti := GoldbachMertensSum.theta_mul_g_integrable ha2 hab
    have hbaseline : IntervalIntegrable (fun t => t * K t) volume a b := GoldbachMertensSmooth.baseline_integrable ha2 hab
    have hd : (∫ t in a..b, D t * K t) =
        (∫ t in a..b, Chebyshev.psi t * K t) -
        ∫ t in a..b, GoldbachMertensSum.theta t * K t := by
      simp only [D, ← htheta, sub_mul]
      simpa only [htheta] using intervalIntegral.integral_sub hpi hti
    have hr : (∫ t in a..b, r t * K t) =
        (∫ t in a..b, Chebyshev.psi t * K t) - ∫ t in a..b, t * K t := by
      simpa only [r, sub_mul] using intervalIntegral.integral_sub hpi hbaseline
    have hend : D b * GoldbachMertensSum.w b ≤ (18 / log a) * a ^ (-(1 / 2) : ℝ) := by
      have hlog := hLa0.trans_le (log_le_log ha0 hab)
      calc
        _ ≤ 18 * sqrt b * GoldbachMertensSum.w b :=
          mul_le_mul_of_nonneg_right (hD b hab) (by unfold GoldbachMertensSum.w; positivity)
        _ = (18 / log b) * b ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hb0.le, ← Real.sqrt_eq_rpow]
          unfold GoldbachMertensSum.w
          field_simp [(sqrt_pos.2 hb0).ne']
          nlinarith only [Real.sq_sqrt hb0.le]
        _ ≤ _ := by
          have hp := Real.rpow_le_rpow_of_nonpos ha0 hab (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          gcongr
    let F := fun t : ℝ => (18 * 1.04 / log a) * t ^ (-(3 / 2) : ℝ)
    have hFi : IntervalIntegrable F volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      have ht0 := ha0.trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by dsimp [F]; fun_prop (disch := positivity))
    have hDi : IntervalIntegrable (fun t => D t * K t) volume a b := by
      simpa only [D, sub_mul, htheta] using hpi.sub hti
    have hi : (∫ t in a..b, D t * K t) ≤ ∫ t in a..b, F t := by
      apply intervalIntegral.integral_mono_on hab hDi hFi
      intro t ht
      have ht0 := ha0.trans_le ht.1
      have hl := log_le_log ha0 ht.1
      have hl0 := hLa0.trans_le hl
      have h30 := hLa.trans hl
      have hc' : 1 + 1 / log t ≤ (1.04 : ℝ) := by
        have h := (show (1 : ℝ) / log t ≤ 1 / 30 by gcongr)
        linarith
      have hpow : sqrt t / t^2 = t ^ (-(3 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub ht0]
        norm_num
      calc
        _ ≤ 18 * sqrt t * K t := mul_le_mul_of_nonneg_right (hD t ht.1) (by
          unfold K GoldbachMertensSum.g; positivity)
        _ = (18 * (1 + 1 / log t) / log t) * t ^ (-(3 / 2) : ℝ) := by
          unfold K GoldbachMertensSum.g
          rw [← hpow]
          field_simp
        _ ≤ F t := by dsimp [F]; gcongr
    have hFTC : (∫ t in a..b, F t) = (18 * 1.04 / log a) *
        (2 * a ^ (-(1 / 2) : ℝ) - 2 * b ^ (-(1 / 2) : ℝ)) := by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
      · rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by norm_num]
        ring
      · rw [Set.uIcc_of_le hab]
        exact fun h => ha0.not_ge h.1
    have hbudget : (18 / log a) * a ^ (-(1 / 2) : ℝ) +
        (18 * 1.04 / log a) * (2 * a ^ (-(1 / 2) : ℝ)) ≤ (2e-6 : ℝ) / log a := by
      calc
        _ ≤ (18 / log a) * (1 / 31000000) +
            (18 * 1.04 / log a) * (2 * (1 / 31000000)) := by gcongr
        _ = ((18 + 18 * 1.04 * 2) / 31000000 : ℝ) / log a := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hLa0.le
    have hleft : 0 ≤ D a * GoldbachMertensSum.w a :=
      mul_nonneg (hD0 a) (by unfold GoldbachMertensSum.w; positivity)
    have hterm : 0 ≤ (18 * 1.04 / log a) * b ^ (-(1 / 2) : ℝ) := by positivity
    dsimp only [D] at hleft hend
    rw [hr] at hm
    rw [hd, hFTC] at hi
    unfold r at hm
    nlinarith only [hp', hm, hleft, hend, hi, hterm, hbudget]
  have hp0 := (Asymptotics.isLittleO_one_iff ℝ).mp E₂p.bound'
  have hm0 := (Asymptotics.isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have hel := (tendsto_const_nhds (x := E₂p a - E₂Λ a)).sub (hp0.sub hm0)
  rw [sub_zero, sub_zero] at hel
  exact le_of_tendsto hel ((eventually_ge_atTop a).mono (fun b hb => hfinite b hb))

private theorem prime_upper (hRH : RiemannHypothesis) {x : ℝ}
    (hx : (10 : ℝ)^15 ≤ x) :
    ExplicitReciprocalTail.primeSum x ≤ log (log x) +
      (eulerMascheroniConstant + ∑' p : Nat.Primes, (log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ))) +
      6836e-9 / log x := by
  have hΛ := mangoldt_of_area hx (psi_endpoint hRH hx)
    (fun _ ht => area_of_rh hRH (hx.trans ht))
  have ht := prime_error_le hx
  change ExplicitReciprocalTail.primeSum x - log (log x) - M - E₂Λ x ≤ _ at ht
  have hM : ExplicitReciprocalTail.mertensConstant = M := ExplicitReciprocalTail.constant_eq
  rw [← hM] at ht
  have hl : 0 < log x := Real.log_pos ((by norm_num : (1 : ℝ) < 10 ^ 15).trans_le hx)
  have hb : (2.89e-6 : ℝ) / log x + (2e-6 : ℝ) / log x ≤ 6836e-9 / log x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hl.le
  change ExplicitReciprocalTail.primeSum x ≤ log (log x) +
    ExplicitReciprocalTail.mertensConstant + 6836e-9 / log x
  linarith only [hΛ, ht, hb]

theorem main_of_rh (hRH : RiemannHypothesis) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → (10 : ℕ) ^ (15 : ℕ) < x2 → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + 6836e-9 / Real.log ↑x2 := by
  dsimp only
  intro x _ hx
  have hx' : (10 : ℝ)^15 ≤ (x : ℝ) := by exact_mod_cast hx.le
  have hset : (Finset.range (x + 1)).filter Nat.Prime =
      (Finset.Ioc 0 ⌊(x : ℝ)⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.floor_natCast,
      Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [hset]
  exact prime_upper hRH hx'

end
end MertensReciprocalUpper2

theorem Conjectures.Cuts.Taskdbe09e3eb84f30cfa29fade7 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → (10 : ℕ) ^ (15 : ℕ) < x2 → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + 6836e-9 / Real.log ↑x2 := by
  exact MertensReciprocalUpper2.main_of_rh riemannHypothesis
