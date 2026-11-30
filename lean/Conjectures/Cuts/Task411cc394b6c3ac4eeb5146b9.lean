import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge

namespace RhMertensAnchor

noncomputable section

private theorem zeta_nonvanishing_of_rh (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  have htrivial : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    simp [Complex.mul_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [hRH s hz htrivial hs1]

private theorem exp_half_ge_billion_mul_cube {L : ℝ} (hL : 100 ≤ L) :
    1000000000 * L ^ 3 ≤ Real.exp (L / 2) := by
  have hhalf : (50 : ℝ) ≤ L / 2 := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hcoeff : (1000000000 : ℝ) ≤
      (50 : ℝ) ^ 17 / (8 * (Nat.factorial 20 : ℝ)) := by norm_num
  calc
    _ = L ^ 3 * 1000000000 := mul_comm ..
    _ ≤ L ^ 3 * ((50 : ℝ) ^ 17 / (8 * (Nat.factorial 20 : ℝ))) :=
      mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hL0 3)
    _ ≤ L ^ 3 * ((L / 2) ^ 17 / (8 * (Nat.factorial 20 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hhalf 17)
          (by positivity)) (pow_nonneg hL0 3)
    _ = (L / 2) ^ 20 / (Nat.factorial 20 : ℝ) := by ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) 20

theorem theta_tail_100_of_rh_and_schoenfeld
    (hRH : RiemannHypothesis)
    (schoenfeld : (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
      ∀ x : ℝ, 73.2 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
          Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∀ x : ℝ, Real.exp 100 ≤ x →
      |Chebyshev.theta x - x| ≤ 625e-13 * x / Real.log x := by
  intro x hx
  have hxone : 1 ≤ x := by linarith [Real.add_one_le_exp 100]
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxsmall : (73.2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp 100]
  let L := Real.log x
  have hL : 100 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hx
  have hLpos : 0 < L := by linarith
  have hsqrt : Real.exp (L / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
    congr 1
    dsimp [L]
    ring
  have hbig : 1000000000 * L ^ 3 ≤ Real.sqrt x :=
    hsqrt ▸ exp_half_ge_billion_mul_cube hL
  have hrange : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi : |Chebyshev.psi x - x| ≤ Real.sqrt x * L ^ 2 / 24 := by
    calc
      _ ≤ Real.sqrt x * L ^ 2 / (8 * Real.pi) := by
        simpa only [L, Chebyshev.psi, hrange] using
          schoenfeld (zeta_nonvanishing_of_rh hRH) x hxsmall
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        linarith [Real.pi_gt_three]
  have hdiff : |Chebyshev.theta x - Chebyshev.psi x| ≤ 2 * Real.sqrt x * L := by
    rw [abs_sub_comm]
    exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hxone
  have hcoef : 2 * L ^ 2 + L ^ 3 / 24 ≤ 625e-13 * Real.sqrt x := by
    calc
      _ ≤ (625e-13 : ℝ) * (1000000000 * L ^ 3) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L),
          show 0 ≤ L ^ 3 from pow_nonneg hLpos.le _]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by norm_num)
  apply (le_div_iff₀ hLpos).mpr
  calc
    _ ≤ (2 * Real.sqrt x * L + Real.sqrt x * L ^ 2 / 24) * L :=
      mul_le_mul_of_nonneg_right
        ((abs_sub_le _ (Chebyshev.psi x) _).trans (add_le_add hdiff hpsi)) hLpos.le
    _ = Real.sqrt x * (2 * L ^ 2 + L ^ 3 / 24) := by ring
    _ ≤ Real.sqrt x * (625e-13 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg x)
    _ = _ := by rw [show Real.sqrt x * (625e-13 * Real.sqrt x) =
      625e-13 * (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt hxpos.le]

open Filter Finset MeasureTheory
open scoped Topology


def centeredPrimeReciprocals (x : ℝ) : ℝ :=
  (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
    Real.log (Real.log x)

private def thetaEnvelopePrimitive (δ x : ℝ) : ℝ :=
  -(δ / Real.log x + δ / (2 * (Real.log x) ^ 2))

private theorem thetaEnvelopePrimitive_hasDerivAt {δ t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (thetaEnvelopePrimitive δ)
      (δ * t / Real.log t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hlog := Real.hasDerivAt_log ht0
  have h₁ := (hasDerivAt_const t δ).div hlog hlog0
  have h₂ := (hasDerivAt_const t δ).div ((hlog.pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hlog0))
  convert (h₁.add h₂).neg using 1
  · rfl
  · simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [ht0, hlog0]
    ring

private theorem centeredPrimeReciprocals_sub {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    centeredPrimeReciprocals b - centeredPrimeReciprocals a =
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log b) - Real.log (Real.log a)) := by
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hlow : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsplit : (Icc 1 ⌊b⌋₊).filter Nat.Prime =
      (Icc 1 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc, mem_Ioc, mem_union]
    constructor
    · rintro ⟨hp, hpprime⟩
      by_cases hpa : p ≤ ⌊a⌋₊
      · exact Or.inl ⟨⟨hp.1, hpa⟩, hpprime⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hpa, hp.2⟩, hpprime⟩
    · rintro (⟨hp, hpprime⟩ | ⟨hp, hpprime⟩)
      · exact ⟨⟨hp.1, hp.2.trans hfloor⟩, hpprime⟩
      · exact ⟨⟨hlow.trans hp.1.le, hp.2⟩, hpprime⟩
  have hdisj : Disjoint ((Icc 1 ⌊a⌋₊).filter Nat.Prime)
      ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h₁ := (mem_Icc.mp (mem_filter.mp hp₁).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hp₂).1).1
    omega
  simp only [centeredPrimeReciprocals]
  rw [hsplit, sum_union hdisj]
  ring

private theorem theta_eq_mertens_theta (t : ℝ) :
    Chebyshev.theta t = GoldbachMertensSum.theta t := by
  have h : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by
    ext p
    simp [Nat.succ_le_iff]
  simp only [Chebyshev.theta, GoldbachMertensSum.theta, h]

private theorem centeredPrimeReciprocals_finite {a δ : ℝ} (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (htheta : ∀ t ≥ a, |Chebyshev.theta t - t| ≤ δ * t / Real.log t)
    {b : ℝ} (hb : a ≤ b) :
    |centeredPrimeReciprocals b - centeredPrimeReciprocals a| ≤
      δ / Real.log a + 3 * δ / (2 * (Real.log a) ^ 2) + δ / (Real.log b) ^ 2 := by
  have hlog (t : ℝ) (ht : a ≤ t) : 0 < Real.log t :=
    Real.log_pos (by linarith)
  have hendpoint (t : ℝ) (ht : a ≤ t) :
      δ * t / Real.log t / (t * Real.log t) = δ / (Real.log t) ^ 2 := by
    have ht0 : t ≠ 0 := by linarith
    field_simp [ht0, (hlog t ht).ne']
  have hLogCont : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun t ht => by
      have hta := ht.1
      have ht0 : t ≠ 0 := by linarith
      simpa using ht0
  have hCont : ContinuousOn (fun t : ℝ => δ * t / Real.log t) (Set.Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.div hLogCont
      (fun t ht => (hlog t ht.1).ne')
  have hBound := Conjectures.Goldbach.MertensAbelBridge a b
    (fun t : ℝ => δ * t / Real.log t) ha hb hCont
    (fun t ht => by
      change |GoldbachMertensSum.theta t - t| ≤ δ * t / Real.log t
      rw [← theta_eq_mertens_theta]
      exact htheta t ht.1)
  rw [← centeredPrimeReciprocals_sub ha hb, hendpoint b hb, hendpoint a le_rfl] at hBound
  have hDeriv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (thetaEnvelopePrimitive δ)
        (δ * t / Real.log t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
    rw [Set.uIcc_of_le hb] at ht
    exact thetaEnvelopePrimitive_hasDerivAt (ha.trans ht.1)
  have hIntegrable : IntervalIntegrable
      (fun t : ℝ => δ * t / Real.log t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    refine (hCont.mul (hLogCont.add continuousOn_const)).div
      ((continuous_id.pow 2).continuousOn.mul (hLogCont.pow 2)) ?_
    intro t ht
    have hta := ht.1
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (hlog t hta).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIntegrable] at hBound
  have hb0 : thetaEnvelopePrimitive δ b ≤ 0 := by
    unfold thetaEnvelopePrimitive
    have := hlog b hb
    exact neg_nonpos.mpr (by positivity)
  refine hBound.trans ?_
  calc
    _ ≤ δ / (Real.log b) ^ 2 + δ / (Real.log a) ^ 2 - thetaEnvelopePrimitive δ a := by
      linarith only [hb0]
    _ = _ := by unfold thetaEnvelopePrimitive; ring

private theorem tendsto_inv_log_atTop : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

private theorem tendsto_div_log_sq_atTop (δ : ℝ) :
    Tendsto (fun t : ℝ => δ / (Real.log t) ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, inv_pow, div_eq_mul_inv] using
    (tendsto_inv_log_atTop.pow 2).const_mul δ

theorem exists_mertens_limit_of_theta {a δ : ℝ} (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (htheta : ∀ t ≥ a, |Chebyshev.theta t - t| ≤ δ * t / Real.log t) :
    ∃ B : ℝ, Tendsto centeredPrimeReciprocals atTop (𝓝 B) := by
  let P (t : ℝ) := δ / Real.log t + 3 * δ / (2 * (Real.log t) ^ 2)
  let Q (t : ℝ) := δ / (Real.log t) ^ 2
  have hP : Tendsto P atTop (𝓝 0) := by
    have h₁ : Tendsto (fun t => δ / Real.log t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_log_atTop.const_mul δ
    have h₂ : Tendsto (fun t => 3 * δ / (2 * (Real.log t) ^ 2)) atTop (𝓝 0) := by
      simpa only [div_div] using tendsto_div_log_sq_atTop (3 * δ / 2)
    simpa only [P, add_zero] using h₁.add h₂
  have hQ : Tendsto Q atTop (𝓝 0) := tendsto_div_log_sq_atTop δ
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨r, hr⟩ := eventually_atTop.mp <| (eventually_ge_atTop a).and
    ((hP.eventually_lt_const (show 0 < ε / 4 by positivity)).and
      (hQ.eventually_lt_const (show 0 < ε / 4 by positivity)))
  have hra : a ≤ r := (hr r le_rfl).1
  refine ⟨centeredPrimeReciprocals '' Set.Ici r, ?_, ?_⟩
  · change centeredPrimeReciprocals ⁻¹' (centeredPrimeReciprocals '' Set.Ici r) ∈ atTop
    exact (eventually_ge_atTop r).mono fun x hx => ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hclose (t : ℝ) (ht : r ≤ t) :
        |centeredPrimeReciprocals t - centeredPrimeReciprocals r| < ε / 2 := by
      have hfinite : |centeredPrimeReciprocals t - centeredPrimeReciprocals r| ≤ P r + Q t :=
        centeredPrimeReciprocals_finite (ha.trans hra) hδ (fun u hu => htheta u (hra.trans hu)) ht
      exact hfinite.trans_lt (by linarith only [(hr r le_rfl).2.1, (hr t ht).2.2])
    rw [Real.dist_eq]
    calc
      _ ≤ |centeredPrimeReciprocals x - centeredPrimeReciprocals r| +
          |centeredPrimeReciprocals r - centeredPrimeReciprocals y| := abs_sub_le _ _ _
      _ < _ := by
        rw [abs_sub_comm (centeredPrimeReciprocals r) (centeredPrimeReciprocals y)]
        linarith only [hclose x hx, hclose y hy]

theorem mertens_tail_of_theta_and_limit {a δ B : ℝ} (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (htheta : ∀ t ≥ a, |Chebyshev.theta t - t| ≤ δ * t / Real.log t)
    (hB : Tendsto centeredPrimeReciprocals atTop (𝓝 B)) :
    |centeredPrimeReciprocals a - B| ≤ δ / Real.log a + 3 * δ / (2 * (Real.log a) ^ 2) := by
  have hfinite : ∀ᶠ b in atTop,
      |centeredPrimeReciprocals b - centeredPrimeReciprocals a| ≤
        δ / Real.log a + 3 * δ / (2 * (Real.log a) ^ 2) + δ / (Real.log b) ^ 2 :=
    (eventually_ge_atTop a).mono (fun _ hb => centeredPrimeReciprocals_finite ha hδ htheta hb)
  rw [abs_sub_comm]
  exact le_of_tendsto_of_tendsto (hB.sub_const _).abs
    (by simpa only [add_zero] using
      (tendsto_div_log_sq_atTop δ).const_add (δ / Real.log a + 3 * δ / (2 * (Real.log a) ^ 2))) hfinite

open Filter
open scoped Topology


private def primeReciprocalPower (s : ℝ) (p : Nat.Primes) : ℝ :=
  1 / (p.val : ℝ) ^ (1 + s)

private def primeZetaCorrectionTerm (s : ℝ) (p : Nat.Primes) : ℝ :=
  Real.log (1 - primeReciprocalPower s p) + primeReciprocalPower s p

private theorem primeReciprocalPower_mem {s : ℝ} (hs : 0 ≤ s) (p : Nat.Primes) :
    0 ≤ primeReciprocalPower s p ∧ primeReciprocalPower s p ≤ 1 / (p.val : ℝ) ∧
      1 / (p.val : ℝ) ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hpow : (p.val : ℝ) ≤ (p.val : ℝ) ^ (1 + s) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (p.val : ℝ) by linarith) (show 1 ≤ 1 + s by linarith)
  exact ⟨by unfold primeReciprocalPower; positivity,
    one_div_le_one_div_of_le (by linarith) hpow,
    one_div_le_one_div_of_le (by norm_num) hp⟩

private theorem primeZetaCorrectionTerm_bound {s : ℝ} (hs : 0 ≤ s) (p : Nat.Primes) :
    ‖primeZetaCorrectionTerm s p‖ ≤ 2 * ((p.val : ℝ) ^ 2)⁻¹ := by
  let y := primeReciprocalPower s p
  have hy₀ : 0 ≤ y := (primeReciprocalPower_mem hs p).1
  obtain ⟨hy, hp⟩ := (primeReciprocalPower_mem hs p).2
  have hyhalf : y ≤ 1 / 2 := hy.trans hp
  have hy1 : |y| < 1 := by rw [abs_of_nonneg hy₀]; linarith
  have hTaylor := Real.abs_log_sub_add_sum_range_le (x := y) hy1 1
  rw [abs_of_nonneg hy₀] at hTaylor
  have hlog : |Real.log (1 - y) + y| ≤ y ^ 2 / (1 - y) := by
    simpa [Finset.sum_range_one, add_comm] using hTaylor
  rw [Real.norm_eq_abs]
  change |Real.log (1 - y) + y| ≤ _
  calc
    _ ≤ y ^ 2 / (1 - y) := hlog
    _ ≤ 2 * y ^ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - y)).mpr
      nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hyhalf)]
    _ ≤ 2 * (1 / (p.val : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [one_div, inv_pow]

set_option maxHeartbeats 400000 in
private theorem tendsto_primeZetaCorrection_at_zero :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, primeZetaCorrectionTerm s p) (𝓝[>] 0)
      (𝓝 (∑' p : Nat.Primes, (Real.log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ)))) := by
  have hsum : Summable (fun p : Nat.Primes => 2 * ((p.val : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left 2).comp_injective
      Subtype.val_injective
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro p
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hP : ContinuousAt (fun s : ℝ => primeReciprocalPower s p) 0 := by
      unfold primeReciprocalPower
      have hshift : Continuous (fun s : ℝ => 1 + s) := continuous_const.add continuous_id
      have hpow := (Real.continuous_const_rpow (show (p.val : ℝ) ≠ 0 by linarith)).comp hshift
      exact continuousAt_const.div hpow.continuousAt
        ((Real.rpow_pos_of_pos (show (0 : ℝ) < p.val by linarith)) _).ne'
    have hp0 : 1 - primeReciprocalPower 0 p ≠ 0 := by
      have hle := (primeReciprocalPower_mem (le_refl 0) p).2.1.trans
        (primeReciprocalPower_mem (le_refl 0) p).2.2
      linarith
    have hsub : ContinuousAt (fun s : ℝ => 1 - primeReciprocalPower s p) 0 :=
      continuousAt_const.sub hP
    have hlog : ContinuousAt (fun s : ℝ => Real.log (1 - primeReciprocalPower s p)) 0 :=
      (Real.continuousAt_log hp0).comp_of_eq hsub rfl
    have hcont : ContinuousAt (fun s : ℝ => primeZetaCorrectionTerm s p) 0 := hlog.add hP
    simpa only [primeZetaCorrectionTerm, primeReciprocalPower, add_zero, Real.rpow_one] using
      hcont.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact primeZetaCorrectionTerm_bound (Set.mem_Ioi.mp hs).le

private theorem real_zeta_eulerProduct {s : ℝ} (hs : 0 < s) :
    Real.exp (∑' p : Nat.Primes, -Real.log (1 - primeReciprocalPower s p)) =
      ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s) := by
  have hre : 1 < ((1 + s : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using lt_add_of_pos_right 1 hs
  have hterm (p : Nat.Primes) :
      ((-Real.log (1 - primeReciprocalPower s p) : ℝ) : ℂ) =
        -Complex.log (1 - (p.val : ℂ) ^ (-((1 + s : ℝ) : ℂ))) := by
    have hmem := primeReciprocalPower_mem hs.le p
    have hpos : 0 ≤ 1 - primeReciprocalPower s p := by linarith [hmem.2.1.trans hmem.2.2]
    have hpower : (primeReciprocalPower s p : ℂ) = (p.val : ℂ) ^ (-((1 + s : ℝ) : ℂ)) := by
      rw [primeReciprocalPower, one_div, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _),
        Complex.ofReal_natCast, Complex.cpow_neg]
    rw [Complex.ofReal_neg, Complex.ofReal_log hpos, Complex.ofReal_sub, Complex.ofReal_one, hpower]
  apply Complex.ofReal_injective
  calc
    _ = Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - (p.val : ℂ) ^ (-((1 + s : ℝ) : ℂ)))) := by
      rw [Complex.ofReal_exp, Complex.ofReal_tsum]
      rw [tsum_congr hterm]
    _ = riemannZeta ((1 + s : ℝ) : ℂ) := riemannZeta_eulerProduct_exp_log hre
    _ = _ := by
      rw [zeta_eq_tsum_one_div_nat_cpow hre, Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
        Complex.ofReal_natCast]

private theorem prime_zeta_add_log_eq {s : ℝ} (hs : 0 < s) :
    (∑' p : Nat.Primes, primeReciprocalPower s p) + Real.log s =
      Real.log (s * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s)) +
        ∑' p : Nat.Primes, primeZetaCorrectionTerm s p := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + s)) :=
    Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 hs)
  have hp : Summable (primeReciprocalPower s) := hsum.comp_injective Subtype.val_injective
  have hbound : Summable (fun p : Nat.Primes => 2 * ((p.val : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left 2).comp_injective
      Subtype.val_injective
  have hc : Summable (primeZetaCorrectionTerm s) :=
    hbound.of_norm_bounded (primeZetaCorrectionTerm_bound hs.le)
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s)
  have hZ : 0 < Z := by
    rw [show Z = _ from (real_zeta_eulerProduct hs).symm]
    exact Real.exp_pos _
  have heq := congrArg Real.log (real_zeta_eulerProduct hs)
  rw [Real.log_exp] at heq
  have hterm (p : Nat.Primes) :
      -Real.log (1 - primeReciprocalPower s p) = primeReciprocalPower s p - primeZetaCorrectionTerm s p := by
    unfold primeZetaCorrectionTerm
    ring
  rw [tsum_congr hterm, hp.tsum_sub hc] at heq
  change (∑' p : Nat.Primes, primeReciprocalPower s p) + Real.log s =
    Real.log (s * Z) + ∑' p : Nat.Primes, primeZetaCorrectionTerm s p
  rw [Real.log_mul hs.ne' hZ.ne']
  linarith only [heq]

theorem tendsto_prime_zeta_add_log_at_zero :
    Tendsto (fun s : ℝ => (∑' p : Nat.Primes, 1 / (p.val : ℝ) ^ (1 + s)) + Real.log s)
      (𝓝[>] 0) (𝓝 (∑' p : Nat.Primes, (Real.log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ)))) := by
  have hcont : Continuous (fun s : ℝ => 1 + s) := continuous_const.add continuous_id
  have hshift : Tendsto (fun s : ℝ => 1 + s) (𝓝[>] 0) (𝓝[>] 1) := by
    have h' : ContinuousWithinAt (fun s : ℝ => 1 + s) (Set.Ioi 0) 0 := hcont.continuousWithinAt
    simpa only [add_zero] using
      h'.tendsto_nhdsWithin (t := Set.Ioi (1 : ℝ))
        (fun s hs => Set.mem_Ioi.mpr (lt_add_of_pos_right 1 (Set.mem_Ioi.mp hs)))
  have hRes : Tendsto (fun s : ℝ => s * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using tendsto_sub_mul_tsum_nat_rpow.comp hshift
  have hlog : Tendsto (fun s : ℝ => Real.log (s * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hRes
  refine (by simpa only [zero_add] using hlog.add tendsto_primeZetaCorrection_at_zero :
    Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (prime_zeta_add_log_eq (Set.mem_Ioi.mp hs)).symm

open Filter Finset MeasureTheory Set
open scoped Topology


def primeReciprocalPrefix (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private def primeReciprocalKernel (s : ℝ) (p : Nat.Primes) (t : ℝ) : ℝ :=
  (Set.Ici (p.val : ℝ)).indicator (fun t : ℝ => (1 / (p.val : ℝ)) * t ^ (-(1 + s))) t

private theorem primeReciprocalKernel_nonneg (s : ℝ) (p : Nat.Primes) (t : ℝ) :
    0 ≤ primeReciprocalKernel s p t := by
  unfold primeReciprocalKernel
  apply indicator_nonneg
  intro t ht
  have ht0 : 0 ≤ t := (Nat.cast_nonneg p.val).trans ht
  positivity

private theorem integral_primeReciprocalKernel {s : ℝ} (hs : 0 < s) (p : Nat.Primes) :
    (∫ t in Set.Ioi (1 : ℝ), primeReciprocalKernel s p t) =
      (1 / (p.val : ℝ) ^ (1 + s)) / s := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  unfold primeReciprocalKernel
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_left.mpr (fun _ ht => hp.trans_le ht), integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans hp),
    show -(1 + s) + 1 = -s by ring, neg_div_neg_eq,
    Real.rpow_neg (zero_lt_one.trans hp).le, Real.rpow_add (zero_lt_one.trans hp), Real.rpow_one]
  simp only [one_div, mul_inv_rev]
  ring

private theorem tsum_primeReciprocalKernel (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' p : Nat.Primes, primeReciprocalKernel s p t) = primeReciprocalPrefix t * t ^ (-(1 + s)) := by
  let ps := (Finset.Icc 1 ⌊t⌋₊).subtype Nat.Prime
  have hout (p : Nat.Primes) (hp : p ∉ ps) : primeReciprocalKernel s p t = 0 := by
    apply indicator_of_notMem
    intro hle
    apply hp
    exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨p.property.one_lt.le, Nat.le_floor hle⟩)
  rw [tsum_eq_sum hout, primeReciprocalPrefix, ← Finset.sum_subtype_eq_sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  apply indicator_of_mem
  exact (Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp (Finset.mem_subtype.mp hp)).2

theorem prime_zeta_eq_primeReciprocalPrefix_integral {s : ℝ} (hs : 0 < s) :
    (∑' p : Nat.Primes, 1 / (p.val : ℝ) ^ (1 + s)) =
      s * ∫ t in Set.Ioi (1 : ℝ), primeReciprocalPrefix t * t ^ (-(1 + s)) := by
  let μ := volume.restrict (Set.Ioi (1 : ℝ))
  have hKInt (p : Nat.Primes) : Integrable (primeReciprocalKernel s p) μ := by
    unfold primeReciprocalKernel
    apply Integrable.indicator _ measurableSet_Ici
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hsum : Summable (fun p : Nat.Primes => ∫ t, ‖primeReciprocalKernel s p t‖ ∂μ) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (primeReciprocalKernel_nonneg s _ _)]
    change Summable (fun p : Nat.Primes => ∫ t in Set.Ioi (1 : ℝ), primeReciprocalKernel s p t)
    simp_rw [integral_primeReciprocalKernel hs]
    exact ((Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 hs)).div_const s).comp_injective
      Subtype.val_injective
  have hswap := integral_tsum_of_summable_integral_norm hKInt hsum
  change (∑' p : Nat.Primes, ∫ t in Set.Ioi (1 : ℝ), primeReciprocalKernel s p t) = _ at hswap
  simp_rw [integral_primeReciprocalKernel hs] at hswap
  rw [tsum_div_const] at hswap
  rw [mul_comm s]
  apply (div_eq_iff hs.ne').mp
  rw [hswap]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => tsum_primeReciprocalKernel s (by
    have : 1 < t := ht
    linarith)

theorem primeReciprocalPrefix_integrable_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => primeReciprocalPrefix t * t ^ (-(1 + s))) (Set.Ioi 1) := by
  by_contra hNot
  have heq := prime_zeta_eq_primeReciprocalPrefix_integral hs
  rw [integral_undef hNot, mul_zero] at heq
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsum : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ) ^ (1 + s)) :=
    (Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 hs)).comp_injective Subtype.val_injective
  have hp : (0 : ℝ) < 1 / (p.val : ℝ) ^ (1 + s) := by dsimp [p]; positivity
  have hle := hsum.le_tsum p (fun q _ => by positivity)
  linarith

private theorem mul_integral_rpow_tail {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    s * (∫ t in Set.Ioi M, t ^ (-(1 + s))) = M ^ (-s) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hM, show -(1 + s) + 1 = -s by ring,
    neg_div_neg_eq]
  field_simp [hs.ne']

theorem tendsto_mul_integral_rpow_of_tendsto_zero {R : ℝ → ℝ}
    (hR : Tendsto R atTop (𝓝 0))
    (hInt : ∀ s > (0 : ℝ), IntegrableOn (fun t : ℝ => R t * t ^ (-(1 + s))) (Set.Ioi 1)) :
    Tendsto (fun s : ℝ => s * ∫ t in Set.Ioi (1 : ℝ), R t * t ^ (-(1 + s))) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hR (ε / 4) (by positivity))
  let M : ℝ := max m 2
  have hM : 1 < M := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hHead : Set.Ioc 1 M ⊆ Set.Ioi 1 := fun _ h => h.1
  have hTail : Set.Ioi M ⊆ Set.Ioi 1 := fun _ h => hM.trans h
  let A := ∫ t in Set.Ioc 1 M, M ^ 2 * ‖R t * t ^ (-(1 + (1 : ℝ)))‖
  have hA : IntegrableOn (fun t : ℝ => M ^ 2 * ‖R t * t ^ (-(1 + (1 : ℝ)))‖) (Set.Ioc 1 M) :=
    ((hInt 1 one_pos).mono_set hHead).norm.const_mul _
  have hId : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * A < ε / 2 := by
    have hmul : Tendsto (fun s : ℝ => s * A) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hId.mul_const A
    exact hmul.eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin, hSmall] with s hs hsA
  have hs0 : 0 < s := hs
  let K (t : ℝ) : ℝ := R t * t ^ (-(1 + s))
  have hHeadBound : ‖∫ t in Set.Ioc 1 M, K t‖ ≤ A := by
    apply norm_integral_le_of_norm_le hA
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hpow : t ^ (-(1 + s)) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le ht.1.le (show -(1 + s) ≤ 0 by linarith)
    have hscale : 1 ≤ M ^ 2 * t ^ (-(1 + (1 : ℝ))) := by
      rw [show -(1 + (1 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_two,
        ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ ht0.le ht.2 2
    dsimp [K]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      _ ≤ |R t| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ |R t| * (M ^ 2 * t ^ (-(1 + (1 : ℝ)))) := mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
      _ = _ := by ring
  have hTailBound : ‖∫ t in Set.Ioi M, K t‖ ≤ (ε / 4) * ∫ t in Set.Ioi M, t ^ (-(1 + s)) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith) hM0).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (hM0.trans ht).le
    have hnorm := (hm t ((le_max_left _ _).trans ht.le)).le
    rw [Real.dist_eq, sub_zero] at hnorm
    dsimp [K]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg ht0 _)
  have hTailScaled : s * ‖∫ t in Set.Ioi M, K t‖ ≤ ε / 4 := by
    calc
      _ ≤ s * ((ε / 4) * ∫ t in Set.Ioi M, t ^ (-(1 + s))) :=
        mul_le_mul_of_nonneg_left hTailBound hs0.le
      _ = (ε / 4) * M ^ (-s) := by rw [mul_left_comm, mul_integral_rpow_tail hs0 hM0]
      _ ≤ _ := by
        have hpow : M ^ (-s) ≤ 1 := by
          simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hM.le (neg_nonpos.mpr hs0.le)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ε / 4)
  have hsplit : (∫ t in Set.Ioi 1, K t) = (∫ t in Set.Ioc 1 M, K t) + ∫ t in Set.Ioi M, K t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM.le]
    exact setIntegral_union (Set.disjoint_left.mpr (fun _ ht₁ ht₂ => ht₂.not_ge ht₁.2))
      measurableSet_Ioi ((hInt s hs0).mono_set hHead) ((hInt s hs0).mono_set hTail)
  change dist (s * (∫ t in Set.Ioi 1, K t)) 0 < ε
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hs0.le, hsplit]
  calc
    _ ≤ s * (‖∫ t in Set.Ioc 1 M, K t‖ + ‖∫ t in Set.Ioi M, K t‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hs0.le
    _ ≤ s * A + ε / 4 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hHeadBound hs0.le) hTailScaled
    _ < ε := by linarith

theorem tendsto_prime_zeta_add_log_of_prefix_limit {B : ℝ}
    (hB : Tendsto (fun t => primeReciprocalPrefix t - Real.log (Real.log t)) atTop (𝓝 B)) :
    Tendsto (fun s : ℝ => (∑' p : Nat.Primes, 1 / (p.val : ℝ) ^ (1 + s)) + Real.log s)
      (𝓝[>] 0) (𝓝 (B - Real.eulerMascheroniConstant)) := by
  let R (t : ℝ) := primeReciprocalPrefix t - Real.log (Real.log t) - B
  have hR : Tendsto R atTop (𝓝 0) := by simpa only [R, sub_self] using hB.sub_const B
  have hP (s : ℝ) (hs : 0 < s) := primeReciprocalPrefix_integrable_rpow hs
  have hL (s : ℝ) (hs : 0 < s) :=
    Real.integrableOn_log_log_mul_rpow (lt_add_of_pos_right 1 hs)
  have hC (s : ℝ) (hs : 0 < s) : IntegrableOn (fun t : ℝ => B * t ^ (-(1 + s))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul B
  have hInt (s : ℝ) (hs : 0 < s) : IntegrableOn (fun t : ℝ => R t * t ^ (-(1 + s))) (Set.Ioi 1) := by
    refine (((hP s hs).sub (hL s hs)).sub (hC s hs)).congr_fun ?_ measurableSet_Ioi
    intro t _
    simp only [R, sub_mul, Pi.sub_apply]
  have hlim := tendsto_mul_integral_rpow_of_tendsto_zero hR hInt
  have hshift : Tendsto (fun s : ℝ => (B - Real.eulerMascheroniConstant) +
      s * ∫ t in Set.Ioi (1 : ℝ), R t * t ^ (-(1 + s))) (𝓝[>] 0) (𝓝 (B - Real.eulerMascheroniConstant)) := by
    simpa only [add_zero] using hlim.const_add (B - Real.eulerMascheroniConstant)
  refine hshift.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hPZ := prime_zeta_eq_primeReciprocalPrefix_integral hs0
  have hCInt : s * (∫ t in Set.Ioi (1 : ℝ), B * t ^ (-(1 + s))) = B := by
    rw [integral_const_mul, mul_left_comm, mul_integral_rpow_tail hs0 one_pos, Real.one_rpow, mul_one]
  have hGamma := Real.deriv_Gamma_one_eq_integral_log_log (lt_add_of_pos_right 1 hs0)
  rw [Real.hasDerivAt_Gamma_one.deriv, add_sub_cancel_left] at hGamma
  have hRInt : (∫ t in Set.Ioi (1 : ℝ), R t * t ^ (-(1 + s))) =
      (∫ t in Set.Ioi (1 : ℝ), primeReciprocalPrefix t * t ^ (-(1 + s))) -
        (∫ t in Set.Ioi (1 : ℝ), Real.log (Real.log t) * t ^ (-(1 + s))) -
        (∫ t in Set.Ioi (1 : ℝ), B * t ^ (-(1 + s))) := by
    simp only [R, sub_mul]
    change (∫ t in Set.Ioi (1 : ℝ),
      ((fun t : ℝ => primeReciprocalPrefix t * t ^ (-(1 + s))) -
        (fun t : ℝ => Real.log (Real.log t) * t ^ (-(1 + s)))) t - B * t ^ (-(1 + s))) = _
    rw [integral_sub ((hP s hs0).sub (hL s hs0)) (hC s hs0)]
    exact congrArg (fun v : ℝ => v - ∫ t in Set.Ioi (1 : ℝ), B * t ^ (-(1 + s)))
      (integral_sub (hP s hs0) (hL s hs0))
  rw [hRInt, mul_sub, mul_sub, hCInt, hPZ]
  linarith only [hGamma]

open Filter
open scoped Topology


def meisselMertensConstant : ℝ := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ))

theorem tendsto_centered_primeReciprocals_meisselMertens_of_theta {a δ : ℝ}
    (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (htheta : ∀ t ≥ a, |Chebyshev.theta t - t| ≤ δ * t / Real.log t) :
    Tendsto centeredPrimeReciprocals atTop (𝓝 meisselMertensConstant) := by
  obtain ⟨B, hB⟩ := exists_mertens_limit_of_theta ha hδ htheta
  have hB' : Tendsto (fun t => primeReciprocalPrefix t - Real.log (Real.log t)) atTop (𝓝 B) := hB
  have heq := tendsto_nhds_unique (tendsto_prime_zeta_add_log_of_prefix_limit hB')
    tendsto_prime_zeta_add_log_at_zero
  have hB_eq : B = meisselMertensConstant := by unfold meisselMertensConstant; linarith only [heq]
  rwa [← hB_eq]

open Filter Finset
open scoped Topology


theorem mertens_anchor_100_of_rh_and_schoenfeld
    (hRH : RiemannHypothesis)
    (schoenfeld : (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
      ∀ x : ℝ, 73.2 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
          Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∑ p ∈ (Finset.Ioc 0 ⌊Real.exp 100⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 100 + meisselMertensConstant + 1e-8 := by
  have hx : 2 ≤ Real.exp 100 := by linarith [Real.add_one_le_exp 100]
  have hθ := theta_tail_100_of_rh_and_schoenfeld hRH schoenfeld
  have hB := tendsto_centered_primeReciprocals_meisselMertens_of_theta hx (by norm_num) hθ
  have hBound := (abs_le.mp (mertens_tail_of_theta_and_limit hx (by norm_num) hθ hB)).2
  unfold centeredPrimeReciprocals at hBound
  rw [Real.log_exp] at hBound
  have hRange : Finset.Ioc 0 ⌊Real.exp 100⌋₊ = Finset.Icc 1 ⌊Real.exp 100⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  rw [hRange]
  have herror : (625e-13 : ℝ) / 100 + 3 * 625e-13 / (2 * (100 : ℝ) ^ 2) ≤ 1e-8 := by norm_num
  linarith only [hBound, herror]

end
end RhMertensAnchor

theorem Conjectures.Cuts.Task411cc394b6c3ac4eeb5146b9 : (∑ x1 ∈ Finset.Ioc (0 : ℕ) ⌊Real.exp (100 : ℝ)⌋₊ with Nat.Prime x1, (1 : ℝ) / (↑x1 : ℝ) ≤ Real.log (100 : ℝ) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) + 1e-8) :=
  RhMertensAnchor.mertens_anchor_100_of_rh_and_schoenfeld riemannHypothesis Conjectures.Goldbach.RhSchoenfeldPsi
