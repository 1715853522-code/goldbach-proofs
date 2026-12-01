import Mathlib
import Main

namespace LiLiuRefute

/-!
Refutation of the deep fourth moment statement.

The statement asks for a bound `C * X ^ (5 / 2) * (log X) ^ 100` for the integral over `[0, 1]` of the
fourth power of the weighted exponential sum over primes, restricted to the complement of the major arcs.
The major arcs of the statement only use fractions `a / q` with `a < q`, so the fraction `1 / 1` is missing
and no arc covers the points just below `t = 1`.  For `t` in `[1 - 1 / (12 X), 1]` every term of the sum has
real part at least half its coefficient, so the norm of the sum is at least `X / 8` by the Chebyshev bounds,
and the integral is at least `X ^ 3 / 49152`.  This beats any bound of the shape `C * X ^ 2 * (log X) ^ 100`
(the exponent `5 / 2` of the statement is a quotient of natural numbers, equal to `2`).  The hypothesis on
the zeros is true for `Θ = 1 / 2` by `LFunction_eq_zero_re`.
-/

open MeasureTheory Set Filter

/-- The major arcs of the statement. -/
def arcs (X : ℕ) (κ : ℝ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))}

/-- The weighted exponential sum over primes of the statement. -/
noncomputable def expSum (w : ℝ → ℝ) (X : ℕ) (u : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((Real.log (p : ℝ) : ℂ) * (w ((p : ℝ) / (X : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * (p : ℝ) * u : ℝ) : ℂ) * Complex.I))

/-- The sum of the coefficients of the exponential sum. -/
noncomputable def coeffSum (w : ℝ → ℝ) (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ))

/-! The sum is large just below `t = 1`. -/

/-- For `u` in `[1 - 1 / (12 X), 1]` and `1 ≤ p ≤ X` the cosine of `2 π p u` is at least `1 / 2`. -/
lemma cos_ge_half {X p : ℕ} (hp1 : 1 ≤ p) (hpX : p ≤ X) {u : ℝ}
    (hu1 : 1 - 1 / (12 * (X : ℝ)) ≤ u) (hu2 : u ≤ 1) :
    1 / 2 ≤ Real.cos (2 * Real.pi * (p : ℝ) * u) := by
  have hX0 : 0 < X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX0
  have hpXr : (p : ℝ) ≤ X := by exact_mod_cast hpX
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1u0 : 0 ≤ 1 - u := by linarith
  have h1u : 1 - u ≤ 1 / (12 * (X : ℝ)) := by linarith
  have e : 2 * Real.pi * (p : ℝ) * u
      = (p : ℝ) * (2 * Real.pi) - 2 * Real.pi * ((p : ℝ) * (1 - u)) := by ring
  have hprod : (p : ℝ) * (1 - u) ≤ 1 / 12 := by
    have h := mul_le_mul hpXr h1u h1u0 hXpos.le
    have e2 : (X : ℝ) * (1 / (12 * (X : ℝ))) = 1 / 12 := by field_simp
    rw [e2] at h
    exact h
  have hprod0 : 0 ≤ (p : ℝ) * (1 - u) := mul_nonneg hp0 h1u0
  rw [e, Real.cos_nat_mul_two_pi_sub, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · linarith
  · have h := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith

/-- The real part of one term of the exponential sum. -/
lemma re_term (a b θ : ℝ) :
    ((a : ℂ) * (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = a * b * Real.cos θ := by
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- For `u` in `[1 - 1 / (12 X), 1]` the norm of the exponential sum is at least half the sum of its
coefficients. -/
lemma half_coeffSum_le_norm (w : ℝ → ℝ) (hw0 : ∀ u, 0 ≤ w u) {X : ℕ} {u : ℝ}
    (hu1 : 1 - 1 / (12 * (X : ℝ)) ≤ u) (hu2 : u ≤ 1) :
    1 / 2 * coeffSum w X ≤ ‖expSum w X u‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold coeffSum expSum
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [re_term]
  have hc := cos_ge_half hp.1.1 hp.1.2 hu1 hu2
  have hnn : 0 ≤ Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ)) :=
    mul_nonneg (Real.log_natCast_nonneg p) (hw0 _)
  calc 1 / 2 * (Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ)))
      = Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ)) * (1 / 2) := by ring
    _ ≤ Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ)) * Real.cos (2 * Real.pi * (p : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hc hnn

/-! Chebyshev bounds. -/

/-- The sum of the coefficients is at least `θ (7 X / 8) - θ (X / 8)`. -/
lemma theta_diff_le_coeffSum (w : ℝ → ℝ) (hw0 : ∀ u, 0 ≤ w u)
    (hone : ∀ u : ℝ, 1 / 8 ≤ u → u ≤ 7 / 8 → w u = 1) {X : ℕ} (hX : 1 ≤ X) :
    Chebyshev.theta (7 * (X : ℝ) / 8) - Chebyshev.theta ((X : ℝ) / 8) ≤ coeffSum w X := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have h7 : (0 : ℝ) ≤ 7 * (X : ℝ) / 8 := by positivity
  have h1 : (0 : ℝ) ≤ (X : ℝ) / 8 := by positivity
  have hsub : (Finset.Ioc 0 ⌊(X : ℝ) / 8⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊7 * (X : ℝ) / 8⌋₊).filter Nat.Prime := by
    apply Finset.filter_subset_filter
    apply Finset.Ioc_subset_Ioc_right
    apply Nat.floor_le_floor
    linarith
  have hsub2 : (Finset.Ioc 0 ⌊7 * (X : ℝ) / 8⌋₊).filter Nat.Prime \
      (Finset.Ioc 0 ⌊(X : ℝ) / 8⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp7 : (p : ℝ) ≤ 7 * (X : ℝ) / 8 := (Nat.le_floor_iff h7).mp hp.1.1.2
    have hpX : (p : ℝ) ≤ X := by linarith
    have hpX' : p ≤ X := by exact_mod_cast hpX
    exact ⟨⟨by omega, hpX'⟩, hp.1.2⟩
  unfold Chebyshev.theta coeffSum
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub2 ?_)
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp7 : (p : ℝ) ≤ 7 * (X : ℝ) / 8 := (Nat.le_floor_iff h7).mp hp.1.1.2
    have hlt : ⌊(X : ℝ) / 8⌋₊ < p := by
      by_contra hcon
      exact hp.2 ⟨⟨hp.1.1.1, not_lt.mp hcon⟩, hp.1.2⟩
    have hp1 : (X : ℝ) / 8 < p := (Nat.floor_lt h1).mp hlt
    have hw1 : w ((p : ℝ) / (X : ℝ)) = 1 := by
      apply hone
      · rw [le_div_iff₀ hXpos]; linarith
      · rw [div_le_iff₀ hXpos]; linarith
    rw [hw1, mul_one]
  · intro p _ _
    exact mul_nonneg (Real.log_natCast_nonneg p) (hw0 _)

/-- An explicit Chebyshev lower bound for the primes between `x / 7` and `x`. -/
lemma theta_lower_real {x : ℝ} (hx : 2560000 ≤ x) :
    2 * x / 7 ≤ Chebyshev.theta x - Chebyshev.theta (x / 7) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  obtain ⟨r, hr0, hr2, hr4⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = √x ∧ r ^ 4 = x := by
    refine ⟨√(√x), Real.sqrt_nonneg _, Real.sq_sqrt (Real.sqrt_nonneg x), ?_⟩
    calc √(√x) ^ 4 = (√(√x) ^ 2) ^ 2 := by ring
      _ = (√x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt hx0
  have hr40 : 40 ≤ r := by
    by_contra hcon
    have hlt : r < 40 := not_le.mp hcon
    have h := pow_lt_pow_left₀ hlt hr0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hr4] at h
    norm_num at h
    linarith
  have hrpos : 0 < r := by linarith
  have hL1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
  have hlogx : Real.log x = 4 * Real.log r := by
    rw [← hr4, Real.log_pow]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogx2 : Real.log (x + 2) ≤ Real.log 2 + 4 * Real.log r := by
    rw [← hlogx, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h1 : (x - 1) * Real.log 2 - Real.log (x + 2) - 2 * r ^ 2 * (4 * Real.log r)
      ≤ Chebyshev.theta x := by
    have h := Chebyshev.theta_ge' (x := x) (by linarith)
    rwa [← hr2, hlogx] at h
  have h2 : Chebyshev.theta (x / 7) ≤ 2 * Real.log 2 * (x / 7) := by
    have h := Chebyshev.theta_le_log4_mul_x (x := x / 7) (by positivity)
    rwa [hlog4] at h
  have hb : 2 * r ^ 2 * (4 * Real.log r) ≤ 8 * r ^ 3 := by
    have hle : Real.log r ≤ r := by linarith
    have h := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 8 * r ^ 2)
    linarith
  have k1 : 40 * r ^ 3 ≤ r ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hr40 (pow_nonneg hr0 3)
    linarith
  have k2 : 1600 * r ≤ r ^ 3 := by
    have h := mul_le_mul hr40 hr40 (by norm_num) hr0
    have h' := mul_le_mul_of_nonneg_right h hr0
    linarith
  have hLx : 0.6931471803 * x ≤ Real.log 2 * x := mul_le_mul_of_nonneg_right hL1.le hx0
  linarith

/-- For large `X` the primes between `X / 8` and `7 X / 8` have total logarithm at least `X / 4`. -/
lemma theta_lower {X : ℕ} (hX : 3000000 ≤ X) :
    (X : ℝ) / 4 ≤ Chebyshev.theta (7 * (X : ℝ) / 8) - Chebyshev.theta ((X : ℝ) / 8) := by
  have hXr : (3000000 : ℝ) ≤ X := by exact_mod_cast hX
  have h := theta_lower_real (x := 7 * (X : ℝ) / 8) (by linarith)
  have e1 : 7 * (X : ℝ) / 8 / 7 = (X : ℝ) / 8 := by ring
  rw [e1] at h
  linarith

/-! The points just below `t = 1` are outside the major arcs. -/

/-- No major arc contains a point `t ≥ 1 - 1 / (12 X)`: the fraction `1 / 1` is not used. -/
lemma not_mem_arcs {X : ℕ} (hX : 4 ≤ X) {κ : ℝ} (hκ : κ ≤ 1 / 2) {t : ℝ}
    (ht : 1 - 1 / (12 * (X : ℝ)) ≤ t) : t ∉ arcs X κ := by
  intro hmem
  simp only [arcs, Set.mem_ofPred_eq] at hmem
  obtain ⟨q, a, hq1, hqX, haq, -, habs⟩ := hmem
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have haq' : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
  have hy : (X : ℝ) ^ κ ≤ (X : ℝ) / 2 := by
    have h1 : (X : ℝ) ^ κ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hκ
    rw [← Real.sqrt_eq_rpow] at h1
    have hs0 : 0 ≤ √(X : ℝ) := Real.sqrt_nonneg _
    have hs2 : √(X : ℝ) * √(X : ℝ) = X := Real.mul_self_sqrt hXpos.le
    have hs : 2 ≤ √(X : ℝ) := by nlinarith
    nlinarith
  have h1 : t - (a : ℝ) / q ≤ (X : ℝ) ^ κ / ((q : ℝ) * X) := (le_abs_self _).trans habs
  have hqX0 : (0 : ℝ) < (q : ℝ) * X := mul_pos hq0 hXpos
  rw [le_div_iff₀ hqX0] at h1
  have e1 : (t - (a : ℝ) / q) * ((q : ℝ) * X) = t * ((q : ℝ) * X) - a * X := by field_simp
  have e3 : (1 - 1 / (12 * (X : ℝ))) * ((q : ℝ) * X) = q * X - q / 12 := by field_simp
  rw [e1] at h1
  have h2 := mul_le_mul_of_nonneg_right ht hqX0.le
  rw [e3] at h2
  have h3 : (a : ℝ) * X ≤ (q - 1) * X := mul_le_mul_of_nonneg_right (by linarith) hXpos.le
  linarith

/-! Measurability and integrability. -/

/-- The set of major arcs is measurable. -/
lemma measurableSet_arcs (X : ℕ) (κ : ℝ) : MeasurableSet (arcs X κ) := by
  have e : arcs X κ = ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))} := by
    ext t
    simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hc : 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧ Nat.Coprime a q
  · have e2 : {t : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))}
        = {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩⟩
    rw [e2]
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · have e2 : {t : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [e2]
    exact MeasurableSet.empty

/-- The fourth power of the norm of the exponential sum is continuous. -/
lemma continuous_expSum (w : ℝ → ℝ) (X : ℕ) : Continuous (fun u : ℝ => ‖expSum w X u‖ ^ 4) := by
  unfold expSum
  fun_prop

/-- The indicator of a measurable set times a continuous function is interval integrable. -/
lemma intervalIntegrable_indicator {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ} (hs : MeasurableSet s)
    (a b : ℝ) : IntervalIntegrable (s.indicator f) volume a b :=
  ⟨(hf.intervalIntegrable a b).1.indicator hs, (hf.intervalIntegrable a b).2.indicator hs⟩

/-! The lower bound for the integral. -/

/-- For large `X` the integral of the statement is at least `X ^ 3 / 49152`. -/
lemma integral_lower (w : ℝ → ℝ) (hw0 : ∀ u, 0 ≤ w u)
    (hone : ∀ u : ℝ, 1 / 8 ≤ u → u ≤ 7 / 8 → w u = 1) {κ : ℝ} (hκ : κ ≤ 1 / 2)
    {X : ℕ} (hX : 3000000 ≤ X) :
    (X : ℝ) ^ 3 / 49152 ≤
      ∫ t in (0 : ℝ)..1, (arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4) t := by
  have hXr : (3000000 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hgi : ∀ a b : ℝ, IntervalIntegrable
      ((arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4)) volume a b :=
    intervalIntegrable_indicator (continuous_expSum w X) (measurableSet_arcs X κ).compl
  have hg0 : ∀ t, 0 ≤ (arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4) t :=
    fun t => Set.indicator_nonneg (fun u _ => by positivity) t
  have hδ1 : 1 / (12 * (X : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hδ0 : 0 < 1 / (12 * (X : ℝ)) := by positivity
  have hpt : ∀ t ∈ Set.Icc (1 - 1 / (12 * (X : ℝ))) 1,
      ((X : ℝ) / 8) ^ 4 ≤ (arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4) t := by
    intro t ht
    have hmem : t ∈ (arcs X κ)ᶜ := not_mem_arcs (by omega) hκ ht.1
    rw [Set.indicator_of_mem hmem]
    have h1 := half_coeffSum_le_norm w hw0 ht.1 ht.2
    have h2 := theta_diff_le_coeffSum w hw0 hone (by omega : 1 ≤ X)
    have h3 := theta_lower hX
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hgi 0 (1 - 1 / (12 * (X : ℝ)))) (hgi (1 - 1 / (12 * (X : ℝ))) 1)
  have hfirst : 0 ≤ ∫ t in (0 : ℝ)..(1 - 1 / (12 * (X : ℝ))),
      (arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4) t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
  have hsecond : ∫ _t in (1 - 1 / (12 * (X : ℝ)))..1, ((X : ℝ) / 8) ^ 4 ≤
      ∫ t in (1 - 1 / (12 * (X : ℝ)))..1,
        (arcs X κ)ᶜ.indicator (fun u : ℝ => ‖expSum w X u‖ ^ 4) t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hgi _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond
  have e : (1 - (1 - 1 / (12 * (X : ℝ)))) * ((X : ℝ) / 8) ^ 4 = (X : ℝ) ^ 3 / 49152 := by
    field_simp
    ring
  rw [e] at hsecond
  linarith

/-! Growth. -/

/-- The upper bound of the statement is eventually smaller than `X ^ 3 / 49152`. -/
lemma growth (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ¬ ((X : ℝ) ^ 3 / 49152 ≤ C * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 100) := by
  have hc : (0 : ℝ) < 1 / (98304 * C) := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 100)).def hc
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  filter_upwards [h2, eventually_gt_atTop 0] with X hX hX0
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX0
  simp only [id, Real.norm_eq_abs] at hX
  have hlog : Real.log (X : ℝ) ^ 100 ≤ 1 / (98304 * C) * X := by
    calc Real.log (X : ℝ) ^ 100 ≤ |Real.log (X : ℝ) ^ 100| := le_abs_self _
      _ ≤ 1 / (98304 * C) * |(X : ℝ)| := hX
      _ = 1 / (98304 * C) * X := by rw [abs_of_pos hXpos]
  have hX3 : (0 : ℝ) < (X : ℝ) ^ 3 := by positivity
  rw [not_le]
  calc C * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 100
      ≤ C * (X : ℝ) ^ 2 * (1 / (98304 * C) * X) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (X : ℝ) ^ 3 / 98304 := by
        field_simp
    _ < (X : ℝ) ^ 3 / 49152 := by linarith

end LiLiuRefute

theorem Conjectures.Cuts.Refute250639fe65c8ed79e5b09821 : ¬ (by
  classical
  exact ∀ Θ : ℝ, 1 / 2 ≤ Θ → Θ < 11 / 12 →
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), χ.IsPrimitive → 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re ≤ Θ) →
    ∃ w : ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ j w) ∧
      (∀ u : ℝ, 0 ≤ w u ∧ w u ≤ 1) ∧
      (∀ u : ℝ, w u ≠ 0 → 0 < u ∧ u < 1) ∧
      (∀ u : ℝ, 1 / 8 ≤ u → u ≤ 7 / 8 → w u = 1) ∧
      (∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ j : ℕ, ∀ v : ℝ, |iteratedDeriv j (fun t : ℝ => w (Real.exp t)) v| ≤ C₀ * C₁ ^ j * ((Nat.factorial j : ℝ) ^ 2)) ∧
      ∃ κ : ℝ, 4 / 9 < κ ∧ κ < 9 / 20 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        let arcs : Set ℝ := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))}
        intervalIntegral (fun t : ℝ => arcsᶜ.indicator (fun u : ℝ => ‖(∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((Real.log (p : ℝ) : ℂ) * (w ((p : ℝ) / (X : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * (p : ℝ) * u : ℝ) : ℂ) * Complex.I)))‖ ^ 4) t) 0 1 MeasureTheory.volume ≤ C * (X : ℝ) ^ (5 / 2) * (Real.log (X : ℝ)) ^ 100) := by
  intro h
  -- the statement at `Θ = 1 / 2`: the hypothesis on the zeros holds by `LFunction_eq_zero_re`
  obtain ⟨w, -, hw01, -, hone, -, κ, -, hκ2, C, hC, X₀, hX⟩ :=
    h (1 / 2) le_rfl (by norm_num)
      (fun Q _ χ z _ h1 h2 h3 => (LFunction_eq_zero_re Q χ z h1 h2 h3).le)
  -- a large `X` at which the claimed upper bound is below `X ^ 3 / 49152`
  obtain ⟨X, ⟨hXg, hX0⟩, hX3⟩ :=
    (((LiLiuRefute.growth C hC).and (Filter.eventually_ge_atTop X₀)).and
      (Filter.eventually_ge_atTop 3000000)).exists
  have hlow := LiLiuRefute.integral_lower w (fun u => (hw01 u).1) hone
    (by linarith : κ ≤ 1 / 2) hX3
  -- the bound of the statement at `X`; the exponent `5 / 2` is the natural number `2`
  have hup : (∫ t in (0 : ℝ)..1,
      (LiLiuRefute.arcs X κ)ᶜ.indicator (fun u : ℝ => ‖LiLiuRefute.expSum w X u‖ ^ 4) t)
      ≤ C * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 100 := hX X hX0
  exact hXg (hlow.trans hup)
