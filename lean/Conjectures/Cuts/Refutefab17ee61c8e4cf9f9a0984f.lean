import Mathlib

/-!
Refutation of L-erdos-p872 (Erdos Problem 872, Prolonger-first primitive-set game).
Ports the complete formalization of L(n) = o(n) by Om Buddhdev
(https://github.com/xa8zz/erdos-harness, MIT / CC BY 4.0) to v4.36.0
and bridges Erdos872R177.L to the frozen gameLength definition.
-/

-- Module: Erdos872R177.AnalyticDefs
section
namespace Erdos872

def Rough (z : ℝ) (m : ℕ) : Prop :=
  m = 1 ∨ (2 ≤ m ∧ z < (Nat.minFac m : ℝ))

noncomputable def roughUpTo (X z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊X⌋₊ + 1)).filter fun m ↦ 1 ≤ m ∧ Rough z m

def KDense (K : ℝ) (a : ℕ) : Prop :=
  ∀ i : Fin a.primeFactorsList.length,
    (a.primeFactorsList.get i : ℝ) ≤
      K * ((a.primeFactorsList.take i).prod : ℝ)

noncomputable def denseUpTo (K X : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊X⌋₊ + 1)).filter fun a ↦ 1 ≤ a ∧ KDense K a

noncomputable def c0 : ℝ := 1 / Real.log 2

noncomputable def kappa : ℝ := c0 * Real.log c0 - c0 + 1

def PrefixGood (K : ℝ) (xs : List ℕ) (j : ℕ) : Prop :=
  ∃ hj : j ≤ xs.length, ∀ i : Fin j,
    (xs.get ⟨i, i.isLt.trans_le hj⟩ : ℝ) ≤
      K * ((xs.take i).prod : ℝ)

noncomputable def jK (K : ℝ) (x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (PrefixGood K x.primeFactorsList) x.primeFactorsList.length

noncomputable def aK (K : ℝ) (x : ℕ) : ℕ :=
  (x.primeFactorsList.take (jK K x)).prod

noncomputable def exceptionalSet
    (K : ℝ) (A : ℕ) (delta gamma : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact insert 1 <| (Finset.range (N + 1)).filter fun x ↦
    2 ≤ x ∧
      ((x : ℝ) ≤ delta * (N : ℝ) ∨
       aK K x ≤ A ∨
       (N : ℝ) ^ gamma < (aK K x : ℝ))

end Erdos872
end

-- Module: Erdos872R177.A3.PrimeReciprocal
section
namespace Erdos872.A3

open Filter Finset MeasureTheory Real
open scoped Nat.Prime Topology

noncomputable def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 ⌊x⌋₊ with p.Prime, (p : ℝ)⁻¹

private theorem sum_primeIndicator (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (if k.Prime then (1 : ℝ) else 0) = Nat.primeCounting n := by
  rw [← Nat.range_succ_eq_Icc_zero]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

theorem primeReciprocalSum_eq {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum x =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / x +
        ∫ t in Set.Ioc 2 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun y : ℝ ↦ y⁻¹) t := by
    intro t ht
    fun_prop (disch := linarith [ht.1])
  have hint : IntegrableOn (deriv (fun y : ℝ ↦ y⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hderiv : deriv (fun y : ℝ ↦ y⁻¹) = fun y ↦ -(y ^ 2)⁻¹ := by
      funext y
      exact deriv_inv
    rw [hderiv]
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg
  have habel := sum_mul_eq_sub_sub_integral_mul c (a := (2 : ℝ)) (b := x)
    (by norm_num) hx hdiff hint
  rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num] at habel
  simp only [c, sum_primeIndicator] at habel
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  rw [primeReciprocalSum, Finset.Icc_eq_cons_Ioc hfloor, Finset.sum_filter,
    Finset.sum_cons]
  simp only [Nat.prime_two, ↓reduceIte, Nat.cast_ofNat]
  have habel' :
      (∑ k ∈ Finset.Ioc 2 ⌊x⌋₊, if k.Prime then (k : ℝ)⁻¹ else 0) =
        x⁻¹ * (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          2⁻¹ * (Nat.primeCounting 2 : ℝ) -
            ∫ t in Set.Ioc 2 x,
              deriv (fun y : ℝ ↦ y⁻¹) t * (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    simpa [c, mul_ite] using habel
  rw [habel']
  have hintegral :
      (∫ t in Set.Ioc 2 x,
          deriv (fun y : ℝ ↦ y⁻¹) t * (Nat.primeCounting ⌊t⌋₊ : ℝ)) =
        -(∫ t in Set.Ioc 2 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    rw [deriv_inv]
    ring
  rw [hintegral]
  have hpi2 : Nat.primeCounting 2 = 1 := by decide
  rw [hpi2]
  norm_num
  ring

private theorem integral_one_div_mul_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, 1 / (t * Real.log t)) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.log t)
  let f' : ℝ → ℝ := fun t ↦ 1 / (t * Real.log t)
  have hderiv : Set.EqOn (deriv f) f' (Set.uIcc a b) := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    change deriv (fun y : ℝ ↦ Real.log (Real.log y)) t = 1 / (t * Real.log t)
    convert (Real.hasDerivAt_log ht0).log hlog0 |>.deriv using 1 <;> field
  have hdiff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ((Real.hasDerivAt_log ht0).log hlog0).differentiableAt
  have hcont : ContinuousOn f' (Set.uIcc a b) := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt <| by
      simp only [f']
      exact continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlog0)
  have hf'int : IntervalIntegrable f' MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable hcont
  have hdint : IntervalIntegrable (deriv f) MeasureTheory.volume a b :=
    hf'int.congr (hderiv.symm.mono Set.uIoc_subset_uIcc)
  calc
    (∫ t in a..b, 1 / (t * Real.log t)) = ∫ t in a..b, f' t := by rfl
    _ = ∫ t in a..b, deriv f t :=
      intervalIntegral.integral_congr hderiv.symm
    _ = f b - f a := intervalIntegral.integral_deriv_eq_sub hdiff hdint
    _ = Real.log (Real.log b) - Real.log (Real.log a) := by rfl

private theorem intervalIntegrable_primeCounting_div_sq {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let c : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  have hg : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)
  have h := integrableOn_mul_sum_Icc (a := a) (b := b) (m := 0) c ha.le hg
  simpa only [c, sum_primeIndicator, div_eq_mul_inv, mul_comm] using h

set_option maxHeartbeats 800000 in
theorem eventually_primeReciprocalSum_le {c : ℝ} (hc : Real.log 4 < c) :
    ∀ᶠ x : ℝ in atTop,
      primeReciprocalSum x ≤ c * Real.log (Real.log x) := by
  let d : ℝ := (Real.log 4 + c) / 2
  have h4d : Real.log 4 < d := by dsimp [d]; linarith
  have hdc : d < c := by dsimp [d]; linarith
  have hd0 : 0 < d := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans h4d
  have heps : 0 < d - Real.log 4 := sub_pos.mpr h4d
  obtain ⟨T₀, hT₀⟩ := (eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le heps))
  let T : ℝ := max 3 T₀
  have hT3 : 3 ≤ T := le_max_left _ _
  have hT₀T : T₀ ≤ T := le_max_right _ _
  have hpi : ∀ t : ℝ, T ≤ t →
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ d * t / Real.log t := by
    intro t ht
    simpa [d, add_sub_cancel_right] using hT₀ t (hT₀T.trans ht)
  let F : ℝ → ℝ := fun t ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2
  let D : ℝ := ∫ t in 2..T, F t
  let B : ℝ := d + |D| + |d * Real.log (Real.log T)|
  have hcd0 : 0 < c - d := sub_pos.mpr hdc
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlargeLog : ∀ᶠ x : ℝ in atTop,
      B ≤ (c - d) * Real.log (Real.log x) := by
    have hthreshold := (tendsto_atTop.1 hloglog) (B / (c - d))
    filter_upwards [hthreshold] with x hx
    have := mul_le_mul_of_nonneg_left hx hcd0.le
    rwa [mul_div_cancel₀ B hcd0.ne'] at this
  have hlog3 : 1 < Real.log 3 := by
    exact (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  filter_upwards [eventually_ge_atTop T, hlargeLog] with x hxT hxlarge
  have hx2 : 2 ≤ x := by linarith [hT3]
  have hTx : T ≤ x := hxT
  have h3x : 3 ≤ x := hT3.trans hTx
  have hlogx1 : 1 < Real.log x := hlog3.trans_le <| by
    gcongr
  rw [primeReciprocalSum_eq hx2, ← intervalIntegral.integral_of_le hx2]
  have hFhead : IntervalIntegrable F MeasureTheory.volume 2 T := by
    simpa only [F] using intervalIntegrable_primeCounting_div_sq (by norm_num) (by linarith [hT3])
  have hFtail : IntervalIntegrable F MeasureTheory.volume T x := by
    simpa only [F] using intervalIntegrable_primeCounting_div_sq (by linarith [hT3]) hTx
  rw [← intervalIntegral.integral_add_adjacent_intervals hFhead hFtail]
  have hFint : IntervalIntegrable F MeasureTheory.volume T x := hFtail
  have hGint : IntervalIntegrable (fun t : ℝ ↦ d * (1 / (t * Real.log t)))
      MeasureTheory.volume T x := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul d
    intro t ht
    have ht3 : 3 ≤ t := by
      rw [Set.uIcc_of_le hTx] at ht
      exact hT3.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt <|
      continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlog0)
  have htail : (∫ t in T..x, F t) ≤
      d * (Real.log (Real.log x) - Real.log (Real.log T)) := by
    calc
      (∫ t in T..x, F t) ≤ ∫ t in T..x, d * (1 / (t * Real.log t)) := by
        apply intervalIntegral.integral_mono_on hTx hFint hGint
        intro t ht
        have htT : T ≤ t := ht.1
        have ht3 : 3 ≤ t := hT3.trans htT
        have ht0 : 0 < t := by linarith
        have hlog0 : 0 < Real.log t := Real.log_pos (by linarith)
        dsimp only [F]
        calc
          (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 ≤
              (d * t / Real.log t) / t ^ 2 := by gcongr; exact hpi t htT
          _ = d * (1 / (t * Real.log t)) := by field
      _ = d * (∫ t in T..x, 1 / (t * Real.log t)) := by
        rw [intervalIntegral.integral_const_mul]
      _ = d * (Real.log (Real.log x) - Real.log (Real.log T)) := by
        rw [integral_one_div_mul_log (by linarith [hT3]) (by linarith [hx2, hlogx1])]
  have hterm : (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ d := by
    calc
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ (d * x / Real.log x) / x := by
        gcongr
        exact hpi x hTx
      _ = d / Real.log x := by field_simp
      _ ≤ d := by
        exact (div_le_self hd0.le (le_of_lt hlogx1))
  have hD : D ≤ |D| := le_abs_self D
  have hlogT : -(d * Real.log (Real.log T)) ≤ |d * Real.log (Real.log T)| :=
    neg_le_abs _
  dsimp only [F] at htail
  dsimp only [D, B] at hxlarge hD hlogT
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) / x +
        ((∫ t in 2..T, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) +
          ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
        d + |∫ t in 2..T, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2| +
          d * (Real.log (Real.log x) - Real.log (Real.log T)) := by linarith
    _ ≤ d * Real.log (Real.log x) +
        (d + |∫ t in 2..T, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2| +
          |d * Real.log (Real.log T)|) := by linarith
    _ ≤ c * Real.log (Real.log x) := by nlinarith

end Erdos872.A3
end

-- Module: Erdos872R177.A3.FinitePrimeMoment
section
namespace Erdos872.A3

open Finset Real

noncomputable def localWeight (q : ℝ) (r p n : ℕ) : ℝ :=
  1 + (q - 1) * ∑ j ∈ Finset.range r,
    if p ^ (j + 1) ∣ n then q ^ j else 0

noncomputable def finitePrimeWeight (q : ℝ) (r : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, localWeight q r p n

noncomputable def finiteEulerFactor (q : ℝ) (r p : ℕ) : ℝ :=
  1 + (q - 1) * ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1)

theorem localWeight_mul_of_coprime (q : ℝ) (r m : ℕ) {p d : ℕ}
    (hpd : p.Coprime d) :
    localWeight q r p (d * m) = localWeight q r p m := by
  unfold localWeight
  apply congrArg (fun z : ℝ ↦ 1 + (q - 1) * z)
  apply Finset.sum_congr rfl
  intro j hj
  have hiff : p ^ (j + 1) ∣ d * m ↔ p ^ (j + 1) ∣ m :=
    hpd.pow_left (j + 1) |>.dvd_mul_left
  simp only [hiff]

theorem finitePrimeWeight_mul_of_coprime (q : ℝ) (r m : ℕ) {P : Finset ℕ} {d : ℕ}
    (hd : ∀ p ∈ P, p.Coprime d) :
    finitePrimeWeight q r P (d * m) = finitePrimeWeight q r P m := by
  unfold finitePrimeWeight
  apply Finset.prod_congr rfl
  intro p hp
  exact localWeight_mul_of_coprime q r m (hd p hp)

private theorem sum_multiples_weight
    (f : ℕ → ℝ) {N d : ℕ} (hd : 0 < d) (hf : ∀ m, f (d * m) = f m) :
    ∑ n ∈ Finset.Ioc 0 N with d ∣ n, f n =
      ∑ m ∈ Finset.Ioc 0 (N / d), f m := by
  classical
  refine Finset.sum_bij' (fun n hn ↦ n / d) (fun m hm ↦ d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd,
      Nat.div_le_div_right hn.1.2⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    refine ⟨⟨Nat.mul_pos hd hm.1, ?_⟩, dvd_mul_right d m⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hm.2
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m hm
    change d * m / d = m
    simpa [Nat.mul_comm] using Nat.mul_div_left m hd
  · intro n hn
    rw [← hf (n / d), Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

theorem localWeight_nonneg {q : ℝ} (hq : 1 ≤ q) (r p n : ℕ) :
    0 ≤ localWeight q r p n := by
  unfold localWeight
  have hsum : 0 ≤ ∑ j ∈ Finset.range r,
      if p ^ (j + 1) ∣ n then q ^ j else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> positivity
  nlinarith

theorem finitePrimeWeight_nonneg {q : ℝ} (hq : 1 ≤ q) (r : ℕ) (P : Finset ℕ) (n : ℕ) :
    0 ≤ finitePrimeWeight q r P n := by
  unfold finitePrimeWeight
  exact Finset.prod_nonneg fun p hp ↦ localWeight_nonneg hq r p n

theorem finiteEulerFactor_nonneg {q : ℝ} (hq : 1 ≤ q) (r p : ℕ) :
    0 ≤ finiteEulerFactor q r p := by
  unfold finiteEulerFactor
  have hsum : 0 ≤ ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1) := by
    apply Finset.sum_nonneg
    intro j hj
    positivity
  nlinarith

theorem finitePrimeWeight_insert (q : ℝ) (r n : ℕ) {p : ℕ} {P : Finset ℕ}
    (hp : p ∉ P) :
    finitePrimeWeight q r (insert p P) n =
      localWeight q r p n * finitePrimeWeight q r P n := by
  unfold finitePrimeWeight
  rw [Finset.prod_insert hp]

theorem localWeight_eq_pow_min {q : ℝ} {r p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    localWeight q r p n = q ^ min (n.factorization p) r := by
  unfold localWeight
  simp_rw [hp.pow_dvd_iff_le_factorization hn, ← Nat.lt_iff_add_one_le]
  have hfilter :
      (Finset.range r).filter (fun j ↦ j < n.factorization p) =
        Finset.range (min (n.factorization p) r) := by
    ext j
    simp [and_comm]
  rw [← Finset.sum_filter, hfilter, mul_comm, geom_sum_mul]
  ring

theorem finitePrimeWeight_eq_pow_sum_min {q : ℝ} {r n : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hn : n ≠ 0) :
    finitePrimeWeight q r P n =
      q ^ ∑ p ∈ P, min (n.factorization p) r := by
  unfold finitePrimeWeight
  calc
    (∏ p ∈ P, localWeight q r p n) =
        ∏ p ∈ P, q ^ min (n.factorization p) r := by
          apply Finset.prod_congr rfl
          intro p hp
          exact localWeight_eq_pow_min (hP p hp) hn
    _ = q ^ ∑ p ∈ P, min (n.factorization p) r :=
      Finset.prod_pow_eq_pow_sum P (fun p ↦ min (n.factorization p) r) q

private theorem min_sum_le_sum_min {ι : Type*} (s : Finset ι) (f : ι → ℕ) (r : ℕ) :
    min (∑ i ∈ s, f i) r ≤ ∑ i ∈ s, min (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      omega

theorem le_sum_min_of_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (h : r ≤ ∑ i ∈ s, f i) :
    r ≤ ∑ i ∈ s, min (f i) r := by
  have := min_sum_le_sum_min s f r
  rwa [min_eq_right h] at this

theorem finitePrimeMoment_le {q : ℝ} (hq : 1 ≤ q) (r N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Finset.Ioc 0 N, finitePrimeWeight q r P n ≤
      (N : ℝ) * ∏ p ∈ P, finiteEulerFactor q r p := by
  classical
  induction P using Finset.induction_on generalizing N with
  | empty => simp [finitePrimeWeight]
  | @insert p P hp ih =>
      have hpprime : p.Prime := hP p (Finset.mem_insert_self p P)
      have hPprime : ∀ a ∈ P, a.Prime := by
        intro a ha
        exact hP a (Finset.mem_insert_of_mem ha)
      have hcop : ∀ a ∈ P, a.Coprime p := by
        intro a ha
        exact (Nat.coprime_primes (hPprime a ha) hpprime).2 (ne_of_mem_of_not_mem ha hp)
      let w : ℕ → ℝ := finitePrimeWeight q r P
      let E : ℝ := ∏ a ∈ P, finiteEulerFactor q r a
      have hE0 : 0 ≤ E := by
        dsimp only [E]
        exact Finset.prod_nonneg fun a ha ↦ finiteEulerFactor_nonneg hq r a
      have hdiv (j : ℕ) :
          ∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n =
            ∑ m ∈ Finset.Ioc 0 (N / p ^ (j + 1)), w m := by
        apply sum_multiples_weight w (pow_pos hpprime.pos (j + 1))
        intro m
        apply finitePrimeWeight_mul_of_coprime
        intro a ha
        exact (hcop a ha).pow_right (j + 1)
      have hexpand :
          ∑ n ∈ Finset.Ioc 0 N, finitePrimeWeight q r (insert p P) n =
            (∑ n ∈ Finset.Ioc 0 N, w n) +
              (q - 1) * ∑ j ∈ Finset.range r, q ^ j *
                (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) := by
        have hpoint (n : ℕ) :
            finitePrimeWeight q r (insert p P) n =
              w n + (q - 1) * ∑ j ∈ Finset.range r,
                if p ^ (j + 1) ∣ n then q ^ j * w n else 0 := by
          calc
            finitePrimeWeight q r (insert p P) n =
                (1 + (q - 1) * ∑ j ∈ Finset.range r,
                  if p ^ (j + 1) ∣ n then q ^ j else 0) *
                    finitePrimeWeight q r P n := by
                      rw [finitePrimeWeight_insert q r n hp, localWeight]
            _ = finitePrimeWeight q r P n + (q - 1) *
                  ((∑ j ∈ Finset.range r,
                    if p ^ (j + 1) ∣ n then q ^ j else 0) *
                      finitePrimeWeight q r P n) := by ring
            _ = w n + (q - 1) * ∑ j ∈ Finset.range r,
                  if p ^ (j + 1) ∣ n then q ^ j * w n else 0 := by
                    rw [Finset.sum_mul]
                    simp only [ite_mul, zero_mul, w]
        have hswap :
            ∑ n ∈ Finset.Ioc 0 N, ∑ j ∈ Finset.range r,
                (if p ^ (j + 1) ∣ n then q ^ j * w n else 0) =
              ∑ j ∈ Finset.range r, q ^ j *
                (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_congr rfl (fun n hn ↦ hpoint n), Finset.sum_add_distrib]
        congr 1
        rw [← Finset.mul_sum, hswap]
      rw [hexpand, Finset.prod_insert hp]
      have hbase : (∑ n ∈ Finset.Ioc 0 N, w n) ≤ (N : ℝ) * E := by
        simpa only [w, E] using ih N hPprime
      have htail :
          (q - 1) * ∑ j ∈ Finset.range r, q ^ j *
              (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) ≤
            (N : ℝ) * E * ((q - 1) *
              ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1)) := by
        have hinner (j : ℕ) :
            (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) ≤
              (N : ℝ) * E / (p : ℝ) ^ (j + 1) := by
          rw [hdiv]
          calc
            (∑ m ∈ Finset.Ioc 0 (N / p ^ (j + 1)), w m) ≤
                ((N / p ^ (j + 1) : ℕ) : ℝ) * E := by
                  simpa only [w, E] using ih (N := N / p ^ (j + 1)) hPprime
            _ ≤ ((N : ℝ) / (p ^ (j + 1) : ℕ)) * E := by
                  gcongr
                  exact Nat.cast_div_le
            _ = (N : ℝ) * E / (p : ℝ) ^ (j + 1) := by
                  norm_cast
                  ring
        calc
          (q - 1) * ∑ j ∈ Finset.range r, q ^ j *
              (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) ≤
              (q - 1) * ∑ j ∈ Finset.range r,
                q ^ j * ((N : ℝ) * E / (p : ℝ) ^ (j + 1)) := by
                  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq)
                  apply Finset.sum_le_sum
                  intro j hj
                  exact mul_le_mul_of_nonneg_left (hinner j) (pow_nonneg (zero_le_one.trans hq) j)
          _ = (N : ℝ) * E * ((q - 1) *
                ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1)) := by
                  have hfactor :
                      (∑ j ∈ Finset.range r,
                        q ^ j * ((N : ℝ) * E / (p : ℝ) ^ (j + 1))) =
                        (N : ℝ) * E * ∑ j ∈ Finset.range r,
                          q ^ j / (p : ℝ) ^ (j + 1) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
                  rw [hfactor]
                  ring
      calc
        (∑ n ∈ Finset.Ioc 0 N, w n) +
            (q - 1) * ∑ j ∈ Finset.range r, q ^ j *
              (∑ n ∈ Finset.Ioc 0 N with p ^ (j + 1) ∣ n, w n) ≤
            (N : ℝ) * E + (N : ℝ) * E * ((q - 1) *
              ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1)) := add_le_add hbase htail
        _ = (N : ℝ) * (finiteEulerFactor q r p * E) := by
          rw [finiteEulerFactor]
          ring
        _ = (N : ℝ) * (finiteEulerFactor q r p *
            ∏ x ∈ P, finiteEulerFactor q r x) := by rfl

theorem highSmallOmega_card_mul_pow_le {q : ℝ} (hq : 1 ≤ q) (r N : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (((Finset.Ioc 0 N).filter fun n ↦
        r ≤ ∑ p ∈ P, n.factorization p).card : ℝ) * q ^ r ≤
      (N : ℝ) * ∏ p ∈ P, finiteEulerFactor q r p := by
  classical
  let S := (Finset.Ioc 0 N).filter fun n ↦
    r ≤ ∑ p ∈ P, n.factorization p
  have hpoint : ∀ n ∈ S, q ^ r ≤ finitePrimeWeight q r P n := by
    intro n hn
    have hnmem := Finset.mem_filter.mp hn
    have hnIoc := Finset.mem_Ioc.mp hnmem.1
    have hn0 : n ≠ 0 := Nat.ne_of_gt hnIoc.1
    have hmin : r ≤ ∑ p ∈ P, min (n.factorization p) r :=
      le_sum_min_of_le_sum P (fun p ↦ n.factorization p) hnmem.2
    rw [finitePrimeWeight_eq_pow_sum_min hP hn0]
    gcongr
  calc
    (S.card : ℝ) * q ^ r = ∑ n ∈ S, q ^ r := by simp
    _ ≤ ∑ n ∈ S, finitePrimeWeight q r P n := by
      apply Finset.sum_le_sum
      exact hpoint
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, finitePrimeWeight q r P n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn hnot
      exact finitePrimeWeight_nonneg hq r P n
    _ ≤ (N : ℝ) * ∏ p ∈ P, finiteEulerFactor q r p :=
      finitePrimeMoment_le hq r N P hP

theorem finiteEulerFactor_le {q : ℝ} (hq : 1 ≤ q) (r : ℕ) {p : ℕ}
    (hqp : q < p) :
    finiteEulerFactor q r p ≤ 1 + (q - 1) / ((p : ℝ) - q) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (zero_le_one.trans hq) hqp
  have hx0 : 0 ≤ q / (p : ℝ) := div_nonneg (zero_le_one.trans hq) hp0.le
  have hx1 : q / (p : ℝ) < 1 := (div_lt_one hp0).mpr hqp
  have hgeom :
      ∑ j ∈ Finset.range r, (q / (p : ℝ)) ^ j ≤ (1 - q / (p : ℝ))⁻¹ :=
    calc
      (∑ j ∈ Finset.range r, (q / (p : ℝ)) ^ j) =
          ∑ j ∈ Finset.Ico 0 r, (q / (p : ℝ)) ^ j := by
            rw [Finset.range_eq_Ico]
      _ ≤ (q / (p : ℝ)) ^ 0 / (1 - q / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hx0 hx1
      _ = (1 - q / (p : ℝ))⁻¹ := by simp [div_eq_mul_inv]
  have hsum :
      ∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1) ≤
        1 / ((p : ℝ) - q) := by
    calc
      (∑ j ∈ Finset.range r, q ^ j / (p : ℝ) ^ (j + 1)) =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range r, (q / (p : ℝ)) ^ j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [div_pow]
            field_simp
            simp [pow_succ, mul_comm]
      _ ≤ (1 / (p : ℝ)) * (1 - q / (p : ℝ))⁻¹ := by
            gcongr
      _ = 1 / ((p : ℝ) - q) := by field_simp
  unfold finiteEulerFactor
  simpa [add_comm, div_eq_mul_inv] using add_le_add_left (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq)) 1

theorem finiteEulerProduct_le_exp {q : ℝ} (hq : 1 ≤ q) (r : ℕ) (P : Finset ℕ)
    (hqp : ∀ p ∈ P, q < p) :
    (∏ p ∈ P, finiteEulerFactor q r p) ≤
      Real.exp ((q - 1) * ∑ p ∈ P, 1 / ((p : ℝ) - q)) := by
  calc
    (∏ p ∈ P, finiteEulerFactor q r p) ≤
        ∏ p ∈ P, Real.exp ((q - 1) / ((p : ℝ) - q)) := by
          induction P using Finset.induction_on with
          | empty => simp
          | insert p P hp ih =>
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              have hle : finiteEulerFactor q r p ≤ Real.exp ((q - 1) / ((p : ℝ) - q)) :=
                (finiteEulerFactor_le hq r (hqp p (Finset.mem_insert_self p P))).trans
                  (by simpa [add_comm] using Real.add_one_le_exp ((q - 1) / ((p : ℝ) - q)))
              exact mul_le_mul hle (ih (fun a ha => hqp a (Finset.mem_insert_of_mem ha)))
                (Finset.prod_nonneg (fun a _ => finiteEulerFactor_nonneg hq r a))
                (Real.exp_pos _).le
    _ = Real.exp ((q - 1) * ∑ p ∈ P, 1 / ((p : ℝ) - q)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

end Erdos872.A3
end

-- Module: Erdos872R177.DenseFactorization
section
namespace Erdos872

noncomputable def tK (K : ℝ) (x : ℕ) : ℕ :=
  x / aK K x

theorem aK_dvd (K : ℝ) {x : ℕ} (hx : x ≠ 0) :
    aK K x ∣ x := by
  unfold aK
  have hd := (List.take_sublist (jK K x) x.primeFactorsList).prod_dvd_prod
  simpa only [Nat.prod_primeFactorsList hx] using hd

theorem aK_mul_tK (K : ℝ) {x : ℕ} (hx : x ≠ 0) :
    x = aK K x * tK K x := by
  exact (Nat.mul_div_cancel' (aK_dvd K hx)).symm

private theorem prefixGood_zero (K : ℝ) (xs : List ℕ) :
    PrefixGood K xs 0 := by
  exact ⟨Nat.zero_le _, fun i ↦ Fin.elim0 i⟩

private theorem jK_le_length (K : ℝ) (x : ℕ) :
    jK K x ≤ x.primeFactorsList.length := by
  classical
  unfold jK
  exact Nat.findGreatest_le _

private theorem prefixGood_jK (K : ℝ) (x : ℕ) :
    PrefixGood K x.primeFactorsList (jK K x) := by
  classical
  unfold jK
  exact Nat.findGreatest_spec (Nat.zero_le _) (prefixGood_zero K _)

private theorem primeFactorsList_aK_eq (K : ℝ) (x : ℕ) :
    (aK K x).primeFactorsList = x.primeFactorsList.take (jK K x) := by
  let l := x.primeFactorsList.take (jK K x)
  have hperm : l.Perm l.prod.primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro p hp
    exact Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hp)
  have hsorted_l : l.SortedLE := by
    exact (Nat.primeFactorsList_sorted x).pairwise.take.sortedLE
  have hsorted_prod : l.prod.primeFactorsList.SortedLE :=
    Nat.primeFactorsList_sorted l.prod
  have heq : l = l.prod.primeFactorsList :=
    hperm.eq_of_sortedLE hsorted_l hsorted_prod
  simpa [aK, l] using heq.symm

private theorem primeFactorsList_sublist_prod_eq
    {x : ℕ} {l : List ℕ} (hl : List.Sublist l x.primeFactorsList) :
    l.prod.primeFactorsList = l := by
  have hperm : l.Perm l.prod.primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro p hp
    exact Nat.prime_of_mem_primeFactorsList (hl.mem hp)
  have hsorted_l : l.SortedLE :=
    (Nat.primeFactorsList_sorted x).pairwise.sublist hl |>.sortedLE
  have hsorted_prod : l.prod.primeFactorsList.SortedLE :=
    Nat.primeFactorsList_sorted l.prod
  exact (hperm.eq_of_sortedLE hsorted_l hsorted_prod).symm

private theorem aK_pos (K : ℝ) (x : ℕ) : 0 < aK K x := by
  unfold aK
  apply List.prod_pos
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_of_mem_take hp)

private theorem tK_eq_prod_drop (K : ℝ) {x : ℕ} (hx : x ≠ 0) :
    tK K x = (x.primeFactorsList.drop (jK K x)).prod := by
  have hsplit :
      aK K x * (x.primeFactorsList.drop (jK K x)).prod = x := by
    calc
      aK K x * (x.primeFactorsList.drop (jK K x)).prod =
          (x.primeFactorsList.take (jK K x)).prod *
            (x.primeFactorsList.drop (jK K x)).prod := by rfl
      _ = x.primeFactorsList.prod := List.prod_take_mul_prod_drop _ _
      _ = x := Nat.prod_primeFactorsList hx
  unfold tK
  exact Nat.div_eq_of_eq_mul_right (aK_pos K x) hsplit.symm

private theorem primeFactorsList_head?_eq_minFac {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactorsList.head? = some n.minFac := by
  have heq : n = (n - 2) + 2 := by omega
  rw [heq, Nat.primeFactorsList_add_two]
  rfl

theorem aK_KDense (K : ℝ) (x : ℕ) :
    KDense K (aK K x) := by
  rw [KDense, primeFactorsList_aK_eq]
  rcases prefixGood_jK K x with ⟨hj, hgood⟩
  intro i
  let i' : Fin (jK K x) := ⟨i, by
    simpa [List.length_take_of_le hj] using i.isLt⟩
  have hi := hgood i'
  simpa [i', List.take_take, Nat.min_eq_left (Nat.le_of_lt i'.isLt)] using hi

theorem minFac_tK_gt_of_one_lt
    {K : ℝ} {x : ℕ} (hx : 2 ≤ x) (ht : 1 < tK K x) :
    K * (aK K x : ℝ) < (Nat.minFac (tK K x) : ℝ) := by
  classical
  let xs := x.primeFactorsList
  let j := jK K x
  have hx0 : x ≠ 0 := Nat.ne_of_gt (by omega)
  have htDrop : tK K x = (xs.drop j).prod := by
    simpa [xs, j] using tK_eq_prod_drop K hx0
  have hjle : j ≤ xs.length := by
    simpa [xs, j] using jK_le_length K x
  have hjlt : j < xs.length := by
    by_contra hnlt
    have hjEq : j = xs.length := by omega
    have hdrop : xs.drop j = [] := by simp [hjEq]
    have : tK K x = 1 := by simp [htDrop, hdrop]
    omega
  have hfac : (tK K x).primeFactorsList = xs.drop j := by
    rw [htDrop]
    exact primeFactorsList_sublist_prod_eq (List.drop_sublist j xs)
  have hhead : (xs.drop j).head? = some (tK K x).minFac := by
    rw [← hfac]
    exact primeFactorsList_head?_eq_minFac (by omega)
  have hopt : xs[j]? = some (tK K x).minFac := by
    simpa using hhead
  have hminFac : xs.get ⟨j, hjlt⟩ = (tK K x).minFac := by
    have hopt' : some (xs.get ⟨j, hjlt⟩) = some (tK K x).minFac := by
      simpa [List.getElem?_eq_getElem, hjlt] using hopt
    exact Option.some.inj hopt'
  rcases prefixGood_jK K x with ⟨_, hgood⟩
  have hnotNext : ¬PrefixGood K xs (j + 1) := by
    simpa [xs, j, jK] using
      (Nat.findGreatest_is_greatest
        (P := PrefixGood K x.primeFactorsList)
        (Nat.lt_succ_self (jK K x)) (Nat.succ_le_of_lt (by simpa [xs, j] using hjlt)))
  have homitNotLe :
      ¬((xs.get ⟨j, hjlt⟩ : ℕ) : ℝ) ≤ K * ((xs.take j).prod : ℝ) := by
    intro homit
    apply hnotNext
    refine ⟨Nat.succ_le_of_lt hjlt, ?_⟩
    intro i
    by_cases hi : i.val < j
    · let i' : Fin j := ⟨i.val, hi⟩
      have hprev := hgood i'
      simpa [xs, j, i', List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hi)] using hprev
    · have hieq : i.val = j := by omega
      have hiFin : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext hieq
      subst i
      simpa using homit
  have homitStrict :
      K * ((xs.take j).prod : ℝ) < (xs.get ⟨j, hjlt⟩ : ℕ) :=
    lt_of_not_ge homitNotLe
  rw [← hminFac]
  simpa [aK, xs, j] using homitStrict

end Erdos872
end

-- Module: Erdos872R177.A3.DensePrefixTail
section
namespace Erdos872.A3

open Filter Finset Real
open scoped Nat.Prime Topology

noncomputable def rankinQ : ℝ := 1001 / 1000

def primesUpTo (B : ℕ) : Finset ℕ :=
  (Finset.Icc 2 B).filter Nat.Prime

theorem mem_primesUpTo {B p : ℕ} :
    p ∈ primesUpTo B ↔ 2 ≤ p ∧ p ≤ B ∧ p.Prime := by
  simp [primesUpTo, and_assoc]

theorem rankinQ_one_lt : 1 < rankinQ := by
  norm_num [rankinQ]

theorem rankinQ_lt_two : rankinQ < 2 := by
  norm_num [rankinQ]

private theorem shifted_reciprocal_term_le {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - rankinQ) ≤
      (if p < 1003 then 2 else 0) + rankinQ * (1 / (p : ℝ)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hden : 0 < (p : ℝ) - rankinQ := by
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    norm_num [rankinQ]
    linarith
  by_cases hsmall : p < 1003
  · simp only [hsmall, if_true]
    have htwo : 1 / ((p : ℝ) - rankinQ) ≤ 2 := by
      rw [div_le_iff₀ hden]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      norm_num [rankinQ]
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hnonneg : 0 ≤ rankinQ * (1 / (p : ℝ)) :=
      mul_nonneg (by norm_num [rankinQ]) (one_div_nonneg.mpr hp0.le)
    linarith
  · simp only [hsmall, if_false, zero_add]
    have hp1003 : 1003 ≤ p := by omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [show rankinQ * (1 / (p : ℝ)) = rankinQ / (p : ℝ) by ring]
    rw [div_le_div_iff₀ hden hp0]
    have hp1003r : (1003 : ℝ) ≤ p := by exact_mod_cast hp1003
    norm_num [rankinQ]
    linarith

theorem shiftedPrimeReciprocalSum_le (B : ℕ) :
    (∑ p ∈ primesUpTo B, 1 / ((p : ℝ) - rankinQ)) ≤
      2006 + rankinQ * primeReciprocalSum B := by
  have hterms :
      (∑ p ∈ primesUpTo B, 1 / ((p : ℝ) - rankinQ)) ≤
        ∑ p ∈ primesUpTo B,
          ((if p < 1003 then 2 else 0) + rankinQ * (1 / (p : ℝ))) := by
    apply Finset.sum_le_sum
    intro p hp
    exact shifted_reciprocal_term_le (mem_primesUpTo.mp hp).2.2
  have hsmallCard :
      #((primesUpTo B).filter fun p ↦ p < 1003) ≤ 1003 := by
    apply (Finset.card_le_card ?_).trans_eq (Finset.card_range 1003)
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Finset.mem_range.mpr hp.2
  have hsmallSum :
      (∑ p ∈ primesUpTo B, if p < 1003 then (2 : ℝ) else 0) ≤ 2006 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : (#((primesUpTo B).filter fun p ↦ p < 1003) : ℝ) ≤ 1003 := by
      exact_mod_cast hsmallCard
    nlinarith
  have hprimeSum :
      (∑ p ∈ primesUpTo B, (1 / (p : ℝ))) = primeReciprocalSum B := by
    unfold primesUpTo primeReciprocalSum
    simp
  calc
    (∑ p ∈ primesUpTo B, 1 / ((p : ℝ) - rankinQ)) ≤
        ∑ p ∈ primesUpTo B,
          ((if p < 1003 then 2 else 0) + rankinQ * (1 / (p : ℝ))) := hterms
    _ = (∑ p ∈ primesUpTo B, if p < 1003 then (2 : ℝ) else 0) +
        rankinQ * ∑ p ∈ primesUpTo B, (1 / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2006 + rankinQ * primeReciprocalSum B := by
      rw [hprimeSum]
      gcongr

private theorem log_four_lt_rankinC : Real.log 4 < (139 : ℝ) / 100 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

theorem rankin_rate_pos :
    0 < Real.log rankinQ -
      (rankinQ - 1) * rankinQ * ((139 : ℝ) / 100) * Real.log 2 := by
  have hlog :
      2 * ((1 : ℝ) / 1000) / ((1 : ℝ) / 1000 + 2) < Real.log rankinQ := by
    have hqeq : rankinQ = 1 + (1 : ℝ) / 1000 := by norm_num [rankinQ]
    rw [hqeq]
    exact Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 / 1000 by norm_num)
  have htwo := Real.log_two_lt_d9
  have hscaled := mul_lt_mul_of_pos_left htwo
    (show (0 : ℝ) < (1 / 1000 : ℝ) * (1001 / 1000) * (139 / 100) by norm_num)
  norm_num [rankinQ] at hscaled hlog ⊢
  linarith

def densePrimeCutoff (L r : ℕ) : ℕ :=
  L ^ (2 ^ r)

theorem tendsto_densePrimeCutoff (L : ℕ) (hL : 2 ≤ L) :
    Tendsto (densePrimeCutoff L) atTop atTop := by
  unfold densePrimeCutoff
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun r hr => ?_⟩
  have hlt2 : ∀ k : ℕ, k ≤ 2 ^ k := fun k => by
    induction k with
    | zero => decide
    | succ k ihk =>
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]
        omega
  calc
    b ≤ r := hr
    _ ≤ 2 ^ r := hlt2 r
    _ ≤ 2 ^ (2 ^ r) := hlt2 (2 ^ r)
    _ ≤ L ^ (2 ^ r) := Nat.pow_le_pow_left hL (2 ^ r)

theorem log_log_densePrimeCutoff (L r : ℕ) (hL : 2 ≤ L) :
    Real.log (Real.log (densePrimeCutoff L r : ℝ)) =
      (r : ℝ) * Real.log 2 + Real.log (Real.log L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hL)
  have hlogL0 : Real.log (L : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hL0 (by exact_mod_cast (show L ≠ 1 by omega))
  have hpow0 : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  unfold densePrimeCutoff
  rw [Nat.cast_pow]
  rw [Real.log_pow]
  rw [Real.log_mul hpow0 hlogL0]
  rw [Nat.cast_pow]
  rw [Real.log_pow]
  ring

theorem KDense_take_prod_le {K : ℝ} {a L i : ℕ} (hdense : KDense K a)
    (hKL : K ≤ L) (hL : 1 ≤ L) (hi : i ≤ a.primeFactorsList.length) :
    (a.primeFactorsList.take i).prod ≤ L ^ (2 ^ i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i < a.primeFactorsList.length := by omega
      have hprev := ih (by omega)
      have hfactorR := hdense ⟨i, hi'⟩
      have hfactorR' :
          ((a.primeFactorsList.get ⟨i, hi'⟩ : ℕ) : ℝ) ≤
            (L * (a.primeFactorsList.take i).prod : ℕ) := by
        calc
          ((a.primeFactorsList.get ⟨i, hi'⟩ : ℕ) : ℝ) ≤
              K * ((a.primeFactorsList.take i).prod : ℝ) := hfactorR
          _ ≤ (L : ℝ) * ((a.primeFactorsList.take i).prod : ℝ) := by
            gcongr
          _ = (L * (a.primeFactorsList.take i).prod : ℕ) := by norm_cast
      have hfactor :
          a.primeFactorsList.get ⟨i, hi'⟩ ≤
            L * (a.primeFactorsList.take i).prod := by exact_mod_cast hfactorR'
      rw [← List.take_concat_get hi']
      simp only [List.prod_concat]
      calc
        (a.primeFactorsList.take i).prod * a.primeFactorsList.get ⟨i, hi'⟩ ≤
            (a.primeFactorsList.take i).prod *
              (L * (a.primeFactorsList.take i).prod) :=
          Nat.mul_le_mul_left _ hfactor
        _ ≤ L ^ (2 ^ i - 1) * (L * L ^ (2 ^ i - 1)) := by
          exact Nat.mul_le_mul hprev (Nat.mul_le_mul_left L hprev)
        _ = L ^ (2 ^ (i + 1) - 1) := by
          have hexp :
              (2 ^ i - 1) + (1 + (2 ^ i - 1)) = 2 ^ (i + 1) - 1 := by
            have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
            simp only [pow_succ]
            omega
          rw [← hexp, pow_add, pow_add, pow_one]

theorem KDense_le_densePrimeCutoff {K : ℝ} {a L : ℕ} (hdense : KDense K a)
    (ha : a ≠ 0) (hKL : K ≤ L) (hL : 1 ≤ L) :
    a ≤ densePrimeCutoff L a.primeFactorsList.length := by
  have htake := KDense_take_prod_le hdense hKL hL
    (show a.primeFactorsList.length ≤ a.primeFactorsList.length by rfl)
  rw [List.take_length, Nat.prod_primeFactorsList ha] at htake
  exact htake.trans (pow_le_pow_right₀ (by omega) (Nat.sub_le _ _))

private theorem primeFactorsList_aK_eq_a3 (K : ℝ) (x : ℕ) :
    (aK K x).primeFactorsList = x.primeFactorsList.take (jK K x) := by
  let l := x.primeFactorsList.take (jK K x)
  have hperm : l.Perm l.prod.primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro p hp
    exact Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hp)
  have hsorted_l : l.SortedLE := by
    exact (Nat.primeFactorsList_sorted x).pairwise.take.sortedLE
  have hsorted_prod : l.prod.primeFactorsList.SortedLE :=
    Nat.primeFactorsList_sorted l.prod
  have heq : l = l.prod.primeFactorsList :=
    hperm.eq_of_sortedLE hsorted_l hsorted_prod
  simpa [aK, l] using heq.symm

theorem aK_pos_a3 (K : ℝ) (x : ℕ) : 0 < aK K x := by
  unfold aK
  apply List.prod_pos
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_of_mem_take hp)

private theorem jK_le_length_a3 (K : ℝ) (x : ℕ) :
    jK K x ≤ x.primeFactorsList.length := by
  classical
  unfold jK
  exact Nat.findGreatest_le _

private theorem mem_le_prod_of_pos {l : List ℕ} {p : ℕ}
    (hp : p ∈ l) (hl : ∀ q ∈ l, 0 < q) : p ≤ l.prod := by
  exact Nat.le_of_dvd (List.prod_pos hl) (List.dvd_prod hp)

theorem dense_prefix_smallOmega {K : ℝ} {a L r : ℕ}
    (hdense : KDense K a) (ha : a ≠ 0) (hKL : K ≤ L) (hL : 1 ≤ L)
    (hr : r ≤ a.primeFactorsList.length) :
    r ≤ ∑ p ∈ primesUpTo (densePrimeCutoff L r), a.factorization p := by
  classical
  let l := a.primeFactorsList.take r
  let P := primesUpTo (densePrimeCutoff L r)
  have hlprod : l.prod ≤ densePrimeCutoff L r := by
    dsimp only [l]
    exact (KDense_take_prod_le hdense hKL hL hr).trans
      (pow_le_pow_right₀ (by omega) (Nat.sub_le _ _))
  have hlP : ∀ p ∈ l, p ∈ P := by
    intro p hp
    have hpprime : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hp)
    have hpprod : p ≤ l.prod := by
      apply mem_le_prod_of_pos hp
      intro q hq
      exact Nat.pos_of_mem_primeFactorsList
        (List.mem_of_mem_take (show q ∈ a.primeFactorsList.take r by simpa [l] using hq))
    exact mem_primesUpTo.mpr ⟨hpprime.two_le, hpprod.trans hlprod, hpprime⟩
  have hsubperm : List.Subperm l a.primeFactorsList :=
    (List.take_sublist r a.primeFactorsList).subperm
  calc
    r = l.length := by simp [l, List.length_take_of_le hr]
    _ = (l : Multiset ℕ).card := rfl
    _ = ∑ p ∈ P, (l : Multiset ℕ).count p := by
      symm
      exact Multiset.sum_count_eq_card (by simpa [P] using hlP)
    _ ≤ ∑ p ∈ P, a.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Nat.primeFactorsList_count_eq]
      rw [Multiset.coe_count]
      exact List.subperm_iff_count.mp hsubperm p

theorem aK_large_implies_smallOmega {K gamma : ℝ} {L r N x : ℕ}
    (hK : 2 < K) (hL : L = ⌈K⌉₊) (hgamma : 0 < gamma)
    (hcut : (densePrimeCutoff L r : ℝ) ≤ (N : ℝ) ^ gamma)
    (hx : 0 < x) (hlarge : (N : ℝ) ^ gamma < (aK K x : ℝ)) :
    r ≤ ∑ p ∈ primesUpTo (densePrimeCutoff L r), x.factorization p := by
  classical
  have hL2 : 2 ≤ L := by
    subst L
    have hceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    exact_mod_cast (show (2 : ℝ) ≤ ⌈K⌉₊ by linarith)
  have hKL : K ≤ L := by
    subst L
    exact Nat.le_ceil K
  have ha0 : aK K x ≠ 0 := Nat.ne_of_gt (aK_pos_a3 K x)
  have hlength : r ≤ (aK K x).primeFactorsList.length := by
    by_contra hr
    have hlenlt : (aK K x).primeFactorsList.length < r := Nat.lt_of_not_ge hr
    have hfull := KDense_le_densePrimeCutoff (aK_KDense K x) ha0 hKL
      (show 1 ≤ L by omega)
    have hmono :
        densePrimeCutoff L (aK K x).primeFactorsList.length ≤
          densePrimeCutoff L r := by
      unfold densePrimeCutoff
      exact pow_le_pow_right₀ (show 1 ≤ L by omega)
        (pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by omega) (Nat.le_of_lt hlenlt))
    have hareal : (aK K x : ℝ) ≤ densePrimeCutoff L r := by
      exact_mod_cast hfull.trans hmono
    linarith
  have hprefix := dense_prefix_smallOmega (aK_KDense K x) ha0 hKL
    (show 1 ≤ L by omega) hlength
  have hlist :
      (aK K x).primeFactorsList = x.primeFactorsList.take (jK K x) :=
    primeFactorsList_aK_eq_a3 K x
  have hj : r ≤ jK K x := by
    rw [hlist, List.length_take_of_le (jK_le_length_a3 K x)] at hlength
    exact hlength
  have hcounts (p : ℕ) :
      (aK K x).factorization p ≤ x.factorization p := by
    rw [← Nat.primeFactorsList_count_eq, ← Nat.primeFactorsList_count_eq, hlist]
    exact List.subperm_iff_count.mp
      ((List.take_sublist (jK K x) x.primeFactorsList).subperm) p
  exact hprefix.trans (Finset.sum_le_sum fun p hp ↦ hcounts p)

noncomputable def denseEulerRatio (L r : ℕ) : ℝ :=
  (∏ p ∈ primesUpTo (densePrimeCutoff L r),
      finiteEulerFactor rankinQ r p) / rankinQ ^ r

theorem denseEulerRatio_nonneg (L r : ℕ) : 0 ≤ denseEulerRatio L r := by
  unfold denseEulerRatio
  apply div_nonneg
  · exact Finset.prod_nonneg fun p hp ↦
      finiteEulerFactor_nonneg rankinQ_one_lt.le r p
  · exact pow_nonneg (le_of_lt (lt_trans zero_lt_one rankinQ_one_lt)) r

theorem tendsto_denseEulerRatio (L : ℕ) (hL : 2 ≤ L) :
    Tendsto (denseEulerRatio L) atTop (𝓝 0) := by
  let c : ℝ := 139 / 100
  let rate : ℝ := Real.log rankinQ -
    (rankinQ - 1) * rankinQ * c * Real.log 2
  let C : ℝ := (rankinQ - 1) *
    (2006 + rankinQ * c * Real.log (Real.log L))
  have hrate : 0 < rate := by
    simpa only [rate, c] using rankin_rate_pos
  have hBnat : Tendsto (densePrimeCutoff L) atTop atTop :=
    tendsto_densePrimeCutoff L hL
  have hBreal : Tendsto (fun r ↦ (densePrimeCutoff L r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hBnat
  have hprime : ∀ᶠ r : ℕ in atTop,
      primeReciprocalSum (densePrimeCutoff L r : ℝ) ≤
        c * Real.log (Real.log (densePrimeCutoff L r : ℝ)) := by
    exact hBreal.eventually (eventually_primeReciprocalSum_le log_four_lt_rankinC)
  have hlinear : Tendsto (fun r : ℕ ↦ C - rate * (r : ℝ)) atTop atBot := by
    have hcast : Tendsto (fun r : ℕ ↦ (r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun r : ℕ ↦ (-rate) * (r : ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hrate)).2 hcast
    rw [tendsto_atBot] at hmul ⊢
    intro b
    filter_upwards [hmul (b - C)] with r hr
    linarith
  have hupper : Tendsto (fun r : ℕ ↦ Real.exp (C - rate * (r : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlinear
  apply squeeze_zero' (Eventually.of_forall (denseEulerRatio_nonneg L)) ?_ hupper
  filter_upwards [hprime] with r hprime_r
  let P := primesUpTo (densePrimeCutoff L r)
  have hPq : ∀ p ∈ P, rankinQ < p := by
    intro p hp
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).1
    exact rankinQ_lt_two.trans_le hp2r
  have hprod :
      (∏ p ∈ P, finiteEulerFactor rankinQ r p) ≤
        Real.exp ((rankinQ - 1) *
          ∑ p ∈ P, 1 / ((p : ℝ) - rankinQ)) :=
    finiteEulerProduct_le_exp rankinQ_one_lt.le r P hPq
  have hshift :
      (∑ p ∈ P, 1 / ((p : ℝ) - rankinQ)) ≤
        2006 + rankinQ * primeReciprocalSum (densePrimeCutoff L r) := by
    simpa only [P] using shiftedPrimeReciprocalSum_le (densePrimeCutoff L r)
  have hexp1 :
      Real.exp ((rankinQ - 1) *
          ∑ p ∈ P, 1 / ((p : ℝ) - rankinQ)) ≤
        Real.exp ((rankinQ - 1) *
          (2006 + rankinQ * primeReciprocalSum (densePrimeCutoff L r))) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hshift (sub_nonneg.mpr rankinQ_one_lt.le)
  have hexp2 :
      Real.exp ((rankinQ - 1) *
          (2006 + rankinQ * primeReciprocalSum (densePrimeCutoff L r))) ≤
        Real.exp ((rankinQ - 1) *
          (2006 + rankinQ * c *
            Real.log (Real.log (densePrimeCutoff L r : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hqnonneg : 0 ≤ rankinQ := le_of_lt (lt_trans zero_lt_one rankinQ_one_lt)
    have hqmul := mul_le_mul_of_nonneg_left hprime_r hqnonneg
    have hadd :
        2006 + rankinQ * primeReciprocalSum (densePrimeCutoff L r) ≤
          2006 + rankinQ * c *
            Real.log (Real.log (densePrimeCutoff L r : ℝ)) := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hadd (sub_nonneg.mpr rankinQ_one_lt.le)
  have hq0 : 0 < rankinQ := lt_trans zero_lt_one rankinQ_one_lt
  have hqpow : rankinQ ^ r = Real.exp ((r : ℝ) * Real.log rankinQ) := by
    calc
      rankinQ ^ r = Real.exp (Real.log rankinQ) ^ r := by rw [Real.exp_log hq0]
      _ = Real.exp ((r : ℝ) * Real.log rankinQ) := (Real.exp_nat_mul _ _).symm
  calc
    denseEulerRatio L r =
        (∏ p ∈ P, finiteEulerFactor rankinQ r p) / rankinQ ^ r := by rfl
    _ ≤ Real.exp ((rankinQ - 1) *
          (2006 + rankinQ * c *
            Real.log (Real.log (densePrimeCutoff L r : ℝ)))) / rankinQ ^ r := by
      gcongr
      exact hprod.trans (hexp1.trans hexp2)
    _ = Real.exp (C - rate * (r : ℝ)) := by
      rw [hqpow, ← Real.exp_sub]
      rw [log_log_densePrimeCutoff L r hL]
      dsimp only [C, rate]
      ring

theorem exists_denseEulerRatio_lt (L : ℕ) (hL : 2 ≤ L) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ r : ℕ, 1 ≤ r ∧ denseEulerRatio L r < epsilon := by
  have hsmall : ∀ᶠ r : ℕ in atTop, denseEulerRatio L r < epsilon :=
    (tendsto_order.1 (tendsto_denseEulerRatio L hL)).2 epsilon hepsilon
  obtain ⟨r, hrsmall, hr1⟩ := (hsmall.and (eventually_ge_atTop 1)).exists
  exact ⟨r, hr1, hrsmall⟩

noncomputable def largeAKSet (K gamma : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter fun x ↦ (N : ℝ) ^ gamma < (aK K x : ℝ)

theorem eventually_largeAKSet_card_le {K gamma epsilon : ℝ}
    (hK : 2 < K) (hgamma : 0 < gamma) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      ((largeAKSet K gamma N).card : ℝ) ≤ epsilon * N := by
  classical
  let L : ℕ := ⌈K⌉₊
  have hL2 : 2 ≤ L := by
    have hceil : K ≤ (L : ℝ) := by simpa [L] using Nat.le_ceil K
    exact_mod_cast (show (2 : ℝ) ≤ L by linarith)
  obtain ⟨r, hr1, hratio⟩ := exists_denseEulerRatio_lt L hL2 hepsilon
  let B : ℕ := densePrimeCutoff L r
  let P : Finset ℕ := primesUpTo B
  have hpowT : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ gamma) atTop atTop :=
    (tendsto_rpow_atTop hgamma).comp tendsto_natCast_atTop_atTop
  have hcutEventually : ∀ᶠ N : ℕ in atTop, (B : ℝ) ≤ (N : ℝ) ^ gamma :=
    hpowT.eventually (eventually_ge_atTop (B : ℝ))
  filter_upwards [hcutEventually, eventually_ge_atTop 1] with N hcut hN1
  let H := (Finset.Ioc 0 N).filter fun x ↦
    r ≤ ∑ p ∈ P, x.factorization p
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (mem_primesUpTo.mp hp).2.2
  have hsubset : largeAKSet K gamma N ⊆ H := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxIoc := Finset.mem_Ioc.mp hx'.1
    apply Finset.mem_filter.mpr
    refine ⟨hx'.1, ?_⟩
    have hsmall := aK_large_implies_smallOmega
      (K := K) (gamma := gamma) (L := L) (r := r) (N := N) (x := x)
      hK rfl hgamma (by simpa [B] using hcut) hxIoc.1 hx'.2
    simpa [P, B] using hsmall
  have hcard : (largeAKSet K gamma N).card ≤ H.card :=
    Finset.card_le_card hsubset
  have hmoment : ((H.card : ℝ) * rankinQ ^ r) ≤
      (N : ℝ) * ∏ p ∈ P, finiteEulerFactor rankinQ r p := by
    simpa only [H] using
      highSmallOmega_card_mul_pow_le rankinQ_one_lt.le r N P hPprime
  have hqpow : 0 < rankinQ ^ r := pow_pos (lt_trans zero_lt_one rankinQ_one_lt) r
  have hH : (H.card : ℝ) ≤ (N : ℝ) * denseEulerRatio L r := by
    calc
      (H.card : ℝ) ≤
          ((N : ℝ) * ∏ p ∈ P, finiteEulerFactor rankinQ r p) /
            rankinQ ^ r := (le_div_iff₀ hqpow).2 hmoment
      _ = (N : ℝ) * denseEulerRatio L r := by
        simp only [denseEulerRatio, P, B]
        ring
  have hcardR : ((largeAKSet K gamma N).card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast hcard
  calc
    ((largeAKSet K gamma N).card : ℝ) ≤ (H.card : ℝ) := hcardR
    _ ≤ (N : ℝ) * denseEulerRatio L r := hH
    _ ≤ epsilon * N := by
      calc
        (N : ℝ) * denseEulerRatio L r ≤ (N : ℝ) * epsilon :=
          mul_le_mul_of_nonneg_left hratio.le (Nat.cast_nonneg N)
        _ = epsilon * N := by ring

end Erdos872.A3
end

-- Module: Erdos872R177.A3.CoprimeDensity
section
namespace Erdos872.A3

open Finset Real
open scoped ArithmeticFunction.sigma

theorem totient_mul_sigma_le_sq (n : ℕ) :
    n.totient * ArithmeticFunction.sigma 1 n ≤ n * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp j,
        ArithmeticFunction.sigma_apply_prime_pow hp]
      simp only [mul_one]
      have hgeom :=
        geom_sum_mul_of_one_le (show 1 ≤ p by exact hp.one_lt.le) (j + 2)
      calc
        p ^ j * (p - 1) * ∑ i ∈ range (j + 1 + 1), p ^ i =
            p ^ j * (p ^ (j + 2) - 1) := by rw [mul_assoc, mul_comm (p - 1), hgeom]
        _ ≤ p ^ j * p ^ (j + 2) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = p ^ (j + 1) * p ^ (j + 1) := by
          simp only [← pow_add]
          congr 1
          omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab hia hib =>
      rw [Nat.totient_mul hab, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
      calc
        a.totient * b.totient *
            (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b) =
            (a.totient * ArithmeticFunction.sigma 1 a) *
              (b.totient * ArithmeticFunction.sigma 1 b) := by ring
        _ ≤ (a * a) * (b * b) := Nat.mul_le_mul hia hib
        _ = a * b * (a * b) := by ring

theorem totient_factorial_div_le_inv_harmonic (B : ℕ) (hB : 2 ≤ B) :
    (B.factorial.totient : ℝ) / (B.factorial : ℝ) ≤ 1 / (harmonic B : ℝ) := by
  let M := B.factorial
  have hMnat : 0 < M := by simpa [M] using Nat.factorial_pos B
  have hM : (0 : ℝ) < M := by exact_mod_cast hMnat
  have hphiNat : 0 < M.totient := Nat.totient_pos.mpr hMnat
  have hphi : (0 : ℝ) < M.totient := by exact_mod_cast hphiNat
  have hH : (0 : ℝ) < (harmonic B : ℝ) := by
    have hlogpos : 0 < Real.log (B + 1 : ℝ) := Real.log_pos (by norm_num; omega)
    have hbound := log_add_one_le_harmonic B
    norm_num only [Nat.cast_add, Nat.cast_one] at hbound
    exact hlogpos.trans_le hbound
  have hsubset : Finset.Icc 1 B ⊆ M.divisors := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (by omega) hd'.2, Nat.ne_of_gt hMnat⟩
  have hsum : (harmonic B : ℝ) ≤
      ∑ d ∈ M.divisors, (d : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro d hdM hdnot
    positivity
  have hrecipSigma :
      (∑ d ∈ M.divisors, (d : ℝ)⁻¹) =
        (ArithmeticFunction.sigma 1 M : ℝ) / (M : ℝ) := by
    rw [ArithmeticFunction.sigma_eq_sum_div]
    simp only [pow_one, Nat.cast_sum]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
    have hdpos : (0 : ℝ) < d := by
      exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hMnat
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
    rw [Nat.cast_div hdvd]
    apply (eq_div_iff (ne_of_gt hM)).2
    rw [inv_mul_eq_div]
    exact hdne
  have hsigmaRatio :
      (ArithmeticFunction.sigma 1 M : ℝ) / (M : ℝ) ≤
        (M : ℝ) / (M.totient : ℝ) := by
    rw [div_le_div_iff₀ hM hphi]
    have h := totient_mul_sigma_le_sq M
    exact_mod_cast (show ArithmeticFunction.sigma 1 M * M.totient ≤ M * M by
      simpa [mul_comm] using h)
  have hHphi : (harmonic B : ℝ) * (M.totient : ℝ) ≤ (M : ℝ) := by
    apply (le_div_iff₀ hphi).mp
    exact hsum.trans (hrecipSigma.le.trans hsigmaRatio)
  rw [div_le_div_iff₀ hM hH]
  simpa [M, mul_comm] using hHphi

def coprimeUpTo (M X : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 X).filter fun t ↦ M.Coprime t

theorem coprimeUpTo_card_le (M X : ℕ) (hM : M ≠ 0) :
    ((coprimeUpTo M X).card : ℝ) ≤
      (X : ℝ) * (M.totient : ℝ) / M + M.totient := by
  have hset : coprimeUpTo M X =
      (Finset.Ico 1 (1 + X)).filter fun t ↦ M.Coprime t := by
    ext t
    simp [coprimeUpTo]
    omega
  have hnat : (coprimeUpTo M X).card ≤ M.totient * (X / M + 1) := by
    rw [hset]
    exact Nat.Ico_filter_coprime_le 1 X hM
  have hcast : ((coprimeUpTo M X).card : ℝ) ≤
      (M.totient : ℝ) * ((X / M : ℕ) + 1) := by
    exact_mod_cast hnat
  calc
    ((coprimeUpTo M X).card : ℝ) ≤
        (M.totient : ℝ) * ((X / M : ℕ) + 1) := hcast
    _ ≤ (M.totient : ℝ) * ((X : ℝ) / M + 1) := by
      gcongr
      exact Nat.cast_div_le
    _ = (X : ℝ) * (M.totient : ℝ) / M + M.totient := by ring

theorem rough_coprime_factorial {z : ℝ} {t : ℕ} (hz : 0 ≤ z)
    (ht : t = 1 ∨ (2 ≤ t ∧ z < (Nat.minFac t : ℝ))) :
    Nat.Coprime (Nat.floor z).factorial t := by
  rcases ht with rfl | ⟨ht2, hmin⟩
  · simp
  · apply Nat.Coprime.symm
    apply (Nat.coprime_factorial_iff (by omega : t ≠ 1)).2
    have hfloor : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hz
    exact_mod_cast hfloor.trans_lt hmin

noncomputable def roughUpToNat (z : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 X).filter fun t ↦ Rough z t

theorem roughUpToNat_card_le_log {z : ℝ} (hz : 2 < z) (X : ℕ) :
    ((roughUpToNat z X).card : ℝ) ≤
      (X : ℝ) / Real.log z + (Nat.floor z).factorial.totient := by
  classical
  let B := Nat.floor z
  let M := B.factorial
  have hB : 2 ≤ B := by
    exact Nat.le_floor (le_of_lt hz)
  have hM : M ≠ 0 := by simpa [M] using Nat.factorial_ne_zero B
  have hsubset :
      roughUpToNat z X ⊆ coprimeUpTo M X := by
    intro t ht
    have ht' : t ∈ Finset.Ioc 0 X ∧ Rough z t := by
      simpa [roughUpToNat] using ht
    apply Finset.mem_filter.mpr
    refine ⟨ht'.1, ?_⟩
    simpa [M, B] using rough_coprime_factorial (le_trans (by norm_num) hz.le) ht'.2
  have hcardNat :
      (roughUpToNat z X).card ≤ (coprimeUpTo M X).card :=
    Finset.card_le_card hsubset
  have hcard :
      ((roughUpToNat z X).card : ℝ) ≤
        ((coprimeUpTo M X).card : ℝ) := by exact_mod_cast hcardNat
  have hdensity : (M.totient : ℝ) / M ≤ 1 / Real.log z := by
    have hfac := totient_factorial_div_le_inv_harmonic B hB
    have hlogH : Real.log z ≤ (harmonic B : ℝ) := by
      simpa [B] using log_le_harmonic_floor z (le_trans (by norm_num) hz.le)
    have hlog : 0 < Real.log z := Real.log_pos (lt_trans one_lt_two hz)
    have hH : 0 < (harmonic B : ℝ) := hlog.trans_le hlogH
    have hinv : 1 / (harmonic B : ℝ) ≤ 1 / Real.log z := by
      exact one_div_le_one_div_of_le hlog hlogH
    simpa [M, B] using hfac.trans hinv
  calc
    ((roughUpToNat z X).card : ℝ) ≤
        ((coprimeUpTo M X).card : ℝ) := hcard
    _ ≤ (X : ℝ) * (M.totient : ℝ) / M + M.totient :=
      coprimeUpTo_card_le M X hM
    _ ≤ (X : ℝ) * (1 / Real.log z) + M.totient := by
      have hmain : (X : ℝ) * (M.totient : ℝ) / M ≤
          (X : ℝ) * (1 / Real.log z) := by
        calc
        (X : ℝ) * (M.totient : ℝ) / M =
            (X : ℝ) * ((M.totient : ℝ) / M) := by ring
        _ ≤ (X : ℝ) * (1 / Real.log z) :=
          mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg X)
      linarith
    _ = (X : ℝ) / Real.log z + (Nat.floor z).factorial.totient := by
      simp only [M, B]
      ring

end Erdos872.A3
end

-- Module: Erdos872R177.A3.BoundedPrefix
section
namespace Erdos872.A3

open Filter Finset Real
open scoped Topology

noncomputable def smallAKSet (K : ℝ) (A N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 N).filter fun x ↦ aK K x ≤ A

noncomputable def smallAKCover (K : ℝ) (A N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 A).biUnion fun a ↦
    (roughUpToNat (K * (a : ℝ)) (N / a)).image fun t ↦ a * t

theorem smallAKSet_subset_cover {K : ℝ} {A N : ℕ} (hK : 2 < K) :
    smallAKSet K A N ⊆ smallAKCover K A N := by
  classical
  intro x hx
  have hx' : x ∈ Finset.Ioc 0 N ∧ aK K x ≤ A := by
    simpa [smallAKSet] using hx
  have hxIoc := Finset.mem_Ioc.mp hx'.1
  have hx0 : x ≠ 0 := Nat.ne_of_gt hxIoc.1
  let a := aK K x
  let t := tK K x
  have haPos : 0 < a := by simpa [a] using aK_pos_a3 K x
  have hfactor : x = a * t := by simpa [a, t] using aK_mul_tK K hx0
  have htPos : 0 < t := by
    by_contra ht
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos ht
    simp [ht0] at hfactor
    omega
  have htBound : t ≤ N / a := by
    apply (Nat.le_div_iff_mul_le haPos).2
    rw [mul_comm, ← hfactor]
    exact hxIoc.2
  have hrough : Rough (K * (a : ℝ)) t := by
    by_cases ht1 : t = 1
    · exact Or.inl ht1
    · right
      have ht2 : 2 ≤ t := by omega
      have hx2 : 2 ≤ x := by
        rw [hfactor]
        nlinarith
      refine ⟨ht2, ?_⟩
      simpa [a, t] using
        (minFac_tK_gt_of_one_lt (K := K) (x := x) hx2 (by omega : 1 < t))
  have haMem : a ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨haPos, hx'.2⟩
  have htMem : t ∈ roughUpToNat (K * (a : ℝ)) (N / a) := by
    simp only [roughUpToNat, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨htPos, htBound⟩, hrough⟩
  simp only [smallAKCover, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨a, haMem, t, htMem, hfactor.symm⟩

noncomputable def smallAKError (K : ℝ) (A : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 A, ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ)

theorem smallAKError_nonneg (K : ℝ) (A : ℕ) : 0 ≤ smallAKError K A := by
  unfold smallAKError
  positivity

theorem smallAKSet_card_le {K : ℝ} {A N : ℕ} (hK : 2 < K) (hA : 2 ≤ A) :
    ((smallAKSet K A N).card : ℝ) ≤
      (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K + smallAKError K A := by
  classical
  have hlogK : 0 < Real.log K := Real.log_pos (lt_trans one_lt_two hK)
  have hcoverNat : (smallAKSet K A N).card ≤ (smallAKCover K A N).card :=
    Finset.card_le_card (smallAKSet_subset_cover hK)
  have hcoverSum : (smallAKCover K A N).card ≤
      ∑ a ∈ Finset.Icc 1 A, (roughUpToNat (K * (a : ℝ)) (N / a)).card := by
    unfold smallAKCover
    exact Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun a ha ↦ Finset.card_image_le
  have hcard : ((smallAKSet K A N).card : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 A,
        ((roughUpToNat (K * (a : ℝ)) (N / a)).card : ℝ) := by
    exact_mod_cast hcoverNat.trans hcoverSum
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc 1 A) :
      ((roughUpToNat (K * (a : ℝ)) (N / a)).card : ℝ) ≤
        (N : ℝ) / ((a : ℝ) * Real.log K) +
          ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ) := by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haPosR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha1)
    have hKa : 2 < K * (a : ℝ) := by
      have hKle : K ≤ K * (a : ℝ) := by
        nlinarith [show (1 : ℝ) ≤ a by exact_mod_cast ha1]
      exact hK.trans_le hKle
    have hrough := roughUpToNat_card_le_log hKa (N / a)
    have hlogMono : Real.log K ≤ Real.log (K * (a : ℝ)) := by
      apply Real.log_le_log
      · linarith
      · nlinarith [show (1 : ℝ) ≤ a by exact_mod_cast ha1]
    have hlogKa : 0 < Real.log (K * (a : ℝ)) := hlogK.trans_le hlogMono
    have hquot : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := Nat.cast_div_le
    have hmain : ((N / a : ℕ) : ℝ) / Real.log (K * (a : ℝ)) ≤
        (N : ℝ) / ((a : ℝ) * Real.log K) := by
      calc
        ((N / a : ℕ) : ℝ) / Real.log (K * (a : ℝ)) ≤
            ((N : ℝ) / a) / Real.log (K * (a : ℝ)) :=
          (div_le_div_iff_of_pos_right hlogKa).2 hquot
        _ ≤ ((N : ℝ) / a) / Real.log K := by
          apply div_le_div_of_nonneg_left (by positivity) hlogK hlogMono
        _ = (N : ℝ) / ((a : ℝ) * Real.log K) := by ring
    linarith
  have hsum :
      (∑ a ∈ Finset.Icc 1 A,
        ((roughUpToNat (K * (a : ℝ)) (N / a)).card : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 A,
        ((N : ℝ) / ((a : ℝ) * Real.log K) +
          ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ)) := by
    exact Finset.sum_le_sum fun a ha ↦ hterm a ha
  have hharmonic :
      (∑ a ∈ Finset.Icc 1 A, ((a : ℝ)⁻¹)) ≤ 1 + Real.log (A : ℝ) := by
    have hh := harmonic_le_one_add_log A
    rw [harmonic_eq_sum_Icc] at hh
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  calc
    ((smallAKSet K A N).card : ℝ) ≤
        ∑ a ∈ Finset.Icc 1 A,
          ((roughUpToNat (K * (a : ℝ)) (N / a)).card : ℝ) := hcard
    _ ≤ ∑ a ∈ Finset.Icc 1 A,
        ((N : ℝ) / ((a : ℝ) * Real.log K) +
          ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ)) := hsum
    _ = (N : ℝ) / Real.log K *
          (∑ a ∈ Finset.Icc 1 A, ((a : ℝ)⁻¹)) + smallAKError K A := by
      rw [Finset.sum_add_distrib]
      unfold smallAKError
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ ≤ (N : ℝ) / Real.log K * (1 + Real.log (A : ℝ)) +
          smallAKError K A := by
      gcongr
    _ = (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K +
          smallAKError K A := by ring

theorem eventually_smallAKSet_card_le {K : ℝ} {A : ℕ}
    (hK : 2 < K) (hA : 2 ≤ A) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      ((smallAKSet K A N).card : ℝ) ≤
        ((1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N := by
  have herr : ∀ᶠ N : ℕ in atTop, smallAKError K A ≤ epsilon * N := by
    have hcast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun N : ℕ ↦ epsilon * (N : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hepsilon).2 hcast
    exact hmul.eventually (eventually_ge_atTop (smallAKError K A))
  filter_upwards [herr] with N herrN
  have hbase := smallAKSet_card_le (N := N) hK hA
  calc
    ((smallAKSet K A N).card : ℝ) ≤
        (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K +
          smallAKError K A := hbase
    _ ≤ (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K + epsilon * N := by
      linarith
    _ = ((1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N := by ring

end Erdos872.A3
end

-- Module: Erdos872R177.A3.ExceptionalSet
section
namespace Erdos872.A3

open Filter Finset Real
open scoped Topology

noncomputable def lowSet (delta : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 N).filter fun x ↦ (x : ℝ) ≤ delta * (N : ℝ)

theorem lowSet_card_le {delta : ℝ} (hdelta : 0 < delta) (N : ℕ) :
    ((lowSet delta N).card : ℝ) ≤ delta * N := by
  classical
  let M := Nat.floor (delta * (N : ℝ))
  have hy : 0 ≤ delta * (N : ℝ) := mul_nonneg hdelta.le (Nat.cast_nonneg N)
  have hsubset : lowSet delta N ⊆ Finset.Ioc 0 M := by
    intro x hx
    have hx' : x ∈ Finset.Ioc 0 N ∧ (x : ℝ) ≤ delta * (N : ℝ) := by
      simpa [lowSet] using hx
    exact Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hx'.1).1, by simpa [M] using Nat.le_floor hx'.2⟩
  have hcard : (lowSet delta N).card ≤ M := by
    have := Finset.card_le_card hsubset
    simpa using this
  calc
    ((lowSet delta N).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
    _ ≤ delta * N := by simpa [M] using Nat.floor_le hy

theorem exceptionalSet_subset_cover {K delta gamma : ℝ} {A N : ℕ} :
    exceptionalSet K A delta gamma N ⊆
      insert 1 (lowSet delta N ∪ (smallAKSet K A N ∪ largeAKSet K gamma N)) := by
  classical
  intro x hx
  rw [Finset.mem_insert]
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  · right
    have hx' : x ∈ Finset.range (N + 1) ∧ 2 ≤ x ∧
        ((x : ℝ) ≤ delta * (N : ℝ) ∨
          aK K x ≤ A ∨ (N : ℝ) ^ gamma < (aK K x : ℝ)) := by
      simpa [exceptionalSet] using hx
    have hxN : x ≤ N := by
      have := Finset.mem_range.mp hx'.1
      omega
    have hxIoc : x ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, hxN⟩
    rcases hx'.2.2 with hlow | hsmall | hlarge
    · apply Finset.mem_union_left
      unfold lowSet
      exact Finset.mem_filter.mpr ⟨hxIoc, hlow⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      unfold smallAKSet
      exact Finset.mem_filter.mpr ⟨hxIoc, hsmall⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      unfold largeAKSet
      exact Finset.mem_filter.mpr ⟨hxIoc, hlarge⟩

theorem exceptionalSet_card_le_cover {K delta gamma : ℝ} {A N : ℕ} :
    (exceptionalSet K A delta gamma N).card ≤
      1 + (lowSet delta N).card + (smallAKSet K A N).card +
        (largeAKSet K gamma N).card := by
  classical
  let U := lowSet delta N ∪ (smallAKSet K A N ∪ largeAKSet K gamma N)
  have hsub : (exceptionalSet K A delta gamma N).card ≤ (insert 1 U).card :=
    Finset.card_le_card exceptionalSet_subset_cover
  have hins := Finset.card_insert_le 1 U
  have hunion1 := Finset.card_union_le (lowSet delta N)
    (smallAKSet K A N ∪ largeAKSet K gamma N)
  have hunion2 := Finset.card_union_le (smallAKSet K A N) (largeAKSet K gamma N)
  dsimp only [U] at hsub hins
  omega

theorem exceptional_set_estimate :
  ∃ Cexc : ℝ, 0 < Cexc ∧
    ∀ K : ℝ, 2 < K →
    ∀ A : ℕ, 2 ≤ A →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
    ∀ gamma : ℝ, 0 < gamma → gamma < 1 →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((exceptionalSet K A delta gamma N).card : ℝ) ≤
          (delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro K hK A hA delta hdelta hdelta1 gamma hgamma hgamma1 epsilon hepsilon
  have heps3 : 0 < epsilon / 3 := by linarith
  have hsmall := eventually_smallAKSet_card_le hK hA heps3
  have hlarge := eventually_largeAKSet_card_le hK hgamma heps3
  have hcast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ ↦ (epsilon / 3) * (N : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos heps3).2 hcast
  have hone : ∀ᶠ N : ℕ in atTop, 1 ≤ (epsilon / 3) * (N : ℝ) :=
    hmul.eventually (eventually_ge_atTop 1)
  have hall : ∀ᶠ N : ℕ in atTop,
      ((exceptionalSet K A delta gamma N).card : ℝ) ≤
        (delta + 1 * (1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N := by
    filter_upwards [hsmall, hlarge, hone] with N hsmallN hlargeN honeN
    have hlowN := lowSet_card_le hdelta N
    have hcoverNat := exceptionalSet_card_le_cover
      (K := K) (delta := delta) (gamma := gamma) (A := A) (N := N)
    have hcover : ((exceptionalSet K A delta gamma N).card : ℝ) ≤
        1 + ((lowSet delta N).card : ℝ) + ((smallAKSet K A N).card : ℝ) +
          ((largeAKSet K gamma N).card : ℝ) := by
      exact_mod_cast hcoverNat
    calc
      ((exceptionalSet K A delta gamma N).card : ℝ) ≤
          1 + ((lowSet delta N).card : ℝ) + ((smallAKSet K A N).card : ℝ) +
            ((largeAKSet K gamma N).card : ℝ) := hcover
      _ ≤ (epsilon / 3) * N + delta * N +
            (((1 + Real.log (A : ℝ)) / Real.log K + epsilon / 3) * N) +
            (epsilon / 3) * N := by linarith
      _ = (delta + 1 * (1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N := by
        ring
  rw [eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  exact ⟨N₀, hN₀⟩

end Erdos872.A3
end

-- Module: Erdos872R177.AnalyticInputs
section
namespace Erdos872

theorem A3_exceptional_set_estimate :
  ∃ Cexc : ℝ, 0 < Cexc ∧
    ∀ K : ℝ, 2 < K →
    ∀ A : ℕ, 2 ≤ A →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
    ∀ gamma : ℝ, 0 < gamma → gamma < 1 →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((exceptionalSet K A delta gamma N).card : ℝ) ≤
          (delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N :=
  A3.exceptional_set_estimate

end Erdos872
end

-- Module: Erdos872R177.Asymptotic
section
open Filter

namespace Erdos872

noncomputable def robustRatio (V : ℕ → ℕ → ℕ) (b N : ℕ) : ℝ :=
  (V b N : ℝ) / (N : ℝ)

noncomputable def upperDensity (V : ℕ → ℕ → ℕ) (b : ℕ) : ℝ :=
  Filter.limsup (robustRatio V b) atTop

theorem robustRatio_bounds
    (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N) :
    ∀ b N : ℕ, 0 ≤ robustRatio V b N ∧ robustRatio V b N ≤ 1 := by
  intro b N
  constructor
  · rw [robustRatio]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hN : N = 0
    · subst N
      simp [robustRatio]
    · rw [robustRatio, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
      exact_mod_cast hV b N

theorem upperDensity_bounds
    (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N) :
    ∀ b : ℕ, 0 ≤ upperDensity V b ∧ upperDensity V b ≤ 1 := by
  intro b
  have h₀ : ∀ N : ℕ, 0 ≤ robustRatio V b N := fun N ↦ (robustRatio_bounds V hV b N).1
  have h₁ : ∀ N : ℕ, robustRatio V b N ≤ 1 := fun N ↦ (robustRatio_bounds V hV b N).2
  have hbddAbove : IsBoundedUnder (· ≤ ·) atTop (robustRatio V b) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall h₁)
  have hbddBelow : IsBoundedUnder (· ≥ ·) atTop (robustRatio V b) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall h₀)
  constructor
  · exact le_limsup_of_frequently_le (Frequently.of_forall h₀) hbddAbove
  · exact limsup_le_of_le hbddBelow.isCoboundedUnder_le (Eventually.of_forall h₁)

lemma halving_iterate
    (c : ℕ → ℝ)
    (hrec : ∀ b : ℕ, 1 ≤ b → c b ≤ (1 / 2 : ℝ) * c (b + 1)) :
    ∀ (b r : ℕ), 1 ≤ b → c b ≤ (1 / 2 : ℝ) ^ r * c (b + r) := by
  intro b r hb
  induction r with
  | zero => simp
  | succ r ih =>
      calc
        c b ≤ (1 / 2 : ℝ) ^ r * c (b + r) := ih
        _ ≤ (1 / 2 : ℝ) ^ r * ((1 / 2 : ℝ) * c (b + r + 1)) := by
          gcongr
          exact hrec (b + r) (by omega)
        _ = (1 / 2 : ℝ) ^ (r + 1) * c (b + (r + 1)) := by ring_nf

theorem density_zero_of_halving
    (c : ℕ → ℝ)
    (hnonneg : ∀ b : ℕ, 0 ≤ c b)
    (hone : ∀ b : ℕ, c b ≤ 1)
    (hrec : ∀ b : ℕ, 1 ≤ b → c b ≤ (1 / 2 : ℝ) * c (b + 1)) :
    c 1 = 0 := by
  apply le_antisymm ?_ (hnonneg 1)
  apply ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards with r
  calc
    c 1 ≤ (1 / 2 : ℝ) ^ r * c (1 + r) := halving_iterate c hrec 1 r (by omega)
    _ ≤ (1 / 2 : ℝ) ^ r := by
      nlinarith [hone (1 + r), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]

theorem tendsto_zero_of_nonneg_of_limsup_eq_zero
    (u : ℕ → ℝ)
    (hnonneg : ∀ n : ℕ, 0 ≤ u n)
    (hone : ∀ n : ℕ, u n ≤ 1)
    (hsup : Filter.limsup u atTop = 0) :
    Tendsto u atTop (nhds 0) := by
  have hbddAbove : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hone)
  have hbddBelow : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnonneg)
  apply tendsto_of_le_liminf_of_limsup_le
      (h := hbddAbove) (h' := hbddBelow) ?_ hsup.le
  exact le_liminf_of_le hbddAbove.isCoboundedUnder_ge (Eventually.of_forall hnonneg)

theorem upperDensity_one_eq_zero
    (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N)
    (hrec : ∀ b : ℕ, 1 ≤ b →
      upperDensity V b ≤ (1 / 2 : ℝ) * upperDensity V (b + 1)) :
    upperDensity V 1 = 0 := by
  apply density_zero_of_halving (upperDensity V)
  · exact fun b ↦ (upperDensity_bounds V hV b).1
  · exact fun b ↦ (upperDensity_bounds V hV b).2
  · exact hrec

theorem robust_ratio_tendsto_zero
    (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N)
    (hrec : ∀ b : ℕ, 1 ≤ b →
      upperDensity V b ≤ (1 / 2 : ℝ) * upperDensity V (b + 1)) :
    Tendsto (robustRatio V 1) atTop (nhds 0) := by
  apply tendsto_zero_of_nonneg_of_limsup_eq_zero
  · exact fun N ↦ (robustRatio_bounds V hV 1 N).1
  · exact fun N ↦ (robustRatio_bounds V hV 1 N).2
  · exact upperDensity_one_eq_zero V hV hrec

noncomputable def originalRatio (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  (L N : ℝ) / (N : ℝ)

theorem original_ratio_tendsto_zero
    (L : ℕ → ℕ) (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N)
    (hL : ∀ N : ℕ, L N ≤ V 1 N)
    (hrec : ∀ b : ℕ, 1 ≤ b →
      upperDensity V b ≤ (1 / 2 : ℝ) * upperDensity V (b + 1)) :
    Tendsto (originalRatio L) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ ↦ (0 : ℝ)) (h := robustRatio V 1) tendsto_const_nhds
    (robust_ratio_tendsto_zero V hV hrec)
  · exact Eventually.of_forall fun N ↦ by
      rw [originalRatio]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun N ↦ by
      by_cases hN : N = 0
      · subst N
        simp [originalRatio, robustRatio]
      · rw [originalRatio, robustRatio,
          div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast hL N

end Erdos872
end

-- Module: Erdos872R177.GameKernel
section
namespace Erdos872R177

open Finset

noncomputable section

abbrev Vertex := ℕ

def Comparable (x y : Vertex) : Prop := x ∣ y ∨ y ∣ x

instance comparableDecidable (x y : Vertex) : Decidable (Comparable x y) :=
  by
    unfold Comparable
    infer_instance

def board (N : ℕ) : Finset Vertex := Finset.Icc 1 N

def IsDownset (N : ℕ) (D : Finset Vertex) : Prop :=
  D ⊆ board N ∧
    ∀ x ∈ D, ∀ y ∈ board N, y ∣ x → y ∈ D

def IsUpset (D U : Finset Vertex) : Prop :=
  U ⊆ D ∧
    ∀ u ∈ U, ∀ v ∈ D, u ∣ v → v ∈ U

noncomputable def globalUpsets (D : Finset Vertex) : Finset (Finset Vertex) := by
  classical
  exact D.powerset.filter (IsUpset D)

lemma empty_mem_globalUpsets (D : Finset Vertex) : ∅ ∈ globalUpsets D := by
  classical
  simp [globalUpsets, IsUpset]

structure CoreState where
  selected : Finset Vertex
  erased : Finset Vertex
deriving DecidableEq

def emptyState : CoreState := ⟨∅, ∅⟩

def liveLegal (D : Finset Vertex) (s : CoreState) : Finset Vertex :=
  D.filter fun x =>
    x ∉ s.selected ∧
      x ∉ s.erased ∧
        ∀ y ∈ s.selected, ¬ Comparable x y

def selectState (s : CoreState) (x : Vertex) : CoreState :=
  { s with selected := insert x s.selected }

def eraseState (D : Finset Vertex) (s : CoreState)
    (U : Finset Vertex) : CoreState :=
  { s with erased := s.erased ∪ (liveLegal D s ∩ U) }

lemma liveLegal_erase_subset (D : Finset Vertex) (s : CoreState)
    (U : Finset Vertex) :
    liveLegal D (eraseState D s U) ⊆ liveLegal D s := by
  intro x hx
  simp only [liveLegal, mem_filter] at hx ⊢
  rcases hx with ⟨hxD, hxSelected, hxErased, hxIncomp⟩
  refine ⟨hxD, hxSelected, ?_, hxIncomp⟩
  simp only [eraseState, mem_union, mem_inter, not_or] at hxErased
  exact hxErased.1

lemma liveLegal_select_subset (D : Finset Vertex) (s : CoreState)
    (x : Vertex) :
    liveLegal D (selectState s x) ⊆ liveLegal D s := by
  intro y hy
  simp only [liveLegal, mem_filter] at hy ⊢
  rcases hy with ⟨hyD, hySelected, hyErased, hyIncomp⟩
  refine ⟨hyD, ?_, hyErased, ?_⟩
  · intro hy
    exact hySelected (by simp [selectState, hy])
  · intro z hz
    exact hyIncomp z (by simp [selectState, hz])

lemma selected_not_liveLegal (D : Finset Vertex) (s : CoreState)
    (x : Vertex) :
    x ∉ liveLegal D (selectState s x) := by
  simp [liveLegal, selectState]

lemma liveLegal_select_card_lt (D : Finset Vertex) (s : CoreState)
    (x : Vertex) (hx : x ∈ liveLegal D s) :
    (liveLegal D (selectState s x)).card < (liveLegal D s).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨liveLegal_select_subset D s x, ?_⟩
  intro heq
  have : x ∈ liveLegal D (selectState s x) := heq.symm ▸ hx
  exact selected_not_liveLegal D s x this

inductive Player
  | prolonger
  | shortener
deriving DecidableEq, Repr

inductive Actor
  | eraser
  | prolonger
  | shortener
deriving DecidableEq, Repr

inductive Phase
  | opening (remaining : ℕ)
  | regular (toMove : Player)
deriving DecidableEq, Repr

inductive Stage
  | beforeErase
  | actorAction
deriving DecidableEq, Repr

structure Pos where
  phase : Phase
  stage : Stage
  state : CoreState
deriving DecidableEq

inductive Action
  | erase (U : Finset Vertex)
  | select (x : Vertex)
  | pass
  | endOpening
deriving DecidableEq

def initialPos (b : ℕ) : Pos :=
  ⟨Phase.opening b, Stage.beforeErase, emptyState⟩

def actorAt (D : Finset Vertex) (p : Pos) : Option Actor :=
  if liveLegal D p.state = ∅ then
    none
  else
    match p.stage with
    | Stage.beforeErase => some Actor.eraser
    | Stage.actorAction =>
        match p.phase with
        | Phase.opening _ => some Actor.prolonger
        | Phase.regular Player.prolonger => some Actor.prolonger
        | Phase.regular Player.shortener => some Actor.shortener

def selectionActions (live : Finset Vertex) : Finset Action :=
  live.image Action.select

def erasureActions (D : Finset Vertex) : Finset Action :=
  (globalUpsets D).image Action.erase

def legalActions (D : Finset Vertex) (p : Pos) : Finset Action :=
  if liveLegal D p.state = ∅ then
    ∅
  else
    match p.stage with
    | Stage.beforeErase => erasureActions D
    | Stage.actorAction =>
        match p.phase with
        | Phase.opening 0 => {Action.endOpening}
        | Phase.opening (_ + 1) =>
            insert Action.endOpening (selectionActions (liveLegal D p.state))
        | Phase.regular Player.prolonger =>
            insert Action.pass (selectionActions (liveLegal D p.state))
        | Phase.regular Player.shortener =>
            selectionActions (liveLegal D p.state)

def step (D : Finset Vertex) (p : Pos) : Action → Pos
  | Action.erase U =>
      ⟨p.phase, Stage.actorAction, eraseState D p.state U⟩
  | Action.select x =>
      let s' := selectState p.state x
      match p.phase with
      | Phase.opening 0 => ⟨p.phase, p.stage, s'⟩
      | Phase.opening (r + 1) =>
          ⟨Phase.opening r, Stage.beforeErase, s'⟩
      | Phase.regular Player.prolonger =>
          ⟨Phase.regular Player.shortener, Stage.beforeErase, s'⟩
      | Phase.regular Player.shortener =>
          ⟨Phase.regular Player.prolonger, Stage.beforeErase, s'⟩
  | Action.pass =>
      ⟨Phase.regular Player.shortener, Stage.beforeErase, p.state⟩
  | Action.endOpening =>
      ⟨Phase.regular Player.shortener, Stage.beforeErase, p.state⟩

def score : Action → ℕ
  | Action.select _ => 1
  | _ => 0

def controlRank : Phase → Stage → ℕ
  | Phase.opening r, Stage.beforeErase => 2 * r + 5
  | Phase.opening r, Stage.actorAction => 2 * r + 4
  | Phase.regular Player.prolonger, Stage.beforeErase => 3
  | Phase.regular Player.prolonger, Stage.actorAction => 2
  | Phase.regular Player.shortener, Stage.beforeErase => 1
  | Phase.regular Player.shortener, Stage.actorAction => 0

def gameMeasure (D : Finset Vertex) (p : Pos) : ℕ :=
  4 * (liveLegal D p.state).card + controlRank p.phase p.stage

private lemma erase_measure_lt (D : Finset Vertex) (p : Pos)
    (U : Finset Vertex) (hstage : p.stage = Stage.beforeErase) :
    gameMeasure D (step D p (Action.erase U)) < gameMeasure D p := by
  have hcard :
      (liveLegal D (eraseState D p.state U)).card ≤
        (liveLegal D p.state).card :=
    Finset.card_le_card (liveLegal_erase_subset D p.state U)
  cases p with
  | mk phase stage state =>
      change stage = Stage.beforeErase at hstage
      subst stage
      simp only at hcard
      cases phase with
      | opening r => simp [gameMeasure, step, controlRank]; omega
      | regular who =>
          cases who <;> simp [gameMeasure, step, controlRank] <;> omega

private lemma select_measure_lt (D : Finset Vertex) (p : Pos)
    (x : Vertex) (hx : x ∈ liveLegal D p.state)
    (hstage : p.stage = Stage.actorAction)
    (hlegalPhase :
      match p.phase with
      | Phase.opening 0 => False
      | _ => True) :
    gameMeasure D (step D p (Action.select x)) < gameMeasure D p := by
  have hcard := liveLegal_select_card_lt D p.state x hx
  cases p with
  | mk phase stage state =>
      change stage = Stage.actorAction at hstage
      subst stage
      simp only at hcard
      cases phase with
      | opening r =>
          cases r with
          | zero => simp at hlegalPhase
          | succ r =>
              simp [gameMeasure, step, controlRank]
              omega
      | regular who =>
          cases who <;> simp [gameMeasure, step, controlRank] <;> omega

theorem gameMeasure_step_lt (D : Finset Vertex) (p : Pos) (a : Action)
    (ha : a ∈ legalActions D p) :
    gameMeasure D (step D p a) < gameMeasure D p := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · rename_i hlive
    cases hstage : p.stage with
    | beforeErase =>
        simp only [hstage] at ha
        unfold erasureActions at ha
        simp only [mem_image] at ha
        rcases ha with ⟨U, hU, rfl⟩
        exact erase_measure_lt D p U hstage
    | actorAction =>
        simp only [hstage] at ha
        cases hphase : p.phase with
        | opening r =>
            cases r with
            | zero =>
                simp only [hphase, mem_singleton] at ha
                subst a
                cases p with
                | mk phase stage state =>
                    simp only at hphase hstage
                    subst phase
                    subst stage
                    simp [gameMeasure, step, controlRank]
            | succ r =>
                simp only [hphase, mem_insert,
                  selectionActions, mem_image] at ha
                rcases ha with ha | ⟨x, hx, rfl⟩
                · subst a
                  cases p with
                  | mk phase stage state =>
                      simp only at hphase hstage
                      subst phase
                      subst stage
                      simp [gameMeasure, step, controlRank]
                · exact select_measure_lt D p x hx hstage (by simp [hphase])
        | regular who =>
            cases who with
            | prolonger =>
                simp only [hphase, mem_insert, selectionActions, mem_image] at ha
                rcases ha with ha | ⟨x, hx, rfl⟩
                · subst a
                  cases p with
                  | mk phase stage state =>
                      simp only at hphase hstage
                      subst phase
                      subst stage
                      simp [gameMeasure, step, controlRank]
                · exact select_measure_lt D p x hx hstage (by simp [hphase])
            | shortener =>
                simp only [hphase, selectionActions, mem_image] at ha
                rcases ha with ⟨x, hx, rfl⟩
                exact select_measure_lt D p x hx hstage (by simp [hphase])

end

end Erdos872R177
end

-- Module: Erdos872R177.GameValue
section
namespace Erdos872R177

open Finset

noncomputable section

lemma score_add_liveLegal_step_le (D : Finset Vertex) (p : Pos) (a : Action)
    (ha : a ∈ legalActions D p) :
    score a + (liveLegal D (step D p a).state).card ≤
      (liveLegal D p.state).card := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · rename_i hlive
    cases hstage : p.stage with
    | beforeErase =>
        simp only [hstage] at ha
        unfold erasureActions at ha
        simp only [mem_image] at ha
        rcases ha with ⟨U, hU, rfl⟩
        simpa [score, step] using
          Finset.card_le_card (liveLegal_erase_subset D p.state U)
    | actorAction =>
        simp only [hstage] at ha
        cases hphase : p.phase with
        | opening r =>
            cases r with
            | zero =>
                simp only [hphase, mem_singleton] at ha
                subst a
                simp [score, step]
            | succ r =>
                simp only [hphase, mem_insert, selectionActions, mem_image] at ha
                rcases ha with ha | ⟨x, hx, rfl⟩
                · subst a
                  simp [score, step]
                · have hcard := liveLegal_select_card_lt D p.state x hx
                  simp [score, step, hphase]
                  omega
        | regular who =>
            cases who with
            | prolonger =>
                simp only [hphase, mem_insert, selectionActions, mem_image] at ha
                rcases ha with ha | ⟨x, hx, rfl⟩
                · subst a
                  simp [score, step]
                · have hcard := liveLegal_select_card_lt D p.state x hx
                  simp [score, step, hphase]
                  omega
            | shortener =>
                simp only [hphase, selectionActions, mem_image] at ha
                rcases ha with ⟨x, hx, rfl⟩
                have hcard := liveLegal_select_card_lt D p.state x hx
                simp [score, step, hphase]
                omega

noncomputable def gameValue (D : Finset Vertex) (p : Pos) : ℕ :=
  if h : (legalActions D p).Nonempty then
    let actions := (legalActions D p).attach
    let hActions : actions.Nonempty := h.attach
    let continuation := fun a : {a // a ∈ legalActions D p} =>
      score a.1 + gameValue D (step D p a.1)
    match actorAt D p with
    | some Actor.shortener => actions.inf' hActions continuation
    | some Actor.eraser => actions.sup' hActions continuation
    | some Actor.prolonger => actions.sup' hActions continuation
    | none => 0
  else
    0
termination_by gameMeasure D p
decreasing_by
  exact gameMeasure_step_lt D p _ a.property

theorem gameValue_le_liveLegal_card (D : Finset Vertex) (p : Pos) :
    gameValue D p ≤ (liveLegal D p.state).card := by
  induction p using (measure (gameMeasure D)).wf.induction with
  | h p ih =>
      rw [gameValue]
      split
      · rename_i hActions
        dsimp only
        let actions := (legalActions D p).attach
        let continuation := fun a : {a // a ∈ legalActions D p} =>
          score a.1 + gameValue D (step D p a.1)
        have hAttached : actions.Nonempty := hActions.attach
        have hContinuation :
            ∀ a ∈ actions,
              continuation a ≤ (liveLegal D p.state).card := by
          intro a ha
          have hrec :
              gameValue D (step D p a.1) ≤
                (liveLegal D (step D p a.1).state).card :=
            ih (step D p a.1) (gameMeasure_step_lt D p a.1 a.2)
          have hbudget := score_add_liveLegal_step_le D p a.1 a.2
          dsimp only [continuation]
          omega
        cases hActor : actorAt D p with
        | none => simp
        | some actor =>
            cases actor with
            | eraser =>
                exact Finset.sup'_le hAttached continuation hContinuation
            | prolonger =>
                exact Finset.sup'_le hAttached continuation hContinuation
            | shortener =>
                obtain ⟨a, ha⟩ := hAttached
                exact (Finset.inf'_le continuation ha).trans
                  (hContinuation a ha)
      · simp

def v (b : ℕ) (D : Finset Vertex) : ℕ :=
  gameValue D (initialPos b)

theorem v_le_card (b : ℕ) (D : Finset Vertex) :
    v b D ≤ D.card := by
  simpa [v, initialPos, emptyState, liveLegal] using
    gameValue_le_liveLegal_card D (initialPos b)

noncomputable def downsets (N : ℕ) : Finset (Finset Vertex) := by
  classical
  exact (board N).powerset.filter (IsDownset N)

lemma mem_downsets_iff {N : ℕ} {D : Finset Vertex} :
    D ∈ downsets N ↔ IsDownset N D := by
  classical
  simp [downsets, IsDownset]

lemma empty_mem_downsets (N : ℕ) : ∅ ∈ downsets N := by
  rw [mem_downsets_iff]
  simp [IsDownset]

def V (b N : ℕ) : ℕ :=
  (downsets N).sup (v b)

theorem V_le (b N : ℕ) : V b N ≤ N := by
  unfold V
  apply Finset.sup_le
  intro D hD
  have hDown : IsDownset N D := mem_downsets_iff.mp hD
  exact (v_le_card b D).trans <| by
    have hcard : D.card ≤ (board N).card :=
      Finset.card_le_card hDown.1
    simpa [board] using hcard

end

end Erdos872R177
end

-- Module: Erdos872R177.OriginalComparison
section
namespace Erdos872R177

open Finset

def originalBoard (n : ℕ) : Finset Vertex := Finset.Icc 2 n

def afterSelect (live : Finset Vertex) (x : Vertex) : Finset Vertex :=
  live.filter fun y ↦ ¬Comparable x y

theorem full_board_isDownset (n : ℕ) : IsDownset n (board n) := by
  constructor
  · exact fun _ hx ↦ hx
  · intro x hx y hy _
    exact hy

theorem one_killed_by_first_move
    {n x : ℕ} (_hx : x ∈ originalBoard n) :
    1 ∉ afterSelect (board n) x := by
  simp only [afterSelect, mem_filter, board, mem_Icc, not_and]
  intro _
  simp [Comparable]

theorem after_first_move_boards_agree
    {n x : ℕ} (_hx : x ∈ originalBoard n) :
    afterSelect (board n) x = afterSelect (originalBoard n) x := by
  ext y
  by_cases hcomp : Comparable x y
  · simp [afterSelect, hcomp]
  · have hyne : y ≠ 1 := by
      intro hyeq
      subst y
      exact hcomp (Or.inr (one_dvd x))
    simp only [afterSelect, mem_filter, board, originalBoard, mem_Icc, hcomp,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hy1, hyn⟩
      exact ⟨Nat.lt_of_le_of_ne hy1 (Ne.symm hyne), hyn⟩
    · rintro ⟨hy2, hyn⟩
      exact ⟨le_trans (by decide : 1 ≤ 2) hy2, hyn⟩

end Erdos872R177
end

-- Module: Erdos872R177.OriginalValue
section
namespace Erdos872R177

open Finset

noncomputable section

lemma afterSelect_subset (live : Finset Vertex) (x : Vertex) :
    afterSelect live x ⊆ live := by
  intro y hy
  exact (Finset.mem_filter.mp hy).1

lemma selected_not_mem_afterSelect (live : Finset Vertex) (x : Vertex) :
    x ∉ afterSelect live x := by
  simp [afterSelect, Comparable]

lemma afterSelect_card_lt (live : Finset Vertex) (x : Vertex)
    (hx : x ∈ live) :
    (afterSelect live x).card < live.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨afterSelect_subset live x, ?_⟩
  intro heq
  exact selected_not_mem_afterSelect live x (heq.symm ▸ hx)

def originalMeasure (who : Player) (live : Finset Vertex) : ℕ :=
  2 * live.card +
    match who with
    | Player.prolonger => 1
    | Player.shortener => 0

noncomputable def originalValue (who : Player) (live : Finset Vertex) : ℕ :=
  if h : live.Nonempty then
    let actions := live.attach
    let hActions : actions.Nonempty := h.attach
    let continuation := fun x : {x // x ∈ live} =>
      1 + originalValue
        (match who with
         | Player.prolonger => Player.shortener
         | Player.shortener => Player.prolonger)
        (afterSelect live x.1)
    match who with
    | Player.prolonger => actions.sup' hActions continuation
    | Player.shortener => actions.inf' hActions continuation
  else
    0
termination_by originalMeasure who live
decreasing_by
  have hcard := afterSelect_card_lt live x.1 x.2
  cases who <;> simp [originalMeasure] <;> omega

def L (n : ℕ) : ℕ :=
  originalValue Player.prolonger (originalBoard n)

lemma liveLegal_selectState_eq_afterSelect (D : Finset Vertex)
    (s : CoreState) (x : Vertex) :
    liveLegal D (selectState s x) = afterSelect (liveLegal D s) x := by
  ext y
  simp only [liveLegal, afterSelect, mem_filter]
  simp only [selectState, mem_insert, not_or]
  constructor
  · rintro ⟨hyD, ⟨hyx, hySelected⟩, hyErased, hyIncomp⟩
    refine ⟨⟨hyD, hySelected, hyErased, ?_⟩, ?_⟩
    · intro z hz
      exact hyIncomp z (Or.inr hz)
    · simpa [Comparable, or_comm] using hyIncomp x (Or.inl rfl)
  · rintro ⟨⟨hyD, hySelected, hyErased, hyIncomp⟩, hyxComp⟩
    refine ⟨hyD, ?_, hyErased, ?_⟩
    · refine ⟨?_, hySelected⟩
      intro hyx
      subst y
      exact hyxComp (Or.inl dvd_rfl)
    · intro z hz
      rcases hz with rfl | hz
      · simpa [Comparable, or_comm] using hyxComp
      · exact hyIncomp z hz

lemma eraseState_empty (D : Finset Vertex) (s : CoreState) :
    eraseState D s ∅ = s := by
  cases s
  simp [eraseState]

lemma continuation_le_gameValue_of_max
    (D : Finset Vertex) (p : Pos) (a : Action)
    (ha : a ∈ legalActions D p)
    (hactor : actorAt D p = some Actor.eraser ∨
      actorAt D p = some Actor.prolonger) :
    score a + gameValue D (step D p a) ≤ gameValue D p := by
  have hActions : (legalActions D p).Nonempty := ⟨a, ha⟩
  conv_rhs => rw [gameValue]
  simp only [dif_pos hActions]
  let aa : {a // a ∈ legalActions D p} := ⟨a, ha⟩
  have haa : aa ∈ (legalActions D p).attach := by simp [aa]
  rcases hactor with hactor | hactor
  · rw [hactor]
    exact Finset.le_sup'
      (fun z : {a // a ∈ legalActions D p} =>
        score z.1 + gameValue D (step D p z.1)) haa
  · rw [hactor]
    exact Finset.le_sup'
      (fun z : {a // a ∈ legalActions D p} =>
        score z.1 + gameValue D (step D p z.1)) haa

lemma le_gameValue_of_shortener
    (D : Finset Vertex) (p : Pos) (k : ℕ)
    (hactor : actorAt D p = some Actor.shortener)
    (hActions : (legalActions D p).Nonempty)
    (hbound : ∀ a ∈ legalActions D p,
      k ≤ score a + gameValue D (step D p a)) :
    k ≤ gameValue D p := by
  conv_rhs => rw [gameValue]
  simp only [dif_pos hActions]
  rw [hactor]
  apply Finset.le_inf'
  intro a ha
  exact hbound a.1 a.2

lemma gameValue_after_empty_erasure_le
    (D : Finset Vertex) (s : CoreState) (phase : Phase)
    (hlive : (liveLegal D s).Nonempty) :
    gameValue D ⟨phase, Stage.actorAction, s⟩ ≤
      gameValue D ⟨phase, Stage.beforeErase, s⟩ := by
  let p : Pos := ⟨phase, Stage.beforeErase, s⟩
  have ha : Action.erase ∅ ∈ legalActions D p := by
    simp [p, legalActions, Finset.Nonempty.ne_empty hlive, erasureActions,
      empty_mem_globalUpsets]
  have hmax : actorAt D p = some Actor.eraser := by
    simp [p, actorAt, Finset.Nonempty.ne_empty hlive]
  have h := continuation_le_gameValue_of_max D p (Action.erase ∅) ha (Or.inl hmax)
  simpa [p, score, step, eraseState_empty] using h

theorem originalValue_le_regular_gameValue
    (D : Finset Vertex) (s : CoreState) (who : Player) :
    originalValue who (liveLegal D s) ≤
      gameValue D ⟨Phase.regular who, Stage.beforeErase, s⟩ := by
  generalize hm : originalMeasure who (liveLegal D s) = m
  induction m using Nat.strong_induction_on generalizing who s with
  | ind m ih =>
      by_cases hlive : (liveLegal D s).Nonempty
      · apply le_trans ?_ (gameValue_after_empty_erasure_le D s (.regular who) hlive)
        cases who with
        | prolonger =>
            conv_lhs => rw [originalValue]
            simp only [dif_pos hlive]
            apply Finset.sup'_le
            intro x hxAttach
            have hcard := afterSelect_card_lt (liveLegal D s) x.1 x.2
            let s' := selectState s x.1
            have hmeasure :
                originalMeasure Player.shortener (liveLegal D s') < m := by
              rw [liveLegal_selectState_eq_afterSelect]
              rw [← hm]
              simp [originalMeasure]
              omega
            have hIH := ih _ hmeasure s' Player.shortener rfl
            have hselect : Action.select x.1 ∈
                legalActions D
                  ⟨Phase.regular Player.prolonger, Stage.actorAction, s⟩ := by
              simp [legalActions, Finset.Nonempty.ne_empty hlive,
                selectionActions, x.2]
            have hactor :
                actorAt D
                    ⟨Phase.regular Player.prolonger, Stage.actorAction, s⟩ =
                  some Actor.prolonger := by
              simp [actorAt, Finset.Nonempty.ne_empty hlive]
            have hrobust := continuation_le_gameValue_of_max D
              ⟨Phase.regular Player.prolonger, Stage.actorAction, s⟩
              (Action.select x.1) hselect (Or.inr hactor)
            dsimp only [s'] at hIH
            rw [liveLegal_selectState_eq_afterSelect] at hIH
            simp [score, step] at hrobust
            exact (Nat.add_le_add_left hIH 1).trans hrobust
        | shortener =>
            let p : Pos :=
              ⟨Phase.regular Player.shortener, Stage.actorAction, s⟩
            have hactor : actorAt D p = some Actor.shortener := by
              simp [p, actorAt, Finset.Nonempty.ne_empty hlive]
            have hne : liveLegal D s ≠ ∅ := Finset.Nonempty.ne_empty hlive
            have hActions : (legalActions D p).Nonempty := by
              obtain ⟨x, hx⟩ := hlive
              refine ⟨Action.select x, ?_⟩
              simp [p, legalActions, hne, selectionActions, hx]
            apply le_gameValue_of_shortener D p
              (originalValue Player.shortener (liveLegal D s)) hactor hActions
            intro a ha
            have ha' := ha
            simp only [p, legalActions, hne, if_false,
              selectionActions, mem_image] at ha'
            rcases ha' with ⟨x, hx, rfl⟩
            have hOrigAction :
                originalValue Player.shortener (liveLegal D s) ≤
                  1 + originalValue Player.prolonger
                    (afterSelect (liveLegal D s) x) := by
              conv_lhs => rw [originalValue]
              simp only [dif_pos hlive]
              let xx : {x // x ∈ liveLegal D s} := ⟨x, hx⟩
              exact Finset.inf'_le
                (fun z : {x // x ∈ liveLegal D s} =>
                  1 + originalValue Player.prolonger
                    (afterSelect (liveLegal D s) z.1))
                (show xx ∈ (liveLegal D s).attach by simp [xx])
            let s' := selectState s x
            have hcard := afterSelect_card_lt (liveLegal D s) x hx
            have hmeasure :
                originalMeasure Player.prolonger (liveLegal D s') < m := by
              rw [liveLegal_selectState_eq_afterSelect]
              rw [← hm]
              simp [originalMeasure]
              omega
            have hIH := ih _ hmeasure s' Player.prolonger rfl
            dsimp only [s'] at hIH
            rw [liveLegal_selectState_eq_afterSelect] at hIH
            simp [p, score, step]
            exact hOrigAction.trans (Nat.add_le_add_left hIH 1)
      · rw [originalValue.eq_def]
        simp only [dif_neg hlive]
        exact Nat.zero_le _

lemma v_full_board_le_V (b N : ℕ) : v b (board N) ≤ V b N := by
  unfold V
  apply Finset.le_sup
  exact mem_downsets_iff.mpr (full_board_isDownset N)

theorem L_le_v_one_full (n : ℕ) (hn : 2 ≤ n) :
    L n ≤ v 1 (board n) := by
  have hOriginal : (originalBoard n).Nonempty := by
    refine ⟨2, ?_⟩
    simp [originalBoard, hn]
  unfold L
  rw [originalValue]
  simp only [dif_pos hOriginal]
  apply Finset.sup'_le
  intro x hxAttach
  let sX : CoreState := selectState emptyState x.1
  let p0 : Pos := ⟨Phase.opening 1, Stage.beforeErase, emptyState⟩
  let p1 : Pos := ⟨Phase.opening 1, Stage.actorAction, emptyState⟩
  let p2 : Pos := ⟨Phase.opening 0, Stage.beforeErase, sX⟩
  let p3 : Pos := ⟨Phase.opening 0, Stage.actorAction, sX⟩
  let p4 : Pos :=
    ⟨Phase.regular Player.shortener, Stage.beforeErase, sX⟩
  have hxOriginal : x.1 ∈ originalBoard n := x.2
  have hxFull : x.1 ∈ board n := by
    have hxBounds := Finset.mem_Icc.mp hxOriginal
    exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hxBounds.1,
      hxBounds.2⟩
  have hFullLive : (liveLegal (board n) emptyState).Nonempty := by
    refine ⟨x.1, ?_⟩
    simpa [liveLegal, emptyState] using hxFull
  have hBoardNonempty : board n ≠ ∅ := by
    simpa [liveLegal, emptyState] using Finset.Nonempty.ne_empty hFullLive
  have hFirstErase : gameValue (board n) p1 ≤ gameValue (board n) p0 := by
    simpa [p0, p1] using
      gameValue_after_empty_erasure_le (board n) emptyState
        (Phase.opening 1) hFullLive
  have hSelectLegal :
      Action.select x.1 ∈ legalActions (board n) p1 := by
    simp [p1, legalActions, hBoardNonempty,
      selectionActions, liveLegal, emptyState, hxFull]
  have hOpeningActor :
      actorAt (board n) p1 = some Actor.prolonger := by
    simp [p1, actorAt, Finset.Nonempty.ne_empty hFullLive]
  have hFirstSelect :
      1 + gameValue (board n) p2 ≤ gameValue (board n) p1 := by
    have h := continuation_le_gameValue_of_max (board n) p1
      (Action.select x.1) hSelectLegal (Or.inr hOpeningActor)
    simpa [p1, p2, sX, score, step] using h
  have hLiveEq :
      liveLegal (board n) sX =
        afterSelect (originalBoard n) x.1 := by
    calc
      liveLegal (board n) sX =
          afterSelect (liveLegal (board n) emptyState) x.1 := by
            simp [sX, liveLegal_selectState_eq_afterSelect]
      _ = afterSelect (board n) x.1 := by
            simp [liveLegal, emptyState]
      _ = afterSelect (originalBoard n) x.1 :=
            after_first_move_boards_agree hxOriginal
  have hChildToP2 :
      originalValue Player.shortener
          (afterSelect (originalBoard n) x.1) ≤
        gameValue (board n) p2 := by
    by_cases hRemaining : (liveLegal (board n) sX).Nonempty
    · have hSecondErase :
          gameValue (board n) p3 ≤ gameValue (board n) p2 := by
        simpa [p2, p3] using
          gameValue_after_empty_erasure_le (board n) sX
            (Phase.opening 0) hRemaining
      have hEndLegal : Action.endOpening ∈ legalActions (board n) p3 := by
        simp [p3, legalActions, Finset.Nonempty.ne_empty hRemaining]
      have hEndActor : actorAt (board n) p3 = some Actor.prolonger := by
        simp [p3, actorAt, Finset.Nonempty.ne_empty hRemaining]
      have hEnd : gameValue (board n) p4 ≤ gameValue (board n) p3 := by
        have h := continuation_le_gameValue_of_max (board n) p3
          Action.endOpening hEndLegal (Or.inr hEndActor)
        simpa [p3, p4, score, step] using h
      have hContinuation :
          originalValue Player.shortener
              (afterSelect (originalBoard n) x.1) ≤
            gameValue (board n) p4 := by
        have h := originalValue_le_regular_gameValue
          (board n) sX Player.shortener
        simpa [p4, hLiveEq] using h
      exact hContinuation.trans (hEnd.trans hSecondErase)
    · have hEmpty : liveLegal (board n) sX = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hRemaining
      have hChildZero :
          originalValue Player.shortener
              (afterSelect (originalBoard n) x.1) = 0 := by
        rw [← hLiveEq, hEmpty, originalValue.eq_def]
        simp
      have hP2Zero : gameValue (board n) p2 = 0 := by
        conv_lhs => rw [gameValue]
        simp [p2, legalActions, hEmpty]
      rw [hChildZero, hP2Zero]
  have hScored :
      1 + originalValue Player.shortener
          (afterSelect (originalBoard n) x.1) ≤
        gameValue (board n) p1 :=
    (Nat.add_le_add_left hChildToP2 1).trans hFirstSelect
  have hToInitial := hScored.trans hFirstErase
  simpa [v, initialPos, p0] using hToInitial

theorem L_le_V_one (n : ℕ) (hn : 2 ≤ n) :
    L n ≤ V 1 n :=
  (L_le_v_one_full n hn).trans (v_full_board_le_V 1 n)

end

end Erdos872R177
end

-- Module: Erdos872R177.Bridge
section
open Filter

namespace Erdos872R177

lemma originalBoard_eq_empty_of_lt_two {n : ℕ} (hn : n < 2) :
    originalBoard n = ∅ := by
  exact Finset.Icc_eq_empty (Nat.not_le_of_lt hn)

lemma L_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : L n = 0 := by
  rw [L, originalBoard_eq_empty_of_lt_two hn]
  simp [originalValue]

theorem L_le_V_one_all (n : ℕ) : L n ≤ V 1 n := by
  by_cases hn : 2 ≤ n
  · exact L_le_V_one n hn
  · rw [L_eq_zero_of_lt_two (by omega)]
    exact Nat.zero_le _

theorem conditional_main
    (hrec : ∀ b : ℕ, 1 ≤ b →
      Erdos872.upperDensity V b ≤
        (1 / 2 : ℝ) * Erdos872.upperDensity V (b + 1)) :
    Tendsto (Erdos872.originalRatio L) atTop (nhds 0) := by
  exact Erdos872.original_ratio_tendsto_zero L V V_le L_le_V_one_all hrec

end Erdos872R177
end

-- Module: Erdos872R177.ConeProjection
section
namespace Erdos872

theorem coneProjection_quotients_coprime
    {r t : ℕ} (hgcd : 0 < Nat.gcd r t) :
    Nat.Coprime (r / Nat.gcd r t) (t / Nat.gcd r t) := by
  exact Nat.coprime_div_gcd_div_gcd hgcd

theorem coneProjection_outside
    {r t m : ℕ} (hgcd : 0 < Nat.gcd r t) :
    r ∣ t * m ↔ r / Nat.gcd r t ∣ m := by
  let g := Nat.gcd r t
  let q := r / g
  let s := t / g
  have hg : 0 < g := by simpa [g] using hgcd
  have hcop : Nat.Coprime q s := by
    simpa [q, s, g] using coneProjection_quotients_coprime hgcd
  have hr_eq : r = q * g := by
    simpa [q, g] using (Nat.div_mul_cancel (Nat.gcd_dvd_left r t)).symm
  have ht_eq : t = s * g := by
    simpa [s, g] using (Nat.div_mul_cancel (Nat.gcd_dvd_right r t)).symm
  change r ∣ t * m ↔ q ∣ m
  constructor
  · intro h
    rw [hr_eq, ht_eq] at h
    have hcancel : q ∣ s * m := by
      apply (Nat.mul_dvd_mul_iff_left hg).mp
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    exact hcop.dvd_of_dvd_mul_left hcancel
  · intro h
    rw [hr_eq, ht_eq]
    have hcancel : q ∣ s * m := dvd_mul_of_dvd_right h s
    have hlift := (Nat.mul_dvd_mul_iff_left hg).mpr hcancel
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlift

theorem coneProjection_internal
    {t m₁ m₂ : ℕ} (ht : 0 < t) :
    t * m₁ ∣ t * m₂ ↔ m₁ ∣ m₂ := by
  exact Nat.mul_dvd_mul_iff_left ht

end Erdos872
end

-- Module: Erdos872R177.ConeOrder
section
namespace Erdos872

def DivDownset (D : Finset ℕ) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ∈ D → y ∣ x → y ∈ D

def DivUpsetIn (D U : Finset ℕ) : Prop :=
  U ⊆ D ∧ ∀ ⦃x y : ℕ⦄, x ∈ U → y ∈ D → x ∣ y → y ∈ U

def quotientCone (D : Finset ℕ) (N t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N / t)).filter fun m ↦ t * m ∈ D

theorem quotientCone_downset
    {D : Finset ℕ} {N t : ℕ} (hD : DivDownset D) (ht : 0 < t) :
    DivDownset (quotientCone D N t) := by
  intro x y hx hyx
  rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxD⟩
  rcases Finset.mem_Icc.mp hxIcc with ⟨hxOne, hxTop⟩
  have hxPos : 0 < x := by omega
  have hyPos : 0 < y := Nat.pos_of_dvd_of_pos hyx hxPos
  have hyxLe : y ≤ x := Nat.le_of_dvd hxPos hyx
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · omega
  · exact hyxLe.trans hxTop
  · exact hD hxD ((coneProjection_internal ht).2 hyx)

theorem quotientCone_projected_upset
    {D U : Finset ℕ} {N t : ℕ} (hU : DivUpsetIn D U) (ht : 0 < t) :
    DivUpsetIn (quotientCone D N t) (quotientCone U N t) := by
  constructor
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmU⟩
    exact Finset.mem_filter.mpr ⟨hmIcc, hU.1 hmU⟩
  · intro x y hx hy hxy
    rcases Finset.mem_filter.mp hx with ⟨_, hxU⟩
    rcases Finset.mem_filter.mp hy with ⟨hyIcc, hyD⟩
    refine Finset.mem_filter.mpr ⟨hyIcc, ?_⟩
    exact hU.2 hxU hyD ((coneProjection_internal ht).2 hxy)

theorem quotientCone_internal_dvd
    {t m₁ m₂ : ℕ} (ht : 0 < t) :
    t * m₁ ∣ t * m₂ ↔ m₁ ∣ m₂ := by
  exact coneProjection_internal ht

end Erdos872
end

-- Module: Erdos872R177.GameStrategies
section
namespace Erdos872R177

open Finset

noncomputable section

lemma legalActions_nonempty_of_actorAt
    (D : Finset Vertex) (p : Pos) (who : Actor)
    (hactor : actorAt D p = some who) :
    (legalActions D p).Nonempty := by
  unfold actorAt at hactor
  split at hactor
  · contradiction
  · rename_i hlive
    unfold legalActions
    rw [if_neg hlive]
    cases hstage : p.stage with
    | beforeErase =>
        refine ⟨Action.erase ∅, ?_⟩
        simp [hstage, erasureActions, empty_mem_globalUpsets]
    | actorAction =>
        cases hphase : p.phase with
        | opening r =>
            cases r with
            | zero => exact ⟨Action.endOpening, by simp [hstage, hphase]⟩
            | succ r => exact ⟨Action.endOpening, by simp [hstage, hphase]⟩
        | regular player =>
            cases player with
            | prolonger => exact ⟨Action.pass, by simp [hstage, hphase]⟩
            | shortener =>
                have hnonempty : (liveLegal D p.state).Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr hlive
                obtain ⟨x, hx⟩ := hnonempty
                refine ⟨Action.select x, ?_⟩
                simp [hstage, hphase, selectionActions, hx]

lemma legalActions_eq_empty_of_actorAt_none
    (D : Finset Vertex) (p : Pos)
    (hactor : actorAt D p = none) :
    legalActions D p = ∅ := by
  unfold actorAt at hactor
  split at hactor
  · rename_i hlive
    simp [legalActions, hlive]
  · cases hstage : p.stage <;> simp [hstage] at hactor
    cases hphase : p.phase <;> simp [hphase] at hactor
    rename_i player
    cases player <;> simp at hactor

inductive History (D : Finset Vertex) (start : Pos) : Pos → Type
  | root : History D start start
  | snoc {p : Pos} (h : History D start p) (a : Action)
      (ha : a ∈ legalActions D p) :
      History D start (step D p a)

abbrev Strategy (who : Actor) (D : Finset Vertex) (start : Pos) :=
  ∀ {p : Pos}, History D start p → actorAt D p = some who →
    {a // a ∈ legalActions D p}

noncomputable def playFrom
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start) : ℕ :=
  match hactor : actorAt D p with
  | none => 0
  | some Actor.shortener =>
      let a := sigmaS h hactor
      score a.1 + playFrom (History.snoc h a.1 a.2) sigmaS sigmaP sigmaE
  | some Actor.prolonger =>
      let a := sigmaP h hactor
      score a.1 + playFrom (History.snoc h a.1 a.2) sigmaS sigmaP sigmaE
  | some Actor.eraser =>
      let a := sigmaE h hactor
      score a.1 + playFrom (History.snoc h a.1 a.2) sigmaS sigmaP sigmaE
termination_by gameMeasure D p
decreasing_by
  all_goals
    apply gameMeasure_step_lt
    exact a.property

def playLength
    {D : Finset Vertex} {start : Pos}
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start) : ℕ :=
  playFrom History.root sigmaS sigmaP sigmaE

private def outcome (D : Finset Vertex) (p : Pos)
    (a : {a // a ∈ legalActions D p}) : ℕ :=
  score a.1 + gameValue D (step D p a.1)

private noncomputable def minimizingAction
    (D : Finset Vertex) (p : Pos)
    (hactor : actorAt D p = some Actor.shortener) :
    {a // a ∈ legalActions D p} := by
  let hActions := legalActions_nonempty_of_actorAt D p Actor.shortener hactor
  let attached := (legalActions D p).attach
  exact Classical.choose
    (Finset.exists_mem_eq_inf' hActions.attach (outcome D p))

private noncomputable def maximizingAction
    (D : Finset Vertex) (p : Pos) (who : Actor)
    (hactor : actorAt D p = some who) :
    {a // a ∈ legalActions D p} := by
  let hActions := legalActions_nonempty_of_actorAt D p who hactor
  exact Classical.choose
    (Finset.exists_mem_eq_sup' hActions.attach (outcome D p))

private lemma minimizingAction_spec
    (D : Finset Vertex) (p : Pos)
    (hactor : actorAt D p = some Actor.shortener) :
    outcome D p (minimizingAction D p hactor) = gameValue D p := by
  let hActions := legalActions_nonempty_of_actorAt D p Actor.shortener hactor
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_inf' hActions.attach (outcome D p))
  conv_rhs => rw [gameValue]
  simp only [dif_pos hActions]
  rw [hactor]
  exact hspec.2.symm

private lemma maximizingAction_spec
    (D : Finset Vertex) (p : Pos) (who : Actor)
    (hactor : actorAt D p = some who)
    (hne : who ≠ Actor.shortener) :
    outcome D p (maximizingAction D p who hactor) = gameValue D p := by
  let hActions := legalActions_nonempty_of_actorAt D p who hactor
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_sup' hActions.attach (outcome D p))
  conv_rhs => rw [gameValue]
  simp only [dif_pos hActions]
  cases who with
  | eraser => rw [hactor]; exact hspec.2.symm
  | prolonger => rw [hactor]; exact hspec.2.symm
  | shortener => contradiction

private lemma outcome_le_gameValue_of_max
    (D : Finset Vertex) (p : Pos) (who : Actor)
    (hactor : actorAt D p = some who)
    (hne : who ≠ Actor.shortener)
    (a : {a // a ∈ legalActions D p}) :
    outcome D p a ≤ gameValue D p := by
  let hActions := legalActions_nonempty_of_actorAt D p who hactor
  conv_rhs => rw [gameValue]
  simp only [dif_pos hActions]
  cases who with
  | eraser =>
      rw [hactor]
      exact Finset.le_sup' (outcome D p) (by simp)
  | prolonger =>
      rw [hactor]
      exact Finset.le_sup' (outcome D p) (by simp)
  | shortener => contradiction

private lemma gameValue_le_outcome_of_shortener
    (D : Finset Vertex) (p : Pos)
    (hactor : actorAt D p = some Actor.shortener)
    (a : {a // a ∈ legalActions D p}) :
    gameValue D p ≤ outcome D p a := by
  let hActions := legalActions_nonempty_of_actorAt D p Actor.shortener hactor
  conv_lhs => rw [gameValue]
  simp only [dif_pos hActions]
  rw [hactor]
  exact Finset.inf'_le (outcome D p) (by simp)

def optimalShortener {D : Finset Vertex} {start : Pos} :
    Strategy Actor.shortener D start :=
  fun _ hactor => minimizingAction D _ hactor

def optimalProlonger {D : Finset Vertex} {start : Pos} :
    Strategy Actor.prolonger D start :=
  fun _ hactor => maximizingAction D _ Actor.prolonger hactor

def optimalEraser {D : Finset Vertex} {start : Pos} :
    Strategy Actor.eraser D start :=
  fun _ hactor => maximizingAction D _ Actor.eraser hactor

theorem optimalShortener_bellman
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (hs : actorAt D p = some Actor.shortener) :
    score (optimalShortener h hs).1 +
        gameValue D (step D p (optimalShortener h hs).1) =
      gameValue D p := by
  exact minimizingAction_spec D p hs

theorem playFrom_optimalShortener_le_gameValue
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start) :
    playFrom h optimalShortener sigmaP sigmaE ≤ gameValue D p := by
  induction p using (measure (gameMeasure D)).wf.induction with
  | h p ih =>
      rw [playFrom.eq_def]
      split
      · simp
      · rename_i hactor
        let a := optimalShortener h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hspec := minimizingAction_spec D p hactor
        dsimp only [a, optimalShortener] at hrec ⊢
        rw [← hspec]
        exact Nat.add_le_add_left hrec _
      · rename_i hactor
        let a := sigmaP h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hmax := outcome_le_gameValue_of_max D p Actor.prolonger
          hactor (by decide) a
        exact (Nat.add_le_add_left hrec _).trans hmax
      · rename_i hactor
        let a := sigmaE h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hmax := outcome_le_gameValue_of_max D p Actor.eraser
          hactor (by decide) a
        exact (Nat.add_le_add_left hrec _).trans hmax

theorem gameValue_le_playFrom_optimalMax
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start) :
    gameValue D p ≤ playFrom h sigmaS optimalProlonger optimalEraser := by
  induction p using (measure (gameMeasure D)).wf.induction with
  | h p ih =>
      rw [playFrom.eq_def]
      split
      · rename_i hactor
        have hempty := legalActions_eq_empty_of_actorAt_none D p hactor
        conv_lhs => rw [gameValue]
        simp [hempty]
      · rename_i hactor
        let a := sigmaS h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hmin := gameValue_le_outcome_of_shortener D p hactor a
        exact hmin.trans (Nat.add_le_add_left hrec _)
      · rename_i hactor
        let a := optimalProlonger h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hspec := maximizingAction_spec D p Actor.prolonger
          hactor (by decide)
        dsimp only [a, optimalProlonger] at hrec ⊢
        rw [← hspec]
        exact Nat.add_le_add_left hrec _
      · rename_i hactor
        let a := optimalEraser h hactor
        have hrec := ih (step D p a.1)
          (gameMeasure_step_lt D p a.1 a.2)
          (History.snoc h a.1 a.2)
        have hspec := maximizingAction_spec D p Actor.eraser
          hactor (by decide)
        dsimp only [a, optimalEraser] at hrec ⊢
        rw [← hspec]
        exact Nat.add_le_add_left hrec _

def normalValue (b : ℕ) (D : Finset Vertex) : ℕ∞ :=
  ⨅ sigmaS : Strategy Actor.shortener D (initialPos b),
    ⨆ sigmaP : Strategy Actor.prolonger D (initialPos b),
      ⨆ sigmaE : Strategy Actor.eraser D (initialPos b),
        (playLength sigmaS sigmaP sigmaE : ℕ∞)

theorem finite_saddle_policy (b : ℕ) (D : Finset Vertex) :
    (∃ sigmaS : Strategy Actor.shortener D (initialPos b),
      ∀ sigmaP sigmaE, playLength sigmaS sigmaP sigmaE ≤ v b D) ∧
    (∃ sigmaP : Strategy Actor.prolonger D (initialPos b),
      ∃ sigmaE : Strategy Actor.eraser D (initialPos b),
        ∀ sigmaS, v b D ≤ playLength sigmaS sigmaP sigmaE) := by
  constructor
  · refine ⟨optimalShortener, ?_⟩
    intro sigmaP sigmaE
    simpa [playLength, v] using
      playFrom_optimalShortener_le_gameValue
        (D := D) (start := initialPos b) (p := initialPos b)
        History.root sigmaP sigmaE
  · refine ⟨optimalProlonger, optimalEraser, ?_⟩
    intro sigmaS
    simpa [playLength, v] using
      gameValue_le_playFrom_optimalMax
        (D := D) (start := initialPos b) (p := initialPos b)
        History.root sigmaS

end

end Erdos872R177
end

-- Module: Erdos872R177.SweepAccounting
section
namespace Erdos872

theorem local_opening_count (b : ℕ) (hb : 1 ≤ b) :
    max (b + 1) 2 = b + 1 := by
  omega

theorem opening_activated_count {b k : ℕ} (hk : k ≤ b) :
    k + 1 ≤ b + 1 := by
  omega

theorem later_activated_count {b : ℕ} (hb : 1 ≤ b) :
    2 ≤ b + 1 := by
  omega

theorem drafting_implies_halving
    {active cleared total slack : ℝ}
    (hdraft : active ≤ cleared + slack)
    (hdisjoint : cleared ≤ total - active) :
    active ≤ (total + slack) / 2 := by
  linarith

theorem manuscript_4_2
    {active cleared total N invA scale : ℝ} {b : ℕ}
    (hdraft : active ≤ cleared + ((b + 1 : ℕ) : ℝ) * scale)
    (hdisjoint : cleared ≤ total - active)
    (htotal : total ≤ N + N * invA) :
    active ≤
      (N + N * invA + ((b + 1 : ℕ) : ℝ) * scale) / 2 := by
  have hhalf := drafting_implies_halving hdraft hdisjoint
  linarith

end Erdos872
end

-- Module: Erdos872R177.LocalTrace
section
namespace Erdos872R177

open Finset

noncomputable section

def History.actions {D : Finset Vertex} {start p : Pos} :
    History D start p → List Action
  | .root => []
  | .snoc h a _ => h.actions ++ [a]

def History.scheduledActions {D : Finset Vertex} {start p : Pos} :
    History D start p → List (Option Actor × Action)
  | .root => []
  | @History.snoc _ _ q h a _ =>
      h.scheduledActions ++ [(actorAt D q, a)]

def History.totalScore {D : Finset Vertex} {start p : Pos} :
    History D start p → ℕ
  | .root => 0
  | .snoc h a _ => h.totalScore + score a

def openingSelectionIncrement (p : Pos) : Action → ℕ
  | .select _ => match p.phase with | .opening _ => 1 | .regular _ => 0
  | _ => 0

def History.openingSelections {D : Finset Vertex} {b : ℕ} {p : Pos} :
    History D (initialPos b) p → ℕ
  | .root => 0
  | @History.snoc _ _ q h a _ =>
      h.openingSelections + openingSelectionIncrement q a

def selectedVertices : List Action → List Vertex
  | [] => []
  | Action.select x :: as => x :: selectedVertices as
  | _ :: as => selectedVertices as

def erasurePayloads : List Action → List (Finset Vertex)
  | [] => []
  | Action.erase U :: as => U :: erasurePayloads as
  | _ :: as => erasurePayloads as

def scheduledSelectedVertices :
    List (Option Actor × Action) → List (Option Actor × Vertex)
  | [] => []
  | (who, Action.select x) :: as =>
      (who, x) :: scheduledSelectedVertices as
  | _ :: as => scheduledSelectedVertices as

def projectedConeSelections (t : ℕ) : List Action → List Vertex
  | [] => []
  | Action.select x :: as =>
      if t ∣ x then x / t :: projectedConeSelections t as
      else projectedConeSelections t as
  | _ :: as => projectedConeSelections t as

def projectedScheduledConeSelections (t : ℕ) :
    List (Option Actor × Action) → List (Option Actor × Vertex)
  | [] => []
  | (who, Action.select x) :: as =>
      if t ∣ x then
        (who, x / t) :: projectedScheduledConeSelections t as
      else projectedScheduledConeSelections t as
  | _ :: as => projectedScheduledConeSelections t as

lemma selectedVertices_append (as bs : List Action) :
    selectedVertices (as ++ bs) =
      selectedVertices as ++ selectedVertices bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [selectedVertices, ih]

lemma erasurePayloads_append (as bs : List Action) :
    erasurePayloads (as ++ bs) =
      erasurePayloads as ++ erasurePayloads bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [erasurePayloads, ih]

lemma scheduledSelectedVertices_append
    (as bs : List (Option Actor × Action)) :
    scheduledSelectedVertices (as ++ bs) =
      scheduledSelectedVertices as ++ scheduledSelectedVertices bs := by
  induction as with
  | nil => rfl
  | cons e as ih =>
      rcases e with ⟨who, a⟩
      cases a <;> simp [scheduledSelectedVertices, ih]

lemma projectedConeSelections_append (t : ℕ) (as bs : List Action) :
    projectedConeSelections t (as ++ bs) =
      projectedConeSelections t as ++ projectedConeSelections t bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      cases a with
      | erase U => simp [projectedConeSelections, ih]
      | select x =>
          by_cases h : t ∣ x <;> simp [projectedConeSelections, ih, h]
      | pass => simp [projectedConeSelections, ih]
      | endOpening => simp [projectedConeSelections, ih]

lemma projectedScheduledConeSelections_append
    (t : ℕ) (as bs : List (Option Actor × Action)) :
    projectedScheduledConeSelections t (as ++ bs) =
      projectedScheduledConeSelections t as ++
        projectedScheduledConeSelections t bs := by
  induction as with
  | nil => rfl
  | cons e as ih =>
      rcases e with ⟨who, a⟩
      cases a with
      | erase U => simp [projectedScheduledConeSelections, ih]
      | select x =>
          by_cases h : t ∣ x <;>
            simp [projectedScheduledConeSelections, ih, h]
      | pass => simp [projectedScheduledConeSelections, ih]
      | endOpening => simp [projectedScheduledConeSelections, ih]

lemma select_not_legal_at_opening_zero
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (hphase : p.phase = Phase.opening 0) :
    Action.select x ∉ legalActions D p := by
  unfold legalActions
  split
  · simp
  · cases hstage : p.stage with
    | beforeErase =>
        unfold erasureActions
        simp
    | actorAction => simp [hphase]

lemma pass_not_legal_at_opening
    {D : Finset Vertex} {p : Pos} {r : ℕ}
    (hphase : p.phase = Phase.opening r) :
    Action.pass ∉ legalActions D p := by
  unfold legalActions
  split
  · simp
  · cases hstage : p.stage with
    | beforeErase =>
        simp only
        unfold erasureActions
        simp
    | actorAction => cases r <;> simp [hphase, selectionActions]

theorem History.opening_accounting
    {D : Finset Vertex} {b : ℕ} {p : Pos}
    (h : History D (initialPos b) p) {r : ℕ}
    (hphase : p.phase = Phase.opening r) :
    h.openingSelections + r = b := by
  induction h generalizing r with
  | root =>
      simp [initialPos] at hphase
      subst r
      simp [History.openingSelections]
  | @snoc q h a ha ih =>
      cases hq : q.phase with
      | opening s =>
          cases a with
          | erase U =>
              have hrs : s = r := by simpa [step, hq] using hphase
              subst r
              simpa [History.openingSelections, openingSelectionIncrement, hq]
                using ih hq
          | select x =>
              cases s with
              | zero => exact False.elim (select_not_legal_at_opening_zero hq ha)
              | succ s =>
                  have hrs : s = r := by simpa [step, hq] using hphase
                  subst r
                  have hprev := ih hq
                  simp [History.openingSelections, openingSelectionIncrement, hq]
                  omega
          | pass => simp [step] at hphase
          | endOpening => simp [step] at hphase
      | regular who =>
          cases who <;> cases a <;> simp [step, hq] at hphase

def unionAll : List (Finset Vertex) → Finset Vertex
  | [] => ∅
  | U :: rest => U ∪ unionAll rest

def principalUpset (Q : Finset Vertex) (q : Vertex) : Finset Vertex :=
  Q.filter fun m => q ∣ m

lemma principalUpset_isUpset (Q : Finset Vertex) (q : Vertex) :
    IsUpset Q (principalUpset Q q) := by
  constructor
  · intro m hm
    exact (Finset.mem_filter.mp hm).1
  · intro x hx y hy hxy
    exact Finset.mem_filter.mpr
      ⟨hy, (Finset.mem_filter.mp hx).2.trans hxy⟩

theorem outside_selection_projection_exact
    {r t m : ℕ} (ht : 0 < t) (hout : ¬t ∣ r) :
    Comparable r (t * m) ↔ r / Nat.gcd r t ∣ m := by
  have hgcd : 0 < Nat.gcd r t := Nat.gcd_pos_of_pos_right r ht
  rw [Comparable]
  constructor
  · rintro (hr | hback)
    · exact (Erdos872.coneProjection_outside hgcd).mp hr
    · exact False.elim (hout ((dvd_mul_right t m).trans hback))
  · intro h
    exact Or.inl ((Erdos872.coneProjection_outside hgcd).mpr h)

theorem projected_global_upset_isUpset
    {D U : Finset Vertex} {N t : ℕ}
    (hU : IsUpset D U) (ht : 0 < t) :
    IsUpset (Erdos872.quotientCone D N t)
      (Erdos872.quotientCone U N t) := by
  have hU' : Erdos872.DivUpsetIn D U := by
    constructor
    · exact hU.1
    · intro x y hx hy hxy
      exact hU.2 x hx y hy hxy
  have hp := Erdos872.quotientCone_projected_upset
    (N := N) (t := t) hU' ht
  exact ⟨hp.1, fun _ hx _ hy hxy => hp.2 hx hy hxy⟩

def actionDisturbances
    (D : Finset Vertex) (N t : ℕ) : Action → List (Finset Vertex)
  | Action.erase U => [Erdos872.quotientCone U N t]
  | Action.select r =>
      if t ∣ r then [] else
        [principalUpset (Erdos872.quotientCone D N t)
          (r / Nat.gcd r t)]
  | _ => []

def projectedDisturbances
    (D : Finset Vertex) (N t : ℕ) (as : List Action) :
    List (Finset Vertex) := as.flatMap (actionDisturbances D N t)

theorem legal_erasure_isUpset
    {D : Finset Vertex} {p : Pos} {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D p) : IsUpset D U := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · cases hstage : p.stage with
    | beforeErase =>
        simp only [hstage] at ha
        unfold erasureActions at ha
        simp only [Finset.mem_image] at ha
        rcases ha with ⟨V, hV, hEq⟩
        cases hEq
        have hV' : U ∈ D.powerset ∧ IsUpset D U := by
          simpa [globalUpsets] using hV
        exact hV'.2
    | actorAction =>
        simp only [hstage] at ha
        cases hphase : p.phase with
        | opening r => cases r <;> simp [hphase, selectionActions] at ha
        | regular who => cases who <;> simp [hphase, selectionActions] at ha

theorem actionDisturbances_are_upsets
    {D : Finset Vertex} {N t : ℕ} (ht : 0 < t)
    {p : Pos} {a : Action} (ha : a ∈ legalActions D p) :
    ∀ U ∈ actionDisturbances D N t a,
      IsUpset (Erdos872.quotientCone D N t) U := by
  intro U hU
  cases a with
  | erase W =>
      simp only [actionDisturbances, List.mem_singleton] at hU
      subst U
      exact projected_global_upset_isUpset (legal_erasure_isUpset ha) ht
  | select r =>
      by_cases hin : t ∣ r
      · simp [actionDisturbances, hin] at hU
      · simp only [actionDisturbances, hin, if_false, List.mem_singleton] at hU
        subst U
        exact principalUpset_isUpset _ _
  | pass => simp [actionDisturbances] at hU
  | endOpening => simp [actionDisturbances] at hU

structure OpeningScan where
  count : ℕ
  closed : Bool
deriving DecidableEq

def openingScanStep (t : ℕ) (s : OpeningScan)
    (e : Option Actor × Action) : OpeningScan :=
  if s.closed then s else
    match e with
    | (some Actor.shortener, Action.select x) =>
        if t ∣ x then ⟨s.count, true⟩ else s
    | (some Actor.prolonger, Action.select x) =>
        if t ∣ x then ⟨s.count + 1, false⟩ else s
    | _ => s

def openingScan (t : ℕ) (as : List (Option Actor × Action)) : OpeningScan :=
  as.foldl (openingScanStep t) ⟨0, false⟩

def projectedOpeningCount (t : ℕ)
    (as : List (Option Actor × Action)) : ℕ :=
  (openingScan t as).count

lemma openingScan_append (t : ℕ) (as bs : List (Option Actor × Action)) :
    openingScan t (as ++ bs) =
      bs.foldl (openingScanStep t) (openingScan t as) := by
  simp [openingScan, List.foldl_append]

inductive OpeningTally (b : ℕ)
  | during0 (k : ℕ)
  | during1 (k : ℕ)
  | later1
  | later2

def OpeningTally.count {b : ℕ} : OpeningTally b → ℕ
  | .during0 k => k
  | .during1 k => k + 1
  | .later1 => 1
  | .later2 => 2

inductive LocalMode (b : ℕ)
  | openingDormant
  | openingActive (k : ℕ)
  | postDormant
  | waitingFirst (c : OpeningTally b)
  | responseDueFirst (c : OpeningTally b)
  | running (c : OpeningTally b)
  | responseDueLater (c : OpeningTally b)
  | deadFirst (c : OpeningTally b)
  | deadLater (c : OpeningTally b)

def LocalMode.count {b : ℕ} : LocalMode b → ℕ
  | .openingDormant => 0
  | .openingActive k => k
  | .postDormant => 0
  | .waitingFirst c => c.count
  | .responseDueFirst c => c.count
  | .running c => c.count
  | .responseDueLater c => c.count
  | .deadFirst c => c.count
  | .deadLater c => c.count

def LocalMode.firstResponseSeen {b : ℕ} : LocalMode b → Bool
  | .running _ | .responseDueLater _ | .deadLater _ => true
  | _ => false

def LocalMode.tally? {b : ℕ} : LocalMode b → Option (OpeningTally b)
  | .openingDormant | .postDormant => none
  | .openingActive k => some (.during0 k)
  | .waitingFirst c | .responseDueFirst c | .running c |
      .responseDueLater c | .deadFirst c | .deadLater c => some c

def LocalMode.responseDue {b : ℕ} : LocalMode b → Prop
  | .responseDueFirst _ | .responseDueLater _ => True
  | _ => False

def OpeningTally.baseOpeningCount {b : ℕ} : OpeningTally b → ℕ
  | .during0 k | .during1 k => k
  | .later1 | .later2 => 0

def LocalMode.baseOpeningCount {b : ℕ} : LocalMode b → ℕ
  | .openingDormant | .postDormant => 0
  | .openingActive k => k
  | .waitingFirst c | .responseDueFirst c | .running c |
      .responseDueLater c | .deadFirst c | .deadLater c => c.baseOpeningCount

def OperationalBudget {b : ℕ} (gp : Pos) : LocalMode b → Prop
  | .openingDormant =>
      ∃ r, gp.phase = Phase.opening r ∧ r ≤ b
  | .openingActive k =>
      ∃ r, gp.phase = Phase.opening r ∧ k + r ≤ b
  | .postDormant => True
  | .waitingFirst c | .responseDueFirst c | .running c |
      .responseDueLater c | .deadFirst c | .deadLater c =>
      c.baseOpeningCount ≤ b

lemma OperationalBudget.after_erase
    {D : Finset Vertex} {b : ℕ} {gp : Pos} {mode : LocalMode b}
    {U : Finset Vertex} (h : OperationalBudget gp mode) :
    OperationalBudget (step D gp (Action.erase U)) mode := by
  cases mode <;> simp only [OperationalBudget, step] at h ⊢ <;> exact h

lemma OperationalBudget.after_select_same_mode
    {D : Finset Vertex} {b : ℕ} {gp : Pos} {mode : LocalMode b}
    {x : Vertex} (h : OperationalBudget gp mode)
    (ha : Action.select x ∈ legalActions D gp) :
    OperationalBudget (step D gp (Action.select x)) mode := by
  cases mode with
  | openingDormant =>
      rcases h with ⟨r, hphase, hr⟩
      cases r with
      | zero => exact False.elim (select_not_legal_at_opening_zero hphase ha)
      | succ r => exact ⟨r, by simp [step, hphase], by omega⟩
  | openingActive k =>
      rcases h with ⟨r, hphase, hr⟩
      cases r with
      | zero => exact False.elim (select_not_legal_at_opening_zero hphase ha)
      | succ r => exact ⟨r, by simp [step, hphase], by omega⟩
  | postDormant => trivial
  | waitingFirst c => exact h
  | responseDueFirst c => exact h
  | running c => exact h
  | responseDueLater c => exact h
  | deadFirst c => exact h
  | deadLater c => exact h

lemma OperationalBudget.after_pass
    {D : Finset Vertex} {b : ℕ} {gp : Pos} {mode : LocalMode b}
    (h : OperationalBudget gp mode)
    (ha : Action.pass ∈ legalActions D gp) :
    OperationalBudget (step D gp Action.pass) mode := by
  cases mode with
  | openingDormant =>
      rcases h with ⟨r, hphase, hr⟩
      exact False.elim (pass_not_legal_at_opening hphase ha)
  | openingActive k =>
      rcases h with ⟨r, hphase, hr⟩
      exact False.elim (pass_not_legal_at_opening hphase ha)
  | postDormant => trivial
  | waitingFirst c => exact h
  | responseDueFirst c => exact h
  | running c => exact h
  | responseDueLater c => exact h
  | deadFirst c => exact h
  | deadLater c => exact h

def FollowsLocalMinimizer
    {D : Finset Vertex} {start p : Pos} :
    History D start p → Prop
  | .root => True
  | @History.snoc _ _ q h a _ =>
      FollowsLocalMinimizer h ∧
        ∀ _hs : actorAt D q = some Actor.shortener,
          score a + gameValue D (step D q a) = gameValue D q

def FollowsShortenerStrategy
    {D : Finset Vertex} {start p : Pos}
    (sigma : Strategy Actor.shortener D start) :
    History D start p → Prop
  | .root => True
  | @History.snoc _ _ q h a _ =>
      FollowsShortenerStrategy sigma h ∧
        ∀ hs : actorAt D q = some Actor.shortener,
          a = (sigma h hs).1

theorem followsOptimalShortener_implies_minimizer
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (hf : FollowsShortenerStrategy
      (optimalShortener (D := D) (start := start)) h) :
    FollowsLocalMinimizer h := by
  induction h with
  | root => trivial
  | @snoc q h a ha ih =>
      rcases hf with ⟨hf, haction⟩
      refine ⟨ih hf, ?_⟩
      intro hs
      rw [haction hs]
      exact optimalShortener_bellman h hs

inductive LegalRun (D : Finset Vertex) : Pos → List Action → Pos → Type
  | nil (p : Pos) : LegalRun D p [] p
  | cons {p q : Pos} {a : Action} {as : List Action}
      (ha : a ∈ legalActions D p)
      (tail : LegalRun D (step D p a) as q) :
      LegalRun D p (a :: as) q

def LegalRun.appendHistory
    {D : Finset Vertex} {start p q : Pos} {as : List Action}
    (run : LegalRun D p as q) (h : History D start p) :
    History D start q :=
  match run with
  | .nil _ => h
  | .cons ha tail => tail.appendHistory (.snoc h _ ha)

def LegalRun.scheduledActions
    {D : Finset Vertex} {p q : Pos} {as : List Action} :
    LegalRun D p as q → List (Option Actor × Action)
  | .nil _ => []
  | @LegalRun.cons _ p _ a _ _ tail =>
      (actorAt D p, a) :: tail.scheduledActions

theorem LegalRun.actions_appendHistory
    {D : Finset Vertex} {start p q : Pos} {as : List Action}
    (run : LegalRun D p as q) (h : History D start p) :
    (run.appendHistory h).actions = h.actions ++ as := by
  induction run generalizing start with
  | nil => simp [LegalRun.appendHistory]
  | @cons p q a as ha tail ih =>
      rw [LegalRun.appendHistory, ih]
      simp [History.actions, List.append_assoc]

theorem LegalRun.scheduledActions_appendHistory
    {D : Finset Vertex} {start p q : Pos} {as : List Action}
    (run : LegalRun D p as q) (h : History D start p) :
    (run.appendHistory h).scheduledActions =
      h.scheduledActions ++ run.scheduledActions := by
  induction run generalizing start with
  | nil => simp [LegalRun.appendHistory, LegalRun.scheduledActions]
  | @cons p q a as ha tail ih =>
      rw [LegalRun.appendHistory, ih]
      simp [History.scheduledActions, LegalRun.scheduledActions,
        List.append_assoc]

def quotientLive (D : Finset Vertex) (N t : ℕ) (p : Pos) : Finset Vertex :=
  Erdos872.quotientCone (liveLegal D p.state) N t

def effectiveLocalLive
    (Q : Finset Vertex) (p : Pos) (pending : List (Finset Vertex)) :
    Finset Vertex := liveLegal Q p.state \ unionAll pending

abbrev HistoryEffectiveLocalLive
    {Q : Finset Vertex} {start p : Pos}
    (_h : History Q start p) (pending : List (Finset Vertex)) :
    Finset Vertex := effectiveLocalLive Q p pending

def LiveCorresponds
    (D : Finset Vertex) (N t : ℕ) (globalPos localPos : Pos)
    (pending : List (Finset Vertex)) : Prop :=
  quotientLive D N t globalPos =
    effectiveLocalLive (Erdos872.quotientCone D N t) localPos pending

abbrev HistoryLiveCorresponds
    {D : Finset Vertex} {N t b : ℕ} {gp lp : Pos}
    (_gh : History D (initialPos b) gp)
    (_lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp)
    (pending : List (Finset Vertex)) : Prop :=
  LiveCorresponds D N t gp lp pending

lemma select_mem_liveLegal_of_legal
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (ha : Action.select x ∈ legalActions D p) : x ∈ liveLegal D p.state := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · cases hstage : p.stage with
    | beforeErase =>
        simp only [hstage] at ha
        unfold erasureActions at ha
        simp at ha
    | actorAction =>
        simp only [hstage] at ha
        cases hphase : p.phase with
        | opening r =>
            cases r with
            | zero => simp [hphase] at ha
            | succ r =>
                simp only [hphase, Finset.mem_insert, selectionActions,
                  Finset.mem_image] at ha
                rcases ha with ha | ⟨y, hy, hxy⟩
                · contradiction
                · cases hxy
                  exact hy
        | regular who =>
            cases who with
            | prolonger =>
                simp only [hphase, Finset.mem_insert, selectionActions,
                  Finset.mem_image] at ha
                rcases ha with ha | ⟨y, hy, hxy⟩
                · contradiction
                · cases hxy
                  exact hy
            | shortener =>
                simpa [hphase, selectionActions] using ha

lemma liveLegal_eraseState_eq_sdiff
    (D : Finset Vertex) (s : CoreState) (U : Finset Vertex) :
    liveLegal D (eraseState D s U) = liveLegal D s \ U := by
  ext x
  simp only [liveLegal, eraseState, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_inter]
  tauto

lemma liveLegal_selectState_iff
    (D : Finset Vertex) (s : CoreState) (x y : Vertex) :
    y ∈ liveLegal D (selectState s x) ↔
      y ∈ liveLegal D s ∧ ¬Comparable y x := by
  simp only [liveLegal, Finset.mem_filter]
  simp only [selectState, Finset.mem_insert]
  constructor
  · rintro ⟨hyD, hySel, hyErase, hyComp⟩
    refine ⟨⟨hyD, ?_, hyErase, ?_⟩, hyComp x (Or.inl rfl)⟩
    · exact fun hy => hySel (Or.inr hy)
    · exact fun z hz => hyComp z (Or.inr hz)
  · rintro ⟨⟨hyD, hySel, hyErase, hyComp⟩, hyx⟩
    refine ⟨hyD, ?_, hyErase, ?_⟩
    · rintro (rfl | hy)
      · exact hyx (Or.inl dvd_rfl)
      · exact hySel hy
    · intro z hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hyComp z hz

lemma step_select_state (D : Finset Vertex) (p : Pos) (x : Vertex) :
    (step D p (Action.select x)).state = selectState p.state x := by
  rcases p with ⟨phase, stage, state⟩
  cases phase with
  | opening r => cases r <;> rfl
  | regular who => cases who <;> rfl

theorem LiveCorresponds.after_inside_select
    {D : Finset Vertex} {N t : ℕ} {gp lp : Pos}
    {pending : List (Finset Vertex)} {m : Vertex}
    (ht : 0 < t) (hcorr : LiveCorresponds D N t gp lp pending) :
    LiveCorresponds D N t
      (step D gp (Action.select (t * m)))
      (step (Erdos872.quotientCone D N t)
        (step (Erdos872.quotientCone D N t) lp
          (Action.erase (unionAll pending)))
        (Action.select m)) [] := by
  let Q := Erdos872.quotientCone D N t
  ext q
  have hcomp : Comparable (t * q) (t * m) ↔ Comparable q m := by
    simp only [Comparable, Erdos872.quotientCone_internal_dvd ht]
  have hglobal :
      q ∈ quotientLive D N t (step D gp (Action.select (t * m))) ↔
        q ∈ quotientLive D N t gp ∧ ¬Comparable q m := by
    unfold quotientLive Erdos872.quotientCone
    rw [step_select_state]
    simp only [Finset.mem_filter, liveLegal_selectState_iff]
    tauto
  have hlocal :
      q ∈ effectiveLocalLive Q
          (step Q (step Q lp (Action.erase (unionAll pending)))
            (Action.select m)) [] ↔
        q ∈ effectiveLocalLive Q lp pending ∧ ¬Comparable q m := by
    simp only [effectiveLocalLive, unionAll, Finset.sdiff_empty]
    rw [step_select_state]
    change q ∈ liveLegal Q
      (selectState (eraseState Q lp.state (unionAll pending)) m) ↔ _
    rw [liveLegal_selectState_iff, liveLegal_eraseState_eq_sdiff]
  rw [hglobal, hlocal, Finset.ext_iff.mp hcorr q]

theorem initial_live_corresponds (D : Finset Vertex) (N t b : ℕ) :
    LiveCorresponds D N t (initialPos b) (initialPos (b + 1)) [] := by
  ext m
  simp [quotientLive, effectiveLocalLive, unionAll,
    Erdos872.quotientCone, initialPos, emptyState, liveLegal]

inductive SweepTrace (D : Finset Vertex) (N t b : ℕ) :
    {gp : Pos} → History D (initialPos b) gp →
    {lp : Pos} → History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp →
    List (List (Finset Vertex)) → List (Finset Vertex) → LocalMode b → Type
  | root : SweepTrace D N t b .root .root [] [] .openingDormant
  | erase {gp lp : Pos} {gh lh batches pending mode U}
      (prev : SweepTrace D N t b gh lh batches pending mode)
      (ha : Action.erase U ∈ legalActions D gp)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh
          (pending ++ [Erdos872.quotientCone U N t])) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches
        (pending ++ [Erdos872.quotientCone U N t]) mode
  | outsideSelect {gp lp : Pos} {gh lh batches pending mode r}
      (prev : SweepTrace D N t b gh lh batches pending mode)
      (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
      (hnotDue : actorAt D gp = some Actor.shortener → ¬mode.responseDue)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh
          (pending ++ [principalUpset (Erdos872.quotientCone D N t)
            (r / Nat.gcd r t)])) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches
        (pending ++ [principalUpset (Erdos872.quotientCone D N t)
          (r / Nat.gcd r t)]) mode
  | outsideSelectTerminalFirst {gp lp : Pos}
      {gh : History D (initialPos b) gp}
      {lh : History (Erdos872.quotientCone D N t)
        (initialPos (b + 1)) lp}
      {batches pending c r}
      (prev : SweepTrace D N t b gh lh batches pending (.responseDueFirst c))
      (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
      (hactor : actorAt D gp = some Actor.shortener)
      (hterminal :
        HistoryEffectiveLocalLive lh pending = ∅)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh
          (pending ++ [principalUpset (Erdos872.quotientCone D N t)
            (r / Nat.gcd r t)])) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches
        (pending ++ [principalUpset (Erdos872.quotientCone D N t)
          (r / Nat.gcd r t)]) (.deadFirst c)
  | outsideSelectTerminalLater {gp lp : Pos}
      {gh : History D (initialPos b) gp}
      {lh : History (Erdos872.quotientCone D N t)
        (initialPos (b + 1)) lp}
      {batches pending c r}
      (prev : SweepTrace D N t b gh lh batches pending (.responseDueLater c))
      (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
      (hactor : actorAt D gp = some Actor.shortener)
      (hterminal :
        HistoryEffectiveLocalLive lh pending = ∅)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh
          (pending ++ [principalUpset (Erdos872.quotientCone D N t)
            (r / Nat.gcd r t)])) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches
        (pending ++ [principalUpset (Erdos872.quotientCone D N t)
          (r / Nat.gcd r t)]) (.deadLater c)
  | pass {gp lp : Pos} {gh lh batches pending mode}
      (prev : SweepTrace D N t b gh lh batches pending mode)
      (ha : Action.pass ∈ legalActions D gp)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh pending) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches pending mode
  | endOpeningDormant {gp lp : Pos} {gh lh batches pending}
      (prev : SweepTrace D N t b gh lh batches pending .openingDormant)
      (ha : Action.endOpening ∈ legalActions D gp)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh pending) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches pending .postDormant
  | endOpeningActive {gp lp : Pos} {gh lh batches pending k}
      (prev : SweepTrace D N t b gh lh batches pending (.openingActive k))
      (ha : Action.endOpening ∈ legalActions D gp)
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b) (.snoc gh _ ha) lh pending) :
      SweepTrace D N t b (.snoc gh _ ha) lh batches pending
        (.waitingFirst (.during0 k))
  | insideProlongerOpeningFirst {gp lp lp' : Pos} {gh lh batches pending m r}
      (prev : SweepTrace D N t b gh lh batches pending .openingDormant)
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (hphase : gp.phase = Phase.opening (r + 1))
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.openingActive 1)
  | insideProlongerOpeningMore {gp lp lp' : Pos}
      {gh lh batches pending m k r}
      (prev : SweepTrace D N t b gh lh batches pending (.openingActive k))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (hphase : gp.phase = Phase.opening (r + 1))
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.openingActive (k + 1))
  | insideProlongerAfterFirst {gp lp lp' : Pos} {gh lh batches pending m}
      (prev : SweepTrace D N t b gh lh batches pending .postDormant)
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.waitingFirst .later1)
  | insideProlongerReturnOpening {gp lp lp' : Pos}
      {gh lh batches pending m k}
      (prev : SweepTrace D N t b gh lh batches pending
        (.waitingFirst (.during0 k)))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.responseDueFirst (.during1 k))
  | insideProlongerReturnLater {gp lp lp' : Pos} {gh lh batches pending m}
      (prev : SweepTrace D N t b gh lh batches pending
        (.waitingFirst .later1))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.responseDueFirst .later2)
  | insideProlongerLater {gp lp lp' : Pos} {gh lh batches pending m c}
      (prev : SweepTrace D N t b gh lh batches pending (.running c))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.prolonger)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.responseDueLater c)
  | firstInsideShortenerWaiting {gp lp lp' : Pos}
      {gh lh batches pending m c}
      (prev : SweepTrace D N t b gh lh batches pending (.waitingFirst c))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.shortener)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.endOpening,
          Action.erase ∅, Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending, []]) [] (.running c)
  | firstInsideShortenerDue {gp lp lp' : Pos}
      {gh lh batches pending m c}
      (prev : SweepTrace D N t b gh lh batches pending (.responseDueFirst c))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.shortener)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.endOpening,
          Action.erase ∅, Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending, []]) [] (.running c)
  | laterInsideShortenerDirect {gp lp lp' : Pos}
      {gh lh batches pending m c}
      (prev : SweepTrace D N t b gh lh batches pending (.responseDueLater c))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.shortener)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending]) [] (.running c)
  | laterInsideShortenerAdvance {gp lp lp' : Pos}
      {gh lh batches pending m c}
      (prev : SweepTrace D N t b gh lh batches pending (.running c))
      (ha : Action.select (t * m) ∈ legalActions D gp)
      (hactor : actorAt D gp = some Actor.shortener)
      (run : LegalRun (Erdos872.quotientCone D N t) lp
        [Action.erase (unionAll pending), Action.pass,
          Action.erase ∅, Action.select m] lp')
      (hstage : lp'.stage = Stage.beforeErase)
      (hfixed : FollowsShortenerStrategy optimalShortener lh →
        FollowsShortenerStrategy optimalShortener (run.appendHistory lh))
      (hpreserve : HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending →
        HistoryLiveCorresponds (N := N) (t := t) (b := b)
          (.snoc gh _ ha) (run.appendHistory lh) []) :
      SweepTrace D N t b (.snoc gh _ ha) (run.appendHistory lh)
        (batches ++ [pending, []]) [] (.running c)

theorem SweepTrace.live_corresponds
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    HistoryLiveCorresponds (N := N) (t := t) (b := b) gh lh pending := by
  cases tr with
  | root =>
      simpa [HistoryLiveCorresponds] using initial_live_corresponds D N t b
  | erase prev ha hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | outsideSelect prev ha hout hnotDue hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | pass prev ha hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | endOpeningDormant prev ha hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | endOpeningActive prev ha hpreserve =>
      simpa only using hpreserve prev.live_corresponds
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | insideProlongerAfterFirst prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | insideProlongerReturnOpening prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | insideProlongerReturnLater prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | insideProlongerLater prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | firstInsideShortenerWaiting prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | firstInsideShortenerDue prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | laterInsideShortenerDirect prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds
  | laterInsideShortenerAdvance prev ha hactor run hstage hmin hpreserve =>
      exact hpreserve prev.live_corresponds

theorem SweepTrace.operationalBudget
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    OperationalBudget gp mode := by
  induction tr with
  | root => exact ⟨b, rfl, le_rfl⟩
  | erase prev ha hpreserve ih => exact ih.after_erase
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      exact ih.after_select_same_mode ha
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      simpa [OperationalBudget] using ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      simpa [OperationalBudget] using ih
  | pass prev ha hpreserve ih => exact ih.after_pass ha
  | endOpeningDormant prev ha hpreserve ih => trivial
  | endOpeningActive prev ha hpreserve ih =>
      rcases ih with ⟨r, hphase, hbudget⟩
      simp only [OperationalBudget, OpeningTally.baseOpeningCount]
      omega
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases ih with ⟨s, hs, hbudget⟩
      have hsr : s = _ := Phase.opening.inj (hs.symm.trans hphase)
      subst s
      simp [OperationalBudget, step, hphase]
      omega
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases ih with ⟨s, hs, hbudget⟩
      have hsr : s = _ := Phase.opening.inj (hs.symm.trans hphase)
      subst s
      simp [OperationalBudget, step, hphase]
      omega
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      simp [OperationalBudget, OpeningTally.baseOpeningCount]
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget, OpeningTally.baseOpeningCount] using ih
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      simp [OperationalBudget, OpeningTally.baseOpeningCount]
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget] using ih
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget] using ih
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget] using ih
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget] using ih
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      simpa [OperationalBudget] using ih

theorem SweepTrace.next_opening_inside_budget
    {D : Finset Vertex} {N t b k r : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending}
    (tr : SweepTrace D N t b gh lh batches pending (.openingActive k))
    (hphase : gp.phase = Phase.opening (r + 1)) : k + 1 ≤ b := by
  rcases tr.operationalBudget with ⟨s, hs, hbudget⟩
  have hsr : s = r + 1 := Phase.opening.inj (hs.symm.trans hphase)
  omega

theorem SweepTrace.follows_fixed_strategy
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    FollowsShortenerStrategy optimalShortener lh := by
  induction tr with
  | root => trivial
  | erase prev ha hpreserve ih => exact ih
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih => exact ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih => exact ih
  | pass prev ha hpreserve ih => exact ih
  | endOpeningDormant prev ha hpreserve ih => exact ih
  | endOpeningActive prev ha hpreserve ih => exact ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact hfixed ih
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact hfixed ih
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih => exact hfixed ih

theorem SweepTrace.local_stage
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    lp.stage = Stage.beforeErase := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih => exact ih
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih => exact ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih => exact ih
  | pass prev ha hpreserve ih => exact ih
  | endOpeningDormant prev ha hpreserve ih => exact ih
  | endOpeningActive prev ha hpreserve ih => exact ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hmin hpreserve ih => exact hstage
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hmin hpreserve ih => exact hstage
  | insideProlongerAfterFirst prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | insideProlongerReturnOpening prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | insideProlongerReturnLater prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | insideProlongerLater prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | firstInsideShortenerWaiting prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | firstInsideShortenerDue prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | laterInsideShortenerDirect prev ha hactor run hstage hmin hpreserve ih => exact hstage
  | laterInsideShortenerAdvance prev ha hactor run hstage hmin hpreserve ih => exact hstage

theorem SweepTrace.opening_scan
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    openingScan t gh.scheduledActions = ⟨mode.count, mode.firstResponseSeen⟩ := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep]
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      cases hact : actorAt D _ with
      | none => simp [openingScanStep]
      | some who => cases who <;> simp [openingScanStep, hout]
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hout, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | pass prev ha hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep]
  | endOpeningDormant prev ha hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, LocalMode.count, LocalMode.firstResponseSeen]
  | endOpeningActive prev ha hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, LocalMode.count, LocalMode.firstResponseSeen,
        OpeningTally.count]
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen,
        OpeningTally.count]
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen,
        OpeningTally.count]
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen,
        OpeningTally.count]
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      rw [History.scheduledActions, openingScan_append, ih]
      simp [openingScanStep, hactor, LocalMode.count, LocalMode.firstResponseSeen]

theorem SweepTrace.projectedOpeningCount_eq
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    projectedOpeningCount t gh.scheduledActions = mode.count := by
  exact congrArg OpeningScan.count tr.opening_scan

theorem SweepTrace.retains_exactly
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t)
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    selectedVertices lh.actions = projectedConeSelections t gh.actions := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih =>
      rw [History.actions, projectedConeSelections_append]
      simpa [projectedConeSelections] using ih
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      rw [History.actions, projectedConeSelections_append]
      simp [projectedConeSelections, hout, ih]
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      rw [History.actions, projectedConeSelections_append]
      simp [projectedConeSelections, hout, ih]
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      rw [History.actions, projectedConeSelections_append]
      simp [projectedConeSelections, hout, ih]
  | pass prev ha hpreserve ih =>
      simpa [History.actions, projectedConeSelections_append,
        projectedConeSelections] using ih
  | endOpeningDormant prev ha hpreserve ih =>
      simpa [History.actions, projectedConeSelections_append,
        projectedConeSelections] using ih
  | endOpeningActive prev ha hpreserve ih =>
      simpa [History.actions, projectedConeSelections_append,
        projectedConeSelections] using ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | insideProlongerAfterFirst prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | insideProlongerReturnOpening prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | insideProlongerReturnLater prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | insideProlongerLater prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | firstInsideShortenerWaiting prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | firstInsideShortenerDue prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | laterInsideShortenerDirect prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]
  | laterInsideShortenerAdvance prev ha hactor run hstage hmin hpreserve ih =>
      rw [run.actions_appendHistory, selectedVertices_append, ih,
        History.actions, projectedConeSelections_append]
      simp [selectedVertices, projectedConeSelections, ht]

theorem SweepTrace.erases_exactly
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    erasurePayloads lh.actions = batches.map unionAll := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih => exact ih
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih => exact ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih => exact ih
  | pass prev ha hpreserve ih => exact ih
  | endOpeningDormant prev ha hpreserve ih => exact ih
  | endOpeningActive prev ha hpreserve ih => exact ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads, unionAll]
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads, unionAll]
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads]
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.actions_appendHistory, erasurePayloads_append, ih]
      simp [erasurePayloads, unionAll]

theorem projectedDisturbances_are_upsets
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t)
    {p : Pos} (h : History D (initialPos b) p) :
    ∀ U ∈ projectedDisturbances D N t h.actions,
      IsUpset (Erdos872.quotientCone D N t) U := by
  induction h with
  | root => simp [History.actions, projectedDisturbances]
  | @snoc p h a ha ih =>
      intro U hU
      rw [History.actions, projectedDisturbances, List.flatMap_append] at hU
      simp only [List.flatMap_singleton, List.mem_append] at hU
      rcases hU with hU | hU
      · exact ih U hU
      · exact actionDisturbances_are_upsets ht ha U hU

theorem SweepTrace.conserves_disturbances
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    batches.flatten ++ pending =
      projectedDisturbances D N t gh.actions := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih =>
      rw [History.actions, projectedDisturbances, List.flatMap_append]
      simp only [List.flatMap_singleton, actionDisturbances]
      rw [← List.append_assoc, ih, projectedDisturbances]
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      rw [History.actions, projectedDisturbances, List.flatMap_append]
      simp only [List.flatMap_singleton, actionDisturbances, hout, if_false]
      rw [← List.append_assoc, ih, projectedDisturbances]
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      rw [History.actions, projectedDisturbances, List.flatMap_append]
      simp only [List.flatMap_singleton, actionDisturbances, hout, if_false]
      rw [← List.append_assoc, ih, projectedDisturbances]
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      rw [History.actions, projectedDisturbances, List.flatMap_append]
      simp only [List.flatMap_singleton, actionDisturbances, hout, if_false]
      rw [← List.append_assoc, ih, projectedDisturbances]
  | pass prev ha hpreserve ih =>
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | endOpeningDormant prev ha hpreserve ih =>
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | endOpeningActive prev ha hpreserve ih =>
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerAfterFirst prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerReturnOpening prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerReturnLater prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | insideProlongerLater prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | firstInsideShortenerWaiting prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | firstInsideShortenerDue prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | laterInsideShortenerDirect prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih
  | laterInsideShortenerAdvance prev ha hactor run hstage hmin hpreserve ih =>
      rw [List.flatten_append]
      simpa [History.actions, projectedDisturbances, List.flatMap_append,
        actionDisturbances] using ih

lemma IsUpset.union {D U V : Finset Vertex}
    (hU : IsUpset D U) (hV : IsUpset D V) : IsUpset D (U ∪ V) := by
  constructor
  · exact Finset.union_subset hU.1 hV.1
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (hU.2 x hx y hy hxy)
    · exact Finset.mem_union_right _ (hV.2 x hx y hy hxy)

lemma unionAll_isUpset {D : Finset Vertex} {pieces : List (Finset Vertex)}
    (hpieces : ∀ U ∈ pieces, IsUpset D U) :
    IsUpset D (unionAll pieces) := by
  induction pieces with
  | nil => simp [unionAll, IsUpset]
  | cons U rest ih =>
      simp only [unionAll]
      exact (hpieces U (by simp)).union
        (ih (fun V hV => hpieces V (by simp [hV])))

theorem SweepTrace.pending_are_upsets
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t)
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending seen}
    (tr : SweepTrace D N t b gh lh batches pending seen) :
    ∀ U ∈ pending, IsUpset (Erdos872.quotientCone D N t) U := by
  intro U hU
  have hall := projectedDisturbances_are_upsets (N := N) ht gh
  apply hall U
  rw [← tr.conserves_disturbances]
  exact List.mem_append_right _ hU

theorem SweepTrace.inside_mem_effective
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (hD : IsDownset N D) (ht : 0 < t)
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (ha : Action.select (t * m) ∈ legalActions D gp) :
    m ∈ effectiveLocalLive (Erdos872.quotientCone D N t) lp pending := by
  have htmLive := select_mem_liveLegal_of_legal ha
  have htmD : t * m ∈ D := (Finset.mem_filter.mp htmLive).1
  have htmBoard := hD.1 htmD
  have htmPos : 1 ≤ t * m := (Finset.mem_Icc.mp htmBoard).1
  have hmPos : 1 ≤ m := by
    exact Nat.one_le_iff_ne_zero.mpr fun hm0 => by simp [hm0] at htmPos
  have hmLe : m ≤ N / t := by
    apply (Nat.le_div_iff_mul_le ht).2
    simpa [Nat.mul_comm] using (Finset.mem_Icc.mp htmBoard).2
  have hmQuot : m ∈ quotientLive D N t gp := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hmPos, hmLe⟩, htmLive⟩
  rw [tr.live_corresponds] at hmQuot
  exact hmQuot

lemma erase_mem_legalActions_of_stage
    {D : Finset Vertex} {p : Pos} {U : Finset Vertex}
    (hstage : p.stage = Stage.beforeErase)
    (hlive : liveLegal D p.state ≠ ∅) (hU : IsUpset D U) :
    Action.erase U ∈ legalActions D p := by
  unfold legalActions
  rw [if_neg hlive, hstage]
  unfold erasureActions
  simp only [Finset.mem_image]
  refine ⟨U, ?_, rfl⟩
  simpa [globalUpsets] using ⟨hU.1, hU⟩

lemma select_mem_legalActions_of_opening
    {D : Finset Vertex} {p : Pos} {m r : ℕ}
    (hstage : p.stage = Stage.actorAction)
    (hphase : p.phase = Phase.opening (r + 1))
    (hm : m ∈ liveLegal D p.state) :
    Action.select m ∈ legalActions D p := by
  simp [legalActions, hstage, hphase, selectionActions, hm,
    Finset.nonempty_iff_ne_empty.mp ⟨m, hm⟩]

lemma select_mem_legalActions_of_regular
    {D : Finset Vertex} {p : Pos} {m : ℕ} {who : Player}
    (hstage : p.stage = Stage.actorAction)
    (hphase : p.phase = Phase.regular who)
    (hm : m ∈ liveLegal D p.state) :
    Action.select m ∈ legalActions D p := by
  cases who <;>
    simp [legalActions, hstage, hphase, selectionActions, hm,
      Finset.nonempty_iff_ne_empty.mp ⟨m, hm⟩]

lemma endOpening_mem_legalActions
    {D : Finset Vertex} {p : Pos} {r : ℕ}
    (hstage : p.stage = Stage.actorAction)
    (hphase : p.phase = Phase.opening r)
    (hlive : liveLegal D p.state ≠ ∅) :
    Action.endOpening ∈ legalActions D p := by
  cases r <;> simp [legalActions, hstage, hphase, hlive]

lemma pass_mem_legalActions
    {D : Finset Vertex} {p : Pos}
    (hstage : p.stage = Stage.actorAction)
    (hphase : p.phase = Phase.regular Player.prolonger)
    (hlive : liveLegal D p.state ≠ ∅) :
    Action.pass ∈ legalActions D p := by
  simp [legalActions, hstage, hphase, hlive]

theorem SweepTrace.flush_legal_of_mem
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (ht : 0 < t) (tr : SweepTrace D N t b gh lh batches pending mode)
    (hm : m ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    Action.erase (unionAll pending) ∈
      legalActions (Erdos872.quotientCone D N t) lp := by
  let Q := Erdos872.quotientCone D N t
  have hmLive : m ∈ liveLegal Q lp.state := (Finset.mem_sdiff.mp hm).1
  exact erase_mem_legalActions_of_stage tr.local_stage
    (Finset.nonempty_iff_ne_empty.mp ⟨m, hmLive⟩)
    (unionAll_isUpset (tr.pending_are_upsets ht))

theorem SweepTrace.mem_live_after_flush
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (_tr : SweepTrace D N t b gh lh batches pending mode)
    (hm : m ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    m ∈ liveLegal (Erdos872.quotientCone D N t)
      (step (Erdos872.quotientCone D N t) lp
        (Action.erase (unionAll pending))).state := by
  rw [show (step (Erdos872.quotientCone D N t) lp
      (Action.erase (unionAll pending))).state =
      eraseState (Erdos872.quotientCone D N t) lp.state
        (unionAll pending) by rfl]
  rw [liveLegal_eraseState_eq_sdiff]
  exact hm

def LocalPhaseMatches {b : ℕ} (mode : LocalMode b) (phase : Phase) : Prop :=
  match mode with
  | .openingDormant | .openingActive _ | .postDormant |
      .waitingFirst _ | .responseDueFirst _ | .deadFirst _ =>
      ∃ r, phase = Phase.opening r
  | .running _ => phase = Phase.regular Player.prolonger
  | .responseDueLater _ | .deadLater _ =>
      phase = Phase.regular Player.shortener

lemma LegalRun.phase_flush_select_opening
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m r : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.opening (r + 1)) :
    q.phase = Phase.opening r := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hSelect tail =>
          cases tail with
          | nil => simp [step, hphase]

lemma LegalRun.phase_flush_select_of_opening
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : ∃ r, p.phase = Phase.opening r) :
    ∃ r, q.phase = Phase.opening r := by
  rcases hphase with ⟨r, hr⟩
  cases r with
  | zero =>
      cases run with
      | cons hErase tail =>
          cases tail with
          | cons hSelect tail =>
              exact False.elim
                (select_not_legal_at_opening_zero (by simp [step, hr]) hSelect)
  | succ r => exact ⟨r, run.phase_flush_select_opening hr⟩

lemma LegalRun.phase_flush_select_regularProlonger
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.regular Player.prolonger) :
    q.phase = Phase.regular Player.shortener := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hSelect tail =>
          cases tail with
          | nil => simp [step, hphase]

lemma LegalRun.phase_first_response
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m r : ℕ}
    (run : LegalRun D p
      [Action.erase U, Action.endOpening, Action.erase ∅, Action.select m] q)
    (hphase : p.phase = Phase.opening r) :
    q.phase = Phase.regular Player.prolonger := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hEnd tail =>
          cases tail with
          | cons hEraseEmpty tail =>
              cases tail with
              | cons hSelect tail =>
                  cases tail with
                  | nil => simp [step, hphase]

lemma LegalRun.phase_direct_response
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.regular Player.shortener) :
    q.phase = Phase.regular Player.prolonger := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hSelect tail =>
          cases tail with
          | nil => simp [step, hphase]

lemma LegalRun.phase_advance_response
    {D : Finset Vertex} {p q : Pos} {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p
      [Action.erase U, Action.pass, Action.erase ∅, Action.select m] q)
    (hphase : p.phase = Phase.regular Player.prolonger) :
    q.phase = Phase.regular Player.prolonger := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hPass tail =>
          cases tail with
          | cons hEraseEmpty tail =>
              cases tail with
              | cons hSelect tail =>
                  cases tail with
                  | nil => simp [step, hphase]

lemma LegalRun.openingSelections_flush_select_of_opening
    {D : Finset Vertex} {b : ℕ} {p q : Pos}
    {h : History D (initialPos b) p}
    {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.opening r) :
    (run.appendHistory h).openingSelections = h.openingSelections + 1 := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hSelect tail =>
          cases tail with
          | nil =>
              simp [LegalRun.appendHistory, History.openingSelections,
                openingSelectionIncrement, step, hphase]

lemma LegalRun.openingSelections_flush_select_of_regular
    {D : Finset Vertex} {b : ℕ} {p q : Pos}
    {h : History D (initialPos b) p}
    {U : Finset Vertex} {m : ℕ} {who : Player}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.regular who) :
    (run.appendHistory h).openingSelections = h.openingSelections := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hSelect tail =>
          cases tail with
          | nil =>
              simp [LegalRun.appendHistory, History.openingSelections,
                openingSelectionIncrement, step, hphase]

lemma LegalRun.openingSelections_first_response
    {D : Finset Vertex} {b : ℕ} {p q : Pos}
    {h : History D (initialPos b) p}
    {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p
      [Action.erase U, Action.endOpening, Action.erase ∅, Action.select m] q) :
    (run.appendHistory h).openingSelections = h.openingSelections := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hEnd tail =>
          cases tail with
          | cons hEraseEmpty tail =>
              cases tail with
              | cons hSelect tail =>
                  cases tail with
                  | nil =>
                      simp [LegalRun.appendHistory, History.openingSelections,
                        openingSelectionIncrement, step]

lemma LegalRun.openingSelections_direct_response
    {D : Finset Vertex} {b : ℕ} {p q : Pos}
    {h : History D (initialPos b) p}
    {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p [Action.erase U, Action.select m] q)
    (hphase : p.phase = Phase.regular Player.shortener) :
    (run.appendHistory h).openingSelections = h.openingSelections :=
  run.openingSelections_flush_select_of_regular hphase

lemma LegalRun.openingSelections_advance_response
    {D : Finset Vertex} {b : ℕ} {p q : Pos}
    {h : History D (initialPos b) p}
    {U : Finset Vertex} {m : ℕ}
    (run : LegalRun D p
      [Action.erase U, Action.pass, Action.erase ∅, Action.select m] q) :
    (run.appendHistory h).openingSelections = h.openingSelections := by
  cases run with
  | cons hErase tail =>
      cases tail with
      | cons hPass tail =>
          cases tail with
          | cons hEraseEmpty tail =>
              cases tail with
              | cons hSelect tail =>
                  cases tail with
                  | nil =>
                      simp [LegalRun.appendHistory, History.openingSelections,
                        openingSelectionIncrement, step]

theorem SweepTrace.local_phase_matches
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    LocalPhaseMatches mode lp.phase := by
  induction tr with
  | root => exact ⟨b + 1, rfl⟩
  | erase prev ha hpreserve ih => exact ih
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih => exact ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih => exact ih
  | pass prev ha hpreserve ih => exact ih
  | endOpeningDormant prev ha hpreserve ih => exact ih
  | endOpeningActive prev ha hpreserve ih => exact ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_of_opening ih
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_of_opening ih
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_of_opening ih
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_of_opening ih
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_of_opening ih
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_flush_select_regularProlonger ih
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih with ⟨s, hs⟩
      exact run.phase_first_response hs
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih with ⟨s, hs⟩
      exact run.phase_first_response hs
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_direct_response ih
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      exact run.phase_advance_response ih

theorem SweepTrace.local_openingSelections_eq_count
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode) :
    lh.openingSelections = mode.count := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih => exact ih
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih => exact ih
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih => exact ih
  | pass prev ha hpreserve ih => exact ih
  | endOpeningDormant prev ha hpreserve ih => exact ih
  | endOpeningActive prev ha hpreserve ih => simpa [LocalMode.count, OpeningTally.count] using ih
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_flush_select_of_opening hr, ih]
      rfl
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_flush_select_of_opening hr, ih]
      simp [LocalMode.count]
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_flush_select_of_opening hr, ih]
      rfl
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_flush_select_of_opening hr, ih]
      simp [LocalMode.count, OpeningTally.count]
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_flush_select_of_opening hr, ih]
      rfl
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.openingSelections_flush_select_of_regular prev.local_phase_matches, ih]
      simp [LocalMode.count]
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_first_response, ih]
      simp [LocalMode.count]
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rcases prev.local_phase_matches with ⟨r, hr⟩
      rw [run.openingSelections_first_response, ih]
      simp [LocalMode.count]
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.openingSelections_direct_response prev.local_phase_matches, ih]
      simp [LocalMode.count]
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      rw [run.openingSelections_advance_response, ih]

def LocalCanAcceptProlonger {b : ℕ} : LocalMode b → Prop
  | .openingDormant | .openingActive _ | .postDormant |
      .waitingFirst (.during0 _) | .waitingFirst .later1 | .running _ => True
  | _ => False

theorem SweepTrace.prolonger_ready_phase
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (hb : 1 ≤ b) (tr : SweepTrace D N t b gh lh batches pending mode)
    (hready : LocalCanAcceptProlonger mode) :
    (∃ r, lp.phase = Phase.opening (r + 1)) ∨
      lp.phase = Phase.regular Player.prolonger := by
  cases mode with
  | openingDormant | postDormant =>
      rcases tr.local_phase_matches with ⟨r, hr⟩
      have hacct := lh.opening_accounting hr
      rw [tr.local_openingSelections_eq_count] at hacct
      simp [LocalMode.count] at hacct
      left
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      exact ⟨r, hr⟩
  | openingActive k =>
      rcases tr.local_phase_matches with ⟨r, hr⟩
      have hacct := lh.opening_accounting hr
      rw [tr.local_openingSelections_eq_count] at hacct
      simp [LocalMode.count] at hacct
      have hk : k ≤ b := by
        rcases tr.operationalBudget with ⟨s, hs, hks⟩
        omega
      left
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      exact ⟨r, hr⟩
  | waitingFirst c =>
      cases c with
      | during0 k =>
          rcases tr.local_phase_matches with ⟨r, hr⟩
          have hacct := lh.opening_accounting hr
          rw [tr.local_openingSelections_eq_count] at hacct
          simp [LocalMode.count, OpeningTally.count] at hacct
          have hk : k ≤ b := by
            simpa [OperationalBudget, OpeningTally.baseOpeningCount] using
              tr.operationalBudget
          left
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          exact ⟨r, hr⟩
      | later1 =>
          rcases tr.local_phase_matches with ⟨r, hr⟩
          have hacct := lh.opening_accounting hr
          rw [tr.local_openingSelections_eq_count] at hacct
          simp [LocalMode.count, OpeningTally.count] at hacct
          left
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          exact ⟨r, hr⟩
      | during1 k => contradiction
      | later2 => contradiction
  | running c => exact Or.inr tr.local_phase_matches
  | responseDueFirst c => contradiction
  | responseDueLater c => contradiction
  | deadFirst c => contradiction
  | deadLater c => contradiction

structure InsideProlongerRun
    (D : Finset Vertex) (N t b : ℕ)
    {gp lp : Pos} (gh : History D (initialPos b) gp)
    (lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp)
    (pending : List (Finset Vertex)) (m : Vertex) where
  localEnd : Pos
  run : LegalRun (Erdos872.quotientCone D N t) lp
    [Action.erase (unionAll pending), Action.select m] localEnd
  endStage : localEnd.stage = Stage.beforeErase
  preservesFixed : FollowsShortenerStrategy optimalShortener lh →
    FollowsShortenerStrategy optimalShortener (run.appendHistory lh)
  preservesLive : LiveCorresponds D N t gp lp pending →
    LiveCorresponds D N t (step D gp (Action.select (t * m))) localEnd []

def SweepTrace.buildInsideProlongerRun
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (hD : IsDownset N D) (ht : 0 < t)
    (hb : 1 ≤ b)
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (ha : Action.select (t * m) ∈ legalActions D gp)
    (hready : LocalCanAcceptProlonger mode) :
    InsideProlongerRun D N t b gh lh pending m := by
  let Q := Erdos872.quotientCone D N t
  let U := unionAll pending
  have hm := tr.inside_mem_effective hD ht ha
  have hphase := tr.prolonger_ready_phase hb hready
  have hErase : Action.erase U ∈ legalActions Q lp :=
    tr.flush_legal_of_mem ht hm
  let lp₁ := step Q lp (Action.erase U)
  have hm₁ : m ∈ liveLegal Q lp₁.state := tr.mem_live_after_flush hm
  have hstage₁ : lp₁.stage = Stage.actorAction := rfl
  have hSelect : Action.select m ∈ legalActions Q lp₁ := by
    rcases hphase with ⟨r, hr⟩ | hr
    · exact select_mem_legalActions_of_opening hstage₁ (by simpa [lp₁, step] using hr) hm₁
    · exact select_mem_legalActions_of_regular hstage₁ (by simpa [lp₁, step] using hr) hm₁
  let lp₂ := step Q lp₁ (Action.select m)
  let run : LegalRun Q lp [Action.erase U, Action.select m] lp₂ :=
    .cons hErase (.cons hSelect (.nil lp₂))
  refine ⟨lp₂, run, ?_, ?_, ?_⟩
  · rcases hphase with ⟨r, hr⟩ | hr <;> simp [lp₂, lp₁, step, hr]
  · intro hf
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · intro hs
      simp [actorAt, tr.local_stage] at hs
    · intro hs
      rcases hphase with ⟨r, hr⟩ | hr <;>
        simp [actorAt, step, hr] at hs
  · intro hcorr
    exact hcorr.after_inside_select ht

lemma erase_legal_actor_ne_shortener
    {D : Finset Vertex} {p : Pos} {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D p) :
    actorAt D p ≠ some Actor.shortener := by
  intro hs
  unfold actorAt at hs
  split at hs
  · contradiction
  · rename_i hlive
    unfold legalActions at ha
    rw [if_neg hlive] at ha
    cases hstage : p.stage with
    | beforeErase => simp [hstage] at hs
    | actorAction =>
        cases hphase : p.phase with
        | opening r => cases r <;> simp [hstage, hphase, selectionActions] at ha
        | regular who =>
            cases who <;> simp [hstage, hphase, selectionActions] at ha

lemma legal_action_at_shortener_is_select
    {D : Finset Vertex} {p : Pos} {a : Action}
    (hs : actorAt D p = some Actor.shortener)
    (ha : a ∈ legalActions D p) :
    ∃ m, a = Action.select m := by
  unfold actorAt at hs
  split at hs
  · contradiction
  · rename_i hlive
    cases hstage : p.stage with
    | beforeErase => simp [hstage] at hs
    | actorAction =>
        cases hphase : p.phase with
        | opening r => cases r <;> simp [hstage, hphase] at hs
        | regular who =>
            cases who with
            | prolonger => simp [hstage, hphase] at hs
            | shortener =>
                unfold legalActions at ha
                rw [if_neg hlive] at ha
                simp only [hstage, hphase, selectionActions,
                  Finset.mem_image] at ha
                rcases ha with ⟨m, hm, hma⟩
                exact ⟨m, hma.symm⟩

lemma select_mem_legalActions_of_shortener
    {D : Finset Vertex} {p : Pos} {m : Vertex}
    (hs : actorAt D p = some Actor.shortener)
    (hm : m ∈ liveLegal D p.state) :
    Action.select m ∈ legalActions D p := by
  unfold actorAt at hs
  split at hs
  · contradiction
  · rename_i hlive
    cases hstage : p.stage with
    | beforeErase => simp [hstage] at hs
    | actorAction =>
        cases hphase : p.phase with
        | opening r => cases r <;> simp [hstage, hphase] at hs
        | regular who =>
            cases who with
            | prolonger => simp [hstage, hphase] at hs
            | shortener =>
                simp [legalActions, hlive, hstage, hphase, selectionActions, hm]

lemma FollowsShortenerStrategy.snoc_nonshortener
    {D : Finset Vertex} {start p : Pos}
    {h : History D start p} {a : Action}
    (hf : FollowsShortenerStrategy optimalShortener h)
    (ha : a ∈ legalActions D p)
    (hnot : actorAt D p ≠ some Actor.shortener) :
    FollowsShortenerStrategy optimalShortener (.snoc h a ha) := by
  exact ⟨hf, fun hs => False.elim (hnot hs)⟩

theorem SweepTrace.global_shortener_select_legal
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hglobalActor : actorAt D gp = some Actor.shortener)
    (hm : m ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    Action.select (t * m) ∈ legalActions D gp := by
  have hmQuot : m ∈ quotientLive D N t gp := by
    rw [tr.live_corresponds]
    exact hm
  exact select_mem_legalActions_of_shortener hglobalActor
    (Finset.mem_filter.mp hmQuot).2

theorem SweepTrace.first_endOpening_legal_of_mem
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m r}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hphase : lp.phase = Phase.opening r)
    (hm : m ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    Action.endOpening ∈ legalActions (Erdos872.quotientCone D N t)
      (step (Erdos872.quotientCone D N t) lp
        (Action.erase (unionAll pending))) := by
  have hm' := tr.mem_live_after_flush hm
  apply endOpening_mem_legalActions rfl
    (by simpa [step] using hphase)
  exact Finset.nonempty_iff_ne_empty.mp ⟨m, hm'⟩

structure DirectShortenerRun
    (D : Finset Vertex) (N t b : ℕ)
    {gp lp : Pos} (gh : History D (initialPos b) gp)
    (lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp)
    (pending : List (Finset Vertex)) where
  m : Vertex
  localEnd : Pos
  run : LegalRun (Erdos872.quotientCone D N t) lp
    [Action.erase (unionAll pending), Action.select m] localEnd
  globalLegal : Action.select (t * m) ∈ legalActions D gp
  endStage : localEnd.stage = Stage.beforeErase
  preservesFixed : FollowsShortenerStrategy optimalShortener lh →
    FollowsShortenerStrategy optimalShortener (run.appendHistory lh)
  preservesLive : LiveCorresponds D N t gp lp pending →
    LiveCorresponds D N t (step D gp (Action.select (t * m))) localEnd []

noncomputable def SweepTrace.buildDirectShortenerRun
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode}
    (ht : 0 < t)
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hglobalActor : actorAt D gp = some Actor.shortener)
    (hlocalPhase : lp.phase = Phase.regular Player.shortener)
    {seed : Vertex}
    (hseed : seed ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    DirectShortenerRun D N t b (gp := gp) (lp := lp) gh lh pending := by
  let Q := Erdos872.quotientCone D N t
  let U := unionAll pending
  have hErase : Action.erase U ∈ legalActions Q lp :=
    tr.flush_legal_of_mem ht hseed
  let p₁ := step Q lp (Action.erase U)
  have hseed₁ : seed ∈ liveLegal Q p₁.state := tr.mem_live_after_flush hseed
  have hLive₁ : liveLegal Q p₁.state ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨seed, hseed₁⟩
  let h₁ : History Q (initialPos (b + 1)) p₁ := .snoc lh _ hErase
  have hs : actorAt Q p₁ = some Actor.shortener := by
    unfold actorAt
    rw [if_neg hLive₁]
    simp [p₁, step, hlocalPhase]
  let chosen := optimalShortener h₁ hs
  let m := Classical.choose (legal_action_at_shortener_is_select hs chosen.2)
  have hm : chosen.1 = Action.select m :=
    Classical.choose_spec (legal_action_at_shortener_is_select hs chosen.2)
  have hSelect : Action.select m ∈ legalActions Q p₁ := by
    rw [← hm]
    exact chosen.2
  let p₂ := step Q p₁ (Action.select m)
  let run : LegalRun Q lp [Action.erase U, Action.select m] p₂ :=
    .cons hErase (.cons hSelect (.nil p₂))
  have hmEffective : m ∈ effectiveLocalLive Q lp pending := by
    rw [effectiveLocalLive, ← liveLegal_eraseState_eq_sdiff]
    simpa [p₁, step] using select_mem_liveLegal_of_legal hSelect
  have hmQuot : m ∈ quotientLive D N t gp := by
    rw [tr.live_corresponds]
    exact hmEffective
  have htmLive : t * m ∈ liveLegal D gp.state :=
    (Finset.mem_filter.mp hmQuot).2
  have hGlobalLegal := select_mem_legalActions_of_shortener hglobalActor htmLive
  refine ⟨m, p₂, run, hGlobalLegal, ?_, ?_, ?_⟩
  · simp [p₂, p₁, step, hlocalPhase]
  · intro hf
    have hf₁ := hf.snoc_nonshortener hErase
      (erase_legal_actor_ne_shortener hErase)
    refine ⟨hf₁, ?_⟩
    intro hs'
    rw [show hs' = hs from Subsingleton.elim _ _]
    change Action.select m = chosen.1
    exact hm.symm
  · intro hcorr
    exact hcorr.after_inside_select ht

theorem SweepTrace.advance_pass_legal_of_mem
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t) (initialPos (b + 1)) lp}
    {batches pending mode m}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hphase : lp.phase = Phase.regular Player.prolonger)
    (hm : m ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    Action.pass ∈ legalActions (Erdos872.quotientCone D N t)
      (step (Erdos872.quotientCone D N t) lp
        (Action.erase (unionAll pending))) := by
  have hm' := tr.mem_live_after_flush hm
  apply pass_mem_legalActions rfl
    (by simpa [step] using hphase)
  exact Finset.nonempty_iff_ne_empty.mp ⟨m, hm'⟩

private lemma maximizing_node_outcome_le
    {D : Finset Vertex} {p : Pos} {a : Action}
    (ha : a ∈ legalActions D p)
    (hnotS : actorAt D p ≠ some Actor.shortener) :
    score a + gameValue D (step D p a) ≤ gameValue D p := by
  have hne : (legalActions D p).Nonempty := ⟨a, ha⟩
  conv_rhs => rw [gameValue]
  simp only [dif_pos hne]
  cases hactor : actorAt D p with
  | none =>
      have hempty := legalActions_eq_empty_of_actorAt_none D p hactor
      simp [hempty] at ha
  | some who =>
      cases who with
      | eraser =>
          simp only
          have hm : (⟨a, ha⟩ : {z // z ∈ legalActions D p}) ∈
              (legalActions D p).attach := by simp
          exact Finset.le_sup'
            (fun z : {z // z ∈ legalActions D p} =>
              score z.1 + gameValue D (step D p z.1)) hm
      | prolonger =>
          simp only
          have hm : (⟨a, ha⟩ : {z // z ∈ legalActions D p}) ∈
              (legalActions D p).attach := by simp
          exact Finset.le_sup'
            (fun z : {z // z ∈ legalActions D p} =>
              score z.1 + gameValue D (step D p z.1)) hm
      | shortener => exact False.elim (hnotS hactor)

theorem history_totalScore_add_value_le
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p) (hf : FollowsLocalMinimizer h) :
    h.totalScore + gameValue D p ≤ gameValue D start := by
  induction h with
  | root => simp [History.totalScore]
  | @snoc q h a ha ih =>
      rcases hf with ⟨hf, hmin⟩
      have ih' := ih hf
      by_cases hs : actorAt D q = some Actor.shortener
      · have heq := hmin hs
        rw [History.totalScore]
        omega
      · have hmax := maximizing_node_outcome_le ha hs
        rw [History.totalScore]
        omega

lemma History.totalScore_eq_selectedVertices_length
    {D : Finset Vertex} {start p : Pos} (h : History D start p) :
    h.totalScore = (selectedVertices h.actions).length := by
  induction h with
  | root => rfl
  | snoc h a ha ih =>
      cases a <;>
        simp [History.totalScore, History.actions, selectedVertices_append,
          selectedVertices, score, ih]

structure CompletedSweepTrace
    (D : Finset Vertex) (N t b : ℕ) where
  globalEnd : Pos
  globalHistory : History D (initialPos b) globalEnd
  localEnd : Pos
  localHistory : History (Erdos872.quotientCone D N t)
    (initialPos (b + 1)) localEnd
  erasureBatches : List (List (Finset Vertex))
  pending : List (Finset Vertex)
  mode : LocalMode b
  exactProjection : SweepTrace D N t b globalHistory localHistory
    erasureBatches pending mode
  activated : mode.tally? ≠ none
  globalComplete : actorAt D globalEnd = none

theorem OpeningTally.count_le_max_of_baseOpeningCount
    {b : ℕ} (c : OpeningTally b) (hbase : c.baseOpeningCount ≤ b) :
    c.count ≤ max (b + 1) 2 := by
  cases c <;>
    simp [OpeningTally.baseOpeningCount, OpeningTally.count] at hbase ⊢ <;>
    omega

theorem LocalMode.count_le_max_of_operationalBudget
    {b : ℕ} {gp : Pos} (mode : LocalMode b)
    (hbudget : OperationalBudget gp mode)
    (hactive : mode.tally? ≠ none) : mode.count ≤ max (b + 1) 2 := by
  cases mode with
  | openingDormant => simp [LocalMode.tally?] at hactive
  | openingActive k =>
      rcases hbudget with ⟨r, hphase, hkr⟩
      simp [LocalMode.count]
      omega
  | postDormant => simp [LocalMode.tally?] at hactive
  | waitingFirst c => exact c.count_le_max_of_baseOpeningCount hbudget
  | responseDueFirst c => exact c.count_le_max_of_baseOpeningCount hbudget
  | running c => exact c.count_le_max_of_baseOpeningCount hbudget
  | responseDueLater c => exact c.count_le_max_of_baseOpeningCount hbudget
  | deadFirst c => exact c.count_le_max_of_baseOpeningCount hbudget
  | deadLater c => exact c.count_le_max_of_baseOpeningCount hbudget

theorem CompletedSweepTrace.opening_count_le_max
    {D : Finset Vertex} {N t b : ℕ}
    (tr : CompletedSweepTrace D N t b) :
    projectedOpeningCount t tr.globalHistory.scheduledActions ≤
      max (b + 1) 2 := by
  rw [tr.exactProjection.projectedOpeningCount_eq]
  exact tr.mode.count_le_max_of_operationalBudget
    tr.exactProjection.operationalBudget tr.activated

theorem CompletedSweepTrace.opening_count_le
    {D : Finset Vertex} {N t b : ℕ} (hb : 1 ≤ b)
    (tr : CompletedSweepTrace D N t b) :
    projectedOpeningCount t tr.globalHistory.scheduledActions ≤ b + 1 := by
  rw [← Erdos872.local_opening_count b hb]
  exact tr.opening_count_le_max

lemma liveLegal_eq_empty_of_actorAt_none
    {D : Finset Vertex} {p : Pos} (h : actorAt D p = none) :
    liveLegal D p.state = ∅ := by
  unfold actorAt at h
  split at h
  · assumption
  · cases hs : p.stage <;> simp [hs] at h
    cases hp : p.phase <;> simp [hp] at h
    rename_i who
    cases who <;> simp at h

theorem CompletedSweepTrace.effective_local_terminal
    {D : Finset Vertex} {N t b : ℕ}
    (tr : CompletedSweepTrace D N t b) :
    effectiveLocalLive (Erdos872.quotientCone D N t)
      tr.localEnd tr.pending = ∅ := by
  have hcorr := tr.exactProjection.live_corresponds
  have hempty := liveLegal_eq_empty_of_actorAt_none tr.globalComplete
  rw [HistoryLiveCorresponds, LiveCorresponds, quotientLive, hempty] at hcorr
  simpa [Erdos872.quotientCone] using hcorr.symm

inductive FinalizedLocalTrace
    {D : Finset Vertex} {N t b : ℕ} (tr : CompletedSweepTrace D N t b) : Type
  | alreadyTerminal
      (hterminal : actorAt (Erdos872.quotientCone D N t) tr.localEnd = none) :
      FinalizedLocalTrace tr
  | flushed
      (hlegal : Action.erase (unionAll tr.pending) ∈
        legalActions (Erdos872.quotientCone D N t) tr.localEnd)
      (hterminal : actorAt (Erdos872.quotientCone D N t)
        (step (Erdos872.quotientCone D N t) tr.localEnd
          (Action.erase (unionAll tr.pending))) = none) :
      FinalizedLocalTrace tr

def FinalizedLocalTrace.end
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b} :
    FinalizedLocalTrace tr → Pos
  | .alreadyTerminal _ => tr.localEnd
  | .flushed _ _ =>
      step (Erdos872.quotientCone D N t) tr.localEnd
        (Action.erase (unionAll tr.pending))

def FinalizedLocalTrace.history
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    History (Erdos872.quotientCone D N t) (initialPos (b + 1)) fin.end := by
  cases fin with
  | alreadyTerminal => exact tr.localHistory
  | flushed hlegal hterminal =>
      exact History.snoc tr.localHistory _ hlegal

def FinalizedLocalTrace.batches
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b} :
    FinalizedLocalTrace tr → List (List (Finset Vertex))
  | .alreadyTerminal _ => tr.erasureBatches
  | .flushed _ _ => tr.erasureBatches ++ [tr.pending]

def FinalizedLocalTrace.residual
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b} :
    FinalizedLocalTrace tr → List (Finset Vertex)
  | .alreadyTerminal _ => tr.pending
  | .flushed _ _ => []

noncomputable def CompletedSweepTrace.finalize
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t)
    (tr : CompletedSweepTrace D N t b) : FinalizedLocalTrace tr := by
  let Q := Erdos872.quotientCone D N t
  let U := unionAll tr.pending
  have hU : IsUpset Q U := unionAll_isUpset
    (tr.exactProjection.pending_are_upsets ht)
  have heffective := tr.effective_local_terminal
  change liveLegal Q tr.localEnd.state \ U = ∅ at heffective
  by_cases hlive : liveLegal Q tr.localEnd.state = ∅
  · apply FinalizedLocalTrace.alreadyTerminal
    change actorAt Q tr.localEnd = none
    unfold actorAt
    rw [if_pos hlive]
  · have hstage : tr.localEnd.stage = Stage.beforeErase :=
      tr.exactProjection.local_stage
    have hlegal : Action.erase U ∈ legalActions Q tr.localEnd := by
      unfold legalActions
      rw [if_neg hlive, hstage]
      unfold erasureActions
      apply Finset.mem_image.mpr
      refine ⟨U, ?_, rfl⟩
      simp only [globalUpsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hU.1, hU⟩
    apply FinalizedLocalTrace.flushed hlegal
    have hafter : liveLegal Q
        (step Q tr.localEnd (Action.erase U)).state = ∅ := by
      rw [show (step Q tr.localEnd (Action.erase U)).state =
          eraseState Q tr.localEnd.state U by rfl]
      rw [liveLegal_eraseState_eq_sdiff]
      exact heffective
    change actorAt Q (step Q tr.localEnd (Action.erase U)) = none
    unfold actorAt
    rw [if_pos hafter]

theorem FinalizedLocalTrace.terminal
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    actorAt (Erdos872.quotientCone D N t) fin.end = none := by
  cases fin with
  | alreadyTerminal hterminal => exact hterminal
  | flushed hlegal hterminal => exact hterminal

theorem FinalizedLocalTrace.actions_eq
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    fin.history.actions =
      match fin with
      | .alreadyTerminal _ => tr.localHistory.actions
      | .flushed _ _ =>
          tr.localHistory.actions ++ [Action.erase (unionAll tr.pending)] := by
  cases fin with
  | alreadyTerminal _ => rfl
  | flushed _ _ => simp [FinalizedLocalTrace.history, History.actions]

theorem FinalizedLocalTrace.erases_exactly
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    erasurePayloads fin.history.actions = fin.batches.map unionAll := by
  cases fin with
  | alreadyTerminal hterminal =>
      exact tr.exactProjection.erases_exactly
  | flushed hlegal hterminal =>
      rw [FinalizedLocalTrace.actions_eq, erasurePayloads_append,
        tr.exactProjection.erases_exactly]
      simp [FinalizedLocalTrace.batches, erasurePayloads]

theorem FinalizedLocalTrace.conserves_disturbances
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    fin.batches.flatten ++ fin.residual =
      projectedDisturbances D N t tr.globalHistory.actions := by
  cases fin with
  | alreadyTerminal hterminal =>
      exact tr.exactProjection.conserves_disturbances
  | flushed hlegal hterminal =>
      rw [FinalizedLocalTrace.batches, FinalizedLocalTrace.residual,
        List.append_nil, List.flatten_append]
      simpa using tr.exactProjection.conserves_disturbances

theorem FinalizedLocalTrace.residual_empty_or_terminal
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    fin.residual = [] ∨
      actorAt (Erdos872.quotientCone D N t) tr.localEnd = none := by
  cases fin with
  | alreadyTerminal hterminal => exact Or.inr hterminal
  | flushed hlegal hterminal => exact Or.inl rfl

theorem FinalizedLocalTrace.selected_eq
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    selectedVertices fin.history.actions =
      selectedVertices tr.localHistory.actions := by
  cases fin with
  | alreadyTerminal hterminal => rfl
  | flushed hlegal hterminal =>
      rw [FinalizedLocalTrace.actions_eq, selectedVertices_append]
      simp [selectedVertices]

theorem FinalizedLocalTrace.follows_fixed_strategy
    {D : Finset Vertex} {N t b : ℕ} {tr : CompletedSweepTrace D N t b}
    (fin : FinalizedLocalTrace tr) :
    FollowsShortenerStrategy optimalShortener fin.history := by
  cases fin with
  | alreadyTerminal hterminal =>
      exact tr.exactProjection.follows_fixed_strategy
  | flushed hlegal hterminal =>
      refine ⟨tr.exactProjection.follows_fixed_strategy, ?_⟩
      intro hs
      exact False.elim (erase_legal_actor_ne_shortener hlegal hs)

lemma gameValue_eq_zero_of_actorAt_none
    {D : Finset Vertex} {p : Pos} (hterminal : actorAt D p = none) :
    gameValue D p = 0 := by
  have hempty := legalActions_eq_empty_of_actorAt_none D p hterminal
  rw [gameValue]
  simp [hempty]

theorem projected_inside_count_le_v
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t)
    (tr : CompletedSweepTrace D N t b) :
    (projectedConeSelections t tr.globalHistory.actions).length ≤
      v (b + 1) (Erdos872.quotientCone D N t) := by
  let fin := tr.finalize ht
  have hterminal := fin.terminal
  have hprefix := history_totalScore_add_value_le fin.history
    (followsOptimalShortener_implies_minimizer fin.history
      fin.follows_fixed_strategy)
  have hzero := gameValue_eq_zero_of_actorAt_none hterminal
  rw [hzero, Nat.add_zero] at hprefix
  rw [fin.history.totalScore_eq_selectedVertices_length,
    fin.selected_eq, tr.exactProjection.retains_exactly ht] at hprefix
  simpa [v] using hprefix

theorem CompletedSweepTrace.bounds
    {D : Finset Vertex} {N t b : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
    (tr : CompletedSweepTrace D N t b) :
    projectedOpeningCount t tr.globalHistory.scheduledActions ≤ b + 1 ∧
      (projectedConeSelections t tr.globalHistory.actions).length ≤
        v (b + 1) (Erdos872.quotientCone D N t) :=
  ⟨tr.opening_count_le hb, projected_inside_count_le_v ht tr⟩

theorem quotientCone_isDownset
    {D : Finset Vertex} {N t : ℕ}
    (hD : IsDownset N D) (ht : 0 < t) :
    IsDownset (N / t) (Erdos872.quotientCone D N t) := by
  have hDiv : Erdos872.DivDownset D := by
    intro x y hx hyx
    have hxBoard := hD.1 hx
    have hxPos : 0 < x := (Finset.mem_Icc.mp hxBoard).1
    have hyPos : 0 < y := Nat.pos_of_dvd_of_pos hyx hxPos
    have hyLe : y ≤ x := Nat.le_of_dvd hxPos hyx
    exact hD.2 x hx y
      (Finset.mem_Icc.mpr
        ⟨hyPos, hyLe.trans (Finset.mem_Icc.mp hxBoard).2⟩) hyx
  have hQ := Erdos872.quotientCone_downset (N := N) (t := t) hDiv ht
  exact ⟨fun _ hm => (Finset.mem_filter.mp hm).1,
    fun _ hx _ _ hyx => hQ hx hyx⟩

theorem projected_inside_count_le_V
    {D : Finset Vertex} {N t b : ℕ}
    (hD : IsDownset N D) (ht : 0 < t)
    (tr : CompletedSweepTrace D N t b) :
    (projectedConeSelections t tr.globalHistory.actions).length ≤
      V (b + 1) (N / t) := by
  refine (projected_inside_count_le_v ht tr).trans ?_
  unfold V
  apply Finset.le_sup
  exact mem_downsets_iff.mpr (quotientCone_isDownset hD ht)

end

end Erdos872R177
end

-- Module: Erdos872R177.SelfRough
section
namespace Erdos872

theorem selfRough_lcm_nested
    {N s t : ℕ} {H : ℝ}
    (hN : 0 < N) (hs : 0 < s) (ht : 0 < t) (hH : 1 < H)
    (hsRough : H * (N : ℝ) / (s : ℝ) < (s.minFac : ℝ))
    (htRough : H * (N : ℝ) / (t : ℝ) < (t.minFac : ℝ))
    (hlcm : Nat.lcm s t ≤ N) :
    s ∣ t ∨ t ∣ s := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsreal : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htreal : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hN_lt_HN : (N : ℝ) < H * (N : ℝ) := by
    simpa using mul_lt_mul_of_pos_right hH hNreal
  have hsRoughNat : N < s.minFac * s := by
    have hsMul : H * (N : ℝ) < (s.minFac : ℝ) * (s : ℝ) :=
      (div_lt_iff₀ hsreal).mp hsRough
    exact_mod_cast hN_lt_HN.trans hsMul
  have htRoughNat : N < t.minFac * t := by
    have htMul : H * (N : ℝ) < (t.minFac : ℝ) * (t : ℝ) :=
      (div_lt_iff₀ htreal).mp htRough
    exact_mod_cast hN_lt_HN.trans htMul
  have rough_lcm_gt
      {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hab_dvd : ¬a ∣ b)
      (haRough : N < a.minFac * a) :
      N < Nat.lcm a b := by
    have hgcd_pos : 0 < Nat.gcd b a := Nat.gcd_pos_of_pos_right b ha
    have hgcd_ne : Nat.gcd b a ≠ a := by
      intro hgcd
      exact hab_dvd (Nat.gcd_eq_right_iff_dvd.mp hgcd)
    have hgcd_lt : Nat.gcd b a < a := by
      exact Nat.lt_of_le_of_ne (Nat.gcd_le_right b ha) hgcd_ne
    have hquot_one : 1 < a / Nat.gcd b a := by
      apply (Nat.lt_div_iff_mul_lt_of_dvd (Nat.ne_of_gt hgcd_pos)
        (Nat.gcd_dvd_right b a)).2
      simpa using hgcd_lt
    have hquot_two : 2 ≤ a / Nat.gcd b a := by omega
    have hminFac : a.minFac ≤ a / Nat.gcd b a :=
      Nat.minFac_le_of_dvd hquot_two
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b a))
    have hproduct :
        a.minFac * a ≤ (a / Nat.gcd b a) * b :=
      Nat.mul_le_mul hminFac hab
    have hlcm_formula :
        Nat.lcm b a = b * (a / Nat.gcd b a) := by
      rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc b (Nat.gcd_dvd_right b a)]
    calc
      N < a.minFac * a := haRough
      _ ≤ (a / Nat.gcd b a) * b := hproduct
      _ = b * (a / Nat.gcd b a) := Nat.mul_comm _ _
      _ = Nat.lcm b a := hlcm_formula.symm
      _ = Nat.lcm a b := Nat.lcm_comm b a
  by_cases hst : s ∣ t
  · exact Or.inl hst
  by_cases hts : t ∣ s
  · exact Or.inr hts
  exfalso
  rcases le_total s t with hle | hle
  · exact (Nat.not_lt_of_ge hlcm) (rough_lcm_gt hs hle hst hsRoughNat)
  · have hcontra := rough_lcm_gt ht hle hts htRoughNat
    rw [Nat.lcm_comm t s] at hcontra
    exact (Nat.not_lt_of_ge hlcm) hcontra

end Erdos872
end

-- Module: Erdos872R177.RootCones
section
namespace Erdos872

def InCone (N t x : ℕ) : Prop := 0 < x ∧ t ∣ x ∧ x ≤ N

theorem no_common_multiple_of_selfRough_incomparable
    {N s t : ℕ} {H : ℝ}
    (hN : 0 < N) (hs : 0 < s) (ht : 0 < t) (hH : 1 < H)
    (hsRough : H * (N : ℝ) / (s : ℝ) < (s.minFac : ℝ))
    (htRough : H * (N : ℝ) / (t : ℝ) < (t.minFac : ℝ))
    (hincomp : ¬s ∣ t ∧ ¬t ∣ s) :
    ∀ x, 0 < x → x ≤ N → ¬(s ∣ x ∧ t ∣ x) := by
  intro x hxpos hx hcommon
  have hlcm_dvd : Nat.lcm s t ∣ x := Nat.lcm_dvd hcommon.1 hcommon.2
  have hlcm : Nat.lcm s t ≤ N :=
    (Nat.le_of_dvd hxpos hlcm_dvd).trans hx
  rcases selfRough_lcm_nested hN hs ht hH hsRough htRough hlcm with hst | hts
  · exact hincomp.1 hst
  · exact hincomp.2 hts

theorem selfRough_cones_disjoint
    {N s t : ℕ} {H : ℝ}
    (hN : 0 < N) (hs : 0 < s) (ht : 0 < t) (hH : 1 < H)
    (hsRough : H * (N : ℝ) / (s : ℝ) < (s.minFac : ℝ))
    (htRough : H * (N : ℝ) / (t : ℝ) < (t.minFac : ℝ))
    (hincomp : ¬s ∣ t ∧ ¬t ∣ s) :
    ∀ x, InCone N s x → ¬InCone N t x := by
  intro x hxs hxt
  exact no_common_multiple_of_selfRough_incomparable
    hN hs ht hH hsRough htRough hincomp x hxs.1 hxs.2.2 ⟨hxs.2.1, hxt.2.1⟩

theorem selfRough_cones_divisibility_incomparable
    {N s t x y : ℕ} {H : ℝ}
    (hN : 0 < N) (hs : 0 < s) (ht : 0 < t) (hH : 1 < H)
    (hsRough : H * (N : ℝ) / (s : ℝ) < (s.minFac : ℝ))
    (htRough : H * (N : ℝ) / (t : ℝ) < (t.minFac : ℝ))
    (hincomp : ¬s ∣ t ∧ ¬t ∣ s)
    (hx : InCone N s x) (hy : InCone N t y) :
    ¬x ∣ y ∧ ¬y ∣ x := by
  constructor
  · intro hxy
    exact no_common_multiple_of_selfRough_incomparable
      hN hs ht hH hsRough htRough hincomp y hy.1 hy.2.2
      ⟨dvd_trans hx.2.1 hxy, hy.2.1⟩
  · intro hyx
    exact no_common_multiple_of_selfRough_incomparable
      hN hs ht hH hsRough htRough hincomp x hx.1 hx.2.2
      ⟨hx.2.1, dvd_trans hy.2.1 hyx⟩

end Erdos872
end

-- Module: Erdos872R177.MinimalRoots
section
namespace Erdos872

def IsMinimalRoot (T : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ T ∧ ∀ ⦃s : ℕ⦄, s ∈ T → s ∣ r → r ∣ s

theorem exists_minimalRoot_dvd
    {T : Finset ℕ} (hTpos : ∀ t ∈ T, 0 < t) {t : ℕ} (ht : t ∈ T) :
    ∃ r, IsMinimalRoot T r ∧ r ∣ t := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases hroot : IsMinimalRoot T t
      · exact ⟨t, hroot, dvd_rfl⟩
      · have hdesc : ∃ s, s ∈ T ∧ s ∣ t ∧ ¬t ∣ s := by
          by_contra hnone
          apply hroot
          refine ⟨ht, ?_⟩
          intro s hsT hst
          by_contra hts
          exact hnone ⟨s, hsT, hst, hts⟩
        rcases hdesc with ⟨s, hsT, hst, hnots⟩
        have htPos : 0 < t := hTpos t ht
        have hstLe : s ≤ t := Nat.le_of_dvd htPos hst
        have hstNe : s ≠ t := by
          intro heq
          subst s
          exact hnots dvd_rfl
        have hstLt : s < t := Nat.lt_of_le_of_ne hstLe hstNe
        rcases ih s hstLt hsT with ⟨r, hr, hrs⟩
        exact ⟨r, hr, hrs.trans hst⟩

theorem distinct_minimalRoots_incomparable
    {T : Finset ℕ} {r s : ℕ}
    (hr : IsMinimalRoot T r) (hs : IsMinimalRoot T s) (hne : r ≠ s) :
    ¬r ∣ s ∧ ¬s ∣ r := by
  constructor
  · intro hrs
    exact hne (Nat.dvd_antisymm hrs (hs.2 hr.1 hrs))
  · intro hsr
    exact hne (Nat.dvd_antisymm (hr.2 hs.1 hsr) hsr)

def SelfRoughTags (T : Finset ℕ) (N : ℕ) (H : ℝ) : Prop :=
  ∀ t ∈ T, 0 < t ∧ H * (N : ℝ) / (t : ℝ) < (t.minFac : ℝ)

theorem minimalRoot_cones_disjoint
    {T : Finset ℕ} {N r s : ℕ} {H : ℝ}
    (hN : 0 < N) (hH : 1 < H) (hrough : SelfRoughTags T N H)
    (hr : IsMinimalRoot T r) (hs : IsMinimalRoot T s) (hne : r ≠ s) :
    ∀ x, InCone N r x → ¬InCone N s x := by
  have hrRough := hrough r hr.1
  have hsRough := hrough s hs.1
  exact selfRough_cones_disjoint hN hrRough.1 hsRough.1 hH
    hrRough.2 hsRough.2 (distinct_minimalRoots_incomparable hr hs hne)

theorem minimalRoot_cones_divisibility_incomparable
    {T : Finset ℕ} {N r s x y : ℕ} {H : ℝ}
    (hN : 0 < N) (hH : 1 < H) (hrough : SelfRoughTags T N H)
    (hr : IsMinimalRoot T r) (hs : IsMinimalRoot T s) (hne : r ≠ s)
    (hx : InCone N r x) (hy : InCone N s y) :
    ¬x ∣ y ∧ ¬y ∣ x := by
  have hrRough := hrough r hr.1
  have hsRough := hrough s hs.1
  exact selfRough_cones_divisibility_incomparable hN hrRough.1 hsRough.1 hH
    hrRough.2 hsRough.2 (distinct_minimalRoots_incomparable hr hs hne) hx hy

end Erdos872
end

-- Module: Erdos872R177.RootSweepGeometry
section
namespace Erdos872R177

open Finset

noncomputable section

def rootCone (N t : ℕ) : Finset Vertex :=
  (board N).filter fun x ↦ t ∣ x

@[simp] theorem rootCone_mem_iff {N t x : ℕ} :
    x ∈ rootCone N t ↔ Erdos872.InCone N t x := by
  simp only [rootCone, mem_filter, board, mem_Icc, Erdos872.InCone]
  constructor
  · rintro ⟨⟨hxOne, hxN⟩, htx⟩
    exact ⟨by omega, htx, hxN⟩
  · rintro ⟨hxPos, htx, hxN⟩
    exact ⟨⟨by omega, hxN⟩, htx⟩

theorem rootCone_subset_board (N t : ℕ) : rootCone N t ⊆ board N := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

def CoversOutsideExceptional
    (D R exceptional : Finset Vertex) (N : ℕ) : Prop :=
  ∀ ⦃x : Vertex⦄, x ∈ D → x ∉ exceptional →
    ∃ t ∈ R, x ∈ rootCone N t

structure SweepGeometry
    (D R : Finset Vertex) (N : ℕ) where
  downset : IsDownset N D
  roots_pos : ∀ ⦃t : Vertex⦄, t ∈ R → 0 < t
  roots_mem : R ⊆ D
  cones_disjoint :
    ∀ ⦃s t : Vertex⦄, s ∈ R → t ∈ R → s ≠ t →
      Disjoint (rootCone N s) (rootCone N t)
  cones_incomparable :
    ∀ ⦃s t x y : Vertex⦄, s ∈ R → t ∈ R → s ≠ t →
      x ∈ rootCone N s → y ∈ rootCone N t → ¬Comparable x y
  exceptional : Finset Vertex
  exceptional_subset_board : exceptional ⊆ board N
  coverage : CoversOutsideExceptional D R exceptional N

namespace SweepGeometry

theorem board_containment
    {D R : Finset Vertex} {N : ℕ} (G : SweepGeometry D R N) :
    D ⊆ board N :=
  G.downset.1

theorem root_mem_cone
    {D R : Finset Vertex} {N t : ℕ} (G : SweepGeometry D R N)
    (ht : t ∈ R) : t ∈ rootCone N t := by
  apply rootCone_mem_iff.mpr
  have htD : t ∈ D := G.roots_mem ht
  have htBoard : t ∈ board N := G.downset.1 htD
  exact ⟨G.roots_pos ht, dvd_rfl, (Finset.mem_Icc.mp htBoard).2⟩

theorem root_live_initial
    {D R : Finset Vertex} {N t : ℕ} (G : SweepGeometry D R N)
    (ht : t ∈ R) : t ∈ liveLegal D emptyState := by
  simp [liveLegal, emptyState, G.roots_mem ht]

theorem root_eq_of_mem_cones
    {D R : Finset Vertex} {N s t x : ℕ} (G : SweepGeometry D R N)
    (hs : s ∈ R) (ht : t ∈ R)
    (hxs : x ∈ rootCone N s) (hxt : x ∈ rootCone N t) :
    s = t := by
  by_contra hne
  exact Finset.disjoint_left.mp (G.cones_disjoint hs ht hne) hxs hxt

theorem existsUnique_root_of_mem_cone
    {D R : Finset Vertex} {N t x : ℕ} (G : SweepGeometry D R N)
    (ht : t ∈ R) (hx : x ∈ rootCone N t) :
    ∃! s, s ∈ R ∧ x ∈ rootCone N s := by
  refine ⟨t, ⟨ht, hx⟩, ?_⟩
  intro s hs
  exact G.root_eq_of_mem_cones hs.1 ht hs.2 hx

theorem live_vertex_unique_root_of_dvd
    {D R : Finset Vertex} {N t x : ℕ} {p : Pos}
    (G : SweepGeometry D R N)
    (hxLive : x ∈ liveLegal D p.state)
    (ht : t ∈ R) (htx : t ∣ x) :
    ∃! s, s ∈ R ∧ x ∈ rootCone N s := by
  have hxD : x ∈ D := (Finset.mem_filter.mp hxLive).1
  have hxBoard : x ∈ board N := G.downset.1 hxD
  have hxPos : 0 < x := by
    have hxOne : 1 ≤ x := (Finset.mem_Icc.mp hxBoard).1
    omega
  have hxCone : x ∈ rootCone N t := by
    apply rootCone_mem_iff.mpr
    exact ⟨hxPos, htx, (Finset.mem_Icc.mp hxBoard).2⟩
  exact G.existsUnique_root_of_mem_cone ht hxCone

private lemma select_action_mem_liveLegal
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (ha : Action.select x ∈ legalActions D p) :
    x ∈ liveLegal D p.state := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · cases hstage : p.stage with
    | beforeErase =>
        simp only [hstage] at ha
        unfold erasureActions at ha
        simp at ha
    | actorAction =>
        simp only [hstage] at ha
        cases hphase : p.phase with
        | opening r =>
            cases r with
            | zero => simp [hphase] at ha
            | succ r =>
                simp only [hphase, Finset.mem_insert, selectionActions,
                  Finset.mem_image] at ha
                rcases ha with ha | ⟨y, hy, hxy⟩
                · contradiction
                · cases hxy
                  exact hy
        | regular who =>
            cases who with
            | prolonger =>
                simp only [hphase, Finset.mem_insert, selectionActions,
                  Finset.mem_image] at ha
                rcases ha with ha | ⟨y, hy, hxy⟩
                · contradiction
                · cases hxy
                  exact hy
            | shortener =>
                simpa [hphase, selectionActions] using ha

theorem selected_action_unique_root_of_dvd
    {D R : Finset Vertex} {N t x : ℕ} {p : Pos}
    (G : SweepGeometry D R N)
    (ha : Action.select x ∈ legalActions D p)
    (ht : t ∈ R) (htx : t ∣ x) :
    ∃! s, s ∈ R ∧ x ∈ rootCone N s := by
  exact G.live_vertex_unique_root_of_dvd
    (select_action_mem_liveLegal ha) ht htx

theorem outside_all_cones_mem_exceptional
    {D R : Finset Vertex} {N x : ℕ} (G : SweepGeometry D R N)
    (hxD : x ∈ D) (hout : ∀ t ∈ R, x ∉ rootCone N t) :
    x ∈ G.exceptional := by
  by_contra hxExceptional
  rcases G.coverage hxD hxExceptional with ⟨t, ht, hxt⟩
  exact hout t ht hxt

theorem nonexceptional_has_unique_root
    {D R : Finset Vertex} {N x : ℕ} (G : SweepGeometry D R N)
    (hxD : x ∈ D) (hxExceptional : x ∉ G.exceptional) :
    ∃! t, t ∈ R ∧ x ∈ rootCone N t := by
  rcases G.coverage hxD hxExceptional with ⟨t, ht, hxt⟩
  exact G.existsUnique_root_of_mem_cone ht hxt

theorem root_select_legal
    {D R : Finset Vertex} {N t : ℕ} {p : Pos}
    (G : SweepGeometry D R N) (ht : t ∈ R)
    (hs : actorAt D p = some Actor.shortener)
    (htLive : t ∈ liveLegal D p.state) :
    Action.select t ∈ legalActions D p := by
  have _ := G.roots_pos ht
  unfold actorAt at hs
  split at hs
  · contradiction
  · rename_i hlive
    cases hstage : p.stage with
    | beforeErase => simp [hstage] at hs
    | actorAction =>
        cases hphase : p.phase with
        | opening r => cases r <;> simp [hstage, hphase] at hs
        | regular who =>
            cases who with
            | prolonger => simp [hstage, hphase] at hs
            | shortener =>
                simp [legalActions, hlive, hstage, hphase,
                  selectionActions, htLive]

end SweepGeometry

theorem selected_root_cone_not_live
    {D : Finset Vertex} {N t x : ℕ} {p : Pos}
    (htSelected : t ∈ p.state.selected)
    (hxCone : x ∈ rootCone N t) :
    x ∉ liveLegal D p.state := by
  intro hxLive
  rcases Finset.mem_filter.mp hxLive with
    ⟨_, _, _, hxIncomparable⟩
  apply hxIncomparable t htSelected
  exact Or.inr (rootCone_mem_iff.mp hxCone).2.1

theorem root_selectState_kills_cone
    {D : Finset Vertex} {N t x : ℕ} {s : CoreState}
    (hxCone : x ∈ rootCone N t) :
    x ∉ liveLegal D (selectState s t) := by
  apply selected_root_cone_not_live (p := ⟨Phase.regular Player.prolonger,
    Stage.actorAction, selectState s t⟩) (by simp [selectState]) hxCone

private lemma rootSweep_step_select_state
    (D : Finset Vertex) (p : Pos) (x : Vertex) :
    (step D p (Action.select x)).state = selectState p.state x := by
  rcases p with ⟨phase, stage, state⟩
  cases phase with
  | opening r => cases r <;> rfl
  | regular who => cases who <;> rfl

theorem root_select_kills_cone
    {D : Finset Vertex} {N t x : ℕ} {p : Pos}
    (hxCone : x ∈ rootCone N t) :
    x ∉ liveLegal D (step D p (Action.select t)).state := by
  rw [rootSweep_step_select_state]
  exact root_selectState_kills_cone hxCone

theorem liveLegal_step_subset_geometry
    (D : Finset Vertex) (p : Pos) (a : Action) :
    liveLegal D (step D p a).state ⊆ liveLegal D p.state := by
  cases a with
  | erase U => exact liveLegal_erase_subset D p.state U
  | select x =>
      rw [rootSweep_step_select_state]
      exact liveLegal_select_subset D p.state x
  | pass => exact fun _ hx ↦ hx
  | endOpening => exact fun _ hx ↦ hx

inductive HistoryPrefix
    {D : Finset Vertex} {start : Pos} :
    {p q : Pos} → History D start p → History D start q → Prop
  | refl {p : Pos} (h : History D start p) : HistoryPrefix h h
  | snoc {p q : Pos} {h : History D start p} {k : History D start q}
      (prior : HistoryPrefix h k) (a : Action)
      (ha : a ∈ legalActions D q) :
      HistoryPrefix h (.snoc k a ha)

theorem HistoryPrefix.liveLegal_subset
    {D : Finset Vertex} {start p q : Pos}
    {h : History D start p} {k : History D start q}
    (hprefix : HistoryPrefix h k) :
    liveLegal D q.state ⊆ liveLegal D p.state := by
  induction hprefix with
  | refl => exact Finset.Subset.rfl
  | snoc prior a ha ih =>
      exact (liveLegal_step_subset_geometry D _ a).trans ih

theorem selected_root_cone_not_live_of_prefix
    {D : Finset Vertex} {start p q : Pos}
    {h : History D start p} {k : History D start q}
    {N t x : ℕ}
    (hprefix : HistoryPrefix h k)
    (htSelected : t ∈ p.state.selected)
    (hxCone : x ∈ rootCone N t) :
    x ∉ liveLegal D q.state := by
  intro hxLive
  exact selected_root_cone_not_live htSelected hxCone
    (hprefix.liveLegal_subset hxLive)

theorem root_selection_kills_cone_of_prefix
    {D : Finset Vertex} {start p q : Pos}
    {h : History D start p} {N t x : ℕ}
    (ha : Action.select t ∈ legalActions D p)
    {k : History D start q}
    (hprefix : HistoryPrefix (.snoc h (Action.select t) ha) k)
    (hxCone : x ∈ rootCone N t) :
    x ∉ liveLegal D q.state := by
  intro hxLive
  have hxAtSelection : x ∈
      liveLegal D (step D p (Action.select t)).state :=
    hprefix.liveLegal_subset hxLive
  exact root_select_kills_cone hxCone hxAtSelection

end

end Erdos872R177
end

-- Module: Erdos872R177.RootSweepChronology
section
namespace Erdos872R177

open Finset
open scoped BigOperators

noncomputable section

def rootWeight (N t : ℕ) : ℝ := (N : ℝ) / (t : ℝ)

def orderedRoots (R : Finset ℕ) : List ℕ := R.sort (· ≤ ·)

def nextRoot? (R : Finset ℕ) : Option ℕ := (orderedRoots R).head?

@[simp] theorem mem_orderedRoots {R : Finset ℕ} {t : ℕ} :
    t ∈ orderedRoots R ↔ t ∈ R := by
  simp [orderedRoots]

@[simp] theorem nextRoot?_eq_none_iff (R : Finset ℕ) :
    nextRoot? R = none ↔ R = ∅ := by
  constructor
  · intro hnone
    have hnil : orderedRoots R = [] := by
      cases hlist : orderedRoots R with
      | nil => rfl
      | cons a l => simp [nextRoot?, hlist] at hnone
    have hlen : (orderedRoots R).length = 0 := by simp [hnil]
    have hcard : R.card = 0 := by simpa [orderedRoots] using hlen
    exact Finset.card_eq_zero.mp hcard
  · intro hR
    subst R
    simp [nextRoot?, orderedRoots]

theorem nextRoot?_mem {R : Finset ℕ} {t : ℕ}
    (hnext : nextRoot? R = some t) : t ∈ R := by
  cases hlist : orderedRoots R with
  | nil => simp [nextRoot?, hlist] at hnext
  | cons a l =>
      have ha : a ∈ orderedRoots R := by simp [hlist]
      have hat : a = t := by simpa [nextRoot?, hlist] using hnext
      rw [← hat]
      exact mem_orderedRoots.mp ha

theorem nextRoot?_minimal {R : Finset ℕ} {t s : ℕ}
    (hnext : nextRoot? R = some t) (hs : s ∈ R) : t ≤ s := by
  cases hlist : orderedRoots R with
  | nil => simp [nextRoot?, hlist] at hnext
  | cons a l =>
      have hat : a = t := by simpa [nextRoot?, hlist] using hnext
      have hslist : s ∈ orderedRoots R := mem_orderedRoots.mpr hs
      rw [hlist] at hslist
      have hsorted : (orderedRoots R).Pairwise (· ≤ ·) := by
        simp [orderedRoots]
      rw [hlist] at hsorted
      rcases List.pairwise_cons.mp hsorted with ⟨hale, _⟩
      rcases List.mem_cons.mp hslist with rfl | hsl
      · exact hat.ge
      · simpa [hat] using hale s hsl

theorem rootWeight_nonneg (N t : ℕ) : 0 ≤ rootWeight N t := by
  exact div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg t)

theorem rootWeight_antitone {N s t : ℕ}
    (hN : 0 ≤ (N : ℝ)) (hs : 0 < s) (hst : s ≤ t) :
    rootWeight N t ≤ rootWeight N s := by
  apply div_le_div_of_nonneg_left hN
  · exact_mod_cast hs
  · exact_mod_cast hst

theorem nextRoot?_weight_ge {N : ℕ} {R : Finset ℕ} {t s : ℕ}
    (hN : 0 ≤ (N : ℝ)) (hpos : ∀ r ∈ R, 0 < r)
    (hnext : nextRoot? R = some t) (hs : s ∈ R) :
    rootWeight N s ≤ rootWeight N t := by
  exact rootWeight_antitone hN (hpos t (nextRoot?_mem hnext))
    (nextRoot?_minimal hnext hs)

def rootWeightSum (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ t ∈ S, rootWeight N t

def rootWeightList (N : ℕ) (xs : List ℕ) : ℝ :=
  (xs.map (rootWeight N)).sum

noncomputable def nuMax (N : ℕ) (R : Finset ℕ) : ℝ :=
  if h : R.Nonempty then R.sup' h (rootWeight N) else 0

theorem rootWeight_le_nuMax {N t : ℕ} {R : Finset ℕ} (ht : t ∈ R) :
    rootWeight N t ≤ nuMax N R := by
  rw [nuMax, dif_pos ⟨t, ht⟩]
  exact Finset.le_sup' (rootWeight N) ht

theorem nuMax_nonneg (N : ℕ) (R : Finset ℕ) : 0 ≤ nuMax N R := by
  by_cases hR : R.Nonempty
  · rcases hR with ⟨t, ht⟩
    exact (rootWeight_nonneg N t).trans (rootWeight_le_nuMax ht)
  · simp [nuMax, hR]

theorem rootWeightSum_nonneg (N : ℕ) (S : Finset ℕ) :
    0 ≤ rootWeightSum N S := by
  exact Finset.sum_nonneg fun t _ => rootWeight_nonneg N t

theorem rootWeightList_toFinset {N : ℕ} {xs : List ℕ}
    (hxs : xs.Nodup) :
    rootWeightSum N xs.toFinset = rootWeightList N xs := by
  exact List.sum_toFinset (rootWeight N) hxs

theorem rootWeightList_le_length_mul_nuMax
    {N : ℕ} {R : Finset ℕ} {xs : List ℕ}
    (hmem : ∀ t ∈ xs, t ∈ R) :
    rootWeightList N xs ≤ (xs.length : ℝ) * nuMax N R := by
  induction xs with
  | nil => simp [rootWeightList]
  | cons a xs ih =>
      have haR : a ∈ R := hmem a (by simp)
      have hxs : ∀ t ∈ xs, t ∈ R := by
        intro t ht
        exact hmem t (by simp [ht])
      have ha := rootWeight_le_nuMax (N := N) haR
      have htail := ih hxs
      calc
        rootWeightList N (a :: xs) =
            rootWeight N a + rootWeightList N xs := by
              simp [rootWeightList]
        _ ≤ nuMax N R + (xs.length : ℝ) * nuMax N R := add_le_add ha htail
        _ = ((a :: xs).length : ℝ) * nuMax N R := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

structure TailPairing (N : ℕ) (post : List ℕ) (fired : Finset ℕ) where
  pair : ℕ → ℕ
  pair_mem : ∀ {t}, t ∈ post.tail → pair t ∈ fired
  pair_injective : Set.InjOn pair (post.tail.toFinset : Set ℕ)
  weight_le : ∀ {t}, t ∈ post.tail → rootWeight N t ≤ rootWeight N (pair t)

theorem TailPairing.tail_weight_le
    {N : ℕ} {post : List ℕ} {fired : Finset ℕ}
    (P : TailPairing N post fired) (hpost : post.Nodup) :
    rootWeightList N post.tail ≤ rootWeightSum N fired := by
  have htail : post.tail.Nodup := hpost.tail
  rw [← rootWeightList_toFinset htail]
  calc
    rootWeightSum N post.tail.toFinset ≤
        ∑ t ∈ post.tail.toFinset, rootWeight N (P.pair t) := by
      apply Finset.sum_le_sum
      intro t ht
      exact P.weight_le (by simpa using ht)
    _ = rootWeightSum N (post.tail.toFinset.image P.pair) := by
      symm
      exact Finset.sum_image P.pair_injective
    _ ≤ rootWeightSum N fired := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
        exact P.pair_mem (by simpa using ht)
      · intro u _ _
        exact rootWeight_nonneg N u

structure DraftingData (N b : ℕ) (R : Finset ℕ) where
  opening : List ℕ
  post : List ℕ
  fired : Finset ℕ
  opening_nodup : opening.Nodup
  post_nodup : post.Nodup
  opening_post_disjoint : List.Disjoint opening post
  opening_mem : ∀ t ∈ opening, t ∈ R
  post_mem : ∀ t ∈ post, t ∈ R
  fired_subset : fired ⊆ R
  opening_length_le : opening.length ≤ b
  pairing : TailPairing N post fired

theorem DraftingData.activation_nodup
    {N b : ℕ} {R : Finset ℕ} (d : DraftingData N b R) :
    (d.opening ++ d.post).Nodup :=
  List.nodup_append.mpr
    ⟨d.opening_nodup, d.post_nodup, by
      intro a ha b hb hab
      subst b
      exact d.opening_post_disjoint ha hb⟩

theorem DraftingData.active_toFinset_eq
    {N b : ℕ} {R : Finset ℕ} (d : DraftingData N b R) :
    (d.opening ++ d.post).toFinset =
      d.opening.toFinset ∪ d.post.toFinset := by
  simp

theorem DraftingData.weight_le
    {N b : ℕ} {R : Finset ℕ} (d : DraftingData N b R) :
    rootWeightList N d.opening + rootWeightList N d.post ≤
      rootWeightSum N d.fired + ((b + 1 : ℕ) : ℝ) * nuMax N R := by
  have hopen0 := rootWeightList_le_length_mul_nuMax
    (N := N) d.opening_mem
  have hlen : (d.opening.length : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast d.opening_length_le
  have hmax0 := nuMax_nonneg N R
  have hopen : rootWeightList N d.opening ≤ (b : ℝ) * nuMax N R :=
    hopen0.trans (mul_le_mul_of_nonneg_right hlen hmax0)
  have hfired0 := rootWeightSum_nonneg N d.fired
  cases hpost : d.post with
  | nil =>
      simp [rootWeightList] at hopen ⊢
      nlinarith
  | cons a post =>
      have haR : a ∈ R := d.post_mem a (by simp [hpost])
      have ha := rootWeight_le_nuMax (N := N) haR
      have htail := d.pairing.tail_weight_le d.post_nodup
      rw [hpost] at htail
      simp only [List.tail_cons] at htail
      change rootWeightList N d.opening +
          (rootWeight N a + rootWeightList N post) ≤
        rootWeightSum N d.fired + ((b + 1 : ℕ) : ℝ) * nuMax N R
      push_cast
      linarith

theorem DraftingData.active_weight_le
    {N b : ℕ} {R : Finset ℕ} (d : DraftingData N b R) :
    rootWeightSum N (d.opening ++ d.post).toFinset ≤
      rootWeightSum N d.fired + ((b + 1 : ℕ) : ℝ) * nuMax N R := by
  rw [rootWeightList_toFinset d.activation_nodup]
  simpa [rootWeightList] using d.weight_le

theorem disjoint_rootWeightSum_le_sub
    {N : ℕ} {R active fired : Finset ℕ}
    (hactive : active ⊆ R) (hfired : fired ⊆ R)
    (hdisjoint : Disjoint active fired) :
    rootWeightSum N fired ≤
      rootWeightSum N R - rootWeightSum N active := by
  have hunion : active ∪ fired ⊆ R := Finset.union_subset hactive hfired
  have hsum : rootWeightSum N (active ∪ fired) ≤ rootWeightSum N R := by
    unfold rootWeightSum
    apply Finset.sum_le_sum_of_subset_of_nonneg hunion
    intro t _ _
    exact rootWeight_nonneg N t
  rw [rootWeightSum, Finset.sum_union hdisjoint] at hsum
  dsimp [rootWeightSum] at hsum ⊢
  linarith

end

end Erdos872R177
end

-- Module: Erdos872R177.RootSweep
section
namespace Erdos872R177

open Finset

noncomputable section

def RootActivated
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) : Prop :=
  ∃ x, (some Actor.prolonger, x) ∈
      scheduledSelectedVertices gh.scheduledActions ∧
    x ∈ rootCone N t

def RootCleared
    {D : Finset Vertex} {b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) : Prop :=
  (some Actor.shortener, t) ∈
    scheduledSelectedVertices gh.scheduledActions

def RootUnprocessed
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) : Prop :=
  ¬RootActivated (N := N) gh t ∧ ¬RootCleared gh t

inductive RootStatus
  | unprocessed
  | active
  | cleared
deriving DecidableEq, Repr

def rootStatus
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) : RootStatus := by
  classical
  exact if RootCleared gh t then .cleared
    else if RootActivated (N := N) gh t then .active else .unprocessed

theorem rootStatus_eq_unprocessed_iff
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) :
    rootStatus (N := N) gh t = .unprocessed ↔
      RootUnprocessed (N := N) gh t := by
  classical
  by_cases hc : RootCleared gh t
  · simp [rootStatus, RootUnprocessed, hc]
  · by_cases ha : RootActivated (N := N) gh t <;>
      simp [rootStatus, RootUnprocessed, hc, ha]

theorem rootStatus_eq_cleared_iff
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) :
    rootStatus (N := N) gh t = .cleared ↔ RootCleared gh t := by
  classical
  by_cases hc : RootCleared gh t
  · simp [rootStatus, hc]
  · by_cases ha : RootActivated (N := N) gh t <;>
      simp [rootStatus, hc, ha]

theorem rootStatus_eq_active_iff
    {D : Finset Vertex} {N b : ℕ}
    {p : Pos} (gh : History D (initialPos b) p) (t : Vertex) :
    rootStatus (N := N) gh t = .active ↔
      RootActivated (N := N) gh t ∧ ¬RootCleared gh t := by
  classical
  by_cases hc : RootCleared gh t
  · simp [rootStatus, hc]
  · by_cases ha : RootActivated (N := N) gh t <;>
      simp [rootStatus, hc, ha]

@[simp] theorem rootActivated_snoc_erase
    {D : Finset Vertex} {N b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp} {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D gp) (t : Vertex) :
    RootActivated (N := N) (.snoc gh (Action.erase U) ha) t ↔
      RootActivated (N := N) gh t := by
  simp [RootActivated, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootActivated_snoc_pass
    {D : Finset Vertex} {N b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp}
    (ha : Action.pass ∈ legalActions D gp) (t : Vertex) :
    RootActivated (N := N) (.snoc gh Action.pass ha) t ↔
      RootActivated (N := N) gh t := by
  simp [RootActivated, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootActivated_snoc_endOpening
    {D : Finset Vertex} {N b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp}
    (ha : Action.endOpening ∈ legalActions D gp) (t : Vertex) :
    RootActivated (N := N) (.snoc gh Action.endOpening ha) t ↔
      RootActivated (N := N) gh t := by
  simp [RootActivated, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootActivated_snoc_select
    {D : Finset Vertex} {N b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp} {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp) :
    RootActivated (N := N) (.snoc gh (Action.select x) ha) t ↔
      RootActivated (N := N) gh t ∨
        (actorAt D gp = some Actor.prolonger ∧ x ∈ rootCone N t) := by
  simp [RootActivated, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]
  aesop

@[simp] theorem rootCleared_snoc_erase
    {D : Finset Vertex} {b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp} {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D gp) (t : Vertex) :
    RootCleared (.snoc gh (Action.erase U) ha) t ↔ RootCleared gh t := by
  simp [RootCleared, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootCleared_snoc_pass
    {D : Finset Vertex} {b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp}
    (ha : Action.pass ∈ legalActions D gp) (t : Vertex) :
    RootCleared (.snoc gh Action.pass ha) t ↔ RootCleared gh t := by
  simp [RootCleared, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootCleared_snoc_endOpening
    {D : Finset Vertex} {b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp}
    (ha : Action.endOpening ∈ legalActions D gp) (t : Vertex) :
    RootCleared (.snoc gh Action.endOpening ha) t ↔ RootCleared gh t := by
  simp [RootCleared, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]

@[simp] theorem rootCleared_snoc_select
    {D : Finset Vertex} {b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp} {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp) :
    RootCleared (.snoc gh (Action.select x) ha) t ↔
      RootCleared gh t ∨
        (actorAt D gp = some Actor.shortener ∧ x = t) := by
  simp [RootCleared, History.scheduledActions,
    scheduledSelectedVertices_append, scheduledSelectedVertices]
  aesop

structure RootLocal
    {D : Finset Vertex} {N b : ℕ} (t : Vertex)
    {gp : Pos} (gh : History D (initialPos b) gp) where
  localEnd : Pos
  localHistory : History (Erdos872.quotientCone D N t)
    (initialPos (b + 1)) localEnd
  erasureBatches : List (List (Finset Vertex))
  pending : List (Finset Vertex)
  mode : LocalMode b
  trace : SweepTrace D N t b gh localHistory erasureBatches pending mode

def RootLocal.effective
    {D : Finset Vertex} {N b : ℕ} {t : Vertex}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) : Finset Vertex :=
  effectiveLocalLive (Erdos872.quotientCone D N t)
    L.localEnd L.pending

def RootLocal.activated
    {D : Finset Vertex} {N b : ℕ} {t : Vertex}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) : Prop := L.mode.tally? ≠ none

def RootLocal.responseDue
    {D : Finset Vertex} {N b : ℕ} {t : Vertex}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) : Prop := L.mode.responseDue

def RootLocal.advanceReady
    {D : Finset Vertex} {N b : ℕ} {t : Vertex}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) : Prop :=
  (∃ c, L.mode = .waitingFirst c) ∨ (∃ c, L.mode = .running c)

lemma unionAll_append_singleton
    (pieces : List (Finset Vertex)) (U : Finset Vertex) :
    unionAll (pieces ++ [U]) = unionAll pieces ∪ U := by
  induction pieces with
  | nil => simp [unionAll]
  | cons V pieces ih => simp [unionAll, ih, Finset.union_assoc]

lemma comparable_comm {x y : Vertex} : Comparable x y ↔ Comparable y x := by
  unfold Comparable
  tauto

theorem LiveCorresponds.after_global_erase
    {D : Finset Vertex} {N t : ℕ} {gp lp : Pos}
    {pending : List (Finset Vertex)} {U : Finset Vertex}
    (hcorr : LiveCorresponds D N t gp lp pending) :
    LiveCorresponds D N t (step D gp (Action.erase U)) lp
      (pending ++ [Erdos872.quotientCone U N t]) := by
  ext q
  have hq := Finset.ext_iff.mp hcorr q
  unfold quotientLive effectiveLocalLive at hq ⊢
  rw [show (step D gp (Action.erase U)).state =
      eraseState D gp.state U by rfl,
    liveLegal_eraseState_eq_sdiff,
    unionAll_append_singleton]
  simp only [Erdos872.quotientCone, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_union] at hq ⊢
  aesop

theorem LiveCorresponds.after_outside_select
    {D : Finset Vertex} {N t r : ℕ} {gp lp : Pos}
    {pending : List (Finset Vertex)}
    (ht : 0 < t) (hout : ¬t ∣ r)
    (hcorr : LiveCorresponds D N t gp lp pending) :
    LiveCorresponds D N t (step D gp (Action.select r)) lp
      (pending ++ [principalUpset (Erdos872.quotientCone D N t)
        (r / Nat.gcd r t)]) := by
  ext q
  have hq := Finset.ext_iff.mp hcorr q
  have hcomp : Comparable (t * q) r ↔ r / Nat.gcd r t ∣ q := by
    rw [comparable_comm]
    exact outside_selection_projection_exact ht hout
  have hglobal :
      q ∈ quotientLive D N t (step D gp (Action.select r)) ↔
        q ∈ quotientLive D N t gp ∧ ¬Comparable (t * q) r := by
    unfold quotientLive Erdos872.quotientCone
    rw [step_select_state]
    simp only [Finset.mem_filter, liveLegal_selectState_iff]
    tauto
  have hlocal :
      q ∈ effectiveLocalLive (Erdos872.quotientCone D N t) lp
          (pending ++ [principalUpset (Erdos872.quotientCone D N t)
            (r / Nat.gcd r t)]) ↔
        q ∈ effectiveLocalLive (Erdos872.quotientCone D N t) lp pending ∧
          ¬r / Nat.gcd r t ∣ q := by
    unfold effectiveLocalLive
    rw [unionAll_append_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_union, principalUpset,
      Finset.mem_filter]
    constructor
    · rintro ⟨hqlive, hqnot⟩
      refine ⟨⟨hqlive, fun hpending => hqnot (Or.inl hpending)⟩, ?_⟩
      intro hdiv
      exact hqnot (Or.inr ⟨(Finset.mem_filter.mp hqlive).1, hdiv⟩)
    · rintro ⟨⟨hqlive, hpending⟩, hdiv⟩
      exact ⟨hqlive, fun hmem => hmem.elim hpending (fun h => hdiv h.2)⟩
  rw [hglobal, hlocal, hq, hcomp]

theorem LiveCorresponds.after_state_preserving
    {D : Finset Vertex} {N t : ℕ} {gp gp' lp : Pos}
    {pending : List (Finset Vertex)}
    (hcorr : LiveCorresponds D N t gp lp pending)
    (hstate : gp'.state = gp.state) :
    LiveCorresponds D N t gp' lp pending := by
  simpa [LiveCorresponds, quotientLive, hstate] using hcorr

lemma effectiveLocalLive_append_subset
    (Q : Finset Vertex) (p : Pos)
    (pending : List (Finset Vertex)) (U : Finset Vertex) :
    effectiveLocalLive Q p (pending ++ [U]) ⊆
      effectiveLocalLive Q p pending := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxlive, hxnot⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨hxlive, ?_⟩
  intro hpending
  exact hxnot (by
    rw [unionAll_append_singleton]
    exact Finset.mem_union_left U hpending)

set_option maxHeartbeats 800000 in
theorem SweepTrace.dead_effective_empty
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hdead : (∃ c, mode = .deadFirst c) ∨
      (∃ c, mode = .deadLater c)) :
    effectiveLocalLive (Erdos872.quotientCone D N t) lp pending = ∅ := by
  induction tr with
  | root => rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | erase prev ha hpreserve ih =>
      have hold := ih hdead
      unfold effectiveLocalLive at hold ⊢
      rw [Finset.sdiff_eq_empty_iff_subset] at hold ⊢
      intro x hx
      rw [unionAll_append_singleton]
      exact Finset.mem_union_left _ (hold hx)
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      have hold := ih hdead
      unfold effectiveLocalLive at hold ⊢
      rw [Finset.sdiff_eq_empty_iff_subset] at hold ⊢
      intro x hx
      rw [unionAll_append_singleton]
      exact Finset.mem_union_left _ (hold hx)
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      change effectiveLocalLive _ _ _ = ∅ at hterminal
      unfold effectiveLocalLive at hterminal ⊢
      rw [Finset.sdiff_eq_empty_iff_subset] at hterminal ⊢
      intro x hx
      rw [unionAll_append_singleton]
      exact Finset.mem_union_left _ (hterminal hx)
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      change effectiveLocalLive _ _ _ = ∅ at hterminal
      unfold effectiveLocalLive at hterminal ⊢
      rw [Finset.sdiff_eq_empty_iff_subset] at hterminal ⊢
      intro x hx
      rw [unionAll_append_singleton]
      exact Finset.mem_union_left _ (hterminal hx)
  | pass prev ha hpreserve ih => exact ih hdead
  | endOpeningDormant prev ha hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | endOpeningActive prev ha hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      rcases hdead with ⟨c, h⟩ | ⟨c, h⟩ <;> contradiction

structure SweepState
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp) where
  fired : Finset Vertex
  fired_subset : fired ⊆ R
  runtime : ∀ t, t ∈ R → t ∉ fired → RootLocal (N := N) t gh
  due : Option Vertex
  due_exact : ∀ t (ht : t ∈ R) (hnot : t ∉ fired),
    (runtime t ht hnot).responseDue ↔ due = some t
  due_valid : ∀ t, due = some t →
    ∃ ht : t ∈ R, ∃ hnot : t ∉ fired,
      (runtime t ht hnot).responseDue
  activated_exact : ∀ t (ht : t ∈ R) (hnot : t ∉ fired),
    (runtime t ht hnot).activated ↔ RootActivated (N := N) gh t
  fired_not_activated : ∀ t ∈ fired, ¬RootActivated (N := N) gh t
  fired_selected : ∀ t ∈ fired, t ∈ gp.state.selected

noncomputable def uniqueWitnessOption {α : Type} (P : α → Prop) : Option α := by
  classical
  exact if h : ∃ x, P x then some (Classical.choose h) else none

theorem uniqueWitnessOption_eq_some_iff
    {α : Type} {P : α → Prop}
    (hunique : ∀ ⦃x y⦄, P x → P y → x = y) (x : α) :
    uniqueWitnessOption P = some x ↔ P x := by
  classical
  unfold uniqueWitnessOption
  split
  · rename_i hex
    constructor
    · intro h
      have heq : Classical.choose hex = x := Option.some.inj h
      rw [← heq]
      exact Classical.choose_spec hex
    · intro hx
      rw [hunique (Classical.choose_spec hex) hx]
  · rename_i hnone
    constructor
    · simp
    · intro hx
      exact False.elim (hnone ⟨x, hx⟩)

def RuntimeDueAt
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (fired : Finset Vertex)
    (runtime : ∀ t, t ∈ R → t ∉ fired → RootLocal (N := N) t gh)
    (t : Vertex) : Prop :=
  ∃ ht : t ∈ R, ∃ hnot : t ∉ fired,
    (runtime t ht hnot).responseDue

noncomputable def SweepState.ofRuntime
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (fired : Finset Vertex) (fired_subset : fired ⊆ R)
    (runtime : ∀ t, t ∈ R → t ∉ fired → RootLocal (N := N) t gh)
    (due_unique : ∀ ⦃s t⦄,
      RuntimeDueAt (G := G) fired runtime s →
      RuntimeDueAt (G := G) fired runtime t → s = t)
    (activated_exact : ∀ t (ht : t ∈ R) (hnot : t ∉ fired),
      (runtime t ht hnot).activated ↔ RootActivated (N := N) gh t)
    (fired_not_activated : ∀ t ∈ fired,
      ¬RootActivated (N := N) gh t)
    (fired_selected : ∀ t ∈ fired, t ∈ gp.state.selected) :
    SweepState G gh where
  fired := fired
  fired_subset := fired_subset
  runtime := runtime
  due := uniqueWitnessOption (RuntimeDueAt (G := G) fired runtime)
  due_exact := by
    intro t ht hnot
    rw [uniqueWitnessOption_eq_some_iff due_unique]
    constructor
    · exact fun hdue => ⟨ht, hnot, hdue⟩
    · rintro ⟨ht', hnot', hdue⟩
      simpa only [Subsingleton.elim ht' ht, Subsingleton.elim hnot' hnot] using hdue
  due_valid := by
    intro t ht
    exact (uniqueWitnessOption_eq_some_iff due_unique t).mp ht
  activated_exact := activated_exact
  fired_not_activated := fired_not_activated
  fired_selected := fired_selected

def SweepState.initial
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N) :
    SweepState G (History.root : History D (initialPos b) (initialPos b)) where
  fired := ∅
  fired_subset := by simp
  runtime := fun t _ht _hnot =>
    { localEnd := initialPos (b + 1)
      localHistory := .root
      erasureBatches := []
      pending := []
      mode := .openingDormant
      trace := .root }
  due := none
  due_exact := by simp [RootLocal.responseDue, LocalMode.responseDue]
  due_valid := by simp
  activated_exact := by
    intro t ht hnot
    simp [RootLocal.activated, LocalMode.tally?, RootActivated,
      History.scheduledActions, scheduledSelectedVertices]
  fired_not_activated := by simp
  fired_selected := by simp

def SweepState.isActive
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (t : Vertex) : Prop :=
  ∃ ht : t ∈ R, ∃ hnot : t ∉ S.fired,
    (S.runtime t ht hnot).activated

def SweepState.isUnprocessed
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (t : Vertex) : Prop :=
  ∃ ht : t ∈ R, ∃ hnot : t ∉ S.fired,
    ¬(S.runtime t ht hnot).activated

theorem SweepState.active_iff_history
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t : Vertex} :
    S.isActive t ↔ t ∈ R ∧ RootActivated (N := N) gh t ∧ t ∉ S.fired := by
  constructor
  · rintro ⟨ht, hnot, hactive⟩
    exact ⟨ht, (S.activated_exact t ht hnot).mp hactive, hnot⟩
  · rintro ⟨ht, hactive, hnot⟩
    exact ⟨ht, hnot, (S.activated_exact t ht hnot).mpr hactive⟩

theorem SweepState.unprocessed_iff_history
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t : Vertex} :
    S.isUnprocessed t ↔
      t ∈ R ∧ ¬RootActivated (N := N) gh t ∧ t ∉ S.fired := by
  constructor
  · rintro ⟨ht, hnot, hinactive⟩
    exact ⟨ht, (S.activated_exact t ht hnot).not.mp hinactive, hnot⟩
  · rintro ⟨ht, hinactive, hnot⟩
    exact ⟨ht, hnot, (S.activated_exact t ht hnot).not.mpr hinactive⟩

theorem SweepState.at_most_one_due
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh)
    {s t : Vertex} {hs : s ∈ R} {ht : t ∈ R}
    {hsnot : s ∉ S.fired} {htnot : t ∉ S.fired}
    (hsdue : (S.runtime s hs hsnot).responseDue)
    (htdue : (S.runtime t ht htnot).responseDue) : s = t := by
  have hsopt := (S.due_exact s hs hsnot).mp hsdue
  have htopt := (S.due_exact t ht htnot).mp htdue
  exact Option.some.inj (hsopt.symm.trans htopt)

theorem SweepState.fired_cone_dead
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t x : Vertex}
    (ht : t ∈ S.fired) (hx : x ∈ rootCone N t) :
    x ∉ liveLegal D gp.state := by
  exact selected_root_cone_not_live (S.fired_selected t ht) hx

theorem SweepTrace.local_state_eq_empty_of_inactive
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hinactive : mode.tally? = none) : lp.state = emptyState := by
  induction tr with
  | root => rfl
  | erase prev ha hpreserve ih => exact ih hinactive
  | outsideSelect prev ha hout hnotDue hpreserve ih => exact ih hinactive
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | pass prev ha hpreserve ih => exact ih hinactive
  | endOpeningDormant prev ha hpreserve ih =>
      exact ih (by simp [LocalMode.tally?])
  | endOpeningActive prev ha hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      simp [LocalMode.tally?] at hinactive

theorem SweepState.dormant_root_live_of_cone_live
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t x : Vertex}
    (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hinactive : ¬(S.runtime t ht hnot).activated)
    (hxLive : x ∈ liveLegal D gp.state) (hxCone : x ∈ rootCone N t) :
    t ∈ liveLegal D gp.state := by
  let L := S.runtime t ht hnot
  let Q := Erdos872.quotientCone D N t
  have htpos : 0 < t := G.roots_pos ht
  have hxData := rootCone_mem_iff.mp hxCone
  have htx : t ∣ x := hxData.2.1
  have hxpos : 0 < x := hxData.1
  have hmul : t * (x / t) = x := Nat.mul_div_cancel' htx
  have hqpos : 1 ≤ x / t := by
    have : 0 < x / t := Nat.div_pos (Nat.le_of_dvd hxpos htx) htpos
    exact this
  have hqle : x / t ≤ N / t := Nat.div_le_div_right hxData.2.2
  have hqGlobal : x / t ∈ quotientLive D N t gp := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, by simpa [hmul] using hxLive⟩
  have hqEffective : x / t ∈ L.effective := by
    rw [RootLocal.effective, ← L.trace.live_corresponds]
    exact hqGlobal
  have hqLocal := (Finset.mem_sdiff.mp hqEffective).1
  have hqPending := (Finset.mem_sdiff.mp hqEffective).2
  have hlocalEmpty : L.localEnd.state = emptyState :=
    L.trace.local_state_eq_empty_of_inactive
      (not_ne_iff.mp hinactive)
  have htBoard := G.downset.1 (G.roots_mem ht)
  have htLe : t ≤ N := (Finset.mem_Icc.mp htBoard).2
  have hOneLe : 1 ≤ N / t := by
    exact (Nat.le_div_iff_mul_le htpos).2 (by simpa using htLe)
  have hOneQ : 1 ∈ Q := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, hOneLe⟩, by
      simpa [Q] using G.roots_mem ht⟩
  have hOneLocal : 1 ∈ liveLegal Q L.localEnd.state := by
    rw [hlocalEmpty]
    simpa [liveLegal, emptyState] using hOneQ
  have hPendingUpset : IsUpset Q (unionAll L.pending) :=
    unionAll_isUpset (L.trace.pending_are_upsets htpos)
  have hOnePending : 1 ∉ unionAll L.pending := by
    intro hOne
    have hqQ : x / t ∈ Q := (Finset.mem_filter.mp hqLocal).1
    exact hqPending (hPendingUpset.2 1 hOne (x / t) hqQ (one_dvd _))
  have hOneEffective : 1 ∈ L.effective :=
    Finset.mem_sdiff.mpr ⟨hOneLocal, hOnePending⟩
  have hOneGlobal : 1 ∈ quotientLive D N t gp := by
    rw [L.trace.live_corresponds]
    exact hOneEffective
  have := (Finset.mem_filter.mp hOneGlobal).2
  simpa using this

theorem SweepState.unprocessed_unavailable_cone_dead
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t : Vertex}
    (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hinactive : ¬(S.runtime t ht hnot).activated)
    (htUnavailable : t ∉ liveLegal D gp.state) :
    ∀ x ∈ rootCone N t, x ∉ liveLegal D gp.state := by
  intro x hxCone hxLive
  exact htUnavailable
    (S.dormant_root_live_of_cone_live ht hnot hinactive hxLive hxCone)

def SweepState.completed
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hterminal : actorAt D gp = none)
    (t : Vertex) (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hactive : (S.runtime t ht hnot).activated) :
    CompletedSweepTrace D N t b :=
  { globalEnd := gp
    globalHistory := gh
    localEnd := (S.runtime t ht hnot).localEnd
    localHistory := (S.runtime t ht hnot).localHistory
    erasureBatches := (S.runtime t ht hnot).erasureBatches
    pending := (S.runtime t ht hnot).pending
    mode := (S.runtime t ht hnot).mode
    exactProjection := (S.runtime t ht hnot).trace
    activated := hactive
    globalComplete := hterminal }

theorem SweepState.active_cone_count_le_V
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh)
    (hterminal : actorAt D gp = none)
    (t : Vertex) (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hactive : (S.runtime t ht hnot).activated) :
    (projectedConeSelections t gh.actions).length ≤ V (b + 1) (N / t) := by
  exact projected_inside_count_le_V G.downset (G.roots_pos ht)
    (S.completed hterminal t ht hnot hactive)

def RootLocal.afterErase
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D gp) :
    RootLocal (N := N) t (.snoc gh _ ha) :=
  { localEnd := L.localEnd
    localHistory := L.localHistory
    erasureBatches := L.erasureBatches
    pending := L.pending ++ [Erdos872.quotientCone U N t]
    mode := L.mode
    trace := SweepTrace.erase (gp := gp) (lp := L.localEnd)
      L.trace ha fun hcorr => hcorr.after_global_erase }

def RootLocal.afterPass
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (ha : Action.pass ∈ legalActions D gp) :
    RootLocal (N := N) t (.snoc gh _ ha) :=
  { localEnd := L.localEnd
    localHistory := L.localHistory
    erasureBatches := L.erasureBatches
    pending := L.pending
    mode := L.mode
    trace := SweepTrace.pass (gp := gp) (lp := L.localEnd) L.trace ha fun hcorr =>
      hcorr.after_state_preserving rfl }

def SweepState.afterErase
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D gp) :
    SweepState G (.snoc gh (Action.erase U) ha) where
  fired := S.fired
  fired_subset := S.fired_subset
  runtime := fun t ht hnot => (S.runtime t ht hnot).afterErase ha
  due := S.due
  due_exact := by
    intro t ht hnot
    simpa [RootLocal.afterErase, RootLocal.responseDue] using
      S.due_exact t ht hnot
  due_valid := by
    intro t hdue
    rcases S.due_valid t hdue with ⟨ht, hnot, hlocal⟩
    exact ⟨ht, hnot, by simpa [RootLocal.afterErase,
      RootLocal.responseDue] using hlocal⟩
  activated_exact := by
    intro t ht hnot
    simpa [RootLocal.afterErase, RootLocal.activated] using
      S.activated_exact t ht hnot
  fired_not_activated := by
    intro t ht
    simpa using S.fired_not_activated t ht
  fired_selected := by
    intro t ht
    simpa [step, eraseState] using S.fired_selected t ht

def SweepState.afterPass
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (ha : Action.pass ∈ legalActions D gp) :
    SweepState G (.snoc gh Action.pass ha) where
  fired := S.fired
  fired_subset := S.fired_subset
  runtime := fun t ht hnot => (S.runtime t ht hnot).afterPass ha
  due := S.due
  due_exact := by
    intro t ht hnot
    simpa [RootLocal.afterPass, RootLocal.responseDue] using
      S.due_exact t ht hnot
  due_valid := by
    intro t hdue
    rcases S.due_valid t hdue with ⟨ht, hnot, hlocal⟩
    exact ⟨ht, hnot, by simpa [RootLocal.afterPass,
      RootLocal.responseDue] using hlocal⟩
  activated_exact := by
    intro t ht hnot
    simpa [RootLocal.afterPass, RootLocal.activated] using
      S.activated_exact t ht hnot
  fired_not_activated := by
    intro t ht
    simpa using S.fired_not_activated t ht
  fired_selected := by
    intro t ht
    simpa [step] using S.fired_selected t ht

private theorem global_phase_shortener
    {D : Finset Vertex} {p : Pos}
    (hactor : actorAt D p = some Actor.shortener) :
    p.phase = Phase.regular Player.shortener := by
  unfold actorAt at hactor
  split at hactor
  · contradiction
  · cases hstage : p.stage with
    | beforeErase => simp [hstage] at hactor
    | actorAction =>
        cases hphase : p.phase with
        | opening r => simp [hstage, hphase] at hactor
        | regular who =>
            cases who with
            | prolonger => simp [hstage, hphase] at hactor
            | shortener => rfl

private theorem endOpening_legal_phase
    {D : Finset Vertex} {p : Pos}
    (ha : Action.endOpening ∈ legalActions D p) :
    ∃ r, p.phase = Phase.opening r := by
  unfold legalActions at ha
  split at ha
  · simp at ha
  · cases hstage : p.stage with
    | beforeErase => simp [hstage, erasureActions] at ha
    | actorAction =>
        cases hphase : p.phase with
        | opening r => exact ⟨r, rfl⟩
        | regular who => cases who <;> simp [hstage, hphase, selectionActions] at ha

private theorem phase_opening_of_select_step_opening
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (hopening : ∃ r, (step D p (Action.select x)).phase = Phase.opening r) :
    ∃ r, p.phase = Phase.opening r := by
  rcases hopening with ⟨r, hr⟩
  cases hphase : p.phase with
  | opening s => exact ⟨s, rfl⟩
  | regular who => cases who <;> simp [step, hphase] at hr

set_option maxHeartbeats 800000 in
theorem SweepTrace.opening_mode_of_global_opening
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hopening : ∃ r, gp.phase = Phase.opening r) :
    mode = .openingDormant ∨ ∃ k, mode = .openingActive k := by
  induction tr with
  | root => exact Or.inl rfl
  | erase prev ha hpreserve ih =>
      apply ih
      simpa [step] using hopening
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      exact ih (phase_opening_of_select_step_opening hopening)
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | pass prev ha hpreserve ih =>
      rcases hopening with ⟨r, hr⟩
      simp [step] at hr
  | endOpeningDormant prev ha hpreserve ih =>
      rcases hopening with ⟨r, hr⟩
      simp [step] at hr
  | endOpeningActive prev ha hpreserve ih =>
      rcases hopening with ⟨r, hr⟩
      simp [step] at hr
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact Or.inr ⟨1, rfl⟩
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      exact Or.inr ⟨_, rfl⟩
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      rcases ih (phase_opening_of_select_step_opening hopening) with h | ⟨k, h⟩ <;>
        contradiction

def RootLocal.afterEndOpening
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (ha : Action.endOpening ∈ legalActions D gp) :
    RootLocal (N := N) t (.snoc gh Action.endOpening ha) := by
  have hopen := L.trace.opening_mode_of_global_opening
    (endOpening_legal_phase ha)
  cases hmode : L.mode with
  | openingDormant =>
      exact
        { localEnd := L.localEnd
          localHistory := L.localHistory
          erasureBatches := L.erasureBatches
          pending := L.pending
          mode := .postDormant
          trace := SweepTrace.endOpeningDormant
            (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace) ha
            (fun hcorr => hcorr.after_state_preserving rfl) }
  | openingActive k =>
      exact
        { localEnd := L.localEnd
          localHistory := L.localHistory
          erasureBatches := L.erasureBatches
          pending := L.pending
          mode := .waitingFirst (.during0 k)
          trace := SweepTrace.endOpeningActive
            (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace) ha
            (fun hcorr => hcorr.after_state_preserving rfl) }
  | postDormant => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | waitingFirst c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | responseDueFirst c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | running c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | responseDueLater c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | deadFirst c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)
  | deadLater c => exact False.elim (by
      rcases hopen with h | ⟨k, h⟩ <;> rw [hmode] at h <;> contradiction)

theorem RootLocal.afterEndOpening_not_responseDue
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (ha : Action.endOpening ∈ legalActions D gp) :
    ¬(L.afterEndOpening ha).responseDue := by
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  have hopen := tr.opening_mode_of_global_opening
    (endOpening_legal_phase ha)
  cases mode with
  | openingDormant =>
      simp [RootLocal.afterEndOpening, RootLocal.responseDue,
        LocalMode.responseDue]
  | openingActive k =>
      simp [RootLocal.afterEndOpening, RootLocal.responseDue,
        LocalMode.responseDue]
  | postDormant =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | waitingFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | responseDueFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | running c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | responseDueLater c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | deadFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | deadLater c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction

theorem RootLocal.afterEndOpening_activated
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (ha : Action.endOpening ∈ legalActions D gp) :
    (L.afterEndOpening ha).activated ↔ L.activated := by
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  have hopen := tr.opening_mode_of_global_opening
    (endOpening_legal_phase ha)
  cases mode with
  | openingDormant =>
      simp [RootLocal.afterEndOpening, RootLocal.activated,
        LocalMode.tally?]
  | openingActive k =>
      simp [RootLocal.afterEndOpening, RootLocal.activated,
        LocalMode.tally?]
  | postDormant =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | waitingFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | responseDueFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | running c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | responseDueLater c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | deadFirst c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction
  | deadLater c =>
      rcases hopen with h | ⟨k, h⟩ <;> contradiction

noncomputable def SweepState.afterEndOpening
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh)
    (ha : Action.endOpening ∈ legalActions D gp) :
    SweepState G (.snoc gh Action.endOpening ha) := by
  classical
  let runtime' := fun t (ht : t ∈ R) (hnot : t ∉ S.fired) =>
    (S.runtime t ht hnot).afterEndOpening ha
  apply SweepState.ofRuntime S.fired S.fired_subset runtime'
  · intro s t hs ht
    rcases hs with ⟨hsR, hsnot, hsdue⟩
    exact False.elim ((S.runtime s hsR hsnot).afterEndOpening_not_responseDue ha hsdue)
  · intro t ht hnot
    rw [rootActivated_snoc_endOpening]
    exact (S.runtime t ht hnot).afterEndOpening_activated ha |>.trans
      (S.activated_exact t ht hnot)
  · intro t ht
    simpa using S.fired_not_activated t ht
  · intro t ht
    simpa [step] using S.fired_selected t ht

def RootLocal.afterOutsideNonShortener
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    RootLocal (N := N) t (.snoc gh _ ha) :=
  { localEnd := L.localEnd
    localHistory := L.localHistory
    erasureBatches := L.erasureBatches
    pending := L.pending ++ [principalUpset
      (Erdos872.quotientCone D N t) (r / Nat.gcd r t)]
    mode := L.mode
    trace := SweepTrace.outsideSelect (gp := gp) (lp := L.localEnd)
      L.trace ha hout
      (fun hs _ => False.elim (hnotS hs))
      (fun hcorr => hcorr.after_outside_select ht hout) }

theorem RootLocal.afterOutsideNonShortener_activated
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    (L.afterOutsideNonShortener ht ha hout hnotS).activated ↔ L.activated := by
  simp [RootLocal.afterOutsideNonShortener, RootLocal.activated]

theorem RootLocal.afterOutsideNonShortener_responseDue
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    (L.afterOutsideNonShortener ht ha hout hnotS).responseDue ↔
      L.responseDue := by
  simp [RootLocal.afterOutsideNonShortener, RootLocal.responseDue]

def RootLocal.afterOutsideShortener
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hactor : actorAt D gp = some Actor.shortener)
    (hterminalDue : L.responseDue → L.effective = ∅) :
    RootLocal (N := N) t (.snoc gh _ ha) := by
  let pending' := L.pending ++ [principalUpset
    (Erdos872.quotientCone D N t) (r / Nat.gcd r t)]
  have hpreserve : LiveCorresponds D N t gp L.localEnd L.pending →
      LiveCorresponds D N t (step D gp (Action.select r)) L.localEnd pending' :=
    fun hcorr => hcorr.after_outside_select ht hout
  let normal (hnotdue : ¬L.mode.responseDue) :
      RootLocal (N := N) t (.snoc gh _ ha) :=
    { localEnd := L.localEnd
      localHistory := L.localHistory
      erasureBatches := L.erasureBatches
      pending := pending'
      mode := L.mode
      trace := SweepTrace.outsideSelect (gp := gp) (lp := L.localEnd)
        L.trace ha hout (fun _ => hnotdue) hpreserve }
  cases hmode : L.mode with
  | responseDueFirst c =>
      exact
        { localEnd := L.localEnd
          localHistory := L.localHistory
          erasureBatches := L.erasureBatches
          pending := pending'
          mode := .deadFirst c
          trace := SweepTrace.outsideSelectTerminalFirst
            (gp := gp) (lp := L.localEnd)
            (hmode ▸ L.trace) ha hout hactor
            (hterminalDue (by
              rw [RootLocal.responseDue, hmode]
              trivial)) hpreserve }
  | responseDueLater c =>
      exact
        { localEnd := L.localEnd
          localHistory := L.localHistory
          erasureBatches := L.erasureBatches
          pending := pending'
          mode := .deadLater c
          trace := SweepTrace.outsideSelectTerminalLater
            (gp := gp) (lp := L.localEnd)
            (hmode ▸ L.trace) ha hout hactor
            (hterminalDue (by
              rw [RootLocal.responseDue, hmode]
              trivial)) hpreserve }
  | openingDormant => exact normal (by simp [hmode, LocalMode.responseDue])
  | openingActive k => exact normal (by simp [hmode, LocalMode.responseDue])
  | postDormant => exact normal (by simp [hmode, LocalMode.responseDue])
  | waitingFirst c => exact normal (by simp [hmode, LocalMode.responseDue])
  | running c => exact normal (by simp [hmode, LocalMode.responseDue])
  | deadFirst c => exact normal (by simp [hmode, LocalMode.responseDue])
  | deadLater c => exact normal (by simp [hmode, LocalMode.responseDue])

theorem RootLocal.afterOutsideShortener_activated
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hactor : actorAt D gp = some Actor.shortener)
    (hterminalDue : L.responseDue → L.effective = ∅) :
    (L.afterOutsideShortener ht ha hout hactor hterminalDue).activated ↔
      L.activated := by
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  cases mode <;>
    simp [RootLocal.afterOutsideShortener, RootLocal.activated,
      RootLocal.responseDue, LocalMode.tally?, LocalMode.responseDue]

theorem RootLocal.afterOutsideShortener_not_responseDue
    {D : Finset Vertex} {N t b r : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (ht : 0 < t) (L : RootLocal (N := N) t gh)
    (ha : Action.select r ∈ legalActions D gp) (hout : ¬t ∣ r)
    (hactor : actorAt D gp = some Actor.shortener)
    (hterminalDue : L.responseDue → L.effective = ∅) :
    ¬(L.afterOutsideShortener ht ha hout hactor hterminalDue).responseDue := by
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  cases mode <;>
    simp [RootLocal.afterOutsideShortener, RootLocal.responseDue,
      LocalMode.responseDue]

private theorem actor_shortener_of_phase_legal_select
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (hphase : p.phase = Phase.regular Player.shortener)
    (ha : Action.select x ∈ legalActions D p) :
    actorAt D p = some Actor.shortener := by
  have hlive : liveLegal D p.state ≠ ∅ := by
    intro hempty
    unfold legalActions at ha
    rw [if_pos hempty] at ha
    simp at ha
  unfold legalActions at ha
  rw [if_neg hlive] at ha
  cases hstage : p.stage with
  | beforeErase => simp [hstage, erasureActions] at ha
  | actorAction => simp [actorAt, hlive, hstage, hphase]

private theorem phase_regular_prolonger_of_actor_nonopening
    {D : Finset Vertex} {p : Pos}
    (hactor : actorAt D p = some Actor.prolonger)
    (hnonopening : ¬∃ r, p.phase = Phase.opening r) :
    p.phase = Phase.regular Player.prolonger := by
  cases hphase : p.phase with
  | opening r => exact False.elim (hnonopening ⟨r, hphase⟩)
  | regular who =>
      cases who with
      | prolonger => rfl
      | shortener =>
          unfold actorAt at hactor
          split at hactor
          · contradiction
          · cases hstage : p.stage <;> simp [hstage, hphase] at hactor

set_option maxHeartbeats 800000 in
theorem SweepTrace.responseDue_global_phase
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hdue : mode.responseDue) :
    gp.phase = Phase.regular Player.shortener := by
  induction tr with
  | root => contradiction
  | erase prev ha hpreserve ih => simpa [step] using ih hdue
  | outsideSelect prev ha hout hnotDue hpreserve ih =>
      have hp := ih hdue
      exact False.elim (hnotDue
        (actor_shortener_of_phase_legal_select hp ha) hdue)
  | outsideSelectTerminalFirst prev ha hout hactor hterminal hpreserve ih =>
      contradiction
  | outsideSelectTerminalLater prev ha hout hactor hterminal hpreserve ih =>
      contradiction
  | pass prev ha hpreserve ih => simp [step]
  | endOpeningDormant prev ha hpreserve ih => contradiction
  | endOpeningActive prev ha hpreserve ih => contradiction
  | insideProlongerOpeningFirst prev ha hactor hphase run hstage hfixed hpreserve ih =>
      contradiction
  | insideProlongerOpeningMore prev ha hactor hphase run hstage hfixed hpreserve ih =>
      contradiction
  | insideProlongerAfterFirst prev ha hactor run hstage hfixed hpreserve ih =>
      contradiction
  | insideProlongerReturnOpening prev ha hactor run hstage hfixed hpreserve ih =>
      have hp := phase_regular_prolonger_of_actor_nonopening hactor (by
        intro hopen
        rcases prev.opening_mode_of_global_opening hopen with h | ⟨k, h⟩ <;>
          contradiction)
      simp [step, hp]
  | insideProlongerReturnLater prev ha hactor run hstage hfixed hpreserve ih =>
      have hp := phase_regular_prolonger_of_actor_nonopening hactor (by
        intro hopen
        rcases prev.opening_mode_of_global_opening hopen with h | ⟨k, h⟩ <;>
          contradiction)
      simp [step, hp]
  | insideProlongerLater prev ha hactor run hstage hfixed hpreserve ih =>
      have hp := phase_regular_prolonger_of_actor_nonopening hactor (by
        intro hopen
        rcases prev.opening_mode_of_global_opening hopen with h | ⟨k, h⟩ <;>
          contradiction)
      simp [step, hp]
  | firstInsideShortenerWaiting prev ha hactor run hstage hfixed hpreserve ih =>
      contradiction
  | firstInsideShortenerDue prev ha hactor run hstage hfixed hpreserve ih =>
      contradiction
  | laterInsideShortenerDirect prev ha hactor run hstage hfixed hpreserve ih =>
      contradiction
  | laterInsideShortenerAdvance prev ha hactor run hstage hfixed hpreserve ih =>
      contradiction

def OpeningTally.waitingReady {b : ℕ} : OpeningTally b → Prop
  | .during0 _ | .later1 => True
  | .during1 _ | .later2 => False

theorem SweepTrace.waitingFirst_ready
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode c}
    (tr : SweepTrace D N t b gh lh batches pending mode)
    (hmode : mode = .waitingFirst c) : c.waitingReady := by
  induction tr <;> simp_all [OpeningTally.waitingReady]
  all_goals cases hmode <;> trivial

theorem RootLocal.canAcceptProlonger_of_inside
    {D : Finset Vertex} {N t b m : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hD : IsDownset N D) (ht : 0 < t)
    (L : RootLocal (N := N) t gh)
    (ha : Action.select (t * m) ∈ legalActions D gp)
    (hactor : actorAt D gp = some Actor.prolonger) :
    LocalCanAcceptProlonger L.mode := by
  have heff := L.trace.inside_mem_effective hD ht ha
  cases hmode : L.mode with
  | openingDormant | openingActive _ | postDormant | running _ => trivial
  | waitingFirst c =>
      have hready := L.trace.waitingFirst_ready hmode
      cases c <;> simp_all [OpeningTally.waitingReady, LocalCanAcceptProlonger]
  | responseDueFirst c =>
      have hp := L.trace.responseDue_global_phase (by
        simp [hmode, LocalMode.responseDue])
      have hnot := phase_regular_prolonger_of_actor_nonopening hactor (by
        intro hopen
        rcases hopen with ⟨r, hr⟩
        simp [hp] at hr)
      simp [hp] at hnot
  | responseDueLater c =>
      have hp := L.trace.responseDue_global_phase (by
        simp [hmode, LocalMode.responseDue])
      have hnot := phase_regular_prolonger_of_actor_nonopening hactor (by
        intro hopen
        rcases hopen with ⟨r, hr⟩
        simp [hp] at hr)
      simp [hp] at hnot
  | deadFirst c =>
      have hempty := L.trace.dead_effective_empty (Or.inl ⟨c, hmode⟩)
      exact False.elim (by
        rw [hempty] at heff
        simp at heff)
  | deadLater c =>
      have hempty := L.trace.dead_effective_empty (Or.inr ⟨c, hmode⟩)
      exact False.elim (by
        rw [hempty] at heff
        simp at heff)

def RootLocal.afterInsideProlonger
    {D : Finset Vertex} {N t b m : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hD : IsDownset N D) (ht : 0 < t) (hb : 1 ≤ b)
    (L : RootLocal (N := N) t gh)
    (ha : Action.select (t * m) ∈ legalActions D gp)
    (hactor : actorAt D gp = some Actor.prolonger)
    (hready : LocalCanAcceptProlonger L.mode) :
    RootLocal (N := N) t (.snoc gh _ ha) := by
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  change LocalCanAcceptProlonger mode at hready
  let cert := tr.buildInsideProlongerRun hD ht hb ha hready
  cases mode with
  | openingDormant =>
      cases hphase : gp.phase with
      | opening r =>
          cases r with
          | zero => exact False.elim (select_not_legal_at_opening_zero hphase ha)
          | succ r =>
              exact
                { localEnd := cert.localEnd
                  localHistory := cert.run.appendHistory lh
                  erasureBatches := batches ++ [pending]
                  pending := []
                  mode := .openingActive 1
                  trace := SweepTrace.insideProlongerOpeningFirst
                    (gp := gp) (lp := lp) tr
                    ha hactor hphase cert.run cert.endStage
                    cert.preservesFixed cert.preservesLive }
      | regular who =>
          exact False.elim (by
            rcases tr.operationalBudget with ⟨r, hr, _⟩
            simp [hphase] at hr)
  | openingActive k =>
      cases hphase : gp.phase with
      | opening r =>
          cases r with
          | zero => exact False.elim (select_not_legal_at_opening_zero hphase ha)
          | succ r =>
              exact
                { localEnd := cert.localEnd
                  localHistory := cert.run.appendHistory lh
                  erasureBatches := batches ++ [pending]
                  pending := []
                  mode := .openingActive (k + 1)
                  trace := SweepTrace.insideProlongerOpeningMore
                    (gp := gp) (lp := lp) tr
                    ha hactor hphase cert.run cert.endStage
                    cert.preservesFixed cert.preservesLive }
      | regular who =>
          exact False.elim (by
            rcases tr.operationalBudget with ⟨r, hr, _⟩
            simp [hphase] at hr)
  | postDormant =>
      exact
        { localEnd := cert.localEnd
          localHistory := cert.run.appendHistory lh
          erasureBatches := batches ++ [pending]
          pending := []
          mode := .waitingFirst .later1
          trace := SweepTrace.insideProlongerAfterFirst
            (gp := gp) (lp := lp) tr
            ha hactor cert.run cert.endStage
            cert.preservesFixed cert.preservesLive }
  | waitingFirst c =>
      cases c with
      | during0 k =>
          exact
            { localEnd := cert.localEnd
              localHistory := cert.run.appendHistory lh
              erasureBatches := batches ++ [pending]
              pending := []
              mode := .responseDueFirst (.during1 k)
              trace := SweepTrace.insideProlongerReturnOpening
                (gp := gp) (lp := lp) tr
                ha hactor cert.run cert.endStage
                cert.preservesFixed cert.preservesLive }
      | later1 =>
          exact
            { localEnd := cert.localEnd
              localHistory := cert.run.appendHistory lh
              erasureBatches := batches ++ [pending]
              pending := []
              mode := .responseDueFirst .later2
              trace := SweepTrace.insideProlongerReturnLater
                (gp := gp) (lp := lp) tr
                ha hactor cert.run cert.endStage
                cert.preservesFixed cert.preservesLive }
      | during1 k => contradiction
      | later2 => contradiction
  | running c =>
      exact
        { localEnd := cert.localEnd
          localHistory := cert.run.appendHistory lh
          erasureBatches := batches ++ [pending]
          pending := []
          mode := .responseDueLater c
          trace := SweepTrace.insideProlongerLater
            (gp := gp) (lp := lp) tr
            ha hactor cert.run cert.endStage
            cert.preservesFixed cert.preservesLive }
  | responseDueFirst c => contradiction
  | responseDueLater c => contradiction
  | deadFirst c => contradiction
  | deadLater c => contradiction

theorem RootLocal.afterInsideProlonger_activated
    {D : Finset Vertex} {N t b m : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hD : IsDownset N D) (ht : 0 < t) (hb : 1 ≤ b)
    (L : RootLocal (N := N) t gh)
    (ha : Action.select (t * m) ∈ legalActions D gp)
    (hactor : actorAt D gp = some Actor.prolonger)
    (hready : LocalCanAcceptProlonger L.mode) :
    (L.afterInsideProlonger hD ht hb ha hactor hready).activated := by
  rcases gp with ⟨phase, stage, state⟩
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  cases mode with
  | openingDormant =>
      cases phase with
      | opening r =>
          cases r with
          | zero => exact False.elim (select_not_legal_at_opening_zero rfl ha)
          | succ r =>
              simp [RootLocal.afterInsideProlonger, RootLocal.activated,
                LocalMode.tally?]
      | regular who =>
          exact False.elim (by
            rcases tr.operationalBudget with ⟨r, hr, _⟩
            simp at hr)
  | openingActive k =>
      cases phase with
      | opening r =>
          cases r with
          | zero => exact False.elim (select_not_legal_at_opening_zero rfl ha)
          | succ r =>
              simp [RootLocal.afterInsideProlonger, RootLocal.activated,
                LocalMode.tally?]
      | regular who =>
          exact False.elim (by
            rcases tr.operationalBudget with ⟨r, hr, _⟩
            simp at hr)
  | postDormant =>
      simp [RootLocal.afterInsideProlonger, RootLocal.activated,
        LocalMode.tally?]
  | waitingFirst c =>
      cases c with
      | during0 k =>
          simp [RootLocal.afterInsideProlonger, RootLocal.activated,
            LocalMode.tally?, LocalCanAcceptProlonger]
      | later1 =>
          simp [RootLocal.afterInsideProlonger, RootLocal.activated,
            LocalMode.tally?, LocalCanAcceptProlonger]
      | during1 k => contradiction
      | later2 => contradiction
  | running c =>
      simp [RootLocal.afterInsideProlonger, RootLocal.activated,
        LocalMode.tally?]
  | responseDueFirst c => contradiction
  | responseDueLater c => contradiction
  | deadFirst c => contradiction
  | deadLater c => contradiction

theorem RootLocal.afterInsideProlonger_not_responseDue_of_inactive
    {D : Finset Vertex} {N t b m : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hD : IsDownset N D) (ht : 0 < t) (hb : 1 ≤ b)
    (L : RootLocal (N := N) t gh)
    (ha : Action.select (t * m) ∈ legalActions D gp)
    (hactor : actorAt D gp = some Actor.prolonger)
    (hready : LocalCanAcceptProlonger L.mode)
    (hinactive : ¬L.activated) :
    ¬(L.afterInsideProlonger hD ht hb ha hactor hready).responseDue := by
  rcases gp with ⟨phase, stage, state⟩
  rcases L with ⟨lp, lh, batches, pending, mode, tr⟩
  cases mode with
  | openingDormant =>
      cases phase with
      | opening r =>
          cases r with
          | zero => exact False.elim (select_not_legal_at_opening_zero rfl ha)
          | succ r =>
              simp [RootLocal.afterInsideProlonger, RootLocal.responseDue,
                LocalMode.responseDue]
      | regular who =>
          exact False.elim (by
            rcases tr.operationalBudget with ⟨r, hr, _⟩
            simp at hr)
  | postDormant =>
      simp [RootLocal.afterInsideProlonger, RootLocal.responseDue,
        LocalMode.responseDue]
  | openingActive k =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | waitingFirst c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | responseDueFirst c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | running c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | responseDueLater c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | deadFirst c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))
  | deadLater c =>
      exact False.elim (hinactive (by
        simp [RootLocal.activated, LocalMode.tally?]))

set_option maxHeartbeats 800000 in
structure FirstShortenerRun
    (D : Finset Vertex) (N t b : ℕ)
    {gp lp : Pos} (gh : History D (initialPos b) gp)
    (lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp)
    (pending : List (Finset Vertex)) where
  m : Vertex
  localEnd : Pos
  run : LegalRun (Erdos872.quotientCone D N t) lp
    [Action.erase (unionAll pending), Action.endOpening,
      Action.erase ∅, Action.select m] localEnd
  globalLegal : Action.select (t * m) ∈ legalActions D gp
  endStage : localEnd.stage = Stage.beforeErase
  preservesFixed : FollowsShortenerStrategy optimalShortener lh →
    FollowsShortenerStrategy optimalShortener (run.appendHistory lh)
  preservesLive : LiveCorresponds D N t gp lp pending →
    LiveCorresponds D N t (step D gp (Action.select (t * m))) localEnd []

set_option maxHeartbeats 800000 in
noncomputable def SweepTrace.buildFirstShortenerRun
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode r}
    (ht : 0 < t) (tr : SweepTrace D N t b gh lh batches pending mode)
    (hglobalActor : actorAt D gp = some Actor.shortener)
    (hlocalPhase : lp.phase = Phase.opening r)
    {seed : Vertex}
    (hseed : seed ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    FirstShortenerRun D N t b gh lh pending := by
  let Q := Erdos872.quotientCone D N t
  let U := unionAll pending
  have hErase : Action.erase U ∈ legalActions Q lp :=
    tr.flush_legal_of_mem ht hseed
  let p₁ := step Q lp (Action.erase U)
  have hseed₁ : seed ∈ liveLegal Q p₁.state := tr.mem_live_after_flush hseed
  have hEnd : Action.endOpening ∈ legalActions Q p₁ := by
    simpa [p₁, U] using tr.first_endOpening_legal_of_mem hlocalPhase hseed
  let p₂ := step Q p₁ Action.endOpening
  have hseed₂ : seed ∈ liveLegal Q p₂.state := by
    simpa [p₂, step] using hseed₁
  have hEraseEmpty : Action.erase ∅ ∈ legalActions Q p₂ := by
    apply erase_mem_legalActions_of_stage rfl
    · exact Finset.nonempty_iff_ne_empty.mp ⟨seed, hseed₂⟩
    · simp [IsUpset]
  let p₃ := step Q p₂ (Action.erase ∅)
  have hseed₃ : seed ∈ liveLegal Q p₃.state := by
    simpa [p₃, step, eraseState] using hseed₂
  let h₁ : History Q (initialPos (b + 1)) p₁ := .snoc lh _ hErase
  let h₂ : History Q (initialPos (b + 1)) p₂ := .snoc h₁ _ hEnd
  let h₃ : History Q (initialPos (b + 1)) p₃ := .snoc h₂ _ hEraseEmpty
  have hs : actorAt Q p₃ = some Actor.shortener := by
    unfold actorAt
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp ⟨seed, hseed₃⟩)]
    simp [p₃, p₂, p₁, step, hlocalPhase]
  let chosen := optimalShortener h₃ hs
  let m := Classical.choose (legal_action_at_shortener_is_select hs chosen.2)
  have hm : chosen.1 = Action.select m :=
    Classical.choose_spec (legal_action_at_shortener_is_select hs chosen.2)
  have hSelect : Action.select m ∈ legalActions Q p₃ := by
    rw [← hm]
    exact chosen.2
  let p₄ := step Q p₃ (Action.select m)
  let run : LegalRun Q lp
      [Action.erase U, Action.endOpening, Action.erase ∅, Action.select m] p₄ :=
    .cons hErase (.cons hEnd (.cons hEraseEmpty (.cons hSelect (.nil p₄))))
  have hmEffective : m ∈ effectiveLocalLive Q lp pending := by
    rw [effectiveLocalLive, ← liveLegal_eraseState_eq_sdiff]
    simpa [p₃, p₂, p₁, step, eraseState] using
      select_mem_liveLegal_of_legal hSelect
  have hGlobalLegal := tr.global_shortener_select_legal hglobalActor hmEffective
  refine ⟨m, p₄, run, hGlobalLegal, ?_, ?_, ?_⟩
  · simp [p₄, p₃, p₂, p₁, step, hlocalPhase]
  · intro hf
    have hf₁ := hf.snoc_nonshortener hErase
      (erase_legal_actor_ne_shortener hErase)
    have hEndNotS : actorAt Q p₁ ≠ some Actor.shortener := by
      intro hshort
      rcases legal_action_at_shortener_is_select hshort hEnd with ⟨z, hz⟩
      contradiction
    have hf₂ := hf₁.snoc_nonshortener hEnd hEndNotS
    have hf₃ := hf₂.snoc_nonshortener hEraseEmpty
      (erase_legal_actor_ne_shortener hEraseEmpty)
    exact ⟨hf₃, fun hs' => by
      rw [show hs' = hs from Subsingleton.elim _ _]
      exact hm.symm⟩
  · intro hcorr
    have hbase := hcorr.after_inside_select ht (m := m)
    unfold LiveCorresponds quotientLive effectiveLocalLive at hbase ⊢
    rw [step_select_state D gp (t * m),
      step_select_state Q (step Q lp (Action.erase (unionAll pending))) m] at hbase
    change Erdos872.quotientCone
      (liveLegal D (step D gp (Action.select (t * m))).state) N t =
        liveLegal Q p₄.state
    rw [step_select_state D gp (t * m), show p₄.state = selectState p₃.state m by
      exact step_select_state Q p₃ m]
    simpa [p₃, p₂, p₁, step, eraseState, Q, U, unionAll] using hbase

set_option maxHeartbeats 800000 in
structure AdvanceShortenerRun
    (D : Finset Vertex) (N t b : ℕ)
    {gp lp : Pos} (gh : History D (initialPos b) gp)
    (lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp)
    (pending : List (Finset Vertex)) where
  m : Vertex
  localEnd : Pos
  run : LegalRun (Erdos872.quotientCone D N t) lp
    [Action.erase (unionAll pending), Action.pass,
      Action.erase ∅, Action.select m] localEnd
  globalLegal : Action.select (t * m) ∈ legalActions D gp
  endStage : localEnd.stage = Stage.beforeErase
  preservesFixed : FollowsShortenerStrategy optimalShortener lh →
    FollowsShortenerStrategy optimalShortener (run.appendHistory lh)
  preservesLive : LiveCorresponds D N t gp lp pending →
    LiveCorresponds D N t (step D gp (Action.select (t * m))) localEnd []

set_option maxHeartbeats 800000 in
noncomputable def SweepTrace.buildAdvanceShortenerRun
    {D : Finset Vertex} {N t b : ℕ}
    {gp lp : Pos} {gh : History D (initialPos b) gp}
    {lh : History (Erdos872.quotientCone D N t)
      (initialPos (b + 1)) lp}
    {batches pending mode}
    (ht : 0 < t) (tr : SweepTrace D N t b gh lh batches pending mode)
    (hglobalActor : actorAt D gp = some Actor.shortener)
    (hlocalPhase : lp.phase = Phase.regular Player.prolonger)
    {seed : Vertex}
    (hseed : seed ∈ effectiveLocalLive
      (Erdos872.quotientCone D N t) lp pending) :
    AdvanceShortenerRun D N t b gh lh pending := by
  let Q := Erdos872.quotientCone D N t
  let U := unionAll pending
  have hErase : Action.erase U ∈ legalActions Q lp :=
    tr.flush_legal_of_mem ht hseed
  let p₁ := step Q lp (Action.erase U)
  have hseed₁ : seed ∈ liveLegal Q p₁.state := tr.mem_live_after_flush hseed
  have hPass : Action.pass ∈ legalActions Q p₁ := by
    simpa [p₁, U] using tr.advance_pass_legal_of_mem hlocalPhase hseed
  let p₂ := step Q p₁ Action.pass
  have hseed₂ : seed ∈ liveLegal Q p₂.state := by
    simpa [p₂, step] using hseed₁
  have hEraseEmpty : Action.erase ∅ ∈ legalActions Q p₂ := by
    apply erase_mem_legalActions_of_stage rfl
    · exact Finset.nonempty_iff_ne_empty.mp ⟨seed, hseed₂⟩
    · simp [IsUpset]
  let p₃ := step Q p₂ (Action.erase ∅)
  have hseed₃ : seed ∈ liveLegal Q p₃.state := by
    simpa [p₃, step, eraseState] using hseed₂
  let h₁ : History Q (initialPos (b + 1)) p₁ := .snoc lh _ hErase
  let h₂ : History Q (initialPos (b + 1)) p₂ := .snoc h₁ _ hPass
  let h₃ : History Q (initialPos (b + 1)) p₃ := .snoc h₂ _ hEraseEmpty
  have hs : actorAt Q p₃ = some Actor.shortener := by
    unfold actorAt
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp ⟨seed, hseed₃⟩)]
    simp [p₃, p₂, p₁, step, hlocalPhase]
  let chosen := optimalShortener h₃ hs
  let m := Classical.choose (legal_action_at_shortener_is_select hs chosen.2)
  have hm : chosen.1 = Action.select m :=
    Classical.choose_spec (legal_action_at_shortener_is_select hs chosen.2)
  have hSelect : Action.select m ∈ legalActions Q p₃ := by
    rw [← hm]
    exact chosen.2
  let p₄ := step Q p₃ (Action.select m)
  let run : LegalRun Q lp
      [Action.erase U, Action.pass, Action.erase ∅, Action.select m] p₄ :=
    .cons hErase (.cons hPass (.cons hEraseEmpty (.cons hSelect (.nil p₄))))
  have hmEffective : m ∈ effectiveLocalLive Q lp pending := by
    rw [effectiveLocalLive, ← liveLegal_eraseState_eq_sdiff]
    simpa [p₃, p₂, p₁, step, eraseState] using
      select_mem_liveLegal_of_legal hSelect
  have hGlobalLegal := tr.global_shortener_select_legal hglobalActor hmEffective
  refine ⟨m, p₄, run, hGlobalLegal, ?_, ?_, ?_⟩
  · simp [p₄, p₃, p₂, p₁, step, hlocalPhase]
  · intro hf
    have hf₁ := hf.snoc_nonshortener hErase
      (erase_legal_actor_ne_shortener hErase)
    have hPassNotS : actorAt Q p₁ ≠ some Actor.shortener := by
      intro hshort
      rcases legal_action_at_shortener_is_select hshort hPass with ⟨z, hz⟩
      contradiction
    have hf₂ := hf₁.snoc_nonshortener hPass hPassNotS
    have hf₃ := hf₂.snoc_nonshortener hEraseEmpty
      (erase_legal_actor_ne_shortener hEraseEmpty)
    exact ⟨hf₃, fun hs' => by
      rw [show hs' = hs from Subsingleton.elim _ _]
      exact hm.symm⟩
  · intro hcorr
    have hbase := hcorr.after_inside_select ht (m := m)
    unfold LiveCorresponds quotientLive effectiveLocalLive at hbase ⊢
    rw [step_select_state D gp (t * m),
      step_select_state Q (step Q lp (Action.erase (unionAll pending))) m] at hbase
    change Erdos872.quotientCone
      (liveLegal D (step D gp (Action.select (t * m))).state) N t =
        liveLegal Q p₄.state
    rw [step_select_state D gp (t * m), show p₄.state = selectState p₃.state m by
      exact step_select_state Q p₃ m]
    simpa [p₃, p₂, p₁, step, eraseState, Q, U, unionAll] using hbase

def RootLocal.afterFirstDue
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .responseDueFirst c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : FirstShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocal (N := N) t (.snoc gh _ cert.globalLegal) :=
  { localEnd := cert.localEnd
    localHistory := cert.run.appendHistory L.localHistory
    erasureBatches := L.erasureBatches ++ [L.pending, []]
    pending := []
    mode := .running c
    trace := SweepTrace.firstInsideShortenerDue
      (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace)
      cert.globalLegal hactor
      cert.run cert.endStage cert.preservesFixed cert.preservesLive }

def RootLocal.afterFirstWaiting
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .waitingFirst c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : FirstShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocal (N := N) t (.snoc gh _ cert.globalLegal) :=
  { localEnd := cert.localEnd
    localHistory := cert.run.appendHistory L.localHistory
    erasureBatches := L.erasureBatches ++ [L.pending, []]
    pending := []
    mode := .running c
    trace := SweepTrace.firstInsideShortenerWaiting
      (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace)
      cert.globalLegal hactor
      cert.run cert.endStage cert.preservesFixed cert.preservesLive }

def RootLocal.afterLaterDirect
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .responseDueLater c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : DirectShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocal (N := N) t (.snoc gh _ cert.globalLegal) :=
  { localEnd := cert.localEnd
    localHistory := cert.run.appendHistory L.localHistory
    erasureBatches := L.erasureBatches ++ [L.pending]
    pending := []
    mode := .running c
    trace := SweepTrace.laterInsideShortenerDirect
      (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace)
      cert.globalLegal hactor
      cert.run cert.endStage cert.preservesFixed cert.preservesLive }

def RootLocal.afterLaterAdvance
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .running c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : AdvanceShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocal (N := N) t (.snoc gh _ cert.globalLegal) :=
  { localEnd := cert.localEnd
    localHistory := cert.run.appendHistory L.localHistory
    erasureBatches := L.erasureBatches ++ [L.pending, []]
    pending := []
    mode := .running c
    trace := SweepTrace.laterInsideShortenerAdvance
      (gp := gp) (lp := L.localEnd) (hmode ▸ L.trace)
      cert.globalLegal hactor
      cert.run cert.endStage cert.preservesFixed cert.preservesLive }

structure RootLocalShortenerSuccessor
    {D : Finset Vertex} {N t b x : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (ha : Action.select x ∈ legalActions D gp) where
  next : RootLocal (N := N) t (.snoc gh (Action.select x) ha)
  activated_iff : next.activated ↔ L.activated
  not_responseDue : ¬next.responseDue

def RootLocalShortenerSuccessor.ofFirstDue
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .responseDueFirst c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : FirstShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocalShortenerSuccessor L cert.globalLegal where
  next := L.afterFirstDue hmode hactor cert
  activated_iff := by
    simp [RootLocal.afterFirstDue, RootLocal.activated, hmode,
      LocalMode.tally?]
  not_responseDue := by
    simp [RootLocal.afterFirstDue, RootLocal.responseDue,
      LocalMode.responseDue]

def RootLocalShortenerSuccessor.ofFirstWaiting
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .waitingFirst c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : FirstShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocalShortenerSuccessor L cert.globalLegal where
  next := L.afterFirstWaiting hmode hactor cert
  activated_iff := by
    simp [RootLocal.afterFirstWaiting, RootLocal.activated, hmode,
      LocalMode.tally?]
  not_responseDue := by
    simp [RootLocal.afterFirstWaiting, RootLocal.responseDue,
      LocalMode.responseDue]

def RootLocalShortenerSuccessor.ofLaterDirect
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .responseDueLater c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : DirectShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocalShortenerSuccessor L cert.globalLegal where
  next := L.afterLaterDirect hmode hactor cert
  activated_iff := by
    simp [RootLocal.afterLaterDirect, RootLocal.activated, hmode,
      LocalMode.tally?]
  not_responseDue := by
    simp [RootLocal.afterLaterDirect, RootLocal.responseDue,
      LocalMode.responseDue]

def RootLocalShortenerSuccessor.ofLaterAdvance
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh) {c : OpeningTally b}
    (hmode : L.mode = .running c)
    (hactor : actorAt D gp = some Actor.shortener)
    (cert : AdvanceShortenerRun D N t b gh L.localHistory L.pending) :
    RootLocalShortenerSuccessor L cert.globalLegal where
  next := L.afterLaterAdvance hmode hactor cert
  activated_iff := by
    simp [RootLocal.afterLaterAdvance, RootLocal.activated, hmode,
      LocalMode.tally?]
  not_responseDue := by
    simp [RootLocal.afterLaterAdvance, RootLocal.responseDue,
      LocalMode.responseDue]

structure DueMoveWitness
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) where
  t : Vertex
  ht : t ∈ R
  hnot : t ∉ S.fired
  due : (S.runtime t ht hnot).responseDue
  nonempty : (S.runtime t ht hnot).effective.Nonempty

def DueMoveAvailable
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) : Prop := Nonempty (DueMoveWitness S)

noncomputable def rootSweepCandidates
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) : Finset Vertex := by
  classical
  exact R.filter fun t => S.isUnprocessed t ∧ t ∈ liveLegal D gp.state

def RootSweepAvailable
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) : Prop := (rootSweepCandidates S).Nonempty

def rootSweepRoot?
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) : Option Vertex :=
  nextRoot? (rootSweepCandidates S)

theorem rootSweepRoot?_weight_ge
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t s : Vertex}
    (hnext : rootSweepRoot? S = some t)
    (hs : s ∈ rootSweepCandidates S) :
    rootWeight N s ≤ rootWeight N t := by
  classical
  apply nextRoot?_weight_ge (N := N) (R := rootSweepCandidates S)
    (Nat.cast_nonneg N)
  · intro r hr
    have hr' := hr
    rw [rootSweepCandidates, Finset.mem_filter] at hr'
    exact G.roots_pos hr'.1
  · exact hnext
  · exact hs

structure AdvanceMoveWitness
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) where
  t : Vertex
  ht : t ∈ R
  hnot : t ∉ S.fired
  nonempty : (S.runtime t ht hnot).effective.Nonempty
  mode : (∃ c, (S.runtime t ht hnot).mode = .waitingFirst c) ∨
    (∃ c, (S.runtime t ht hnot).mode = .running c)

def AdvanceMoveAvailable
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) : Prop := Nonempty (AdvanceMoveWitness S)

inductive SweepMove
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp)
    (S : SweepState G gh) where
  | inside (t x : Vertex) (ht : t ∈ R) (hnot : t ∉ S.fired)
      (active : RootActivated (N := N) gh t)
      (hx : x ∈ rootCone N t)
      (legal : Action.select x ∈ legalActions D gp)
      (update : RootLocalShortenerSuccessor
        (S.runtime t ht hnot) legal)
      (terminalOther : ∀ s (hs : s ∈ R) (hsnot : s ∉ S.fired),
        s ≠ t → (S.runtime s hs hsnot).responseDue →
          (S.runtime s hs hsnot).effective = ∅) : SweepMove G gh S
  | fire (t : Vertex) (ht : t ∈ R)
      (hunprocessed : S.isUnprocessed t)
      (legal : Action.select t ∈ legalActions D gp)
      (terminalAll : ∀ s (hs : s ∈ R) (hsnot : s ∉ S.fired),
        (S.runtime s hs hsnot).responseDue →
          (S.runtime s hs hsnot).effective = ∅)
      (dominates : ∀ s ∈ rootSweepCandidates S,
        rootWeight N s ≤ rootWeight N t) : SweepMove G gh S
  | exceptional (x : Vertex) (hx : x ∈ G.exceptional)
      (hout : ∀ t ∈ R, x ∉ rootCone N t)
      (legal : Action.select x ∈ legalActions D gp)
      (terminalAll : ∀ s (hs : s ∈ R) (hsnot : s ∉ S.fired),
        (S.runtime s hs hsnot).responseDue →
          (S.runtime s hs hsnot).effective = ∅) : SweepMove G gh S

def SweepMove.action
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} : SweepMove G gh S → Action
  | .inside _ x _ _ _ _ _ _ _ => .select x
  | .fire t _ _ _ _ _ => .select t
  | .exceptional x _ _ _ _ => .select x

theorem SweepMove.legal
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh}
    (m : SweepMove G gh S) : m.action ∈ legalActions D gp := by
  cases m with
  | inside t x ht hnot active hx ha update terminalOther => exact ha
  | fire t ht hunprocessed ha terminalAll dominates => exact ha
  | exceptional x hx hout ha terminalAll => exact ha

private theorem cone_mem_of_legal_multiple
    {D R : Finset Vertex} {N t m : ℕ} {p : Pos}
    (G : SweepGeometry D R N) (ht : t ∈ R)
    (ha : Action.select (t * m) ∈ legalActions D p) :
    t * m ∈ rootCone N t := by
  have hlive := select_mem_liveLegal_of_legal ha
  have hD : t * m ∈ D := (Finset.mem_filter.mp hlive).1
  have hboard := G.downset.1 hD
  exact rootCone_mem_iff.mpr
    ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hboard).1,
      dvd_mul_right t m, (Finset.mem_Icc.mp hboard).2⟩

private theorem rootCone_mem_of_dvd_legal
    {D R : Finset Vertex} {N s x : ℕ} {p : Pos}
    (G : SweepGeometry D R N)
    (ha : Action.select x ∈ legalActions D p) (hsx : s ∣ x) :
    x ∈ rootCone N s := by
  have hlive := select_mem_liveLegal_of_legal ha
  have hxD : x ∈ D := (Finset.mem_filter.mp hlive).1
  have hxBoard := G.downset.1 hxD
  exact rootCone_mem_iff.mpr
    ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hxBoard).1,
      hsx, (Finset.mem_Icc.mp hxBoard).2⟩

private theorem not_dvd_of_other_cone
    {D R : Finset Vertex} {N s t x : ℕ} {p : Pos}
    (G : SweepGeometry D R N) (hs : s ∈ R) (ht : t ∈ R)
    (hne : s ≠ t) (hx : x ∈ rootCone N t)
    (ha : Action.select x ∈ legalActions D p) : ¬s ∣ x := by
  intro hsx
  exact hne (G.root_eq_of_mem_cones hs ht
    (rootCone_mem_of_dvd_legal G ha hsx) hx)

private theorem not_dvd_of_outside_cones
    {D R : Finset Vertex} {N s x : ℕ} {p : Pos}
    (G : SweepGeometry D R N) (hs : s ∈ R)
    (hout : x ∉ rootCone N s)
    (ha : Action.select x ∈ legalActions D p) : ¬s ∣ x := by
  intro hsx
  exact hout (rootCone_mem_of_dvd_legal G ha hsx)

private theorem terminal_due_of_no_available
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hno : ¬DueMoveAvailable S)
    (t : Vertex) (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hdue : (S.runtime t ht hnot).responseDue) :
    (S.runtime t ht hnot).effective = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hne
  exact hno ⟨⟨t, ht, hnot, hdue, hne⟩⟩

private theorem terminal_other_of_due
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh)
    (t : Vertex) (ht : t ∈ R) (htnot : t ∉ S.fired)
    (htdue : (S.runtime t ht htnot).responseDue)
    (s : Vertex) (hs : s ∈ R) (hsnot : s ∉ S.fired)
    (hne : s ≠ t) (hsdue : (S.runtime s hs hsnot).responseDue) :
    (S.runtime s hs hsnot).effective = ∅ := by
  exact False.elim (hne (S.at_most_one_due hsdue htdue))

set_option maxHeartbeats 800000 in
noncomputable def dueSweepMove
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hactor : actorAt D gp = some Actor.shortener)
    (havail : DueMoveAvailable S) : SweepMove G gh S := by
  let w := Classical.choice havail
  let t := w.t
  let ht := w.ht
  let hnot := w.hnot
  have hdue := w.due
  have hnonempty := w.nonempty
  let L := S.runtime t ht hnot
  change L.responseDue at hdue
  change L.effective.Nonempty at hnonempty
  let seed := Classical.choose hnonempty
  have hseed := Classical.choose_spec hnonempty
  have htpos := G.roots_pos ht
  cases hmode : L.mode with
  | responseDueFirst c =>
      have hpm := L.trace.local_phase_matches
      rw [hmode] at hpm
      let r := Classical.choose hpm
      have hphase := Classical.choose_spec hpm
      let cert := L.trace.buildFirstShortenerRun htpos hactor hphase hseed
      exact .inside t (t * cert.m) ht hnot
        ((S.activated_exact t ht hnot).mp (by
          simp [L, RootLocal.activated, hmode, LocalMode.tally?]))
        (cone_mem_of_legal_multiple G ht cert.globalLegal) cert.globalLegal
        (RootLocalShortenerSuccessor.ofFirstDue L hmode hactor cert)
        (terminal_other_of_due S t ht hnot hdue)
  | responseDueLater c =>
      have hpm := L.trace.local_phase_matches
      rw [hmode] at hpm
      have hphase : L.localEnd.phase = Phase.regular Player.shortener :=
        hpm
      let cert := L.trace.buildDirectShortenerRun htpos hactor hphase hseed
      exact .inside t (t * cert.m) ht hnot
        ((S.activated_exact t ht hnot).mp (by
          simp [L, RootLocal.activated, hmode, LocalMode.tally?]))
        (cone_mem_of_legal_multiple G ht cert.globalLegal) cert.globalLegal
        (RootLocalShortenerSuccessor.ofLaterDirect L hmode hactor cert)
        (terminal_other_of_due S t ht hnot hdue)
  | openingDormant => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | openingActive k => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | postDormant => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | waitingFirst c => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | running c => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | deadFirst c => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue
  | deadLater c => simp [RootLocal.responseDue, hmode, LocalMode.responseDue] at hdue

set_option maxHeartbeats 800000 in
noncomputable def advanceSweepMove
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hactor : actorAt D gp = some Actor.shortener)
    (hnoDue : ¬DueMoveAvailable S)
    (havail : AdvanceMoveAvailable S) : SweepMove G gh S := by
  let w := Classical.choice havail
  let t := w.t
  let ht := w.ht
  let hnot := w.hnot
  have hnonempty := w.nonempty
  have hmode := w.mode
  let L := S.runtime t ht hnot
  change L.effective.Nonempty at hnonempty
  change (∃ c, L.mode = .waitingFirst c) ∨
    (∃ c, L.mode = .running c) at hmode
  let seed := Classical.choose hnonempty
  have hseed := Classical.choose_spec hnonempty
  have htpos := G.roots_pos ht
  cases hc : L.mode with
  | waitingFirst c =>
      have hpm := L.trace.local_phase_matches
      rw [hc] at hpm
      let r := Classical.choose hpm
      have hphase := Classical.choose_spec hpm
      let cert := L.trace.buildFirstShortenerRun htpos hactor hphase hseed
      exact .inside t (t * cert.m) ht hnot
        ((S.activated_exact t ht hnot).mp (by
          simp [L, RootLocal.activated, hc, LocalMode.tally?]))
        (cone_mem_of_legal_multiple G ht cert.globalLegal) cert.globalLegal
        (RootLocalShortenerSuccessor.ofFirstWaiting L hc hactor cert)
        (fun s hs hsnot hne hsdue =>
          terminal_due_of_no_available S hnoDue s hs hsnot hsdue)
  | running c =>
      have hpm := L.trace.local_phase_matches
      rw [hc] at hpm
      have hphase : L.localEnd.phase = Phase.regular Player.prolonger :=
        hpm
      let cert := L.trace.buildAdvanceShortenerRun htpos hactor hphase hseed
      exact .inside t (t * cert.m) ht hnot
        ((S.activated_exact t ht hnot).mp (by
          simp [L, RootLocal.activated, hc, LocalMode.tally?]))
        (cone_mem_of_legal_multiple G ht cert.globalLegal) cert.globalLegal
        (RootLocalShortenerSuccessor.ofLaterAdvance L hc hactor cert)
        (fun s hs hsnot hne hsdue =>
          terminal_due_of_no_available S hnoDue s hs hsnot hsdue)
  | openingDormant => simp [hc] at hmode
  | openingActive k => simp [hc] at hmode
  | postDormant => simp [hc] at hmode
  | responseDueFirst c => simp [hc] at hmode
  | responseDueLater c => simp [hc] at hmode
  | deadFirst c => simp [hc] at hmode
  | deadLater c => simp [hc] at hmode

noncomputable def rootSweepMove
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh)
    (hactor : actorAt D gp = some Actor.shortener)
    (hnoDue : ¬DueMoveAvailable S)
    (havail : RootSweepAvailable S) : SweepMove G gh S := by
  classical
  have hcand : rootSweepCandidates S ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp havail
  have hnextNonempty : rootSweepRoot? S ≠ none := by
    rw [rootSweepRoot?, ne_eq, nextRoot?_eq_none_iff]
    exact hcand
  let hex := Option.ne_none_iff_exists.mp hnextNonempty
  let t := Classical.choose hex
  have hnext : rootSweepRoot? S = some t :=
    (Classical.choose_spec hex).symm
  have htCand : t ∈ rootSweepCandidates S :=
    nextRoot?_mem hnext
  have htCand' := htCand
  rw [rootSweepCandidates, Finset.mem_filter] at htCand'
  have ht : t ∈ R := htCand'.1
  have htLive : t ∈ liveLegal D gp.state :=
    htCand'.2.2
  exact .fire t ht htCand'.2.1 (G.root_select_legal ht hactor htLive)
    (fun s hs hsnot hsdue =>
      terminal_due_of_no_available S hnoDue s hs hsnot hsdue)
    (fun s hs => rootSweepRoot?_weight_ge S hnext hs)

theorem RootLocal.effective_nonempty_of_cone_live
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {t x : Vertex}
    (ht : t ∈ R) (hnot : t ∉ S.fired)
    (hxLive : x ∈ liveLegal D gp.state) (hxCone : x ∈ rootCone N t) :
    (S.runtime t ht hnot).effective.Nonempty := by
  let L := S.runtime t ht hnot
  have htpos := G.roots_pos ht
  have hxData := rootCone_mem_iff.mp hxCone
  have hqpos : 1 ≤ x / t := by
    have : 0 < x / t := Nat.div_pos
      (Nat.le_of_dvd hxData.1 hxData.2.1) htpos
    exact this
  have hqle : x / t ≤ N / t := Nat.div_le_div_right hxData.2.2
  have hmul : t * (x / t) = x := Nat.mul_div_cancel' hxData.2.1
  have hqGlobal : x / t ∈ quotientLive D N t gp := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, by simpa [hmul] using hxLive⟩
  refine ⟨x / t, ?_⟩
  rw [RootLocal.effective, ← L.trace.live_corresponds]
  exact hqGlobal

set_option maxHeartbeats 800000 in

theorem exceptional_of_no_cone_move
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hactor : actorAt D gp = some Actor.shortener)
    (hnoDue : ¬DueMoveAvailable S)
    (hnoRoot : ¬RootSweepAvailable S)
    (hnoAdvance : ¬AdvanceMoveAvailable S)
    {x : Vertex} (ha : Action.select x ∈ legalActions D gp) :
    (∀ t ∈ R, x ∉ rootCone N t) ∧ x ∈ G.exceptional := by
  classical
  have hxLive := select_mem_liveLegal_of_legal ha
  have hout : ∀ t ∈ R, x ∉ rootCone N t := by
    intro t ht hxCone
    by_cases hfire : t ∈ S.fired
    · exact S.fired_cone_dead hfire hxCone hxLive
    · let L := S.runtime t ht hfire
      have heff : L.effective.Nonempty :=
        RootLocal.effective_nonempty_of_cone_live S ht hfire hxLive hxCone
      by_cases hactive : L.activated
      · cases hmode : L.mode with
        | openingDormant | postDormant =>
            simp [L, RootLocal.activated, hmode, LocalMode.tally?] at hactive
        | openingActive k =>
            have hop := L.trace.operationalBudget
            rw [hmode] at hop
            rcases hop with ⟨r, hphase, hbudget⟩
            exact (by
              have hsphase := global_phase_shortener hactor
              rw [hphase] at hsphase
              contradiction)
        | waitingFirst c =>
            exact hnoAdvance ⟨⟨t, ht, hfire, heff, Or.inl ⟨c, hmode⟩⟩⟩
        | responseDueFirst c =>
            exact hnoDue ⟨⟨t, ht, hfire, by
              simp [L, RootLocal.responseDue, hmode, LocalMode.responseDue], heff⟩⟩
        | running c =>
            exact hnoAdvance ⟨⟨t, ht, hfire, heff, Or.inr ⟨c, hmode⟩⟩⟩
        | responseDueLater c =>
            exact hnoDue ⟨⟨t, ht, hfire, by
              simp [L, RootLocal.responseDue, hmode, LocalMode.responseDue], heff⟩⟩
        | deadFirst c =>
            have hempty := L.trace.dead_effective_empty
              (Or.inl ⟨c, hmode⟩)
            have hLe : L.effective = ∅ := by
              simpa [L, RootLocal.effective] using hempty
            rw [hLe] at heff
            exact Finset.not_nonempty_empty heff
        | deadLater c =>
            have hempty := L.trace.dead_effective_empty
              (Or.inr ⟨c, hmode⟩)
            have hLe : L.effective = ∅ := by
              simpa [L, RootLocal.effective] using hempty
            rw [hLe] at heff
            exact Finset.not_nonempty_empty heff
      · have htLive := S.dormant_root_live_of_cone_live
          ht hfire hactive hxLive hxCone
        apply hnoRoot
        refine ⟨t, ?_⟩
        rw [rootSweepCandidates, Finset.mem_filter]
        exact ⟨ht, ⟨⟨ht, hfire, hactive⟩, htLive⟩⟩
  exact ⟨hout, G.outside_all_cones_mem_exceptional
    (Finset.mem_filter.mp hxLive).1 hout⟩

set_option maxHeartbeats 800000 in

noncomputable def firstApplicableSweepMove
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hactor : actorAt D gp = some Actor.shortener) : SweepMove G gh S := by
  classical
  by_cases hdue : DueMoveAvailable S
  · exact dueSweepMove S hb hactor hdue
  by_cases hroot : RootSweepAvailable S
  · exact rootSweepMove S hactor hdue hroot
  by_cases hadvance : AdvanceMoveAvailable S
  · exact advanceSweepMove S hb hactor hdue hadvance
  let chosen := optimalShortener gh hactor
  let hex := legal_action_at_shortener_is_select hactor chosen.2
  let x := Classical.choose hex
  have hx := Classical.choose_spec hex
  have hlegal : Action.select x ∈ legalActions D gp := by
    rw [← hx]
    exact chosen.2
  have hfallback :=
    exceptional_of_no_cone_move S hb hactor hdue hroot hadvance hlegal
  exact .exceptional x hfallback.2 hfallback.1 hlegal
    (fun s hs hsnot hsdue =>
      terminal_due_of_no_available S hdue s hs hsnot hsdue)

noncomputable def firstApplicableSweepAction
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hactor : actorAt D gp = some Actor.shortener) :
    {a // a ∈ legalActions D gp} :=
  let m := firstApplicableSweepMove S hb hactor
  ⟨m.action, m.legal⟩

noncomputable def SweepMove.nextState
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} (m : SweepMove G gh S)
    (hactor : actorAt D gp = some Actor.shortener) :
    SweepState G (.snoc gh m.action m.legal) := by
  classical
  cases m with
  | inside t x ht htnot active hx ha update terminalOther =>
      let runtime' := fun s (hs : s ∈ R) (hsnot : s ∉ S.fired) =>
        if hst : s = t then by
          subst s
          simpa only [Subsingleton.elim hs ht, Subsingleton.elim hsnot htnot]
            using update.next
        else
          (S.runtime s hs hsnot).afterOutsideShortener
            (G.roots_pos hs) ha
            (not_dvd_of_other_cone G hs ht hst hx ha) hactor
            (terminalOther s hs hsnot hst)
      have hnone : ∀ s (hs : s ∈ R) (hsnot : s ∉ S.fired),
          ¬(runtime' s hs hsnot).responseDue := by
        intro s hs hsnot
        by_cases hst : s = t
        · subst s
          simpa only [runtime', dif_pos rfl, Subsingleton.elim hs ht,
            Subsingleton.elim hsnot htnot] using update.not_responseDue
        · simpa only [runtime', dif_neg hst] using
            (S.runtime s hs hsnot).afterOutsideShortener_not_responseDue
              (G.roots_pos hs) ha
              (not_dvd_of_other_cone G hs ht hst hx ha) hactor
              (terminalOther s hs hsnot hst)
      apply SweepState.ofRuntime S.fired S.fired_subset runtime'
      · intro s u hsDue huDue
        rcases hsDue with ⟨hs, hsnot, hsDue⟩
        exact False.elim (hnone s hs hsnot hsDue)
      · intro s hs hsnot
        rw [rootActivated_snoc_select]
        simp [hactor]
        by_cases hst : s = t
        · subst s
          simpa only [runtime', dif_pos rfl, Subsingleton.elim hs ht,
              Subsingleton.elim hsnot htnot] using
            update.activated_iff.trans (S.activated_exact t ht htnot)
        · exact (by
            simpa only [runtime', dif_neg hst] using
              ((S.runtime s hs hsnot).afterOutsideShortener_activated
                (G.roots_pos hs) ha
                (not_dvd_of_other_cone G hs ht hst hx ha) hactor
                (terminalOther s hs hsnot hst) |>.trans
                  (S.activated_exact s hs hsnot)))
      · intro s hs
        rw [rootActivated_snoc_select]
        simpa [hactor] using S.fired_not_activated s hs
      · intro s hs
        have hold := S.fired_selected s hs
        rw [step_select_state]
        simp [selectState, hold]

  | fire t ht hunprocessed ha terminalAll dominates =>
      let fired' := insert t S.fired
      let runtime' := fun s (hs : s ∈ R) (hsnot : s ∉ fired') =>
        let hpair : s ≠ t ∧ s ∉ S.fired := by simpa [fired'] using hsnot
        let hsnotOld : s ∉ S.fired := hpair.2
        let hst : s ≠ t := hpair.1
        (S.runtime s hs hsnotOld).afterOutsideShortener
          (G.roots_pos hs) ha
          (not_dvd_of_other_cone G hs ht hst (G.root_mem_cone ht) ha)
          hactor (terminalAll s hs hsnotOld)
      have hnone : ∀ s (hs : s ∈ R) (hsnot : s ∉ fired'),
          ¬(runtime' s hs hsnot).responseDue := by
        intro s hs hsnot
        let hpair : s ≠ t ∧ s ∉ S.fired := by simpa [fired'] using hsnot
        let hsnotOld : s ∉ S.fired := hpair.2
        let hst : s ≠ t := hpair.1
        exact (S.runtime s hs hsnotOld).afterOutsideShortener_not_responseDue
          (G.roots_pos hs) ha
          (not_dvd_of_other_cone G hs ht hst (G.root_mem_cone ht) ha)
          hactor (terminalAll s hs hsnotOld)
      have hfiredSubset : fired' ⊆ R := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsOld
        · exact ht
        · exact S.fired_subset hsOld
      apply SweepState.ofRuntime fired' hfiredSubset runtime'
      · intro s u hsDue huDue
        rcases hsDue with ⟨hs, hsnot, hsDue⟩
        exact False.elim (hnone s hs hsnot hsDue)
      · intro s hs hsnot
        let hpair : s ≠ t ∧ s ∉ S.fired := by simpa [fired'] using hsnot
        let hsnotOld : s ∉ S.fired := hpair.2
        let hst : s ≠ t := hpair.1
        rw [rootActivated_snoc_select]
        simp [hactor]
        exact (S.runtime s hs hsnotOld).afterOutsideShortener_activated
          (G.roots_pos hs) ha
          (not_dvd_of_other_cone G hs ht hst (G.root_mem_cone ht) ha)
          hactor (terminalAll s hs hsnotOld) |>.trans
            (S.activated_exact s hs hsnotOld)
      · intro s hs
        rw [rootActivated_snoc_select]
        simp [hactor]
        rcases Finset.mem_insert.mp hs with rfl | hsOld
        · exact (S.unprocessed_iff_history.mp hunprocessed).2.1
        · exact S.fired_not_activated s hsOld
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsOld
        · rw [step_select_state]
          simp [selectState]
        · have hold := S.fired_selected s hsOld
          rw [step_select_state]
          simp [selectState, hold]
  | exceptional x hx hout ha terminalAll =>
      let runtime' := fun s (hs : s ∈ R) (hsnot : s ∉ S.fired) =>
        (S.runtime s hs hsnot).afterOutsideShortener
          (G.roots_pos hs) ha
          (not_dvd_of_outside_cones G hs (hout s hs) ha) hactor
          (terminalAll s hs hsnot)
      have hnone : ∀ s (hs : s ∈ R) (hsnot : s ∉ S.fired),
          ¬(runtime' s hs hsnot).responseDue := by
        intro s hs hsnot
        exact (S.runtime s hs hsnot).afterOutsideShortener_not_responseDue
          (G.roots_pos hs) ha
          (not_dvd_of_outside_cones G hs (hout s hs) ha) hactor
          (terminalAll s hs hsnot)
      apply SweepState.ofRuntime S.fired S.fired_subset runtime'
      · intro s u hsDue huDue
        rcases hsDue with ⟨hs, hsnot, hsDue⟩
        exact False.elim (hnone s hs hsnot hsDue)
      · intro s hs hsnot
        rw [rootActivated_snoc_select]
        simp [hactor]
        exact (S.runtime s hs hsnot).afterOutsideShortener_activated
          (G.roots_pos hs) ha
          (not_dvd_of_outside_cones G hs (hout s hs) ha) hactor
          (terminalAll s hs hsnot) |>.trans (S.activated_exact s hs hsnot)
      · intro s hs
        rw [rootActivated_snoc_select]
        simpa [hactor] using S.fired_not_activated s hs
      · intro s hs
        have hold := S.fired_selected s hs
        rw [step_select_state]
        simp [selectState, hold]

def rootOfVertex? (R : Finset Vertex) (N x : ℕ) : Option Vertex :=
  nextRoot? (R.filter fun t => x ∈ rootCone N t)

theorem rootOfVertex?_mem
    {R : Finset Vertex} {N x t : ℕ}
    (hroot : rootOfVertex? R N x = some t) :
    t ∈ R ∧ x ∈ rootCone N t := by
  have ht := nextRoot?_mem hroot
  exact Finset.mem_filter.mp ht

theorem SweepGeometry.rootOfVertex?_eq
    {D R : Finset Vertex} {N x t : ℕ}
    (G : SweepGeometry D R N) (ht : t ∈ R) (hx : x ∈ rootCone N t) :
    rootOfVertex? R N x = some t := by
  have hnonempty : (R.filter fun s => x ∈ rootCone N s).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨ht, hx⟩⟩
  have hne : nextRoot? (R.filter fun s => x ∈ rootCone N s) ≠ none := by
    rw [ne_eq, nextRoot?_eq_none_iff]
    exact Finset.nonempty_iff_ne_empty.mp hnonempty
  rcases Option.ne_none_iff_exists.mp hne with ⟨s, hs⟩
  have hsData := rootOfVertex?_mem (R := R) (N := N) (x := x) hs.symm
  have hst := G.root_eq_of_mem_cones hsData.1 ht hsData.2 hx
  simpa [rootOfVertex?, hst] using hs.symm

theorem actor_prolonger_of_legal_select_not_shortener
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (ha : Action.select x ∈ legalActions D p)
    (hnotS : actorAt D p ≠ some Actor.shortener) :
    actorAt D p = some Actor.prolonger := by
  have hlive : liveLegal D p.state ≠ ∅ := by
    intro hempty
    unfold legalActions at ha
    rw [if_pos hempty] at ha
    simp at ha
  unfold legalActions at ha
  rw [if_neg hlive] at ha
  cases hstage : p.stage with
  | beforeErase => simp [hstage, erasureActions] at ha
  | actorAction =>
      cases hphase : p.phase with
      | opening r => simp [actorAt, hlive, hstage, hphase]
      | regular who =>
          cases who with
          | prolonger => simp [actorAt, hlive, hstage, hphase]
          | shortener =>
              exact False.elim (hnotS (by simp [actorAt, hlive, hstage, hphase]))

private theorem RootLocal.not_responseDue_at_prolonger
    {D : Finset Vertex} {N t b : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (L : RootLocal (N := N) t gh)
    (hactor : actorAt D gp = some Actor.prolonger) :
    ¬L.responseDue := by
  intro hdue
  have hs := L.trace.responseDue_global_phase hdue
  have hp := phase_regular_prolonger_of_actor_nonopening hactor (by
    intro hopen
    rcases hopen with ⟨r, hr⟩
    simp [hs] at hr)
  simp [hs] at hp

private def RootLocal.castGlobalSelectActive
    {D : Finset Vertex} {N t b x y : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hxy : x = y)
    (hx : Action.select x ∈ legalActions D gp)
    (hy : Action.select y ∈ legalActions D gp)
    (L : RootLocal (N := N) t (.snoc gh (Action.select x) hx)) :
    RootLocal (N := N) t (.snoc gh (Action.select y) hy) := by
  subst y
  simpa only [Subsingleton.elim hx hy] using L

private theorem RootLocal.castGlobalSelectActive_activated
    {D : Finset Vertex} {N t b x y : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hxy : x = y)
    (hx : Action.select x ∈ legalActions D gp)
    (hy : Action.select y ∈ legalActions D gp)
    (L : RootLocal (N := N) t (.snoc gh (Action.select x) hx)) :
    (RootLocal.castGlobalSelectActive hxy hx hy L).activated ↔ L.activated := by
  subst y
  simp [RootLocal.castGlobalSelectActive]

private theorem RootLocal.castGlobalSelectActive_responseDue
    {D : Finset Vertex} {N t b x y : ℕ}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hxy : x = y)
    (hx : Action.select x ∈ legalActions D gp)
    (hy : Action.select y ∈ legalActions D gp)
    (L : RootLocal (N := N) t (.snoc gh (Action.select x) hx)) :
    (RootLocal.castGlobalSelectActive hxy hx hy L).responseDue ↔
      L.responseDue := by
  subst y
  simp [RootLocal.castGlobalSelectActive]

noncomputable def SweepState.afterMaximizingInside
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b) {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hroot : rootOfVertex? R N x = some t) :
    SweepState G (.snoc gh (Action.select x) ha) := by
  classical
  have hactor := actor_prolonger_of_legal_select_not_shortener ha hnotS
  have htData := rootOfVertex?_mem hroot
  have ht : t ∈ R := htData.1
  have hx : x ∈ rootCone N t := htData.2
  have htnot : t ∉ S.fired := by
    intro hfire
    exact S.fired_cone_dead hfire hx (select_mem_liveLegal_of_legal ha)
  let m := x / t
  have hmul : t * m = x := Nat.mul_div_cancel' (rootCone_mem_iff.mp hx).2.1
  have ha' : Action.select (t * m) ∈ legalActions D gp := by
    simpa [hmul] using ha
  let L := S.runtime t ht htnot
  have hready : LocalCanAcceptProlonger L.mode :=
    L.canAcceptProlonger_of_inside G.downset (G.roots_pos ht) ha' hactor
  let target := L.afterInsideProlonger G.downset (G.roots_pos ht) hb
    ha' hactor hready
  let target' : RootLocal (N := N) t (.snoc gh (Action.select x) ha) :=
    RootLocal.castGlobalSelectActive hmul ha' ha target
  let runtime' := fun s (hs : s ∈ R) (hsnot : s ∉ S.fired) =>
    if hst : s = t then by
      subst s
      simpa only [Subsingleton.elim hs ht, Subsingleton.elim hsnot htnot]
        using target'
    else
      (S.runtime s hs hsnot).afterOutsideNonShortener
        (G.roots_pos hs) ha
        (not_dvd_of_other_cone G hs ht hst hx ha) hnotS
  apply SweepState.ofRuntime S.fired S.fired_subset runtime'
  · intro s u hsDue huDue
    rcases hsDue with ⟨hs, hsnot, hsdue⟩
    rcases huDue with ⟨hu, hunot, hudue⟩
    by_cases hst : s = t
    · by_cases hut : u = t
      · exact hst.trans hut.symm
      · have hold :=
          (S.runtime u hu hunot).afterOutsideNonShortener_responseDue
            (G.roots_pos hu) ha
            (not_dvd_of_other_cone G hu ht hut hx ha) hnotS
        exact False.elim
          ((S.runtime u hu hunot).not_responseDue_at_prolonger hactor
            (hold.mp (by simpa [runtime', hut] using hudue)))
    · have hold :=
        (S.runtime s hs hsnot).afterOutsideNonShortener_responseDue
          (G.roots_pos hs) ha
          (not_dvd_of_other_cone G hs ht hst hx ha) hnotS
      exact False.elim
        ((S.runtime s hs hsnot).not_responseDue_at_prolonger hactor
          (hold.mp (by simpa [runtime', hst] using hsdue)))
  · intro s hs hsnot
    rw [rootActivated_snoc_select]
    simp only [hactor, true_and]
    by_cases hst : s = t
    · subst s
      have hnew := L.afterInsideProlonger_activated G.downset
        (G.roots_pos ht) hb ha' hactor hready
      have hnew' : target'.activated :=
        (RootLocal.castGlobalSelectActive_activated hmul ha' ha target).2 hnew
      have hrun : (runtime' t ht htnot).activated := by
        simpa [runtime'] using hnew'
      constructor
      · intro _
        exact Or.inr hx
      · intro _
        exact hrun
    · have hxout : x ∉ rootCone N s := by
        intro hxs
        exact hst (G.root_eq_of_mem_cones hs ht hxs hx)
      have hact :=
        (S.runtime s hs hsnot).afterOutsideNonShortener_activated
          (G.roots_pos hs) ha
          (not_dvd_of_other_cone G hs ht hst hx ha) hnotS |>.trans
            (S.activated_exact s hs hsnot)
      have hact' : (runtime' s hs hsnot).activated ↔
          RootActivated (N := N) gh s := by
        simpa [runtime', hst] using hact
      simpa [hxout] using hact'
  · intro s hs
    rw [rootActivated_snoc_select]
    have hxout : x ∉ rootCone N s := by
      intro hxs
      exact S.fired_cone_dead hs hxs (select_mem_liveLegal_of_legal ha)
    simp [hactor, hxout, S.fired_not_activated s hs]
  · intro s hs
    have hold := S.fired_selected s hs
    rw [step_select_state]
    simp [selectState, hold]

private def optionCasesWithEq {α β : Type} (o : Option α)
    (onNone : o = none → β) (onSome : ∀ a, o = some a → β) : β := by
  cases h : o with
  | none => exact onNone h
  | some a => exact onSome a h

private theorem optionCasesWithEq_some {α β : Type} {o : Option α}
    (onNone : o = none → β) (onSome : ∀ a, o = some a → β)
    {a : α} (h : o = some a) :
    optionCasesWithEq o onNone onSome = onSome a h := by
  subst o
  simp [optionCasesWithEq]

private theorem optionCasesWithEq_none {α β : Type} {o : Option α}
    (onNone : o = none → β) (onSome : ∀ a, o = some a → β)
    (h : o = none) :
    optionCasesWithEq o onNone onSome = onNone h := by
  subst o
  simp [optionCasesWithEq]

noncomputable def SweepState.afterMaximizing
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (a : Action) (ha : a ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    SweepState G (.snoc gh a ha) := by
  classical
  cases a with
  | erase U => exact S.afterErase ha
  | pass => exact S.afterPass ha
  | endOpening => exact S.afterEndOpening ha
  | select x =>
      exact optionCasesWithEq (rootOfVertex? R N x)
        (fun hroot => by
          have hactor := actor_prolonger_of_legal_select_not_shortener ha hnotS
          have hout : ∀ t ∈ R, x ∉ rootCone N t := by
            intro t ht hx
            have heq := G.rootOfVertex?_eq ht hx
            rw [hroot] at heq
            contradiction
          let runtime' := fun t (ht : t ∈ R) (hnot : t ∉ S.fired) =>
            (S.runtime t ht hnot).afterOutsideNonShortener
              (G.roots_pos ht) ha
              (not_dvd_of_outside_cones G ht (hout t ht) ha) hnotS
          have hnone : ∀ t (ht : t ∈ R) (hnot : t ∉ S.fired),
              ¬(runtime' t ht hnot).responseDue := by
            intro t ht hnot hdue
            have hold :=
              (S.runtime t ht hnot).afterOutsideNonShortener_responseDue
                (G.roots_pos ht) ha
                (not_dvd_of_outside_cones G ht (hout t ht) ha) hnotS
            exact (S.runtime t ht hnot).not_responseDue_at_prolonger hactor
              (hold.mp hdue)
          apply SweepState.ofRuntime S.fired S.fired_subset runtime'
          · intro s t hs ht
            rcases hs with ⟨hsR, hsnot, hsdue⟩
            exact False.elim (hnone s hsR hsnot hsdue)
          · intro t ht hnot
            rw [rootActivated_snoc_select]
            simp [hactor, hout t ht]
            exact (S.runtime t ht hnot).afterOutsideNonShortener_activated
              (G.roots_pos ht) ha
              (not_dvd_of_outside_cones G ht (hout t ht) ha) hnotS |>.trans
                (S.activated_exact t ht hnot)
          · intro t ht
            rw [rootActivated_snoc_select]
            simp [hactor, hout t (S.fired_subset ht),
              S.fired_not_activated t ht]
          · intro t ht
            have hold := S.fired_selected t ht
            rw [step_select_state]
            simp [selectState, hold]
        )
        (fun t hroot => by
          exact S.afterMaximizingInside hb ha hnotS hroot
          

        )

theorem SweepState.afterMaximizing_fired
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (a : Action) (ha : a ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    (S.afterMaximizing hb a ha hnotS).fired = S.fired := by
  cases a with
  | erase U => rfl
  | pass => rfl
  | endOpening => rfl
  | select x =>
      cases hroot : rootOfVertex? R N x
      · unfold SweepState.afterMaximizing
        dsimp only [Action.casesOn]
        rw [optionCasesWithEq_none _ _ hroot]
        rfl
      · unfold SweepState.afterMaximizing
        dsimp only [Action.casesOn]
        rw [optionCasesWithEq_some _ _ hroot]
        rfl

theorem SweepState.afterMaximizingInside_fresh_activation_noDue
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b) {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hroot : rootOfVertex? R N x = some t)
    (hfresh : ¬RootActivated (N := N) gh t) :
    ¬DueMoveAvailable
      (S.afterMaximizingInside hb ha hnotS hroot) := by
  classical
  have hactor := actor_prolonger_of_legal_select_not_shortener ha hnotS
  have htData := rootOfVertex?_mem hroot
  have ht : t ∈ R := htData.1
  have hx : x ∈ rootCone N t := htData.2
  have htnot : t ∉ S.fired := by
    intro hfire
    exact S.fired_cone_dead hfire hx (select_mem_liveLegal_of_legal ha)
  let m := x / t
  have hmul : t * m = x := Nat.mul_div_cancel' (rootCone_mem_iff.mp hx).2.1
  have ha' : Action.select (t * m) ∈ legalActions D gp := by
    simpa [hmul] using ha
  let L := S.runtime t ht htnot
  have hready : LocalCanAcceptProlonger L.mode :=
    L.canAcceptProlonger_of_inside G.downset (G.roots_pos ht) ha' hactor
  let target := L.afterInsideProlonger G.downset (G.roots_pos ht) hb
    ha' hactor hready
  let target' : RootLocal (N := N) t (.snoc gh (Action.select x) ha) :=
    RootLocal.castGlobalSelectActive hmul ha' ha target
  let runtime' := fun s (hs : s ∈ R) (hsnot : s ∉ S.fired) =>
    if hst : s = t then by
      subst s
      simpa only [Subsingleton.elim hs ht, Subsingleton.elim hsnot htnot]
        using target'
    else
      (S.runtime s hs hsnot).afterOutsideNonShortener
        (G.roots_pos hs) ha
        (not_dvd_of_other_cone G hs ht hst hx ha) hnotS
  have hLinactive : ¬L.activated :=
    (S.activated_exact t ht htnot).not.mpr hfresh
  have htarget : ¬target.responseDue :=
    L.afterInsideProlonger_not_responseDue_of_inactive G.downset
      (G.roots_pos ht) hb ha' hactor hready hLinactive
  have htarget' : ¬target'.responseDue := by
    intro hdue
    exact htarget
      ((RootLocal.castGlobalSelectActive_responseDue hmul ha' ha target).mp hdue)
  intro havail
  unfold SweepState.afterMaximizingInside at havail
  rcases havail with ⟨w⟩
  rcases w with ⟨s, hs, hsnot, hsdue, hnonempty⟩
  simp only [SweepState.ofRuntime] at hsdue
  by_cases hst : s = t
  · subst s
    have htt : t = t := Eq.refl t
    simp only [dif_pos htt] at hsdue
    change target'.responseDue at hsdue
    exact htarget' hsdue
  · have hxout : x ∉ rootCone N s := by
      intro hxs
      exact hst (G.root_eq_of_mem_cones hs ht hxs hx)
    have hold :=
      (S.runtime s hs hsnot).afterOutsideNonShortener_responseDue
        (G.roots_pos hs) ha
        (not_dvd_of_other_cone G hs ht hst hx ha) hnotS
    exact (S.runtime s hs hsnot).not_responseDue_at_prolonger hactor
      (hold.mp (by simpa only [dif_neg hst] using hsdue))

theorem SweepState.afterMaximizing_fresh_activation_noDue
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b) {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hroot : rootOfVertex? R N x = some t)
    (hfresh : ¬RootActivated (N := N) gh t) :
    ¬DueMoveAvailable
      (S.afterMaximizing hb (Action.select x) ha hnotS) := by
  have hstate :
      S.afterMaximizing hb (Action.select x) ha hnotS =
        S.afterMaximizingInside hb ha hnotS hroot := by
    rw [SweepState.afterMaximizing]
    dsimp only [Action.casesOn]
    exact optionCasesWithEq_some _ _ hroot
  rw [hstate]
  exact S.afterMaximizingInside_fresh_activation_noDue hb ha hnotS hroot hfresh

structure SweepLogs where
  opening : List Vertex
  post : List Vertex
  shortenerRootSelections : List Vertex
deriving DecidableEq, Repr

def SweepLogs.activated (L : SweepLogs) : List Vertex :=
  L.opening ++ L.post

def SweepLogs.recordActivation (L : SweepLogs) (phase : Phase)
    (t : Vertex) : SweepLogs :=
  if t ∈ L.activated then L else
    match phase with
    | .opening _ => { L with opening := L.opening ++ [t] }
    | .regular _ => { L with post := L.post ++ [t] }

def SweepLogs.recordShortenerRootSelection
    (L : SweepLogs) (t : Vertex) : SweepLogs :=
  if t ∈ L.shortenerRootSelections then L
  else { L with shortenerRootSelections := L.shortenerRootSelections ++ [t] }

noncomputable def History.sweepLogs
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N) :
    {p : Pos} → History D (initialPos b) p → SweepLogs
  | _, .root => ⟨[], [], []⟩
  | _, @History.snoc _ _ q h a ha =>
      let L := h.sweepLogs G
      match actorAt D q, a with
      | some Actor.prolonger, Action.select x =>
          match rootOfVertex? R N x with
          | some t => L.recordActivation q.phase t
          | none => L
      | some Actor.shortener, Action.select x =>
          if x ∈ R then L.recordShortenerRootSelection x else L
      | _, _ => L

def History.openingActivationRoots
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) : List Vertex :=
  (gh.sweepLogs G).opening

def History.postActivationRoots
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) : List Vertex :=
  (gh.sweepLogs G).post

def History.shortenerRootSelections
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) : List Vertex :=
  (gh.sweepLogs G).shortenerRootSelections

@[simp] theorem SweepLogs.mem_activated_recordActivation
    (L : SweepLogs) (phase : Phase) (s t : Vertex) :
    s ∈ (L.recordActivation phase t).activated ↔
      s ∈ L.activated ∨ s = t := by
  classical
  by_cases ht : t ∈ L.activated
  · rw [SweepLogs.recordActivation.eq_def, if_pos ht]
    constructor
    · exact Or.inl
    · intro h
      rcases h with hs | rfl
      · exact hs
      · exact ht
  · have ht' : ¬(t ∈ L.opening ∨ t ∈ L.post) := by
      simpa [SweepLogs.activated] using ht
    cases phase <;>
      simp [SweepLogs.recordActivation, SweepLogs.activated, ht, ht',
        List.mem_append, or_assoc, or_left_comm, or_comm]

@[simp] theorem SweepLogs.mem_shortenerRoots_recordShortenerRootSelection
    (L : SweepLogs) (s t : Vertex) :
    s ∈ (L.recordShortenerRootSelection t).shortenerRootSelections ↔
      s ∈ L.shortenerRootSelections ∨ s = t := by
  classical
  by_cases ht : t ∈ L.shortenerRootSelections
  · rw [SweepLogs.recordShortenerRootSelection, if_pos ht]
    constructor
    · exact Or.inl
    · intro h
      rcases h with hs | rfl
      · exact hs
      · exact ht
  · simp [SweepLogs.recordShortenerRootSelection, ht]

theorem SweepLogs.recordActivation_mem_roots
    {R : Finset Vertex} (L : SweepLogs) (phase : Phase) (t : Vertex)
    (hL : (∀ x ∈ L.opening, x ∈ R) ∧
      (∀ x ∈ L.post, x ∈ R) ∧
        (∀ x ∈ L.shortenerRootSelections, x ∈ R))
    (ht : t ∈ R) :
    (∀ x ∈ (L.recordActivation phase t).opening, x ∈ R) ∧
      (∀ x ∈ (L.recordActivation phase t).post, x ∈ R) ∧
      (∀ x ∈ (L.recordActivation phase t).shortenerRootSelections, x ∈ R) := by
  classical
  by_cases hseen : t ∈ L.activated
  · simpa [SweepLogs.recordActivation, hseen] using hL
  · rcases hL with ⟨ho, hp, hf⟩
    cases phase <;>
      simp [SweepLogs.recordActivation, hseen] <;>
      aesop

theorem SweepLogs.recordShortenerRootSelection_mem_roots
    {R : Finset Vertex} (L : SweepLogs) (t : Vertex)
    (hL : (∀ x ∈ L.opening, x ∈ R) ∧
      (∀ x ∈ L.post, x ∈ R) ∧
        (∀ x ∈ L.shortenerRootSelections, x ∈ R))
    (ht : t ∈ R) :
    (∀ x ∈ (L.recordShortenerRootSelection t).opening, x ∈ R) ∧
      (∀ x ∈ (L.recordShortenerRootSelection t).post, x ∈ R) ∧
      (∀ x ∈ (L.recordShortenerRootSelection t).shortenerRootSelections,
        x ∈ R) := by
  classical
  by_cases hseen : t ∈ L.shortenerRootSelections
  · simpa [SweepLogs.recordShortenerRootSelection, hseen] using hL
  · rcases hL with ⟨ho, hp, hf⟩
    simp [SweepLogs.recordShortenerRootSelection, hseen]
    aesop

theorem History.sweepLogs_mem_roots
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) :
    (∀ t ∈ (gh.sweepLogs G).opening, t ∈ R) ∧
    (∀ t ∈ (gh.sweepLogs G).post, t ∈ R) ∧
    (∀ t ∈ (gh.sweepLogs G).shortenerRootSelections, t ∈ R) := by
  classical
  induction gh with
  | root => simp [History.sweepLogs]
  | @snoc q h a ha ih =>
      simp only [History.sweepLogs]
      cases hactor : actorAt D q with
      | none => simp [hactor]; exact ih
      | some who =>
          cases who with
          | eraser => simp [hactor]; exact ih
          | prolonger =>
              cases a with
              | erase U => simp [hactor]; exact ih
              | pass => simp [hactor]; exact ih
              | endOpening => simp [hactor]; exact ih
              | select x =>
                  simp only [hactor]
                  cases hroot : rootOfVertex? R N x with
                  | none => simpa [hroot] using ih
                  | some t =>
                      simpa [hroot] using
                        SweepLogs.recordActivation_mem_roots
                          (h.sweepLogs G) q.phase t ih
                          (rootOfVertex?_mem hroot).1
          | shortener =>
              cases a with
              | erase U => simp [hactor]; exact ih
              | pass => simp [hactor]; exact ih
              | endOpening => simp [hactor]; exact ih
              | select x =>
                  simp only [hactor]
                  by_cases hxR : x ∈ R
                  · simpa [hxR] using
                      SweepLogs.recordShortenerRootSelection_mem_roots
                      (h.sweepLogs G) x ih hxR
                  · simpa [hxR] using ih

def SweepMove.firingLog
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} : SweepMove G gh S → List Vertex
  | .fire t _ _ _ _ _ => [t]
  | .inside _ _ _ _ _ _ _ _ _ => []
  | .exceptional _ _ _ _ _ => []

theorem firstApplicableSweepMove_no_root_of_no_due_of_no_firing
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hb : 1 ≤ b)
    (hs : actorAt D gp = some Actor.shortener)
    (hnoDue : ¬DueMoveAvailable S)
    (hnoFire : (firstApplicableSweepMove S hb hs).firingLog = []) :
    ¬RootSweepAvailable S := by
  classical
  intro hroot
  have hfire :
      (firstApplicableSweepMove S hb hs).firingLog =
        (rootSweepMove S hs hnoDue hroot).firingLog := by
    rw [firstApplicableSweepMove]
    split
    · rename_i hdue
      exact False.elim (hnoDue hdue)
    · congr
  have hnonempty :
      (rootSweepMove S hs hnoDue hroot).firingLog ≠ [] := by
    simp [rootSweepMove, SweepMove.firingLog]
  exact hnonempty (hfire ▸ hnoFire)

inductive SweepReplay
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) :
    {gp : Pos} → (gh : History D (initialPos b) gp) →
      SweepState G gh → List Vertex → Type
  | root : SweepReplay G hb History.root (SweepState.initial G) []
  | maximizing {gp : Pos} {gh : History D (initialPos b) gp}
      {S : SweepState G gh} {firings : List Vertex}
      (prev : SweepReplay G hb gh S firings)
      {a : Action} (ha : a ∈ legalActions D gp)
      (hnot : actorAt D gp ≠ some Actor.shortener) :
      SweepReplay G hb (.snoc gh a ha)
        (S.afterMaximizing hb a ha hnot) firings
  | shortener {gp : Pos} {gh : History D (initialPos b) gp}
      {S : SweepState G gh} {firings : List Vertex}
      (prev : SweepReplay G hb gh S firings)
      (hs : actorAt D gp = some Actor.shortener) :
      SweepReplay G hb
        (.snoc gh (firstApplicableSweepMove S hb hs).action
          (firstApplicableSweepMove S hb hs).legal)
        ((firstApplicableSweepMove S hb hs).nextState hs)
        (firings ++ (firstApplicableSweepMove S hb hs).firingLog)

structure SweepReplaySnapshot
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) {gp : Pos} (gh : History D (initialPos b) gp) where
  state : SweepState G gh
  firings : List Vertex
  replay : SweepReplay G hb gh state firings

def SweepReplaySnapshot.openingActivations
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (_snap : SweepReplaySnapshot G hb gh) : List Vertex :=
  gh.openingActivationRoots G

def SweepReplaySnapshot.postActivations
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (_snap : SweepReplaySnapshot G hb gh) : List Vertex :=
  gh.postActivationRoots G

def SweepReplaySnapshot.firedRoots
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh) : List Vertex :=
  snap.firings

def SweepReplayable
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) {gp : Pos}
    (gh : History D (initialPos b) gp) : Prop :=
  Nonempty (SweepReplaySnapshot G hb gh)

noncomputable def sweepStrategy
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) : Strategy Actor.shortener D (initialPos b) := by
  classical
  intro gp gh hs
  exact if hrep : SweepReplayable G hb gh then
    firstApplicableSweepAction (Classical.choice hrep).state hb hs
  else
    optimalShortener gh hs

theorem sweepStrategy_eq_firstApplicable
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (hrep : SweepReplayable G hb gh)
    (hs : actorAt D gp = some Actor.shortener) :
    sweepStrategy G hb gh hs =
      firstApplicableSweepAction (Classical.choice hrep).state hb hs := by
  classical
  simp only [sweepStrategy, dif_pos hrep]

theorem sweepReplayable_of_follows
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} (gh : History D (initialPos b) gp)
    (hf : FollowsShortenerStrategy (sweepStrategy G hb) gh) :
    SweepReplayable G hb gh := by
  induction gh with
  | root =>
      exact ⟨
        { state := SweepState.initial G
          firings := []
          replay := SweepReplay.root }
      ⟩
  | @snoc q h a ha ih =>
      rcases hf with ⟨hf, hchosen⟩
      have hrep : SweepReplayable G hb h := ih hf
      let snap := Classical.choice hrep
      by_cases hs : actorAt D q = some Actor.shortener
      · let m := firstApplicableSweepMove snap.state hb hs
        have haction : a = m.action := by
          have hfollow := hchosen hs
          have hstrategy :
              (sweepStrategy G hb :
                Strategy Actor.shortener D (initialPos b)) h hs =
                firstApplicableSweepAction
                  (Classical.choice hrep).state hb hs :=
            sweepStrategy_eq_firstApplicable hrep hs
          rw [hstrategy] at hfollow
          simpa [firstApplicableSweepAction, m, snap] using hfollow
        subst a
        have hlegal : ha = m.legal := Subsingleton.elim _ _
        cases hlegal
        exact ⟨
          { state := m.nextState hs
            firings := snap.firings ++ m.firingLog
            replay := SweepReplay.shortener snap.replay hs }
          ⟩
      · exact ⟨
          { state := snap.state.afterMaximizing hb a ha hs
            firings := snap.firings
            replay := SweepReplay.maximizing snap.replay ha hs }
          ⟩

end

end Erdos872R177
end

-- Module: Erdos872R177.SelectionAccounting
section
namespace Erdos872R177

open Finset

noncomputable section

theorem History.selectedVertices_not_live
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p) :
    ∀ x ∈ selectedVertices h.actions, x ∉ liveLegal D p.state := by
  induction h with
  | root => simp [History.actions, selectedVertices]
  | @snoc q h a ha ih =>
      intro x hx
      rw [History.actions, selectedVertices_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · intro hxLive
        exact ih x hx (liveLegal_step_subset_geometry D q a hxLive)
      · cases a with
        | erase U => simp [selectedVertices] at hx
        | pass => simp [selectedVertices] at hx
        | endOpening => simp [selectedVertices] at hx
        | select y =>
            simp [selectedVertices] at hx
            subst x
            rw [step_select_state]
            exact selected_not_liveLegal D q.state y

theorem History.selectedVertices_nodup
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p) :
    (selectedVertices h.actions).Nodup := by
  induction h with
  | root => simp [History.actions, selectedVertices]
  | @snoc q h a ha ih =>
      rw [History.actions, selectedVertices_append]
      cases a with
      | erase U => simpa [selectedVertices] using ih
      | pass => simpa [selectedVertices] using ih
      | endOpening => simpa [selectedVertices] using ih
      | select y =>
          change (selectedVertices h.actions ++ [y]).Nodup
          rw [List.nodup_append]
          refine ⟨ih, List.nodup_singleton y, ?_⟩
          intro x hx z hz hxz
          simp only [List.mem_singleton] at hz
          subst z
          subst x
          have hyLive : y ∈ liveLegal D q.state :=
            select_mem_liveLegal_of_legal ha
          exact h.selectedVertices_not_live y hx hyLive

theorem History.selectedVertices_subset_board
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p) :
    ∀ x ∈ selectedVertices h.actions, x ∈ D := by
  induction h with
  | root => simp [History.actions, selectedVertices]
  | @snoc q h a ha ih =>
      intro x hx
      rw [History.actions, selectedVertices_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · cases a with
        | erase U => simp [selectedVertices] at hx
        | pass => simp [selectedVertices] at hx
        | endOpening => simp [selectedVertices] at hx
        | select y =>
            simp [selectedVertices] at hx
            subst x
            exact (Finset.mem_filter.mp (select_mem_liveLegal_of_legal ha)).1

def outsideConeSelections (R : Finset Vertex) (N : ℕ) (as : List Action) :
    List Vertex :=
  (selectedVertices as).filter fun x => ∀ t ∈ R, x ∉ rootCone N t

theorem outsideConeSelections_nodup
    {D R : Finset Vertex} {N : ℕ} {start p : Pos}
    (h : History D start p) :
    (outsideConeSelections R N h.actions).Nodup := by
  exact h.selectedVertices_nodup.filter _

theorem outsideConeSelections_length_le_exceptional
    {D R : Finset Vertex} {N : ℕ} {start p : Pos}
    (G : SweepGeometry D R N) (h : History D start p) :
    (outsideConeSelections R N h.actions).length ≤ G.exceptional.card := by
  let xs := outsideConeSelections R N h.actions
  have hnodup : xs.Nodup := outsideConeSelections_nodup h
  have hsubset : xs.toFinset ⊆ G.exceptional := by
    intro x hx
    have hxList : x ∈ xs := by simpa [xs] using hx
    have hxData := List.mem_filter.mp hxList
    exact G.outside_all_cones_mem_exceptional
      (h.selectedVertices_subset_board x hxData.1)
      (of_decide_eq_true hxData.2)
  rw [← List.toFinset_card_of_nodup hnodup]
  exact Finset.card_le_card hsubset

def selectedConeVertices (N t : ℕ) (as : List Action) : List Vertex :=
  (selectedVertices as).filter fun x => x ∈ rootCone N t

theorem selectedConeVertices_length_eq_projected
    {N t : ℕ} {as : List Action}
    (hboard : ∀ x ∈ selectedVertices as, x ∈ board N) :
    (selectedConeVertices N t as).length =
      (projectedConeSelections t as).length := by
  induction as with
  | nil => simp [selectedConeVertices, selectedVertices,
      projectedConeSelections]
  | cons a as ih =>
      have htail : ∀ x ∈ selectedVertices as, x ∈ board N := by
        intro x hx
        exact hboard x (by cases a <;> simp [selectedVertices, hx])
      cases a with
      | erase U =>
          simpa [selectedConeVertices, selectedVertices,
            projectedConeSelections] using ih htail
      | pass =>
          simpa [selectedConeVertices, selectedVertices,
            projectedConeSelections] using ih htail
      | endOpening =>
          simpa [selectedConeVertices, selectedVertices,
            projectedConeSelections] using ih htail
      | select x =>
          have hxBoard : x ∈ board N := hboard x (by simp [selectedVertices])
          have hxPos : 0 < x := by
            exact (Finset.mem_Icc.mp hxBoard).1
          have hxLe : x ≤ N := (Finset.mem_Icc.mp hxBoard).2
          have hcone : x ∈ rootCone N t ↔ t ∣ x := by
            constructor
            · exact fun hx => (rootCone_mem_iff.mp hx).2.1
            · exact fun hx => rootCone_mem_iff.mpr ⟨hxPos, hx, hxLe⟩
          by_cases htx : t ∣ x
          · have hxCone : x ∈ rootCone N t := hcone.mpr htx
            simpa [selectedConeVertices, selectedVertices,
              projectedConeSelections, htx, hxCone] using ih htail
          · have hxCone : x ∉ rootCone N t := hcone.not.mpr htx
            simpa [selectedConeVertices, selectedVertices,
              projectedConeSelections, htx, hxCone] using ih htail

theorem selectedConeVertices_nodup
    {D : Finset Vertex} {start p : Pos} {N t : ℕ}
    (h : History D start p) :
    (selectedConeVertices N t h.actions).Nodup := by
  exact h.selectedVertices_nodup.filter _

theorem History.totalScore_le_three_classes
    {D R : Finset Vertex} {N : ℕ} {start p : Pos}
    (G : SweepGeometry D R N) (h : History D start p)
    (active fired : Finset Vertex)
    (hclass : ∀ x ∈ selectedVertices h.actions,
      (∃ t ∈ active, x ∈ rootCone N t) ∨
        x ∈ fired ∨ (∀ t ∈ R, x ∉ rootCone N t)) :
    h.totalScore ≤
      ∑ t ∈ active, (projectedConeSelections t h.actions).length +
        fired.card + (outsideConeSelections R N h.actions).length := by
  let S : Finset Vertex := (selectedVertices h.actions).toFinset
  let C : Vertex → Finset Vertex := fun t =>
    (selectedConeVertices N t h.actions).toFinset
  let O : Finset Vertex := (outsideConeSelections R N h.actions).toFinset
  have hsubset : S ⊆ active.biUnion C ∪ fired ∪ O := by
    intro x hx
    have hxList : x ∈ selectedVertices h.actions := by simpa [S] using hx
    rcases hclass x hxList with hcone | hfired | hout
    · rcases hcone with ⟨t, ht, hxt⟩
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨t, ht, ?_⟩
      change x ∈ (selectedConeVertices N t h.actions).toFinset
      rw [List.mem_toFinset]
      exact List.mem_filter.mpr ⟨hxList, decide_eq_true hxt⟩
    · exact Finset.mem_union_left O (Finset.mem_union_right _ hfired)
    · apply Finset.mem_union_right
      change x ∈ (outsideConeSelections R N h.actions).toFinset
      rw [List.mem_toFinset]
      exact List.mem_filter.mpr ⟨hxList, decide_eq_true hout⟩
  have hSCard : S.card = (selectedVertices h.actions).length := by
    change (selectedVertices h.actions).toFinset.card = _
    exact List.toFinset_card_of_nodup h.selectedVertices_nodup
  have hOCard : O.card = (outsideConeSelections R N h.actions).length := by
    change (outsideConeSelections R N h.actions).toFinset.card = _
    exact List.toFinset_card_of_nodup (outsideConeSelections_nodup h)
  have hboard : ∀ x ∈ selectedVertices h.actions, x ∈ board N := by
    intro x hx
    exact G.downset.1 (h.selectedVertices_subset_board x hx)
  have hCCard : ∀ t, (C t).card =
      (projectedConeSelections t h.actions).length := by
    intro t
    change (selectedConeVertices N t h.actions).toFinset.card = _
    rw [List.toFinset_card_of_nodup (selectedConeVertices_nodup h)]
    exact selectedConeVertices_length_eq_projected hboard
  have hcover := Finset.card_le_card hsubset
  have hunion₁ := Finset.card_union_le (active.biUnion C) fired
  have hunion₂ := Finset.card_union_le (active.biUnion C ∪ fired) O
  have hcones := Finset.card_biUnion_le (s := active) (t := C)
  rw [History.totalScore_eq_selectedVertices_length, ← hSCard]
  calc
    S.card ≤ (active.biUnion C ∪ fired ∪ O).card := hcover
    _ ≤ (active.biUnion C).card + fired.card + O.card := by omega
    _ ≤ (∑ t ∈ active, (C t).card) + fired.card + O.card := by
      omega
    _ = ∑ t ∈ active, (projectedConeSelections t h.actions).length +
        fired.card + (outsideConeSelections R N h.actions).length := by
      simp_rw [hCCard]
      rw [hOCard]

end

end Erdos872R177
end

-- Module: Erdos872R177.RootSweepLedger
section
namespace Erdos872R177

open Finset

noncomputable section

theorem SweepLogs.recordActivation_activated_nodup
    (L : SweepLogs) (phase : Phase) (t : Vertex)
    (hL : L.activated.Nodup) :
    (L.recordActivation phase t).activated.Nodup := by
  classical
  by_cases ht : t ∈ L.activated
  · simpa [SweepLogs.recordActivation, ht] using hL
  · have hto : t ∉ L.opening := by
      intro h
      exact ht (by simp [SweepLogs.activated, h])
    have htp : t ∉ L.post := by
      intro h
      exact ht (by simp [SweepLogs.activated, h])
    have hparts := List.nodup_append.mp hL
    cases phase with
    | opening r =>
        rw [SweepLogs.recordActivation, if_neg ht]
        change ((L.opening ++ [t]) ++ L.post).Nodup
        rw [List.nodup_append]
        refine ⟨List.nodup_append.mpr ⟨hparts.1, List.nodup_singleton t, ?_⟩,
          hparts.2.1, ?_⟩
        · intro a ha z hz haz
          simp only [List.mem_singleton] at hz
          subst z
          subst a
          exact hto ha
        · intro x hx y hy
          rcases List.mem_append.mp hx with hx | hx
          · exact hparts.2.2 x hx y hy
          · simp only [List.mem_singleton] at hx
            subst x
            intro hty
            subst y
            exact htp hy
    | regular who =>
        rw [SweepLogs.recordActivation, if_neg ht]
        change (L.opening ++ (L.post ++ [t])).Nodup
        rw [List.nodup_append]
        refine ⟨hparts.1, List.nodup_append.mpr
          ⟨hparts.2.1, List.nodup_singleton t, ?_⟩, ?_⟩
        · intro a ha z hz haz
          simp only [List.mem_singleton] at hz
          subst z
          subst a
          exact htp ha
        · intro x hx y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hparts.2.2 x hx y hy
          · simp only [List.mem_singleton] at hy
            subst y
            intro hxt
            subst x
            exact hto hx

theorem History.sweepLogs_activated_nodup
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) :
    (gh.sweepLogs G).activated.Nodup := by
  classical
  induction gh with
  | root => simp [History.sweepLogs, SweepLogs.activated]
  | @snoc q h a ha ih =>
      simp only [History.sweepLogs]
      cases hactor : actorAt D q with
      | none => simpa [hactor] using ih
      | some who =>
          cases who with
          | eraser => simpa [hactor] using ih
          | shortener =>
              cases a with
              | erase U => simpa [hactor] using ih
              | pass => simpa [hactor] using ih
              | endOpening => simpa [hactor] using ih
              | select x =>
                  simp only [hactor]
                  by_cases hx : x ∈ R
                  · rw [if_pos hx]
                    unfold SweepLogs.recordShortenerRootSelection
                    split <;> simpa [SweepLogs.activated] using ih
                  · rw [if_neg hx]
                    exact ih
          | prolonger =>
              cases a with
              | erase U => simpa [hactor] using ih
              | pass => simpa [hactor] using ih
              | endOpening => simpa [hactor] using ih
              | select x =>
                  simp only [hactor]
                  cases hroot : rootOfVertex? R N x with
                  | none => simpa [hroot] using ih
                  | some t =>
                      simpa [hroot] using
                        SweepLogs.recordActivation_activated_nodup
                          (h.sweepLogs G) q.phase t ih

theorem History.mem_sweepLogs_activated_iff
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p)
    {t : Vertex} (ht : t ∈ R) :
    t ∈ (gh.sweepLogs G).activated ↔ RootActivated (N := N) gh t := by
  classical
  induction gh with
  | root =>
      simp [History.sweepLogs, SweepLogs.activated, RootActivated,
        History.scheduledActions, scheduledSelectedVertices]
  | @snoc q h a ha ih =>
      simp only [History.sweepLogs]
      cases hactor : actorAt D q with
      | none =>
          cases a <;> simp [hactor, ih, rootActivated_snoc_erase,
            rootActivated_snoc_pass, rootActivated_snoc_endOpening,
            rootActivated_snoc_select]
      | some who =>
          cases who with
          | eraser =>
              cases a <;> simp [hactor, ih, rootActivated_snoc_erase,
                rootActivated_snoc_pass, rootActivated_snoc_endOpening,
                rootActivated_snoc_select]
          | shortener =>
              cases a with
              | erase U => simp [hactor, ih]
              | pass => simp [hactor, ih]
              | endOpening => simp [hactor, ih]
              | select x =>
                  simp only [hactor]
                  by_cases hx : x ∈ R
                  · rw [if_pos hx]
                    have hact :
                        RootActivated (N := N)
                            (.snoc h (Action.select x) ha) t ↔
                          RootActivated (N := N) h t := by
                      rw [rootActivated_snoc_select]
                      simp [hactor]
                    unfold SweepLogs.recordShortenerRootSelection
                    split <;> simpa [SweepLogs.activated, hact] using ih
                  · rw [if_neg hx, rootActivated_snoc_select]
                    simpa [hactor] using ih
          | prolonger =>
              cases a with
              | erase U => simp [hactor, ih]
              | pass => simp [hactor, ih]
              | endOpening => simp [hactor, ih]
              | select x =>
                  simp only [hactor]
                  cases hroot : rootOfVertex? R N x with
                  | none =>
                      have hxout : x ∉ rootCone N t := by
                        intro hxt
                        have heq := G.rootOfVertex?_eq ht hxt
                        rw [hroot] at heq
                        contradiction
                      change t ∈ (h.sweepLogs G).activated ↔
                        RootActivated (N := N)
                          (.snoc h (Action.select x) ha) t
                      rw [rootActivated_snoc_select]
                      simpa [hactor, hxout] using ih
                  | some s =>
                      have hs := rootOfVertex?_mem hroot
                      have hcone : x ∈ rootCone N t ↔ t = s := by
                        constructor
                        · intro hxt
                          exact G.root_eq_of_mem_cones ht hs.1 hxt hs.2
                        · rintro rfl
                          exact hs.2
                      change t ∈
                          ((h.sweepLogs G).recordActivation q.phase s).activated ↔
                        RootActivated (N := N)
                          (.snoc h (Action.select x) ha) t
                      rw [SweepLogs.mem_activated_recordActivation,
                        rootActivated_snoc_select]
                      simpa [hactor, hcone] using or_congr ih Iff.rfl

theorem History.openingSelections_le
    {D : Finset Vertex} {b : ℕ} {p : Pos}
    (gh : History D (initialPos b) p) :
    gh.openingSelections ≤ b := by
  induction gh with
  | root => simp [History.openingSelections]
  | @snoc q h a ha ih =>
      cases a with
      | erase U => simpa [History.openingSelections, openingSelectionIncrement] using ih
      | pass => simpa [History.openingSelections, openingSelectionIncrement] using ih
      | endOpening => simpa [History.openingSelections, openingSelectionIncrement] using ih
      | select x =>
          cases hphase : q.phase with
          | regular who =>
              simpa [History.openingSelections, openingSelectionIncrement, hphase] using ih
          | opening r =>
              have hacct := h.opening_accounting hphase
              have hr : 0 < r := by
                cases r with
                | zero => exact False.elim (select_not_legal_at_opening_zero hphase ha)
                | succ r => omega
              simp [History.openingSelections, openingSelectionIncrement, hphase]
              omega

theorem SweepLogs.recordActivation_opening_length_le
    (L : SweepLogs) (phase : Phase) (t : Vertex) :
    (L.recordActivation phase t).opening.length ≤
      L.opening.length +
        match phase with
        | .opening _ => 1
        | .regular _ => 0 := by
  classical
  by_cases ht : t ∈ L.activated
  · simp [SweepLogs.recordActivation, ht]
  · cases phase <;> simp [SweepLogs.recordActivation, ht]

theorem History.sweepLogs_opening_length_le_openingSelections
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) :
    (gh.sweepLogs G).opening.length ≤ gh.openingSelections := by
  classical
  induction gh with
  | root => simp [History.sweepLogs, History.openingSelections]
  | @snoc q h a ha ih =>
      cases a with
      | erase U =>
          simpa [History.sweepLogs, History.openingSelections,
            openingSelectionIncrement] using ih
      | pass =>
          simpa [History.sweepLogs, History.openingSelections,
            openingSelectionIncrement] using ih
      | endOpening =>
          simpa [History.sweepLogs, History.openingSelections,
            openingSelectionIncrement] using ih
      | select x =>
          cases hphase : q.phase with
          | opening r =>
              have hstep :
                  ((History.snoc h (Action.select x) ha).sweepLogs G).opening.length ≤
                    (h.sweepLogs G).opening.length + 1 := by
                simp only [History.sweepLogs]
                cases hactor : actorAt D q with
                | none => simp [hactor]
                | some who =>
                    cases who with
                    | eraser => simp [hactor]
                    | shortener =>
                        simp only [hactor]
                        by_cases hx : x ∈ R
                        · rw [if_pos hx]
                          unfold SweepLogs.recordShortenerRootSelection
                          split <;> simp
                        · simp [hx]
                    | prolonger =>
                        simp only [hactor]
                        cases hroot : rootOfVertex? R N x with
                        | none => simp [hroot]
                        | some t =>
                            simpa [hroot, hphase] using
                              SweepLogs.recordActivation_opening_length_le
                                (h.sweepLogs G) q.phase t
              simp [History.openingSelections, openingSelectionIncrement, hphase]
              omega
          | regular who =>
              have hstep :
                  ((History.snoc h (Action.select x) ha).sweepLogs G).opening.length =
                    (h.sweepLogs G).opening.length := by
                simp only [History.sweepLogs]
                cases hactor : actorAt D q with
                | none => simp [hactor]
                | some actor =>
                    cases actor with
                    | eraser => simp [hactor]
                    | shortener =>
                        simp only [hactor]
                        by_cases hx : x ∈ R
                        · rw [if_pos hx]
                          unfold SweepLogs.recordShortenerRootSelection
                          split <;> simp
                        · simp [hx]
                    | prolonger =>
                        simp only [hactor]
                        cases hroot : rootOfVertex? R N x with
                        | none => simp [hroot]
                        | some t =>
                            by_cases ht : t ∈ (h.sweepLogs G).activated <;>
                              simp [hroot, SweepLogs.recordActivation, ht,
                                hphase]
              simp [History.openingSelections, openingSelectionIncrement, hphase,
                hstep]
              exact ih

theorem History.sweepLogs_opening_length_le
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {p : Pos} (gh : History D (initialPos b) p) :
    (gh.sweepLogs G).opening.length ≤ b :=
  (gh.sweepLogs_opening_length_le_openingSelections G).trans
    gh.openingSelections_le

theorem rootActivated_mono_snoc
    {D : Finset Vertex} {N b : ℕ} {gp : Pos}
    {gh : History D (initialPos b) gp} {a : Action}
    (ha : a ∈ legalActions D gp) {t : Vertex}
    (hactive : RootActivated (N := N) gh t) :
    RootActivated (N := N) (.snoc gh a ha) t := by
  cases a with
  | erase U => exact (rootActivated_snoc_erase ha t).2 hactive
  | pass => exact (rootActivated_snoc_pass ha t).2 hactive
  | endOpening => exact (rootActivated_snoc_endOpening ha t).2 hactive
  | select x => exact (rootActivated_snoc_select ha).2 (Or.inl hactive)

def LiveUnactivatedCone
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp) (t : Vertex) : Prop :=
  t ∈ R ∧ ¬RootActivated (N := N) gh t ∧
    ∃ x, x ∈ liveLegal D gp.state ∧ x ∈ rootCone N t

theorem LiveUnactivatedCone.before_snoc
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp} {a : Action}
    (ha : a ∈ legalActions D gp) {t : Vertex}
    (hnew : LiveUnactivatedCone G (.snoc gh a ha) t) :
    LiveUnactivatedCone G gh t := by
  rcases hnew with ⟨ht, hnot, x, hxLive, hxCone⟩
  refine ⟨ht, ?_, x, liveLegal_step_subset_geometry D gp a hxLive, hxCone⟩
  intro hactive
  exact hnot (rootActivated_mono_snoc ha hactive)

theorem SweepReplay.firings_mem_roots
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ∀ t ∈ firings, t ∈ R := by
  induction replay with
  | root => simp
  | maximizing prev ha hnot ih => exact ih
  | @shortener gp gh S firings prev hs ih =>
      let m := firstApplicableSweepMove S hb hs
      change ∀ t ∈ firings ++ m.firingLog, t ∈ R
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ih t ht
      · cases hm : m with
        | inside s x hsR hsnot active hx legal update terminalOther =>
            simp [SweepMove.firingLog, hm] at ht
        | exceptional x hx hout legal terminalAll =>
            simp [SweepMove.firingLog, hm] at ht
        | fire s hsR hunprocessed legal terminalAll dominates =>
            simp [SweepMove.firingLog, hm] at ht
            simpa [ht] using hsR

theorem SweepReplay.firings_mem_selected
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ∀ t ∈ firings, t ∈ selectedVertices gh.actions := by
  induction replay with
  | root => simp [History.actions]
  | @maximizing gp gh S firings prev a ha hnot ih =>
      intro t ht
      rw [History.actions, selectedVertices_append]
      exact List.mem_append_left _ (ih t ht)
  | @shortener gp gh S firings prev hs ih =>
      let m := firstApplicableSweepMove S hb hs
      change ∀ t ∈ firings ++ m.firingLog,
        t ∈ selectedVertices
          (History.snoc gh m.action m.legal).actions
      intro t ht
      rw [History.actions, selectedVertices_append]
      rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_left _ (ih t ht)
      · cases hm : m with
        | inside s x hsR hsnot active hx legal update terminalOther =>
            simp [SweepMove.firingLog, hm] at ht
        | exceptional x hx hout legal terminalAll =>
            simp [SweepMove.firingLog, hm] at ht
        | fire s hsR hunprocessed legal terminalAll dominates =>
            simp [SweepMove.firingLog, hm] at ht
            subst t
            simp [SweepMove.action, hm, selectedVertices]

theorem SweepReplay.firings_nodup
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) : firings.Nodup := by
  induction replay with
  | root => simp
  | maximizing prev ha hnot ih => exact ih
  | @shortener gp gh S firings prev hs ih =>
      let m := firstApplicableSweepMove S hb hs
      change (firings ++ m.firingLog).Nodup
      cases hm : m with
      | inside s x hsR hsnot active hx legal update terminalOther =>
          simpa [SweepMove.firingLog, hm] using ih
      | exceptional x hx hout legal terminalAll =>
          simpa [SweepMove.firingLog, hm] using ih
      | fire s hsR hunprocessed legal terminalAll dominates =>
          have hsLive : s ∈ liveLegal D gp.state :=
            select_mem_liveLegal_of_legal legal
          have hsFresh : s ∉ firings := by
            intro hsOld
            exact gh.selectedVertices_not_live s
              (prev.firings_mem_selected s hsOld) hsLive
          rw [SweepMove.firingLog, List.nodup_append]
          refine ⟨ih, List.nodup_singleton s, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst y
          subst x
          exact hsFresh hx

def TailPairing.empty (N : ℕ) (fired : Finset Vertex) :
    TailPairing N [] fired where
  pair := fun _ => 0
  pair_mem := by simp
  pair_injective := by simp
  weight_le := by simp

def TailPairing.singleton (N t : ℕ) (fired : Finset Vertex) :
    TailPairing N [t] fired where
  pair := fun _ => 0
  pair_mem := by simp
  pair_injective := by simp
  weight_le := by simp

noncomputable def TailPairing.snoc_of_nonempty
    {N : ℕ} {post : List Vertex} {fired : Finset Vertex}
    (P : TailPairing N post fired) (hpost : post ≠ [])
    {t r : Vertex} (htnew : t ∉ post)
    (hr : r ∈ fired)
    (hrfresh : ∀ {u}, u ∈ post.tail → P.pair u ≠ r)
    (hweight : rootWeight N t ≤ rootWeight N r) :
    TailPairing N (post ++ [t]) fired := by
  have htail : (post ++ [t]).tail = post.tail ++ [t] := by
    cases post with
    | nil => contradiction
    | cons a rest => simp
  let pair' : Vertex → Vertex := fun u => if u = t then r else P.pair u
  refine
    { pair := pair'
      pair_mem := ?_
      pair_injective := ?_
      weight_le := ?_ }
  · intro u hu
    rw [htail] at hu
    rcases List.mem_append.mp hu with hu | hu
    · have hut : u ≠ t := by
        intro hut
        subst u
        exact htnew (List.tail_subset post hu)
      simpa [pair', hut] using P.pair_mem hu
    · simp only [List.mem_singleton] at hu
      subst u
      simpa [pair'] using hr
  · intro u hu v hv heq
    have huList : u ∈ (post ++ [t]).tail :=
      List.mem_toFinset.mp hu
    have hvList : v ∈ (post ++ [t]).tail :=
      List.mem_toFinset.mp hv
    rw [htail] at huList hvList
    rcases List.mem_append.mp huList with huOld | huNew
    · have hut : u ≠ t := by
          intro hut
          subst u
          exact htnew (List.tail_subset post huOld)
      rcases List.mem_append.mp hvList with hvOld | hvNew
      · have hvt : v ≠ t := by
            intro hvt
            subst v
            exact htnew (List.tail_subset post hvOld)
        have heqOld : P.pair u = P.pair v := by
          simpa [pair', hut, hvt] using heq
        exact P.pair_injective (by simpa using huOld)
          (by simpa using hvOld) heqOld
      · simp only [List.mem_singleton] at hvNew
        subst v
        have : P.pair u = r := by simpa [pair', hut] using heq
        exact False.elim (hrfresh huOld this)
    · simp only [List.mem_singleton] at huNew
      subst u
      rcases List.mem_append.mp hvList with hvOld | hvNew
      · have hvt : v ≠ t := by
          intro hvt
          subst v
          exact htnew (List.tail_subset post hvOld)
        have : P.pair v = r := by
          have h := heq.symm
          simpa [pair', hvt] using h
        exact False.elim (hrfresh hvOld this)
      · simp only [List.mem_singleton] at hvNew
        exact hvNew.symm
  · intro u hu
    rw [htail] at hu
    rcases List.mem_append.mp hu with hu | hu
    · have hut : u ≠ t := by
        intro hut
        subst u
        exact htnew (List.tail_subset post hu)
      simpa [pair', hut] using P.weight_le hu
    · simp only [List.mem_singleton] at hu
      subst u
      simpa [pair'] using hweight

def TailPairing.widen
    {N : ℕ} {post : List Vertex} {fired fired' : Finset Vertex}
    (P : TailPairing N post fired) (hsub : fired ⊆ fired') :
    TailPairing N post fired' where
  pair := P.pair
  pair_mem := fun ht => hsub (P.pair_mem ht)
  pair_injective := P.pair_injective
  weight_le := P.weight_le

def TailPairing.castPost
    {N : ℕ} {post post' : List Vertex} {fired : Finset Vertex}
    (P : TailPairing N post fired) (h : post = post') :
    TailPairing N post' fired := h ▸ P

@[simp] theorem TailPairing.castPost_pair
    {N : ℕ} {post post' : List Vertex} {fired : Finset Vertex}
    (P : TailPairing N post fired) (h : post = post') :
    (P.castPost h).pair = P.pair := by
  subst post'
  rfl

structure SweepCredit
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp)
    (firings : List Vertex)
    (P : TailPairing N (gh.sweepLogs G).post firings.toFinset) where
  root : Vertex
  root_mem : root ∈ firings.toFinset
  root_fresh : ∀ {t}, t ∈ (gh.sweepLogs G).post.tail → P.pair t ≠ root
  dominates : ∀ {t}, LiveUnactivatedCone G gh t →
    rootWeight N t ≤ rootWeight N root

def SweepCredit.after_snoc
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {firings : List Vertex}
    {P : TailPairing N (gh.sweepLogs G).post firings.toFinset}
    (C : SweepCredit G gh firings P)
    {a : Action} (ha : a ∈ legalActions D gp)
    (hpost : ((History.snoc gh a ha).sweepLogs G).post =
      (gh.sweepLogs G).post) :
    SweepCredit G (.snoc gh a ha) firings (P.castPost hpost.symm) where
  root := C.root
  root_mem := C.root_mem
  root_fresh := by
    intro t ht
    have htOld : t ∈ (gh.sweepLogs G).post.tail := by
      rwa [← hpost]
    simpa only [TailPairing.castPost_pair] using C.root_fresh htOld
  dominates := by
    intro t ht
    exact C.dominates (ht.before_snoc ha)

@[simp] theorem SweepLogs.recordShortenerRootSelection_post
    (L : SweepLogs) (t : Vertex) :
    (L.recordShortenerRootSelection t).post = L.post := by
  classical
  unfold SweepLogs.recordShortenerRootSelection
  split <;> rfl

noncomputable def SweepCredit.of_fire
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings)
    (P : TailPairing N (gh.sweepLogs G).post firings.toFinset)
    (r : Vertex) (hr : r ∈ R) (hunprocessed : S.isUnprocessed r)
    (legal : Action.select r ∈ legalActions D gp)
    (hactor : actorAt D gp = some Actor.shortener)
    (dominates : ∀ s ∈ rootSweepCandidates S,
      rootWeight N s ≤ rootWeight N r) :
    Σ P' : TailPairing N
        (((History.snoc gh (Action.select r) legal).sweepLogs G).post)
        (firings ++ [r]).toFinset,
      SweepCredit G (.snoc gh (Action.select r) legal) (firings ++ [r]) P' := by
  classical
  let P' := P.widen (show firings.toFinset ⊆ (firings ++ [r]).toFinset by
    intro s hs
    apply List.mem_toFinset.mpr
    exact List.mem_append_left [r] (List.mem_toFinset.mp hs))
  have hrLive : r ∈ liveLegal D gp.state :=
    select_mem_liveLegal_of_legal legal
  have hrOld : r ∉ firings := by
    intro hrf
    exact gh.selectedVertices_not_live r
      (replay.firings_mem_selected r hrf) hrLive
  have hpost :
      ((History.snoc gh (Action.select r) legal).sweepLogs G).post =
        (gh.sweepLogs G).post := by
    simp only [History.sweepLogs, hactor]
    by_cases hrR : r ∈ R
    · rw [if_pos hrR]
      exact SweepLogs.recordShortenerRootSelection_post _ _
    · rw [if_neg hrR]
  let Pcast := P'.castPost hpost.symm
  refine ⟨Pcast, ?_⟩
  refine
    { root := r
      root_mem := by simp
      root_fresh := ?_
      dominates := ?_ }
  · intro t ht
    have htOld : t ∈ (gh.sweepLogs G).post.tail := by
      rwa [← hpost]
    have hpairOld : P.pair t ∈ firings.toFinset := P.pair_mem htOld
    have hpairNe : P.pair t ≠ r := by
      intro heq
      apply hrOld
      exact List.mem_toFinset.mp (heq ▸ hpairOld)
    simpa [Pcast, P', TailPairing.widen] using hpairNe
  · intro t ht
    have htOld := ht.before_snoc legal
    rcases htOld with ⟨htR, htInactive, x, hxLive, hxCone⟩
    have htNotFired : t ∉ S.fired := by
      intro htf
      exact S.fired_cone_dead htf hxCone hxLive
    have hrunInactive : ¬(S.runtime t htR htNotFired).activated :=
      (S.activated_exact t htR htNotFired).not.mpr htInactive
    have htLive : t ∈ liveLegal D gp.state :=
      S.dormant_root_live_of_cone_live htR htNotFired hrunInactive
        hxLive hxCone
    apply dominates t
    rw [rootSweepCandidates, Finset.mem_filter]
    exact ⟨htR, ⟨⟨htR, htNotFired, hrunInactive⟩, htLive⟩⟩

theorem no_liveUnactivatedCone_of_no_root
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) (hnoRoot : ¬RootSweepAvailable S) :
    ∀ t, ¬LiveUnactivatedCone G gh t := by
  classical
  intro t ht
  rcases ht with ⟨htR, htInactive, x, hxLive, hxCone⟩
  have htNotFired : t ∉ S.fired := by
    intro htf
    exact S.fired_cone_dead htf hxCone hxLive
  have hrunInactive : ¬(S.runtime t htR htNotFired).activated :=
    (S.activated_exact t htR htNotFired).not.mpr htInactive
  have htLive : t ∈ liveLegal D gp.state :=
    S.dormant_root_live_of_cone_live htR htNotFired hrunInactive
      hxLive hxCone
  apply hnoRoot
  refine ⟨t, ?_⟩
  rw [rootSweepCandidates, Finset.mem_filter]
  exact ⟨htR, ⟨⟨htR, htNotFired, hrunInactive⟩, htLive⟩⟩

inductive LedgerMode
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp)
    (S : SweepState G gh) (firings : List Vertex)
    (P : TailPairing N (gh.sweepLogs G).post firings.toFinset) : Type
  | head (hpost : (gh.sweepLogs G).post = []) :
      LedgerMode G gh S firings P
  | awaiting
      (hpost : (gh.sweepLogs G).post ≠ [])
      (hphase : gp.phase = Phase.regular Player.shortener)
      (hnoDue : ¬DueMoveAvailable S) :
      LedgerMode G gh S firings P
  | credit (credit : SweepCredit G gh firings P) :
      LedgerMode G gh S firings P
  | closed (closed : ∀ t, ¬LiveUnactivatedCone G gh t) :
      LedgerMode G gh S firings P

structure ReplayLedger
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    {gp : Pos} (gh : History D (initialPos b) gp)
    (S : SweepState G gh) (firings : List Vertex) where
  pairing : TailPairing N (gh.sweepLogs G).post firings.toFinset
  mode : LedgerMode G gh S firings pairing

def LedgerMode.closed_after_snoc
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (hclosed : ∀ t, ¬LiveUnactivatedCone G gh t)
    {a : Action} (ha : a ∈ legalActions D gp) :
    ∀ t, ¬LiveUnactivatedCone G (.snoc gh a ha) t := by
  intro t ht
  exact hclosed t (ht.before_snoc ha)

theorem DueMoveAvailable.before_erase
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (S : SweepState G gh) {U : Finset Vertex}
    (ha : Action.erase U ∈ legalActions D gp)
    (hdue : DueMoveAvailable (S.afterErase ha)) : DueMoveAvailable S := by
  rcases hdue with ⟨w⟩
  rcases w with ⟨t, ht, hnot, hdue, hnonempty⟩
  refine ⟨⟨t, ht, hnot, ?_, ?_⟩⟩
  · simpa [SweepState.afterErase, RootLocal.afterErase,
      RootLocal.responseDue] using hdue
  · rcases hnonempty with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    let L := S.runtime t ht hnot
    change q ∈ effectiveLocalLive (Erdos872.quotientCone D N t)
      L.localEnd (L.pending ++ [Erdos872.quotientCone U N t]) at hq
    change q ∈ effectiveLocalLive (Erdos872.quotientCone D N t)
      L.localEnd L.pending
    unfold effectiveLocalLive at hq ⊢
    rw [unionAll_append_singleton] at hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqLive, hqNot⟩
    exact Finset.mem_sdiff.mpr ⟨hqLive, fun hqOld =>
      hqNot (Finset.mem_union_left _ hqOld)⟩

theorem legal_action_eq_erase_of_shortener_phase
    {D : Finset Vertex} {gp : Pos} {a : Action}
    (hphase : gp.phase = Phase.regular Player.shortener)
    (ha : a ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener) :
    ∃ U, a = Action.erase U := by
  have hlive : liveLegal D gp.state ≠ ∅ := by
    intro hempty
    unfold legalActions at ha
    rw [if_pos hempty] at ha
    simp at ha
  have hstage : gp.stage = Stage.beforeErase := by
    cases hs : gp.stage with
    | beforeErase => rfl
    | actorAction =>
        exact False.elim (hnotS (by
          simp [actorAt, hlive, hs, hphase]))
  unfold legalActions at ha
  rw [if_neg hlive, hstage] at ha
  rcases Finset.mem_image.mp ha with ⟨U, hU, hUa⟩
  exact ⟨U, hUa.symm⟩

noncomputable def ReplayLedger.afterMaximizing_samePost
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (L : ReplayLedger G gh S firings)
    {a : Action} (ha : a ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hpost : ((History.snoc gh a ha).sweepLogs G).post =
      (gh.sweepLogs G).post) :
    ReplayLedger G (.snoc gh a ha)
      (S.afterMaximizing hb a ha hnotS) firings := by
  let P' := L.pairing.castPost hpost.symm
  refine ⟨P', ?_⟩
  cases L.mode with
  | head hnil =>
      apply LedgerMode.head
      rw [hpost]
      exact hnil
  | credit C =>
      exact LedgerMode.credit (C.after_snoc ha hpost)
  | closed hclosed =>
      exact LedgerMode.closed (LedgerMode.closed_after_snoc hclosed ha)
  | awaiting hne hphase hnoDue =>
      cases a with
      | erase U =>
          apply LedgerMode.awaiting
          · rwa [hpost]
          · simpa [step] using hphase
          · intro hdue
            apply hnoDue
            apply DueMoveAvailable.before_erase S ha
            simpa [SweepState.afterMaximizing] using hdue
      | select x =>
          let hex := legal_action_eq_erase_of_shortener_phase hphase ha hnotS
          exact False.elim (Action.noConfusion (Classical.choose_spec hex))
      | pass =>
          let hex := legal_action_eq_erase_of_shortener_phase hphase ha hnotS
          exact False.elim (Action.noConfusion (Classical.choose_spec hex))
      | endOpening =>
          let hex := legal_action_eq_erase_of_shortener_phase hphase ha hnotS
          exact False.elim (Action.noConfusion (Classical.choose_spec hex))

noncomputable def ReplayLedger.afterShortener
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings)
    (L : ReplayLedger G gh S firings)
    (hs : actorAt D gp = some Actor.shortener) :
    ReplayLedger G
      (.snoc gh (firstApplicableSweepMove S hb hs).action
        (firstApplicableSweepMove S hb hs).legal)
      ((firstApplicableSweepMove S hb hs).nextState hs)
      (firings ++ (firstApplicableSweepMove S hb hs).firingLog) := by
  classical
  let m := firstApplicableSweepMove S hb hs
  change ReplayLedger G (.snoc gh m.action m.legal) (m.nextState hs)
    (firings ++ m.firingLog)
  cases hm : m with
  | fire r hr hunprocessed legal terminalAll dominates =>
      let ext := SweepCredit.of_fire replay L.pairing r hr hunprocessed
        legal hs dominates
      exact
        { pairing := ext.1
          mode := LedgerMode.credit ext.2 }
  | inside t x ht hnot active hx legal update terminalOther =>
      simp only [SweepMove.action, SweepMove.legal, SweepMove.firingLog,
        List.append_nil]
      have hpost :
          ((History.snoc gh (Action.select x) legal).sweepLogs G).post =
            (gh.sweepLogs G).post := by
        simp only [History.sweepLogs, hs]
        by_cases hxR : x ∈ R
        · rw [if_pos hxR]
          exact SweepLogs.recordShortenerRootSelection_post _ _
        · rw [if_neg hxR]
      let P' := L.pairing.castPost hpost.symm
      refine ⟨P', ?_⟩
      cases L.mode with
      | head hnil =>
          apply LedgerMode.head
          rwa [hpost]
      | credit C =>
          exact LedgerMode.credit (C.after_snoc legal hpost)
      | closed hclosed =>
          exact LedgerMode.closed (LedgerMode.closed_after_snoc hclosed legal)
      | awaiting hne hphase hnoDue =>
          have hnoFire :
              (firstApplicableSweepMove S hb hs).firingLog = [] := by
            simpa [m, hm, SweepMove.firingLog]
          have hnoRoot :=
            firstApplicableSweepMove_no_root_of_no_due_of_no_firing
              S hb hs hnoDue hnoFire
          exact LedgerMode.closed
            (LedgerMode.closed_after_snoc
              (no_liveUnactivatedCone_of_no_root S hnoRoot) legal)
  | exceptional x hx hout legal terminalAll =>
      simp only [SweepMove.action, SweepMove.legal, SweepMove.firingLog,
        List.append_nil]
      have hpost :
          ((History.snoc gh (Action.select x) legal).sweepLogs G).post =
            (gh.sweepLogs G).post := by
        simp only [History.sweepLogs, hs]
        by_cases hxR : x ∈ R
        · rw [if_pos hxR]
          exact SweepLogs.recordShortenerRootSelection_post _ _
        · rw [if_neg hxR]
      let P' := L.pairing.castPost hpost.symm
      refine ⟨P', ?_⟩
      cases L.mode with
      | head hnil =>
          apply LedgerMode.head
          rwa [hpost]
      | credit C =>
          exact LedgerMode.credit (C.after_snoc legal hpost)
      | closed hclosed =>
          exact LedgerMode.closed (LedgerMode.closed_after_snoc hclosed legal)
      | awaiting hne hphase hnoDue =>
          have hnoFire :
              (firstApplicableSweepMove S hb hs).firingLog = [] := by
            simpa [m, hm, SweepMove.firingLog]
          have hnoRoot :=
            firstApplicableSweepMove_no_root_of_no_due_of_no_firing
              S hb hs hnoDue hnoFire
          exact LedgerMode.closed
            (LedgerMode.closed_after_snoc
              (no_liveUnactivatedCone_of_no_root S hnoRoot) legal)

private theorem actor_prolonger_of_legal_select_not_shortener_ledger
    {D : Finset Vertex} {p : Pos} {x : Vertex}
    (ha : Action.select x ∈ legalActions D p)
    (hnotS : actorAt D p ≠ some Actor.shortener) :
    actorAt D p = some Actor.prolonger := by
  have hlive : liveLegal D p.state ≠ ∅ := by
    intro hempty
    unfold legalActions at ha
    rw [if_pos hempty] at ha
    simp at ha
  unfold legalActions at ha
  rw [if_neg hlive] at ha
  cases hstage : p.stage with
  | beforeErase => simp [hstage, erasureActions] at ha
  | actorAction =>
      cases hphase : p.phase with
      | opening r => simp [actorAt, hlive, hstage, hphase]
      | regular who =>
          cases who with
          | prolonger => simp [actorAt, hlive, hstage, hphase]
          | shortener =>
              exact False.elim (hnotS (by
                simp [actorAt, hlive, hstage, hphase]))

noncomputable def ReplayLedger.afterFreshPostActivation
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (L : ReplayLedger G gh S firings)
    {x t : Vertex} (ha : Action.select x ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hroot : rootOfVertex? R N x = some t)
    (hphase : gp.phase = Phase.regular Player.prolonger)
    (hfresh : ¬RootActivated (N := N) gh t)
    (hnoDueNext : ¬DueMoveAvailable
      (S.afterMaximizing hb (Action.select x) ha hnotS)) :
    ReplayLedger G (.snoc gh (Action.select x) ha)
      (S.afterMaximizing hb (Action.select x) ha hnotS) firings := by
  classical
  have hactor : actorAt D gp = some Actor.prolonger :=
    actor_prolonger_of_legal_select_not_shortener_ledger ha hnotS
  have htData := rootOfVertex?_mem hroot
  have htR : t ∈ R := htData.1
  have hxCone : x ∈ rootCone N t := htData.2
  have hxLive : x ∈ liveLegal D gp.state :=
    select_mem_liveLegal_of_legal ha
  have htNotLog : t ∉ (gh.sweepLogs G).activated := by
    intro htLog
    exact hfresh ((gh.mem_sweepLogs_activated_iff G htR).mp htLog)
  have htNewPost : t ∉ (gh.sweepLogs G).post := by
    intro htPost
    exact htNotLog (by simp [SweepLogs.activated, htPost])
  have hpost :
      ((History.snoc gh (Action.select x) ha).sweepLogs G).post =
        (gh.sweepLogs G).post ++ [t] := by
    simp [History.sweepLogs, hactor, hroot, SweepLogs.recordActivation,
      htNotLog, hphase]
  have htLiveUnactivated : LiveUnactivatedCone G gh t :=
    ⟨htR, hfresh, x, hxLive, hxCone⟩
  have hphaseNext :
      (step D gp (Action.select x)).phase =
        Phase.regular Player.shortener := by
    simp [step, hphase]
  cases L.mode with
  | head hnil =>
      let P' := TailPairing.singleton N t firings.toFinset
      have hpostSingleton :
          ((History.snoc gh (Action.select x) ha).sweepLogs G).post = [t] := by
        rw [hpost, hnil]
        simp
      let Pcast := P'.castPost hpostSingleton.symm
      refine ⟨Pcast, LedgerMode.awaiting ?_ hphaseNext hnoDueNext⟩
      rw [hpostSingleton]
      simp
  | awaiting hne hphaseOld hnoDue =>
      exact False.elim (by simpa [hphase] using hphaseOld)
  | closed hclosed =>
      exact False.elim (hclosed t htLiveUnactivated)
  | credit C =>
      by_cases hnil : (gh.sweepLogs G).post = []
      · let P' := TailPairing.singleton N t firings.toFinset
        have hpostSingleton :
            ((History.snoc gh (Action.select x) ha).sweepLogs G).post = [t] := by
          rw [hpost, hnil]
          simp
        let Pcast := P'.castPost hpostSingleton.symm
        let C' : SweepCredit G (.snoc gh (Action.select x) ha) firings Pcast :=
          { root := C.root
            root_mem := C.root_mem
            root_fresh := by
              intro s hs
              rw [hpostSingleton] at hs
              simp at hs
            dominates := by
              intro s hs
              exact C.dominates (hs.before_snoc ha) }
        exact ⟨Pcast, LedgerMode.credit C'⟩
      · have hweight : rootWeight N t ≤ rootWeight N C.root :=
          C.dominates htLiveUnactivated
        let P' := L.pairing.snoc_of_nonempty hnil htNewPost C.root_mem
          C.root_fresh hweight
        let Pcast := P'.castPost hpost.symm
        refine ⟨Pcast, LedgerMode.awaiting ?_ hphaseNext hnoDueNext⟩
        rw [hpost]
        intro hnil'
        have htMem : t ∈ (gh.sweepLogs G).post ++ [t] := by simp
        rw [hnil'] at htMem
        simp at htMem

theorem regular_player_eq_prolonger_of_actor
    {D : Finset Vertex} {p : Pos} {who : Player}
    (hphase : p.phase = Phase.regular who)
    (hactor : actorAt D p = some Actor.prolonger) :
    who = Player.prolonger := by
  unfold actorAt at hactor
  split at hactor
  · contradiction
  · cases hstage : p.stage with
    | beforeErase => simp [hstage] at hactor
    | actorAction =>
        cases who with
        | prolonger => rfl
        | shortener => simp [hstage, hphase] at hactor

noncomputable def ReplayLedger.afterMaximizing
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (L : ReplayLedger G gh S firings)
    {a : Action} (ha : a ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (freshNoDue : ∀ {x t : Vertex}
      (hx : Action.select x ∈ legalActions D gp)
      (hroot : rootOfVertex? R N x = some t),
      ¬RootActivated (N := N) gh t →
        ¬DueMoveAvailable
          (S.afterMaximizing hb (Action.select x) hx hnotS)) :
    ReplayLedger G (.snoc gh a ha)
      (S.afterMaximizing hb a ha hnotS) firings := by
  classical
  cases a with
  | erase U =>
      apply L.afterMaximizing_samePost ha hnotS
      simp [History.sweepLogs]
  | pass =>
      apply L.afterMaximizing_samePost ha hnotS
      simp [History.sweepLogs]
  | endOpening =>
      apply L.afterMaximizing_samePost ha hnotS
      simp [History.sweepLogs]
  | select x =>
      have hactor : actorAt D gp = some Actor.prolonger :=
        actor_prolonger_of_legal_select_not_shortener_ledger ha hnotS
      cases hroot : rootOfVertex? R N x with
      | none =>
          apply L.afterMaximizing_samePost ha hnotS
          simp [History.sweepLogs, hactor, hroot]
      | some t =>
          have htR : t ∈ R := (rootOfVertex?_mem hroot).1
          cases hphase : gp.phase with
          | opening r =>
              apply L.afterMaximizing_samePost ha hnotS
              simp only [History.sweepLogs, hactor, hroot]
              by_cases htSeen : t ∈ (gh.sweepLogs G).activated
              · simp [SweepLogs.recordActivation, htSeen]
              · simp [SweepLogs.recordActivation, htSeen, hphase]
          | regular who =>
              have hwho := regular_player_eq_prolonger_of_actor hphase hactor
              subst who
              by_cases hfresh : RootActivated (N := N) gh t
              · have htSeen : t ∈ (gh.sweepLogs G).activated :=
                  (gh.mem_sweepLogs_activated_iff G htR).mpr hfresh
                apply L.afterMaximizing_samePost ha hnotS
                simp [History.sweepLogs, hactor, hroot,
                  SweepLogs.recordActivation, htSeen]
              · exact L.afterFreshPostActivation ha hnotS hroot hphase hfresh
                  (freshNoDue ha hroot hfresh)

def FreshActivationNoDueProperty
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) : Prop :=
  ∀ {gp : Pos} (gh : History D (initialPos b) gp)
    (S : SweepState G gh) {x t : Vertex}
    (ha : Action.select x ∈ legalActions D gp)
    (hnotS : actorAt D gp ≠ some Actor.shortener)
    (hroot : rootOfVertex? R N x = some t),
    ¬RootActivated (N := N) gh t →
      ¬DueMoveAvailable
        (S.afterMaximizing hb (Action.select x) ha hnotS)

noncomputable def SweepReplay.toLedgerAssuming
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} (hfreshDue : FreshActivationNoDueProperty G hb)
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ReplayLedger G gh S firings := by
  induction replay with
  | root =>
      exact
        { pairing := TailPairing.empty N ∅
          mode := LedgerMode.head (by simp [History.sweepLogs]) }
  | @maximizing gp gh S firings prev a ha hnotS ih =>
      apply ih.afterMaximizing ha hnotS
      intro x t hx hroot hfresh
      exact hfreshDue gh S hx hnotS hroot hfresh
  | @shortener gp gh S firings prev hs ih =>
      exact ih.afterShortener prev hs

noncomputable def SweepReplay.draftingDataAssuming
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} (hfreshDue : FreshActivationNoDueProperty G hb)
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) : DraftingData N b R := by
  let ledger := replay.toLedgerAssuming hfreshDue
  have hnodup := gh.sweepLogs_activated_nodup G
  have hparts := List.nodup_append.mp hnodup
  have hmem := gh.sweepLogs_mem_roots G
  exact
    { opening := (gh.sweepLogs G).opening
      post := (gh.sweepLogs G).post
      fired := firings.toFinset
      opening_nodup := hparts.1
      post_nodup := hparts.2.1
      opening_post_disjoint := by
        intro t htOpen htPost
        exact hparts.2.2 t htOpen t htPost rfl
      opening_mem := hmem.1
      post_mem := hmem.2.1
      fired_subset := by
        intro t ht
        exact replay.firings_mem_roots t (List.mem_toFinset.mp ht)
      opening_length_le := gh.sweepLogs_opening_length_le G
      pairing := ledger.pairing }

noncomputable def SweepReplaySnapshot.draftingDataAssuming
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} (hfreshDue : FreshActivationNoDueProperty G hb)
    {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh) : DraftingData N b R :=
  snap.replay.draftingDataAssuming hfreshDue

theorem freshActivationNoDueProperty
    {D R : Finset Vertex} {N b : ℕ} (G : SweepGeometry D R N)
    (hb : 1 ≤ b) : FreshActivationNoDueProperty G hb := by
  intro gp gh S x t ha hnotS hroot hfresh
  exact S.afterMaximizing_fresh_activation_noDue
    hb ha hnotS hroot hfresh

noncomputable def SweepReplay.toLedger
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ReplayLedger G gh S firings :=
  replay.toLedgerAssuming (freshActivationNoDueProperty G hb)

noncomputable def SweepReplay.draftingData
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b}
    {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) : DraftingData N b R :=
  replay.draftingDataAssuming (freshActivationNoDueProperty G hb)

noncomputable def SweepReplaySnapshot.draftingData
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh) : DraftingData N b R :=
  snap.replay.draftingData

end

end Erdos872R177
end

-- Module: Erdos872R177.TailSup
section
open Filter Set

namespace Erdos872

noncomputable def tailSup (u : ℕ → ℝ) (A : ℕ) : ℝ :=
  sSup (u '' Ici A)

lemma tail_image_nonempty (u : ℕ → ℝ) (A : ℕ) : (u '' Ici A).Nonempty :=
  ⟨u A, A, by simp, rfl⟩

lemma tail_image_bddAbove {u : ℕ → ℝ} (hu : BddAbove (range u)) (A : ℕ) :
    BddAbove (u '' Ici A) :=
  hu.mono (image_subset_range u (Ici A))

lemma le_tailSup {u : ℕ → ℝ} (hu : BddAbove (range u))
    {A m : ℕ} (hm : A ≤ m) :
    u m ≤ tailSup u A := by
  rw [tailSup]
  exact le_csSup (tail_image_bddAbove hu A) ⟨m, hm, rfl⟩

lemma tailSup_antitone {u : ℕ → ℝ} (hu : BddAbove (range u)) :
    Antitone (tailSup u) := by
  intro A B hAB
  rw [tailSup, tailSup]
  apply csSup_le (tail_image_nonempty u B)
  rintro _ ⟨m, hm, rfl⟩
  exact le_csSup (tail_image_bddAbove hu A) ⟨m, hAB.trans hm, rfl⟩

theorem tendsto_tailSup_limsup
    (u : ℕ → ℝ)
    (huAbove : BddAbove (range u))
    (huBelow : BddBelow (range u)) :
    Tendsto (tailSup u) atTop (nhds (Filter.limsup u atTop)) := by
  have hbddAbove : IsBoundedUnder (· ≤ ·) atTop u := by
    rcases huAbove with ⟨C, hC⟩
    exact isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n ↦ hC ⟨n, rfl⟩)
  have hbddBelow : IsBoundedUnder (· ≥ ·) atTop u := by
    rcases huBelow with ⟨c, hc⟩
    exact isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n ↦ hc ⟨n, rfl⟩)
  have hlim_le : ∀ A : ℕ, Filter.limsup u atTop ≤ tailSup u A := by
    intro A
    apply limsup_le_of_le hbddBelow.isCoboundedUnder_le
    filter_upwards [eventually_ge_atTop A] with n hn
    exact le_tailSup huAbove hn
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun A ↦ ha.trans_le (hlim_le A)
  · intro a ha
    obtain ⟨y, hly, hya⟩ := exists_between ha
    have hu_lt : ∀ᶠ n : ℕ in atTop, u n < y :=
      (limsup_le_iff hbddBelow.isCoboundedUnder_le hbddAbove).mp le_rfl y hly
    rw [eventually_atTop] at hu_lt
    rcases hu_lt with ⟨A, hA⟩
    filter_upwards [eventually_ge_atTop A] with B hAB
    have hs : tailSup u B ≤ y := by
      rw [tailSup]
      apply csSup_le (tail_image_nonempty u B)
      rintro _ ⟨m, hm, rfl⟩
      exact (hA m (hAB.trans hm)).le
    exact hs.trans_lt hya

noncomputable def robustTailSup
    (V : ℕ → ℕ → ℕ) (b A : ℕ) : ℝ :=
  tailSup (robustRatio V b) A

theorem tendsto_robustTailSup
    (V : ℕ → ℕ → ℕ)
    (hV : ∀ b N : ℕ, V b N ≤ N)
    (b : ℕ) :
    Tendsto (robustTailSup V b) atTop (nhds (upperDensity V b)) := by
  apply tendsto_tailSup_limsup
  · refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (robustRatio_bounds V hV b N).2
  · refine ⟨0, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (robustRatio_bounds V hV b N).1

end Erdos872
end

-- Module: Erdos872R177.MasterAccounting
section
namespace Erdos872R177

open Finset Set
open scoped BigOperators

noncomputable section

def DraftingData.activeRoots
    {N b : ℕ} {R : Finset Vertex} (d : DraftingData N b R) :
    Finset Vertex :=
  (d.opening ++ d.post).toFinset

theorem DraftingData.activeRoots_subset
    {N b : ℕ} {R : Finset Vertex} (d : DraftingData N b R) :
    d.activeRoots ⊆ R := by
  intro t ht
  rw [DraftingData.activeRoots, List.mem_toFinset] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact d.opening_mem t ht
  · exact d.post_mem t ht

structure RootNumericalBounds
    (N A : ℕ) (R : Finset Vertex) (scale : ℝ) where
  roots_pos : ∀ t ∈ R, 0 < t
  card_le : ((R.card : ℕ) : ℝ) ≤ (N : ℝ) / (A : ℝ)
  weight_sum_le :
    rootWeightSum N R ≤ (N : ℝ) + (N : ℝ) / (A : ℝ)
  max_weight_le : nuMax N R ≤ scale

structure SweepOutcomeAccounting
    (V : ℕ → ℕ → ℕ) (b N A : ℕ)
    (exceptional : Finset Vertex) (scale : ℝ)
    (totalSelections : ℕ) where
  roots : Finset Vertex
  rootBounds : RootNumericalBounds N A roots scale
  draft : DraftingData N b roots
  active_fired_disjoint : Disjoint draft.activeRoots draft.fired
  coneSelections : Vertex → ℕ
  outsideSelections : ℕ
  total_le_classes :
    totalSelections ≤
      ∑ t ∈ draft.activeRoots, coneSelections t +
        draft.fired.card + outsideSelections
  local_le : ∀ t ∈ draft.activeRoots,
    coneSelections t ≤ V (b + 1) (N / t)
  quotient_ge : ∀ t ∈ draft.activeRoots, A ≤ N / t
  outside_le_exceptional : outsideSelections ≤ exceptional.card

private theorem robustRatio_range_bddAbove
    (V : ℕ → ℕ → ℕ) (hV : ∀ b N, V b N ≤ N) (b : ℕ) :
    BddAbove (Set.range (Erdos872.robustRatio V b)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (Erdos872.robustRatio_bounds V hV b m).2

theorem robustTailSup_nonneg
    (V : ℕ → ℕ → ℕ) (hV : ∀ b N, V b N ≤ N)
    (b A : ℕ) :
    0 ≤ Erdos872.robustTailSup V b A := by
  have hterm : 0 ≤ Erdos872.robustRatio V b A :=
    (Erdos872.robustRatio_bounds V hV b A).1
  exact hterm.trans <| Erdos872.le_tailSup
    (robustRatio_range_bddAbove V hV b) (le_refl A)

theorem natDiv_cast_le_rootWeight {N t : ℕ} (ht : 0 < t) :
    ((N / t : ℕ) : ℝ) ≤ rootWeight N t := by
  rw [rootWeight]
  apply (le_div_iff₀ (by exact_mod_cast ht)).2
  exact_mod_cast Nat.div_mul_le_self N t

theorem robustValue_le_tail_mul_rootWeight
    (V : ℕ → ℕ → ℕ) (hV : ∀ b N, V b N ≤ N)
    {b N A t : ℕ} (hA : 1 ≤ A) (ht : 0 < t) (hq : A ≤ N / t) :
    (V b (N / t) : ℝ) ≤
      Erdos872.robustTailSup V b A * rootWeight N t := by
  let q := N / t
  let M := Erdos872.robustTailSup V b A
  have hqPos : 0 < q := lt_of_lt_of_le (by omega) hq
  have hratio := Erdos872.le_tailSup
    (robustRatio_range_bddAbove V hV b) hq
  have hqNonneg : (0 : ℝ) ≤ q := by positivity
  have hmul := mul_le_mul_of_nonneg_right hratio hqNonneg
  have hM : 0 ≤ M := robustTailSup_nonneg V hV b A
  have hqWeight : (q : ℝ) ≤ rootWeight N t :=
    natDiv_cast_le_rootWeight ht
  have hright : M * (q : ℝ) ≤ M * rootWeight N t :=
    mul_le_mul_of_nonneg_left hqWeight hM
  calc
    (V b q : ℝ) = Erdos872.robustRatio V b q * (q : ℝ) := by
      rw [Erdos872.robustRatio]
      field_simp
    _ ≤ M * (q : ℝ) := hmul
    _ ≤ M * rootWeight N t := hright

namespace SweepOutcomeAccounting

theorem active_weight_le
    {V : ℕ → ℕ → ℕ} {b N A : ℕ}
    {exceptional : Finset Vertex} {scale : ℝ} {total : ℕ}
    (d : SweepOutcomeAccounting V b N A exceptional scale total) :
    rootWeightSum N d.draft.activeRoots ≤
      ((N : ℝ) + (N : ℝ) / (A : ℝ) +
        ((b + 1 : ℕ) : ℝ) * scale) / 2 := by
  have hdraft := d.draft.active_weight_le
  change rootWeightSum N d.draft.activeRoots ≤
    rootWeightSum N d.draft.fired +
      ((b + 1 : ℕ) : ℝ) * nuMax N d.roots at hdraft
  have hcoeff : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by positivity
  have hslack :
      ((b + 1 : ℕ) : ℝ) * nuMax N d.roots ≤
        ((b + 1 : ℕ) : ℝ) * scale :=
    mul_le_mul_of_nonneg_left d.rootBounds.max_weight_le hcoeff
  have hdraft' :
      rootWeightSum N d.draft.activeRoots ≤
        rootWeightSum N d.draft.fired +
          ((b + 1 : ℕ) : ℝ) * scale := by
    linarith
  have hdisjoint := disjoint_rootWeightSum_le_sub (N := N)
    d.draft.activeRoots_subset d.draft.fired_subset
    d.active_fired_disjoint
  have hhalf := Erdos872.drafting_implies_halving hdraft' hdisjoint
  linarith [d.rootBounds.weight_sum_le]

theorem active_selections_le
    {V : ℕ → ℕ → ℕ} (hV : ∀ b N, V b N ≤ N)
    {b N A : ℕ} {exceptional : Finset Vertex} {scale : ℝ}
    {total : ℕ}
    (d : SweepOutcomeAccounting V b N A exceptional scale total)
    (hA : 1 ≤ A) :
    ((∑ t ∈ d.draft.activeRoots, d.coneSelections t : ℕ) : ℝ) ≤
      Erdos872.robustTailSup V (b + 1) A *
        rootWeightSum N d.draft.activeRoots := by
  let M := Erdos872.robustTailSup V (b + 1) A
  calc
    ((∑ t ∈ d.draft.activeRoots, d.coneSelections t : ℕ) : ℝ) =
        ∑ t ∈ d.draft.activeRoots, (d.coneSelections t : ℝ) := by
          push_cast
          rfl
    _ ≤ ∑ t ∈ d.draft.activeRoots, M * rootWeight N t := by
      apply Finset.sum_le_sum
      intro t ht
      have hlocal : (d.coneSelections t : ℝ) ≤
          (V (b + 1) (N / t) : ℝ) := by
        exact_mod_cast d.local_le t ht
      exact hlocal.trans <| robustValue_le_tail_mul_rootWeight V hV hA
        (d.rootBounds.roots_pos t (d.draft.activeRoots_subset ht))
        (d.quotient_ge t ht)
    _ = M * rootWeightSum N d.draft.activeRoots := by
      simp [rootWeightSum, Finset.mul_sum]

theorem three_class_bound
    {V : ℕ → ℕ → ℕ} (hV : ∀ b N, V b N ≤ N)
    {b N A : ℕ} {exceptional : Finset Vertex} {scale : ℝ}
    {total : ℕ}
    (d : SweepOutcomeAccounting V b N A exceptional scale total)
    (hA : 1 ≤ A) :
    (total : ℝ) ≤
      Erdos872.robustTailSup V (b + 1) A *
          rootWeightSum N d.draft.activeRoots +
        (d.draft.fired.card : ℝ) + (exceptional.card : ℝ) := by
  have hclasses : (total : ℝ) ≤
      ((∑ t ∈ d.draft.activeRoots, d.coneSelections t : ℕ) : ℝ) +
        (d.draft.fired.card : ℝ) + (d.outsideSelections : ℝ) := by
    exact_mod_cast d.total_le_classes
  have hactive := d.active_selections_le hV hA
  have hout : (d.outsideSelections : ℝ) ≤ exceptional.card := by
    exact_mod_cast d.outside_le_exceptional
  linarith

theorem finite_master_bound
    {V : ℕ → ℕ → ℕ} (hV : ∀ b N, V b N ≤ N)
    {b N A : ℕ} {exceptional : Finset Vertex} {scale : ℝ}
    {total : ℕ}
    (d : SweepOutcomeAccounting V b N A exceptional scale total)
    (hA : 1 ≤ A) :
    (total : ℝ) ≤
      (exceptional.card : ℝ) + (N : ℝ) / (A : ℝ) +
        Erdos872.robustTailSup V (b + 1) A / 2 *
          ((N : ℝ) + (N : ℝ) / (A : ℝ) +
            ((b + 1 : ℕ) : ℝ) * scale) := by
  let M := Erdos872.robustTailSup V (b + 1) A
  have hthree := d.three_class_bound hV hA
  have hfiredCard : d.draft.fired.card ≤ d.roots.card :=
    Finset.card_le_card d.draft.fired_subset
  have hfired : (d.draft.fired.card : ℝ) ≤
      (N : ℝ) / (A : ℝ) := by
    have hfiredReal : (d.draft.fired.card : ℝ) ≤ d.roots.card := by
      exact_mod_cast hfiredCard
    exact hfiredReal.trans d.rootBounds.card_le
  have hM : 0 ≤ M := robustTailSup_nonneg V hV (b + 1) A
  have hactiveWeight := d.active_weight_le
  have hscaled :
      M * rootWeightSum N d.draft.activeRoots ≤
        M * (((N : ℝ) + (N : ℝ) / (A : ℝ) +
          ((b + 1 : ℕ) : ℝ) * scale) / 2) :=
    mul_le_mul_of_nonneg_left hactiveWeight hM
  dsimp only [M] at hthree hM hscaled ⊢
  nlinarith

end SweepOutcomeAccounting

theorem manuscript_4_7
    {V : ℕ → ℕ → ℕ} (hV : ∀ b N, V b N ≤ N)
    {b N A : ℕ} {K delta gamma : ℝ} {total : ℕ}
    (d : SweepOutcomeAccounting V b N A
      (Erdos872.exceptionalSet K A delta gamma N)
      ((N : ℝ) ^ gamma / delta) total)
    (hA : 1 ≤ A) :
    (total : ℝ) ≤
      (Erdos872.exceptionalSet K A delta gamma N).card +
        (N : ℝ) / (A : ℝ) +
        Erdos872.robustTailSup V (b + 1) A / 2 *
          ((N : ℝ) + (N : ℝ) / (A : ℝ) +
            ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ gamma / delta)) := by
  exact d.finite_master_bound hV hA

theorem v_cast_le_master_of_strategy
    {Vfun : ℕ → ℕ → ℕ} (hV : ∀ b N, Vfun b N ≤ N)
    {D : Finset Vertex} {b N A : ℕ}
    {exceptional : Finset Vertex} {scale : ℝ}
    (sigmaS : Strategy Actor.shortener D (initialPos b))
    (hA : 1 ≤ A)
    (haccount : ∀ sigmaP sigmaE,
      SweepOutcomeAccounting Vfun b N A exceptional scale
        (playLength sigmaS sigmaP sigmaE)) :
    (v b D : ℝ) ≤
      (exceptional.card : ℝ) + (N : ℝ) / (A : ℝ) +
        Erdos872.robustTailSup Vfun (b + 1) A / 2 *
          ((N : ℝ) + (N : ℝ) / (A : ℝ) +
            ((b + 1 : ℕ) : ℝ) * scale) := by
  have hv : v b D ≤ playLength sigmaS optimalProlonger optimalEraser := by
    simpa [v, playLength] using
      (gameValue_le_playFrom_optimalMax
        (h := (History.root : History D (initialPos b) (initialPos b))) sigmaS)
  have hvReal : (v b D : ℝ) ≤
      (playLength sigmaS optimalProlonger optimalEraser : ℝ) := by
    exact_mod_cast hv
  exact hvReal.trans <|
    (haccount optimalProlonger optimalEraser).finite_master_bound hV hA

theorem V_cast_le_master_of_sweeps
    {b N A : ℕ} {exceptional : Finset Vertex} {scale : ℝ}
    (hA : 1 ≤ A)
    (hsweep : ∀ D, IsDownset N D →
      Σ sigmaS : Strategy Actor.shortener D (initialPos b),
        ∀ (sigmaP : Strategy Actor.prolonger D (initialPos b))
          (sigmaE : Strategy Actor.eraser D (initialPos b)),
          SweepOutcomeAccounting V b N A exceptional scale
            (playLength sigmaS sigmaP sigmaE)) :
    (V b N : ℝ) ≤
      (exceptional.card : ℝ) + (N : ℝ) / (A : ℝ) +
        Erdos872.robustTailSup V (b + 1) A / 2 *
          ((N : ℝ) + (N : ℝ) / (A : ℝ) +
            ((b + 1 : ℕ) : ℝ) * scale) := by
  obtain ⟨D, hDmem, hDV⟩ :=
    (downsets N).exists_mem_eq_sup (by exact ⟨∅, empty_mem_downsets N⟩) (v b)
  have hD : IsDownset N D := mem_downsets_iff.mp hDmem
  obtain ⟨sigmaS, haccount⟩ := hsweep D hD
  have hbound := v_cast_le_master_of_strategy V_le sigmaS hA haccount
  rw [V, hDV]
  exact hbound

end

end Erdos872R177
end

-- Module: Erdos872R177.StrategyCompletion
section
namespace Erdos872R177

noncomputable section

structure CompletedPlayFrom
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start) where
  terminalPos : Pos
  terminalHistory : History D start terminalPos
  terminal : actorAt D terminalPos = none
  score_balance :
    h.totalScore + playFrom h sigmaS sigmaP sigmaE =
      terminalHistory.totalScore
  follows_shortener :
    FollowsShortenerStrategy sigmaS h →
      FollowsShortenerStrategy sigmaS terminalHistory

private theorem follows_snoc_chosen
    {D : Finset Vertex} {start p : Pos}
    {h : History D start p}
    (sigmaS : Strategy Actor.shortener D start)
    (hs : actorAt D p = some Actor.shortener)
    (hf : FollowsShortenerStrategy sigmaS h) :
    FollowsShortenerStrategy sigmaS
      (.snoc h (sigmaS h hs).1 (sigmaS h hs).2) := by
  refine ⟨hf, ?_⟩
  intro hs'
  have : hs' = hs := Subsingleton.elim _ _
  cases this
  rfl

private theorem follows_snoc_not_shortener
    {D : Finset Vertex} {start p : Pos}
    {h : History D start p} {a : Action}
    (sigmaS : Strategy Actor.shortener D start)
    (hf : FollowsShortenerStrategy sigmaS h)
    (ha : a ∈ legalActions D p)
    (hnot : actorAt D p ≠ some Actor.shortener) :
    FollowsShortenerStrategy sigmaS (.snoc h a ha) := by
  exact ⟨hf, fun hs => False.elim (hnot hs)⟩

private theorem playFrom_eq_none
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start)
    (hactor : actorAt D p = none) :
    playFrom h sigmaS sigmaP sigmaE = 0 := by
  rw [playFrom.eq_def]
  split
  · rfl
  · simp_all
  · simp_all
  · simp_all

private theorem playFrom_eq_shortener
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start)
    (hactor : actorAt D p = some Actor.shortener) :
    playFrom h sigmaS sigmaP sigmaE =
      score (sigmaS h hactor).1 +
        playFrom (.snoc h (sigmaS h hactor).1 (sigmaS h hactor).2)
          sigmaS sigmaP sigmaE := by
  rw [playFrom.eq_def]
  split
  · simp_all
  · rename_i hs
    have : hs = hactor := Subsingleton.elim _ _
    cases this
    rfl
  · rename_i hp
    exact False.elim <| (by decide : Actor.shortener ≠ Actor.prolonger) <|
      Option.some.inj (hactor.symm.trans hp)
  · rename_i he
    exact False.elim <| (by decide : Actor.shortener ≠ Actor.eraser) <|
      Option.some.inj (hactor.symm.trans he)

private theorem playFrom_eq_prolonger
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start)
    (hactor : actorAt D p = some Actor.prolonger) :
    playFrom h sigmaS sigmaP sigmaE =
      score (sigmaP h hactor).1 +
        playFrom (.snoc h (sigmaP h hactor).1 (sigmaP h hactor).2)
          sigmaS sigmaP sigmaE := by
  rw [playFrom.eq_def]
  split
  · rename_i hnone
    have himpossible : some Actor.prolonger = none := hactor.symm.trans hnone
    cases himpossible
  · rename_i hs
    exact False.elim <| (by decide : Actor.prolonger ≠ Actor.shortener) <|
      Option.some.inj (hactor.symm.trans hs)
  · rename_i hp
    have : hp = hactor := Subsingleton.elim _ _
    cases this
    rfl
  · rename_i he
    exact False.elim <| (by decide : Actor.prolonger ≠ Actor.eraser) <|
      Option.some.inj (hactor.symm.trans he)

private theorem playFrom_eq_eraser
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start)
    (hactor : actorAt D p = some Actor.eraser) :
    playFrom h sigmaS sigmaP sigmaE =
      score (sigmaE h hactor).1 +
        playFrom (.snoc h (sigmaE h hactor).1 (sigmaE h hactor).2)
          sigmaS sigmaP sigmaE := by
  rw [playFrom.eq_def]
  split
  · rename_i hnone
    have himpossible : some Actor.eraser = none := hactor.symm.trans hnone
    cases himpossible
  · rename_i hs
    exact False.elim <| (by decide : Actor.eraser ≠ Actor.shortener) <|
      Option.some.inj (hactor.symm.trans hs)
  · rename_i hp
    exact False.elim <| (by decide : Actor.eraser ≠ Actor.prolonger) <|
      Option.some.inj (hactor.symm.trans hp)
  · rename_i he
    have : he = hactor := Subsingleton.elim _ _
    cases this
    rfl

noncomputable def completePlayFrom
    {D : Finset Vertex} {start p : Pos}
    (h : History D start p)
    (sigmaS : Strategy Actor.shortener D start)
    (sigmaP : Strategy Actor.prolonger D start)
    (sigmaE : Strategy Actor.eraser D start) :
    CompletedPlayFrom h sigmaS sigmaP sigmaE := by
  cases hactor : actorAt D p with
  | none =>
      exact
        { terminalPos := p
          terminalHistory := h
          terminal := hactor
          score_balance := by
            rw [playFrom_eq_none h sigmaS sigmaP sigmaE hactor]
            simp
          follows_shortener := fun hf => hf }
  | some who =>
      cases who with
      | shortener =>
          let a := sigmaS h hactor
          let h' := History.snoc h a.1 a.2
          let tail := completePlayFrom h' sigmaS sigmaP sigmaE
          exact
            { terminalPos := tail.terminalPos
              terminalHistory := tail.terminalHistory
              terminal := tail.terminal
              score_balance := by
                rw [playFrom_eq_shortener h sigmaS sigmaP sigmaE hactor]
                simpa [h', History.totalScore, Nat.add_assoc] using
                  tail.score_balance
              follows_shortener := fun hf =>
                tail.follows_shortener
                  (follows_snoc_chosen sigmaS hactor hf) }
      | prolonger =>
          let a := sigmaP h hactor
          let h' := History.snoc h a.1 a.2
          let tail := completePlayFrom h' sigmaS sigmaP sigmaE
          exact
            { terminalPos := tail.terminalPos
              terminalHistory := tail.terminalHistory
              terminal := tail.terminal
              score_balance := by
                rw [playFrom_eq_prolonger h sigmaS sigmaP sigmaE hactor]
                simpa [h', History.totalScore, Nat.add_assoc] using
                  tail.score_balance
              follows_shortener := fun hf =>
                tail.follows_shortener
                  (follows_snoc_not_shortener sigmaS hf a.2 (by
                    intro hs
                    rw [hactor] at hs
                    contradiction)) }
      | eraser =>
          let a := sigmaE h hactor
          let h' := History.snoc h a.1 a.2
          let tail := completePlayFrom h' sigmaS sigmaP sigmaE
          exact
            { terminalPos := tail.terminalPos
              terminalHistory := tail.terminalHistory
              terminal := tail.terminal
              score_balance := by
                rw [playFrom_eq_eraser h sigmaS sigmaP sigmaE hactor]
                simpa [h', History.totalScore, Nat.add_assoc] using
                  tail.score_balance
              follows_shortener := fun hf =>
                tail.follows_shortener
                  (follows_snoc_not_shortener sigmaS hf a.2 (by
                    intro hs
                    rw [hactor] at hs
                    contradiction)) }
termination_by gameMeasure D p
decreasing_by
  all_goals
    apply gameMeasure_step_lt
    exact a.2

noncomputable def completePlay
    {D : Finset Vertex} {b : ℕ}
    (sigmaS : Strategy Actor.shortener D (initialPos b))
    (sigmaP : Strategy Actor.prolonger D (initialPos b))
    (sigmaE : Strategy Actor.eraser D (initialPos b)) :
    CompletedPlayFrom
      (History.root : History D (initialPos b) (initialPos b))
      sigmaS sigmaP sigmaE :=
  completePlayFrom History.root sigmaS sigmaP sigmaE

theorem completePlay_length_eq_totalScore
    {D : Finset Vertex} {b : ℕ}
    (sigmaS : Strategy Actor.shortener D (initialPos b))
    (sigmaP : Strategy Actor.prolonger D (initialPos b))
    (sigmaE : Strategy Actor.eraser D (initialPos b)) :
    playLength sigmaS sigmaP sigmaE =
      (completePlay sigmaS sigmaP sigmaE).terminalHistory.totalScore := by
  simpa [playLength, completePlay, History.totalScore] using
    (completePlay sigmaS sigmaP sigmaE).score_balance

theorem completePlay_follows_shortener
    {D : Finset Vertex} {b : ℕ}
    (sigmaS : Strategy Actor.shortener D (initialPos b))
    (sigmaP : Strategy Actor.prolonger D (initialPos b))
    (sigmaE : Strategy Actor.eraser D (initialPos b)) :
    FollowsShortenerStrategy sigmaS
      (completePlay sigmaS sigmaP sigmaE).terminalHistory := by
  apply (completePlay sigmaS sigmaP sigmaE).follows_shortener
  trivial

end

end Erdos872R177
end

-- Module: Erdos872R177.TerminalSweepAccounting
section
namespace Erdos872R177

open Finset

noncomputable section

theorem SweepReplay.fired_eq_firings_toFinset
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    S.fired = firings.toFinset := by
  classical
  induction replay with
  | root => simp [SweepState.initial]
  | @maximizing gp gh S firings prev a ha hnot ih =>
      rw [← ih]
      exact S.afterMaximizing_fired hb a ha hnot
  | @shortener gp gh S firings prev hs ih =>
      let m := firstApplicableSweepMove S hb hs
      change (m.nextState hs).fired = (firings ++ m.firingLog).toFinset
      rw [List.toFinset_append, ← ih]
      cases hm : m with
      | inside t x ht hnot active hx legal update terminalOther =>
          simp [SweepMove.nextState, SweepMove.firingLog,
            SweepState.ofRuntime, hm]
      | fire t ht hunprocessed legal terminalAll dominates =>
          simp [SweepMove.nextState, SweepMove.firingLog,
            SweepState.ofRuntime, hm]
      | exceptional x hx hout legal terminalAll =>
          simp [SweepMove.nextState, SweepMove.firingLog,
            SweepState.ofRuntime, hm]

theorem SweepReplay.selected_classes_rootActivated
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ∀ x ∈ selectedVertices gh.actions,
      (∃ t ∈ R, RootActivated (N := N) gh t ∧ x ∈ rootCone N t) ∨
        x ∈ firings.toFinset ∨ (∀ t ∈ R, x ∉ rootCone N t) := by
  classical
  induction replay with
  | root => simp [History.actions, selectedVertices]
  | @maximizing gp gh S firings prev a ha hnot ih =>
      intro x hxSelected
      rw [History.actions, selectedVertices_append] at hxSelected
      rcases List.mem_append.mp hxSelected with hxOld | hxNew
      · rcases ih x hxOld with hactive | hfired | hout
        · rcases hactive with ⟨t, htR, htActive, hxCone⟩
          exact Or.inl ⟨t, htR, rootActivated_mono_snoc ha htActive, hxCone⟩
        · exact Or.inr (Or.inl hfired)
        · exact Or.inr (Or.inr hout)
      · cases a with
        | erase U => simp [selectedVertices] at hxNew
        | pass => simp [selectedVertices] at hxNew
        | endOpening => simp [selectedVertices] at hxNew
        | select y =>
            simp [selectedVertices] at hxNew
            subst x
            have hactor := actor_prolonger_of_legal_select_not_shortener ha hnot
            cases hroot : rootOfVertex? R N y with
            | none =>
                exact Or.inr (Or.inr (by
                  intro t htR hyCone
                  have heq := G.rootOfVertex?_eq htR hyCone
                  rw [hroot] at heq
                  contradiction))
            | some t =>
                have htData := rootOfVertex?_mem hroot
                exact Or.inl ⟨t, htData.1,
                  (rootActivated_snoc_select ha).mpr
                    (Or.inr ⟨hactor, htData.2⟩), htData.2⟩
  | @shortener gp gh S firings prev hs ih =>
      let m := firstApplicableSweepMove S hb hs
      intro x hxSelected
      change x ∈ selectedVertices
        (History.snoc gh m.action m.legal).actions at hxSelected
      rw [History.actions, selectedVertices_append] at hxSelected
      rcases List.mem_append.mp hxSelected with hxOld | hxNew
      · rcases ih x hxOld with hactive | hfired | hout
        · rcases hactive with ⟨t, htR, htActive, hxCone⟩
          exact Or.inl ⟨t, htR,
            rootActivated_mono_snoc m.legal htActive, hxCone⟩
        · exact Or.inr (Or.inl (by
            simpa using (List.mem_toFinset.mpr
              (List.mem_append_left m.firingLog
                (List.mem_toFinset.mp hfired)))))
        · exact Or.inr (Or.inr hout)
      · cases hm : m with
        | inside t y htR hnot active hyCone legal update terminalOther =>
            simp [SweepMove.action, hm, selectedVertices] at hxNew
            subst x
            exact Or.inl ⟨t, htR,
              rootActivated_mono_snoc m.legal active, hyCone⟩
        | fire t htR hunprocessed legal terminalAll dominates =>
            simp [SweepMove.action, hm, selectedVertices] at hxNew
            subst x
            have hm' : firstApplicableSweepMove S hb hs =
                SweepMove.fire t htR hunprocessed legal terminalAll dominates := by
              simpa [m] using hm
            have hlog : t ∈
                (firstApplicableSweepMove S hb hs).firingLog := by
              rw [hm']
              simp [SweepMove.firingLog]
            exact Or.inr (Or.inl (by
              exact List.mem_toFinset.mpr
                (List.mem_append_right firings hlog)))
        | exceptional y hy hout legal terminalAll =>
            simp [SweepMove.action, hm, selectedVertices] at hxNew
            subst x
            exact Or.inr (Or.inr hout)

theorem SweepReplay.selected_classes
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {S : SweepState G gh} {firings : List Vertex}
    (replay : SweepReplay G hb gh S firings) :
    ∀ x ∈ selectedVertices gh.actions,
      (∃ t ∈ (gh.sweepLogs G).activated, x ∈ rootCone N t) ∨
        x ∈ firings.toFinset ∨ (∀ t ∈ R, x ∉ rootCone N t) := by
  intro x hx
  rcases replay.selected_classes_rootActivated x hx with
      hactive | hfired | hout
  · rcases hactive with ⟨t, htR, htActive, hxCone⟩
    exact Or.inl ⟨t,
      (History.mem_sweepLogs_activated_iff G gh htR).mpr htActive, hxCone⟩
  · exact Or.inr (Or.inl hfired)
  · exact Or.inr (Or.inr hout)

structure SnapshotDraftingConsistency
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh)
    (draft : DraftingData N b R) : Prop where
  opening_eq : draft.opening = snap.openingActivations
  post_eq : draft.post = snap.postActivations
  fired_eq : draft.fired = snap.state.fired

namespace SnapshotDraftingConsistency

theorem rootActivated_of_mem_active
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {snap : SweepReplaySnapshot G hb gh}
    {draft : DraftingData N b R}
    (c : SnapshotDraftingConsistency snap draft)
    {t : Vertex} (ht : t ∈ draft.activeRoots) :
    RootActivated (N := N) gh t := by
  have htR : t ∈ R := draft.activeRoots_subset ht
  apply (History.mem_sweepLogs_activated_iff G gh htR).mp
  have htList : t ∈ draft.opening ++ draft.post := by
    simpa [DraftingData.activeRoots] using ht
  rw [c.opening_eq, c.post_eq] at htList
  simpa [SweepReplaySnapshot.openingActivations,
    SweepReplaySnapshot.postActivations,
    History.openingActivationRoots, History.postActivationRoots,
    SweepLogs.activated] using htList

theorem selected_classes
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {snap : SweepReplaySnapshot G hb gh}
    {draft : DraftingData N b R}
    (c : SnapshotDraftingConsistency snap draft) :
    ∀ x ∈ selectedVertices gh.actions,
      (∃ t ∈ draft.activeRoots, x ∈ rootCone N t) ∨
        x ∈ draft.fired ∨ (∀ t ∈ R, x ∉ rootCone N t) := by
  intro x hx
  rcases snap.replay.selected_classes x hx with hactive | hfired | hout
  · rcases hactive with ⟨t, htActivated, hxCone⟩
    left
    refine ⟨t, ?_, hxCone⟩
    have htList :
        t ∈ snap.openingActivations ++ snap.postActivations := by
      simpa [SweepReplaySnapshot.openingActivations,
        SweepReplaySnapshot.postActivations,
        History.openingActivationRoots, History.postActivationRoots,
        SweepLogs.activated] using htActivated
    have htDraftList : t ∈ draft.opening ++ draft.post := by
      rw [c.opening_eq, c.post_eq]
      exact htList
    simpa [DraftingData.activeRoots] using htDraftList
  · right
    left
    rw [c.fired_eq, snap.replay.fired_eq_firings_toFinset]
    exact hfired
  · exact Or.inr (Or.inr hout)

theorem active_fired_disjoint
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {snap : SweepReplaySnapshot G hb gh}
    {draft : DraftingData N b R}
    (c : SnapshotDraftingConsistency snap draft) :
    Disjoint draft.activeRoots draft.fired := by
  rw [Finset.disjoint_left]
  intro t htActive htFired
  have htState : t ∈ snap.state.fired := by
    simpa [← c.fired_eq] using htFired
  exact snap.state.fired_not_activated t htState
    (c.rootActivated_of_mem_active htActive)

theorem local_count_le
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    {snap : SweepReplaySnapshot G hb gh}
    {draft : DraftingData N b R}
    (c : SnapshotDraftingConsistency snap draft)
    (hterminal : actorAt D gp = none)
    {t : Vertex} (ht : t ∈ draft.activeRoots) :
    (projectedConeSelections t gh.actions).length ≤ V (b + 1) (N / t) := by
  have hdisjoint := c.active_fired_disjoint
  have htNotDraft : t ∉ draft.fired := by
    intro htFired
    exact Finset.disjoint_left.mp hdisjoint ht htFired
  have htNotState : t ∉ snap.state.fired := by
    simpa [← c.fired_eq] using htNotDraft
  have htR : t ∈ R := draft.activeRoots_subset ht
  have htActivated : (snap.state.runtime t htR htNotState).activated :=
    (snap.state.activated_exact t htR htNotState).mpr
      (c.rootActivated_of_mem_active ht)
  exact snap.state.active_cone_count_le_V hterminal t htR htNotState
    htActivated

end SnapshotDraftingConsistency

noncomputable def SweepReplaySnapshot.draftingConsistency
    {D R : Finset Vertex} {N b : ℕ} {G : SweepGeometry D R N}
    {hb : 1 ≤ b} {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh) :
    SnapshotDraftingConsistency snap snap.draftingData where
  opening_eq := rfl
  post_eq := rfl
  fired_eq := snap.replay.fired_eq_firings_toFinset.symm

noncomputable def terminalSweepOutcomeAccounting
    {D R : Finset Vertex} {N b A : ℕ} {scale : ℝ}
    {G : SweepGeometry D R N} {hb : 1 ≤ b}
    {gp : Pos} {gh : History D (initialPos b) gp}
    (snap : SweepReplaySnapshot G hb gh)
    (hterminal : actorAt D gp = none)
    (rootBounds : RootNumericalBounds N A R scale)
    (draft : DraftingData N b R)
    (consistent : SnapshotDraftingConsistency snap draft)
    (quotient_ge : ∀ t ∈ draft.activeRoots, A ≤ N / t) :
    SweepOutcomeAccounting V b N A G.exceptional scale gh.totalScore where
  roots := R
  rootBounds := rootBounds
  draft := draft
  active_fired_disjoint := consistent.active_fired_disjoint
  coneSelections := fun t => (projectedConeSelections t gh.actions).length
  outsideSelections := (outsideConeSelections R N gh.actions).length
  total_le_classes :=
    gh.totalScore_le_three_classes G draft.activeRoots draft.fired
      consistent.selected_classes
  local_le := fun _ ht => consistent.local_count_le hterminal ht
  quotient_ge := quotient_ge
  outside_le_exceptional := outsideConeSelections_length_le_exceptional G gh

noncomputable def completedPlaySweepOutcomeAccounting
    {D R : Finset Vertex} {N b A : ℕ} {scale : ℝ}
    {G : SweepGeometry D R N} (hb : 1 ≤ b)
    (sigmaP : Strategy Actor.prolonger D (initialPos b))
    (sigmaE : Strategy Actor.eraser D (initialPos b))
    (rootBounds : RootNumericalBounds N A R scale)
    (draft : DraftingData N b R)
    (snap : SweepReplaySnapshot G hb
      (completePlay (sweepStrategy G hb) sigmaP sigmaE).terminalHistory)
    (consistent : SnapshotDraftingConsistency snap draft)
    (quotient_ge : ∀ t ∈ draft.activeRoots, A ≤ N / t) :
    SweepOutcomeAccounting V b N A G.exceptional scale
      (playLength (sweepStrategy G hb) sigmaP sigmaE) := by
  rw [completePlay_length_eq_totalScore]
  exact terminalSweepOutcomeAccounting snap
    (completePlay (sweepStrategy G hb) sigmaP sigmaE).terminal
    rootBounds draft consistent quotient_ge

end

end Erdos872R177
end

-- Module: Erdos872R177.UsefulTags
section
namespace Erdos872

def UsefulTagHypotheses
    (K delta gamma : ℝ) (A N x : ℕ) : Prop :=
  delta * (N : ℝ) < (x : ℝ) ∧
    A < aK K x ∧
    (aK K x : ℝ) ≤ (N : ℝ) ^ gamma ∧
    x ≤ N ∧
    0 < delta ∧ delta < 1 ∧
    0 < gamma ∧ gamma < 1 ∧
    1 < K * delta

theorem useful_tK_pos
    {K delta gamma : ℝ} {A N x : ℕ}
    (h : UsefulTagHypotheses K delta gamma A N x) :
    0 < tK K x := by
  rcases h with ⟨hxLower, _, _, _, hdeltaPos, _⟩
  have hdeltaNNonneg : 0 ≤ delta * (N : ℝ) :=
    mul_nonneg hdeltaPos.le (Nat.cast_nonneg N)
  have hxRealPos : 0 < (x : ℝ) := lt_of_le_of_lt hdeltaNNonneg hxLower
  have hxPos : 0 < x := by exact_mod_cast hxRealPos
  have hfactor := aK_mul_tK K (Nat.ne_of_gt hxPos)
  have hproductPos : 0 < aK K x * tK K x := by omega
  exact pos_of_mul_pos_right hproductPos (Nat.zero_le _)

theorem useful_scale_bounds
    {K delta gamma : ℝ} {A N x : ℕ}
    (h : UsefulTagHypotheses K delta gamma A N x) :
    (aK K x : ℝ) ≤ (N : ℝ) / (tK K x : ℝ) ∧
      (N : ℝ) / (tK K x : ℝ) < (aK K x : ℝ) / delta := by
  have htPosNat : 0 < tK K x := useful_tK_pos h
  rcases h with ⟨hxLower, _, _, hxUpper, hdeltaPos, _⟩
  have htPos : 0 < (tK K x : ℝ) := by exact_mod_cast htPosNat
  have hxPos : 0 < x := by
    have hdeltaNNonneg : 0 ≤ delta * (N : ℝ) :=
      mul_nonneg hdeltaPos.le (Nat.cast_nonneg N)
    exact_mod_cast (lt_of_le_of_lt hdeltaNNonneg hxLower)
  have hfactorNat := aK_mul_tK K (Nat.ne_of_gt hxPos)
  have hfactor : (x : ℝ) = (aK K x : ℝ) * (tK K x : ℝ) := by
    exact_mod_cast hfactorNat
  constructor
  · apply (le_div_iff₀ htPos).2
    rw [← hfactor]
    exact_mod_cast hxUpper
  · apply (div_lt_div_iff₀ htPos hdeltaPos).2
    rw [← hfactor]
    simpa [mul_comm] using hxLower

theorem useful_scale_window
    {K delta gamma : ℝ} {A N x : ℕ}
    (h : UsefulTagHypotheses K delta gamma A N x) :
    (A : ℝ) < (N : ℝ) / (tK K x : ℝ) ∧
      (N : ℝ) / (tK K x : ℝ) ≤ (N : ℝ) ^ gamma / delta := by
  have hscale := useful_scale_bounds h
  rcases h with ⟨_, hA, haUpper, _, hdeltaPos, _⟩
  constructor
  · exact lt_of_lt_of_le (by exact_mod_cast hA) hscale.1
  · exact le_trans hscale.2.le
      (div_le_div_of_nonneg_right haUpper hdeltaPos.le)

theorem useful_tK_gt_one_of_large
    {K delta gamma : ℝ} {A N x : ℕ}
    (h : UsefulTagHypotheses K delta gamma A N x)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) :
    1 < tK K x := by
  have htPos : 0 < tK K x := useful_tK_pos h
  by_contra hnot
  have htEq : tK K x = 1 := by omega
  rcases h with ⟨hxLower, _, haUpper, _, hdeltaPos, _⟩
  have hxRealPos : 0 < (x : ℝ) := by
    exact lt_of_le_of_lt
      (mul_nonneg hdeltaPos.le (Nat.cast_nonneg N)) hxLower
  have hxPos : 0 < x := by exact_mod_cast hxRealPos
  have hfactorNat := aK_mul_tK K (Nat.ne_of_gt hxPos)
  have hfactor : (x : ℝ) = (aK K x : ℝ) * (tK K x : ℝ) := by
    exact_mod_cast hfactorNat
  rw [htEq, Nat.cast_one, mul_one] at hfactor
  nlinarith

theorem useful_minFac_gt_scale
    {K delta gamma : ℝ} {A N x : ℕ}
    (h : UsefulTagHypotheses K delta gamma A N x)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) :
    (K * delta) * ((N : ℝ) / (tK K x : ℝ)) <
      (Nat.minFac (tK K x) : ℝ) := by
  have htOne : 1 < tK K x := useful_tK_gt_one_of_large h hlarge
  have hxTwo : 2 ≤ x := by
    have htPos : 0 < tK K x := useful_tK_pos h
    rcases h with ⟨hxLower, _, _, _, hdeltaPos, _⟩
    have hxRealPos : 0 < (x : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hdeltaPos.le (Nat.cast_nonneg N)) hxLower
    have hxPos : 0 < x := by exact_mod_cast hxRealPos
    have hfactor := aK_mul_tK K (Nat.ne_of_gt hxPos)
    have haPos : 0 < aK K x := by
      have hproductPos : 0 < aK K x * tK K x := by omega
      exact pos_of_mul_pos_left hproductPos (Nat.zero_le _)
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ aK K x * tK K x := Nat.mul_le_mul haPos htOne
      _ = x := hfactor.symm
  have hjump := minFac_tK_gt_of_one_lt (K := K) (x := x) hxTwo htOne
  have hscale := (useful_scale_bounds h).2
  rcases h with ⟨_, _, _, _, hdeltaPos, _, _, _, hH⟩
  have hdeltaScale :
      delta * ((N : ℝ) / (tK K x : ℝ)) < (aK K x : ℝ) := by
    have h' := (lt_div_iff₀ hdeltaPos).1 hscale
    simpa [mul_comm] using h'
  have hKPos : 0 < K := by
    have hKdeltaPos : 0 < K * delta := lt_trans (by norm_num) hH
    exact pos_of_mul_pos_left hKdeltaPos hdeltaPos.le
  have hthreshold :
      (K * delta) * ((N : ℝ) / (tK K x : ℝ)) < K * (aK K x : ℝ) := by
    have := mul_lt_mul_of_pos_left hdeltaScale hKPos
    simpa [mul_assoc] using this
  exact lt_trans hthreshold hjump

end Erdos872
end

-- Module: Erdos872R177.ConcreteGeometry
section
namespace Erdos872R177

open Finset
open scoped BigOperators

noncomputable section

noncomputable def usefulVertices
    (D : Finset Vertex) (K : ℝ) (A : ℕ) (delta gamma : ℝ) (N : ℕ) :
    Finset Vertex :=
  D.filter fun x ↦ x ∉ Erdos872.exceptionalSet K A delta gamma N

noncomputable def usefulTags
    (D : Finset Vertex) (K : ℝ) (A : ℕ) (delta gamma : ℝ) (N : ℕ) :
    Finset Vertex :=
  (usefulVertices D K A delta gamma N).image (Erdos872.tK K)

noncomputable def rootTags
    (D : Finset Vertex) (K : ℝ) (A : ℕ) (delta gamma : ℝ) (N : ℕ) :
    Finset Vertex := by
  classical
  let T := usefulTags D K A delta gamma N
  exact T.filter (Erdos872.IsMinimalRoot T)

@[simp] theorem mem_usefulVertices_iff
    {D : Finset Vertex} {K : ℝ} {A : ℕ} {delta gamma : ℝ} {N x : ℕ} :
    x ∈ usefulVertices D K A delta gamma N ↔
      x ∈ D ∧ x ∉ Erdos872.exceptionalSet K A delta gamma N := by
  simp [usefulVertices]

theorem mem_usefulTags_iff
    {D : Finset Vertex} {K : ℝ} {A : ℕ} {delta gamma : ℝ} {N t : ℕ} :
    t ∈ usefulTags D K A delta gamma N ↔
      ∃ x ∈ D, x ∉ Erdos872.exceptionalSet K A delta gamma N ∧
        Erdos872.tK K x = t := by
  classical
  constructor
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, hxt⟩
    exact ⟨x, (mem_usefulVertices_iff.mp hx).1,
      (mem_usefulVertices_iff.mp hx).2, hxt⟩
  · rintro ⟨x, hxD, hxExceptional, hxt⟩
    exact Finset.mem_image.mpr
      ⟨x, mem_usefulVertices_iff.mpr ⟨hxD, hxExceptional⟩, hxt⟩

theorem mem_rootTags_iff
    {D : Finset Vertex} {K : ℝ} {A : ℕ} {delta gamma : ℝ} {N t : ℕ} :
    t ∈ rootTags D K A delta gamma N ↔
      Erdos872.IsMinimalRoot (usefulTags D K A delta gamma N) t := by
  classical
  change t ∈ (usefulTags D K A delta gamma N).filter
      (Erdos872.IsMinimalRoot (usefulTags D K A delta gamma N)) ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨h.1, h⟩

theorem rootTags_subset_usefulTags
    (D : Finset Vertex) (K : ℝ) (A : ℕ) (delta gamma : ℝ) (N : ℕ) :
    rootTags D K A delta gamma N ⊆ usefulTags D K A delta gamma N := by
  intro t ht
  exact (mem_rootTags_iff.mp ht).1

theorem exceptionalSet_subset_board
    {K delta gamma : ℝ} {A N : ℕ} (hN : 1 ≤ N) :
    Erdos872.exceptionalSet K A delta gamma N ⊆ board N := by
  intro x hx
  rw [board]
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  · have hrange := (Finset.mem_filter.mp hx).1
    have hxlt : x < N + 1 := Finset.mem_range.mp hrange
    have hxTwo := (Finset.mem_filter.mp hx).2.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem usefulVertex_hypotheses
    {D : Finset Vertex} {K delta gamma : ℝ} {A N x : ℕ}
    (hD : IsDownset N D) (hxD : x ∈ D)
    (hxExceptional : x ∉ Erdos872.exceptionalSet K A delta gamma N)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta) :
    Erdos872.UsefulTagHypotheses K delta gamma A N x := by
  have hxBoard := hD.1 hxD
  have hxOne : 1 ≤ x := (Finset.mem_Icc.mp hxBoard).1
  have hxN : x ≤ N := (Finset.mem_Icc.mp hxBoard).2
  have hxNeOne : x ≠ 1 := by
    intro hx
    subst x
    exact hxExceptional (by simp [Erdos872.exceptionalSet])
  have hxTwo : 2 ≤ x := by omega
  have hnotBad :
      ¬((x : ℝ) ≤ delta * (N : ℝ) ∨
        Erdos872.aK K x ≤ A ∨
        (N : ℝ) ^ gamma < (Erdos872.aK K x : ℝ)) := by
    intro hbad
    apply hxExceptional
    exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hxTwo, hbad⟩
  refine ⟨?_, ?_, ?_, hxN, hdelta₀, hdelta₁, hgamma₀, hgamma₁, hH⟩
  · exact lt_of_not_ge fun h ↦ hnotBad (Or.inl h)
  · exact Nat.lt_of_not_ge fun h ↦ hnotBad (Or.inr (Or.inl h))
  · exact le_of_not_gt fun h ↦ hnotBad (Or.inr (Or.inr h))

theorem root_has_useful_witness
    {D : Finset Vertex} {K : ℝ} {A : ℕ} {delta gamma : ℝ} {N t : ℕ}
    (ht : t ∈ rootTags D K A delta gamma N) :
    ∃ x ∈ D, x ∉ Erdos872.exceptionalSet K A delta gamma N ∧
      Erdos872.tK K x = t := by
  exact mem_usefulTags_iff.mp ((mem_rootTags_iff.mp ht).1)

theorem usefulTags_pos
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta) :
    ∀ t ∈ usefulTags D K A delta gamma N, 0 < t := by
  intro t ht
  rcases mem_usefulTags_iff.mp ht with ⟨x, hxD, hxExceptional, rfl⟩
  exact Erdos872.useful_tK_pos
    (usefulVertex_hypotheses hD hxD hxExceptional
      hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH)

theorem rootTags_pos
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta) :
    ∀ t ∈ rootTags D K A delta gamma N, 0 < t := by
  intro t ht
  exact usefulTags_pos hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH t
    ((mem_rootTags_iff.mp ht).1)

theorem rootTags_mem_downset
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta) :
    rootTags D K A delta gamma N ⊆ D := by
  intro t ht
  rcases root_has_useful_witness ht with ⟨x, hxD, hxExceptional, htx⟩
  have hhyp := usefulVertex_hypotheses hD hxD hxExceptional
    hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
  have htPos : 0 < Erdos872.tK K x := Erdos872.useful_tK_pos hhyp
  have hxPos : 0 < x := by
    have hxBoard := hD.1 hxD
    exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hxBoard).1
  have hfactor := Erdos872.aK_mul_tK K (Nat.ne_of_gt hxPos)
  have htagDvd : Erdos872.tK K x ∣ x := by
    refine ⟨Erdos872.aK K x, ?_⟩
    simpa [Nat.mul_comm] using hfactor
  have htagLe : Erdos872.tK K x ≤ x := Nat.le_of_dvd hxPos htagDvd
  have htagBoard : Erdos872.tK K x ∈ board N := by
    apply Finset.mem_Icc.mpr
    exact ⟨htPos, htagLe.trans (Finset.mem_Icc.mp (hD.1 hxD)).2⟩
  rw [← htx]
  exact hD.2 x hxD _ htagBoard htagDvd

theorem usefulTags_selfRough
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) :
    Erdos872.SelfRoughTags
      (usefulTags D K A delta gamma N) N (K * delta) := by
  intro t ht
  rcases mem_usefulTags_iff.mp ht with ⟨x, hxD, hxExceptional, htx⟩
  have hhyp := usefulVertex_hypotheses hD hxD hxExceptional
    hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
  subst t
  refine ⟨Erdos872.useful_tK_pos hhyp, ?_⟩
  have hrough := Erdos872.useful_minFac_gt_scale hhyp hlarge
  simpa [div_eq_mul_inv, mul_assoc] using hrough

private theorem N_pos_of_large
    {N : ℕ} {delta gamma : ℝ}
    (hgamma₀ : 0 < gamma)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) : 0 < N := by
  by_contra hN
  have : N = 0 := Nat.eq_zero_of_not_pos hN
  subst N
  rw [Nat.cast_zero, Real.zero_rpow hgamma₀.ne'] at hlarge
  simp at hlarge

noncomputable def concreteSweepGeometry
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (_hA : 2 ≤ A) (_hK : 2 < K)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) :
    SweepGeometry D (rootTags D K A delta gamma N) N := by
  let T := usefulTags D K A delta gamma N
  let R := rootTags D K A delta gamma N
  have hN : 0 < N := N_pos_of_large hgamma₀ hlarge
  have hTpos : ∀ t ∈ T, 0 < t :=
    usefulTags_pos hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
  have hrough : Erdos872.SelfRoughTags T N (K * delta) :=
    usefulTags_selfRough hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH hlarge
  refine
    { downset := hD
      roots_pos := rootTags_pos hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
      roots_mem := rootTags_mem_downset hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
      cones_disjoint := ?_
      cones_incomparable := ?_
      exceptional := Erdos872.exceptionalSet K A delta gamma N
      exceptional_subset_board := exceptionalSet_subset_board hN
      coverage := ?_ }
  · intro s t hs ht hst
    rw [Finset.disjoint_left]
    intro x hxs hxt
    exact Erdos872.minimalRoot_cones_disjoint hN hH hrough
      (mem_rootTags_iff.mp hs) (mem_rootTags_iff.mp ht) hst x
      (rootCone_mem_iff.mp hxs) (rootCone_mem_iff.mp hxt)
  · intro s t x y hs ht hst hxs hyt
    have hinc := Erdos872.minimalRoot_cones_divisibility_incomparable
      hN hH hrough (mem_rootTags_iff.mp hs) (mem_rootTags_iff.mp ht) hst
      (rootCone_mem_iff.mp hxs) (rootCone_mem_iff.mp hyt)
    intro hcomp
    exact hcomp.elim hinc.1 hinc.2
  · intro x hxD hxExceptional
    have hhyp := usefulVertex_hypotheses hD hxD hxExceptional
      hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
    have hxTag : Erdos872.tK K x ∈ T := by
      apply mem_usefulTags_iff.mpr
      exact ⟨x, hxD, hxExceptional, rfl⟩
    rcases Erdos872.exists_minimalRoot_dvd hTpos hxTag with ⟨r, hr, hrt⟩
    have hxPos : 0 < x := by
      have hxBoard := hD.1 hxD
      exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hxBoard).1
    have hfactor := Erdos872.aK_mul_tK K (Nat.ne_of_gt hxPos)
    have htagDvd : Erdos872.tK K x ∣ x := by
      refine ⟨Erdos872.aK K x, ?_⟩
      simpa [Nat.mul_comm] using hfactor
    refine ⟨r, mem_rootTags_iff.mpr hr, rootCone_mem_iff.mpr ?_⟩
    exact ⟨hxPos, hrt.trans htagDvd,
      (Finset.mem_Icc.mp (hD.1 hxD)).2⟩

theorem rootCone_card (N t : ℕ) : (rootCone N t).card = N / t := by
  rw [rootCone, board,
    show Finset.Icc 1 N = Finset.Ioc 0 N by
      simpa using (Finset.Icc_succ_left_eq_Ioc 0 N)]
  exact Nat.Ioc_filter_dvd_card_eq_div N t

theorem root_scale_window
    {D : Finset Vertex} {K delta gamma : ℝ} {A N t : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (ht : t ∈ rootTags D K A delta gamma N) :
    (A : ℝ) < rootWeight N t ∧
      rootWeight N t ≤ (N : ℝ) ^ gamma / delta := by
  rcases root_has_useful_witness ht with ⟨x, hxD, hxExceptional, htx⟩
  have hhyp := usefulVertex_hypotheses hD hxD hxExceptional
    hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
  have hwindow := Erdos872.useful_scale_window hhyp
  simpa [rootWeight, htx] using hwindow

theorem root_quotient_ge
    {D : Finset Vertex} {K delta gamma : ℝ} {A N t : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (ht : t ∈ rootTags D K A delta gamma N) :
    A ≤ N / t := by
  have htPos := rootTags_pos hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH t ht
  have hlower := (root_scale_window hD hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH ht).1
  have hmul : (A : ℝ) * (t : ℝ) < (N : ℝ) := by
    exact (lt_div_iff₀ (by exact_mod_cast htPos)).mp (by
      simpa [rootWeight] using hlower)
  have hmulNat : A * t < N := by exact_mod_cast hmul
  exact (Nat.le_div_iff_mul_le htPos).2 hmulNat.le

theorem rootQuotientSum_le
    {D R : Finset Vertex} {N : ℕ} (G : SweepGeometry D R N) :
    ∑ t ∈ R, N / t ≤ N := by
  have hpair : (R : Set Vertex).PairwiseDisjoint (rootCone N) := by
    intro s hs t ht hst
    exact G.cones_disjoint hs ht hst
  have hcard := Finset.card_biUnion hpair
  have hsubset : R.biUnion (rootCone N) ⊆ board N := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
    exact rootCone_subset_board N t hxt
  have hle := Finset.card_le_card hsubset
  rw [hcard] at hle
  simpa [rootCone_card, board] using hle

theorem rootTags_card_le_div
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hA : 1 ≤ A)
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (G : SweepGeometry D (rootTags D K A delta gamma N) N) :
    (rootTags D K A delta gamma N).card ≤ N / A := by
  let R := rootTags D K A delta gamma N
  have hlower : ∑ t ∈ R, A ≤ ∑ t ∈ R, N / t := by
    apply Finset.sum_le_sum
    intro t ht
    exact root_quotient_ge hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH ht
  have hsum := rootQuotientSum_le G
  have hprod : R.card * A ≤ N := by
    calc
      R.card * A = ∑ _t ∈ R, A := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ R, N / t := hlower
      _ ≤ N := hsum
  exact (Nat.le_div_iff_mul_le (by omega : 0 < A)).2 hprod

private theorem rootWeight_le_quotient_add_one {N t : ℕ} :
    rootWeight N t ≤ (N / t : ℕ) + 1 := by
  have hfloor := Nat.lt_floor_add_one ((N : ℝ) / (t : ℝ))
  rw [Nat.floor_div_eq_div] at hfloor
  exact hfloor.le

theorem rootWeightSum_le
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hA : 1 ≤ A)
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (G : SweepGeometry D (rootTags D K A delta gamma N) N) :
    rootWeightSum N (rootTags D K A delta gamma N) ≤
      (N : ℝ) + (N : ℝ) / (A : ℝ) := by
  let R := rootTags D K A delta gamma N
  have hweights : rootWeightSum N R ≤
      ∑ t ∈ R, (((N / t : ℕ) : ℝ) + 1) := by
    exact Finset.sum_le_sum fun t ht ↦ rootWeight_le_quotient_add_one
  have hsumNat := rootQuotientSum_le G
  have hsumReal : ((∑ t ∈ R, N / t : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hsumNat
  have hcardNat := rootTags_card_le_div hA hD hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH G
  have hcardReal : (R.card : ℝ) ≤ (N : ℝ) / (A : ℝ) := by
    calc
      (R.card : ℝ) ≤ ((N / A : ℕ) : ℝ) := by exact_mod_cast hcardNat
      _ ≤ (N : ℝ) / (A : ℝ) := Nat.cast_div_le
  calc
    rootWeightSum N R ≤ ∑ t ∈ R, (((N / t : ℕ) : ℝ) + 1) := hweights
    _ = ((∑ t ∈ R, N / t : ℕ) : ℝ) + (R.card : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ (N : ℝ) + (N : ℝ) / (A : ℝ) := add_le_add hsumReal hcardReal

theorem rootNuMax_le
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta) :
    nuMax N (rootTags D K A delta gamma N) ≤
      (N : ℝ) ^ gamma / delta := by
  let R := rootTags D K A delta gamma N
  by_cases hR : R.Nonempty
  · rw [nuMax, dif_pos hR]
    apply Finset.sup'_le hR
    intro t ht
    exact (root_scale_window hD hdelta₀ hdelta₁
      hgamma₀ hgamma₁ hH ht).2
  · rw [nuMax, dif_neg hR]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) gamma) hdelta₀.le

end

end Erdos872R177
end

-- Module: Erdos872R177.ParameterLimit
section
open Filter

namespace Erdos872

noncomputable def deltaSchedule (A : ℕ) : ℝ := ((A : ℝ) ^ 2)⁻¹

noncomputable def KSchedule (A : ℕ) : ℕ := ⌈Real.exp ((A : ℝ) ^ 3)⌉₊

noncomputable def logScheduleError (A : ℕ) : ℝ :=
  (1 + Real.log (A : ℝ)) / Real.log (KSchedule A : ℝ)

noncomputable def logOverA (A : ℕ) : ℝ :=
  (1 + Real.log (A : ℝ)) / (A : ℝ)

lemma exp_cube_le_KSchedule (A : ℕ) :
    Real.exp ((A : ℝ) ^ 3) ≤ (KSchedule A : ℝ) := by
  exact Nat.le_ceil _

lemma sq_lt_KSchedule {A : ℕ} (hA : 1 ≤ A) :
    (A : ℝ) ^ 2 < (KSchedule A : ℝ) := by
  have hx : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hne : (A : ℝ) ^ 3 ≠ 0 := by positivity
  have hexp := Real.add_one_lt_exp hne
  have hceil := exp_cube_le_KSchedule A
  nlinarith [sq_nonneg ((A : ℝ) ^ 2 - A)]

lemma two_lt_KSchedule {A : ℕ} (hA : 1 ≤ A) :
    (2 : ℝ) < (KSchedule A : ℝ) := by
  have hx : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hne : (A : ℝ) ^ 3 ≠ 0 := by positivity
  have hexp := Real.add_one_lt_exp hne
  have hceil := exp_cube_le_KSchedule A
  nlinarith [sq_nonneg ((A : ℝ) ^ 2 - A)]

lemma deltaSchedule_pos {A : ℕ} (hA : 1 ≤ A) : 0 < deltaSchedule A := by
  rw [deltaSchedule]
  positivity

lemma deltaSchedule_lt_one {A : ℕ} (hA : 2 ≤ A) : deltaSchedule A < 1 := by
  rw [deltaSchedule, inv_lt_one₀]
  · have : (2 : ℝ) ≤ A := by exact_mod_cast hA
    nlinarith [sq_nonneg ((A : ℝ) - 1)]
  · positivity

lemma one_lt_K_mul_delta {A : ℕ} (hA : 1 ≤ A) :
    1 < (KSchedule A : ℝ) * deltaSchedule A := by
  rw [deltaSchedule, ← div_eq_mul_inv, one_lt_div (by positivity)]
  exact sq_lt_KSchedule hA

lemma tendsto_inv_natCast_zero :
    Tendsto (fun A : ℕ ↦ ((A : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma tendsto_deltaSchedule_zero :
    Tendsto deltaSchedule atTop (nhds 0) := by
  unfold deltaSchedule
  simpa [one_div, inv_pow] using tendsto_inv_natCast_zero.pow 2

lemma tendsto_logOverA_zero :
    Tendsto logOverA atTop (nhds 0) := by
  have hlog : Tendsto (fun A : ℕ ↦ Real.log (A : ℝ) / (A : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun A : ℕ ↦ ((A : ℝ))⁻¹ + Real.log (A : ℝ) / (A : ℝ))
      =ᶠ[atTop] logOverA := by
    filter_upwards with A
    change ((A : ℝ))⁻¹ + Real.log (A : ℝ) / (A : ℝ) =
      (1 + Real.log (A : ℝ)) / (A : ℝ)
    rw [add_div, one_div]
  have h := (tendsto_inv_natCast_zero.add hlog).congr' heq
  simpa only [zero_add] using h

lemma logScheduleError_nonneg_eventually :
    ∀ᶠ A : ℕ in atTop, 0 ≤ logScheduleError A := by
  filter_upwards [eventually_ge_atTop 2] with A hA
  rw [logScheduleError]
  apply div_nonneg
  · have hlog : 0 ≤ Real.log (A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ A by omega))
    linarith
  · exact Real.log_nonneg (by
      have := two_lt_KSchedule (show 1 ≤ A by omega)
      exact this.le.trans' (by norm_num))

lemma logScheduleError_le_eventually :
    ∀ᶠ A : ℕ in atTop, logScheduleError A ≤ logOverA A := by
  filter_upwards [eventually_ge_atTop 2] with A hA
  have hA1 : 1 ≤ A := by omega
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hnum : 0 ≤ 1 + Real.log (A : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA1)
    linarith
  have hlogK : (A : ℝ) ^ 3 ≤ Real.log (KSchedule A : ℝ) := by
    calc
      (A : ℝ) ^ 3 = Real.log (Real.exp ((A : ℝ) ^ 3)) := by rw [Real.log_exp]
      _ ≤ Real.log (KSchedule A : ℝ) :=
        Real.log_le_log (Real.exp_pos _) (exp_cube_le_KSchedule A)
  have hdenom : (A : ℝ) ≤ Real.log (KSchedule A : ℝ) := by
    have hAge : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    nlinarith [sq_nonneg ((A : ℝ) ^ 2 - A)]
  rw [logScheduleError, logOverA]
  exact div_le_div_of_nonneg_left hnum hApos hdenom

lemma tendsto_logScheduleError_zero :
    Tendsto logScheduleError atTop (nhds 0) :=
  squeeze_zero' logScheduleError_nonneg_eventually logScheduleError_le_eventually
    tendsto_logOverA_zero

noncomputable def parameterRhs (C : ℝ) (M : ℕ → ℝ) (A : ℕ) : ℝ :=
  deltaSchedule A + C * logScheduleError A + ((A : ℝ))⁻¹ +
    (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) * M A

lemma tendsto_parameterRhs
    (C m : ℝ) (M : ℕ → ℝ)
    (hM : Tendsto M atTop (nhds m)) :
    Tendsto (parameterRhs C M) atTop (nhds ((1 / 2 : ℝ) * m)) := by
  have hlogC := tendsto_logScheduleError_zero.const_mul C
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hcoeff :=
    (hone.add tendsto_inv_natCast_zero).const_mul (1 / 2 : ℝ)
  have htail := hcoeff.mul hM
  have htotal :=
    ((tendsto_deltaSchedule_zero.add hlogC).add tendsto_inv_natCast_zero).add htail
  have htotal' : Tendsto
      (fun A ↦ deltaSchedule A + C * logScheduleError A + ((A : ℝ))⁻¹ +
        (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) * M A)
      atTop (nhds ((1 / 2 : ℝ) * m)) := by
    simpa using htotal
  refine htotal'.congr' ?_
  exact Eventually.of_forall fun A ↦ rfl

theorem parameter_limit_halving
    (c : ℕ → ℝ) (M : ℕ → ℝ) (C gamma : ℝ) (b : ℕ)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hM : Tendsto M atTop (nhds (c (b + 1))))
    (h51 : 0 < gamma → gamma < 1 →
      ∀ (A : ℕ) (delta K : ℝ),
        2 ≤ A → 0 < delta → delta < 1 → 2 < K → 1 < K * delta →
        c b ≤ delta + C * (1 + Real.log (A : ℝ)) / Real.log K + ((A : ℝ))⁻¹ +
          (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) * M A) :
    c b ≤ (1 / 2 : ℝ) * c (b + 1) := by
  apply ge_of_tendsto (tendsto_parameterRhs C (c (b + 1)) M hM)
  filter_upwards [eventually_ge_atTop 2] with A hA
  have hbound := h51 hgamma₀ hgamma₁ A (deltaSchedule A) (KSchedule A : ℝ)
    hA (deltaSchedule_pos (by omega)) (deltaSchedule_lt_one hA)
    (two_lt_KSchedule (by omega)) (one_lt_K_mul_delta (by omega))
  simpa [parameterRhs, logScheduleError, div_eq_mul_inv, mul_assoc] using hbound

end Erdos872
end

-- Module: Erdos872R177.FiniteToDensity
section
open Filter Set

namespace Erdos872R177

noncomputable section

theorem tendsto_natCast_rpow_div_self_zero
    {gamma : ℝ} (hgamma : gamma < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ gamma / (N : ℝ)) atTop (nhds 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ (-(1 - gamma))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hgamma)
  have hcomp := hpow.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hcomp.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [show -(1 - gamma) = gamma - 1 by ring]
  exact Real.rpow_sub_one hNpos.ne' gamma

theorem upperDensity_le_of_eventually_master
    {b A : ℕ} {K delta gamma Cexc : ℝ}
    (hA : 1 ≤ A) (hdelta : 0 < delta) (hgamma : gamma < 1)
    (hmaster : ∀ᶠ N : ℕ in atTop,
      (V b N : ℝ) ≤
        (Erdos872.exceptionalSet K A delta gamma N).card +
          (N : ℝ) / (A : ℝ) +
          Erdos872.robustTailSup V (b + 1) A / 2 *
            ((N : ℝ) + (N : ℝ) / (A : ℝ) +
              ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ gamma / delta)))
    (hexc : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((Erdos872.exceptionalSet K A delta gamma N).card : ℝ) ≤
          (delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K + epsilon) * N) :
    Erdos872.upperDensity V b ≤
      delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K +
        ((A : ℝ))⁻¹ +
        (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) *
          Erdos872.robustTailSup V (b + 1) A := by
  let M := Erdos872.robustTailSup V (b + 1) A
  let C := delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K +
    ((A : ℝ))⁻¹ + (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) * M
  have hbddBelow : IsBoundedUnder (· ≥ ·) atTop
      (Erdos872.robustRatio V b) :=
    isBoundedUnder_of_eventually_ge <|
      Eventually.of_forall fun N => (Erdos872.robustRatio_bounds V V_le b N).1
  have herr : Tendsto
      (fun N : ℕ => M / 2 * (((b + 1 : ℕ) : ℝ) / delta) *
        ((N : ℝ) ^ gamma / (N : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_div_self_zero hgamma).const_mul
      (M / 2 * (((b + 1 : ℕ) : ℝ) / delta))
  have hlimsup : ∀ epsilon : ℝ, 0 < epsilon →
      Erdos872.upperDensity V b ≤ C + epsilon := by
    intro epsilon hepsilon
    obtain ⟨N₀, hN₀⟩ := hexc (epsilon / 2) (by positivity)
    have herrEvent : ∀ᶠ N : ℕ in atTop,
        M / 2 * (((b + 1 : ℕ) : ℝ) / delta) *
            ((N : ℝ) ^ gamma / (N : ℝ)) < epsilon / 2 :=
      (tendsto_order.1 herr).2 (epsilon / 2) (by positivity)
    have hratio : ∀ᶠ N : ℕ in atTop,
        Erdos872.robustRatio V b N ≤ C + epsilon := by
      filter_upwards [hmaster, eventually_ge_atTop N₀,
        eventually_ge_atTop 1, herrEvent] with N hfinite hN₀N hNpos herrN
      have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hExc := hN₀ N hN₀N
      have hAreal : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le (by omega) hA)
      have hnormalized := (div_le_div_iff_of_pos_right hNreal).mpr hfinite
      rw [Erdos872.robustRatio]
      rw [add_div, add_div] at hnormalized
      dsimp only [M, C]
      
      
      have hExcNorm :
          ((Erdos872.exceptionalSet K A delta gamma N).card : ℝ) / (N : ℝ) ≤
            delta + Cexc * (1 + Real.log (A : ℝ)) / Real.log K + epsilon / 2 := by
        exact (div_le_iff₀ hNreal).2 (by simpa [mul_comm] using hExc)
      have hAinv : (N : ℝ) / (A : ℝ) / (N : ℝ) = ((A : ℝ))⁻¹ := by
        field_simp
      have hmainNorm :
          (M / 2 *
              ((N : ℝ) + (N : ℝ) / (A : ℝ) +
                ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ gamma / delta))) /
              (N : ℝ) =
            (1 / 2 : ℝ) * (1 + ((A : ℝ))⁻¹) * M +
              M / 2 * (((b + 1 : ℕ) : ℝ) / delta) *
                ((N : ℝ) ^ gamma / (N : ℝ)) := by
        field_simp
      rw [hAinv, hmainNorm] at hnormalized
      nlinarith
    exact limsup_le_of_le hbddBelow.isCoboundedUnder_le hratio
  change Erdos872.upperDensity V b ≤ C
  exact le_of_forall_pos_le_add hlimsup

def EventualMasterInequality : Prop :=
  ∀ (b A : ℕ) (K delta gamma : ℝ),
    1 ≤ b → 2 ≤ A → 2 < K →
    0 < delta → delta < 1 →
    0 < gamma → gamma < 1 → 1 < K * delta →
    ∀ᶠ N : ℕ in atTop,
      (V b N : ℝ) ≤
        (Erdos872.exceptionalSet K A delta gamma N).card +
          (N : ℝ) / (A : ℝ) +
          Erdos872.robustTailSup V (b + 1) A / 2 *
            ((N : ℝ) + (N : ℝ) / (A : ℝ) +
              ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ gamma / delta))

theorem density_recursion_of_eventual_master
    (hmaster : EventualMasterInequality) :
    ∀ b : ℕ, 1 ≤ b →
      Erdos872.upperDensity V b ≤
        (1 / 2 : ℝ) * Erdos872.upperDensity V (b + 1) := by
  obtain ⟨Cexc, _hCexcPos, hCexc⟩ := Erdos872.A3_exceptional_set_estimate
  intro b hb
  let gamma : ℝ := 1 / 2
  have hgammaPos : 0 < gamma := by norm_num [gamma]
  have hgammaOne : gamma < 1 := by norm_num [gamma]
  apply Erdos872.parameter_limit_halving
      (c := Erdos872.upperDensity V)
      (M := Erdos872.robustTailSup V (b + 1))
      Cexc gamma b hgammaPos hgammaOne
      (Erdos872.tendsto_robustTailSup V V_le (b + 1))
  intro _hgammaPos _hgammaOne A delta K hA hdeltaPos hdeltaOne hK hKdelta
  apply upperDensity_le_of_eventually_master
      (hA := by omega) hdeltaPos hgammaOne
      (hmaster b A K delta gamma hb hA hK hdeltaPos hdeltaOne
        hgammaPos hgammaOne hKdelta)
  intro epsilon hepsilon
  exact hCexc K hK A hA delta hdeltaPos hdeltaOne gamma
    hgammaPos hgammaOne epsilon hepsilon

end

end Erdos872R177
end

-- Module: Erdos872R177.ConcreteMaster
section
open Filter

namespace Erdos872R177

noncomputable section

noncomputable def concreteRootNumericalBounds
    {D : Finset Vertex} {K delta gamma : ℝ} {A N : ℕ}
    (hA : 2 ≤ A) (hK : 2 < K) (hD : IsDownset N D)
    (hdelta₀ : 0 < delta) (hdelta₁ : delta < 1)
    (hgamma₀ : 0 < gamma) (hgamma₁ : gamma < 1)
    (hH : 1 < K * delta)
    (hlarge : (N : ℝ) ^ gamma < delta * (N : ℝ)) :
    RootNumericalBounds N A (rootTags D K A delta gamma N)
      ((N : ℝ) ^ gamma / delta) := by
  let G := concreteSweepGeometry hD hA hK hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH hlarge
  refine
    { roots_pos := rootTags_pos hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
      card_le := ?_
      weight_sum_le := rootWeightSum_le (by omega) hD hdelta₀ hdelta₁
        hgamma₀ hgamma₁ hH G
      max_weight_le := rootNuMax_le hD hdelta₀ hdelta₁
        hgamma₀ hgamma₁ hH }
  calc
    ((rootTags D K A delta gamma N).card : ℝ) ≤
        ((N / A : ℕ) : ℝ) := by
      exact_mod_cast rootTags_card_le_div (by omega) hD hdelta₀ hdelta₁
        hgamma₀ hgamma₁ hH G
    _ ≤ (N : ℝ) / (A : ℝ) := Nat.cast_div_le

def ConcreteSweepFamily : Type :=
  ∀ (b A : ℕ) (K delta gamma : ℝ),
    1 ≤ b → 2 ≤ A → 2 < K →
    0 < delta → delta < 1 →
    0 < gamma → gamma < 1 → 1 < K * delta →
    ∀ N : ℕ, (N : ℝ) ^ gamma < delta * (N : ℝ) →
    ∀ D : Finset Vertex, IsDownset N D →
      Σ sigmaS : Strategy Actor.shortener D (initialPos b),
        ∀ (sigmaP : Strategy Actor.prolonger D (initialPos b))
          (sigmaE : Strategy Actor.eraser D (initialPos b)),
          SweepOutcomeAccounting V b N A
            (Erdos872.exceptionalSet K A delta gamma N)
            ((N : ℝ) ^ gamma / delta)
            (playLength sigmaS sigmaP sigmaE)

theorem eventually_rpow_lt_delta_mul
    {delta gamma : ℝ} (hdelta : 0 < delta) (hgamma : gamma < 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ gamma < delta * (N : ℝ) := by
  have hratio : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ gamma / (N : ℝ) < delta :=
    (tendsto_order.1 (tendsto_natCast_rpow_div_self_zero hgamma)).2
      delta hdelta
  filter_upwards [hratio, eventually_ge_atTop 1] with N hratioN hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (div_lt_iff₀ hNpos).mp hratioN

theorem eventualMaster_of_concreteSweepFamily
    (hsweep : ConcreteSweepFamily) : EventualMasterInequality := by
  intro b A K delta gamma hb hA hK hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH
  filter_upwards [eventually_rpow_lt_delta_mul hdelta₀ hgamma₁] with N hlarge
  apply V_cast_le_master_of_sweeps (by omega)
  intro D hD
  exact hsweep b A K delta gamma hb hA hK hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH N hlarge D hD

theorem density_recursion_of_concreteSweepFamily
    (hsweep : ConcreteSweepFamily) :
    ∀ b : ℕ, 1 ≤ b →
      Erdos872.upperDensity V b ≤
        (1 / 2 : ℝ) * Erdos872.upperDensity V (b + 1) :=
  density_recursion_of_eventual_master
    (eventualMaster_of_concreteSweepFamily hsweep)

theorem main_of_concreteSweepFamily
    (hsweep : ConcreteSweepFamily) :
    Tendsto (Erdos872.originalRatio L) atTop (nhds 0) :=
  conditional_main (density_recursion_of_concreteSweepFamily hsweep)

end

end Erdos872R177
end

-- Module: Erdos872R177.ConcreteSweep
section
namespace Erdos872R177

noncomputable section

noncomputable def concreteSweepFamily : ConcreteSweepFamily := by
  intro b A K delta gamma hb hA hK hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH N hlarge D hD
  let G := concreteSweepGeometry hD hA hK hdelta₀ hdelta₁
    hgamma₀ hgamma₁ hH hlarge
  refine ⟨sweepStrategy G hb, ?_⟩
  intro sigmaP sigmaE
  let completed := completePlay (sweepStrategy G hb) sigmaP sigmaE
  have hfollows : FollowsShortenerStrategy (sweepStrategy G hb)
      completed.terminalHistory := by
    exact completePlay_follows_shortener
      (sweepStrategy G hb) sigmaP sigmaE
  have hreplay : SweepReplayable G hb completed.terminalHistory :=
    sweepReplayable_of_follows completed.terminalHistory hfollows
  let snap : SweepReplaySnapshot G hb completed.terminalHistory :=
    Classical.choice hreplay
  let draft : DraftingData N b (rootTags D K A delta gamma N) :=
    snap.draftingData
  have consistent : SnapshotDraftingConsistency snap draft :=
    snap.draftingConsistency
  exact completedPlaySweepOutcomeAccounting hb sigmaP sigmaE
    (concreteRootNumericalBounds hA hK hD hdelta₀ hdelta₁
      hgamma₀ hgamma₁ hH hlarge)
    draft snap consistent (by
      intro t ht
      exact root_quotient_ge hD hdelta₀ hdelta₁ hgamma₀ hgamma₁ hH
        (draft.activeRoots_subset ht))

end

end Erdos872R177
end

-- Module: Erdos872R177.DensityRecursion
section
namespace Erdos872

theorem density_eq_zero_of_halving
    (c : ℕ → ℝ)
    (hc_nonneg : ∀ b, 0 ≤ c b)
    (hc_le_one : ∀ b, c b ≤ 1)
    (hc_half : ∀ b ≥ 1, c b ≤ (1 / 2 : ℝ) * c (b + 1)) :
    ∀ b ≥ 1, c b = 0 := by
  intro b hb
  apply le_antisymm
  · by_contra hnot
    have hpos : 0 < c b := lt_of_not_ge hnot
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 / 2 : ℝ) ^ r < c b :=
      exists_pow_lt_of_lt_one hpos (by norm_num)
    have hiter : ∀ r : ℕ, c b ≤ (1 / 2 : ℝ) ^ r * c (b + r) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
          calc
            c b ≤ (1 / 2 : ℝ) ^ r * c (b + r) := ihr
            _ ≤ (1 / 2 : ℝ) ^ r * ((1 / 2 : ℝ) * c (b + r + 1)) := by
              gcongr
              exact hc_half (b + r) (by omega)
            _ = (1 / 2 : ℝ) ^ (r + 1) * c (b + (r + 1)) := by
              ring_nf
    have hbound : c b ≤ (1 / 2 : ℝ) ^ r := by
      calc
        c b ≤ (1 / 2 : ℝ) ^ r * c (b + r) := hiter r
        _ ≤ (1 / 2 : ℝ) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (hc_le_one (b + r))
            (pow_nonneg (by norm_num) r)
        _ = (1 / 2 : ℝ) ^ r := mul_one _
    exact (not_lt_of_ge hbound) hr
  · exact hc_nonneg b

end Erdos872
end

-- Module: Erdos872R177.Main
section
open Filter

namespace Erdos872

theorem main :
    Tendsto (originalRatio Erdos872R177.L) atTop (nhds 0) :=
  Erdos872R177.main_of_concreteSweepFamily
    Erdos872R177.concreteSweepFamily

end Erdos872
end

namespace Erdos872Bridge

open Finset Filter

private def board (n : ℕ) : Finset ℕ := Finset.Icc 2 n

private noncomputable def minimax (n : ℕ) : ℕ → Bool → Finset ℕ → ℕ :=
  open scoped Classical in
  letI := Classical.propDecidable
  Nat.rec
    (motive := fun _ => Bool → Finset ℕ → ℕ)
    (fun _ S => S.card)
    (fun _ next turn S =>
      let moves := (board n \ S).filter (fun x => ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x)
      let vals := moves.image (fun x => next (!turn) (insert x S))
      if h : vals.Nonempty then if turn then vals.max' h else vals.min' h else S.card)

private noncomputable def gameLength (n : ℕ) : ℕ :=
  open scoped Classical in
  letI := Classical.propDecidable
  let board := Finset.Icc 2 n
  let minimax : ℕ → Bool → Finset ℕ → ℕ := Nat.rec
    (motive := fun _ => Bool → Finset ℕ → ℕ)
    (fun _ S => S.card) (fun _ next turn S =>
      let moves := (board \ S).filter (fun x => ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x)
      let vals := moves.image (fun x => next (!turn) (insert x S))
      if h : vals.Nonempty then if turn then vals.max' h else vals.min' h else S.card)
  minimax board.card true ∅

private noncomputable def moves (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  open scoped Classical in
  letI := Classical.propDecidable
  (board n \ S).filter (fun x => ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x)

private def live (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (board n).filter (fun x => ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x)

private lemma mem_moves {n x : ℕ} {S : Finset ℕ} :
    x ∈ moves n S ↔ x ∈ board n ∧ x ∉ S ∧ ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x := by
  unfold moves
  letI := Classical.propDecidable
  rw [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private lemma mem_live {n x : ℕ} {S : Finset ℕ} :
    x ∈ live n S ↔ x ∈ board n ∧ ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x :=
  Finset.mem_filter

private lemma moves_eq_live (n : ℕ) (S : Finset ℕ) :
    moves n S = live n S := by
  ext x
  rw [mem_moves, mem_live]
  constructor
  · rintro ⟨hx, _, h⟩
    exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_, h⟩
    intro hxS
    exact (h x hxS).1 dvd_rfl

private lemma live_insert (n x : ℕ) (S : Finset ℕ) :
    live n (insert x S) = Erdos872R177.afterSelect (live n S) x := by
  ext z
  rw [mem_live, Erdos872R177.afterSelect, Finset.mem_filter, mem_live]
  simp only [Erdos872R177.Comparable, Finset.mem_insert, forall_eq_or_imp, not_or]
  tauto

private lemma not_mem_of_mem_live {n x : ℕ} {S : Finset ℕ} (hx : x ∈ live n S) :
    x ∉ S := by
  intro hxS
  exact ((mem_live.mp hx).2 x hxS).1 dvd_rfl

private lemma max'_image_eq_add_sup' (L : Finset ℕ) (hL : L.Nonempty) (c : ℕ)
    (f g : ℕ → ℕ) (hfg : ∀ x ∈ L, f x = c + g x) :
    (L.image f).max' (hL.image f) = c + L.attach.sup' hL.attach (fun x => g x.1) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [hfg x hx]
    exact Nat.add_le_add_left
      (Finset.le_sup' (fun z : {y // y ∈ L} => g z.1) (Finset.mem_attach L ⟨x, hx⟩)) c
  · obtain ⟨⟨x, hx⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' hL.attach (fun z : {y // y ∈ L} => g z.1)
    rw [hmax, ← hfg x hx]
    exact Finset.le_max' (L.image f) (f x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

private lemma min'_image_eq_add_inf' (L : Finset ℕ) (hL : L.Nonempty) (c : ℕ)
    (f g : ℕ → ℕ) (hfg : ∀ x ∈ L, f x = c + g x) :
    (L.image f).min' (hL.image f) = c + L.attach.inf' hL.attach (fun x => g x.1) := by
  apply le_antisymm
  · obtain ⟨⟨x, hx⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' hL.attach (fun z : {y // y ∈ L} => g z.1)
    rw [hmin, ← hfg x hx]
    exact Finset.min'_le (L.image f) (f x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  · apply Finset.le_min'
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [hfg x hx]
    exact Nat.add_le_add_left
      (Finset.inf'_le (fun z : {y // y ∈ L} => g z.1) (Finset.mem_attach L ⟨x, hx⟩)) c

private lemma minimax_step_live (n k : ℕ) (turn : Bool) (S : Finset ℕ) :
    minimax n (k + 1) turn S =
      (let vals := (live n S).image (fun x => minimax n k (!turn) (insert x S))
       if h : vals.Nonempty then
         @ite ℕ (turn = true) (Classical.propDecidable _) (vals.max' h) (vals.min' h)
       else S.card) := by
  have h1 : minimax n (k + 1) turn S =
      (open scoped Classical in
       letI := Classical.propDecidable
       let vals := (moves n S).image (fun x => minimax n k (!turn) (insert x S))
       if h : vals.Nonempty then if turn then vals.max' h else vals.min' h else S.card) := rfl
  rw [h1]
  have h_ins : ∀ x, @insert ℕ (Finset ℕ)
      (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a = b))) x S = insert x S := by
    intro x
    ext z
    have hz : z ∈ @insert ℕ (Finset ℕ)
        (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a = b))) x S ↔
        z = x ∨ z ∈ S := by
      letI := Classical.propDecidable
      exact Finset.mem_insert
    rw [hz, Finset.mem_insert]
  have h_eq :
      @Finset.image ℕ ℕ (fun a b => Classical.propDecidable (a = b))
        (fun x => minimax n k (!turn) (@insert ℕ (Finset ℕ)
          (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a = b))) x S)) (moves n S) =
      (live n S).image (fun x => minimax n k (!turn) (insert x S)) := by
    ext y
    constructor <;> intro hy
    · obtain ⟨x, hx, rfl⟩ :=
        (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hy
      rw [moves_eq_live] at hx
      refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
      exact congrArg (fun T => minimax n k (!turn) T) (h_ins x).symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [← moves_eq_live] at hx
      refine (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨x, hx, ?_⟩
      exact congrArg (fun T => minimax n k (!turn) T) (h_ins x)
  dsimp only
  by_cases hv : ((live n S).image (fun x => minimax n k (!turn) (insert x S))).Nonempty
  · have hv' : (@Finset.image ℕ ℕ (fun a b => Classical.propDecidable (a = b))
        (fun x => minimax n k (!turn) (@insert ℕ (Finset ℕ)
          (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a = b))) x S))
        (moves n S)).Nonempty := by
      rwa [h_eq]
    rw [dif_pos hv', dif_pos hv]
    cases turn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
    · simp only [↓reduceIte]
      congr 1
  · have hv' : ¬ (@Finset.image ℕ ℕ (fun a b => Classical.propDecidable (a = b))
        (fun x => minimax n k (!turn) (@insert ℕ (Finset ℕ)
          (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a = b))) x S))
        (moves n S)).Nonempty := by
      rwa [h_eq]
    rw [dif_neg hv', dif_neg hv]

private lemma minimax_eq (n : ℕ) :
    ∀ (fuel : ℕ) (turn : Bool) (S : Finset ℕ),
      (live n S).card ≤ fuel →
      minimax n fuel turn S =
        S.card + Erdos872R177.originalValue
          (if turn then Erdos872R177.Player.prolonger else Erdos872R177.Player.shortener)
          (live n S) := by
  intro fuel
  induction fuel with
  | zero =>
    intro turn S hcard
    have h0 : live n S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp only [minimax, h0]
    rw [Erdos872R177.originalValue.eq_def]
    simp
  | succ k ih =>
    intro turn S hcard
    rw [minimax_step_live]
    dsimp only
    cases turn
    · by_cases hL : (live n S).Nonempty
      · have hvals : ((live n S).image (fun x => minimax n k (!false) (insert x S))).Nonempty :=
          hL.image _
        rw [dif_pos hvals]
        simp only [Bool.false_eq_true, ↓reduceIte]
        conv_rhs =>
          rw [Erdos872R177.originalValue.eq_def, dif_pos hL]
        dsimp only
        exact min'_image_eq_add_inf' (live n S) hL S.card
          (fun x => minimax n k (!false) (insert x S))
          (fun x => 1 + Erdos872R177.originalValue Erdos872R177.Player.prolonger
            (Erdos872R177.afterSelect (live n S) x))
          (fun x hx => by
            simp only [Bool.not_false]
            have hlt : (live n (insert x S)).card < (live n S).card := by
              rw [live_insert]
              exact Erdos872R177.afterSelect_card_lt (live n S) x hx
            have hx_eq := ih true (insert x S) (by omega)
            simp only [↓reduceIte] at hx_eq
            rw [hx_eq, live_insert, Finset.card_insert_of_notMem (not_mem_of_mem_live hx)]
            ring)
      · have hnot : ¬ ((live n S).image (fun x => minimax n k (!false) (insert x S))).Nonempty := by
          intro hne
          obtain ⟨_, hm⟩ := hne
          obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hm
          exact hL ⟨x, hx⟩
        rw [dif_neg hnot]
        conv_rhs =>
          rw [Erdos872R177.originalValue.eq_def, dif_neg hL]
        simp
    · by_cases hL : (live n S).Nonempty
      · have hvals : ((live n S).image (fun x => minimax n k (!true) (insert x S))).Nonempty :=
          hL.image _
        rw [dif_pos hvals]
        simp only [↓reduceIte]
        conv_rhs =>
          rw [Erdos872R177.originalValue.eq_def, dif_pos hL]
        dsimp only
        exact max'_image_eq_add_sup' (live n S) hL S.card
          (fun x => minimax n k (!true) (insert x S))
          (fun x => 1 + Erdos872R177.originalValue Erdos872R177.Player.shortener
            (Erdos872R177.afterSelect (live n S) x))
          (fun x hx => by
            simp only [Bool.not_true]
            have hlt : (live n (insert x S)).card < (live n S).card := by
              rw [live_insert]
              exact Erdos872R177.afterSelect_card_lt (live n S) x hx
            have hx_eq := ih false (insert x S) (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte] at hx_eq
            rw [hx_eq, live_insert, Finset.card_insert_of_notMem (not_mem_of_mem_live hx)]
            ring)
      · have hnot : ¬ ((live n S).image (fun x => minimax n k (!true) (insert x S))).Nonempty := by
          intro hne
          obtain ⟨_, hm⟩ := hne
          obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hm
          exact hL ⟨x, hx⟩
        rw [dif_neg hnot]
        conv_rhs =>
          rw [Erdos872R177.originalValue.eq_def, dif_neg hL]
        simp

theorem gameLength_eq_L (n : ℕ) : gameLength n = Erdos872R177.L n := by
  have hlive : live n ∅ = Erdos872R177.originalBoard n := by
    ext x
    rw [mem_live]
    simp [board, Erdos872R177.originalBoard]
  have hle : (live n ∅).card ≤ (board n).card := by
    rw [hlive]
    exact le_rfl
  change minimax n (board n).card true ∅ = Erdos872R177.L n
  unfold Erdos872R177.L
  have h := minimax_eq n (board n).card true ∅ hle
  simpa [hlive] using h

theorem not_linear_lower :
    ¬ (∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ (Nat.cast (gameLength n) : ℝ)) := by
  rintro ⟨ε, hε, hEv⟩
  have hMain := Erdos872.main
  have hLt : ∀ᶠ n : ℕ in atTop, Erdos872.originalRatio Erdos872R177.L n < ε / 2 :=
    hMain.eventually (gt_mem_nhds (by linarith))
  have hGe : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, ⟨hn1, hLow⟩, hUp⟩ := ((hGe.and hEv).and hLt).exists
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hL : (gameLength n : ℝ) = (Erdos872R177.L n : ℝ) := by exact_mod_cast gameLength_eq_L n
  have hRatio : Erdos872.originalRatio Erdos872R177.L n = (Erdos872R177.L n : ℝ) / (n : ℝ) := rfl
  rw [hRatio] at hUp
  have h1 : ε ≤ (Erdos872R177.L n : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnPos]
    linarith [hLow, hL]
  linarith

end Erdos872Bridge

theorem Conjectures.Cuts.Refutefab17ee61c8e4cf9f9a0984f : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let gameLength (n : ℕ) : ℕ :=
  let board := Finset.Icc 2 n;
  let minimax : ℕ → Bool → Finset ℕ → ℕ := Nat.rec
    (motive := fun _ => Bool → Finset ℕ → ℕ)
    (fun _ S => S.card) (fun _ next turn S =>
      let moves := (board \ S).filter (fun x => ∀ y ∈ S, ¬ x ∣ y ∧ ¬ y ∣ x);
      let vals := moves.image (fun x => next (!turn) (insert x S));
      if h : vals.Nonempty then if turn then vals.max' h else vals.min' h else S.card);
  minimax board.card true ∅;
(∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ε*(n : ℝ) ≤ (Nat.cast (gameLength n) : ℝ)) ∧
  ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (1-ε)*(n : ℝ)/2 ≤ (Nat.cast (gameLength n) : ℝ)
)) := by
  intro h
  have h1 := h.1
  change ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ε * (n : ℝ) ≤ (Nat.cast (Erdos872Bridge.gameLength n) : ℝ) at h1
  exact Erdos872Bridge.not_linear_lower h1
