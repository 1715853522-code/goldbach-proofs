import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace MertensHigh3b4d

/- Adapted from the finite Abel interval and limiting argument in MertensLowerTransfer.transfer
   (Taskc98e29c7c40440bfed306184, Apache-2.0). The primitive and the square-root error
   bound for this envelope are new. -/

open Finset Real Filter Topology MeasureTheory Asymptotics Mertens
open scoped Interval

namespace MertensSqrtTransfer

theorem strict_upper (a : ℝ) (ha : 2 ≤ a)
    (hθ : ∀ t ≥ a,
      |(∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, log (p : ℝ)) - t| ≤
        sqrt t * (log t)^2 / 20) :
    MertensLowerTransfer.strictSum a ≤ log (log a) + MertensLowerTransfer.mertensConstant +
      (3 * log a + 6) / (20 * sqrt a) := by
  have error : |E₂p a| ≤ (3 * log a + 6) / (20 * sqrt a) := by
    have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
    have hlim' := (hlim.sub_const (E₂p a)).abs
    rw [zero_sub, abs_neg] at hlim'
    apply le_of_tendsto hlim'
    filter_upwards [eventually_ge_atTop a] with b hab
    let E := fun t : ℝ => sqrt t * (log t)^2 / 20
    let F := fun t : ℝ => E t * (log t + 1) / (t^2 * (log t)^2)
    let G := fun t : ℝ => -(2 * (log t + 3)) / (20 * sqrt t)
    have htpos {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := by linarith [ht.1]
    have htlog {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < log t := log_pos (by linarith [ht.1])
    have hE : ContinuousOn E (Set.Icc a b) := by
      intro t ht
      exact ((Real.continuous_sqrt.continuousAt.mul
        ((continuousAt_log (htpos ht).ne').pow 2)).div_const 20).continuousWithinAt
    have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha hab hE (fun t ht => hθ t ht.1)
    have hint : IntervalIntegrable F volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      exact (((hE t ht).mul ((continuousAt_log (htpos ht).ne').add_const 1).continuousWithinAt).div
        (((continuousAt_id.pow 2).mul ((continuousAt_log (htpos ht).ne').pow 2)).continuousWithinAt)
        (mul_ne_zero (pow_ne_zero 2 (htpos ht).ne') (pow_ne_zero 2 (htlog ht).ne')))
    have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
      rw [Set.uIcc_of_le hab] at ht
      have hp := htpos ht
      have hl := htlog ht
      have hs := Real.sqrt_pos.mpr hp
      have hd := ((((Real.hasDerivAt_log hp.ne').add_const 3).const_mul 2).neg).div
        ((Real.hasDerivAt_sqrt hp.ne').const_mul 20) (mul_ne_zero (by norm_num) hs.ne')
      convert hd using 1
      unfold F E
      field_simp [ne_of_gt hp, ne_of_gt hl, ne_of_gt hs]
      simp only [Pi.neg_apply, show sqrt t ^ 4 = t ^ 2 by rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hp.le], Real.sq_sqrt hp.le]
      ring
    have hi : (∫ t in a..b, F t) = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have hsums : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p) =
        MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a := by
      unfold MertensLowerTransfer.primeSum
      have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
          (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
      have dis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
        (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
      rw [eq, sum_union dis]
      ring
    have endpoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
        E t / (t * log t) = log t / (20 * sqrt t) := by
      have hp := htpos ht
      have hl := htlog ht
      have hs := Real.sqrt_pos.mpr hp
      dsimp [E]
      field_simp [hp.ne', hl.ne', hs.ne']
      rw [Real.sq_sqrt hp.le]
    change _ ≤ E b / (b * log b) + E a / (a * log a) + ∫ t in a..b, F t at hinc
    rw [hi, endpoint a ⟨le_rfl, hab⟩, endpoint b ⟨hab, le_rfl⟩, hsums] at hinc
    have hid : E₂p b - E₂p a = (MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a) -
        (log (log b)-log (log a)) := by
      unfold E₂p MertensLowerTransfer.primeSum
      ring
    change |E₂p b - E₂p a| ≤ _
    rw [hid]
    apply hinc.trans
    dsimp [G]
    have hb₀ : 0 < b := by linarith
    have hs₀ : 0 < sqrt b := Real.sqrt_pos.mpr hb₀
    have ha₀ : 0 < sqrt a := Real.sqrt_pos.mpr (by linarith)
    have hlogb := htlog (t := b) ⟨hab, le_rfl⟩
    calc
      _ = (3 * log a + 6) / (20 * sqrt a) - (log b + 6) / (20 * sqrt b) := by ring
      _ ≤ _ := sub_le_self _ (by positivity)
  have h := (abs_le.mp error).2
  change MertensLowerTransfer.primeSum a - log (log a) - M ≤ _ at h
  rw [← MertensLowerTransfer.constant_eq] at h
  linarith only [h, (MertensLowerTransfer.strict_endpoints a (by linarith)).1]

end MertensSqrtTransfer

namespace MertensSqrtTransfer

/-- On the upper band the integrated square-root error fits the JS reciprocal-prime budget. -/
theorem scalar_budget {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    ((3 * Real.log x + 6) / (20 * Real.sqrt x)) ≤ 6836e-9 / Real.log x := by
  let C : ℝ := 10^15
  have hC : 0 < C := by norm_num [C]
  have hxpos : 0 < x := hC.trans_le hx
  have hlog : 0 < Real.log x := Real.log_pos (by dsimp [C] at *; linarith)
  let u := Real.sqrt (Real.sqrt (x / C))
  have hy : 1 ≤ x / C := (one_le_div hC).mpr hx
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hy)
  have hu2 : u^2 = Real.sqrt (x / C) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u^4 = x / C := by
    calc u^4 = (u^2)^2 := by ring
         _ = _ := by rw [hu2, Real.sq_sqrt (by linarith : 0 ≤ x / C)]
  have hfactor : x = C * u^4 := by rw [hu4]; field_simp
  have hlogC : Real.log C ≤ 35 := by
    calc Real.log C ≤ Real.log ((2 : ℝ)^50) :=
           Real.log_le_log hC (by norm_num [C])
         _ = 50 * Real.log 2 := Real.log_pow _ _
         _ ≤ 35 := by linarith [Real.log_two_lt_d9]
  have hlogu : Real.log x ≤ 35 * u := by
    rw [hfactor, Real.log_mul hC.ne' (by positivity), Real.log_pow u 4]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    change Real.log C + 4 * Real.log u ≤ 35 * u
    linarith
  have hsqrt : (31000000 : ℝ) * u^2 ≤ Real.sqrt x := by
    rw [hfactor, Real.sqrt_mul hC.le, show u^4 = (u^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg u)]
    exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (by norm_num) hC.le).2 (by norm_num [C])) (sq_nonneg u)
  have hp := mul_le_mul (show 3 * Real.log x + 6 ≤ 111 * u by linarith)
    hlogu hlog.le (by linarith : 0 ≤ 111 * u)
  apply (div_le_div_iff₀ (by positivity : 0 < 20 * Real.sqrt x) hlog).2
  nlinarith [sq_nonneg u]

end MertensSqrtTransfer

namespace MertensSqrtTransfer

theorem theta_envelope {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt x +
        2 * x^(1/3 : ℝ) * Real.log x ≤ Real.sqrt x * (Real.log x)^2 / 20 := by
  have hx₀ : 0 ≤ x := by linarith
  have hL : 24 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^40)
      (show (2:ℝ)^40 ≤ x from (by norm_num : (2:ℝ)^40 ≤ (10:ℝ)^15).trans hx)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hsix : (100:ℝ) ≤ x^(1/6:ℝ) := by
    calc
      (100:ℝ) = ((100:ℝ)^(6:ℝ))^(1/6:ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ x^(1/6:ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        norm_num
        linarith
  have hcubic : 100 * x^(1/3:ℝ) ≤ Real.sqrt x := by
    calc
      _ ≤ x^(1/6:ℝ) * x^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right hsix (Real.rpow_nonneg hx₀ _)
      _ = Real.sqrt x := by
        rw [← Real.rpow_add (by linarith : 0 < x), Real.sqrt_eq_rpow]
        norm_num
  have hc := mul_le_mul_of_nonneg_right hcubic (by linarith : 0 ≤ Real.log x)
  have hmain : Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) ≤
      Real.sqrt x * (Real.log x)^2 / 24 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hrest : (Real.log x)^2 / 24 + Real.log 4 + Real.log x / 50 ≤ (Real.log x)^2 / 20 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ Real.log x by linarith)]
  have hs := mul_le_mul_of_nonneg_left hrest (Real.sqrt_nonneg x)
  nlinarith only [hs, hc, hmain]

theorem nonzero_on_right (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnontriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hs
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  linarith [hRH s hz hnontriv hs₁]

end MertensSqrtTransfer

theorem reciprocal_bound (hrh : RiemannHypothesis) (x : ℝ) (hx : (10:ℝ)^15 ≤ x) :
    MertensLowerTransfer.strictSum x ≤ Real.log (Real.log x) + MertensLowerTransfer.mertensConstant +
      6836e-9 / Real.log x := by
  -- The ψ-to-θ step follows lifesize1, RhThetaBound.lean, commit 391e208f (Apache-2.0).
  have h := MertensSqrtTransfer.strict_upper x (by linarith : 2 ≤ x) (fun t ht => by
    have hψ := abs_le.mp (Conjectures.Goldbach.RhSchoenfeldPsi
      (fun _ hs hs₁ => MertensSqrtTransfer.nonzero_on_right hrh hs hs₁) t (by linarith))
    have hcor := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
    refine le_trans ?_ (MertensSqrtTransfer.theta_envelope (hx.trans ht))
    apply abs_le.mpr
    constructor <;> linarith only [hψ.1, hψ.2, hcor.1, hcor.2])
  linarith only [h, MertensSqrtTransfer.scalar_budget hx]

end MertensHigh3b4d

theorem Conjectures.Cuts.Task3b4d32ab2f171509cb772dd5 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  intro _ x hx _
  exact MertensHigh3b4d.reciprocal_bound riemannHypothesis x hx.le
