import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace PrimeSqDecay
open MeasureTheory AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def g (δ : ℝ) (t : AddCircle (1:ℝ)) : ℝ := 1/(δ+‖t‖)
noncomputable def L (δ : ℝ) : ℝ := ∫ t, g δ t ∂haarAddCircle

theorem g_pos {δ : ℝ} (h : 0 < δ) (t : AddCircle (1:ℝ)) : 0 < g δ t := by
  have := norm_nonneg t
  unfold g; positivity

theorem g_cont {δ : ℝ} (h : 0 < δ) : Continuous (g δ) := by
  unfold g
  refine continuous_const.div (continuous_const.add continuous_norm) (fun t => ?_)
  have := norm_nonneg t
  exact (by positivity : (0:ℝ) < δ+‖t‖).ne'

theorem cont_int {f : AddCircle (1:ℝ) → ℝ} (h : Continuous f) : Integrable f haarAddCircle :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem L_nonneg {δ : ℝ} (h : 0 < δ) : 0 ≤ L δ :=
  integral_nonneg (fun t => (g_pos h t).le)

theorem haar_eq : (haarAddCircle : Measure (AddCircle (1:ℝ))) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [h]; simp

theorem L_bound {δ : ℝ} (h : 0 < δ) : L δ ≤ 2*Real.log (1+1/δ) := by
  unfold L
  rw [haar_eq, ← AddCircle.intervalIntegral_preimage (1:ℝ) (-1/2) (g δ)]
  have hc : Continuous (fun x : ℝ => 1/(δ+|x|)) :=
    continuous_const.div (continuous_const.add continuous_abs) (fun x => (by positivity : (0:ℝ) < δ+|x|).ne')
  have e1 : (∫ a in (-1/2:ℝ)..(-1/2+1), g δ (a : AddCircle (1:ℝ))) =
      ∫ a in (-1/2:ℝ)..(1/2), 1/(δ+|a|) := by
    have : (-1/2+1:ℝ) = 1/2 := by norm_num
    rw [this]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have hh : ‖(a : AddCircle (1:ℝ))‖ = |a| := by
      rw [AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero]
      rw [abs_le, abs_one]; constructor <;> linarith [ha.1, ha.2]
    simp only [g, hh]
  rw [e1]
  have e2 : (∫ a in (0:ℝ)..(1/2), 1/(δ+|a|)) = Real.log ((δ+1/2)/δ) := by
    have : (∫ a in (0:ℝ)..(1/2), 1/(δ+|a|)) = ∫ a in (0:ℝ)..(1/2), (fun y => 1/y) (δ+a) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le (by norm_num)] at ha
      simp only [abs_of_nonneg ha.1]
    rw [this, intervalIntegral.integral_comp_add_left (fun y => 1/y) δ, integral_one_div_of_pos (by linarith) (by linarith)]
    simp
  have e3 : (∫ a in (-1/2:ℝ)..0, 1/(δ+|a|)) = ∫ a in (0:ℝ)..(1/2), 1/(δ+|a|) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) (fun a : ℝ => 1/(δ+|a|))
    simp only [abs_neg, neg_zero] at this
    rw [this]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), e3, e2]
  have : Real.log ((δ+1/2)/δ) ≤ Real.log (1+1/δ) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ h]
    have : (1+1/δ)*δ = δ+1 := by field_simp
    rw [this]; linarith
  linarith

theorem g_mul {δ : ℝ} (h : 0 < δ) (s t : AddCircle (1:ℝ)) :
    g δ s * g δ t ≤ g δ (s+t) * (g δ s + g δ t) := by
  unfold g
  have hs := norm_nonneg s
  have ht := norm_nonneg t
  have hst := norm_nonneg (s+t)
  have tri := norm_add_le s t
  have a : 0 < δ+‖s‖ := by positivity
  have b : 0 < δ+‖t‖ := by positivity
  have c : 0 < δ+‖s+t‖ := by positivity
  rw [div_add_div _ _ a.ne' b.ne', div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (δ+‖s‖)*(δ+‖t‖) := by positivity
  nlinarith

theorem far_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1:ℝ)) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖) (far : ∀ i ∈ J, s/2 ≤ ‖f i‖) :
    ∑ i ∈ J, 1/‖f i‖ ≤ 7*L s/s := by
  classical
  let B := fun i => Metric.closedBall (f i) (s/4)
  have hmeas (i : ι) : MeasurableSet (B i) := measurableSet_closedBall
  have hvol (i : ι) : haarAddCircle.real (B i) = s/2 := by
    rw [haar_eq, Measure.real, AddCircle.volume_closedBall, min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdisj : Set.PairwiseDisjoint (↑J : Set ι) B := by
    intro i hi j hj hij
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    have := hsep i hi j hj hij
    linarith
  have hi (i : ι) (hiJ : i ∈ J) : 1/‖f i‖ ≤ (7/s) * ∫ t in B i, g s t ∂haarAddCircle := by
    have hf := far i hiJ
    have hf0 : 0 < ‖f i‖ := by linarith
    have low : (s/2) * (2/(7*‖f i‖)) ≤ ∫ t in B i, g s t ∂haarAddCircle := by
      have hconst : ∫ t in B i, (2/(7*‖f i‖)) ∂haarAddCircle = (s/2)*(2/(7*‖f i‖)) := by
        rw [setIntegral_const, hvol, smul_eq_mul]
      rw [← hconst]
      apply setIntegral_mono_on (integrable_const _).integrableOn (cont_int (g_cont hs)).integrableOn (hmeas i)
      intro t ht
      have ht' : ‖t - f i‖ ≤ s/4 := by rw [← dist_eq_norm]; exact ht
      have h1 : ‖t‖ ≤ ‖f i‖ + s/4 := by
        calc ‖t‖ = ‖f i + (t - f i)‖ := by congr 1; abel
          _ ≤ ‖f i‖ + ‖t - f i‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      unfold g
      have := norm_nonneg t
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc 1/‖f i‖ = (7/s)*((s/2)*(2/(7*‖f i‖))) := by field_simp
      _ ≤ _ := by gcongr
  calc ∑ i ∈ J, 1/‖f i‖ ≤ ∑ i ∈ J, (7/s) * ∫ t in B i, g s t ∂haarAddCircle := sum_le_sum hi
    _ = (7/s) * ∑ i ∈ J, ∫ t in B i, g s t ∂haarAddCircle := by rw [mul_sum]
    _ = (7/s) * ∫ t in ⋃ i ∈ J, B i, g s t ∂haarAddCircle := by
        rw [integral_biUnion_finset J (fun i _ => hmeas i) hdisj (fun i _ => (cont_int (g_cont hs)).integrableOn)]
    _ ≤ (7/s) * L s := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral (cont_int (g_cont hs)) (Filter.Eventually.of_forall (fun t => (g_pos hs t).le))
    _ = _ := by ring

theorem sep_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1:ℝ)) (w : ι → ℝ) {s D : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖) (hD : 0 ≤ D) (hw : ∀ i ∈ J, w i ≤ D)
    (hw' : ∀ i ∈ J, s/2 ≤ ‖f i‖ → w i ≤ 1/‖f i‖) :
    ∑ i ∈ J, w i ≤ D + 7*L s/s := by
  classical
  rw [← sum_filter_add_sum_filter_not J (fun i => ‖f i‖ < s/2)]
  apply add_le_add
  · have hc : (J.filter (fun i => ‖f i‖ < s/2)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      by_contra hab
      simp only [mem_filter] at ha hb
      have h1 := hsep a ha.1 b hb.1 hab
      have h2 := norm_sub_le (f a) (f b)
      linarith [ha.2, hb.2]
    calc ∑ i ∈ J.filter (fun i => ‖f i‖ < s/2), w i ≤ (J.filter (fun i => ‖f i‖ < s/2)).card • D :=
          sum_le_card_nsmul _ _ _ (fun i hi => hw i (mem_filter.mp hi).1)
      _ ≤ 1 • D := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD
      _ = D := one_nsmul _
  · have hmem (i : ι) (hi : i ∈ J.filter (fun i => ¬ ‖f i‖ < s/2)) : i ∈ J ∧ s/2 ≤ ‖f i‖ := by
      simpa only [mem_filter, not_lt] using hi
    calc _ ≤ ∑ i ∈ J.filter (fun i => ¬ ‖f i‖ < s/2), 1/‖f i‖ :=
          sum_le_sum (fun i hi => hw' i (hmem i hi).1 (hmem i hi).2)
      _ ≤ _ := far_sum _ f hs hs1 (fun i hi j hj => hsep i (hmem i hi).1 j (hmem j hj).1) (fun i hi => (hmem i hi).2)

/-- A nonzero rational point with denominator `q` is at distance at least `1/q` from zero. -/
theorem rat_norm (n : ℤ) (q : ℕ) (hq : 0 < q) (h : ¬ (q:ℤ) ∣ n) :
    1/(q:ℝ) ≤ ‖(((n:ℝ)/(q:ℝ) : ℝ) : AddCircle (1:ℝ))‖ := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [AddCircle.norm_eq]
  set k := round ((1:ℝ)⁻¹ * ((n:ℝ)/(q:ℝ))) with hk
  have e : (n:ℝ)/(q:ℝ) - (k:ℝ)*1 = ((n - k*q : ℤ):ℝ)/(q:ℝ) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hq']
  apply div_le_div_of_nonneg_right _ hq'.le
  have hne : n - k*q ≠ 0 := by
    intro h0
    exact h ⟨k, by linarith⟩
  exact_mod_cast Int.one_le_abs hne

theorem row_sum (m : ℕ) (hm : 0 < m) (x : AddCircle (1:ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∑ a ∈ range m, g δ (x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ))) ≤
      m*(1/(m*δ+‖m • x‖) + 7*L (1/(m:ℝ))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := sep_sum (range m) (fun a => x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ)))
    (fun a => g δ (x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ)))) (s := 1/(m:ℝ))
    (D := m*(1/(m*δ+‖m • x‖))) (by positivity) (by rw [div_le_one hm']; exact hm1) ?_ (by positivity) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    field_simp
  · intro a ha b hb hab
    have e : x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ)) - (x - (((b:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ))) =
        ((((b:ℤ)-(a:ℤ) : ℤ):ℝ)/(m:ℝ) : ℝ) := by
      push_cast
      rw [sub_div, AddCircle.coe_sub]; abel
    rw [e]
    apply rat_norm _ m hm
    intro hd
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro a ha
    have hp : m • (x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ))) = m • x := by
      rw [smul_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      have : (m:ℝ)*((a:ℝ)/(m:ℝ)) = ((a:ℤ):ℝ) := by push_cast; field_simp
      rw [this]
      have hz : (((a:ℤ):ℝ) : AddCircle (1:ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨(a:ℤ), by simp⟩
      rw [hz, sub_zero]
    have hn := norm_nsmul_le (n := m) (a := x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ)))
    rw [hp] at hn
    unfold g
    have h0 := norm_nonneg (x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ)))
    have h1 := norm_nonneg (m • x)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro a ha hfar
    unfold g
    have : 0 < ‖x - (((a:ℝ)/(m:ℝ) : ℝ) : AddCircle (1:ℝ))‖ := lt_of_lt_of_le (by positivity) hfar
    apply one_div_le_one_div_of_le this
    linarith

theorem dist_lower {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a.natAbs q)
    (hx : |x-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) (n : ℤ) (hn : n ≠ 0) (hnq : 2*|n| ≤ q) :
    1/(2*(q:ℝ)) ≤ ‖((((n:ℝ)*x : ℝ)) : AddCircle (1:ℝ))‖ := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hnd : ¬ (q:ℤ) ∣ n*a := by
    intro hd
    have hc : IsCoprime (q:ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    have hd' := hc.dvd_of_dvd_mul_right hd
    have hp := abs_pos.mpr hn
    exact hn (Int.eq_zero_of_abs_lt_dvd hd' (by omega))
  have h1 := rat_norm (n*a) q hq hnd
  have e : (((n:ℝ)*x : ℝ) : AddCircle (1:ℝ)) =
      ((((n*a:ℤ):ℝ)/(q:ℝ) : ℝ) : AddCircle (1:ℝ)) + (((n:ℝ)*(x-(a:ℝ)/(q:ℝ)) : ℝ) : AddCircle (1:ℝ)) := by
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring
  have h2 : ‖(((n:ℝ)*(x-(a:ℝ)/(q:ℝ)) : ℝ) : AddCircle (1:ℝ))‖ ≤ 1/(2*(q:ℝ)) := by
    have hle : ‖(((n:ℝ)*(x-(a:ℝ)/(q:ℝ)) : ℝ) : AddCircle (1:ℝ))‖ ≤ |(n:ℝ)*(x-(a:ℝ)/(q:ℝ))| := by
      rw [AddCircle.norm_eq]
      have := round_le ((1:ℝ)⁻¹ * ((n:ℝ)*(x-(a:ℝ)/(q:ℝ)))) 0
      simpa using this
    refine hle.trans ?_
    rw [abs_mul]
    have hnr : |(n:ℝ)| ≤ q/2 := by
      have : (2*|n| : ℤ) ≤ q := hnq
      have : (2*|(n:ℝ)|) ≤ q := by exact_mod_cast this
      linarith
    calc abs (n:ℝ) * abs (x-(a:ℝ)/(q:ℝ)) ≤ (q/2)*(1/(q:ℝ)^2) := by gcongr
      _ = _ := by field_simp
  rw [e]
  have h3 := norm_sub_le_norm_add ((((n*a:ℤ):ℝ)/(q:ℝ) : ℝ) : AddCircle (1:ℝ)) (((n:ℝ)*(x-(a:ℝ)/(q:ℝ)) : ℝ) : AddCircle (1:ℝ))
  have : 1/(q:ℝ) = 1/(2*(q:ℝ)) + 1/(2*(q:ℝ)) := by field_simp; norm_num
  linarith

theorem vino {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a.natAbs q)
    (hx : |x-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1/((m:ℝ)*δ+‖m • (x : AddCircle (1:ℝ))‖) ≤
      2*q + (2/(q*δ))*∑ s ∈ Icc 1 R, 1/(s:ℝ) + (2*R+q)*14*L (1/(2*(q:ℝ))) := by
  classical
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  let h := (q+1)/2
  have hh : 0 < h := by dsimp [h]; omega
  have hhq : (q:ℝ) ≤ 2*h := by
    have : q ≤ 2*h := by dsimp [h]; omega
    exact_mod_cast this
  have hσ0 : (0:ℝ) < 1/(2*(q:ℝ)) := by positivity
  have hσ1 : 1/(2*(q:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let D : ℕ → ℝ := fun s => if s = 0 then 2*q else 2/(q*δ)*(1/(s:ℝ))
  have hD (s : ℕ) : 0 ≤ D s := by dsimp [D]; split_ifs <;> positivity
  have fib (s : ℕ) : ∑ m ∈ (Icc 1 R).filter (fun m => m/h = s), 1/((m:ℝ)*δ+‖m • (x : AddCircle (1:ℝ))‖) ≤
      D s + 7*L (1/(2*(q:ℝ)))/(1/(2*(q:ℝ))) := by
    apply sep_sum _ (fun m : ℕ => m • (x : AddCircle (1:ℝ))) _ hσ0 hσ1 _ (hD s)
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm.1.1
      have hnn := norm_nonneg (m • (x : AddCircle (1:ℝ)))
      dsimp only [D]
      split_ifs with hs
      · have hlt : m < h := by
          have := hm.2
          rw [hs, Nat.div_eq_zero_iff] at this
          omega
        have hl := dist_lower hq hcop hx (m:ℤ) (by omega) (by rw [abs_of_nonneg (by omega)]; dsimp [h] at hlt; omega)
        have e : (((((m:ℤ):ℝ)*x : ℝ)) : AddCircle (1:ℝ)) = m • (x : AddCircle (1:ℝ)) := by
          rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; push_cast; rfl
        rw [e] at hl
        calc 1/((m:ℝ)*δ+‖m • (x : AddCircle (1:ℝ))‖) ≤ 1/(1/(2*(q:ℝ))) := by
              apply one_div_le_one_div_of_le hσ0
              have : 0 < (m:ℝ)*δ := by positivity
              linarith
          _ = _ := by field_simp
      · have hs' : 0 < s := Nat.pos_of_ne_zero hs
        have hsr : (0:ℝ) < s := by exact_mod_cast hs'
        have hge : s*h ≤ m := by rw [← hm.2]; exact Nat.div_mul_le_self m h
        have hger : (s:ℝ)*h ≤ m := by exact_mod_cast hge
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (q:ℝ)*s ≤ 2*m := by nlinarith
        nlinarith
    · intro m hm hfar
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm.1.1
      apply one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hfar)
      have : 0 < (m:ℝ)*δ := by positivity
      linarith
    · intro m hm n hn hmn
      simp only [mem_filter, mem_Icc] at hm hn
      have hm2 := hm.2
      have hn2 := hn.2
      have e : m • (x : AddCircle (1:ℝ)) - n • (x : AddCircle (1:ℝ)) =
          ((((((m:ℤ)-(n:ℤ) : ℤ)):ℝ)*x : ℝ) : AddCircle (1:ℝ)) := by
        rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, nsmul_eq_mul, nsmul_eq_mul]
        congr 1; push_cast; ring
      rw [e]
      apply dist_lower hq hcop hx
      · omega
      · have a1 := Nat.div_add_mod m h
        have a2 := Nat.div_add_mod n h
        have b1 := Nat.mod_lt m hh
        have b2 := Nat.mod_lt n hh
        rw [hm2] at a1
        rw [hn2] at a2
        have hz : (m:ℤ)-n = ((m % h:ℕ):ℤ)-((n % h:ℕ):ℤ) := by
          have c1 : (m:ℤ) = (h*s:ℕ)+(m % h:ℕ) := by exact_mod_cast a1.symm
          have c2 : (n:ℤ) = (h*s:ℕ)+(n % h:ℕ) := by exact_mod_cast a2.symm
          rw [c1, c2]; ring
        rw [hz]
        have : |((m % h:ℕ):ℤ)-((n % h:ℕ):ℤ)| ≤ h-1 := by rw [abs_le]; constructor <;> omega
        have : 2*(h:ℤ) ≤ q+1 := by dsimp [h]; omega
        omega
  have hmaps : ∀ m ∈ Icc 1 R, m/h ∈ range (R/h+1) := by
    intro m hm
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hm).2)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum (fun s _ => fib s)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  apply add_le_add
  · rw [sum_range_succ']
    have hD0 : D 0 = 2*q := by simp [D]
    rw [hD0, add_comm]
    apply add_le_add le_rfl
    rw [mul_sum]
    have hRh : R/h ≤ R := Nat.div_le_self _ _
    calc ∑ s ∈ range (R/h), D (s+1) ≤ ∑ s ∈ range R, D (s+1) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hRh) (fun s _ _ => hD _)
      _ = ∑ s ∈ Icc 1 R, 2/(q*δ)*(1/(s:ℝ)) := by
          rw [range_eq_Ico, sum_Ico_add' (fun s => D s) 0 R 1]
          have : Ico (0+1) (R+1) = Icc 1 R := by ext; simp
          rw [this]
          apply sum_congr rfl
          intro s hs
          have : s ≠ 0 := by have := (mem_Icc.mp hs).1; omega
          simp [D, this]
  · have hLn := L_nonneg hσ0
    have e : 7*L (1/(2*(q:ℝ)))/(1/(2*(q:ℝ))) = 14*q*L (1/(2*(q:ℝ))) := by
      generalize L (1/(2*(q:ℝ))) = z
      field_simp; ring
    rw [e]
    have hc : ((R/h+1 : ℕ):ℝ)*q ≤ 2*R+q := by
      have h1 : ((R/h : ℕ):ℝ)*h ≤ R := by exact_mod_cast Nat.div_mul_le_self R h
      have h2 : (0:ℝ) ≤ ((R/h : ℕ):ℝ) := Nat.cast_nonneg _
      push_cast
      push_cast at h1 h2
      nlinarith
    calc _ = (((R/h+1 : ℕ):ℝ)*q)*(14*L (1/(2*(q:ℝ)))) := by ring
      _ ≤ (2*R+q)*(14*L (1/(2*(q:ℝ)))) := by gcongr
      _ = _ := by ring

end PrimeSqDecay

namespace PrimeSqDecay
open MeasureTheory AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem lift_small (t : AddCircle (1:ℝ)) : ∃ y : ℝ, (y : AddCircle (1:ℝ)) = t ∧ ‖t‖ = |y| ∧ |y| ≤ 1/2 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨z - round z, ?_, ?_, abs_sub_round z⟩
  · rw [AddCircle.coe_sub]
    have : ((round z : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round z, by simp⟩
    rw [this, sub_zero]
  · have := AddCircle.norm_eq (p := (1:ℝ)) (x := z)
    simpa using this

theorem fourier_one_lower (t : AddCircle (1:ℝ)) : 4*‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  obtain ⟨y, rfl, hn, hy⟩ := lift_small t
  rw [hn, fourier_coe_apply]
  have e : 2 * (Real.pi:ℂ) * Complex.I * ((1:ℤ):ℂ) * (y:ℂ) / ((1:ℝ):ℂ) = Complex.I * ((2*Real.pi*y : ℝ):ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one]
  have e2 : 2*Real.pi*y/2 = Real.pi*y := by ring
  rw [e2, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi*|y|) (by positivity) (by nlinarith)
  have e3 : 2/Real.pi*(Real.pi*|y|) = 2*|y| := by field_simp
  rw [e3] at h
  have e4 : |Real.sin (Real.pi*y)| = |Real.sin (Real.pi*|y|)| := by
    rcases abs_cases y with ⟨h1,_⟩ | ⟨h1,_⟩ <;> rw [h1]
    rw [mul_neg, Real.sin_neg, abs_neg]
  rw [e4]
  have := le_abs_self (Real.sin (Real.pi*|y|))
  linarith

noncomputable def D (N : ℕ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑ m ∈ range N, ((Real.exp ((m:ℝ)/N) : ℝ):ℂ) * (fourier (m:ℤ) t : ℂ)

theorem D_cont (N : ℕ) : Continuous (D N) := by
  unfold D
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul (fourier (m:ℤ)).continuous)

theorem fourier_pow (m : ℕ) (t : AddCircle (1:ℝ)) : (fourier (m:ℤ) t : ℂ) = (fourier 1 t : ℂ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← ih, Nat.cast_succ, fourier_add]

theorem D_bound {N : ℕ} (hN : 0 < N) (t : AddCircle (1:ℝ)) : ‖D N t‖ ≤ 4*g (1/(N:ℝ)) t := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : ‖D N t‖ ≤ 3*N := by
    unfold D
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ range N, ‖((Real.exp ((m:ℝ)/N) : ℝ):ℂ) * (fourier (m:ℤ) t : ℂ)‖ ≤ 3 := by
      intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hf : ‖(fourier (m:ℤ) t : ℂ)‖ = 1 := by simp
      rw [hf, mul_one]
      refine le_trans (Real.exp_le_exp.mpr ?_) he
      rw [div_le_one hN']
      exact_mod_cast (mem_range.mp hm).le
    refine (sum_le_sum this).trans ?_
    simp; linarith
  let z : ℂ := ((Real.exp (1/(N:ℝ)) : ℝ):ℂ) * (fourier 1 t : ℂ)
  have hz : D N t = ∑ m ∈ range N, z^m := by
    unfold D
    apply sum_congr rfl
    intro m _
    dsimp only [z]
    rw [mul_pow, ← fourier_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; ring
  have hmul : D N t * (z-1) = z^N-1 := by rw [hz]; exact geom_sum_mul z N
  have hw : ‖(fourier 1 t : ℂ)‖ = 1 := by simp
  have hzN : ‖z^N-1‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    dsimp only [z]
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    have : (N:ℝ)*(1/(N:ℝ)) = 1 := by field_simp
    rw [this]; linarith
  have hz1 : 4*‖t‖ ≤ ‖z-1‖ := by
    refine (fourier_one_lower t).trans ?_
    set w : ℂ := (fourier 1 t : ℂ) with hwdef
    set r := Real.exp (1/(N:ℝ)) with hr
    have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_exp (by positivity)
    have hsq : w.re^2+w.im^2 = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      nlinarith
    have hre : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
    have h2 : ‖w-1‖^2 ≤ ‖z-1‖^2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hzz : z = (r:ℂ)*w := rfl
      have zr : (z-1).re = r*w.re-1 := by rw [hzz, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
      have zi : (z-1).im = r*w.im := by rw [hzz, Complex.sub_im, Complex.im_ofReal_mul, Complex.one_im, sub_zero]
      rw [zr, zi]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      nlinarith [sq_nonneg (r-1), mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hre)]
    exact le_of_sq_le_sq h2 (norm_nonneg _)
  have h2 : ‖t‖*‖D N t‖ ≤ 1 := by
    have : ‖D N t‖*‖z-1‖ ≤ 4 := by rw [← norm_mul, hmul]; exact hzN
    have hd := norm_nonneg (D N t)
    nlinarith [mul_le_mul_of_nonneg_left hz1 hd]
  unfold g
  have ht := norm_nonneg t
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have : ‖D N t‖*(1/(N:ℝ)) ≤ 3 := by
    rw [mul_one_div, div_le_iff₀ hN']; exact h1
  nlinarith

theorem fourier_sub' (m : ℤ) (x t : AddCircle (1:ℝ)) :
    (fourier m x : ℂ) * (fourier (-m) t : ℂ) = (fourier m (x-t) : ℂ) := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, toCircle_add, smul_neg, neg_smul, Circle.coe_mul]

open GoldbachDensityCircle in
theorem repr {N : ℕ} (hN : 0 < N) (x : AddCircle (1:ℝ)) :
    ∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ):ℂ) * (fourier (m:ℤ) x : ℂ) =
      ∫ t, D N (x-t) * positiveFrequencySeries (mangoldtWeight N) t ∂haarAddCircle := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0:ℝ) < N := by linarith
  have hs := mangoldtWeight_summable hN1
  have hc := series_continuous hs
  have e : ∀ t, D N (x-t) * positiveFrequencySeries (mangoldtWeight N) t =
      ∑ m ∈ range N, (((Real.exp ((m:ℝ)/N) : ℝ):ℂ) * (fourier (m:ℤ) x : ℂ)) *
        ((fourier (-(m:ℤ)) t : ℂ) • positiveFrequencySeries (mangoldtWeight N) t) := by
    intro t
    unfold D
    rw [sum_mul]
    apply sum_congr rfl
    intro m _
    rw [← fourier_sub', smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro m _
    rw [integral_const_mul]
    have := series_coefficient_nat hs m
    rw [fourierCoeff] at this
    rw [this]
    unfold mangoldtWeight
    push_cast
    have he : Complex.exp ((m:ℂ)/(N:ℂ)) * Complex.exp (-(m:ℂ)/(N:ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
    linear_combination (-(ArithmeticFunction.vonMangoldt m : ℂ) * (fourier (m:ℤ) x : ℂ)) * he
  · intro m _
    apply Integrable.const_mul
    exact (((fourier (-(m:ℤ))).continuous.smul hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def pt (q a : ℕ) : AddCircle (1:ℝ) := (((a:ℝ)/(q:ℝ) : ℝ) : AddCircle (1:ℝ))

open GoldbachDensityCircle in
theorem profile_bound {X : ℝ} (hX : 0 < X) (q : ℕ) (b : ℝ) :
    ‖GoldbachDensity.majorProfile X q b‖ ≤ 2*(1/(q.totient:ℝ))*(1/(1/X+|b|)) := by
  unfold GoldbachDensity.majorProfile
  have hden : (1/X+|b|)/2 ≤ ‖(((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I)‖ := by
    have h1 := Complex.abs_re_le_norm (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I)
    have h2 := Complex.abs_im_le_norm (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I)
    have r : (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I).re = X⁻¹ := by simp [Complex.mul_re, Complex.mul_im]
    have i : (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I).im = -(2*Real.pi*b) := by simp [Complex.mul_re, Complex.mul_im]
    rw [r, abs_of_pos (inv_pos.mpr hX)] at h1
    rw [i, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)] at h2
    have : |b| ≤ 2*Real.pi*|b| := by nlinarith [Real.pi_gt_three, abs_nonneg b]
    rw [one_div]; linarith
  have hpos : 0 < 1/X+|b| := by positivity
  rw [norm_div, norm_div]
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [Complex.norm_natCast]
  calc _ ≤ (1/(q.totient:ℝ))/((1/X+|b|)/2) := by gcongr
    _ = _ := by field_simp

open GoldbachDensityCircle in
theorem F_bound (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) {η : ℝ} (he : 0<η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 256 ≤ N → ∀ t : AddCircle (1:ℝ),
      ‖positiveFrequencySeries (mangoldtWeight N) t‖ ≤ C*(N:ℝ)^(3/4+η) +
        2*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) (t-pt q a) := by
  obtain ⟨C,hC,H⟩ := GoldbachDensity.rational_arc_error hGRH he
  refine ⟨C,hC,?_⟩
  intro N hN t
  have hN' : (256:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hδ : (0:ℝ) < 1/(N:ℝ) := by positivity
  obtain ⟨y, rfl, -, -⟩ := lift_small t
  have hR : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le y hR
  let q := r.den
  have hq : 0 < q := r.den_pos
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  let a : ℕ := (r.num % (q:ℤ)).toNat
  have ha0 : 0 ≤ r.num % (q:ℤ) := Int.emod_nonneg _ (by omega)
  have ha : (a:ℤ) = r.num % (q:ℤ) := Int.toNat_of_nonneg ha0
  have haq : a < q := by have := Int.emod_lt_of_pos r.num (by omega : (0:ℤ) < q); omega
  have hmod : r.num = (q:ℤ)*(r.num/(q:ℤ)) + a := by rw [ha]; exact (Int.mul_ediv_add_emod _ _).symm
  have hcop : a.Coprime q := by
    have h : IsCoprime r.num (q:ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
    have h2 := h.add_mul_left_left (-(r.num/(q:ℤ)))
    have e : r.num + (q:ℤ)*(-(r.num/(q:ℤ))) = a := by linarith
    rw [e] at h2
    exact Nat.isCoprime_iff_coprime.mp h2
  let b : ℝ := y - (r:ℝ)
  have hsR : Real.sqrt N ≤ N.sqrt+1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Nat.lt_succ_sqrt' N
    exact_mod_cast this.le
  have hqs : (q:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    have : q^2 ≤ N := (Nat.pow_le_pow_left hr2 2).trans (Nat.sqrt_le' N)
    exact_mod_cast this
  have hsq0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hb : |b| ≤ (2/Real.sqrt N)/q := by
    refine hr1.trans ?_
    rw [div_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.sqrt N * q ≤ (N.sqrt+1)*q := by gcongr
    have h0 : 0 < Real.sqrt N * q := by positivity
    change 1*(Real.sqrt N*q) ≤ 2*(((N.sqrt:ℝ)+1)*q)
    linarith
  have hrr : (r:ℝ) = (r.num:ℝ)/(q:ℝ) := by exact_mod_cast (Rat.cast_def (K := ℝ) r)
  have hy : ((b+arcCenter (q,a) : ℝ) : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ)) := by
    have e : b + arcCenter (q,a) = y - ((r.num/(q:ℤ) : ℤ):ℝ) := by
      dsimp only [b, arcCenter]
      rw [hrr]
      have : (r.num:ℝ) = (q:ℝ)*((r.num/(q:ℤ):ℤ):ℝ) + a := by exact_mod_cast hmod
      rw [this]; field_simp; ring
    rw [e, AddCircle.coe_sub]
    have : (((r.num/(q:ℤ) : ℤ):ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨r.num/(q:ℤ), by simp⟩
    rw [this, sub_zero]
  have hH := H N (q,a) b hN' hq hcop hqs hb
  rw [hy] at hH
  have hprof := profile_bound hNpos q b
  have hg : 1/(1/(N:ℝ)+|b|) ≤ g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a) := by
    unfold g
    have e : (y : AddCircle (1:ℝ))-pt q a = ((b:ℝ) : AddCircle (1:ℝ)) := by
      rw [← hy, AddCircle.coe_add]
      unfold pt arcCenter
      simp
    rw [e]
    have hle : ‖((b:ℝ) : AddCircle (1:ℝ))‖ ≤ |b| := by
      rw [AddCircle.norm_eq]
      have := round_le ((1:ℝ)⁻¹ * b) 0
      simpa using this
    apply one_div_le_one_div_of_le
    · have := norm_nonneg ((b:ℝ) : AddCircle (1:ℝ)); positivity
    · linarith
  have hterm : (1/(q.totient:ℝ))*g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a) ≤
      ∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a) := by
    have gp := fun q a => (g_pos hδ ((y : AddCircle (1:ℝ))-pt q a)).le
    refine le_trans ?_ (single_le_sum (f := fun q : ℕ => (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a)) (fun q _ => ?_) (mem_Icc.mpr ⟨hq, hr2⟩ : q ∈ Icc 1 N.sqrt))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact single_le_sum (f := fun a => g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a)) (fun a _ => gp q a) (mem_range.mpr haq)
    · exact mul_nonneg (by positivity) (sum_nonneg (fun a _ => gp q a))
  have tri := norm_le_norm_sub_add (positiveFrequencySeries (mangoldtWeight N) (y : AddCircle (1:ℝ))) (GoldbachDensity.majorProfile N q b)
  have hm : 2*(1/(q.totient:ℝ))*(1/(1/(N:ℝ)+|b|)) ≤ 2*((1/(q.totient:ℝ))*g (1/(N:ℝ)) ((y : AddCircle (1:ℝ))-pt q a)) := by
    rw [mul_assoc]; gcongr
  linarith

open GoldbachDensityCircle in
theorem S_bound {N : ℕ} (hN : 0 < N) (x : AddCircle (1:ℝ)) {E : ℝ}
    (hF : ∀ t : AddCircle (1:ℝ), ‖positiveFrequencySeries (mangoldtWeight N) t‖ ≤ E +
        2*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) (t-pt q a)) :
    ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ):ℂ) * (fourier (m:ℤ) x : ℂ)‖ ≤
      4*L (1/(N:ℝ))*(E + 4*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) (x-pt q a)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  set δ := 1/(N:ℝ) with hδd
  have hδ : 0 < δ := by positivity
  rw [repr hN x]
  have hc := g_cont hδ
  have c1 : Continuous (fun t => g δ (x-t)) := hc.comp (continuous_const.sub continuous_id)
  have c2 (c : AddCircle (1:ℝ)) : Continuous (fun t => g δ (t-c)) := hc.comp (continuous_id.sub continuous_const)
  have cF := (series_continuous (mangoldtWeight_summable hN1))
  let Z : AddCircle (1:ℝ) → ℝ := fun t => 4*(E*g δ (x-t)) + 8*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))
  have cq (q : ℕ) : Continuous (fun t => (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) := by
    refine Continuous.mul continuous_const ?_
    refine continuous_finsetSum (range q) (f := fun a t => g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) ?_
    intro a _
    exact continuous_const.mul (c1.add (c2 _))
  have cs : Continuous (fun t => ∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) :=
    continuous_finsetSum (Icc 1 N.sqrt) (f := fun q t => (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) (fun q _ => cq q)
  have cZ : Continuous Z := (continuous_const.mul (continuous_const.mul c1)).add (continuous_const.mul cs)
  have hpt (t : AddCircle (1:ℝ)) : ‖D N (x-t) * positiveFrequencySeries (mangoldtWeight N) t‖ ≤ Z t := by
    rw [norm_mul]
    have h1 := D_bound hN (x-t)
    rw [← hδd] at h1
    have gp := (g_pos hδ (x-t)).le
    calc _ ≤ (4*g δ (x-t))*(E + 2*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (t-pt q a)) :=
          mul_le_mul h1 (hF t) (norm_nonneg _) (by positivity)
      _ = 4*(E*g δ (x-t)) + 8*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-t)*g δ (t-pt q a) := by
          rw [mul_add]
          congr 1
          · ring
          · rw [mul_sum, mul_sum, mul_sum]
            apply sum_congr rfl; intro q _
            simp only [← mul_sum]; ring
      _ ≤ Z t := by
          dsimp only [Z]
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro q _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum
          intro a _
          have := g_mul hδ (x-t) (t-pt q a)
          have e : x-t+(t-pt q a) = x-pt q a := by abel
          rwa [e] at this
  have iL : ∫ t, g δ (x-t) ∂haarAddCircle = L δ := integral_sub_left_eq_self (μ := haarAddCircle) (g δ) x
  have iR (c : AddCircle (1:ℝ)) : ∫ t, g δ (t-c) ∂haarAddCircle = L δ := integral_sub_right_eq_self (μ := haarAddCircle) (g δ) c
  have hZ : ∫ t, Z t ∂haarAddCircle = 4*L δ*(E + 4*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)) := by
    dsimp only [Z]
    have i1 := cont_int c1
    have ia (q a : ℕ) : Integrable (fun t => g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) haarAddCircle :=
      cont_int (continuous_const.mul (c1.add (c2 _)))
    have iq (q : ℕ) : Integrable (fun t => (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a))) haarAddCircle :=
      (integrable_finsetSum _ (fun a _ => ia q a)).const_mul _
    rw [integral_add ((i1.const_mul E).const_mul 4) ((integrable_finsetSum _ (fun q _ => iq q)).const_mul 8),
      integral_const_mul, integral_const_mul, iL, integral_const_mul, integral_finsetSum _ (fun q _ => iq q)]
    have : ∀ q ∈ Icc 1 N.sqrt, ∫ t, (1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a)) ∂haarAddCircle =
        (2*L δ)*((1/(q.totient:ℝ))*∑ a ∈ range q, g δ (x-pt q a)) := by
      intro q _
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => ia q a)]
      have : ∀ a ∈ range q, ∫ t, g δ (x-pt q a)*(g δ (x-t)+g δ (t-pt q a)) ∂haarAddCircle = (2*L δ)*g δ (x-pt q a) := by
        intro a _
        rw [integral_const_mul, integral_add i1 (cont_int (c2 _)), iL, iR]; ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [sum_congr rfl this, ← mul_sum]; ring
  calc _ ≤ ∫ t, Z t ∂haarAddCircle :=
        norm_integral_le_of_norm_le (cont_int cZ) (Filter.Eventually.of_forall hpt)
    _ = _ := hZ

end PrimeSqDecay

namespace PrimeSqDecay
open MeasureTheory AddCircle Finset

noncomputable def ell (N : ℕ) : ℝ := 2*Real.log (1+4*(N:ℝ))

theorem ell_ge {N : ℕ} (hN : 1 ≤ N) : 1 ≤ ell N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold ell
  have h : Real.exp 1 ≤ 1+4*(N:ℝ) := by linarith [Real.exp_one_lt_d9]
  have := (Real.le_log_iff_exp_le (by positivity)).mpr h
  linarith

theorem L_ell {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : 1/δ ≤ 4*(N:ℝ)) : L δ ≤ ell N := by
  refine (L_bound hδ).trans ?_
  unfold ell
  have : 0 < 1/δ := by positivity
  gcongr

theorem harm_ell {N R : ℕ} (hN : 1 ≤ N) (hR : R ≤ N) : ∑ s ∈ Icc 1 R, 1/(s:ℝ) ≤ ell N := by
  have h := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : ∑ s ∈ Icc 1 R, 1/(s:ℝ) = ∑ s ∈ Icc 1 R, (s:ℝ)⁻¹ := by simp only [one_div]
  rw [e]
  refine h.trans ?_
  have h1 := ell_ge hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log R ≤ Real.log (1+4*(N:ℝ)) := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0]; simp; apply Real.log_nonneg; linarith
    · apply Real.log_le_log (by exact_mod_cast h0)
      have : (R:ℝ) ≤ N := by exact_mod_cast hR
      linarith
  have h2 : Real.exp 1 ≤ 1+4*(N:ℝ) := by linarith [Real.exp_one_lt_d9]
  have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
  unfold ell; linarith

/-- The Vinogradov sum with every logarithm replaced by `ell N`. -/
theorem vino_ell {N : ℕ} (hN : 1 ≤ N) {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q) (hq2 : q ≤ 2*N)
    (hcop : Nat.Coprime a.natAbs q) (hx : |x-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) :
    ∑ m ∈ Icc 1 N.sqrt, 1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) ≤
      ell N*(16*q + 28*Real.sqrt N + 2*N/q) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq2' : (q:ℝ) ≤ 2*N := by exact_mod_cast hq2
  have h := vino hq hcop hx N.sqrt (δ := 1/(N:ℝ)) (by positivity)
  refine h.trans ?_
  have h1 := ell_ge hN
  have hR : (N.sqrt:ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hh := harm_ell hN (Nat.sqrt_le_self N)
  have hL : L (1/(2*(q:ℝ))) ≤ ell N := L_ell (by positivity) (by rw [one_div_one_div]; linarith)
  have e : 2/((q:ℝ)*(1/(N:ℝ))) = 2*N/q := by field_simp
  rw [e]
  have t2 : 2*(N:ℝ)/q*∑ s ∈ Icc 1 N.sqrt, 1/(s:ℝ) ≤ 2*N/q*ell N := by gcongr
  have hL0 : 0 ≤ L (1/(2*(q:ℝ))) := L_nonneg (by positivity)
  have t3 : (2*(N.sqrt:ℝ)+q)*14*L (1/(2*(q:ℝ))) ≤ (2*Real.sqrt N+q)*14*ell N := by gcongr
  have t1 : 2*(q:ℝ) ≤ 2*q*ell N := by nlinarith
  nlinarith

theorem vino_B {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 0 < q) (hqN : q^2 ≤ N) {a : ℤ} {x : ℝ}
    (hcop : Nat.Coprime a.natAbs q) (hx : |x-(a:ℝ)/(q:ℝ)| ≤ 1/((q:ℝ)*Real.sqrt N)) {B : ℝ}
    (hB : B = max (q:ℝ) ((q:ℝ)*N*|x-(a:ℝ)/(q:ℝ)|)) :
    1 ≤ B ∧ B ≤ Real.sqrt N ∧
    ∑ m ∈ Icc 1 N.sqrt, 1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) ≤
      ell N*(64*(N:ℝ)/Real.sqrt B) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt N*Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hqs : (q:ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hqN)
  set e := |x-(a:ℝ)/(q:ℝ)| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have hqe : q*N*e ≤ Real.sqrt N := by
    calc (q:ℝ)*N*e ≤ q*N*(1/(q*Real.sqrt N)) := by gcongr
      _ = N/Real.sqrt N := by field_simp
      _ = Real.sqrt N := by rw [div_eq_iff hs0.ne']; exact hss.symm
  have hB1 : 1 ≤ B := by rw [hB]; exact hq1.trans (le_max_left _ _)
  have hBs : B ≤ Real.sqrt N := by rw [hB]; exact max_le hqs hqe
  refine ⟨hB1, hBs, ?_⟩
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
  have hrr : Real.sqrt B*Real.sqrt B = B := Real.mul_self_sqrt hB0.le
  have hr1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
  have hrB : Real.sqrt B ≤ B := by nlinarith
  have hl := ell_ge hN
  -- comparison of every elementary term with `N/√B`
  have k1 : Real.sqrt N ≤ N/Real.sqrt B := by
    rw [le_div_iff₀ hr0]; nlinarith
  have k2 : N/B ≤ N/Real.sqrt B := by gcongr
  by_cases hc : B = q
  · have hx2 : e ≤ 1/(q:ℝ)^2 := by
      refine hx.trans ?_
      rw [pow_two]; gcongr
    have hq2 : q ≤ 2*N := by nlinarith
    refine (vino_ell hN hq hq2 hcop hx2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have e1 : 2*(N:ℝ)/q = 2*(N/B) := by rw [hc]; ring
    rw [e1]
    have e2 : 64*(N:ℝ)/Real.sqrt B = 64*(N/Real.sqrt B) := by ring
    rw [e2]
    have : 0 ≤ N/Real.sqrt B := by positivity
    linarith
  · have hBe : B = q*N*e := by
      rcases max_choice (q:ℝ) (q*N*e) with h | h
      · exact absurd (hB.trans h) hc
      · exact hB.trans h
    have hep : 0 < e := by
      rcases he0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hBe; simp at hBe; linarith
    let Q := 2/((q:ℝ)*e)
    have hQ : Q = 2*N/B := by dsimp [Q]; rw [hBe]; field_simp
    have hQ1 : 1 ≤ Q := by
      rw [hQ, le_div_iff₀ hB0]; nlinarith
    let n := ⌊Q⌋₊
    have hn : 0 < n := Nat.floor_pos.mpr hQ1
    have hnQ : (n:ℝ) ≤ Q := Nat.floor_le (by linarith)
    have hQn : Q < n+1 := Nat.lt_floor_add_one Q
    obtain ⟨r, h1, h2⟩ := Real.exists_rat_abs_sub_le_and_den_le x hn
    have hd : 0 < r.den := r.den_pos
    have hd' : (0:ℝ) < r.den := by exact_mod_cast hd
    have hdQ : (r.den:ℝ) ≤ Q := le_trans (by exact_mod_cast h2) hnQ
    have hrr' : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := by exact_mod_cast (Rat.cast_def (K := ℝ) r)
    rw [hrr'] at h1
    have hlt : |x-(r.num:ℝ)/(r.den:ℝ)| < q*e/(2*r.den) := by
      refine h1.trans_lt ?_
      have : q*e/(2*(r.den:ℝ)) = 1/(Q*r.den) := by dsimp [Q]; field_simp
      rw [this]
      apply one_div_lt_one_div_of_lt (by positivity)
      gcongr
    have hne : (a:ℤ)*r.den - r.num*q ≠ 0 := by
      intro h0
      have heq : (a:ℝ)/(q:ℝ) = (r.num:ℝ)/(r.den:ℝ) := by
        rw [div_eq_div_iff hq'.ne' hd'.ne']
        have : (a:ℤ)*r.den = r.num*q := by linarith
        exact_mod_cast this
      have hden : r.den = q := by
        have hr : r = (a:ℚ)/((q:ℤ):ℚ) := by
          have : (r:ℝ) = (((a:ℚ)/((q:ℤ):ℚ) : ℚ):ℝ) := by rw [hrr', ← heq]; push_cast; rfl
          exact_mod_cast this
        rw [hr]
        have := Rat.den_div_eq_of_coprime (a := a) (b := (q:ℤ)) (by exact_mod_cast hq) (by simpa using hcop)
        exact_mod_cast this
      rw [← heq, hden] at hlt
      have : q*e/(2*(q:ℝ)) = e/2 := by field_simp
      rw [this, ← he] at hlt
      linarith
    have hsep : 1/((q:ℝ)*r.den) ≤ |(a:ℝ)/(q:ℝ) - (r.num:ℝ)/(r.den:ℝ)| := by
      rw [div_sub_div _ _ hq'.ne' hd'.ne', abs_div, abs_of_pos (by positivity : (0:ℝ) < q*r.den)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := Int.one_le_abs hne
      have h3 : (1:ℝ) ≤ |((a:ℤ)*r.den - r.num*q : ℤ)| := by exact_mod_cast this
      push_cast at h3
      rwa [mul_comm (q:ℝ) (r.num:ℝ)]
    have htri : |(a:ℝ)/(q:ℝ) - (r.num:ℝ)/(r.den:ℝ)| ≤ e + q*e/(2*r.den) := by
      have : (a:ℝ)/(q:ℝ) - (r.num:ℝ)/(r.den:ℝ) = -(x-(a:ℝ)/(q:ℝ)) + (x-(r.num:ℝ)/(r.den:ℝ)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]; linarith
    have hqqe : (q:ℝ)^2*e ≤ 1 := by
      calc (q:ℝ)^2*e ≤ q^2*(1/(q*Real.sqrt N)) := by gcongr
        _ = q/Real.sqrt N := by field_simp
        _ ≤ 1 := by rw [div_le_one hs0]; exact hqs
    have hlow : 1/2 ≤ e*q*r.den := by
      have h5 := mul_le_mul_of_nonneg_right (hsep.trans htri) (by positivity : (0:ℝ) ≤ q*r.den)
      have e1 : 1/((q:ℝ)*r.den)*(q*r.den) = 1 := by field_simp
      have e2 : (e + q*e/(2*r.den))*(q*r.den) = e*q*r.den + q^2*e/2 := by field_simp
      rw [e1, e2] at h5
      linarith
    have hden1 : 2*(N:ℝ)/r.den ≤ 4*B := by
      rw [div_le_iff₀ hd', hBe]; nlinarith
    have hdN : r.den ≤ 2*N := by
      have : (r.den:ℝ) ≤ 2*N := hdQ.trans (by rw [hQ, div_le_iff₀ hB0]; nlinarith)
      exact_mod_cast this
    have hx2 : |x-(r.num:ℝ)/(r.den:ℝ)| ≤ 1/(r.den:ℝ)^2 := by
      refine h1.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      have : (r.den:ℝ) ≤ n+1 := by linarith
      gcongr
    refine (vino_ell hN hd hdN r.reduced hx2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have e2 : 64*(N:ℝ)/Real.sqrt B = 64*(N/Real.sqrt B) := by ring
    rw [e2]
    have hdB : (r.den:ℝ) ≤ 2*(N/B) := hdQ.trans (by rw [hQ]; apply le_of_eq; ring)
    have : 0 ≤ N/Real.sqrt B := by positivity
    linarith

theorem core (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) {η : ℝ} (he : 0<η) :
    ∃ K : ℝ, 0 < K ∧ ∀ N q : ℕ, 256 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q →
      |x-(a:ℝ)/(q:ℝ)| ≤ 1/((q:ℝ)*Real.sqrt N) → ∀ B : ℝ, B = max (q:ℝ) ((q:ℝ)*N*|x-(a:ℝ)/(q:ℝ)|) →
      ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ):ℂ) * (fourier (m:ℤ) (x : AddCircle (1:ℝ)) : ℂ)‖ ≤
        K*(ell N)^2*(N:ℝ)^η*(N/Real.sqrt B) := by
  obtain ⟨C,hC,hF⟩ := F_bound hGRH he
  obtain ⟨T,hT,hφ⟩ := GoldbachDensity.totient_ratio_bound he
  refine ⟨4*C+16*71*T, by positivity, ?_⟩
  intro N q hN a x hq hqN hcop hx B hB
  have hN1 : 1 ≤ N := by omega
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hB1,hBs,hV⟩ := vino_B hN1 hq hqN hcop hx hB
  have hl := ell_ge hN1
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
  set Y := (N:ℝ)/Real.sqrt B with hY
  have hY0 : 0 < Y := by positivity
  have hp : 0 < (N:ℝ)^η := Real.rpow_pos_of_pos (by linarith) _
  have hss : Real.sqrt N*Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hrr : Real.sqrt B*Real.sqrt B = B := Real.mul_self_sqrt hB0.le
  have hr1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hRY : Real.sqrt N ≤ Y := by
    rw [hY, le_div_iff₀ hr0]; nlinarith
  have hRle : (N.sqrt:ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  -- the GRH error term
  have h34 : (N:ℝ)^(3/4+η) ≤ (N:ℝ)^η*Y := by
    rw [Real.rpow_add (by linarith), mul_comm]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [hY, le_div_iff₀ hr0]
    have hb : Real.sqrt B ≤ (N:ℝ)^(1/4:ℝ) := by
      calc Real.sqrt B ≤ Real.sqrt (Real.sqrt N) := Real.sqrt_le_sqrt hBs
        _ = (N:ℝ)^(1/4:ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
    calc (N:ℝ)^(3/4:ℝ)*Real.sqrt B ≤ (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ) := by gcongr
      _ = N := by rw [← Real.rpow_add (by linarith)]; norm_num
  have hS := S_bound (by omega : 0 < N) (x : AddCircle (1:ℝ)) (E := C*(N:ℝ)^(3/4+η)) (hF N hN)
  refine hS.trans ?_
  have hL : L (1/(N:ℝ)) ≤ ell N := L_ell (by positivity) (by rw [one_div_one_div]; linarith)
  have hL0 : 0 ≤ L (1/(N:ℝ)) := L_nonneg (by positivity)
  have hrow : ∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) ((x : AddCircle (1:ℝ))-pt q a) ≤
      T*(N:ℝ)^η*(ell N*(71*Y)) := by
    have hterm : ∀ m ∈ Icc 1 N.sqrt, (1/(m.totient:ℝ))*∑ a ∈ range m, g (1/(N:ℝ)) ((x : AddCircle (1:ℝ))-pt m a) ≤
        T*(N:ℝ)^η*(1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) + 7*ell N) := by
      intro m hm
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      have hmN : m ≤ N := hm2.trans (Nat.sqrt_le_self N)
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
      have hmN' : (m:ℝ) ≤ N := by exact_mod_cast hmN
      have hrs := row_sum m hm1 (x : AddCircle (1:ℝ)) (δ := 1/(N:ℝ)) (by positivity)
      have hLm : L (1/(m:ℝ)) ≤ ell N := L_ell (by positivity) (by rw [one_div_one_div]; linarith)
      have hratio : (m:ℝ)/(m.totient:ℝ) ≤ T*(N:ℝ)^η := by
        refine (hφ m hm1).trans ?_
        gcongr
      have hnn := norm_nonneg (m • (x : AddCircle (1:ℝ)))
      have hpos : 0 ≤ 1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) + 7*ell N := by positivity
      calc _ ≤ (1/(m.totient:ℝ))*(m*(1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) + 7*L (1/(m:ℝ)))) :=
            mul_le_mul_of_nonneg_left hrs (by positivity)
        _ ≤ (1/(m.totient:ℝ))*(m*(1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) + 7*ell N)) := by gcongr
        _ = ((m:ℝ)/(m.totient:ℝ))*(1/((m:ℝ)*(1/(N:ℝ))+‖m • (x : AddCircle (1:ℝ))‖) + 7*ell N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio hpos
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have e64 : 64*(N:ℝ)/Real.sqrt B = 64*Y := by rw [hY]; ring
    rw [e64] at hV
    have : ((N.sqrt+1-1 : ℕ):ℝ) ≤ Y := by
      rw [Nat.add_sub_cancel]; linarith
    have h7 : ((N.sqrt+1-1 : ℕ):ℝ)*(7*ell N) ≤ Y*(7*ell N) := by gcongr
    linarith
  have hrow0 : 0 ≤ ∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) ((x : AddCircle (1:ℝ))-pt q a) :=
    sum_nonneg (fun q _ => mul_nonneg (by positivity) (sum_nonneg (fun a _ => (g_pos (by positivity) _).le)))
  have hin : C*(N:ℝ)^(3/4+η) + 4*∑ q ∈ Icc 1 N.sqrt, (1/(q.totient:ℝ))*∑ a ∈ range q, g (1/(N:ℝ)) ((x : AddCircle (1:ℝ))-pt q a) ≤
      (C+4*71*T)*(ell N*((N:ℝ)^η*Y)) := by
    have hpy : 0 < (N:ℝ)^η*Y := by positivity
    have t1 : C*(N:ℝ)^(3/4+η) ≤ C*((N:ℝ)^η*Y) := by gcongr
    have t2 : C*((N:ℝ)^η*Y) ≤ C*(ell N*((N:ℝ)^η*Y)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith
    nlinarith
  calc _ ≤ 4*ell N*((C+4*71*T)*(ell N*((N:ℝ)^η*Y))) := by
        apply mul_le_mul (by linarith) hin _ (by linarith)
        have : 0 ≤ C*(N:ℝ)^(3/4+η) := by positivity
        linarith
    _ = _ := by ring

theorem ell_small {K η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K*(ell N)^2 ≤ (N:ℝ)^η := by
  have h1 : (fun x : ℝ => (Real.log x)^2) =o[Filter.atTop] (fun x : ℝ => x^η) := by
    have := isLittleO_log_rpow_rpow_atTop 2 hη
    simpa using this
  have h2 := h1.bound (c := 1/(16*|K|+1)) (by positivity)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 16*abs K*(Real.log x)^2 ≤ x^η := by
    filter_upwards [h2, Filter.eventually_gt_atTop 0] with x hx hx0
    have hp : 0 < x^η := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_pos hp, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hx
    nlinarith [sq_nonneg (Real.log x)]
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hnat
  refine ⟨max M 5, ?_⟩
  intro N hN
  have h := hM N ((le_max_left _ _).trans hN)
  have h5 : 5 ≤ N := (le_max_right _ _).trans hN
  have h5' : (5:ℝ) ≤ N := by exact_mod_cast h5
  have hl : ell N ≤ 4*Real.log N := by
    unfold ell
    have : Real.log (1+4*(N:ℝ)) ≤ Real.log ((N:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hl0 := ell_ge (by omega : 1 ≤ N)
  have hsq : (ell N)^2 ≤ 16*(Real.log N)^2 := by nlinarith
  calc K*(ell N)^2 ≤ abs K*(ell N)^2 := by gcongr; exact le_abs_self K
    _ ≤ abs K*(16*(Real.log N)^2) := by gcongr
    _ = 16*abs K*(Real.log N)^2 := by ring
    _ ≤ _ := h

theorem final (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → Nat.Prime p → let q := p^2; q^2 ≤ N → N ≤ 4*q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ e : ℝ, |e| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → ‖S N ((a : ℝ)/(q : ℝ)+e)‖ ≤ (N : ℝ)^((3 : ℝ)/4+η)) := by
  intro S η hη
  obtain ⟨K,hK,H⟩ := core hGRH (η := η/2) (by linarith)
  obtain ⟨M,hM⟩ := ell_small (K := 2*K) (η := η/2) (by linarith)
  refine ⟨max M 256, ?_⟩
  intro N p hN _ hpp q hqN hN4 a hcop e he
  have hN1 : 1 ≤ N := by have := (le_max_right M 256).trans hN; omega
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  have hq : 0 < q := pow_pos hpp.pos 2
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hx : (a:ℝ)/(q:ℝ)+e-(a:ℝ)/(q:ℝ) = e := by ring
  have h := H N q ((le_max_right _ _).trans hN) a ((a:ℝ)/(q:ℝ)+e) hq hqN hcop (by rw [hx]; exact he) _ rfl
  rw [hx] at h
  have h2 := hM N ((le_max_left _ _).trans hN)
  set B := max (q:ℝ) ((q:ℝ)*N*|e|) with hB
  have hBq : (q:ℝ) ≤ B := le_max_left _ _
  have e1 : S N ((a:ℝ)/(q:ℝ)+e) = ∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ):ℂ) * (fourier (m:ℤ) (((a:ℝ)/(q:ℝ)+e : ℝ) : AddCircle (1:ℝ)) : ℂ) := by
    dsimp only [S]
    apply sum_congr rfl
    intro m _
    rw [fourier_coe_apply]
    congr 2
    push_cast; ring
  rw [e1]
  refine h.trans ?_
  have hp : 0 < (N:ℝ)^(η/2) := Real.rpow_pos_of_pos hN0 _
  have h14 : 0 < (N:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hN0 _
  have h4 : ((N:ℝ)^(1/4:ℝ))^2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hsN : Real.sqrt N ≤ 2*q := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (N:ℝ) ≤ 4*(q:ℝ)^2 := by exact_mod_cast hN4
    nlinarith
  have hlow : (N:ℝ)^(1/4:ℝ) ≤ 2*Real.sqrt B := by
    have hB0 : 0 ≤ B := hq'.le.trans hBq
    have hrr := Real.sq_sqrt hB0
    have hr := Real.sqrt_nonneg B
    apply le_of_sq_le_sq _ (by positivity)
    rw [h4, mul_pow, hrr]; linarith
  have hr0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr (hq'.trans_le hBq)
  have hY : (N:ℝ)/Real.sqrt B ≤ 2*(N:ℝ)^(3/4:ℝ) := by
    rw [div_le_iff₀ hr0]
    have e34 : (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ) = N := by rw [← Real.rpow_add hN0]; norm_num
    have h34 : 0 < (N:ℝ)^(3/4:ℝ) := Real.rpow_pos_of_pos hN0 _
    nlinarith
  have e2 : (N:ℝ)^((3:ℝ)/4+η) = (N:ℝ)^(η/2)*(N:ℝ)^(η/2)*(N:ℝ)^(3/4:ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  rw [e2]
  have h34 : 0 < (N:ℝ)^(3/4:ℝ) := Real.rpow_pos_of_pos hN0 _
  calc K*(ell N)^2*(N:ℝ)^(η/2)*((N:ℝ)/Real.sqrt B) ≤ K*(ell N)^2*(N:ℝ)^(η/2)*(2*(N:ℝ)^(3/4:ℝ)) := by gcongr
    _ = (2*K*(ell N)^2)*((N:ℝ)^(η/2)*(N:ℝ)^(3/4:ℝ)) := by ring
    _ ≤ (N:ℝ)^(η/2)*((N:ℝ)^(η/2)*(N:ℝ)^(3/4:ℝ)) := by gcongr
    _ = _ := by ring

end PrimeSqDecay

theorem Conjectures.Goldbach.PrimeSquareDenominatorCancellation :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → Nat.Prime p → let q := p^2; q^2 ≤ N → N ≤ 4*q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ e : ℝ, |e| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → ‖S N ((a : ℝ)/(q : ℝ)+e)‖ ≤ (N : ℝ)^((3 : ℝ)/4+η)) :=
  PrimeSqDecay.final LFunction_eq_zero_re
