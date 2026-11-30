import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

namespace Draft05e9327bAux

open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma sum_range_mod_eq_psiAP (d a N : ℕ) :
    ∑ n ∈ Finset.range (N + 1) with n % d = a % d, ArithmeticFunction.vonMangoldt n =
      psiAP (N : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero_not_mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  have hf : (Finset.Icc 1 N).filter (fun n => n % d = a % d) =
      (Finset.Icc 1 N).filter (fun n => Nat.ModEq d n a) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [hrange, Finset.filter_insert]
  split_ifs with h0
  · rw [Finset.sum_insert (fun hm => hzero_not_mem (Finset.mem_filter.mp hm).1),
      ArithmeticFunction.map_zero, zero_add, hf]
  · rw [hf]

private noncomputable def smoothCharSum {d : ℕ} (y δ : ℝ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
      χ (n : ZMod d)

private noncomputable def p123Avg (D x c : ℝ) : ℝ :=
  let δ : ℝ := c / Real.sqrt x
  (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * D + 11.232

private lemma sqrt_ge_million {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    (1000000 : ℝ) ≤ Real.sqrt x := by
  calc (1000000 : ℝ) = Real.sqrt ((1000000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith only [hx])

private lemma log_two_div_delta_pos {x c : ℝ} (hx : (1000000000000 : ℝ) ≤ x)
    (hc2 : 2 ≤ c) (hc32 : c ≤ 32) :
    0 < Real.log (2 / (c / Real.sqrt x)) := by
  have hsx : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_ge_million hx
  have hδ0 : 0 < c / Real.sqrt x := by positivity
  have hgt : 1 < 2 / (c / Real.sqrt x) := by
    rw [one_lt_div hδ0, div_lt_iff₀ (by linarith only [hsx])]
    linarith only [hc32, hsx]
  exact Real.log_pos hgt

private lemma p123Avg_mono_D {D₁ D₂ x c : ℝ} (hx : (1000000000000 : ℝ) ≤ x)
    (hc2 : 2 ≤ c) (hc32 : c ≤ 32) (hD : D₁ ≤ D₂) :
    p123Avg D₁ x c ≤ p123Avg D₂ x c := by
  unfold p123Avg
  dsimp only
  have hlpos : 0 < Real.log (2 / (c / Real.sqrt x)) := log_two_div_delta_pos hx hc2 hc32
  have hcoeff : 0 ≤ (1 / Real.pi) * Real.log (2 / (c / Real.sqrt x)) + 1.922 := by
    have h1 : 0 ≤ (1 / Real.pi) * Real.log (2 / (c / Real.sqrt x)) := by positivity
    linarith only [h1]
  have hdiff :
      ((1 / Real.pi) * ((Real.log (2 / (c / Real.sqrt x))) ^ 2 / 2 + D₂ * Real.log (2 / (c / Real.sqrt x))) -
        0.416 * Real.log (2 / (c / Real.sqrt x)) + 1.922 * D₂ + 11.232) -
      ((1 / Real.pi) * ((Real.log (2 / (c / Real.sqrt x))) ^ 2 / 2 + D₁ * Real.log (2 / (c / Real.sqrt x))) -
        0.416 * Real.log (2 / (c / Real.sqrt x)) + 1.922 * D₁ + 11.232) =
      ((1 / Real.pi) * Real.log (2 / (c / Real.sqrt x)) + 1.922) * (D₂ - D₁) := by ring
  have hnn : 0 ≤ ((1 / Real.pi) * Real.log (2 / (c / Real.sqrt x)) + 1.922) * (D₂ - D₁) :=
    mul_nonneg hcoeff (sub_nonneg.mpr hD)
  linarith only [hdiff, hnn]

private lemma smooth_ap_upper_of_char_sum_bound (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd : 3 ≤ d) (ha : Nat.Coprime a d) {x c M : ℝ}
    (hx : (1000000000000 : ℝ) ≤ x) (hc2 : 2 ≤ c) (hc32 : c ≤ 32)
    (hM : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
        ‖smoothCharSum (x * Real.exp (c / Real.sqrt x)) (c / Real.sqrt x) χ‖ ≤ M) :
    let δ : ℝ := c / Real.sqrt x
    psiAP x d a - x / (d.totient : ℝ) ≤
      (M + Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
        Real.sqrt x * c * (1 + 1.2 * δ)) / (d.totient : ℝ) := by
  classical
  intro δ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_ge_million hx
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < (d.totient : ℝ) := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]
    rw [div_le_iff₀ hsx_pos]
    linarith only [hc32, hsx_ge]
  set y : ℝ := x * Real.exp δ with hy_def
  have hsw_hi : psiAP x d a ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then
        ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y))
      else (0 : ℝ) := by
    simpa only [← hy_def] using (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  set S_ap : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then
        ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y))
      else (0 : ℝ)
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : ((d.totient : ℝ) * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
    have hu : IsUnit (a : ZMod d)⁻¹ := by
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
      rw [← hu, ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    exact MulChar.one_apply hu
  have hsplit :
      (∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ) =
        smoothCharSum y δ (1 : DirichletCharacter ℂ d) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ) (Finset.mem_univ 1)
    rw [← h1, ha1, one_mul]
  have hS_ap_eq : (d.totient : ℝ) * S_ap =
      (smoothCharSum y δ (1 : DirichletCharacter ℂ d)).re +
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ).re := by
    rw [hS_ap_re, horth]
    change (∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ).re = _
    rw [hsplit, Complex.add_re]
  have hnonprinc_re :
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ).re ≤ M := by
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ).re
        ≤ |(∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ).re| :=
          le_abs_self _
      _ ≤ ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖χ (a : ZMod d)⁻¹ * smoothCharSum y δ χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖smoothCharSum y δ χ‖ := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
      _ ≤ M := hM
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by
      rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  change (smoothCharSum y δ (1 : DirichletCharacter ℂ d)).re ≤ _ at hprinc
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by
    rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]
    ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hyexp_x, hsqrt_x2, hlog_x2] at hprinc
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 :=
      exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by
          rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hphi_psi : (d.totient : ℝ) * psiAP x d a - x ≤
      M + Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
        Real.sqrt x * c * (1 + 1.2 * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hsw_hi hφpos.le
    linarith only [hmul, hS_ap_eq, hnonprinc_re, hprinc, hsh_hi]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' hφpos]
  linarith only [hphi_psi]

private lemma char_smooth_bound_of_conductor_le (hGRH : GRHHyp) {d q0 : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hd15 : d ≤ 15) (hq0_ge : 2 ≤ q0) (hq0_le : q0 ≤ d) (hq0_mod : q0 % 4 ≠ 2)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) (hcond : χ.conductor ≤ q0)
    {x c : ℝ} (hx : (1000000000000 : ℝ) ≤ x) (hc2 : 2 ≤ c) (hc32 : c ≤ 32) :
    let δ : ℝ := c / Real.sqrt x
    ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg (Real.log (q0 : ℝ)) x c +
        (29 + 9 * Real.log x) := by
  intro δ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_ge_million hx
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 32 / Real.sqrt x := by dsimp [δ]; gcongr
  have hδ_tiny : δ ≤ 0.000032 := by
    dsimp [δ]
    calc c / Real.sqrt x ≤ 32 / 1000000 :=
          div_le_div₀ (by norm_num) hc32 (by norm_num) hsx_ge
      _ = 0.000032 := by norm_num
  set y : ℝ := x * Real.exp δ with hy_def
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hy2 : 2 ≤ y := by
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
    rw [hy_def]
    nlinarith only [hx, h1]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]
    ring_nf
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqmax_eq : qmaxNat q0 = q0 := by
    unfold qmaxNat
    simp [hq0_mod]
  have hqm : q ≤ qmaxNat q0 := by rw [hqmax_eq]; exact hcond
  have hqm2 : 2 ≤ qmaxNat q0 := by rw [hqmax_eq]; exact hq0_ge
  have hqm_le : qmaxNat q0 ≤ q0 := by rw [hqmax_eq]
  have hq0_lt_sx : (q0 : ℝ) < Real.sqrt x := by
    have h1 : (q0 : ℝ) ≤ 15 := by exact_mod_cast (hq0_le.trans hd15)
    linarith only [h1, hsx_ge]
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]
    simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have hlog_ey : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have heq : Real.exp δ * y = x * Real.exp (2 * δ) := by
      calc Real.exp δ * y = x * (Real.exp δ * Real.exp δ) := by rw [hy_def]; ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    rw [heq, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog_d_le : Real.log (d : ℝ) ≤ 4 * Real.log 2 := by
    have hd16 : (d : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
      have : d ≤ 16 := by omega
      have h1 : (d : ℝ) ≤ 16 := by exact_mod_cast this
      linarith only [h1]
    calc Real.log (d : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) hd16
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog_q0_le : Real.log (q0 : ℝ) ≤ 2.8 := by
    have hq16 : (q0 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
      have : q0 ≤ 16 := by omega
      have h1 : (q0 : ℝ) ≤ 16 := by exact_mod_cast this
      linarith only [h1]
    have hl : Real.log (q0 : ℝ) ≤ 4 * Real.log 2 := by
      calc Real.log (q0 : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < q0)) hq16
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith only [hl, Real.log_two_lt_d9]
  have hcard_le4 : (d.primeFactors.card : ℝ) ≤ 4 := by
    have hc := card_primeFactors_le_log_div_log2 d (by omega)
    have h4 : Real.log (d : ℝ) / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      exact hlog_d_le
    linarith only [hc, h4]
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 4 * (Real.log x + 2 * δ) := by
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith only [this, hy2])
    exact mul_le_mul hcard_le4 hlog_ey hlog_nn (by norm_num)
  have hprim := primitiveCharacter_smooth_bound hGRH hq2 hqm hqm2 hqm_le χq hχq
    (by linarith only [hx] : 340000 ≤ x) hq0_lt_sx hδ_lo hδ_hi hyl hyh
  rw [hqmax_eq, hsy_sq] at hprim
  have htri : ‖smoothCharSum y δ χ‖ ≤
      ‖smoothCharSum y δ χ - smoothCharSum y δ χq‖ + ‖smoothCharSum y δ χq‖ := by
    calc ‖smoothCharSum y δ χ‖ = ‖(smoothCharSum y δ χ - smoothCharSum y δ χq) + smoothCharSum y δ χq‖ := by ring_nf
      _ ≤ ‖smoothCharSum y δ χ - smoothCharSum y δ χq‖ + ‖smoothCharSum y δ χq‖ := norm_add_le _ _
  have h1 : ‖smoothCharSum y δ χ - smoothCharSum y δ χq‖ ≤ 4 * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  have hprim' : ‖smoothCharSum y δ χq‖ ≤
      Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg (Real.log (q0 : ℝ)) x c +
        ((3 / 2 : ℝ) * (2.62 * Real.log (q0 : ℝ) + 11.78) + 0.012 + 5 * (Real.log x + 2 * δ)) := hprim
  linarith only [htri, h1, hprim', hlog_q0_le, hδ_tiny]

private lemma card_erase_one_dirichlet (m : ℕ) [NeZero m] :
    (Finset.univ.erase (1 : DirichletCharacter ℂ m)).card = m.totient - 1 := by
  classical
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ m)).card = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]

private lemma sum_nonprincipal_uniform (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hd15 : d ≤ 15) (hqm_mod : qmaxNat d % 4 ≠ 2)
    {x c D : ℝ} (hx : (1000000000000 : ℝ) ≤ x) (hc2 : 2 ≤ c) (hc32 : c ≤ 32)
    (hD : Real.log (qmaxNat d : ℝ) ≤ D) :
    let δ : ℝ := c / Real.sqrt x
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      ((d.totient : ℝ) - 1) *
        (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)) := by
  classical
  intro δ
  have hqm_le : qmaxNat d ≤ d := by unfold qmaxNat; split_ifs <;> omega
  have hqm_ge : 2 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
  have hterm : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
      ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
        Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x) := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hcond : χ.conductor ≤ qmaxNat d := conductor_le_qmaxNat hd χ
    have hb := char_smooth_bound_of_conductor_le hGRH hd hd15 hqm_ge hqm_le hqm_mod χ hχ1 hcond hx hc2 hc32
    have hp := p123Avg_mono_D hx hc2 hc32 hD
    have hfac_nn : 0 ≤ Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hp hfac_nn
    linarith only [hb, hmul]
  calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖smoothCharSum (x * Real.exp δ) δ χ‖
      ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
          (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.univ.erase (1 : DirichletCharacter ℂ d)).card : ℕ) : ℝ) *
          (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((d.totient : ℝ) - 1) *
          (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)) := by
        rw [card_erase_one_dirichlet d]
        have hpos : 1 ≤ d.totient := Nat.totient_pos.mpr (by omega)
        rw [Nat.cast_sub hpos, Nat.cast_one]

private lemma sum_nonprincipal_coprime_split (hGRH : GRHHyp) {d m₁ m₂ : ℕ} [NeZero d] [NeZero m₁] [NeZero m₂]
    (hdm : d = m₁ * m₂) (hcop : Nat.Coprime m₁ m₂)
    (hm₁_ge : 3 ≤ m₁) (hm₂_ge : 3 ≤ m₂) (hd15 : d ≤ 15)
    (hm₁_mod : m₁ % 4 ≠ 2) (hm₂_mod : m₂ % 4 ≠ 2) (hd_mod : d % 4 ≠ 2)
    {x c D : ℝ} (hx : (1000000000000 : ℝ) ≤ x) (hc2 : 2 ≤ c) (hc32 : c ≤ 32)
    (hD : ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (m₁ : ℝ) +
          ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (m₂ : ℝ) +
          ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (d : ℝ) ≤
          ((d.totient : ℝ) - 1) * D) :
    let δ : ℝ := c / Real.sqrt x
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      ((d.totient : ℝ) - 1) *
        (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)) := by
  classical
  intro δ
  have hd3 : 3 ≤ d := by nlinarith
  have hm₁_dvd : m₁ ∣ d := ⟨m₂, hdm⟩
  have hm₂_dvd : m₂ ∣ d := ⟨m₁, by rw [hdm, mul_comm]⟩
  have hm₁_le : m₁ ≤ d := Nat.le_of_dvd (by omega) hm₁_dvd
  have hm₂_le : m₂ ≤ d := Nat.le_of_dvd (by omega) hm₂_dvd
  set F : Finset (DirichletCharacter ℂ d) := Finset.univ.erase 1
  set A₁ : Finset (DirichletCharacter ℂ d) :=
    (Finset.univ.image (DirichletCharacter.changeLevel hm₁_dvd)).erase 1
  set A₂ : Finset (DirichletCharacter ℂ d) :=
    (Finset.univ.image (DirichletCharacter.changeLevel hm₂_dvd)).erase 1
  set B : Finset (DirichletCharacter ℂ d) := F \ (A₁ ∪ A₂)
  have hA₁_cond : ∀ χ ∈ A₁, χ.conductor ∣ m₁ := by
    intro χ hχ
    obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hχ).2
    rw [ψ.conductor_changeLevel hm₁_dvd]
    exact DirichletCharacter.conductor_dvd_level ψ
  have hA₂_cond : ∀ χ ∈ A₂, χ.conductor ∣ m₂ := by
    intro χ hχ
    obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hχ).2
    rw [ψ.conductor_changeLevel hm₂_dvd]
    exact DirichletCharacter.conductor_dvd_level ψ
  have hdisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    have hdvd1 : χ.conductor ∣ 1 := by
      have hg := Nat.dvd_gcd (hA₁_cond χ h1) (hA₂_cond χ h2)
      rwa [hcop.gcd_eq_one] at hg
    have hq1 : χ.conductor = 1 := Nat.dvd_one.mp hdvd1
    have hχ1 : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hq1
    exact (Finset.mem_erase.mp h1).1 hχ1
  have hsub : A₁ ∪ A₂ ⊆ F := by
    intro χ hχ
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hχ with h1 | h2
    · exact (Finset.mem_erase.mp h1).1
    · exact (Finset.mem_erase.mp h2).1
  have hF_eq : F = (A₁ ∪ A₂) ∪ B := by
    ext χ
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hF
      by_cases hA : χ ∈ A₁ ∨ χ ∈ A₂
      · exact Or.inl hA
      · exact Or.inr ⟨hF, hA⟩
    · rintro (hA | ⟨hF, _⟩)
      · exact hsub (Finset.mem_union.mpr hA)
      · exact hF
  have hdisjB : Disjoint (A₁ ∪ A₂) B := disjoint_sdiff_self_right
  have hcard_m₁ : A₁.card = m₁.totient - 1 := by
    have h1mem : (1 : DirichletCharacter ℂ d) ∈ Finset.univ.image (DirichletCharacter.changeLevel hm₁_dvd) :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, DirichletCharacter.changeLevel_one hm₁_dvd⟩
    rw [Finset.card_erase_of_mem h1mem,
      Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₁_dvd),
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcard_m₂ : A₂.card = m₂.totient - 1 := by
    have h1mem : (1 : DirichletCharacter ℂ d) ∈ Finset.univ.image (DirichletCharacter.changeLevel hm₂_dvd) :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, DirichletCharacter.changeLevel_one hm₂_dvd⟩
    rw [Finset.card_erase_of_mem h1mem,
      Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₂_dvd),
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcard_F : F.card = d.totient - 1 := card_erase_one_dirichlet d
  have hcard_U : (A₁ ∪ A₂).card = (m₁.totient - 1) + (m₂.totient - 1) := by
    rw [Finset.card_union_of_disjoint hdisj12, hcard_m₁, hcard_m₂]
  have hcard_le : (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 := by
    rw [← hcard_U, ← hcard_F]
    exact Finset.card_le_card hsub
  have hcard_B : B.card = d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_F, hcard_U, Nat.sub_add_eq]
  set fac : ℝ := Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8)
  set ex : ℝ := 29 + 9 * Real.log x
  have hsum_A₁ : ∑ χ ∈ A₁, ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * (fac * p123Avg (Real.log (m₁ : ℝ)) x c + ex) := by
    calc ∑ χ ∈ A₁, ‖smoothCharSum (x * Real.exp δ) δ χ‖
        ≤ ∑ _χ ∈ A₁, (fac * p123Avg (Real.log (m₁ : ℝ)) x c + ex) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
          have hcond : χ.conductor ≤ m₁ := Nat.le_of_dvd (by omega) (hA₁_cond χ hχ)
          exact char_smooth_bound_of_conductor_le hGRH hd3 hd15 (by omega) hm₁_le hm₁_mod χ hχ1 hcond hx hc2 hc32
      _ = ((m₁.totient - 1 : ℕ) : ℝ) * (fac * p123Avg (Real.log (m₁ : ℝ)) x c + ex) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_m₁]
  have hsum_A₂ : ∑ χ ∈ A₂, ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      ((m₂.totient - 1 : ℕ) : ℝ) * (fac * p123Avg (Real.log (m₂ : ℝ)) x c + ex) := by
    calc ∑ χ ∈ A₂, ‖smoothCharSum (x * Real.exp δ) δ χ‖
        ≤ ∑ _χ ∈ A₂, (fac * p123Avg (Real.log (m₂ : ℝ)) x c + ex) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
          have hcond : χ.conductor ≤ m₂ := Nat.le_of_dvd (by omega) (hA₂_cond χ hχ)
          exact char_smooth_bound_of_conductor_le hGRH hd3 hd15 (by omega) hm₂_le hm₂_mod χ hχ1 hcond hx hc2 hc32
      _ = ((m₂.totient - 1 : ℕ) : ℝ) * (fac * p123Avg (Real.log (m₂ : ℝ)) x c + ex) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_m₂]
  have hsum_B : ∑ χ ∈ B, ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) *
        (fac * p123Avg (Real.log (d : ℝ)) x c + ex) := by
    calc ∑ χ ∈ B, ‖smoothCharSum (x * Real.exp δ) δ χ‖
        ≤ ∑ _χ ∈ B, (fac * p123Avg (Real.log (d : ℝ)) x c + ex) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχF : χ ∈ F := (Finset.mem_sdiff.mp hχ).1
          have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχF).1
          have hcond : χ.conductor ≤ d := Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
          exact char_smooth_bound_of_conductor_le hGRH hd3 hd15 (by omega) le_rfl hd_mod χ hχ1 hcond hx hc2 hc32
      _ = ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) *
            (fac * p123Avg (Real.log (d : ℝ)) x c + ex) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_B]
  have hsum_F : ∑ χ ∈ F, ‖smoothCharSum (x * Real.exp δ) δ χ‖ =
      (∑ χ ∈ A₁, ‖smoothCharSum (x * Real.exp δ) δ χ‖) +
      (∑ χ ∈ A₂, ‖smoothCharSum (x * Real.exp δ) δ χ‖) +
      (∑ χ ∈ B, ‖smoothCharSum (x * Real.exp δ) δ χ‖) := by
    rw [hF_eq, Finset.sum_union hdisjB, Finset.sum_union hdisj12]
  set n₁ : ℝ := ((m₁.totient - 1 : ℕ) : ℝ)
  set n₂ : ℝ := ((m₂.totient - 1 : ℕ) : ℝ)
  set n₃ : ℝ := ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ)
  have hnsum : n₁ + n₂ + n₃ = (d.totient : ℝ) - 1 := by
    have hnat : (m₁.totient - 1) + (m₂.totient - 1) +
        (d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1)) = d.totient - 1 := by omega
    have hpos : 1 ≤ d.totient := Nat.totient_pos.mpr (by omega)
    have hcast : n₁ + n₂ + n₃ = ((d.totient - 1 : ℕ) : ℝ) := by
      dsimp [n₁, n₂, n₃]
      exact_mod_cast hnat
    rw [hcast, Nat.cast_sub hpos, Nat.cast_one]
  have hp_lin :
      n₁ * p123Avg (Real.log (m₁ : ℝ)) x c +
      n₂ * p123Avg (Real.log (m₂ : ℝ)) x c +
      n₃ * p123Avg (Real.log (d : ℝ)) x c ≤ ((d.totient : ℝ) - 1) * p123Avg D x c := by
    unfold p123Avg
    dsimp only
    set U : ℝ := Real.log (2 / (c / Real.sqrt x))
    have hUpos : 0 < U := log_two_div_delta_pos hx hc2 hc32
    have hcoeff : 0 ≤ (1 / Real.pi) * U + 1.922 := by
      have h1 : 0 ≤ (1 / Real.pi) * U := by positivity
      linarith only [h1]
    have halg :
        ((d.totient : ℝ) - 1) *
          ((1 / Real.pi) * (U ^ 2 / 2 + D * U) - 0.416 * U + 1.922 * D + 11.232) -
        (n₁ * ((1 / Real.pi) * (U ^ 2 / 2 + Real.log (m₁ : ℝ) * U) - 0.416 * U + 1.922 * Real.log (m₁ : ℝ) + 11.232) +
         n₂ * ((1 / Real.pi) * (U ^ 2 / 2 + Real.log (m₂ : ℝ) * U) - 0.416 * U + 1.922 * Real.log (m₂ : ℝ) + 11.232) +
         n₃ * ((1 / Real.pi) * (U ^ 2 / 2 + Real.log (d : ℝ) * U) - 0.416 * U + 1.922 * Real.log (d : ℝ) + 11.232)) =
        ((1 / Real.pi) * U + 1.922) *
          (((d.totient : ℝ) - 1) * D -
            (n₁ * Real.log (m₁ : ℝ) + n₂ * Real.log (m₂ : ℝ) + n₃ * Real.log (d : ℝ))) := by
      rw [← hnsum]
      ring
    have hnn : 0 ≤ ((1 / Real.pi) * U + 1.922) *
        (((d.totient : ℝ) - 1) * D -
          (n₁ * Real.log (m₁ : ℝ) + n₂ * Real.log (m₂ : ℝ) + n₃ * Real.log (d : ℝ))) :=
      mul_nonneg hcoeff (sub_nonneg.mpr hD)
    linarith only [halg, hnn]
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
  have hmul_p := mul_le_mul_of_nonneg_left hp_lin hfac_nn
  have hcomb :
      n₁ * (fac * p123Avg (Real.log (m₁ : ℝ)) x c + ex) +
      n₂ * (fac * p123Avg (Real.log (m₂ : ℝ)) x c + ex) +
      n₃ * (fac * p123Avg (Real.log (d : ℝ)) x c + ex) =
      fac * (n₁ * p123Avg (Real.log (m₁ : ℝ)) x c +
             n₂ * p123Avg (Real.log (m₂ : ℝ)) x c +
             n₃ * p123Avg (Real.log (d : ℝ)) x c) + ((d.totient : ℝ) - 1) * ex := by
    rw [← hnsum]
    ring
  linarith only [hsum_F, hsum_A₁, hsum_A₂, hsum_B, hcomb, hmul_p]

private lemma log_nat_le_of_logHi {q bound : ℕ} (hq : 1 ≤ q) (h : logHi q ≤ bound) :
    Real.log (q : ℝ) ≤ (bound : ℝ) / 1000000 := by
  have h1 := (logLo_le_log_le_logHi hq).2
  have h2 : (logHi q : ℝ) ≤ (bound : ℝ) := by exact_mod_cast h
  linarith only [h1, h2]

private lemma log_ten_pow_twelve_bounds :
    (27.6309 : ℝ) ≤ Real.log (1000000000000 : ℝ) ∧
      Real.log (1000000000000 : ℝ) ≤ (27.6311 : ℝ) := by
  have h10 := logLo_le_log_le_logHi (n := 10) (by norm_num)
  have hlo : (2302580 : ℕ) ≤ logLo 10 := by decide
  have hhi : logHi 10 ≤ 2302591 := by decide
  have hloR : (2.30258 : ℝ) ≤ Real.log (10 : ℝ) := by
    have : (2302580 : ℝ) ≤ (logLo 10 : ℝ) := by exact_mod_cast hlo
    linarith only [h10.1, this]
  have hhiR : Real.log (10 : ℝ) ≤ (2.302591 : ℝ) := by
    have : (logHi 10 : ℝ) ≤ (2302591 : ℝ) := by exact_mod_cast hhi
    linarith only [h10.2, this]
  have heq : Real.log (1000000000000 : ℝ) = 12 * Real.log (10 : ℝ) := by
    rw [show (1000000000000 : ℝ) = (10 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [heq]
  exact ⟨by linarith only [hloR], by linarith only [hhiR]⟩

private lemma quad_log_le_sqrt_div_840 {x A B C : ℝ}
    (hx : (1000000000000 : ℝ) ≤ x)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 20) (hB0 : B ≤ 0) (hC1 : C ≤ 50)
    (hAt0 : A * (27.6311 : ℝ) ^ 2 + B * (27.6309 : ℝ) + C ≤ 43.08) :
    Real.sqrt x * (A * (Real.log x) ^ 2 + B * Real.log x + C) ≤
      x / ((840 : ℝ) * Real.log x) := by
  set x0 : ℝ := 1000000000000
  have hx0 : 0 < x0 := by norm_num [x0]
  have hxpos : 0 < x := by linarith only [hx]
  have hsx0 : Real.sqrt x0 = 1000000 := by
    dsimp [x0]
    rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hL0_lo, hL0_hi⟩ := log_ten_pow_twelve_bounds
  set L0 : ℝ := Real.log x0
  set t : ℝ := Real.log (x / x0)
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hx0).mpr hx)
  have hlogx : Real.log x = L0 + t := by
    dsimp [L0, t]
    rw [Real.log_div hxpos.ne' hx0.ne']
    ring
  have hLpos : 0 < Real.log x := by linarith only [hlogx, hL0_lo, ht0]
  have hsx_eq : Real.sqrt x = 1000000 * Real.exp (t / 2) := by
    have hsq : (1000000 * Real.exp (t / 2)) ^ 2 = x := by
      calc (1000000 * Real.exp (t / 2)) ^ 2
          = x0 * (Real.exp (t / 2) * Real.exp (t / 2)) := by dsimp [x0]; ring
        _ = x0 * Real.exp (t / 2 + t / 2) := by rw [← Real.exp_add]
        _ = x0 * Real.exp t := by ring_nf
        _ = x0 * (x / x0) := by dsimp [t]; rw [Real.exp_log (div_pos hxpos hx0)]
        _ = x := mul_div_cancel₀ x hx0.ne'
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hexp : 1 + t / 2 + t ^ 2 / 8 + t ^ 3 / 48 ≤ Real.exp (t / 2) := by
    have h4 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t / 2) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    norm_num at h4
    linarith only [h4]
  have hval0 : A * L0 ^ 2 + B * L0 + C ≤ 43.08 := by
    have h1 : A * L0 ^ 2 ≤ A * (27.6311 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hL0_lo]) hL0_hi 2) hA0
    have h2 : B * L0 ≤ B * 27.6309 := by nlinarith only [hB0, hL0_lo]
    linarith only [h1, h2, hAt0]
  have hc0 : 840 * L0 * (A * L0 ^ 2 + B * L0 + C) ≤ 1000000 := by
    have hL0_nn : 0 ≤ L0 := by linarith only [hL0_lo]
    have h1 : 840 * L0 * (A * L0 ^ 2 + B * L0 + C) ≤ 840 * L0 * 43.08 :=
      mul_le_mul_of_nonneg_left hval0 (by linarith only [hL0_nn])
    linarith only [h1, hL0_hi]
  have hc1 : 840 * (3 * A * L0 ^ 2 + 2 * B * L0 + C) ≤ 500000 := by
    have hAL2 : A * L0 ^ 2 ≤ (1 / 20 : ℝ) * 28 ^ 2 := by
      have hL28 : L0 ^ 2 ≤ 28 ^ 2 := pow_le_pow_left₀ (by linarith only [hL0_lo]) (by linarith only [hL0_hi]) 2
      nlinarith only [hA0, hA1, hL28]
    have hBL : B * L0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0 (by linarith only [hL0_lo])
    linarith only [hAL2, hBL, hC1]
  have hc2 : 840 * (3 * A * L0 + B) ≤ 125000 := by
    have hAL : A * L0 ≤ (1 / 20 : ℝ) * 28 := by nlinarith only [hA0, hA1, hL0_lo, hL0_hi]
    linarith only [hAL, hB0]
  have hc3 : 840 * A ≤ 1000000 / 48 := by linarith only [hA1]
  have hpoly : 840 * (L0 + t) * (A * (L0 + t) ^ 2 + B * (L0 + t) + C) ≤
      1000000 * (1 + t / 2 + t ^ 2 / 8 + t ^ 3 / 48) := by
    have hexpand :
        840 * (L0 + t) * (A * (L0 + t) ^ 2 + B * (L0 + t) + C) =
        840 * L0 * (A * L0 ^ 2 + B * L0 + C) +
        (840 * (3 * A * L0 ^ 2 + 2 * B * L0 + C)) * t +
        (840 * (3 * A * L0 + B)) * t ^ 2 +
        (840 * A) * t ^ 3 := by ring
    rw [hexpand]
    have ht1 : (840 * (3 * A * L0 ^ 2 + 2 * B * L0 + C)) * t ≤ 500000 * t :=
      mul_le_mul_of_nonneg_right hc1 ht0
    have ht2 : (840 * (3 * A * L0 + B)) * t ^ 2 ≤ 125000 * t ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg t)
    have ht3 : (840 * A) * t ^ 3 ≤ (1000000 / 48) * t ^ 3 :=
      mul_le_mul_of_nonneg_right hc3 (pow_nonneg ht0 3)
    linarith only [hc0, ht1, ht2, ht3]
  have hmain : 840 * Real.log x * (A * (Real.log x) ^ 2 + B * Real.log x + C) ≤ Real.sqrt x := by
    rw [hlogx, hsx_eq]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
  calc Real.sqrt x * (A * (Real.log x) ^ 2 + B * Real.log x + C) * (840 * Real.log x)
      = Real.sqrt x * (840 * Real.log x * (A * (Real.log x) ^ 2 + B * Real.log x + C)) := by ring
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg x)
    _ = x := hsq

private lemma final_bound_of_p123Avg (hGRH : GRHHyp) {d a k : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (ha : Nat.Coprime a d) {x D : ℝ}
    (hx : (1000000000000 : ℝ) ≤ x) (hk : k = 3 ∨ k = 4) (hD0 : 0 ≤ D) (hD26 : D ≤ 2.6)
    (hS :
      let c : ℝ := 2 * (2 : ℝ) ^ k
      let δ : ℝ := c / Real.sqrt x
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ‖smoothCharSum (x * Real.exp δ) δ χ‖ ≤
        ((d.totient : ℝ) - 1) *
          (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123Avg D x c + (29 + 9 * Real.log x)))
    (hcheck :
      let φ : ℝ := (d.totient : ℝ)
      let c : ℝ := 2 * (2 : ℝ) ^ k
      let β_lo : ℝ := (k : ℝ) * 0.693147
      let β_hi : ℝ := (k : ℝ) * 0.693148
      (1.0001 / (8 * 3.1415)) * (27.6311 : ℝ) ^ 2 +
        (((φ - 1) / φ) * (D / (2 * 3.1415) - β_lo / (2 * 3.1416) - 0.208)) * 27.6309 +
        (((φ - 1) / φ) * 1.00002 *
          (β_hi ^ 2 / (2 * 3.1415) + 0.416 * β_hi + 1.922 * D - D * β_lo / 3.1416 + 11.232) +
          1.00004 * c / φ + 0.0003) ≤ 43.08) :
    psiAP x d a - x / (d.totient : ℝ) ≤ x / ((840 : ℝ) * Real.log x) := by
  set φ : ℝ := (d.totient : ℝ)
  set c : ℝ := 2 * (2 : ℝ) ^ k
  set δ : ℝ := c / Real.sqrt x
  set L : ℝ := Real.log x
  set β : ℝ := Real.log (c / 2)
  set β_lo : ℝ := (k : ℝ) * 0.693147
  set β_hi : ℝ := (k : ℝ) * 0.693148
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_ge_million hx
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hc_range : 2 ≤ c ∧ c ≤ 32 := by
    rcases hk with rfl | rfl <;> norm_num [c]
  have hc2 : 2 ≤ c := hc_range.1
  have hc32 : c ≤ 32 := hc_range.2
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_tiny : δ ≤ 0.000032 := by
    dsimp [δ]
    calc c / Real.sqrt x ≤ 32 / 1000000 :=
          div_le_div₀ (by norm_num) hc32 (by norm_num) hsx_ge
      _ = 0.000032 := by norm_num
  have hup := smooth_ap_upper_of_char_sum_bound hGRH hd3 ha hx hc2 hc32 hS
  have hk_bounds : (3 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 := by
    rcases hk with rfl | rfl <;> norm_num
  have hβ_eq : β = (k : ℝ) * Real.log 2 := by
    dsimp [β, c]
    rw [show (2 * (2 : ℝ) ^ k) / 2 = (2 : ℝ) ^ k by ring, Real.log_pow]
  have hβ_lo : β_lo ≤ β := by
    rw [hβ_eq]
    dsimp [β_lo]
    have h2 : (0.693147 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [h2, hk_bounds.1]
  have hβ_hi : β ≤ β_hi := by
    rw [hβ_eq]
    dsimp [β_hi]
    have h2 : Real.log 2 ≤ (0.693148 : ℝ) := by linarith only [Real.log_two_lt_d9]
    nlinarith only [h2, hk_bounds.1]
  have hβ_nn : 0 ≤ β := by
    have : 0 ≤ β_lo := by dsimp [β_lo]; nlinarith only [hk_bounds.1]
    linarith only [this, hβ_lo]
  have hL_ge : (27.6309 : ℝ) ≤ L :=
    log_ten_pow_twelve_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hL_nn : 0 ≤ L := by linarith only [hL_ge]
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / 3.1415 := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hinv_pi_lo : 1 / 3.1416 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  set fac : ℝ := Real.exp (δ / 2) * (1 + δ ^ 2 / 8)
  have hfac_ge1 : 1 ≤ fac := by
    dsimp [fac]
    have h1 : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by linarith only [hδ0])
    have h2 : 1 ≤ 1 + δ ^ 2 / 8 := by nlinarith only [sq_nonneg δ]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hfac_le : fac ≤ 1.00002 := by
    have h := exp_half_mul_factor_le hδ0.le (by linarith only [hδ_tiny])
    change fac - 1 ≤ δ * (0.5 + 0.3 * δ) at h
    nlinarith only [h, hδ0, hδ_tiny]
  have hexp_d : Real.exp δ ≤ 1.000033 := by
    have h := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ_tiny])
    nlinarith only [h, hδ0, hδ_tiny]
  have hprinc_sq : Real.exp δ * (L + 2 * δ) ^ 2 ≤ 1.0001 * L ^ 2 := by
    have hL2d : L + 2 * δ ≤ 1.00001 * L := by linarith only [hL_ge, hδ_tiny]
    have hsq : (L + 2 * δ) ^ 2 ≤ (1.00001 * L) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hL_nn, hδ0]) hL2d 2
    have h1 : Real.exp δ * (L + 2 * δ) ^ 2 ≤ 1.000033 * (1.00001 * L) ^ 2 :=
      mul_le_mul hexp_d hsq (sq_nonneg _) (by norm_num)
    nlinarith only [h1, sq_nonneg L]
  have hextra_div : (29 + 9 * L) / Real.sqrt x ≤ 0.0003 := by
    have hLdiv : L / Real.sqrt x ≤ 28 / 1000000 := by
      have hanti := log_pow_div_sqrt_anti 1 (by norm_num)
        (by norm_num : (340000 : ℝ) ≤ 1000000000000) hx
      simp only [pow_one] at hanti
      have hsq : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
        rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq] at hanti
      have hhi := log_ten_pow_twelve_bounds.2
      linarith only [hanti, hhi]
    have h29 : 29 / Real.sqrt x ≤ 29 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    have hsplit : (29 + 9 * L) / Real.sqrt x = 29 / Real.sqrt x + 9 * (L / Real.sqrt x) := by ring
    linarith only [hsplit, h29, hLdiv]
  have hshift : (c / φ) * (1 + 1.2 * δ) ≤ 1.00004 * c / φ := by
    have h1 : 1 + 1.2 * δ ≤ 1.00004 := by linarith only [hδ_tiny]
    have hcf : 0 ≤ c / φ := by positivity
    calc (c / φ) * (1 + 1.2 * δ) ≤ (c / φ) * 1.00004 := mul_le_mul_of_nonneg_left h1 hcf
      _ = 1.00004 * c / φ := by ring
  set raw_B : ℝ := D / (2 * 3.1415) - β_lo / (2 * 3.1416) - 0.208
  set raw_C : ℝ := β_hi ^ 2 / (2 * 3.1415) + 0.416 * β_hi + 1.922 * D - D * β_lo / 3.1416 + 11.232
  have hrawB_le0 : raw_B ≤ 0 := by
    dsimp [raw_B, β_lo]
    have h1 : D / (2 * 3.1415) ≤ 2.6 / (2 * 3.1415) := div_le_div_of_nonneg_right hD26 (by norm_num)
    have h2 : (3 : ℝ) * 0.693147 / (2 * 3.1416) ≤ (k : ℝ) * 0.693147 / (2 * 3.1416) :=
      div_le_div_of_nonneg_right (by linarith only [hk_bounds.1]) (by norm_num)
    have h3 : (2.6 : ℝ) / (2 * 3.1415) - 3 * 0.693147 / (2 * 3.1416) - 0.208 ≤ 0 := by norm_num
    linarith only [h1, h2, h3]
  have hrawC_nn : 0 ≤ raw_C := by
    dsimp [raw_C, β_lo, β_hi]
    have h1 : 0 ≤ 1.922 * D - D * ((k : ℝ) * 0.693147) / 3.1416 := by
      have ha : D * ((k : ℝ) * 0.693147) / 3.1416 ≤ D * (4 * 0.693147) / 3.1416 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (by linarith only [hk_bounds.2]) hD0
      have hb : (4 * 0.693147 : ℝ) / 3.1416 ≤ 1.922 := by norm_num
      have hc : D * (4 * 0.693147) / 3.1416 = D * ((4 * 0.693147) / 3.1416) := by ring
      nlinarith only [ha, hb, hc, hD0]
    have h2 : 0 ≤ ((k : ℝ) * 0.693148) ^ 2 / (2 * 3.1415) := by positivity
    have h3 : 0 ≤ 0.416 * ((k : ℝ) * 0.693148) := by nlinarith only [hk_bounds.1]
    linarith only [h1, h2, h3]
  have hrawC_le20 : raw_C ≤ 20 := by
    dsimp [raw_C, β_lo, β_hi]
    have h1 : ((k : ℝ) * 0.693148) ^ 2 / (2 * 3.1415) ≤ (4 * 0.693148) ^ 2 / (2 * 3.1415) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact pow_le_pow_left₀ (by nlinarith only [hk_bounds.1]) (by linarith only [hk_bounds.2]) 2
    have h2 : 0 ≤ D * ((k : ℝ) * 0.693147) / 3.1416 := by
      have : 0 ≤ (k : ℝ) * 0.693147 := by nlinarith only [hk_bounds.1]
      positivity
    have h3 : (4 * 0.693148 : ℝ) ^ 2 / (2 * 3.1415) + 0.416 * (4 * 0.693148) + 1.922 * 2.6 + 11.232 ≤ 20 := by
      norm_num
    linarith only [h1, h2, h3, hD26, hk_bounds.2]
  have hp123_eq : p123Avg D x c =
      L ^ 2 / (8 * Real.pi) +
      (D / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * L +
      (β ^ 2 / (2 * Real.pi) + 0.416 * β + 1.922 * D - D * β / Real.pi + 11.232) := by
    have hlog := part2_p123_bound_eq (by linarith only [hc2] : 0 < c) hx0
    unfold p123Avg
    dsimp only [δ, β, L] at hlog ⊢
    rw [hlog]
    ring
  have hb_le : D / (2 * Real.pi) - β / (2 * Real.pi) - 0.208 ≤ raw_B := by
    dsimp [raw_B]
    have h1 : D / (2 * Real.pi) ≤ D / (2 * 3.1415) :=
      div_le_div_of_nonneg_left hD0 (by norm_num) (by linarith only [hpi_lo])
    have h2 : β_lo / (2 * 3.1416) ≤ β / (2 * Real.pi) :=
      div_le_div₀ hβ_nn hβ_lo (by positivity) (by linarith only [hpi_hi])
    linarith only [h1, h2]
  have hr_le : β ^ 2 / (2 * Real.pi) + 0.416 * β + 1.922 * D - D * β / Real.pi + 11.232 ≤ raw_C := by
    dsimp [raw_C]
    have h1 : β ^ 2 / (2 * Real.pi) ≤ β_hi ^ 2 / (2 * 3.1415) := by
      have hsq : β ^ 2 ≤ β_hi ^ 2 := pow_le_pow_left₀ hβ_nn hβ_hi 2
      exact div_le_div₀ (sq_nonneg _) hsq (by norm_num) (by linarith only [hpi_lo])
    have h2 : D * β_lo / 3.1416 ≤ D * β / Real.pi := by
      have hmul : D * β_lo ≤ D * β := mul_le_mul_of_nonneg_left hβ_lo hD0
      exact div_le_div₀ (mul_nonneg hD0 hβ_nn) hmul Real.pi_pos hpi_hi
    linarith only [h1, h2, hβ_hi]
  have hfac_p : fac * p123Avg D x c ≤
      (1.00002 / (8 * 3.1415)) * L ^ 2 + raw_B * L + 1.00002 * raw_C := by
    rw [hp123_eq, mul_add, mul_add]
    have ht1 : fac * (L ^ 2 / (8 * Real.pi)) ≤ (1.00002 / (8 * 3.1415)) * L ^ 2 := by
      have hdiv : L ^ 2 / (8 * Real.pi) ≤ L ^ 2 / (8 * 3.1415) :=
        div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) (by linarith only [hpi_lo])
      calc fac * (L ^ 2 / (8 * Real.pi))
          ≤ 1.00002 * (L ^ 2 / (8 * 3.1415)) := mul_le_mul hfac_le hdiv (by positivity) (by norm_num)
        _ = (1.00002 / (8 * 3.1415)) * L ^ 2 := by ring
    have ht2 : fac * ((D / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * L) ≤ raw_B * L := by
      have hneg : (D / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * L ≤ raw_B * L :=
        mul_le_mul_of_nonneg_right hb_le hL_nn
      have hrbL : raw_B * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hrawB_le0 hL_nn
      nlinarith only [hfac_ge1, hneg, hrbL]
    have ht3 : fac * (β ^ 2 / (2 * Real.pi) + 0.416 * β + 1.922 * D - D * β / Real.pi + 11.232) ≤
        1.00002 * raw_C := by
      have h1 := mul_le_mul_of_nonneg_left hr_le (by linarith only [hfac_ge1] : 0 ≤ fac)
      have h2 := mul_le_mul_of_nonneg_right hfac_le hrawC_nn
      linarith only [h1, h2]
    linarith only [ht1, ht2, ht3]
  set A : ℝ := 1.0001 / (8 * 3.1415)
  set B : ℝ := ((φ - 1) / φ) * raw_B
  set C : ℝ := ((φ - 1) / φ) * 1.00002 * raw_C + 1.00004 * c / φ + 0.0003
  have hratio_nn : 0 ≤ (φ - 1) / φ := by
    have : 0 ≤ φ - 1 := by linarith only [hφ2]
    positivity
  have hratio_le1 : (φ - 1) / φ ≤ 1 := by
    rw [div_le_one hφpos]
    linarith only [hφ2]
  have hpsi_le : psiAP x d a - x / φ ≤ Real.sqrt x * (A * L ^ 2 + B * L + C) := by
    have hup' : psiAP x d a - x / φ ≤
        ((φ - 1) * (Real.sqrt x * fac * p123Avg D x c + (29 + 9 * L)) +
          Real.sqrt x * Real.exp δ * (L + 2 * δ) ^ 2 / (8 * Real.pi) +
          Real.sqrt x * c * (1 + 1.2 * δ)) / φ := by
      simpa only [fac, δ, L, φ, mul_assoc] using hup
    have hsplit_up :
        (((φ - 1) * (Real.sqrt x * fac * p123Avg D x c + (29 + 9 * L)) +
          Real.sqrt x * Real.exp δ * (L + 2 * δ) ^ 2 / (8 * Real.pi) +
          Real.sqrt x * c * (1 + 1.2 * δ)) / φ) =
        Real.sqrt x *
          (((φ - 1) / φ) * (fac * p123Avg D x c) +
           ((φ - 1) / φ) * ((29 + 9 * L) / Real.sqrt x) +
           (1 / φ) * (Real.exp δ * (L + 2 * δ) ^ 2 / (8 * Real.pi)) +
           (c / φ) * (1 + 1.2 * δ)) := by
      field_simp [hφpos.ne', hsx_pos.ne']
    rw [hsplit_up] at hup'
    refine hup'.trans (mul_le_mul_of_nonneg_left ?_ hsx_pos.le)
    have h1 : ((φ - 1) / φ) * (fac * p123Avg D x c) ≤
        ((φ - 1) / φ) * ((1.00002 / (8 * 3.1415)) * L ^ 2 + raw_B * L + 1.00002 * raw_C) :=
      mul_le_mul_of_nonneg_left hfac_p hratio_nn
    have h2 : ((φ - 1) / φ) * ((29 + 9 * L) / Real.sqrt x) ≤ 0.0003 := by
      calc ((φ - 1) / φ) * ((29 + 9 * L) / Real.sqrt x)
          ≤ 1 * 0.0003 := mul_le_mul hratio_le1 hextra_div (by positivity) (by norm_num)
        _ = 0.0003 := one_mul _
    have h3 : (1 / φ) * (Real.exp δ * (L + 2 * δ) ^ 2 / (8 * Real.pi)) ≤
        (1 / φ) * ((1.0001 / (8 * 3.1415)) * L ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp δ * (L + 2 * δ) ^ 2 / (8 * Real.pi)
          ≤ (1.0001 * L ^ 2) / (8 * 3.1415) :=
            div_le_div₀ (by positivity) hprinc_sq (by norm_num) (by linarith only [hpi_lo])
        _ = (1.0001 / (8 * 3.1415)) * L ^ 2 := by ring
    have hL2_comb :
        ((φ - 1) / φ) * ((1.00002 / (8 * 3.1415)) * L ^ 2) +
          (1 / φ) * ((1.0001 / (8 * 3.1415)) * L ^ 2) ≤ A * L ^ 2 := by
      have hle : (1.00002 / (8 * 3.1415)) * L ^ 2 ≤ A * L ^ 2 := by
        dsimp [A]
        nlinarith only [sq_nonneg L]
      have hsum1 : (φ - 1) / φ + 1 / φ = 1 := by field_simp [hφpos.ne']; ring
      have hm1 := mul_le_mul_of_nonneg_left hle hratio_nn
      calc ((φ - 1) / φ) * ((1.00002 / (8 * 3.1415)) * L ^ 2) + (1 / φ) * (A * L ^ 2)
          ≤ ((φ - 1) / φ) * (A * L ^ 2) + (1 / φ) * (A * L ^ 2) := by linarith only [hm1]
        _ = ((φ - 1) / φ + 1 / φ) * (A * L ^ 2) := by ring
        _ = A * L ^ 2 := by rw [hsum1, one_mul]
    dsimp [B, C]
    linarith only [h1, h2, h3, hshift, hL2_comb]
  have hA0 : 0 ≤ A := by dsimp [A]; norm_num
  have hA1 : A ≤ 1 / 20 := by dsimp [A]; norm_num
  have hB0 : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hratio_nn hrawB_le0
  have hC1 : C ≤ 50 := by
    dsimp [C]
    have h1 : ((φ - 1) / φ) * 1.00002 * raw_C ≤ 1 * 1.00002 * 20 := by
      have hm := mul_le_mul hratio_le1 hrawC_le20 hrawC_nn (by norm_num)
      nlinarith only [hm]
    have h2 : 1.00004 * c / φ ≤ 1.00004 * 32 / 2 :=
      div_le_div₀ (by norm_num) (by linarith only [hc32]) (by norm_num) hφ2
    linarith only [h1, h2]
  exact hpsi_le.trans (quad_log_le_sqrt_div_840 hx hA0 hA1 hB0 hC1 hcheck)

private lemma uniform_case_bound (hGRH : GRHHyp) {d a k : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd15 : d ≤ 15) (ha : Nat.Coprime a d) (hqm_mod : qmaxNat d % 4 ≠ 2)
    {x D : ℝ} (hx : (1000000000000 : ℝ) ≤ x) (hk : k = 3 ∨ k = 4)
    (hD0 : 0 ≤ D) (hD26 : D ≤ 2.6) (hlogD : Real.log (qmaxNat d : ℝ) ≤ D)
    (hcheck :
      let φ : ℝ := (d.totient : ℝ)
      let c : ℝ := 2 * (2 : ℝ) ^ k
      let β_lo : ℝ := (k : ℝ) * 0.693147
      let β_hi : ℝ := (k : ℝ) * 0.693148
      (1.0001 / (8 * 3.1415)) * (27.6311 : ℝ) ^ 2 +
        (((φ - 1) / φ) * (D / (2 * 3.1415) - β_lo / (2 * 3.1416) - 0.208)) * 27.6309 +
        (((φ - 1) / φ) * 1.00002 *
          (β_hi ^ 2 / (2 * 3.1415) + 0.416 * β_hi + 1.922 * D - D * β_lo / 3.1416 + 11.232) +
          1.00004 * c / φ + 0.0003) ≤ 43.08) :
    psiAP x d a - x / (d.totient : ℝ) ≤ x / ((840 : ℝ) * Real.log x) := by
  have hc_range : 2 ≤ 2 * (2 : ℝ) ^ k ∧ 2 * (2 : ℝ) ^ k ≤ 32 := by
    rcases hk with rfl | rfl <;> norm_num
  exact final_bound_of_p123Avg hGRH hd3 ha hx hk hD0 hD26
    (sum_nonprincipal_uniform hGRH hd3 hd15 hqm_mod hx hc_range.1 hc_range.2 hlogD) hcheck

private lemma log_bound_3 : Real.log (3 : ℝ) ≤ (1.10 : ℝ) :=
  (log_nat_le_of_logHi (q := 3) (bound := 1100000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_4 : Real.log (4 : ℝ) ≤ (1.39 : ℝ) :=
  (log_nat_le_of_logHi (q := 4) (bound := 1390000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_5 : Real.log (5 : ℝ) ≤ (1.61 : ℝ) :=
  (log_nat_le_of_logHi (q := 5) (bound := 1610000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_7 : Real.log (7 : ℝ) ≤ (1.95 : ℝ) :=
  (log_nat_le_of_logHi (q := 7) (bound := 1950000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_8 : Real.log (8 : ℝ) ≤ (2.08 : ℝ) :=
  (log_nat_le_of_logHi (q := 8) (bound := 2080000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_9 : Real.log (9 : ℝ) ≤ (2.20 : ℝ) :=
  (log_nat_le_of_logHi (q := 9) (bound := 2200000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_11 : Real.log (11 : ℝ) ≤ (2.40 : ℝ) :=
  (log_nat_le_of_logHi (q := 11) (bound := 2400000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_12 : Real.log (12 : ℝ) ≤ (2.49 : ℝ) :=
  (log_nat_le_of_logHi (q := 12) (bound := 2490000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_13 : Real.log (13 : ℝ) ≤ (2.57 : ℝ) :=
  (log_nat_le_of_logHi (q := 13) (bound := 2570000) (by norm_num) (by decide)).trans (by norm_num)

private lemma log_bound_15 : Real.log (15 : ℝ) ≤ (2.71 : ℝ) :=
  (log_nat_le_of_logHi (q := 15) (bound := 2710000) (by norm_num) (by decide)).trans (by norm_num)

private lemma main_psiAP_bound (hGRH : GRHHyp) {d a : ℕ}
    (hd3 : 3 ≤ d) (hd15 : d ≤ 15) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    psiAP x d a - x / (d.totient : ℝ) ≤ x / ((840 : ℝ) * Real.log x) := by
  have hcases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hφ : Nat.totient 3 = 2 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.10) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_3) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 4 = 2 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.39) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_4) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 5 = 4 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.61) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_5) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 6 = 2 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.10) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_3) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 7 = 6 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.95) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_7) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 8 = 4 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 2.08) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_8) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 9 = 6 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 2.20) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_9) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 10 = 4 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.61) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_5) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 11 = 10 := by decide
    refine uniform_case_bound hGRH (k := 4) (D := 2.40) (by omega) (by omega) ha (by decide) hx
      (Or.inr rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_11) ?_
    rw [hφ]; norm_num
  · have hφ12 : Nat.totient 12 = 4 := by decide
    have hφ3 : Nat.totient 3 = 2 := by decide
    have hφ4 : Nat.totient 4 = 2 := by decide
    have hD12 : ((Nat.totient 3 - 1 : ℕ) : ℝ) * Real.log (3 : ℝ) +
        ((Nat.totient 4 - 1 : ℕ) : ℝ) * Real.log (4 : ℝ) +
        ((Nat.totient 12 - 1 - (Nat.totient 3 - 1) - (Nat.totient 4 - 1) : ℕ) : ℝ) * Real.log (12 : ℝ) ≤
        ((Nat.totient 12 : ℝ) - 1) * (1.66 : ℝ) := by
      rw [hφ12, hφ3, hφ4]
      norm_num
      linarith only [log_bound_3, log_bound_4, log_bound_12]
    refine final_bound_of_p123Avg hGRH (k := 3) (D := 1.66) (by omega) ha hx
      (Or.inl rfl) (by norm_num) (by norm_num)
      (sum_nonprincipal_coprime_split hGRH (m₁ := 3) (m₂ := 4) rfl (by decide)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hx
        (by norm_num) (by norm_num) hD12) ?_
    rw [hφ12]; norm_num
  · have hφ : Nat.totient 13 = 12 := by decide
    refine uniform_case_bound hGRH (k := 4) (D := 2.57) (by omega) (by omega) ha (by decide) hx
      (Or.inr rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_13) ?_
    rw [hφ]; norm_num
  · have hφ : Nat.totient 14 = 6 := by decide
    refine uniform_case_bound hGRH (k := 3) (D := 1.95) (by omega) (by omega) ha (by decide) hx
      (Or.inl rfl) (by norm_num) (by norm_num) (by simpa [qmaxNat] using log_bound_7) ?_
    rw [hφ]; norm_num
  · have hφ15 : Nat.totient 15 = 8 := by decide
    have hφ3 : Nat.totient 3 = 2 := by decide
    have hφ5 : Nat.totient 5 = 4 := by decide
    have hD15 : ((Nat.totient 3 - 1 : ℕ) : ℝ) * Real.log (3 : ℝ) +
        ((Nat.totient 5 - 1 : ℕ) : ℝ) * Real.log (5 : ℝ) +
        ((Nat.totient 15 - 1 - (Nat.totient 3 - 1) - (Nat.totient 5 - 1) : ℕ) : ℝ) * Real.log (15 : ℝ) ≤
        ((Nat.totient 15 : ℝ) - 1) * (2.01 : ℝ) := by
      rw [hφ15, hφ3, hφ5]
      norm_num
      linarith only [log_bound_3, log_bound_5, log_bound_15]
    refine final_bound_of_p123Avg hGRH (k := 4) (D := 2.01) (by omega) ha hx
      (Or.inr rfl) (by norm_num) (by norm_num)
      (sum_nonprincipal_coprime_split hGRH (m₁ := 3) (m₂ := 5) rfl (by decide)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hx
        (by norm_num) (by norm_num) hD15) ?_
    rw [hφ15]; norm_num

end Draft05e9327bAux

private theorem draft_05e9327b
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (1000000000000 : ℕ) ≤ x3 →
      ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient
        ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 hx1_lo _hx1_105 hx1_15 _hx2_lt hx2_cop hx3_lo
  rw [Draft05e9327bAux.sum_range_mod_eq_psiAP x1 x2 x3]
  have hx3R : (1000000000000 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast hx3_lo
  exact Draft05e9327bAux.main_psiAP_bound hGRH hx1_lo hx1_15 hx2_cop hx3R

theorem Conjectures.Cuts.Task05e9327b945ca13cb66bcb77 :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  draft_05e9327b LFunction_ne_zero_of_half_lt_re
