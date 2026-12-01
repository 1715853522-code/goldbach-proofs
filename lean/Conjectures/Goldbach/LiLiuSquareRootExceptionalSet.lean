import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError

open ArithmeticFunction Complex Finset MeasureTheory AddCircle Filter
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped Topology

namespace GoldbachSquareRootLog

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def logScale (X : ℝ) : ℝ := Real.log X + 2

/- The local progression proof is adapted from the verified
Conjectures.Goldbach.GrhGoldbachExceptionDensity. The logarithm in the
primitive twist estimate is retained throughout. -/
set_option maxHeartbeats 4000000 in
theorem additive_dirichlet_arc_log
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ {X : ℝ} {q : ℕ} [NeZero q] {b : ℝ}, 256≤X →
      (q:ℝ)≤Real.sqrt X → |b| ≤ (2/Real.sqrt X)/q → ∀ g : ZMod q → ℂ, (∀ u, ‖g u‖=1) →
      let z : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I
      ‖(∑' n : ℕ, g (n:ZMod q)*((vonMangoldt n:ℂ)*Complex.exp (-(z*n)))) -
        charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q)) 1*z⁻¹‖ ≤ C*X^(3/4:ℝ)*logScale X := by
  obtain ⟨C,hC,hprimitive⟩ := primitive_smoothedTwist_bound
  let J := Real.log (3+4*Real.pi)+3
  let A := 20/Real.log 2
  let K := Real.sqrt (1+4*Real.pi)
  have hJ₀ : 0≤Real.log (3+4*Real.pi) := Real.log_nonneg (by linarith [Real.pi_pos])
  have hJ : 0<J := by dsimp [J]; positivity
  have hA : 0<A := by dsimp [A]; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨2*A+C*K*J,by positivity,?_⟩
  intro X q _ b hX hqs hb g hg
  let z : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I
  let T := ‖z‖/z.re
  let U := ‖z‖^(-(1/2):ℝ)*T
  let L := Real.log ((q:ℝ)*(2+T))+2
  let P := X^(1/4:ℝ)
  let V := logScale X
  have hX₁ : 1≤X := by linarith
  have hx : 0<X := by linarith
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le (n:=q)
  have hqp : 0<(q:ℝ) := by linarith
  have hP : 1≤P := Real.one_le_rpow hX₁ (by norm_num)
  have hV : 1≤V := by
    dsimp [V, logScale]
    linarith [Real.log_nonneg hX₁]
  have hroot : 16≤Real.sqrt X := (Real.le_sqrt (by norm_num) hx.le).2 (by norm_num; linarith)
  have hrootX : Real.sqrt X ≤ X := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1/2:ℝ)≤1)
  have hz : z.re=X⁻¹ := by simp [z,Complex.mul_re,Complex.mul_im]
  have hzpos : 0<z.re := hz ▸ inv_pos.mpr hx
  have hzbd : ‖z‖≤1 := by
    have hab : |b| ≤ 1/8 := calc
      _ ≤ (2/Real.sqrt X)/q := hb
      _ ≤ 2/Real.sqrt X := div_le_self (by positivity) hq
      _ ≤ _ := (div_le_iff₀ (by linarith : 0<Real.sqrt X)).mpr (by linarith)
    have hi : X⁻¹≤1/256 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hX
    have hn : ‖z‖ ≤ X⁻¹+2*Real.pi*|b| := by
      apply (norm_sub_le _ _).trans_eq
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos Real.pi_pos]
    nlinarith only [hn,hi,mul_le_mul_of_nonneg_left hab (show 0≤2*Real.pi by positivity),Real.pi_lt_d2]
  have hT : 1≤T := (one_le_div hzpos).2 (Complex.re_le_norm z)
  have hU : 0≤U := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
  have hL : 0≤L := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤2+T))
    dsimp [L]; linarith
  have hmain := mellin_scale_on_dirichlet_arc hX₁ (NeZero.pos q) hqs hb
  change Real.sqrt q * U ≤ K*X^(3/4:ℝ) ∧ (q:ℝ)*(2+T)≤(3+4*Real.pi)*Real.sqrt X at hmain
  have hlog : L ≤ J*V := by
    have h0 : 0<(q:ℝ)*(2+T) := mul_pos hqp (by linarith)
    have hfac : 0<3+4*Real.pi := by positivity
    have hh := Real.log_le_log h0 (hmain.2.trans (mul_le_mul_of_nonneg_left hrootX hfac.le))
    rw [Real.log_mul hfac.ne' hx.ne'] at hh
    have hg : 0 ≤ Real.log X := Real.log_nonneg hX₁
    have hmul := mul_nonneg hJ₀ hg
    dsimp only [J,L,V,logScale]
    nlinarith only [hh,hg,hJ₀,hmul]
  have hφ : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hsP : Real.sqrt q ≤ P := by
    apply (Real.sqrt_le_sqrt hqs).trans_eq
    dsimp [P]; simp_rw [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul hx.le]; norm_num
  have hmass : badMass q X ≤ A*P^2 := by
    have hlogq := Real.log_le_log hqp (hqs.trans hrootX)
    have H := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/4)
    have hlogX : Real.log X≤4*P := by simpa only [P,div_div_eq_mul_div,div_one,mul_comm] using H
    have hl₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hlex : Real.log X+1 ≤ 5*P := by linarith
    apply (badMass_bound q hX₁).trans
    apply (mul_le_mul (div_le_div_of_nonneg_right (hlogq.trans hlogX) hl₂.le) hlex
      (by linarith [Real.log_nonneg hX₁]) (by positivity)).trans_eq
    dsimp [A]; ring
  let w := fun n : ℕ => (vonMangoldt n:ℂ)*Complex.exp (-(z*n))
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := by
    simp only [w,norm_mul,Complex.norm_exp,damped_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg,Complex.neg_re]
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,hz]
    congr 2; ring
  have hprim (d : ℕ) [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) :
      ‖sequenceTwist χ w-(if χ=1 then z⁻¹ else 0)‖ ≤ C*U*L := by
    have heq : sequenceTwist χ w = smoothedTwist χ z := by
      simp only [sequenceTwist,smoothedTwist,w,mul_assoc]
    rw [heq]
    have hdl : 0<(d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hdq : (d:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd
    apply (hprimitive d χ hp (hGRH d χ) z hzpos hzbd).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (mul_pos hdl (by linarith : 0<2+T))
      (mul_le_mul_of_nonneg_right hdq (by linarith))) (le_refl 2)) (mul_nonneg hC.le hU)
  have hsum := additive_from_primitive q g hg hX₁ w hw z⁻¹ (C*U*L) (by positivity) hprim
  have hbad₀ : 0≤badMass q X := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hP3 : P^3 = X^(3/4:ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hsmall : (1+Real.sqrt q.totient)*badMass q X ≤ 2*A*X^(3/4:ℝ) := by
    have hbound : 1+Real.sqrt q.totient ≤ 2*P := by linarith [hφ.trans hsP]
    apply (mul_le_mul hbound hmass hbad₀ (by linarith)).trans_eq
    rw [← hP3]; ring
  have hbig : Real.sqrt q.totient*(C*U*L) ≤ C*K*J*(X^(3/4:ℝ)*V) := by
    have hbase := (mul_le_mul_of_nonneg_right hφ hU).trans hmain.1
    calc
      _ = C*((Real.sqrt q.totient*U)*L) := by ring
      _ ≤ C*((K*X^(3/4:ℝ))*(J*V)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hbase hlog hL (by positivity)) hC.le
      _ = _ := by ring
  apply hsum.trans
  calc
    _ = (1+Real.sqrt q.totient)*badMass q X+Real.sqrt q.totient*(C*U*L) := by ring
    _ ≤ 2*A*X^(3/4:ℝ)+C*K*J*(X^(3/4:ℝ)*V) := add_le_add hsmall hbig
    _ ≤ (2*A+C*K*J)*(X^(3/4:ℝ)*V) := by
      nlinarith only [mul_le_mul_of_nonneg_left hV (show 0≤2*A*X^(3/4:ℝ) by positivity)]
    _ = _ := by dsimp only [V]; ring

theorem rational_arc_log (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (i : ℕ × ℕ) (b : ℝ), 256 ≤ X → 0 < i.1 → i.2.Coprime i.1 →
      (i.1:ℝ) ≤ Real.sqrt X → |b| ≤ (2/Real.sqrt X)/i.1 →
      ‖positiveFrequencySeries (mangoldtWeight X) ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) -
        majorProfile X i.1 b‖ ≤ C * X^(3/4:ℝ) * logScale X := by
  obtain ⟨C,hC,H⟩ := additive_dirichlet_arc_log hGRH
  refine ⟨C,hC,?_⟩
  rintro X ⟨q,a⟩ b hX hq hcop hqs hb
  have : NeZero q := ⟨hq.ne'⟩
  have h := H hX hqs hb (rationalAdditivePhase q a) (norm_rationalAdditivePhase q a)
  dsimp only at h ⊢
  rw [rationalAdditive_principal q a hcop] at h
  rw [local_mangoldt_sum,majorProfile,div_eq_mul_inv _ (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I)]
  exact h

private theorem one_le_logScale {X : ℝ} (hX : 1 ≤ X) : 1 ≤ logScale X := by
  unfold logScale
  linarith [Real.log_nonneg hX]

private theorem totient_ratio_log {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqx : (q : ℝ) ≤ X) : (q : ℝ) / q.totient ≤ 2 * logScale X := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlx := Real.log_nonneg hX
  have hlog : Real.log q / Real.log 2 ≤ 2 * Real.log X := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith only [Real.log_le_log hq0 hqx,
      mul_nonneg hlx (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hr := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  unfold logScale
  linarith

private theorem minor_profile_log {X : ℝ} {q Q : ℕ} {b : ℝ} (hX : 1 ≤ X)
    (hq : 0 < q) (hQ : 0 < Q) (hqx : (q : ℝ) ≤ X)
    (hsize : X / (Q : ℝ) ≤ X ^ (3 / 4 : ℝ))
    (hmin : Q < q ∨ (Q : ℝ) < (q : ℝ) * X * |b|) :
    ‖majorProfile X q b‖ ≤ 2 * X ^ (3 / 4 : ℝ) * logScale X := by
  have hp : 0 < X := by linarith
  calc
    _ ≤ ((q : ℝ) / q.totient) * (X / (Q : ℝ)) := minor_profile_le_ratio hp hq hQ hmin
    _ ≤ (2 * logScale X) * X ^ (3 / 4 : ℝ) :=
      mul_le_mul (totient_ratio_log hX hq hqx) hsize (by positivity)
        (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_logScale hX)))
    _ = _ := by ring

private theorem sum_inv_totient_log {Q : ℕ} {X : ℝ} (hX : 1 ≤ X) (hQ : (Q : ℝ) ≤ X) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 2 * (logScale X) ^ 2 := by
  have hg := one_le_logScale hX
  have hh : ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ ≤ logScale X := by
    have h := harmonic_le_one_add_log Q
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    by_cases h0 : Q = 0
    · simp [h0, zero_le_one.trans hg]
    · have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact h.trans (by unfold logScale; linarith [Real.log_le_log hq hQ])
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * logScale X) * (q : ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
      have hqx := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ
      rw [← div_eq_mul_inv, le_div_iff₀ hqR]
      simpa only [div_eq_mul_inv, mul_comm] using totient_ratio_log hX hq0 hqx
    _ = (2 * logScale X) * ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ (2 * logScale X) * logScale X :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (zero_le_one.trans hg))
    _ = _ := by ring

private theorem major_model_energy_log {X P : ℝ} {Q : ℕ} (hX : 1 ≤ X) (hp : 0 ≤ P)
    (hq : (Q : ℝ) ≤ X) (hsep : 2 * P * Q < X) :
    (∫ t, ‖arcModel X P Q (majorProfile X) t‖ ^ 2 ∂haarAddCircle) ≤
      (2 * Real.pi) * X * (logScale X) ^ 2 := by
  have hX0 := zero_lt_one.trans_le hX
  rw [arcModel_energy X P Q _ (majorProfile_continuous hX0) hX0 hp hsep, sum_arcIndices]
  apply le_trans (b := ∑ q ∈ Icc 1 Q, (Real.pi * X) * (q.totient : ℝ)⁻¹)
  · apply sum_le_sum
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
    have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
      simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
    simp only [sum_const, nsmul_eq_mul, hcard]
    have h := majorProfile_interval_energy hX0 hq0 (h := arcWidth X P q)
      (div_nonneg hp (mul_nonneg (Nat.cast_nonneg _) hX0.le))
    apply (mul_le_mul_of_nonneg_left h hφ.le).trans_eq
    field_simp
  · rw [← mul_sum]
    calc
      _ ≤ (Real.pi * X) * (2 * (logScale X) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_log hX hq) (by positivity)
      _ = _ := by ring

theorem combined_arc_energy_log {X : ℝ} {Q : ℕ} (hX : 1 ≤ X)
    (hQ : (Q : ℝ) ≤ X) (hsep : 2 * (Q : ℝ) * Q < X) :
    (∫ t, ‖positiveFrequencySeries (mangoldtWeight X) t +
      arcModel X Q Q (majorProfile X) t‖ ^ 2 ∂haarAddCircle) ≤
      (4 + 4 * Real.pi) * X * (logScale X) ^ 2 := by
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := arcModel X Q Q (majorProfile X)
  have hF : MemLp F 2 haarAddCircle :=
    (series_continuous (mangoldtWeight_summable hX)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hV : MemLp V 2 haarAddCircle :=
    arcModel_memLp X Q Q _ (majorProfile_continuous (zero_lt_one.trans_le hX)) _
  have hF' := hF.norm.integrable_sq
  have hV' := hV.norm.integrable_sq
  have hsum : MemLp (fun t => F t + V t) 2 haarAddCircle := hF.add hV
  have hi : (∫ t, ‖F t + V t‖ ^ 2 ∂haarAddCircle) ≤
      ∫ t, 2 * (‖F t‖ ^ 2 + ‖V t‖ ^ 2) ∂haarAddCircle := by
    apply integral_mono hsum.norm.integrable_sq ((hF'.add hV').const_mul 2)
    intro t
    change ‖F t + V t‖ ^ 2 ≤ 2 * (‖F t‖ ^ 2 + ‖V t‖ ^ 2)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F t) (V t)) 2
    nlinarith only [h, sq_nonneg (‖F t‖ - ‖V t‖)]
  rw [integral_const_mul, integral_add hF' hV'] at hi
  have hm : (∫ t, ‖F t‖ ^ 2 ∂haarAddCircle) ≤ 2 * X * (logScale X) ^ 2 := by
    refine (mangoldt_series_energy hX).trans ?_
    change (logScale X) ^ 2 * (X + 1) ≤ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX) (sq_nonneg (logScale X))]
  calc
    _ ≤ _ := hi
    _ ≤ 2 * (2 * X * (logScale X) ^ 2 + (2 * Real.pi) * X * (logScale X) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hm (major_model_energy_log hX (Nat.cast_nonneg Q)
        hQ hsep)) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private theorem coefficient_error_log
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ X : ℕ, N ≤ X → ∃ v : ℕ → ℂ,
        (∀ n : ℕ, X / 2 < n → n ≤ X → n % 2 = 0 → c * X ≤ ‖v n‖) ∧
        ∑ n ∈ range (X + 1),
          ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - v n‖ ^ 2 ≤
            A * (X : ℝ) ^ (5 / 2 : ℝ) * (logScale X) ^ 4 := by
  obtain ⟨C, hC, Hloc⟩ := rational_arc_log hGRH
  obtain ⟨c, hc, P₀, Hlower⟩ := majorArcCoefficient_lower
  obtain ⟨X₀, _, Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  let A := (C + 2) ^ 2 * (4 + 4 * Real.pi)
  have hN : 1 ≤ N := by
    have hreal : (1 : ℝ) ≤ (N : ℝ) :=
      ((by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left ..)).trans (Nat.le_ceil _)
    exact_mod_cast hreal
  refine ⟨c, A, hc, by dsimp [A]; positivity, N, hN, ?_⟩
  intro X hNX
  have hx : max 256 X₀ ≤ (X : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hNX)
  have h256 : (256 : ℝ) ≤ X := (le_max_left ..).trans hx
  have h1 : (1 : ℝ) ≤ X := by linarith
  have hp : 0 < (X : ℝ) := by linarith
  obtain ⟨M, Q, hPQ, hQ, hQM, hMs, hs, hdir, hwidth, hpow, hsize⟩ :=
    Hcut X ((le_max_right ..).trans hx)
  have hsx : Real.sqrt X ≤ (X : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  have hQx : (Q : ℝ) ≤ X := ((Nat.cast_le.mpr hQM).trans hMs).trans hsx
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := arcModel X (Q : ℝ) Q (majorProfile X)
  let S := (X : ℝ) ^ (3 / 4 : ℝ) * logScale X
  refine ⟨fun n => fourierCoeff (fun t => (V t) ^ 2) (n : ℤ), ?_, ?_⟩
  · intro n hmid hn heven
    have hm : (X : ℝ) ≤ 2 * n := by exact_mod_cast (show X ≤ 2 * n by omega)
    change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q : ℝ) Q (majorProfile X) t) ^ 2)
      (n : ℤ)‖
    rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
    exact Hlower _ _ _ hPQ hp (by linarith) (Nat.cast_le.mpr hn)
      (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr heven)
  · have hS : 0 ≤ S :=
      mul_nonneg (Real.rpow_nonneg hp.le _) (zero_le_one.trans (one_le_logScale h1))
    have hsup := global_error_of_rational_approximations F (majorProfile X)
      hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
      (show 0 ≤ 2 * S from mul_nonneg (by norm_num) hS) (A := C * S)
      (fun i hi b hb => by
        obtain ⟨hq, hqM, _, ha⟩ := mem_majorArcIndices.mp hi
        simpa only [S, mul_assoc] using
          Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq, hqM, _, _⟩ := mem_majorArcIndices.mp hi
        simpa only [S, mul_assoc] using
          minor_profile_log h1 hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans hsx)
            hsize hminor)
    have hF : MemLp F 2 haarAddCircle :=
      (series_continuous (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hV := arcModel_memLp X Q Q _ (majorProfile_continuous hp) 2
    have hcoeff := finite_coefficient_error (range (X + 1)) F V hF hV
      (Filter.Eventually.of_forall hsup)
    have hco (n : ℕ) : fourierCoeff (fun t => (F t) ^ 2) (n : ℤ) =
        ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) :=
      mangoldt_series_coefficient h1 n
    simp only [hco] at hcoeff
    have hxp : ((X : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) * (X : ℝ) =
        (X : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      rw [show (5 / 2 : ℝ) = 3 / 4 * 2 + 1 by norm_num,
        Real.rpow_add hp, Real.rpow_one]
      norm_num
    refine hcoeff.trans ?_
    calc
      _ ≤ (C * S + 2 * S) ^ 2 * ((4 + 4 * Real.pi) * X * (logScale X) ^ 2) :=
        mul_le_mul_of_nonneg_left (combined_arc_energy_log h1 hQx hs) (sq_nonneg _)
      _ = A * (X : ℝ) ^ (5 / 2 : ℝ) * (logScale X) ^ 4 := by
        rw [← hxp]
        dsimp only [S, A]
        ring

private theorem mem_fresh_exceptions {n X : ℕ}
    (hn : n ∈ exceptionSet X \ exceptionSet (X / 2)) :
    X / 2 < n ∧ n ≤ X ∧ exceptional n := by
  obtain ⟨hmem, hout⟩ := mem_sdiff.mp hn
  obtain ⟨hr, he⟩ := mem_filter.mp hmem
  refine ⟨?_, Nat.le_of_lt_succ (mem_range.mp hr), he⟩
  by_contra! hlow
  exact hout (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlow), he⟩)

private theorem fresh_exception_count_log
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ((exceptionSet X \ exceptionSet (X / 2)).card : ℝ) ≤
        K * Real.sqrt X * (logScale X) ^ 4 := by
  obtain ⟨c, A, hc, hA, N, hN, H⟩ := coefficient_error_log hGRH
  obtain ⟨N₁, hprime⟩ := exceptional_mangoldt_eventually (c / 2) (by positivity)
  refine ⟨A / (c / 2) ^ 2, by positivity, 2 * (max N N₁ + 2), ?_⟩
  intro X hX
  have hXN : N ≤ X := by omega
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (hN.trans hXN)
  obtain ⟨v, hmain, hmean⟩ := H X hXN
  let S := exceptionSet X \ exceptionSet (X / 2)
  let D (n : ℕ) := ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - v n
  let c₀ := c / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hgap (n : ℕ) (hn : n ∈ S) : c₀ * X ≤ ‖D n‖ := by
    obtain ⟨hmid, hupper, he⟩ := mem_fresh_exceptions hn
    have hp := hprime n (by omega) he
    have hpos : 0 ≤ mangoldtConvolution n :=
      sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have hwt := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) X.cast_nonneg)
    let z := ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ)
    have hz : ‖z‖ ≤ c₀ * X := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.exp_pos _).le hpos)]
      exact (mul_le_of_le_one_left hpos hwt).trans
        (hp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hupper) hc₀.le))
    have hd := norm_sub_norm_le (v n) z
    rw [norm_sub_rev] at hd
    change ‖v n‖ - ‖z‖ ≤ ‖D n‖ at hd
    have hm := hmain n hmid hupper he.2.1
    linarith only [hm, hd, hz, show c * (X : ℝ) = 2 * (c₀ * X) by dsimp [c₀]; ring]
  have hsub : S ⊆ range (X + 1) :=
    fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hcount : (S.card : ℝ) * (c₀ * X) ^ 2 ≤
      A * (X : ℝ) ^ (5 / 2 : ℝ) * (logScale X) ^ 4 := by
    calc
      _ = ∑ _n ∈ S, (c₀ * X) ^ 2 := by simp
      _ ≤ ∑ n ∈ S, ‖D n‖ ^ 2 := sum_le_sum fun n hn =>
        pow_le_pow_left₀ (by positivity) (hgap n hn) _
      _ ≤ ∑ n ∈ range (X + 1), ‖D n‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg ‖D n‖
      _ ≤ _ := hmean
  have hxpow : (X : ℝ) ^ (5 / 2 : ℝ) = (X : ℝ) ^ (2 : ℕ) * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  change (S.card : ℝ) ≤ A / c₀ ^ 2 * Real.sqrt X * (logScale X) ^ 4
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hc₀ hx))
  calc
    _ ≤ _ := hcount
    _ = (A / c₀ ^ 2 * Real.sqrt X * (logScale X) ^ 4) * (c₀ * X) ^ 2 := by
      rw [hxpow]
      field_simp [hc₀.ne']

private theorem count_from_half_windows {K : ℝ} (hK : 0 < K) (N : ℕ)
    (H : ∀ X : ℕ, N ≤ X → ((exceptionSet X \ exceptionSet (X / 2)).card : ℝ) ≤
      K * Real.sqrt X * (logScale X) ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * Real.sqrt X * (logScale X) ^ 4 := by
  let B := max 2 N
  let C : ℝ := (B : ℝ) + 1 + 4 * K
  have hC : 0 < C := by dsimp [C]; positivity
  have hbudget : K + C * (3 / 4) ≤ C := by
    dsimp [C]
    linarith only [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨C, hC, fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | ind X ih =>
      intro hX
      have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
      by_cases hB : B ≤ X
      · have hBX : max 2 N ≤ X := hB
        have hhalf : 1 ≤ X / 2 := by omega
        have hsmall := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf
        have hhalfR : (((X / 2 : ℕ) : ℝ)) ≤ (X : ℝ) / 2 := by
          have h : ((X / 2 : ℕ) : ℝ) * 2 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 2
          linarith
        have hroot : Real.sqrt ((X / 2 : ℕ) : ℝ) ≤ (3 / 4) * Real.sqrt X := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
          linarith only [hhalfR, Nat.cast_nonneg (α := ℝ) X]
        have hlog : logScale (↑(X / 2 : ℕ)) ≤ logScale X := by
          unfold logScale
          linarith only [Real.log_le_log (Nat.cast_pos.mpr hhalf)
            (Nat.cast_le.mpr (Nat.div_le_self X 2))]
        have hlog₀ : 0 ≤ logScale (↑(X / 2 : ℕ)) :=
          zero_le_one.trans (one_le_logScale (by exact_mod_cast hhalf))
        have hsmall' : ((exceptionSet (X / 2)).card : ℝ) ≤
            C * ((3 / 4) * Real.sqrt X) * (logScale X) ^ 4 := by
          refine hsmall.trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hroot hC.le)
            (pow_le_pow_left₀ hlog₀ hlog _) (by positivity) (by positivity)
        have hsub : exceptionSet (X / 2) ⊆ exceptionSet X := by
          intro n hn
          obtain ⟨hr, he⟩ := mem_filter.mp hn
          exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), he⟩
        have hcard : ((exceptionSet X).card : ℝ) =
            ((exceptionSet X \ exceptionSet (X / 2)).card : ℝ) +
              ((exceptionSet (X / 2)).card : ℝ) := by
          exact_mod_cast (card_sdiff_add_card_eq_card hsub).symm
        rw [hcard]
        calc
          _ ≤ K * Real.sqrt X * (logScale X) ^ 4 +
              C * ((3 / 4) * Real.sqrt X) * (logScale X) ^ 4 := by
            exact add_le_add (H X ((le_max_right _ _).trans hBX)) hsmall'
          _ = (K + C * (3 / 4)) * Real.sqrt X * (logScale X) ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)) (by positivity)
      · have hcard := card_le_card (filter_subset exceptional (range (X + 1)))
        simp only [card_range] at hcard
        have hB' : X + 1 ≤ B + 1 := by omega
        have hs : 1 ≤ Real.sqrt (X : ℝ) := by
          simpa using Real.sqrt_le_sqrt hx
        have hl := one_le_logScale hx
        calc
          _ ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          _ ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hB'
          _ ≤ C := by
            dsimp [C]
            push_cast
            linarith only [hK]
          _ ≤ C * Real.sqrt X := le_mul_of_one_le_right hC.le hs
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)

private theorem none_iff_card_zero (n : ℕ) :
    ((range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)).card = 0 ↔
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨p, q, hp, hq, heq⟩
    have hsub : n - p = q := by omega
    exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by simpa [hsub] using hq⟩)
  · intro h p hp
    obtain ⟨hpn, hp, hq⟩ := mem_filter.mp hp
    have hle := mem_range.mp hpn
    exact h ⟨p, n - p, hp, hq, by omega⟩

open scoped Classical in
private theorem exact_exception_set (X : ℕ) : exceptionSet X =
    (Icc 4 X).filter (fun n => Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) := by
  classical
  ext n
  simp only [exceptionSet, exceptional, mem_filter, mem_Icc, mem_range,
    Nat.even_iff, none_iff_card_zero]
  constructor
  · rintro ⟨hX, h4, he, hn⟩
    exact ⟨⟨h4, by omega⟩, he, hn⟩
  · rintro ⟨⟨h4, hX⟩, he, hn⟩
    exact ⟨by omega, h4, he, hn⟩

open scoped Classical in
/-- A square-root bound for the actual prime Goldbach exceptional set. -/
theorem goldbach_exception_count
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((Icc 4 X).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤
          C * Real.sqrt X * Real.log X ^ 4 := by
  classical
  obtain ⟨K, hK, N, H⟩ := fresh_exception_count_log hGRH
  obtain ⟨C, hC, hcount⟩ := count_from_half_windows hK N H
  refine ⟨81 * C, by positivity, 4, ?_⟩
  intro X hX
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 1 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith only [Real.exp_one_lt_d9, hx])
  have hscale : logScale X ≤ 3 * Real.log X := by unfold logScale; linarith
  have hscale₀ : 0 ≤ logScale X := by unfold logScale; linarith
  rw [← exact_exception_set X]
  calc
    _ ≤ C * Real.sqrt X * (logScale X) ^ 4 := hcount X (by omega)
    _ ≤ C * Real.sqrt X * (3 * Real.log X) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscale₀ hscale _) (by positivity)
    _ = _ := by ring

end
end GoldbachSquareRootLog


theorem Conjectures.Goldbach.LiLiuSquareRootExceptionalSet : (by
  classical
  exact ∀ Θ : ℝ, 1 / 2 ≤ Θ → Θ < 11 / 12 →
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), χ.IsPrimitive → 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re ≤ Θ) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc 4 N).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤ C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 100) := by
  intro _ _ _ _
  obtain ⟨C, hC, N, H⟩ := GoldbachSquareRootLog.goldbach_exception_count LFunction_eq_zero_re
  refine ⟨C, hC, max N 4, ?_⟩
  intro X hX
  refine (H X ((le_max_left _ _).trans hX)).trans ?_
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast (le_max_right N 4).trans hX
  have hl : 1 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith only [Real.exp_one_lt_d9, hx])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by norm_num)) (by positivity)
