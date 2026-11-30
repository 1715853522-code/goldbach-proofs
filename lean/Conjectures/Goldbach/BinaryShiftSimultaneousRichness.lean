import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace BinaryShiftRich
open Finset AddCircle GoldbachDensityCircle GoldbachDensityTransfer GoldbachDensity MeasureTheory ArithmeticFunction
open scoped Topology

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def GRH : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2

set_option maxHeartbeats 1500000 in
/-- The dyadic mean-square input inside `GoldbachDensity.count_from_arc_estimates`. -/
theorem mean_square (hGRH : GRH) {ε : ℝ} (he : 0<ε) : ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X → ∃ m : ℕ → ℂ,
      (∀ n : ℕ, X/2<n → n≤X → n % 2 = 0 → c*X≤‖m n‖) ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
  classical
  have hη : 0 < ε/3 := by positivity
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error hGRH hη
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy hη
  obtain ⟨c,hc,P₀,Hlower⟩ := majorArcCoefficient_lower
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  have hx {X : ℕ} (h : N≤X) : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  have H (X : ℕ) (hN : N≤X) : ∃ Q : ℕ,
      (∀ n : ℕ, X/2<n → n≤X → n % 2 = 0 → c*X≤‖m X Q n‖) ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
    have h256 : (256:ℝ)≤X := (le_max_left ..).trans (hx hN)
    have h1 : (1:ℝ)≤X := by linarith
    have hp : 0<(X:ℝ) := by linarith
    obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
      Hcut X ((le_max_right ..).trans (hx hN))
    have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    refine ⟨Q,?_,?_⟩
    · intro n hh hn heven
      have hh' : X≤2*n := by omega
      have hreal : (X:ℝ)≤2*n := by exact_mod_cast hh'
      change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)‖
      rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
      exact Hlower _ _ _ hPQ hp (by linarith) (Nat.cast_le.mpr hn)
        (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr heven)
    · let S := (X:ℝ)^(3/4+ε/3)
      have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
        hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
        (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
        (A:=L*S)
        (fun i hi b hb => by
          obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
          exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
        (fun i hi b _ hminor => by
          obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
          exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
      have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
        (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
      have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
        (Filter.Eventually.of_forall hsup)
      have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
          ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
      simp only [hco] at hcoeff
      apply hcoeff.trans
      calc
        _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
          (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
        _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
  refine ⟨c, A, hc, by positivity, N, ?_⟩
  intro X hX
  obtain ⟨Q,h1,h2⟩ := H X hX
  exact ⟨m X Q, h1, h2⟩

noncomputable def bad (c : ℝ) (Y : ℕ) : Finset ℕ := by
  classical
  exact (Icc (Y/2+1) Y).filter (fun n => n % 2 = 0 ∧ mangoldtConvolution n ≤ c/2*Y)

theorem bad_count (hGRH : GRH) : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X →
    ((bad c X).card:ℝ) ≤ C*(X:ℝ)^(5/8:ℝ) := by
  classical
  obtain ⟨c,A,hc,hA,N,H⟩ := mean_square hGRH (show (0:ℝ)<1/8 by norm_num)
  refine ⟨c, 4*A/c^2, hc, by positivity, max N 1, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hp : (0:ℝ) < X := by exact_mod_cast hX1
  obtain ⟨m,h1,h2⟩ := H X ((le_max_left _ _).trans hX)
  have hterm : ∀ n ∈ bad c X, (c*X/2)^2 ≤ ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m n‖^2 := by
    intro n hn
    unfold bad at hn
    simp only [mem_filter, mem_Icc] at hn
    have hm := h1 n (by omega) hn.1.2 hn.2.1
    have hconv0 : 0 ≤ mangoldtConvolution n := by
      unfold mangoldtConvolution
      exact sum_nonneg (fun k _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    have he : Real.exp (-(n:ℝ)/X) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]; have : (0:ℝ) ≤ (n:ℝ)/X := by positivity
      linarith
    have hle : ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)‖ ≤ c*X/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_right he hconv0
      linarith [hn.2.2]
    have tri := norm_sub_norm_le (m n) ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)
    rw [norm_sub_rev] at tri
    have : 0 < c*X/2 := by positivity
    gcongr
    linarith
  have hsub : bad c X ⊆ range (X+1) := by
    intro n hn
    unfold bad at hn
    simp only [mem_filter, mem_Icc] at hn
    exact mem_range.mpr (by omega)
  have h3 := (card_nsmul_le_sum _ _ _ hterm).trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans h2)
  rw [nsmul_eq_mul] at h3
  have e : (X:ℝ)^(2+(1/2+1/8):ℝ) = (X:ℝ)^2*(X:ℝ)^(5/8:ℝ) := by
    rw [Real.rpow_add hp, Real.rpow_two]; norm_num
  rw [e] at h3
  have hX2 : 0 < (X:ℝ)^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : ((bad c X).card:ℝ)*c^2*(X:ℝ)^2 ≤ 4*A*(X:ℝ)^(5/8:ℝ)*(X:ℝ)^2 := by nlinarith
  exact le_of_mul_le_mul_right this hX2

noncomputable def np (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k

theorem np_nonneg (k : ℕ) : 0 ≤ np k := by
  unfold np; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem np_sum {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n+1), np k ≤ 2*Real.sqrt n*Real.log n := by
  classical
  have h := Chebyshev.psi_sub_theta_le (x := (n:ℝ)) (by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  refine le_trans (le_of_eq ?_) h
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : np 0 = 0 := by simp [np]
  rw [h0, zero_add, sum_filter]
  have : Ico (0+1) (n+1) = Ioc 0 n := by ext; simp; omega
  rw [this]
  apply sum_congr rfl
  intro k _
  unfold np
  by_cases hk : k.Prime <;> simp [hk]

def cnt (m : ℕ) : ℕ := ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card

theorem conv_le {n : ℕ} (hn : 1 ≤ n) :
    mangoldtConvolution n ≤ (Real.log n)^2*(cnt n) + 4*Real.sqrt n*(Real.log n)^2 := by
  classical
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hΛ (j : ℕ) (hj : j ≤ n) : vonMangoldt j ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simpa using hl
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj))
  have ht : ∀ k ∈ range (n+1), vonMangoldt k*vonMangoldt (n-k) ≤
      (if Nat.Prime k ∧ Nat.Prime (n-k) then (Real.log n)^2 else 0) + (np k*Real.log n + np (n-k)*Real.log n) := by
    intro k hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have a0 : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    have b0 : 0 ≤ vonMangoldt (n-k) := vonMangoldt_nonneg
    have a1 := hΛ k hkn
    have b1 := hΛ (n-k) (Nat.sub_le _ _)
    have n1 := mul_nonneg (np_nonneg k) hl
    have n2 := mul_nonneg (np_nonneg (n-k)) hl
    by_cases h1 : Nat.Prime k
    · by_cases h2 : Nat.Prime (n-k)
      · rw [if_pos ⟨h1,h2⟩]
        nlinarith
      · have e2 : np (n-k) = vonMangoldt (n-k) := by simp [np, h2]
        rw [if_neg (fun h => h2 h.2), e2]
        nlinarith
    · have e1 : np k = vonMangoldt k := by simp [np, h1]
      rw [if_neg (fun h => h1 h.1)]
      rw [e1] at n1 ⊢
      nlinarith
  unfold mangoldtConvolution
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hflip : ∑ k ∈ range (n+1), np (n-k)*Real.log n = ∑ k ∈ range (n+1), np k*Real.log n :=
    sum_flip (fun k => np k*Real.log n)
  rw [hflip, ← sum_mul]
  have hnp := mul_le_mul_of_nonneg_right (np_sum hn) hl
  have hc : ∑ k ∈ range (n+1), (if Nat.Prime k ∧ Nat.Prime (n-k) then (Real.log n)^2 else 0) ≤ (Real.log n)^2*(cnt n) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold cnt
    norm_cast
    apply card_le_card
    intro k hk
    simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
    exact ⟨⟨hk.2.1.two_le, by omega⟩, hk.2⟩
  nlinarith

theorem final (hGRH : GRH) : (by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)) := by
  classical
  obtain ⟨c,C,hc,hC,N,HB⟩ := bad_count hGRH
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, 32*(Real.sqrt x*(Real.log x)^2) ≤ c/4*x := by
    have h1 : (fun x : ℝ => (Real.log x)^2) =o[Filter.atTop] (fun x : ℝ => x^(1/2:ℝ)) := by
      have := isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)
      simpa using this
    have h2 := h1.bound (c := c/128) (by positivity)
    filter_upwards [h2, Filter.eventually_gt_atTop 0] with x hx hx0
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    have hs := Real.mul_self_sqrt hx0.le
    have hs0 := Real.sqrt_nonneg x
    nlinarith [mul_le_mul_of_nonneg_left hx hs0]
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog)
  refine ⟨c/16, 48*C, by positivity, by positivity, max (max N M) 16, ?_⟩
  intro X hX L E
  have hXN : N ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXM : M ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hXr : (16:ℝ) ≤ X := by exact_mod_cast hX16
  have hp : (0:ℝ) < X := by linarith
  have hlogX := hM X hXM
  have hl1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hp]; linarith [Real.exp_one_lt_d9]
  -- few representations force a small convolution
  have key (m Y : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2*X) (hXY : X ≤ Y) (hm : (cnt m:ℝ) < c/16*(X:ℝ)/(Real.log (X:ℝ))^2) :
      mangoldtConvolution m ≤ c/2*Y := by
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm1
    have hm2r : (m:ℝ) ≤ 2*X := by exact_mod_cast hm2
    have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hmr
    have hlm : Real.log m ≤ 2*Real.log X := by
      have : Real.log m ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at this; exact_mod_cast this
    have hsq : (Real.log m)^2 ≤ 4*(Real.log X)^2 := by nlinarith
    have hsm : Real.sqrt m ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hp.le]; linarith
    have h1 : (Real.log m)^2*(cnt m) ≤ c/4*X := by
      have hlp : 0 < (Real.log X)^2 := by positivity
      calc (Real.log m)^2*(cnt m) ≤ (4*(Real.log X)^2)*(c/16*(X:ℝ)/(Real.log (X:ℝ))^2) := by gcongr
        _ = _ := by field_simp; norm_num
    have h2 : 4*Real.sqrt m*(Real.log m)^2 ≤ 32*(Real.sqrt X*(Real.log X)^2) := by
      calc _ ≤ 4*(2*Real.sqrt X)*(4*(Real.log X)^2) := by gcongr
        _ = _ := by ring
    have h3 := conv_le hm1
    have hY : (X:ℝ) ≤ Y := by exact_mod_cast hXY
    nlinarith
  have hsub : E ⊆ (Icc 1 L).biUnion (fun e => (bad c X ∪ bad c (2*X)).image (fun m => m+2^e)) := by
    intro n hn
    dsimp only [E] at hn
    simp only [mem_filter, mem_Ico] at hn
    obtain ⟨⟨hn1,hn2⟩,hev,e,he,hG⟩ := hn
    obtain ⟨he1,he2⟩ := mem_Icc.mp he
    have hpw : 2^e*2^e ≤ X := by
      rw [← pow_add]
      calc 2^(e+e) ≤ 2^(Nat.log 2 X) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [L] at he2; omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h4 : 4*2^e ≤ X := by
      rcases Nat.lt_or_ge e 2 with h | h
      · have : e = 1 := by omega
        rw [this]; omega
      · have : 4 ≤ 2^e := by
          calc 4 = 2^2 := by norm_num
            _ ≤ 2^e := Nat.pow_le_pow_right (by norm_num) h
        calc 4*2^e ≤ 2^e*2^e := Nat.mul_le_mul_right _ this
          _ ≤ X := hpw
    have hpos : 0 < 2^e := by positivity
    have hev2 : 2^e % 2 = 0 := by
      have : e = (e-1)+1 := by omega
      rw [this, pow_succ]; omega
    have hnev : n % 2 = 0 := Nat.even_iff.mp hev
    rw [mem_biUnion]
    refine ⟨e, he, ?_⟩
    rw [mem_image]
    refine ⟨n-2^e, ?_, by omega⟩
    generalize hP : 2^e = P at *
    have hcnt : (cnt (n-P):ℝ) < c/16*(X:ℝ)/(Real.log (X:ℝ))^2 := hG
    rw [mem_union]
    rcases Nat.lt_or_ge X (n-P) with h | h
    · right
      unfold bad
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact key (n-P) (2*X) (by omega) (by omega) (by omega) hcnt
    · left
      unfold bad
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, h⟩, by omega, ?_⟩
      exact key (n-P) X (by omega) (by omega) le_rfl hcnt
  have hcard : (E.card:ℝ) ≤ L*(C*(X:ℝ)^(5/8:ℝ) + C*((2*X:ℕ):ℝ)^(5/8:ℝ)) := by
    have h1 : E.card ≤ L*((bad c X).card+(bad c (2*X)).card) := by
      refine (card_le_card hsub).trans ?_
      refine (card_biUnion_le).trans ?_
      calc _ ≤ ∑ e ∈ Icc 1 L, ((bad c X).card+(bad c (2*X)).card) :=
            sum_le_sum (fun e _ => card_image_le.trans (card_union_le _ _))
        _ = _ := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    have h2 := HB X hXN
    have h3 := HB (2*X) (by omega)
    calc (E.card:ℝ) ≤ ((L*((bad c X).card+(bad c (2*X)).card) : ℕ):ℝ) := by exact_mod_cast h1
      _ = L*(((bad c X).card:ℝ)+((bad c (2*X)).card:ℝ)) := by push_cast; ring
      _ ≤ _ := by gcongr
  have h2X : ((2*X:ℕ):ℝ)^(5/8:ℝ) ≤ 2*(X:ℝ)^(5/8:ℝ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hp.le]
    gcongr
    calc (2:ℝ)^(5/8:ℝ) ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hL : (L:ℝ) ≤ 16*(X:ℝ)^(1/8:ℝ) := by
    have h1 : (L:ℝ) ≤ (Nat.log 2 X:ℕ) := by exact_mod_cast Nat.div_le_self _ _
    have h2 : ((Nat.log 2 X:ℕ):ℝ)*Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3 := Real.log_le_rpow_div hp.le (show (0:ℝ) < 1/8 by norm_num)
    have h4 := Real.log_two_gt_d9
    have h5 : (0:ℝ) ≤ ((Nat.log 2 X:ℕ):ℝ) := Nat.cast_nonneg _
    have h6 : (X:ℝ)^(1/8:ℝ)/(1/8) = 8*(X:ℝ)^(1/8:ℝ) := by ring
    rw [h6] at h3
    nlinarith
  have hx58 : 0 < (X:ℝ)^(5/8:ℝ) := Real.rpow_pos_of_pos hp _
  have hx18 : 0 < (X:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hp _
  have e34 : (X:ℝ)^((3:ℝ)/4) = (X:ℝ)^(1/8:ℝ)*(X:ℝ)^(5/8:ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  rw [e34]
  calc (E.card:ℝ) ≤ L*(C*(X:ℝ)^(5/8:ℝ) + C*((2*X:ℕ):ℝ)^(5/8:ℝ)) := hcard
    _ ≤ (16*(X:ℝ)^(1/8:ℝ))*(C*(X:ℝ)^(5/8:ℝ) + C*(2*(X:ℝ)^(5/8:ℝ))) := by gcongr
    _ = _ := by ring

end BinaryShiftRich

theorem Conjectures.Goldbach.BinaryShiftSimultaneousRichness : (by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)) :=
  BinaryShiftRich.final LFunction_eq_zero_re
