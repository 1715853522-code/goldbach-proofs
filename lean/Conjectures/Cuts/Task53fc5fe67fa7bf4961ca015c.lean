import Mathlib
import Main
import Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302

namespace ModEightLowCert
open LowHeightCert16 LowHeightCertGamma1

def tabP : List (ℤ × ℤ) :=
  [(0, 0), (1000000, 0), (0, 0), (-1000000, 0), (0, 0), (-1000000, 0), (0, 0), (1000000, 0)]

def tabM : List (ℤ × ℤ) :=
  [(0, 0), (1000000, 0), (0, 0), (1000000, 0), (0, 0), (-1000000, 0), (0, 0), (-1000000, 0)]

def boxesP : List (ℤ × ℤ × ℕ × ℕ) :=
  [(-4700000, -4600000, 32, 4), (-4600000, -4550000, 24, 1), (-4550000, -4400000, 16, 2),
    (-4400000, -3850000, 16, 4), (-3850000, -3550000, 8, 1), (-3550000, -2100000, 8, 2),
    (-2100000, -1350000, 8, 1), (-1350000, -600000, 8, 2), (-600000, 650000, 8, 5),
    (650000, 1400000, 8, 2), (1400000, 2200000, 8, 1), (2200000, 3200000, 8, 1),
    (3200000, 3850000, 8, 2), (3850000, 4400000, 16, 4), (4400000, 4550000, 16, 2),
    (4550000, 4600000, 24, 1), (4600000, 4700000, 32, 4)]

def boxesM : List (ℤ × ℤ × ℕ × ℕ) :=
  [(-3400000, -3300000, 16, 2), (-3300000, -3050000, 16, 4), (-3050000, -2700000, 8, 2),
    (-2700000, -1400000, 8, 4), (-1400000, 2400000, 8, 8), (2400000, 2950000, 8, 2),
    (2950000, 3200000, 16, 2), (3200000, 3400000, 16, 4)]

set_option maxRecDepth 100000 in
def certPA : PLift (certCheckBoxes 8 tabP (-4700000) 4700000 boxesP = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def certMA : PLift (certCheckBoxes 8 tabM (-3400000) 3400000 boxesM = true) := ⟨by decide +kernel⟩

end ModEightLowCert

namespace ModEightLowFinal
open Conjectures.Goldbach.GmUnsmoothPsiApAux LowHeightCert16 LowHeightCertGamma1 CharClassMod10
open ModEightLowCert
open private LowHeightCertGamma1.approx_zero LowHeightCertGamma1.approx_one
  LowHeightCertGamma1.approx_neg_one LowHeightCertGamma1.approx_of_eq
  LowHeightCertGamma1.char_zero_of_not_coprime LowHeightCertGamma1.ne_one_of_isPrimitive
  LowHeightCertGamma1.roots_of_unity_2 conductor_ne_two
  from Conjectures.Cuts.Task210bb614adf36e462009f5f5

theorem units8 (u : (ZMod 8)ˣ) :
    (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨ (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 3 * 5 := by
  have key : ∀ z w : ZMod 8, z * w = 1 → z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 3 * 5 := by decide
  exact key _ _ u.mul_inv

theorem eq_of_35 (χ χ' : DirichletCharacter ℂ 8) (h3 : χ 3 = χ' 3) (h5 : χ 5 = χ' 5) : χ = χ' := by
  refine MulChar.ext fun u => ?_
  rcases units8 u with h | h | h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact h3
  · exact h5
  · rw [map_mul, map_mul, h3, h5]

theorem sq_vals (χ : DirichletCharacter ℂ 8) {a : ZMod 8} (ha : a ^ 2 = 1) : χ a = 1 ∨ χ a = -1 :=
  LowHeightCertGamma1.roots_of_unity_2 (by rw [← map_pow, ha, map_one])

theorem cases8 (χ : DirichletCharacter ℂ 8) (hχ : χ ≠ 1) :
    (χ 3 = -1 ∧ χ 5 = 1 ∧ χ.conductor = 4) ∨ (χ 3 = -1 ∧ χ 5 = -1 ∧ χ.conductor = 8) ∨
      (χ 3 = 1 ∧ χ 5 = -1 ∧ χ.conductor = 8) := by
  have hc1 : χ.conductor ≠ 1 := fun h => hχ ((χ.eq_one_iff_conductor_eq_one).2 h)
  have hc2 : χ.conductor ≠ 2 := conductor_ne_two χ
  have hdvd : χ.conductor ∣ 8 := χ.conductor_dvd_level
  have hle : χ.conductor ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hv3 := sq_vals χ (a := 3) (by decide)
  have hv5 := sq_vals χ (a := 5) (by decide)
  have one3 : (1 : DirichletCharacter ℂ 8) 3 = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one (3 : ZMod 8) (by decide))
  have one5 : (1 : DirichletCharacter ℂ 8) 5 = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one (5 : ZMod 8) (by decide))
  by_cases h5 : χ 5 = 1
  · have h4 : χ.conductor ∣ 4 := by
      refine (χ.mem_conductorSet_iff_conductor_dvd (by norm_num)).1
        ((DirichletCharacter.factorsThrough_iff_ker_unitsMap (by norm_num)).2 fun u hu => ?_)
      rw [MonoidHom.mem_ker] at hu ⊢
      have hv := congrArg Units.val hu
      rw [ZMod.unitsMap_val, Units.val_one] at hv
      refine Units.ext ?_
      rw [MulChar.coe_toUnitHom, Units.val_one]
      have key : ∀ z w : ZMod 8, (ZMod.cast z : ZMod 4) = 1 → z * w = 1 → z = 1 ∨ z = 5 := by decide
      rcases key _ _ hv u.mul_inv with h | h <;> rw [h]
      · exact map_one χ
      · exact h5
    have h3 : χ 3 = -1 := hv3.resolve_left fun h3 => hχ (eq_of_35 χ 1 (by rw [h3, one3]) (by rw [h5, one5]))
    have hle4 : χ.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) h4
    refine Or.inl ⟨h3, h5, ?_⟩
    interval_cases h : χ.conductor <;> omega
  · have h5' : χ 5 = -1 := hv5.resolve_left h5
    have h4 : ¬ χ.conductor ∣ 4 := fun h => h5 (by
      simpa using (χ.primitiveCharacter_apply_of_isCoprime (a := 5)
        (by norm_num [Int.isCoprime_iff_gcd_eq_one])).symm.trans (by
          rw [show ((5 : ℤ) : ZMod χ.conductor) = ((1 : ℤ) : ZMod χ.conductor) from
            (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
              (dvd_sub_comm.1 ((Int.natCast_dvd_natCast.2 h).trans (by norm_num))), Int.cast_one, map_one]))
    have hc8 : χ.conductor = 8 := by interval_cases h : χ.conductor <;> omega
    rcases hv3 with h3 | h3
    · exact Or.inr (Or.inr ⟨h3, h5', hc8⟩)
    · exact Or.inr (Or.inl ⟨h3, h5', hc8⟩)

theorem csh_le8 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : charSafeHeight χ ≤ 8 := by
  unfold charSafeHeight primSafeHeight; split_ifs <;> norm_num

theorem psh4 {q : ℕ} [NeZero q] (hq : q = 4) (ψ : DirichletCharacter ℂ q) : primSafeHeight q ψ = 5.8 := by
  subst hq; unfold primSafeHeight; simp

theorem psh8 {q : ℕ} [NeZero q] (hq : q = 8) (ψ : DirichletCharacter ℂ q) :
    primSafeHeight q ψ = if ψ ((3 : ℤ) : ZMod q) = -1 then 4.7 else 3.4 := by
  subst hq; unfold primSafeHeight; simp

theorem psh5 {q : ℕ} [NeZero q] (hq : q = 5) (ψ : DirichletCharacter ℂ q) :
    primSafeHeight q ψ = if ψ ((7 : ℤ) : ZMod q) = -1 then 6.4 else 3.9 := by
  subst hq; unfold primSafeHeight; simp; rw [show (7 : ZMod 5) = 2 by decide]

theorem ne_zero_mod8 (ψ : DirichletCharacter ℂ 8) (hψ : ψ.IsPrimitive) {t : ℝ}
    (ht : |t| ≤ primSafeHeight 8 ψ) : ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hne := LowHeightCertGamma1.ne_one_of_isPrimitive (by norm_num) hψ
  have hc : ψ.conductor = 8 := hψ
  rw [psh8 rfl ψ] at ht
  rcases cases8 ψ hne with h | ⟨h3, h5, -⟩ | ⟨h3, h5, -⟩
  · rw [h.2.2] at hc; norm_num at hc
  · have h7 : ψ 7 = 1 := by rw [show (7 : ZMod 8) = 3 * 5 by decide, map_mul, h3, h5]; norm_num
    have hb := abs_le.mp (by simpa [h3] using ht : |t| ≤ 4.7)
    refine LFunction_ne_zero_of_certCheckBoxes hne tabP (fun r hr => ?_) boxesP (-4700000) 4700000
      certPA.down t (by norm_num [SR]; linarith) (by norm_num [SR]; linarith)
    interval_cases r <;> first
      | exact LowHeightCertGamma1.approx_of_eq
          (LowHeightCertGamma1.char_zero_of_not_coprime ψ (by decide)) LowHeightCertGamma1.approx_zero
      | exact LowHeightCertGamma1.approx_of_eq (map_one ψ) LowHeightCertGamma1.approx_one
      | exact LowHeightCertGamma1.approx_of_eq h3 LowHeightCertGamma1.approx_neg_one
      | exact LowHeightCertGamma1.approx_of_eq h5 LowHeightCertGamma1.approx_neg_one
      | exact LowHeightCertGamma1.approx_of_eq h7 LowHeightCertGamma1.approx_one
  · have h7 : ψ 7 = -1 := by rw [show (7 : ZMod 8) = 3 * 5 by decide, map_mul, h3, h5]; norm_num
    have hb := abs_le.mp (by simpa [h3, show (1 : ℂ) ≠ -1 by norm_num] using ht : |t| ≤ 3.4)
    refine LFunction_ne_zero_of_certCheckBoxes hne tabM (fun r hr => ?_) boxesM (-3400000) 3400000
      certMA.down t (by norm_num [SR]; linarith) (by norm_num [SR]; linarith)
    interval_cases r <;> first
      | exact LowHeightCertGamma1.approx_of_eq
          (LowHeightCertGamma1.char_zero_of_not_coprime ψ (by decide)) LowHeightCertGamma1.approx_zero
      | exact LowHeightCertGamma1.approx_of_eq (map_one ψ) LowHeightCertGamma1.approx_one
      | exact LowHeightCertGamma1.approx_of_eq h3 LowHeightCertGamma1.approx_one
      | exact LowHeightCertGamma1.approx_of_eq h5 LowHeightCertGamma1.approx_neg_one
      | exact LowHeightCertGamma1.approx_of_eq h7 LowHeightCertGamma1.approx_neg_one

theorem ne_zero_low {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (hq : q = 4 ∨ q = 5 ∨ q = 8) {t : ℝ} (ht : |t| ≤ primSafeHeight q ψ) :
    ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  rcases hq with h | h | h
  · exact LFunction_ne_zero_of_primSafeHeight (by omega) (by omega) h ψ hψ ht
  · subst h
    refine ModFiveLowFinal.LFunction_ne_zero_low ψ
      (LowHeightCertGamma1.ne_one_of_isPrimitive (by norm_num) hψ) ?_
    rw [psh5 rfl ψ, show ((7 : ℤ) : ZMod 5) = 2 by decide] at ht
    exact ht
  · subst h; exact ne_zero_mod8 ψ hψ ht

theorem cond_mem {d : ℕ} [NeZero d] (hd : d = 8 ∨ d = 10) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    χ.conductor = 4 ∨ χ.conductor = 5 ∨ χ.conductor = 8 := by
  have h1 := two_le_conductor_of_ne_one χ hχ
  have h2 := conductor_ne_two χ
  have h3 : χ.conductor ≤ qmaxNat d := conductor_le_qmaxNat (by omega) χ
  have h4 := χ.conductor_dvd_level
  rcases hd with rfl | rfl
  · rw [show qmaxNat 8 = 8 by decide] at h3
    interval_cases h : χ.conductor <;> omega
  · rw [show qmaxNat 10 = 5 by decide] at h3
    interval_cases h : χ.conductor <;> omega

end ModEightLowFinal

noncomputable section

namespace ModEightAnalyticTail

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux SharpZeroTailCore LowHeightCert16 LowHeightCertGamma1
open SmoothZetaIBP Route1PlusAssembly CharClassMod10
open ModFiveAnalyticTail (zetaTailPart2_nonneg zetaSumPart3_nonneg zeroTailPart2_nonneg_gen
  zeroSumPart3_nonneg_gen zetaTerm_le_box chiTerm_le_box)

set_option maxHeartbeats 600000 in
theorem psi_err (hGRH : GRHHyp) {d a c : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd10 : d ≤ 10) (hd : d = 8 ∨ d = 10) (ha : Nat.Coprime a d) (hc2 : 2 ≤ c)
    (hc32 : c ≤ 32)
    {x : ℝ} (hx : 300000000000 ≤ x) :
    let ph : ℝ := (d.totient : ℝ)
    |psiAP x d a - x / ph| / Real.sqrt x ≤
      (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) +
        zetaTerm x c +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          chiTerm x c χ.conductor (charSafeHeight χ)) / ph := by
  intro ph
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (547722 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hc2R : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hc32R : (c : ℝ) ≤ 32 := by exact_mod_cast hc32
  have hc0 : (0 : ℝ) < (c : ℝ) := by linarith only [hc2R]
  set δ : ℝ := (c : ℝ) / Real.sqrt x
  set U : ℝ := 2 / δ
  have hδ0 : 0 < δ := div_pos hc0 hsx_pos
  have hδ_lo : 2 / Real.sqrt x ≤ δ := div_le_div_of_nonneg_right hc2R hsx_pos.le
  have hδ_hi : δ ≤ 32 / Real.sqrt x := div_le_div_of_nonneg_right hc32R hsx_pos.le
  have hδ_small : δ ≤ 1 / 10000 := by
    have : 32 / Real.sqrt x ≤ 32 / 547722 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [hδ_hi, this]
  have hU_ge : 20000 ≤ U := by dsimp [U]; rw [le_div_iff₀ hδ0]; linarith only [hδ_small]
  have hph_ge2 : (2 : ℝ) ≤ ph := by dsimp [ph]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hph_pos : 0 < ph := by linarith only [hph_ge2]
  have hd_lt_sx : (d : ℝ) < Real.sqrt x := by
    have : (d : ℝ) ≤ 10 := by exact_mod_cast hd10
    linarith only [this, hsx_ge]
  have hω : (d.primeFactors.card : ℝ) ≤ 2 := by
    exact_mod_cast ModFiveAnalyticTail.primeFactors_card_le_two hd3 hd10
  have hlog_expy : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    intro y _ hy_hi
    have h1 : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add]; ring_nf
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) ‹x * Real.exp (-δ) ≤ y›
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hsqy_le : ∀ y : ℝ, y ≤ x * Real.exp δ → Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    intro y hy_hi
    calc Real.sqrt y ≤ Real.sqrt (x * Real.exp δ) := Real.sqrt_le_sqrt hy_hi
      _ = Real.sqrt x * Real.sqrt (Real.exp δ) := Real.sqrt_mul hx0.le _
      _ = Real.sqrt x * Real.exp (δ / 2) := by rw [← Real.exp_half δ]
  have hnonprinc_bnd : ∀ (y : ℝ), x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
        Real.sqrt x * chiTerm x c χ.conductor (charSafeHeight χ) := by
    intro y hy_lo hy_hi χ hχ1
    set q := χ.conductor
    have : NeZero q := ⟨χ.conductor_ne_zero⟩
    have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hq_le_d : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hqc : q = 4 ∨ q = 5 ∨ q = 8 := ModEightLowFinal.cond_mem hd χ hχ1
    have hq_lt_sx : (q : ℝ) < Real.sqrt x := lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt_sx
    set χq := χ.primitiveCharacter
    have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
      dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
    have hy2 : 2 ≤ y := by
      have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      nlinarith only [h1, hδ_small, hy_lo, hx]
    have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
    set T₀ : ℝ := charSafeHeight χ
    have hT2 : 2 ≤ T₀ := charSafeHeight_ge_two χ
    have hT8 : T₀ ≤ 8 := ModEightLowFinal.csh_le8 χ
    obtain ⟨Zlow, hZlow_mem, hprim_bnd⟩ := primitiveCharacter_smooth_split_bound hGRH hq2 χq hχq
      (by linarith only [hx] : (340000 : ℝ) ≤ x) hq_lt_sx hδ_lo hδ_hi hy_lo hy_hi
      hT2 (by linarith only [hT8, hU_ge] : T₀ ≤ 2 / δ)
      (fun Z _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hZlow_empty : Zlow = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      obtain ⟨hre0, hre1, him, hzero⟩ := (hZlow_mem ρ).mp hρ
      have hre_half : ρ.re = 1 / 2 := zero_re_eq_half hGRH χq hχq hre0 hre1 hzero
      have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre_half]
      rw [hρ_eq] at hzero
      exact ModEightLowFinal.ne_zero_low χq hχq hqc him hzero
    rw [hZlow_empty, Finset.sum_empty, add_zero] at hprim_bnd
    have hztail_le : U ^ 2 * nUpper q (x ^ 2) / (x ^ 2) ^ 3 ≤ 0.002 := by
      have hqm1 : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
      have hqm_d : qmaxNat d ≤ d := by unfold qmaxNat; split_ifs <;> omega
      have hq_qm : q ≤ qmaxNat d := conductor_le_qmaxNat hd3 χ
      have hmono : nUpper q (x ^ 2) ≤ nUpper (qmaxNat d) (x ^ 2) := by
        unfold nUpper
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hqdR : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hq_qm
        have h1 : Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤
            Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) :=
          Real.log_le_log (by positivity) (by gcongr)
        have h2 : Real.log ((q : ℝ) * x ^ 2) ≤ Real.log ((qmaxNat d : ℝ) * x ^ 2) :=
          Real.log_le_log (by positivity) (by gcongr)
        nlinarith [div_nonneg (sq_nonneg x) Real.pi_pos.le]
      have h2 := primitiveCharacter_zero_tail hqm1 hqm_d
        (by linarith only [hx] : (340000 : ℝ) ≤ x) hd_lt_sx hδ0 hδ_lo
      have h3 : U ^ 2 * nUpper q (x ^ 2) / (x ^ 2) ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) (x ^ 2) / (x ^ 2) ^ 3 := by gcongr
      dsimp only [U] at h3 ⊢; linarith only [h3, h2]
    have heuler2 : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 2 * (Real.log x + 2 * δ) :=
      mul_le_mul hω (hlog_expy y hy_lo hy_hi)
        (Real.log_nonneg (by nlinarith only [hy2, Real.one_le_exp hδ0.le])) (by norm_num)
    have hsum_nn : 0 ≤ (1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by
      have hp2_nn := zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge
      have hp3_nn := zeroSumPart3_nonneg_gen hq2 hU_ge
      positivity
    have htri : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
          (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))‖ +
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ := by
      set A := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
      set B := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
      calc ‖A‖ = ‖(A - B) + B‖ := by ring_nf
        _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    have hsqrt_part : Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
          (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q (x ^ 2) / (x ^ 2) ^ 3)) ≤
        Real.sqrt x * (Real.exp (δ / 2) * ((1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
          (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002))) := by
      have hmid : (1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q (x ^ 2) / (x ^ 2) ^ 3) ≤
          (1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by
        have hb : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q (x ^ 2) / (x ^ 2) ^ 3) ≤
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) :=
          mul_le_mul_of_nonneg_left (by linarith only [hztail_le]) (by positivity)
        linarith only [hb]
      calc Real.sqrt y * _
          ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
              (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002)) :=
            mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
        _ ≤ (Real.sqrt x * Real.exp (δ / 2)) * ((1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
              (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002)) :=
            mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
        _ = _ := by ring
    have hchi_eq : Real.sqrt x * chiTerm x c q T₀ =
        Real.sqrt x * (Real.exp (δ / 2) * ((1 + δ ^ 2 / 32) * zeroTailPart2 q T₀ U 0 +
          (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002))) +
        ((3 / 2 : ℝ) * (2.62 * Real.log (q : ℝ) + 11.78) + 0.012 + 7 * (Real.log x + 2 * δ)) := by
      unfold chiTerm; dsimp only [δ, U]; field_simp [hsx_pos.ne']
    rw [hchi_eq]
    linarith only [htri, heuler, heuler2, hprim_bnd, hsqrt_part]
  set S_np : ℝ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
    chiTerm x c χ.conductor (charSafeHeight χ)
  have horth_diff : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      let S_ap : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
      let S_pr : ℝ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
      |ph * S_ap - S_pr| ≤ Real.sqrt x * S_np := by
    intro y hy_lo hy_hi S_ap S_pr
    have horth := smooth_orthogonality ha y δ
    have hre_lhs : ((d.totient : ℂ) *
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          if Nat.ModEq d n a then
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
          else 0)).re = ph * S_ap := by
      have hcast : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          if Nat.ModEq d n a then
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
          else 0) = ((S_ap : ℝ) : ℂ) := by
        dsimp [S_ap]; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      rw [hcast, show (d.totient : ℂ) = ((ph : ℝ) : ℂ) from (Complex.ofReal_natCast d.totient).symm,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsplit : (∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) =
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
      congr 1
      have hunit : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]
        exact (u⁻¹).isUnit
      rw [MulChar.one_apply hunit, one_mul]
    have hsub_eq : ph * S_ap - S_pr =
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re := by
      have hre := congrArg Complex.re horth
      rw [hre_lhs, hsplit, Complex.add_re] at hre
      dsimp [S_pr]; linarith only [hre]
    rw [hsub_eq]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            Real.sqrt x * chiTerm x c χ.conductor (charSafeHeight χ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rw [norm_mul]
          have h1 : ‖χ (a : ZMod d)⁻¹‖ ≤ 1 := χ.norm_le_one _
          have h2 := hnonprinc_bnd y hy_lo hy_hi χ (Finset.ne_of_mem_erase hχ)
          calc ‖χ (a : ZMod d)⁻¹‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = _ := one_mul _
            _ ≤ Real.sqrt x * chiTerm x c χ.conductor (charSafeHeight χ) := h2
      _ = Real.sqrt x * S_np := by rw [← Finset.mul_sum]
  have hpr_err_le : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      Real.sqrt y * ((1 + δ ^ 2 / 32) * zetaTailPart2 14 U + (1 + δ ^ 2 / 8) * (zetaSumPart3 U + 0.002)) +
        8 * Real.exp δ / δ + 1 + (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      Real.sqrt x * zetaTerm x c := by
    intro y hy_lo hy_hi
    have hy2 : 2 ≤ y := by
      have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      nlinarith only [h1, hδ_small, hy_lo, hx]
    have hsum_nn : 0 ≤ (1 + δ ^ 2 / 32) * zetaTailPart2 14 U + (1 + δ ^ 2 / 8) * (zetaSumPart3 U + 0.002) := by
      have hp2_nn := zetaTailPart2_nonneg hU_ge
      have hp3_nn := zetaSumPart3_nonneg hU_ge
      positivity
    have hsq_bnd : Real.sqrt y * ((1 + δ ^ 2 / 32) * zetaTailPart2 14 U +
          (1 + δ ^ 2 / 8) * (zetaSumPart3 U + 0.002)) ≤
        Real.sqrt x * Real.exp (δ / 2) * ((1 + δ ^ 2 / 32) * zetaTailPart2 14 U +
          (1 + δ ^ 2 / 8) * (zetaSumPart3 U + 0.002)) :=
      mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
    have heuler2 : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 2 * (Real.log x + 2 * δ) :=
      mul_le_mul hω (hlog_expy y hy_lo hy_hi)
        (Real.log_nonneg (by nlinarith only [hy2, Real.one_le_exp hδ0.le])) (by norm_num)
    have hzeta_eq : Real.sqrt x * zetaTerm x c =
        Real.sqrt x * Real.exp (δ / 2) * ((1 + δ ^ 2 / 32) * zetaTailPart2 14 U +
          (1 + δ ^ 2 / 8) * (zetaSumPart3 U + 0.002)) +
        8 * Real.exp δ / δ + 1 + 2 * (Real.log x + 2 * δ) := by
      unfold zetaTerm; dsimp only [δ, U]; field_simp [hc0.ne', hsx_pos.ne']; ring
    rw [hzeta_eq]; linarith only [hsq_bnd, heuler2]
  obtain ⟨hsand_lo, hsand_hi⟩ := smoothPhi_ap_sandwich (by linarith only [hx] : (2 : ℝ) ≤ x) hδ0 d a
  have hy_lo_le_hi : x * Real.exp (-δ) ≤ x * Real.exp δ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le
  have hpr_lo := (smooth_principal_sharp_bounds hGRH hd3 (by linarith only [hx]) hδ_lo hδ_hi le_rfl hy_lo_le_hi).1
  have hpr_hi := (smooth_principal_sharp_bounds hGRH hd3 (by linarith only [hx]) hδ_lo hδ_hi hy_lo_le_hi le_rfl).2
  have hpr_err_lo := hpr_err_le (x * Real.exp (-δ)) le_rfl hy_lo_le_hi
  have hpr_err_hi := hpr_err_le (x * Real.exp δ) hy_lo_le_hi le_rfl
  have horth_lo := horth_diff (x * Real.exp (-δ)) le_rfl hy_lo_le_hi
  have horth_hi := horth_diff (x * Real.exp δ) hy_lo_le_hi le_rfl
  have hsinh_ge1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have h := sinh_div_sq_ge_one (show 0 < δ / 2 by linarith only [hδ0])
    simpa [show 2 * (δ / 2) = δ by ring] using h
  have hsinh_le : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have h := sinh_div_sq_le (show 0 < δ / 2 by linarith only [hδ0]) (by linarith only [hδ_small])
    simpa [show 2 * (δ / 2) = δ by ring, show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring] using h
  have hexp_ub : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
    linarith only [exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ_small] : δ ≤ 1 / 2)]
  have hshift_hi : (x * Real.exp δ) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤
      ((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) * Real.sqrt x := by
    have hprod : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ + 2 * δ ^ 2 := by
      have h1 : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
        mul_le_mul hexp_ub hsinh_le (by positivity) (by positivity)
      have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith only [hδ0, hδ_small]
      have hδ4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith only [hδ0, hδ_small, hδ3]
      nlinarith only [h1, hδ0, hδ_small, hδ3, hδ4]
    have hdx : (δ + 2 * δ ^ 2) * x = ((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) * Real.sqrt x := by
      dsimp [δ]; have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp [hsx_pos.ne']; nlinarith only [hsq]
    have hxm : x * (Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2) ≤ x * (1 + δ + 2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hprod hx0.le
    rw [mul_assoc]; linarith only [hxm, hdx]
  have hshift_lo : x - (x * Real.exp (-δ)) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤
      ((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) * Real.sqrt x := by
    have h1 : x * Real.exp (-δ) ≤ (x * Real.exp (-δ)) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsinh_ge1
    have h2 : x - x * Real.exp (-δ) ≤ δ * x := by
      have h3 := one_sub_exp_neg_le_of_nonneg (u := δ)
      nlinarith only [h3, hx0]
    have hdx : δ * x = (c : ℝ) * Real.sqrt x := by
      dsimp [δ]; have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp [hsx_pos.ne']; nlinarith only [hsq]
    have hpos2 : 0 ≤ (2 * (c : ℝ) ^ 2 / Real.sqrt x) * Real.sqrt x := by positivity
    linarith only [h1, h2, hdx, hpos2]
  have habs_ph : |ph * psiAP x d a - x| ≤
      (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c + S_np) * Real.sqrt x := by
    have hhi_psi : ph * psiAP x d a - x ≤
        (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c + S_np) * Real.sqrt x := by
      have h1 : ph * psiAP x d a ≤ ph * _ := mul_le_mul_of_nonneg_left hsand_hi hph_pos.le
      have h2 := (abs_le.mp horth_hi).2
      have heu_nn : 0 ≤ (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * (x * Real.exp δ)) := by
        have he1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
        have hxe : 1 ≤ x * Real.exp δ := by nlinarith only [hx, he1]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only [hxe, he1]))
      dsimp only [U] at hpr_err_hi
      linarith only [h1, h2, hpr_hi, hpr_err_hi, hshift_hi, heu_nn]
    have hlo_psi : x - ph * psiAP x d a ≤
        (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c + S_np) * Real.sqrt x := by
      have h1 : ph * _ ≤ ph * psiAP x d a := mul_le_mul_of_nonneg_left hsand_lo hph_pos.le
      have h2 := (abs_le.mp horth_lo).1
      dsimp only [U] at hpr_err_lo
      linarith only [h1, h2, hpr_lo, hpr_err_lo, hshift_lo]
    rw [abs_le]; constructor <;> linarith only [hhi_psi, hlo_psi]
  have hdiv : |psiAP x d a - x / ph| / Real.sqrt x = |ph * psiAP x d a - x| / (ph * Real.sqrt x) := by
    have heq : psiAP x d a - x / ph = (ph * psiAP x d a - x) / ph := by field_simp [hph_pos.ne']
    rw [heq, abs_div, abs_of_pos hph_pos, div_div]
  rw [hdiv]
  have hrhs_eq :
      ((((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c + S_np) * Real.sqrt x) / (ph * Real.sqrt x) =
      (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c + S_np) / ph := by
    field_simp [hph_pos.ne', hsx_pos.ne']
  rw [← hrhs_eq]
  exact div_le_div_of_nonneg_right habs_ph (by positivity)

theorem box_of_sum (hGRH : GRHHyp) {d a c A B φ : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd10 : d ≤ 10) (hd : d = 8 ∨ d = 10) (ha : Nat.Coprime a d) (hc2 : 2 ≤ c)
    (hc32 : c ≤ 32)
    (hA : 300000000000 ≤ A) (hAB : A ≤ B) (hφ : d.totient = φ)
    {S_box : ℝ}
    (hsum_le : ∀ x : ℝ, (A : ℝ) ≤ x → x ≤ (B : ℝ) →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        chiTerm x c χ.conductor (charSafeHeight χ)) ≤ S_box)
    (hnum :
      (((c : ℝ) + 2 * (c : ℝ) ^ 2 / (Nat.sqrt A : ℝ)) + zetaTermBox A B c + S_box) / (φ : ℝ) ≤
      (Nat.sqrt A : ℝ) / (840 * ((logHi B : ℝ) / 1000000))) :
    ∀ x3 : ℕ, A ≤ x3 → x3 ≤ B →
      |∑ x11 ∈ Finset.range (x3 + 1) with x11 % d = a % d,
        ArithmeticFunction.vonMangoldt x11 - (x3 : ℝ) / (d.totient : ℝ)| ≤
      (x3 : ℝ) / (840 * Real.log (x3 : ℝ)) := by
  intro x3 hxA hxB
  rw [← psiAP_nat_eq_range]
  set x : ℝ := (x3 : ℝ)
  have hxA_R : (A : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxA
  have hxB_R : x ≤ (B : ℝ) := by dsimp [x]; exact_mod_cast hxB
  have hx3e11 : (300000000000 : ℝ) ≤ x := (by exact_mod_cast hA : (300000000000 : ℝ) ≤ (A : ℝ)).trans hxA_R
  have hx0 : 0 < x := by linarith only [hx3e11]
  have hsA_ge : (547722 : ℝ) ≤ (Nat.sqrt A : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr (by omega)
  have hsA_pos : (0 : ℝ) < (Nat.sqrt A : ℝ) := by linarith only [hsA_ge]
  have hsx_ge_sA : (Nat.sqrt A : ℝ) ≤ Real.sqrt x := (isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hxA_R)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le hsA_pos hsx_ge_sA
  have hlogx_hi : Real.log x ≤ (logHi B : ℝ) / 1000000 :=
    (Real.log_le_log hx0 hxB_R).trans (logLo_le_log_le_logHi (by omega : 1 ≤ B)).2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx3e11])
  suffices hdiv : |psiAP x d a - x / (d.totient : ℝ)| / Real.sqrt x ≤ Real.sqrt x / (840 * Real.log x) by
    have hmul := mul_le_mul_of_nonneg_right hdiv hsx_pos.le
    rw [div_mul_cancel₀ _ hsx_pos.ne'] at hmul
    refine hmul.trans_eq ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    field_simp [hlogx_pos.ne']; nlinarith only [hsq]
  have hcore := psi_err hGRH hd3 hd10 hd ha hc2 hc32 hx3e11
  dsimp only at hcore
  have hph_pos : (0 : ℝ) < (d.totient : ℝ) := by
    have := totient_ge_two_of_three_le hd3; exact_mod_cast (by omega : 0 < d.totient)
  have hsh : (c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x ≤ (c : ℝ) + 2 * (c : ℝ) ^ 2 / (Nat.sqrt A : ℝ) := by
    have h1 : 2 * (c : ℝ) ^ 2 / Real.sqrt x ≤ 2 * (c : ℝ) ^ 2 / (Nat.sqrt A : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsA_pos hsx_ge_sA
    linarith only [h1]
  have hz := zetaTerm_le_box hA hxA_R hxB_R hc2 hc32
  have hs := hsum_le x hxA_R hxB_R
  have hnum' : (((c : ℝ) + 2 * (c : ℝ) ^ 2 / (Nat.sqrt A : ℝ)) + zetaTermBox A B c + S_box) / (d.totient : ℝ) ≤
      (Nat.sqrt A : ℝ) / (840 * ((logHi B : ℝ) / 1000000)) := by simpa [hφ] using hnum
  have hcomb : (((c : ℝ) + 2 * (c : ℝ) ^ 2 / Real.sqrt x) + zetaTerm x c +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          chiTerm x c χ.conductor (charSafeHeight χ)) / (d.totient : ℝ) ≤
      (((c : ℝ) + 2 * (c : ℝ) ^ 2 / (Nat.sqrt A : ℝ)) + zetaTermBox A B c + S_box) / (d.totient : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hsh, hz, hs]) hph_pos.le
  have htgt : (Nat.sqrt A : ℝ) / (840 * ((logHi B : ℝ) / 1000000)) ≤ Real.sqrt x / (840 * Real.log x) :=
    div_le_div₀ (Real.sqrt_nonneg x) hsx_ge_sA (by positivity) (by linarith only [hlogx_hi])
  linarith only [hcore, hcomb, hnum', htgt]

theorem csh4 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (h4 : χ.conductor = 4) :
    charSafeHeight χ = 5.8 :=
  @ModEightLowFinal.psh4 χ.conductor ⟨χ.conductor_ne_zero⟩ h4 χ.primitiveCharacter

theorem csh8 (χ : DirichletCharacter ℂ 8) (h8 : χ.conductor = 8) :
    charSafeHeight χ = if χ 3 = -1 then 4.7 else 3.4 := by
  unfold charSafeHeight
  rw [@ModEightLowFinal.psh8 χ.conductor ⟨χ.conductor_ne_zero⟩ h8 χ.primitiveCharacter,
    χ.primitiveCharacter_apply_of_isCoprime (a := 3) (by norm_num [Int.isCoprime_iff_gcd_eq_one])]
  simp

theorem sum8 (f : ℕ → ℝ → ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 8)).erase 1, f χ.conductor (charSafeHeight χ) =
      f 4 5.8 + f 8 4.7 + f 8 3.4 := by
  set s := (Finset.univ : Finset (DirichletCharacter ℂ 8)).erase 1 with hs_def
  have hcard : s.card = 3 := by
    rw [hs_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have hm : (1 : ℂ) ≠ -1 := by norm_num
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ 8 => (χ 3, χ 5)) s := fun χ _ χ' _ h =>
    ModEightLowFinal.eq_of_35 χ χ' (congrArg Prod.fst h) (congrArg Prod.snd h)
  set G : ℂ × ℂ → ℝ := fun p => if p.2 = 1 then f 4 5.8 else if p.1 = -1 then f 8 4.7 else f 8 3.4
  have hval : ∀ χ ∈ s, f χ.conductor (charSafeHeight χ) = G (χ 3, χ 5) := by
    intro χ hχ
    rcases ModEightLowFinal.cases8 χ (Finset.mem_erase.mp hχ).1 with
      ⟨h3, h5, hc⟩ | ⟨h3, h5, hc⟩ | ⟨h3, h5, hc⟩
    · simp [G, h3, h5, hc, csh4 χ hc]
    · simp [G, h3, h5, hc, csh8 χ hc, hm.symm]
    · simp [G, h3, h5, hc, csh8 χ hc, hm, hm.symm]
  have himg : s.image (fun χ : DirichletCharacter ℂ 8 => (χ 3, χ 5)) =
      {((-1 : ℂ), (1 : ℂ)), (-1, -1), (1, -1)} := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
      rcases ModEightLowFinal.cases8 χ (Finset.mem_erase.mp hχ).1 with
        ⟨h3, h5, -⟩ | ⟨h3, h5, -⟩ | ⟨h3, h5, -⟩ <;> simp [h3, h5]
    · rw [Finset.card_image_of_injOn hinj, hcard]; exact Finset.card_le_three
  calc ∑ χ ∈ s, f χ.conductor (charSafeHeight χ) = ∑ χ ∈ s, G (χ 3, χ 5) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ s.image (fun χ : DirichletCharacter ℂ 8 => (χ 3, χ 5)), G p := (Finset.sum_image hinj).symm
    _ = f 4 5.8 + f 8 4.7 + f 8 3.4 := by
      rw [himg, Finset.sum_insert (by simp [hm, hm.symm]), Finset.sum_insert (by simp [hm.symm]),
        Finset.sum_singleton]
      simp [G, hm, hm.symm, add_assoc]

theorem sum_le_box8 {A B c : ℕ} (hA : 300000000000 ≤ A) (hc2 : 2 ≤ c) (hc32 : c ≤ 32)
    {x : ℝ} (hAx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 8)).erase 1, chiTerm x c χ.conductor (charSafeHeight χ)) ≤
      chiTermBox A B c 4 58 + chiTermBox A B c 8 47 + chiTermBox A B c 8 34 := by
  have h4 := chiTerm_le_box hA hAx hxB hc2 hc32 (q := 4) (pT := 58) (by omega) (by omega) (by omega)
    (by omega) (by decide)
  have h8 := chiTerm_le_box hA hAx hxB hc2 hc32 (q := 8) (pT := 47) (by omega) (by omega) (by omega)
    (by omega) (by decide)
  have h8' := chiTerm_le_box hA hAx hxB hc2 hc32 (q := 8) (pT := 34) (by omega) (by omega) (by omega)
    (by omega) (by decide)
  rw [show ((58 : ℕ) : ℝ) / 10 = 5.8 by norm_num] at h4
  rw [show ((47 : ℕ) : ℝ) / 10 = 4.7 by norm_num] at h8
  rw [show ((34 : ℕ) : ℝ) / 10 = 3.4 by norm_num] at h8'
  rw [sum8 (fun q T => chiTerm x c q T)]
  linarith only [h4, h8, h8']

theorem num_b1 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 328800000000 : ℝ)) + zetaTermBox 328800000000 328900000000 15 +
      (chiTermBox 328800000000 328900000000 15 4 58 + chiTermBox 328800000000 328900000000 15 8 47 + chiTermBox 328800000000 328900000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 328800000000 : ℝ) / (840 * ((logHi 328900000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b2 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 328900000000 : ℝ)) + zetaTermBox 328900000000 329300000000 15 +
      (chiTermBox 328900000000 329300000000 15 4 58 + chiTermBox 328900000000 329300000000 15 8 47 + chiTermBox 328900000000 329300000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 328900000000 : ℝ) / (840 * ((logHi 329300000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b3 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 329300000000 : ℝ)) + zetaTermBox 329300000000 331100000000 15 +
      (chiTermBox 329300000000 331100000000 15 4 58 + chiTermBox 329300000000 331100000000 15 8 47 + chiTermBox 329300000000 331100000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 329300000000 : ℝ) / (840 * ((logHi 331100000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b4 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 331100000000 : ℝ)) + zetaTermBox 331100000000 339100000000 15 +
      (chiTermBox 331100000000 339100000000 15 4 58 + chiTermBox 331100000000 339100000000 15 8 47 + chiTermBox 331100000000 339100000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 331100000000 : ℝ) / (840 * ((logHi 339100000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b5 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 339100000000 : ℝ)) + zetaTermBox 339100000000 376500000000 15 +
      (chiTermBox 339100000000 376500000000 15 4 58 + chiTermBox 339100000000 376500000000 15 8 47 + chiTermBox 339100000000 376500000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 339100000000 : ℝ) / (840 * ((logHi 376500000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b6 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 376500000000 : ℝ)) + zetaTermBox 376500000000 598200000000 15 +
      (chiTermBox 376500000000 598200000000 15 4 58 + chiTermBox 376500000000 598200000000 15 8 47 + chiTermBox 376500000000 598200000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 376500000000 : ℝ) / (840 * ((logHi 598200000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem num_b7 :
    (((15 : ℝ) + 2 * (15 : ℝ) ^ 2 / (Nat.sqrt 598200000000 : ℝ)) + zetaTermBox 598200000000 1000000000000 15 +
      (chiTermBox 598200000000 1000000000000 15 4 58 + chiTermBox 598200000000 1000000000000 15 8 47 + chiTermBox 598200000000 1000000000000 15 8 34)) / (4 : ℝ) ≤
    (Nat.sqrt 598200000000 : ℝ) / (840 * ((logHi 1000000000000 : ℝ) / 1000000)) := by
  norm_num [zetaTermBox, chiTermBox, logLo, logHi, Nat.sqrt]

theorem route_tail (hGRH : GRHHyp) :
    ∀ a n : ℕ, a.Coprime 8 → 328800000000 ≤ n → n ≤ 1000000000000 →
      |∑ k ∈ Finset.range (n + 1) with k % 8 = a % 8,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((8 : ℕ).totient : ℝ)| ≤
      (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro a n hcop hlo hhi
  have hφ : (8 : ℕ).totient = 4 := by decide
  have hb := fun {A B : ℕ} (hA : 300000000000 ≤ A) (hAB : A ≤ B) (hnum : _) =>
    box_of_sum hGRH (d := 8) (a := a) (c := 15) (A := A) (B := B) (by norm_num) (by norm_num)
      (Or.inl rfl) hcop (by norm_num) (by norm_num) hA hAB hφ
      (fun x h1 h2 => sum_le_box8 hA (by norm_num) (by norm_num) h1 h2) hnum
  rcases le_or_gt n 328900000000 with h1 | h1
  · exact hb (by norm_num) (by norm_num) num_b1 n hlo h1
  rcases le_or_gt n 329300000000 with h2 | h2
  · exact hb (by norm_num) (by norm_num) num_b2 n h1.le h2
  rcases le_or_gt n 331100000000 with h3 | h3
  · exact hb (by norm_num) (by norm_num) num_b3 n h2.le h3
  rcases le_or_gt n 339100000000 with h4 | h4
  · exact hb (by norm_num) (by norm_num) num_b4 n h3.le h4
  rcases le_or_gt n 376500000000 with h5 | h5
  · exact hb (by norm_num) (by norm_num) num_b5 n h4.le h5
  rcases le_or_gt n 598200000000 with h6 | h6
  · exact hb (by norm_num) (by norm_num) num_b6 n h5.le h6
  exact hb (by norm_num) (by norm_num) num_b7 n h6.le hhi

theorem frozen_on_tail :
    ∀ a n : ℕ, a.Coprime 8 → 328800000000 ≤ n →
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 8 = a % 8),
          ArithmeticFunction.vonMangoldt k) - (n : ℝ) / 4| ≤
        (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro a n ha hx
  have htot : ((Nat.totient 8 : ℕ) : ℝ) = 4 := by rw [show Nat.totient 8 = 4 by decide]; norm_num
  by_cases hbig : n ≤ 1000000000000
  · have h := route_tail LFunction_ne_zero_of_half_lt_re a n ha hx hbig
    simpa only [htot] using h
  · have hcop : (a % 8).Coprime 8 := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec 8 a, Nat.gcd_comm]
      exact ha
    have h := Conjectures.Cuts.Task0d2e6d8fd3e18d583d02444d 8 (a % 8) n (by norm_num) (by norm_num)
      (Nat.mod_lt a (by norm_num)) hcop (by omega) (by simpa using hbig)
    simpa only [Nat.mod_mod, htot] using h

end ModEightAnalyticTail

namespace ModTenAnalyticTail

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux SharpZeroTailCore
open SmoothZetaIBP Route1PlusAssembly CharClassMod10
open ModFiveAnalyticTail (chiTerm_le_box)

theorem units10 (u : (ZMod 10)ˣ) :
    (u : ZMod 10) = 1 ∨ (u : ZMod 10) = 7 ∨ (u : ZMod 10) = 7 ^ 2 ∨ (u : ZMod 10) = 7 ^ 3 := by
  have key : ∀ z w : ZMod 10, z * w = 1 → z = 1 ∨ z = 7 ∨ z = 7 ^ 2 ∨ z = 7 ^ 3 := by decide
  exact key _ _ u.mul_inv

theorem eq_of_7 (χ χ' : DirichletCharacter ℂ 10) (h : χ 7 = χ' 7) : χ = χ' := by
  refine MulChar.ext fun u => ?_
  rcases units10 u with h' | h' | h' | h' <;> rw [h']
  · rw [map_one, map_one]
  · exact h
  · rw [map_pow, map_pow, h]
  · rw [map_pow, map_pow, h]

theorem cases10 (χ : DirichletCharacter ℂ 10) (hχ : χ ≠ 1) :
    (χ 7 = -1 ∨ χ 7 = Complex.I ∨ χ 7 = -Complex.I) ∧ χ.conductor = 5 := by
  refine ⟨?_, ?_⟩
  · have h4 : χ 7 ^ 4 = 1 := by rw [← map_pow, show (7 : ZMod 10) ^ 4 = 1 by decide, map_one]
    have h1 : χ 7 ≠ 1 := fun h => hχ (eq_of_7 χ 1
      (by rw [h, MulChar.one_apply (IsUnit.of_mul_eq_one (3 : ZMod 10) (by decide))]))
    generalize χ 7 = ω at h4 h1 ⊢
    have hfac : (ω - 1) * ((ω + 1) * ((ω - Complex.I) * (ω + Complex.I))) = 0 := by
      linear_combination h4 - (ω ^ 2 - 1) * Complex.I_sq
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    rcases mul_eq_zero.1 h with h | h
    · left; linear_combination h
    rcases mul_eq_zero.1 h with h | h
    · right; left; linear_combination h
    · right; right; linear_combination h
  · have hdvd := χ.conductor_dvd_level
    rcases ModEightLowFinal.cond_mem (Or.inr rfl) χ hχ with h | h | h
    · rw [h] at hdvd; norm_num at hdvd
    · exact h
    · rw [h] at hdvd; norm_num at hdvd

theorem csh10 (χ : DirichletCharacter ℂ 10) (h5 : χ.conductor = 5) :
    charSafeHeight χ = if χ 7 = -1 then 6.4 else 3.9 := by
  unfold charSafeHeight
  rw [@ModEightLowFinal.psh5 χ.conductor ⟨χ.conductor_ne_zero⟩ h5 χ.primitiveCharacter,
    χ.primitiveCharacter_apply_of_isCoprime (a := 7) (by norm_num [Int.isCoprime_iff_gcd_eq_one])]
  simp

theorem sum10 (f : ℕ → ℝ → ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 10)).erase 1, f χ.conductor (charSafeHeight χ) =
      f 5 6.4 + 2 * f 5 3.9 := by
  set s := (Finset.univ : Finset (DirichletCharacter ℂ 10)).erase 1 with hs_def
  have hcard : s.card = 3 := by
    rw [hs_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have hI := ModFiveLowFinal.I_ne_neg_one
  have hJ := ModFiveLowFinal.negI_ne_neg_one
  have hIJ : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ 10 => χ 7) s := fun χ _ χ' _ h => eq_of_7 χ χ' h
  set G : ℂ → ℝ := fun z => if z = -1 then f 5 6.4 else f 5 3.9
  have hval : ∀ χ ∈ s, f χ.conductor (charSafeHeight χ) = G (χ 7) := by
    intro χ hχ
    have hc := (cases10 χ (Finset.mem_erase.mp hχ).1).2
    simp only [G, hc, csh10 χ hc]
    split_ifs <;> rfl
  have himg : s.image (fun χ : DirichletCharacter ℂ 10 => χ 7) = {-1, Complex.I, -Complex.I} := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
      rcases (cases10 χ (Finset.mem_erase.mp hχ).1).1 with h | h | h <;> simp [h]
    · rw [Finset.card_image_of_injOn hinj, hcard]; exact Finset.card_le_three
  calc ∑ χ ∈ s, f χ.conductor (charSafeHeight χ) = ∑ χ ∈ s, G (χ 7) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ s.image (fun χ : DirichletCharacter ℂ 10 => χ 7), G p := (Finset.sum_image hinj).symm
    _ = f 5 6.4 + 2 * f 5 3.9 := by
      rw [himg, Finset.sum_insert (by simp [hI.symm, hJ.symm]), Finset.sum_insert (by simp [hIJ]),
        Finset.sum_singleton]
      simp only [G, hI, hJ, ↓reduceIte]
      ring

theorem sum_le_box10 {A B c : ℕ} (hA : 300000000000 ≤ A) (hc2 : 2 ≤ c) (hc32 : c ≤ 32)
    {x : ℝ} (hAx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 10)).erase 1, chiTerm x c χ.conductor (charSafeHeight χ)) ≤
      chiTermBox A B c 5 64 + 2 * chiTermBox A B c 5 39 := by
  have h64 := chiTerm_le_box hA hAx hxB hc2 hc32 (q := 5) (pT := 64) (by omega) (by omega) (by omega)
    (by omega) (by decide)
  have h39 := chiTerm_le_box hA hAx hxB hc2 hc32 (q := 5) (pT := 39) (by omega) (by omega) (by omega)
    (by omega) (by decide)
  rw [show ((64 : ℕ) : ℝ) / 10 = 6.4 by norm_num] at h64
  rw [show ((39 : ℕ) : ℝ) / 10 = 3.9 by norm_num] at h39
  rw [sum10 (fun q T => chiTerm x c q T)]
  linarith only [h64, h39]

theorem route_tail (hGRH : GRHHyp) :
    ∀ a n : ℕ, a.Coprime 10 → 306700000000 ≤ n → n ≤ 1000000000000 →
      |∑ k ∈ Finset.range (n + 1) with k % 10 = a % 10,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((10 : ℕ).totient : ℝ)| ≤
      (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro a n hcop hlo hhi
  have hφ : (10 : ℕ).totient = 4 := by decide
  have hb := fun {A B c : ℕ} (hc2 : 2 ≤ c) (hc32 : c ≤ 32) (hA : 300000000000 ≤ A) (hAB : A ≤ B)
      (hnum : _) =>
    ModEightAnalyticTail.box_of_sum hGRH (d := 10) (a := a) (c := c) (A := A) (B := B) (by norm_num)
      (by norm_num) (Or.inr rfl) hcop hc2 hc32 hA hAB hφ
      (fun x h1 h2 => sum_le_box10 hA hc2 hc32 h1 h2) hnum
  rcases le_or_gt n 306900000000 with h1 | h1
  · exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b1 n hlo h1
  rcases le_or_gt n 307800000000 with h2 | h2
  · exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b2 n h1.le h2
  rcases le_or_gt n 311700000000 with h3 | h3
  · exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b3 n h2.le h3
  rcases le_or_gt n 329000000000 with h4 | h4
  · exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b4 n h3.le h4
  rcases le_or_gt n 415500000000 with h5 | h5
  · exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b5 n h4.le h5
  exact hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) ModFiveAnalyticTail.num_b6 n h5.le hhi

theorem frozen_on_tail :
    ∀ a n : ℕ, a.Coprime 10 → 306700000000 ≤ n →
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 10 = a % 10),
          ArithmeticFunction.vonMangoldt k) - (n : ℝ) / 4| ≤
        (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro a n ha hx
  have htot : ((Nat.totient 10 : ℕ) : ℝ) = 4 := by rw [show Nat.totient 10 = 4 by decide]; norm_num
  by_cases hbig : n ≤ 1000000000000
  · have h := route_tail LFunction_ne_zero_of_half_lt_re a n ha hx hbig
    simpa only [htot] using h
  · have hcop : (a % 10).Coprime 10 := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec 10 a, Nat.gcd_comm]
      exact ha
    have h := Conjectures.Cuts.Task0d2e6d8fd3e18d583d02444d 10 (a % 10) n (by norm_num) (by norm_num)
      (Nat.mod_lt a (by norm_num)) hcop (by omega) (by simpa using hbig)
    simpa only [Nat.mod_mod, htot] using h

end ModTenAnalyticTail

end

noncomputable section
namespace ModEightGridBridge
open Finset

def j (i : ℕ) := 11955180 + 16*i

def xAt (i : ℕ) :=
  let k := j i
  let r := k % 256
  let q := ModThreeAnchorCheckpoints.anchor (k/256) / 2^49
  (q*(2*524288^2+2*524288*r+r^2)/2^70)*1048577/1048576

theorem xAt_eq (i : ℕ) (h : i ≤ 121767) : xAt i = ModThreeMicroNodes.node (j i) := by
  dsimp only [xAt, ModThreeMicroNodes.node, ModThreeMicroBins.edge]
  rw [ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega)]

theorem domain (i : ℕ) (h : i ≤ 121767) : 7000000000 ≤ xAt i ∧ xAt i ≤ 700000000000 := by
  rw [xAt_eq i h, show j i = ModThreeAffineGrid.j (4*i) by unfold j ModThreeAffineGrid.j; omega]
  exact ModThreeAffineGrid.domain (4*i) (by omega)

def PP : ℤ := 2^56
def SD : ℤ := 420*4096*524288
def DD : ℤ := 86822723*2^112
def DEN : ℤ := DD*SD
def logHi (i : ℕ) : ℤ := ((512*(j i : ℤ)+257)*2^28)
def logBound (i : ℕ) : ℝ := (logHi i : ℝ)/(PP : ℝ)

theorem logHi_eq (i : ℕ) : logBound i = ((j i : ℝ)+1/2+1/512)/524288 := by
  simp only [logBound, logHi, PP, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat]
  ring

theorem logs (i : ℕ) (h : i ≤ 121767) :
    ((j i : ℝ)+1/2-1/512)/524288 ≤ Real.log (xAt i) ∧ Real.log (xAt i) ≤ logBound i := by
  rw [logHi_eq, xAt_eq i h]
  apply ModThreeMicroNodes.log_bounds _ (by unfold j; omega)
  simpa only [← xAt_eq i h] using (domain i h).1

def kFirst : PLift (xAt 0 = 7999918423) := ⟨by decide +kernel⟩
def kLast : PLift (xAt 121767 = 328805134905) := ⟨by decide +kernel⟩

theorem endpoints : xAt 0 ≤ 7999999999 ∧ 328800000000 ≤ xAt 121767 := by
  rw [kFirst.down, kLast.down]
  decide

theorem covered (x : ℕ) (lo : 8000000000 ≤ x) (hi : x ≤ 328800000000) :
    ∃ i < 121767, xAt i ≤ x ∧ x ≤ xAt (i+1) := by
  have ex : ∃ i, x ≤ xAt i := ⟨121767, hi.trans endpoints.2⟩
  let n := Nat.find ex
  have right : x ≤ xAt n := Nat.find_spec ex
  have cap : n ≤ 121767 := Nat.find_min' ex (hi.trans endpoints.2)
  have nz : n ≠ 0 := by
    intro e
    rw [e] at right
    have := endpoints.1
    omega
  refine ⟨n-1, by omega, le_of_lt (Nat.lt_of_not_ge (Nat.find_min ex (by omega : n-1<n))), ?_⟩
  rwa [show n-1+1=n by omega]

def psi (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 8 = a % 8, ArithmeticFunction.vonMangoldt n

theorem psi_mono (a : ℕ) : Monotone (psi a) := by
  intro y z yz
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem adjacent {a u x v : ℕ} {lo hi L : ℝ} (ux : u ≤ x) (xv : x ≤ v) (one : 1 < u)
    (logCap : Real.log v ≤ L) (low : lo ≤ psi a u) (high : psi a v ≤ hi)
    (left : (v:ℝ)/4-lo ≤ (u:ℝ)/(840*L)) (right : hi-(u:ℝ)/4 ≤ (u:ℝ)/(840*L)) :
    |psi a x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  have ux' : (u:ℝ) ≤ x := by exact_mod_cast ux
  have xv' : (x:ℝ) ≤ v := by exact_mod_cast xv
  have xp : (1:ℝ) < x := by exact_mod_cast one.trans_le ux
  have lp := Real.log_pos xp
  have xl := (Real.log_le_log (by linarith : (0:ℝ)<x) xv').trans logCap
  have bud : (u:ℝ)/(840*L) ≤ (x:ℝ)/(840*Real.log x) := by gcongr
  exact abs_le.mpr ⟨by linarith only [left.trans bud, low.trans (psi_mono a ux), xv'],
    by linarith only [right.trans bud, (psi_mono a xv).trans high, ux']⟩

theorem geometry (i : ℕ) (h : i < 121767) :
    xAt i ≤ xAt (i+1) ∧ (xAt (i+1):ℝ) ≤ (xAt i:ℝ)*(1+1/16000) ∧ logBound (i+1) ≤ 27 := by
  have lj := logs i (by omega)
  have rj := logs (i+1) h
  rw [logHi_eq] at lj rj
  have je : (j (i+1):ℝ) = (j i:ℝ)+16 := by unfold j; push_cast; ring
  rw [je] at rj
  have u0 : (0:ℝ) < xAt i := by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < xAt i from lt_of_lt_of_le (by decide) (domain i (by omega)).1))
  have v0 : (0:ℝ) < xAt (i+1) := by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < xAt (i+1) from lt_of_lt_of_le (by decide) (domain _ h).1))
  have d := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1+1/16000 by norm_num)
  norm_num at d
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (Real.log_le_log_iff u0 v0).mp (by linarith only [lj.2, rj.1])
  · apply (Real.log_le_log_iff v0 (mul_pos u0 (by norm_num))).mp
    rw [Real.log_mul u0.ne' (by norm_num)]
    norm_num
    linarith only [lj.1,rj.2,d]
  · rw [logHi_eq]
    have : (j (i+1):ℝ) ≤ 14034300 := by exact_mod_cast (show j (i+1) ≤ 14034300 by unfold j; omega)
    linarith

def TailInput : Prop := ∀ a n : ℕ, a.Coprime 8 → 328800000000 ≤ n →
  |psi a n - (n:ℝ)/4| ≤ (n:ℝ)/(840*Real.log n)

def residue (c : Fin 4) : ℕ := ![1,3,5,7] c

end ModEightGridBridge
end

noncomputable section
namespace ModEightGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments
def cap (bits : Nat) := (1 <<< bits)-1
def parts (q z : Nat) : Nat × Nat :=
  let r := z % (q*q)
  (r % q, r/q)
def smallMask := (cap (24*16) / (cap 48)) * (cap 24)
def localMom (z : Nat) : Nat × Nat :=
  let q := cap 48
  let e := parts q (z &&& smallMask)
  let o := parts q ((z >>> 24) &&& smallMask)
  (e.1+o.1, 2*(e.2+o.2)+o.1)
def headMom (n z : Nat) : Nat × Nat :=
  let q := cap 96
  let mask := cap (96*((n+3)/4)) / q * (cap 24)
  let v := z &&& cap (24*n)
  let get := fun (j : Nat) => parts q ((v >>> (24*j)) &&& mask)
  let a := get 0
  let b := get 1
  let c := get 2
  let d := get 3
  (a.1+b.1+c.1+d.1,4*(a.2+b.2+c.2+d.2)+b.1+2*c.1+3*d.1)

abbrev Seed := Nat × Nat
structure Term where
  seed : Seed
  low : Nat
  high : Nat
def ones (n : Nat) := cap (96*n) / cap 96
def leaf (k j z : Nat) (s : Seed) : Term :=
  let u := localMom z
  let b := localMom (z &&& cap (24*(16-k)))
  let n := s.1+u.1
  let w := s.2+j*u.1+u.2
  let nl := s.1+b.1
  let wl := s.2+j*b.1+b.2
  ⟨(n,w),(4096*wl-k*nl)*(420/k),4096*(w+k*n)*(420/k)⟩
def walk (k : Nat) : Nat → Nat → Nat → Seed → Term
  | 0,j,z,s => leaf k j z s
  | h+1,j,z,s =>
    let n := 2^h
    let u := walk k h j (z &&& cap (24*16*n)) s
    let v := walk k h (j+16*n) (z >>> (24*16*n)) u.seed
    ⟨v.seed,u.low+(v.low <<< (96*n)),u.high+(v.high <<< (96*n))⟩
def initial (k z : Nat) : Seed :=
  let n := 11955165-k*1893160
  let u := headMom n z
  (u.1,u.2+k*1893160*u.1)
def term (k b z : Nat) (s : Seed) : Term :=
  let j := 11955165+16384*b
  let f := k*1893160
  let pad := min 16384 (f-j)
  let v := (((z >>> (24*(j-f))) &&& cap (24*(16384-pad))) <<< (24*pad))
  walk k 10 j v s

theorem parts_word (b n : ℕ) (f : ℕ → ℕ) (c : total f n < b-1) (m : moment f n < b-1) :
    parts (b-1) (word b n f) = (total f n, moment f n) := by
  have h := ModThreeLogWordMoments.recover b n f c m
  exact Prod.ext ((Nat.mod_mul_left_mod ..).trans h.1) ((Nat.mod_mul_right_div_self ..).trans h.2)

def digit (z i : ℕ) := lane 24 i z

theorem spread (d n z r : ℕ) (hd : 0 < d) (hr : r < d) :
    (z >>> (24*r)) &&& (cap (24*d*n) / cap (24*d) * cap 24) =
    word (2^(24*d)) n (fun i => digit z (d*i+r)) := by
  let w := 24*d
  have hw : 0 < w := by dsimp [w]; omega
  have hw' : 24 ≤ w := by dsimp [w]; omega
  have mm : cap (24*d*n) / cap (24*d) * cap 24 =
      word (2^w) n (fun _ => 2^24-1) := by
    simpa only [w,ModThreeBitCompact.repeatWord,cap,Nat.one_shiftLeft] using
      ModThreeBitCompact.repeat_eq w n (2^24-1) hw
  have base : 2^24 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw'
  have mv : ∀ i<n, (2^24-1:ℕ) < 2^w := fun _ _ => lt_of_lt_of_le (by decide) base
  rw [mm]
  have lim := word_bound _ _ _ (Nat.two_pow_pos w) mv
  rw [← pow_mul] at lim
  apply eq_word_from_lanes hw (lt_of_le_of_lt Nat.and_le_right lim) _
    (fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos 24)).trans_le base)
  intro i hi
  rw [lane_shift_mask (by dsimp [w]; omega : 24+24*r ≤ w) (lane_word w n _ mv hi)]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases ht : t<24
  · have hs : 24*r+t<w := by dsimp [w]; omega
    simp [ht,hs,w,show 24*d*i+(24*r+t)=24*(d*i+r)+t by ring]
  · simp [ht]

theorem mass_cap (w n N : ℕ) (f : ℕ → ℕ) (hn : n ≤ N)
    (hf : ∀ i, f i ≤ 2^24) (hc : N*2^24 < 2^w-1) (hm : N*(N*2^24) < 2^w-1) :
    total f n < 2^w-1 ∧ moment f n < 2^w-1 := by
  have bound (g : ℕ → ℕ) (K : ℕ) (h : ∀ i<n, g i ≤ K) :
      (∑ i ∈ range n, g i) ≤ N*K := by
    exact (sum_le_sum (g:=fun _ => K) (fun i hi => h i (mem_range.mp hi))).trans
      (by simpa using Nat.mul_le_mul_right K hn)
  exact ⟨(bound f _ (fun i _ => hf i)).trans_lt hc,
    (bound _ _ (fun i hi => Nat.mul_le_mul (hi.le.trans hn) (hf i))).trans_lt hm⟩

theorem pick (d n z r N : ℕ) (hd : 0<d) (hr : r<d) (hn : n≤N)
    (hc : N*2^24 < 2^(24*d)-1) (hm : N*(N*2^24)<2^(24*d)-1) :
    parts (cap (24*d)) ((z >>> (24*r)) &&& (cap (24*d*n)/cap (24*d)*cap 24)) =
    (total (fun i => digit z (d*i+r)) n, moment (fun i => digit z (d*i+r)) n) := by
  rw [spread d n z r hd hr]
  have f := mass_cap (24*d) n N (fun i => digit z (d*i+r)) hn
    (fun _ => (Nat.mod_lt _ (Nat.two_pow_pos 24)).le) hc hm
  simpa only [cap,Nat.one_shiftLeft] using parts_word _ _ _ f.1 f.2

theorem sum_two (f : ℕ→ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.mul_succ, sum_range_succ, ih]; omega

def moments (z n : ℕ) := (total (digit z) n, moment (digit z) n)

theorem localMom_sound (z : ℕ) : localMom z = moments z 16 := by
  have f (r : ℕ) (hr : r<2) := pick 2 8 z r 8 (by decide) hr le_rfl (by decide) (by decide)
  have a := f 0 (by decide)
  have b := f 1 (by decide)
  simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero] at a
  change parts (cap 48) (z &&& smallMask) = _ at a
  change parts (cap 48) ((z >>> 24) &&& smallMask) = _ at b
  dsimp only [localMom]
  rw [a,b]
  apply Prod.ext
  · change _ = ∑ i ∈ range (2*8), digit z i
    rw [sum_two,Finset.sum_add_distrib]
    rfl
  · change _ = ∑ i ∈ range (2*8), i*digit z i
    rw [sum_two]
    simp only [moment,total,Finset.mul_sum,←Finset.sum_add_distrib,
      Nat.mul_add]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem headMom_sound (n z : ℕ) (hn : n≤2^24) : headMom n z = moments z n := by
  let v := z &&& cap (24*n)
  let m := (n+3)/4
  let f := fun r i => digit v (4*i+r)
  have a (r : ℕ) (hr : r<4) :
      parts (cap 96) ((v >>> (24*r)) &&& (cap (96*m)/cap 96*cap 24)) =
      (total (f r) m, moment (f r) m) := by
    exact pick 4 m v r (2^24) (by decide) hr (by dsimp [m]; omega) (by decide) (by decide)
  dsimp only [headMom]
  rw [a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide)]
  have cm := ModThreeIncoming.group_mass_eq z n
  have wm := ModThreeIncoming.group_weight_eq z 0 n
  apply Prod.ext
  · change _ = total (fun i => lane 24 i z) n
    rw [←cm]
    simp only [total,←Finset.sum_add_distrib]
    rfl
  · change _ = total (fun i => i*lane 24 i z) n
    simp only [Nat.zero_mul,Nat.zero_add] at wm
    rw [←wm]
    simp only [total,moment,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change 4*(i*f 0 i+i*f 1 i+i*f 2 i+i*f 3 i)+f 1 i+2*f 2 i+3*f 3 i =
      4*(i*(f 0 i+f 1 i+f 2 i+f 3 i))+(f 1 i+2*f 2 i+3*f 3 i)
    ring

end ModEightGridMoments
end

noncomputable section
namespace ModEightGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments

def seed (F : ℕ → ℕ) (j : ℕ) : Seed := (total F j,moment F j)
def represents (F : ℕ → ℕ) (j n z : ℕ) : Prop := ∀ i<n, digit z i=F (j+i)

def upperScore (F : ℕ → ℕ) (k n : ℕ) :=
  4096*(moment F n+k*total F n)*(420/k)

def lowerScore (F : ℕ → ℕ) (k n : ℕ) :=
  (4096*moment F (n-k)-k*total F (n-k))*(420/k)

theorem extMom {f g : ℕ→ℕ} {n : ℕ} (eq : ∀ i<n, f i=g i) :
    total f n=total g n ∧ moment f n=moment g n := by
  exact ⟨sum_congr rfl (fun i h => eq i (mem_range.mp h)),
    sum_congr rfl (fun i h => congrArg (i*·) (eq i (mem_range.mp h)))⟩

theorem advance (F : ℕ → ℕ) (j n z : ℕ) (rep : represents F j n z) :
    total F j+(moments z n).1=total F (j+n) ∧
    moment F j+j*(moments z n).1+(moments z n).2=moment F (j+n) := by
  have eq := extMom rep
  dsimp only [moments]
  rw [eq.1,eq.2]
  constructor
  · exact (ModThreePrefixTree.total_split F j n).symm
  · simp only [moment, total, sum_range_add, Finset.mul_sum, add_assoc, ←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem truncated_digit (z n i : ℕ) :
    digit (z &&& cap (24*n)) i = if i<n then digit z i else 0 :=
  ModThreeIncoming.low_lane z n i

theorem drop_digit (z n i : ℕ) : digit (z >>> (24*n)) i = digit z (n+i) := by
  simp only [digit,lane,Nat.shiftRight_add, Nat.mul_add]

theorem trunc_moments (z n : ℕ) (h : n ≤ 16) :
    localMom (z &&& cap (24*n))=moments z n := by
  rw [localMom_sound]
  apply Prod.ext
  · change (∑ i ∈ range 16, digit (z &&& cap (24*n)) i)=_
    simp only [truncated_digit]
    exact ModThreeIncoming.padding _ _ _ h
  · change (∑ i ∈ range 16, i*digit (z &&& cap (24*n)) i)=_
    simp only [truncated_digit,mul_ite,mul_zero]
    exact ModThreeIncoming.padding _ _ _ h

theorem leaf_sound (F : ℕ → ℕ) (k j z : ℕ) (hk : k≤16) (rep : represents F j 16 z) :
    leaf k j z (seed F j) =
      ⟨seed F (j+16),lowerScore F k (j+16),upperScore F k (j+16)⟩ := by
  have clean := advance F j 16 z rep
  have tr := advance F j (16-k) z (fun i hi => rep i (by omega))
  dsimp only [leaf,seed,lowerScore,upperScore]
  rw [trunc_moments z (16-k) (by omega),localMom_sound,clean.1,clean.2,tr.1,tr.2]
  rw [show j+16-k=j+(16-k) by omega]

theorem pack_halves (f : ℕ → ℕ) (j n : ℕ) :
    word (2^96) n (fun i => f (j+16*(i+1))) +
      (word (2^96) n (fun i => f (j+16*n+16*(i+1))) <<< (96*n)) =
    word (2^96) (n+n) (fun i => f (j+16*(i+1))) := by
  rw [ModThreePackedRank.split,Nat.shiftLeft_eq,pow_mul,mul_comm (word _ _ _)]
  congr 2
  congr 1
  funext i
  rw [show j+16*n+16*(i+1)=j+16*(n+i+1) by omega]

theorem walk_sound (F : ℕ → ℕ) (k h j z : ℕ) (hk : k≤16)
    (rep : represents F j (16*2^h) z) :
    walk k h j z (seed F j) =
      ⟨seed F (j+16*2^h),word (2^96) (2^h) (fun i => lowerScore F k (j+16*(i+1))),
       word (2^96) (2^h) (fun i => upperScore F k (j+16*(i+1)))⟩ := by
  induction h generalizing j z with
  | zero =>
    simpa [walk,word] using leaf_sound F k j z hk rep
  | succ h ih =>
    let n := 2^h
    have rr : ∀ i<16*(n+n), digit z i=F (j+i) := by
      simpa only [represents,n,pow_succ,Nat.mul_two] using rep
    have low : represents F j (16*n) (z &&& cap (24*16*n)) := by
      intro i hi
      simp only [Nat.mul_assoc,truncated_digit,hi,ite_true]
      exact rr i (by omega)
    have high : represents F (j+16*n) (16*n) (z >>> (24*16*n)) := by
      intro i hi
      rw [Nat.mul_assoc,drop_digit,rr _ (by omega),Nat.add_assoc]
    dsimp only [walk]
    rw [ih j _ low,ih (j+16*n) _ high]
    dsimp only
    rw [pack_halves,pack_halves,show 2^(h+1)=2^h+2^h by omega]
    rw [show j+16*2^h+16*2^h=j+16*(2^h+2^h) by omega]

end ModEightGridMoments
end

noncomputable section
namespace ModEightGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments

def coeff (k z j : ℕ) : ℕ := if k*1893160 ≤ j then digit z (j-k*1893160) else 0

theorem shift_digit (z n i : ℕ) :
    digit (z <<< (24*n)) i = if i<n then 0 else digit z (i-n) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : i<n
  · simp only [h,ite_true,digit,lane,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases ht : t<24 <;> simp [show t<24 → ¬24*i+t≥24*n by omega, *]
  · simp only [h,ite_false,digit,lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft]
    have eq : 24*i+t-24*n=24*(i-n)+t := by omega
    have ge : 24*i+t≥24*n := by omega
    simp [eq,ge]

def alignedWord (j f z : ℕ) :=
  let pad := min 16384 (f-j)
  (((z >>> (24*(j-f))) &&& cap (24*(16384-pad))) <<< (24*pad))

theorem alignedWord_rep (j k z : ℕ) :
    represents (coeff k z) j 16384 (alignedWord j (k*1893160) z) := by
  intro i hi
  dsimp only [alignedWord]
  rw [shift_digit]
  unfold coeff
  split_ifs with h h' h'
  · omega
  · rfl
  · rw [truncated_digit,ite_eq_left_iff.mpr (fun h => by omega),drop_digit]
    congr 1
    omega
  · omega

theorem seed_shift (k z j : ℕ) :
    seed (coeff k z) j =
      let m := moments z (j-k*1893160)
      (m.1,m.2+k*1893160*m.1) := by
  let f := k*1893160
  by_cases h : f ≤ j
  · have split := ModThreePrefixTree.total_split (coeff k z) f (j-f)
    have e : f+(j-f)=j := by omega
    rw [e] at split
    have zeroC : total (coeff k z) f=0 := sum_eq_zero fun i hi =>
      by
        have hlt := mem_range.mp hi
        simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    have zeroM : moment (coeff k z) f=0 := sum_eq_zero fun i hi => by
      have hlt := mem_range.mp hi
      simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    have st (i : ℕ) : coeff k z (f+i)=digit z i := by simp [coeff,f]
    have ms := sum_range_add (f:=fun i => i*coeff k z i) f (j-f)
    rw [e] at ms
    apply Prod.ext
    · change total (coeff k z) j=total (digit z) (j-f)
      simpa only [zeroC,zero_add,st] using split
    · change moment (coeff k z) j = moment (digit z) (j-f)+f*total (digit z) (j-f)
      change moment (coeff k z) j = moment (coeff k z) f+_ at ms
      rw [ms,zeroM,zero_add]
      simp only [st,moment,total,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
  · have e : j-f=0 := by omega
    have zc (i : ℕ) (hi : i<j) : coeff k z i=0 :=
      by simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    change (total (coeff k z) j,moment (coeff k z) j) =
      (total (digit z) (j-f),moment (digit z) (j-f)+f*total (digit z) (j-f))
    rw [e]
    simp [total,moment,mem_range]
    exact ⟨zc,fun i hi => Or.inr (zc i hi)⟩

theorem initial_sound (k z : ℕ) : initial k z=seed (coeff k z) 11955165 := by
  rw [seed_shift]
  dsimp only [initial]
  rw [headMom_sound _ _ (by omega)]

theorem term_sound (k b z : ℕ) (hk : k≤16) :
    let j := 11955165+16384*b
    term k b z (seed (coeff k z) j) =
      ⟨seed (coeff k z) (j+16384),
       word (2^96) 1024 (fun i => lowerScore (coeff k z) k (j+16*(i+1))),
       word (2^96) 1024 (fun i => upperScore (coeff k z) k (j+16*(i+1)))⟩ := by
  intro j
  exact walk_sound _ k 10 j _ hk (alignedWord_rep j k z)

end ModEightGridMoments
end

noncomputable section
namespace ModEightGridPilotScore
open ModEightGridMoments ModThreePackedRank Finset
structure S where
  n : Nat
  w : Nat
  low : Nat
  high : Nat
def leaf (k start z : Nat) (s : S) :=
  let u := localMom z
  let b := localMom (z &&& cap (24*(16-k)))
  let n := s.n+u.1
  let w := s.w+start*u.1+u.2
  let nl := s.n+b.1
  let wl := s.w+start*b.1+b.2
  S.mk n w (s.low+(4096*wl-k*nl)*(420/k)) (s.high+4096*(w+k*n)*(420/k))
def walk (k : Nat) : Nat → Nat → Nat → S → S
  | 0,start,z,u => leaf k start z u
  | h+1,start,z,u =>
    let dn := 16*2^h
    walk k h (start+dn) (z >>> (24*dn)) (walk k h start (z &&& cap (24*dn)) u)
def score (k i0 z : Nat) : Nat × Nat :=
  let j := 11955180+16*i0-15
  let n := j-k*1893160
  let h := headMom n z
  let window := (z >>> (24*n)) &&& cap (24*16384)
  let r := walk k 10 j window ⟨h.1,h.2+k*1893160*h.1,0,0⟩
  (r.low,r.high)

theorem walk_sound (F : ℕ → ℕ) (k h j z L H : ℕ) (hk : k ≤ 16)
    (rep : represents F j (16*2^h) z) :
    walk k h j z ⟨(seed F j).1,(seed F j).2,L,H⟩ =
    ⟨(seed F (j+16*2^h)).1,(seed F (j+16*2^h)).2,
     L+∑ i ∈ range (2^h), lowerScore F k (j+16*(i+1)),
     H+∑ i ∈ range (2^h), upperScore F k (j+16*(i+1))⟩ := by
  induction h generalizing j z L H with
  | zero =>
    have a := ModEightGridMoments.leaf_sound F k j z hk rep
    have eq := congrArg (fun t : Term => S.mk t.seed.1 t.seed.2 (L+t.low) (H+t.high)) a
    simpa only [walk,leaf,ModEightGridMoments.leaf,pow_zero,Nat.mul_one,sum_range_one,Nat.zero_add] using eq
  | succ h ih =>
    let n := 2^h
    have cap : 2^(h+1)=n+n := by dsimp [n]; omega
    have rr : ∀ i<16*(n+n), digit z i=F (j+i) := by simpa only [represents,cap] using rep
    have low : represents F j (16*n) (z &&& ModEightGridMoments.cap (24*(16*n))) := by
      intro i hi
      simp only [truncated_digit,hi,ite_true]
      exact rr i (by omega)
    have high : represents F (j+16*n) (16*n) (z >>> (24*(16*n))) := by
      intro i hi
      rw [drop_digit,rr _ (by omega),Nat.add_assoc]
    dsimp only [walk]
    rw [ih j _ L H low,ih (j+16*n) _ _ _ high,cap]
    have split (g : ℕ→ℕ) :
        (∑ i ∈ range (n+n), g (j+16*(i+1))) =
        (∑ i ∈ range n, g (j+16*(i+1)))+∑ i ∈ range n, g (j+16*n+16*(i+1)) := by
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show j+16*(n+i+1)=j+16*n+16*(i+1) by omega]
    rw [split,split]
    simp only [n, Nat.add_assoc,Nat.mul_add]

theorem score_sound (k i0 z : ℕ) (hk : k≤16)
    (aligned : k*1893160 ≤ 11955180+16*i0-15) (bound : 11955180+16*i0-15-k*1893160 ≤ 2^24) :
    let j := 11955180+16*i0-15
    score k i0 z =
    (∑ i ∈ range 1024, lowerScore (coeff k z) k (j+16*(i+1)),
     ∑ i ∈ range 1024, upperScore (coeff k z) k (j+16*(i+1))) := by
  intro j
  let n := j-k*1893160
  let v := (z >>> (24*n)) &&& cap (24*16384)
  have rep : represents (coeff k z) j 16384 v := by
    intro i hi
    dsimp only [v]
    have ge : k*1893160 ≤ j+i := by dsimp [j]; omega
    simp only [truncated_digit,hi,ite_true,drop_digit,coeff,ge]
    congr 1
    dsimp [n,j]
    omega
  have sd : seed (coeff k z) j =
      ((headMom n z).1,(headMom n z).2+k*1893160*(headMom n z).1) := by
    rw [headMom_sound _ _ bound]
    exact ModEightGridMoments.seed_shift k z j
  have eq := walk_sound (coeff k z) k 10 j v 0 0 hk rep
  rw [sd] at eq
  dsimp only [score]
  simpa only [j,n,v,Nat.zero_add,show 2^10=1024 by decide] using congrArg (fun s : S => (s.low,s.high)) eq

end ModEightGridPilotScore
end

noncomputable section
namespace ModEightGridBridge
open Finset ModThreeLogShort ModThreeLogSplit
open ModThreeLogMass (shortMass largeMass)
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

abbrev Bounds := ℕ → Fin 4 → ℤ × ℤ
def prefixMass (f : ℕ → ℝ) (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 8 = a % 8, f n

def LongInput (w : Bounds) : Prop := ∀ i, i ≤ 121767 → ∀ c : Fin 4,
  let v := (DD:ℝ)*prefixMass (largeMass 16000000) (residue c) (xAt i)
  ((w i c).1:ℝ) ≤ v ∧ v ≤ ((w i c).2:ℝ)

def ShortInput (w : Bounds) : Prop := ∀ i, i ≤ 121767 → ∀ c : Fin 4,
  let v := (SD:ℝ)*prefixMass (shortMass 16000000) (residue c) (xAt i)
  ((w i c).1:ℝ) ≤ v ∧ v ≤ ((w i c).2:ℝ)

def kWheel : PLift (wheel.primeFactors.card=11) := ⟨by decide +kernel⟩

theorem mass_bounds (a x : ℕ) (h1 : 1 ≤ x) (hx : x ≤ 700000000000) :
    let s := prefixMass (shortMass 16000000) a x + prefixMass (largeMass 16000000) a x
    s ≤ psi a x ∧ psi a x ≤ s+11*Real.log x := by
  let F := (range (x+1)).filter (fun n => n % 8 = a % 8)
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel 16000000 (by decide)
  have identity (n : ℕ) (hn : n ∈ F) :
      shortMass 16000000 n + largeMass 16000000 n =
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
    have nx := mem_range.mp (mem_filter.mp hn).1
    have eq := hs n (by omega)
    rw [short_expansion _ (by decide) V hV n (by omega)] at eq
    exact eq.symm
  have split : psi a x = prefixMass (shortMass 16000000) a x+prefixMass (largeMass 16000000) a x+
      ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have eq : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := sum_filter _ _
    rw [eq]
    change _ = ((∑ n ∈ F, _) + ∑ n ∈ F, _) + ∑ n ∈ F, _
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [identity n hn]
    by_cases h : n.Coprime wheel <;> simp [h]
  have nn : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := fun _ hn =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have sup := sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have w := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [kWheel.down] at w
  push_cast at w
  dsimp only
  exact ⟨by linarith only [split,nn],by linarith only [split,sup,w]⟩

def combine (long short : Bounds) (i : ℕ) (c : Fin 4) : ℤ × ℤ :=
  ((long i c).1*SD+(short i c).1*DD,
   ((long i c).2+11*logHi i*86822723*PP)*SD+(short i c).2*DD)

theorem combined_bounds {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (i : ℕ) (h : i≤121767) (c : Fin 4) :
    ((combine l s i c).1:ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i) ∧
    (DEN:ℝ)*psi (residue c) (xAt i) ≤ ((combine l s i c).2:ℝ) := by
  have e := domain i h
  have z := mass_bounds (residue c) (xAt i) (by omega) e.2
  have a := hl i h c
  have b := hs i h c
  have g := (logs i h).2
  dsimp only at a b z
  simp only [combine, DEN, logBound, DD, SD, PP, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow] at a b g ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,z.1,z.2,g]

def compare (w : Bounds) (i : ℕ) (c : Fin 4) : Bool :=
  let u : ℤ := xAt i
  let v : ℤ := xAt (i+1)
  let gap := max (v*DEN-4*(w i c).1) (4*(w (i+1) c).2-u*DEN)
  decide (840*logHi (i+1)*gap ≤ 4*u*PP*DEN)

theorem compare_sound {w : Bounds} {i : ℕ} (c : Fin 4) (hi : i<121767)
    (left : ((w i c).1:ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i))
    (right : (DEN:ℝ)*psi (residue c) (xAt (i+1)) ≤ ((w (i+1) c).2:ℝ))
    (ok : compare w i c = true) {x : ℕ} (ux : xAt i ≤ x) (xv : x ≤ xAt (i+1)) :
    |psi (residue c) x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  let u := xAt i
  let v := xAt (i+1)
  let K := logHi (i+1)
  let A := (w i c).1
  let B := (w (i+1) c).2
  have eq : 840*K*max ((v:ℤ)*DEN-4*A) (4*B-(u:ℤ)*DEN) ≤ 4*(u:ℤ)*PP*DEN :=
    of_decide_eq_true ok
  have kp : 0 < K := by dsimp [K,logHi]; positivity
  have cap (g : ℤ) (hg : g ≤ max ((v:ℤ)*DEN-4*A) (4*B-(u:ℤ)*DEN)) :
      840*K*g ≤ 4*(u:ℤ)*PP*DEN := (mul_le_mul_of_nonneg_left hg (by positivity)).trans eq
  have a := cap _ (le_max_left ..)
  have b := cap _ (le_max_right ..)
  have lo : (840:ℝ)*K*((v:ℝ)*DEN-4*A) ≤ 4*(u:ℝ)*PP*DEN := by exact_mod_cast a
  have up : (840:ℝ)*K*(4*B-(u:ℝ)*DEN) ≤ 4*(u:ℝ)*PP*DEN := by exact_mod_cast b
  have hu := (domain i (by omega)).1
  have pos : (0:ℝ)<K := by exact_mod_cast kp
  have lg := (logs (i+1) hi).2
  apply adjacent ux xv (by omega) lg (lo:= (A:ℝ)/DEN) (hi:= (B:ℝ)/DEN)
  · apply (div_le_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using left
  · apply (le_div_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using right
  all_goals
    change _ ≤ (u:ℝ)/(840*((K:ℝ)/(PP:ℝ)))
    apply (le_div_iff₀ (by dsimp only [PP]; positivity)).2
    norm_num [DEN,PP,DD,SD] at lo up ⊢
    linarith only [lo,up]

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,i => f i
  | h+1,i => scan f h i && scan f h (i+2^h)

theorem scan_sound (f : ℕ → Bool) (h i n : ℕ) (ok : scan f h i = true)
    (lo : i≤n) (hi : n < i+2^h) : f n=true := by
  induction h generalizing i with
  | zero =>
    have eq : n=i := by simp only [pow_zero] at hi; omega
    subst n
    exact ok
  | succ h ih =>
    have both := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases b : n < i+2^h
    · exact ih _ both.1 lo b
    · exact ih _ both.2 (by omega) (by omega)

def tile (w : Bounds) (b : ℕ) (c : Fin 4) : Bool :=
  scan (fun i => if i<121767 then compare w i c else true) 10 (1024*b)

theorem tile_sound {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (ok : ∀ b < 119, ∀ c, tile (combine l s) b c = true)
    (c : Fin 4) {x : ℕ} (lo : 8000000000≤x) (hi : x≤328800000000) :
    |psi (residue c) x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  obtain ⟨i,h,ux,xv⟩ := covered x lo hi
  have yes := scan_sound _ 10 (1024*(i/1024)) i (ok (i/1024) (by omega) c) (by omega) (by change i < 1024*(i/1024)+1024; omega)
  change (if i<121767 then compare (combine l s) i c else true) = true at yes
  simp [h] at yes
  exact compare_sound c h (combined_bounds hl hs i (by omega) c).1
    (combined_bounds hl hs (i+1) h c).2 yes ux xv

end ModEightGridBridge
end

noncomputable section
namespace ModEightGridCursor
open ModEightGridBridge ModThreePackedRank
structure Cursor where
  lo : ℤ
  ok : Bool

def point (eval : ℕ → ℕ → ℕ → ℤ × ℤ) (i l h : ℕ) (s : Cursor) : Cursor :=
  if 121768 ≤ i then s else
    let e := eval i l h
    let x : ℤ := xAt i
    let y : ℤ := xAt (i-1)
    let gap := max (x*DEN-4*s.lo) (4*e.2-y*DEN)
    ⟨e.1,s.ok && (i=0 || decide (840*logHi i*gap ≤ 4*y*PP*DEN))⟩

def run (eval : ℕ → ℕ → ℕ → ℤ × ℤ) : ℕ → ℕ → ℕ → ℕ → Cursor → Cursor
  | 0,i,l,h,s => point eval i l h s
  | n+1,i,l,h,s =>
    let sz := 2^n
    let off := 96*sz
    let u := run eval n i (l &&& (2^off-1)) (h &&& (2^off-1)) s
    if u.ok then run eval n (i+sz) (l >>> off) (h >>> off) u else u

def Ready (w : Bounds) (c : Fin 4) (i : ℕ) (s : Cursor) : Prop :=
  (0 < i → i≤121768 → s.lo=(w (i-1) c).1) ∧
  ∀ p, p+1 < i → p<121767 → compare w p c=true

theorem step {eval : ℕ → ℕ → ℕ → ℤ × ℤ} {w : Bounds} {c : Fin 4}
    {i l h : ℕ} {s : Cursor} (r : Ready w c i s) (e : eval i l h=w i c)
    (ok : (point eval i l h s).ok=true) : Ready w c (i+1) (point eval i l h s) := by
  by_cases cap : 121768 ≤ i
  · simp only [point,cap,ite_true]
    exact ⟨by omega,fun p _ hp => r.2 p (by omega) hp⟩
  · have active : i<121768 := by omega
    simp only [point,cap,ite_false,e,Bool.and_eq_true_iff,Bool.or_eq_true_iff,
      decide_eq_true_eq] at ok ⊢
    refine ⟨fun _ _ => by simp,?_⟩
    intro p pre hp
    by_cases q : p+1 < i
    · exact r.2 p q hp
    · have ix : i=p+1 := by omega
      have prev := r.1 (by omega) (by omega)
      rcases ok.2 with z|z
      · omega
      · subst i
        simpa only [ModEightGridBridge.compare,prev,Nat.add_one_sub_one,decide_eq_true_eq] using z

def chunk (n i : ℕ) (f : ℕ → ℕ) := word (2^96) n (fun k => f (i+k))

theorem halves (n i : ℕ) (f : ℕ → ℕ) (fit : ∀ j, f j < 2^96) :
    chunk (n+n) i f &&& (2^(96*n)-1) = chunk n i f ∧
    chunk (n+n) i f >>> (96*n) = chunk n (i+n) f := by
  have lw := word_bound (2^96) n (fun k => f (i+k)) (by decide) (fun k _ => fit _)
  change chunk n i f < (2^96)^n at lw
  have eq : chunk (n+n) i f = chunk n i f+(2^96)^n*chunk n (i+n) f := by
    simp only [chunk,ModThreePackedRank.split,Nat.add_assoc]
  rw [eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lw,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt lw,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem run_sound (eval : ℕ → ℕ → ℕ → ℤ × ℤ) (w : Bounds) (c : Fin 4)
    (l u : ℕ → ℕ) (lf : ∀ j, l j<2^96) (uf : ∀ j, u j<2^96)
    (valid : ∀ j, eval j (l j) (u j)=w j c) (h i : ℕ) (s : Cursor)
    (r : Ready w c i s) :
    let v := run eval h i (chunk (2^h) i l) (chunk (2^h) i u) s
    v.ok=true → Ready w c (i+2^h) v := by
  induction h generalizing i s with
  | zero =>
    simpa [run,chunk,word] using fun ok => step r (valid i) ok
  | succ h ih =>
    let n := 2^h
    have cap : 2^(h+1)=n+n := by dsimp [n]; omega
    dsimp only [run]
    rw [cap,(halves n i l lf).1,(halves n i u uf).1,
      (halves n i l lf).2,(halves n i u uf).2]
    let m := run eval h i (chunk n i l) (chunk n i u) s
    by_cases ok : m.ok=true
    · have ih1 := ih i s r ok
      have ih2 := ih (i+n) m ih1
      simpa only [m,n,ok,ite_true,Nat.add_assoc] using ih2
    · change (if m.ok then _ else m).ok=true → _
      simp [ok]

end ModEightGridCursor
end

noncomputable section
namespace ModEightGridBridge
noncomputable def centerBlock (b : ℕ) : ℕ :=
  (if b < 59 then (if b < 29 then (if b < 14 then (if b < 7 then (if b < 3 then (if b < 1 then 0xffc620620ff944be60ff6284680ff30c9e60feff1c5c0fecd7bc70fe9be8240fe6a616f0fe38e7a50fe077ac20fdd61ac40fda4c7a60fd7381660fd4238eb0fd10d72d0fcdf824f0fcae3a500fc7cff2b0fc4bd0de0fc1aaf640fbe99abb0fbb892df0fb8797cd0fb56a9820fb25c7f90faf4eba70fac3ee710fa92fe020fa621a570fa31436d0fa0079400f9cfbbcc else (if b < 2 then 0x10613dcd1105e0cdf7105adcc6e1057ad83310547f142105151797104e24b2f104af8c071047cda1b1044a3568104179de9103e5139d103b2967f10380268d1034dc3c11031b6e1a102e92593102b6e68a1028482f9102522c8c1021fe33f101ed9f50101bb3afd10188e3ce1015699c1101245cd0100f22cfb100c00a3c1008df4911005bebf610029f0670fff801e2 else 0x10c8de11610c598c8b10c2545a610bf10bbc10bbcaab910b88576010b5411ab10b1fd99810aebaf2410ab7924b10a83830810a4f815a10a1b8d3b109e7a6a9109b3cda01097fdbcf1094be8801091802be108e42a84108b05fd01087ca29e10848f2ea1081550b0107e1bbee107ae34a01077abac2107474e5110713ef48106e09da6106ad59661067a228510646f8ff)) else (if b < 5 then (if b < 4 then 0x11330513e112faaca0112c515fe1128f8d561125a12a411224a5e4111ef2a7b111b9a42d111842bd51114ec16d1111964f4110e41665110aed5bc11079a2f7110447e111100f670810fda5dd610fa5446010f70217310f3b0c6210f06052810ed10bc310e9c202e10e67426610e32726810dfdb02f10dc8fbb810d94550010d5fbc0310d2b30be10cf6b32c10cc2434b else 0x119f4fd92119be358d119877bcf11950d0581191a3322118e3a428118ad236a11876b0e1118404c8c11809f665117d3ae691179d74951176748e511731065a116fac172116c48ab11168e6213116584795116223b32115ec3ce8115b64cb1115806a8b1154a967311514d064114dee3c5114a904541147332ef1143d5aab114076fe4113d1932d1139bc4811136603de) else (if b < 6 then 0x120e0e3d6120a9240a1207172c712039b9a612001efda11fca349b11f9287e411f5ab3df11f22eea711eeb37f911eb38fd211e7bf62f11e446b0a11e0cee6211dd5803111d9e207511d66cf2811d2f670511cf7fd0a11cc0a18111c89546811c5215bb11c1ae57511be3c39311bacb01211b75aaec11b3eb42011b07bc7711ad0accd11a99ab7e11a62b88811a2bd3e5 else 0x127ec7493127b3b5111277b045c12742626e12709cf45126d128a9126987d5d1265fe0d71262741c6125ee8d20125b5e7441257d502e12544c7d81250c4e3f124d3e3611249b63a612462e0961242a6c43123f206a7123b9afc112381678a123492e01123110320122d8e6e4122a0d94a12268baa91223094b3121f87d5f121c074ad121887a96121508f1812118b22e))) else (if b < 10 then (if b < 8 then 0x12f1f9a5f12ee5505212eaaf52a12e70a93a12e366c7c12dfc3eed12dc2208912d88114c12d4e113212d14203812cda3e5812ca06b9012c66a7db12c2cf33512bf34d9b12bb9b70912b802f7a12b46a6ec12b0d07aa12ad3776e12a99f63412a6083f912a2720b7129edcc6c129b487131297b50a9129422929129091090128d006da128970c041285e20081282542e4 else (if b < 9 then 0x13676a7c71363b962c13600659d135c53d081358a23df1354ef15013513c131134d8a0801349d8f39134628d58134279ada133ecb7b9133b1e3f3133771f821333c55481330179b6132c6ad7c1328bf09713251430213216a4b8131dc15b8131a195fb13167257f1312cc43f130f23fb9130b7c7311307d5de71304303d813008b8ff12fce7d5912f94313012f59de2d else 0x13df4098413db76fc713d7ae5d713d3e6baf13d02014b13cc5a6a613c895bbd13c4d208d13c10f50f13bd4c63f13b98844413b5c51ff13b202f6b13ae41c8413aa8194613a6c166413a2ffc97139f3f274139b7f7f91397c0d201394031e6139046647138c8aa3e1388cfdc81385160e113815d383137da55ac1379ee758137638882137283926136ecf940136b1c8cd)) else (if b < 12 then (if b < 11 then 0x1459c355f1455e3e68145205797144e280ea144a4ba5b144670286144292636143eb5a06143ad9df21436ff1f514332560d142f4ca33142b74e6514279e29e1423c86d9141ff3b13141c1ff4814184d37314147b78f1410aab9a140cd9eb3140907ca9140536a8e14016685f13fd9761713f9c93b213f5fc12d13f22fe8213ee64bae13ea9a8ad13e6d157a13e309212 else 0x14d75065e14d356fc114cf5e9b714cb6743c14c770f4c14c37bae114bf876f914bb9438e14b7a209d14b3b0e2014afc0c1414abd1a7514a7e040e14a3efd4714a0006ef149c120ff149824b7514943864c14904d17f148c62d0a1488798ea14849151a1480aa196147cc3e581478deb5e1474fa8a2147115349146d2fb1014694b316146567b591461853d3145da3c81) else (if b < 13 then 0x155797d6815538a80d154f7e398154b73005154768d4f15435fb71153f57a67153b50a2e15374aac0153345c1a152f3fd45152b39a141527347ab152330606151f2d521151b2b07d151726af9151323636150f21230150b1fee115071fc45150320a5914ff2291814fb2587d14f7270dd14f328b8014ef2b6ca14eb2f2b914e733f4514e339c6c14df40a2914db48879 else 0x15da7061015d65160c15d2308c215ce10cb015c9f21cf15c5d481d15c1b7f9515bd99b3415b97bed415b55f39e15b14398f15ad290a015a90f8ce15a4f721515a0dfc70159cc97da1598b444f15949fb3015908938d158c73cf615885f76715844c2db158039f4e157c26581157812dcf15740071b156fef163156bdeca11567cf8d21563c15f0155fb43f8155ba63ad)))) else (if b < 21 then (if b < 17 then (if b < 15 then 0x166047b67165c0d1751657d20a21653963b8164f5b876164b21ed61646e96d41642b206b163e7bb98163a4685516361269d1631df66d162dad7bf16297ca9016254ceda16211c846161ceb9461618bbbc016148cfaf16105f510160c32bdd1608074111603dcda915ffb38a015fb8b4f115f76429815f33e19015ef191d515eaf536215e6d263315e2b0a4415de8ff8f else (if b < 16 then 0x16e966ee116e5150be16e0c1fef16dc7012816d81c73f16d3c963616cf7773416cb26a3516c6d6f3616c28863016be3af2016b9eea0016b5a36cb16b15957f16ad1061516a8c888816a480d6616a037d43169befefe1697a698f16935d8bc168f159c7168acecac1686891661682447f0167e010461679bea6416757d64316713d3e1166cfe3381668c04441664836ff else 0x1774f5f0217708afa8176c212b91767b883117635100a175eeaa41175a856cf1756215b11751be6e2174d5ca5d1748fc01d17449c81c17403e258173be0c8d1737814d6173322f59172ec5c14172a69b0117260ec1b1721b4f5e171d5c4c5171904c4b1714ae5eb1710591a1170c04f681707b1f3c17035d7ae16ff0954116fab553116f66008816f20bdf016edb8d65)) else (if b < 19 then (if b < 18 then 0x18038c14a17ff0992117fa883c517f60813117f18916117ed0b45017e88e9f817e41325517df98d6217db1fb1b17d6a7b7917d230e7917cdbb41517c946c4a17c4d371117c06146617bbf044517b77d47617b30b2f817ae9a40317aa2a79117a5bb4b217a14a6d2179cdab751798698431793f8b81178f89143178b1a9831786ad43e17823dbc5177dcf50b1779620cc else 0x1894ebe7718905122a188bb790f18871f32218828805c187df20b918795d4341874c9ac9187037472186ba612a1867160ed1862873b5185df997d18596d2411854e1dfb185057ca7184bcee401847472c01842c0a23183e3b4651839b70e9183530a5a1830ab6a7182c275cd1827a47c71823217c3181e9d8df181a1a9831815959c7181111ce3180c8f2d118080db8d) else (if b < 20 then 0x1929c56e319251185919205ed6a191bad60f1916fd24619124cd04190d9b9b81908eb9fb19043cdc818ff8f51b18fae2fee18f637e3c18f18e00018ece553518e83ddd618e3979de18def18c518da4a4fc18d5a449918d0ff79718cc5bdf218c7b97a218c3184a518be784f518b9d988c18b53ac5518b09afe418abfc6b918a75f0d118a2c2e25189e250bc189987dfc else 0x19c1c0d3f19bcf2fba19b82663b19b35b0bd19ae90f3c19a9c81b119a50081819a03a26c199b750a71996b12c41991ee8be198d2b70f198867e111983a58f0197ee47a4197a24a2a19756607d1970a88af196be8fe519672aae719626d9af195db1c371958f727b19543dc76194f83d5f194ac981d1946106901941588b4193ca157d1937e8855193330edc192e7a90d))) else (if b < 25 then (if b < 23 then (if b < 22 then 0x1a5cffc391a581a9321a5336a921a4e522b21a496d6191a4489de61a3fa7a131a3ac6a9b1a35e6f791a31088a91a2c2b6231a274eab41a22709fd1a1d93d911a18b85691a13de17f1a0f051d01a0a2d6561a05539d91a007b00f19fba3a7719f6cd90e19f1f8bcd19ed252b019e85096c19e37c1dc19dea8e6d19d9d6f1b19d504bfd19d031e2a19cb6047219c68fed0 else 0x1afb6a3b31af66ce621af170ddd1aec7621f1ae77c6c81ae280db51add8657c1ad889f1c1ad38ed851ace950b11ac99c89a1ac4a553a1abfaf5391abab746c1ab5c08551ab0cb0ee1aabd6e331aa6e0ac41aa1eba921a9cf7f091a98058241a93145dd1a8e248301a8935f161a8448a8b1a7f5ca8a1a7a71f0c1a758880d1a70a05861a6bb6ff11a66cdf931a61e63ad) else (if b < 24 then 0x1b9cad80d1b97974f31b928270b1b8d6ee511b885cac01b834bc501b7e3c2ff1b792b67b1b741b07a1b6f094871b69f81e01b64e84571b5fd9be61b5acc8891b55c0a391b50b60f31b4baccaf1b46a4d681b419e31a1b3c958351b378e0f71b3287eaf1b2d831581b287f8ec1b237d2ea1b1e78d6b1b197597f1b14706f51b0f6c9591b0a6a0a21b0568ccd1b0068dd5 else 0x1c4121a031c3bee6301c36bc7191c318bda81c2c5bd9c1c272a8731c21fa8ef1c1ccbf081c179eabb1c1272c011c0d482d41c081ef2f1c02f710c1bfdd08661bf8ab5371bf38777a1bee64f291be943c3e1be423eb41bdf056851bd9e83ac1bd4cbf611bcfae0371bca916601bc5761d71bc05c2971bbb438991bb62b00f1bb1119a11babf80c81ba6dddf21ba1c5061)) else (if b < 27 then (if b < 26 then 0x1ce888b781ce341e1c1cddfc6be1cd8b65161cd37029f1cce2b6221cc8e7f991cc3a5f001cbe64ecd1cb9222fa1cb3e0d141caea0d141ca9622f51ca424eb11c9ee90431c99ae7a41c9472c1d1c8f378141c89fd9d81c84c51651c7f8deb21c7a577891c751f94c1c6fe90ce1c6ab3e0a1c65800f91c604d9971c5b1a6df1c55e73d41c50b56751c4b84ebc1c4652d70 else 0x1d93a2db51d8e39c991d88d22091d836bdff1d7e070741d78a39641d73418c81d6de0e9a1d687fab51d631e6401d5dbbbd91d5859d271d52f94e21d4d9a3061d483c78c1d42e026f1d3d853a81d382bb331d32d39081d2d7cd221d282777c1d22d38101d1d80ed71d182fbcd1d12dfeeb1d0d9182c1d08447891d02f8cfe1cfdae8831cf8657b51cf31a83f1cedd0ed7) else (if b < 28 then 0x1e4293d421e3d0e6f71e378a7ad1e3207f5e1e2c86e041e27057b61e2183d0e1e1c039571e1684c8d1e11076a81e0b8a4cc1e060c57a1e008fd0b1dfb14b781df59b0bc1df02246a1deaa80231de52f2ae1ddfb7c071dda41c271dd4cd3081dcf5a0a51dc9e84f71dc477ff91dbf0791e1db996a501db42722f1daeb90b31da94c5d81da3e11981d9e773ed1d990d562 else 0x1ef511f0b1eef72c6d1ee9d513c1ee438d711ede9e1051ed902a1c1ed3675261ecdca3201ec82e5aa1ec293f931ebcfb0d41eb7639671eb1ca5931eac325891ea69bcce1ea106b5b1e9b7312b1e95ddc641e90499791e8ab6dcc1e8523c211e7f907af1e79fea781e746e4761e6edf5a31e6951df91e63c5d721e5e3b4081e58b21b51e532a6731e4da2ef51e481aa95))))) else (if b < 44 then (if b < 36 then (if b < 32 then (if b < 30 then 0x1fab1d1681fa558e2d1f9f962f81f99d4fc41f94154891f8e571421f889a5e91f82df2771f7d256e61f776d3301f71b674e1f6c0133b1f664d6f01f609b2671f5ae82271f55355ca1f4f8412a1f49d44431f4425f0d1f3e791821f38cdb9d1f3323d581f2d79c131f27cf5b51f22266f31f1c7efc51f16d90271f11348101f0b9177d1f05efe661f004fcc61efab1296 else (if b < 31 then 0x20646f5d8205e9a0d82058c64242052f3fb8204d2338d204753f9c2041863df203bba0502035ebfe520301f547202a542d3202487b41201ebb3de2018edb18201321a7e200d56cc620078a5142001bf58b1ffbf5e251ff62deda1ff0664991fea9de1a1fe4d45a71fdf0b7ff1fd9442721fd37e4f81fcdb9f8c1fc7f3bf81fc22ef461fbc6ba9d1fb6a72cc1fb0e2cb0 else 0x212126ec7211b2add82115305d7210f376be21094008621034a32a20fd55ea220f7632e920f171ff720eb825c620e59445120dfa7b8f20d9bcb7b20d3d340f20cdeb54520c804f1420c22017820bc3cc6a20b65afe420b07abdf20aa9c05420a4bed3e209ee329720990905720932ea35208d5414a20877b0c32081a3898207bcd8c32075f611220701e8db206a4632d)) else (if b < 34 then (if b < 33 then 0x21e2a868521dc8b50f21d66daec21d0504d921ca3484021c41a51821be01b5d21b7eab0621b1d540e21abc166e21a5af220219f9e71b21998f55c219381cd9218d75d8e21876a3d021815df5e217b5341e21754a209216f4291921693c947216336c1d215d306f621572bae92151287ef214b26e00214523a04213f21aa72139214512133226fb212d23b8b2127248ab else 0x22a88495d22a248d4d229c0eb342295d630b228f9f4cc22896859f228331387227cfbb532276c7cfb227094d29226a60adf22642e26c225dfc0dd2257c946f225194f71224b61f132245306b8223efd2622238cb7df22329b72a222c6d03b22264030c222014f962219eb5d32213c35bc220d9cf49220778275220151cc021fb2cb8f21f5093f821eee75f321e8c7179) else (if b < 35 then 0x237175e4a236b2523f2364d46fc235e8334a2358306c52351df497234b8eabe23453d57d233eea61c233898dd2233248fda232bfac2c2325ae2c3231f63396231919e9f2312cebf5230c853b923063d5ad22fff71cb22f9b280b22f36f86722ed2e2d822e6ee75722e0ae39e22da6e48722d42ff7922cdf346d22c7b6d5722c179e9b22bb3b30b22b4fe0aa22aec1f6b else 0x243dec52c2437744712430fdea7242a893c72424163cb241da4eab241731fe42410c08b2240a50c562403e2aca23fd7640523f7097dd23f09cedc23ea3209c23e3c8d1823dd6321223d700ba523d09ffd023ca40e8b23c3e1d3823bd8294a23b724fe723b0c910823aa6eca523a4162b8239dbf33a239769e24239115215238abfa0723846bc5c237e1990c2377c84ab))) else (if b < 40 then (if b < 38 then (if b < 37 then 0x250eb045625081dc9d25018d04324fafd73224f46c9ac24eddd77e24e74e1c324e0bee6324da3165524d3a599124cd1b81024c691e2c24c007b4f24b97f3af24b2f5ddc24ac6d4da24a5e670d249f614702498ddcfa24925a4b5248bd6bb3248554dd2247ed4b0c24785448b2471d401f246b556c72464d55b3245e56ab02457d9aba24515e5ca244ae17952444660e1 else 0x25e328edb25dc795e025d5c9c5625cf1bea525c86fcc525c1c56ae25bb1cc5a25b47519625adcc6cd25a7257bf25a0804642599db46f259335705258c8e6e82585e927f257f459c52578a281c2571feec8256b5d11b2564ba0dd255e163ac2557729262550d0a47254a3070825438f704253cef31a2536501d9252fafd3e25291143c2522746cb251bda602251544775) else (if b < 39 then 0x26bba600c26b4cdcdb26adf762c26a722bf526a04fe3126997ecd82692af7e1268be1f47268516301267e4c309267783f562670bd7e22669f8ca5266334be6265c6fc1e2655a9580264ee4b1a26481f9ae26415afb4263a981e92633d7046262d146da26265358c261f9405f2618d674c26121aa4a260b609542604a846125fdf1b6a25f73ce6925f089d5525e9d8829 else 0x279885bf827918c92a278a933bc27839b8af277ca7cf92775b5e36276ec5c5e2767d47da2760e47c12759f648d275309e35274c1f4b12745367fb273e4c45627376100227307699927298dffc2722a7324271bc230a2714defa6270dfd8f027071bf0b27003a99f26f95b0d926f27d4b326eba152526e4c722826ddecc6526d7116ab26d03594a26c95b87a26c27ffc5)) else (if b < 42 then (if b < 41 then 0x287a2cd7a28730dfac286bf0f852864d5cfd285dbc80b2856a50a9284f8df88284875bf528415ccea283a45b6d28332d0b9282c1623028250112c281dec0422816d721c280fc41742808b2e412801a387b27fa9601c27f38a51a27ec8077027e579ed527de773d327d77608027d0737c327c972c3827c273dd627bb74af627b475ec427ad78fb227a67d8cf279f80bd7 else 0x29609c57b29595310929520baed294ac632029438299a293c4096e2934fd42b292dbbd2629267c457291f3e9b6291802d3c2910c8ee0290990e9a29025ac6428fb25e3628f3effda28ecbbf8328e589d2b28de598ca28d728b5a28cff8aac28c8ca7ec28c19e31228ba73c1528b34b2f028ac2479928a4fc5ca289dd5dde2896b13b9288f8e75228886d8a228814d8f6) else (if b < 43 then 0x2a4b664d42a4402f0f2a3c9e1ff2a353b3b82a2dda4322a26785202a1f17ac92a17b8f292a105a0ba2a08fba342a019f25e29fa4492d29f2ebe9b29eb952a029e43feeb29dce97c429d594f2a29ce4251629c6f197f29bfa2c5e29b85379f29b102e3429a9b2be929a26317e299b122922993c0b28298c70bc229851f909297dd04c8297682ef6296f349832967e784c else 0x2b3b3fd712b33a8c4a2b2c115652b247ab182b1ce60632b155353e2b0dc29a02b0633d812afea88502af7213692aef9bdda2ae81879c2ae0970a52ad916eb92ad1956932aca12cae2ac29220d2abb136a92ab396a792aac1bd752aa4a2f962a9d2c0d32a95b71242a8e419b42a86cac642a7f549452a77e21bc2a70734fd2a69067302a619b84e2a5a3284e2a52cb728)))) else (if b < 51 then (if b < 47 then (if b < 45 then 0x2c2ff75262c28404b52c208b4622c18d84252c11273f72c097719f2c01c576c2bfa136742bf2635862beab64362be30dba82bdb664f32bd3be3bc2bcc182652bc4735c42bbccdbb12bb52a1742bad887052ba5e85d62b9e472872b96a7b112b8f06c6a2b87647972b7fc428d2b78225602b708277b2b68e49542b61457fb2b59a80e52b520c9842b4a731ce2b42d8e39 else (if b < 46 then 0x2d29398d32d21616f92d198b2b72d11b39a42d09de1362d020a9652cfa392292cf2692282cea9791b2ce2c52832cdaf40202cd3214d42ccb4def12cc37c9a12cbbad4dd2cb3e009c2cac14cd52ca44a7d42c9c7fc762c94b71882c8cef3cf2c85271372c7d60f052c759cd302c6ddabb02c66195f62c5e57c982c56983842c4edaab12c471f2192c3f659b12c37ae171 else 0x2e267205d2e1e77d462e167fb642e0e89aaf2e0695b1d2dfea0bcc2df6ad5e32deebc1132de6cc99b2ddedbe542dd6ed41b2dcf00ae62dc7162af2dbf2ca882db7418552daf561df2da76b4322d9f8071e2d9797aff2d8faf0d62d87c4cd72d7fdb2712d77f38fd2d700e0702d682a8c22d60491eb2d5869be32d508c6a02d48ae15f2d40ce2a52d38efea12d3113b5e)) else (if b < 49 then (if b < 48 then 0x2f29bb6762f218b0102f195a1a92f112b55a2f08feb1b2f00d42e22ef8abca82ef0858622ee8616082ee03c23a2ed818b092ecff75b92ec7d76472ebfb6c012eb79838f2eaf7a47f2ea75c7052e9f3eac72e97218422e8f067832e86ed8822e7ed6b362e76c1f962e6eaf5992e669ed362e5e906662e5684e772e4e7e3442e46785482e3e7244d2e366e4b92e2e6e4b1 else 0x303223abc3029ccd0a3021770d230192374b3010d206d300882c2e3000346062ff7e5e3a2fef9785a2fe749cff2fdefe4332fd6b1b432fce66ed62fc61d9622fbdd4a942fb5905a42fad4e31d2fa50c09d2f9ccaa262f948889e2f8c44b492f8402a982f7bc2c472f738504c2f6b4abb82f6314cf62f5ae10622f52ad15b2f4a7a0652f42491902f3a1a4d42f31ea182) else (if b < 50 then 0x313f40ad53136c944d312e510183125d9762311d620e13114ecd9d310c76e743104028d130fb9065f30f32071430eab2ae630e2471ce30d9db05230d17048e30c9072f930c09d47b30b8341a830afcb06e30a764235309efca1c309693528308e2be633085c5a6e307d5f0da3074faa3c306c9868d3064385c4305bda7d630537ecbb304b254693042cded9303a78c01 else 0x32504d8e03247af93e323f13d7932367a587322de316032254d924321cb739c3214231d1320b8f0303202fbcf231fa677b731f1d530631e94520131e0b749e31d82bad731cfa220a31c71768531be9029a31b60ba2a31ad8792431a505b90319c82acd319401b3b318b82f0e31830663c317a8c0bc317210e1b31699766131611f1913158a678d31502e0313147b63e4))) else (if b < 55 then (if b < 53 then (if b < 52 then 0x3367a6021335ecd9873355f77bc334d212e633444c1b9333b7954e3332a8d9a3329d85ca332108e8733183bbee330f70df63306a849632fde1fc432f51df7632ec5b21a32e399dde32dadcaf032d221c6132c96922732c0b421732b80394b32af554aa32a6a942a329dff7c0329559880328cb5a0432841299c327b6e6793272cc518326a2acbe326189a563258eabd8 else 0x3485795bf347c7363f34736f784346a6de4e34616be0a34586b6c9344f6d4fd34467189e343d781a1343480ffd342b8a82e3422920b834199ad083410a5ea73407b358c33fec31ad33f5d1d9833ece2b2733e3f5de533db0b5c733d2232c433c93d4d233c059be833b7787fb33ae98fa033a5b8c9f339cdae8e3393fca19338b1c66f33823e5333379609e8337083986) else (if b < 54 then 0x35a93bbb935a01290d3596ea073358dc30d935849bb5b357b7438635724ab20356921dcf355ff95843556d2c0e354dab6e13544867cd353b60f5e35323d35635291bd56351ffa2273516d92be350db62d63504939af34fb7368b34f25596034e9380cb34e01b67434d70120934cde937e34c4d3acb34bbbfec234b2ab89b34a99983d34a08cc47349783f33348e7e68b else 0x36d0f5deb36c79e2ab36be48e4b36b4f60c136aba32f836a2525a7369906c76368fbd9f4368673593367d2b7373673e5f79366aa2e503661623b0365821229364ee09fd3645a2097363c676ce36332e11c3629f4afd3620bdb403617891db360e54dc136051e88735fbe9fd835f2b7d7735e987d6435e056e6735d7285a935cdf921035c4c838d35bb97c7e35b26815e)) else (if b < 57 then (if b < 56 then 0x37fdeac7137f46c20437eaeff1937e17771d37d803c4c37ce91d6d37c51f80237bbace1837b23be1337a8cb253379f5b7a83795ee441378c80e15378314feb3779a983e37703e7fe3766d2d02375d69938375402c98374a9e71537413c5993737d9506372e78b8137251a902371bbed7d3712658e837090de5e36ffb421736f65ae1836ed0099336e3a8bf836da50014 else 0x39315fba73927ad834391dfa7ca391449fbb390a987033900e735638f7371a638ed8984638e3de72a38da35e4838d08d33c38c6e617038bd417cd38b39f64a38a9fdd4338a05db523896c3201388d2adc3388391b0f3879fb04a3870695ba3866d7aab385d480793853b7bc1384a29ed438409b03e38370e995382d84aa83823fb8f7381a730283810ee20938076be69) else (if b < 58 then 0x3a6af15b23a610a85e3a572643c3a4d472043a436a4533a398db743a2fb3b9b3a25d9ddd3a1c003be3a1226c203a084fd7b39fe7b7c639f4a9af739ead84ad39e10725739d735d5f39cd6714139c398fe039b9cbc0439b0010ee39a6387b8399c6dbcd3992a383c3988dd3a9397f1bad239755ca92396ba02df3961e63ad39582ecf4394e79ea73944c78be393b1437b else 0x3bab471a23ba11ee943b96f95c83b8cd7ef93b82bb3fa3b78a130d3b6e8a5223b64774be3b5a651ba3b505589d3b46496a53b3c42a9d3b323d8dd3b28363c33b1e302003b142c9f13b0a2a8f13b0028ac33af6296373aec2cb423ae2329da3ad83b1f43ace463853ac45157c3aba5e07e3ab06ab683aa6779443a9c84dac3a9294b773a88a9c6e3a7ec0f9a3a74d893c)))))) else (if b < 89 then (if b < 74 then (if b < 66 then (if b < 62 then (if b < 60 then 0x3cf2d488c3ce87ee5a3cde291463cd3d16d13cc97c7633cbf2a2ef3cb4db91d3caa923fe3ca04ced83c960c2d83c8bcade53c818c39b3c774e3963c6d104653c62d26f23c589741a3c4e5c1403c4422a0a3c39e8dd93c2fb12393c257c11c3c1b49a753c11165d43c06e32a53bfcb18543bf27fc473be84fd4f3bde228b83bd3f7e783bc9cbc943bbf9f4053bb571efc else (if b < 61 then 0x3e408bdb03e36088d43e2b8641b3e2106b193e1689dc33e0c0cab43e018f6ab3df71390c3dec9d4a53de22a7bc3dd7b5c5b3dcd413413dc2cd97a3db859efb3dade652f3da373ff13d99023833d8e912ff3d84213e43d79b15073d6f3f9a53d64d15393d5a68a3b3d5002a8a3d459f61a3d3b3ece13d30e0ed33d2685be53d1c2c0a83d11d2a543d077bf0e3cfd27eca else 0x3f946d56f3f89b43a63f7efa6823f743f6773f6983b393f5ecaacb3f54124933f495b3ae3f3ea6f5b3f33f578f3f2946c3e3f1e98af53f13ef87f3f09492623efea58923ef404b023ee9669a93edec83543ed42bdcb3ec98eda73ebef7a883eb463e953ea9d65e43e9f4abda3e94bcd323e8a304ef3e7fa688e3e751f8033e6a9b3423e601634a3e55902d43e4b0ce25)) else (if b < 64 then (if b < 63 then 0x40ee4087140e35c23b40d879e3040cd99c7b40c2bde1340b7e4cd740ad0b3dd40a23096940975a599408c87e7f4081b5b494076e451c406c109e340613ec8d40566cbca404b9861b4040c506a4035f47c0402b24a0740205619d4015875a6400abad713ffff12263ff52905e3fea6151b3fdf9c6ae3fd4d6bc33fca13d403fbf53b813fb4966793fa9dbe1d3f9f24262 else 0x424e322d742431a062423804c12422cf25db4221e25774216d1f78420bbf48c4200ad90b41f59eb9541ea924e841df8599741d47bc3c41c975f6b41be7579d41b3758be41a8772a8419d783e341927b0dc41877e061417c83d9a417188eed41668fc7e415b9658a41509cc114145a4577413aacd82412fb8e214124cab1a4119dd9bd410ef2b6a41040d0b440f927c01) else (if b < 65 then 0x43b46a47d43a920667439dd71cb43928f5f44387470e6437bfe3ac4370b8299436575068435a34389434ef351d4343b557f433878a7a432d399ea4321ff2484316c59e6430b8f03443005b52442f52a8ac42e9fcabe42ded0bcf42d3a7ab142c88041442bd5a61242b233dec42a7102d2429bec9324290cb83c4285b0731427a94b64426f7bdcb426462fc6425949bff else 0x4521dae6a451659dcc450ada26544ff59f6644f3d76ab44e8564d144dcd4bad44d15385844c5d7d7444ba603ab44aeeb99244a377f71449805aad448c94c224481236884475b2cac446a461ce445edf0f6445378849444813c5b443cb1e8244314daf24425e908e441a8545c440f247884403c6a0643f86938d43ed0dfd743e1b8efe43d66188a43cb0b34d43bfb7d36))) else (if b < 70 then (if b < 68 then (if b < 67 then 0x4695f99ae468a3e804467e8105f4672c5fcd46670e005465b590f7464fa9fb94643fdd55463852019462ca5cc74620f8c9746154c5274609a131445fdf58e245f2478d845e69b35c45daf1e6a45cf49a6f45c3a2c7845b7feef545ac5fc7f45a0c59b645952e72e4589971c0457e025a34572738e54566e9622455b64e32454fe0d4c45445c47d4538d984c452d59bfa else 0x4810b41604804c22b247f8d1f5c47ece49b947e0fd27247d518caa47c93682247bd51d9e47b16c93447a589af04799a9e19478dcef4c4781f552347761ba71476a400dc475e64c5547528c91b4746b7723473ae3fa8472f11601472341d83471773ed9470ba6e8046ffd83e646f40b8b246e84418746dc7e4a246d0b955b46c4f43b946b931c4a46ad725c246a1b6015) else (if b < 69 then 0x4993c56a7498794682497b66e14496f3fd7149631bf564956f8ab0494ad775e493eb681f493296a504926779f2491a5bbfb490e3db72490220de748f606d7248e9ea6f548ddcf27b48d1b3fe148c59bf9e48b9835db48ad6a5e748a15484148953d58c488926829487d162574871041a64864f30c44858e17a4484cd30ff4840c5b334834b9eaf4828b1442481cae9cd else 0x4b1e8e9ca4b12189c04b05a1eb34af92c3be4aecb7cfa4ae0469ff4ad3db2ae4ac772fcc4abb0870d4aaea086d4aa23ba6a4a95d68ad4a8974a7a4a7d17b384a70bc3ea4a6460d784a580b91c4a4bb9bd94a3f6b1cf4a331d4ad4a26d16c34a1a8799d4a0e3e7b84a01f544049f5aecf549e967fdf49dd2694649d0e6a5e49c4a5c0849b86add649ac30f3b499ff998b)) else (if b < 72 then (if b < 71 then 0x4cb0fdb134ca44f8814c97a2c004c8af6c0b4c7e4ce9a4c71a65d04c6502b2f4c585f13b4c4bbd1d44c3f200f34c32860c84c25e9aa64c194f26f4c0cb7ea04c0023f2a4bf3934014be7051be4bda763d24bcde50314bc1531094bb4c20eb4ba832bc04b9ba6ace4b8f1c7e14b82934f84b760d0734b69846224b5cfdaff4b507a3f14b43fd5174b37821e04b2b07e94 else 0x4e4ab973a4e3dce5294e30e41d24e23f91fe4e170eb064e0a231e14dfd3dd284df05be0d4de37cb6d4dd69eda84dc9c6f1e4dbcf06714db01df2b4da3500b64d96821ff4d89b50784d7ce9cf84d70206cb4d635b6a54d569683b4d49d0ea84d3d0b53f4d3044fc74d237c4704d16b8a7a4d09f91474cfd3c4a44cf07fb104ce3c66714cd7106b94cca5d3354cbdacbc7) else (if b < 73 then 0x4fed1f0244fdfe4d784fd2ada654fc5789554fb8444004fab100bd4f9ddf45f4f90b06374f838677f4f76601c24f6940ae24f5c277984f4f1282e4f41fe9004f34ecbe74f27deb644f1ad4d8b4f0dca2b14f00c24324ef3bcbdd4ee6b4dbd4ed9adbc84ecca4c6a4ebf99fa54eb2907a94ea58a5e24e9887a404e8b884b64e7e8b50e4e719229c4e649aeb34e57a7f0d else 0x51977aaa6518a16bcf517cb34a8516f52a995161f861451549fbb2514745db65139ef0a1512c95dd0511f3d5505111e3f2251048b35f50f73322950e9db96a50dc8782150cf35ba750c1e2cdc50b48e23850a73cdf25099eb796508c9ab0a507f4c1b85071fdc675064af82d50575e77b504a0f8ad503cc3917502f77e6750222f7d65014e712a50079f2c94ffa5c019)))) else (if b < 81 then (if b < 77 then (if b < 75 then 0x5348b34e1533b07183532d5cd85531fb412e53120bb67530468d5b52f6c779852e92820c52db87e6a52cde967052c04e71352b2b45ab52a51ad795297871e65289fa49b527c70fa4526eeb2f252616ba4a5253ed0dc52466f0d45238f1a26522b74ceb521df5a23521079beb5202ff6da51f585b7651e80b23d51da9247951cd2033d51bfb480c51b24a3da51a4e2136 else (if b < 76 then 0x5502de74754f4e7b0b54e6f48db54d9050a754cb1a8d554bd302de54af47d9a54a16322554937ec6954859d9c75477bc83d5469dee53545c064a0544e2f77f544058fa45432833fc5424b3f295416e83be54091b47053fb4e4d753ed8258d53dfb9f9d53d1f1a3953c42cd5e53b66f33f53a8b523f539afd98e538d44c09537f893015371cebb0536417d72535664836 else 0x56c509bb656b6e3c1f56a8c0adb569a9c9f3568c79012567e530e5567033fc35662162965653f52815645d686c5637bb9085629a332d561b89467560d6e1e655ff5320655f13c70055e32f5f855d526b2755c71e49e55b914cb955ab099c5559cff75a558efa5655580f7df85572f29c15564ed6745556e82e55548e4d34553ae1f33552cdf8e6551edda6c5510dbf1f)) else (if b < 79 then (if b < 78 then 0x588efbee858808ebc0587221a575863b783c5855516355846ec761583886fdc582a21aba581bc000f580d6367557ff0934257f0af54b57e25279357d3f307957c593e6b57b732a0857a8d8802579a81f71578c2bf01577ddd406576f94539576150be1575310dd35744d3b6d573699839572863263571a2e62c570bf8f1656fdc3c3456ef91bee56e160b8f56d33362c else 0x5a60d507d5a522e8945a43914d85a34f87ae5a265d5e25a17c4f0f5a092a8fc59fa904db59ebf50c159dd5865659cebb59659c01d50b59b18200e59a2e846b59944edd25985b71115977212ee59688db5c5959fa6cb594b69fc7593cda974592e4b68e591fbf1415911375905902b714458f43a91858e5c1d2258d749e3458c8d0e8958ba55f8658abdd8cc589d69792) else (if b < 80 then 0x5c3bdd4365c2cdb6a75c1ddc38d5c0edeb035bffe16915bf0e9e8c5be1f5c295bd301dd15bc40cfb25bb5185c85ba62858c5b973af545b88517245b796a3435b6a81f8e5b5b9cb565b4cbb5055b3ddf0b65b2f0439d5b202d0b45b115c0845b02927095af3d186f5ae5144625ad6590945ac7a145b5ab8ea0055aaa367595a9b81eb55a8ccfd535a7e242865a6f7c4b2 else 0x5e205837e5e111bc215e01ddc045df29f3065de360d3d5dd4249ca5dc4e92405db5b125f5da67d1be5d9749a475d88179995d78e48d75d69b1b9a5d5a805605d4b4b9585d3c1bc085d2cf127f5d1dccf155d0eab7215cff8ca035cf07099a5ce15d4d45cd24a46c5cc338a8e5cb429bcd5ca5189535c960a20c5c86fbeaf5c77ef2905c68e8c0b5c59e3dae5c4ae194e))) else (if b < 85 then (if b < 83 then (if b < 82 then 0x600be0d705ffc5e00b5fecda2545fdd58f1a5fcddbc4e5fbe5e0fa5faee18af5f9f6e4a75f90036645f809a7705f7131ad75f61cce605f526ef3e5f43183985f33c31cf5f246eb665f151cd4b5f05cb19b5ef6798595ee727daa5ed7d417c5ec880fd85eb93011a5ea9df51b5e9a8ff055e8b40bd65e7bf3f525e6cab25a5e5d651bd5e4e1f3105e3ed9b455e2f96aed else 0x6202707f361f2970c761e2bde3d61d2e88f561c3160ce61b3421b061a3729186193a82066183de86061741895861645908661549b47a6144e0b6c6135276fa61256e8866115b9b946106083c260f655b9b60e6a21bf60d6ed56860c73c25560b78bf4660a7da2b160982c17a6088846796078e14f760694012a6059a2419604a087ee603a74549602aeb39d601b64fd8) else (if b < 84 then 0x64020414a63f1e884163e1d4ac963d1c2cdd63c1b384963b1a1f6663a19077b63918078c6381778786371704d4636169f4363515f9e9634155a3063314fd1c63214d80963114c4d163014b63c62f14b18a62e149b2362d14a4f962c15153262b15724162a161b2f629172e9162818788762719c3086261b61b46251d27646241f0ef062321007662222d16862124fde2 else 0x6609e377465f978f6f65e90e83165d8a7d8e65c84ab6f65b7f2d2565a79ed2565974da05658701be36576b77066566704f765562a8306545e46bc6535a4b8365256662d6515281a56504ee2c864f4ba8d964e4861ce64d45269e64c41f5b764b3ec12164a3b7c0f64938209564834d23b647316d9f6462e6aaf6452bab03644292e8964326e99464224a5c36412251a7)) else (if b < 87 then (if b < 86 then 0x681c4c15b680b937ce67fad972667ea2182767d96c29367c8ba5ed67b80c34c67a75f8926796ba29c6786160636775762f26764daa94675446c6e6743b4bc567332166967228dcd36711fb49a67016ac0466f0da95266e0473e366cfb4c4d66bf25a0666ae96896669e0b973668d836cb667d05d8c666c8ba01665c1282b664b9af29663b2abeb662abf076661a51395 else 0x6a3ace4786a29c02c66a18b5df46a07aa2e869f69e83569e5917ca69d4842a969c376dec69b26c04f69a16487769905dcc8697f586f4696e576c8695d54cc8694c51326693b51b11692a544e7691954e816908577e368f76114c68e66cf6e68d57d91f68c49305568b3a884068a2c1c9f6891de2b06880fe68368702655e685f56ea2684e8d359683dcbe15682d0c243) else (if b < 88 then 0x6c60a372a6c4f4612d6c3df1ab06c2ca0a206c1b4e9d16c0a03ee76bf8bdc966be77c2086bd639ac16bc4f6b306bb3ba1206ba282e316b9150ed46b801df6d6b6eecbd56b5dbe7756b4c917406b3b65d7a6b2a3985c6b190e30b6b07e223a6af6c08a76ae5a35686ad4862296ac367eee6ab24daaf6aa1362f66a90211466a7f0e35c6a6dfb5716a5cedc886a4bde04b else 0x6e919d2366e7fe43726e6e2db8b6e5c7c4df6e4acc3966e39210e86e277cb0d6e15d73286e0433fc46df2962b66de0fdd536dcf6bc676dbde05216dac57f186d9ad43696d89510026d77d01b06d664e3856d54cc5696d434b6626d31d0ddf6d20568226d0ee1b416cfd71aa56cebff9976cda8ad796cc91612f6cb7a52eb6ca6380936c94ce95a6c83691886c7206467))))) else (if b < 104 then (if b < 96 then (if b < 92 then (if b < 90 then 0x70cda3a6b70bba2c9f70a9a363d7097a99677085ac3df7073afa8b7061b5ce5704fba186703dc0533702bd01f87019e40a97007f51df6ff6065426fe415de26fd22ac8e6fc044c4b6fae63e8a6f9c851b36f8aa7ef96f78ca8e16f66ed8b66f55161ba6f43405976f31707006f1fa9cb46f0de5a8c6efc20a746eea5d7d56ed89b3b56ec6d74cd6eb51401f6ea357f14 else (if b < 91 then 0x731488ee073021e4ae72efb487772dd4cd1372caecfa472b893c1472a63718b7293dbe59728180af3726f27c76725cd79c2724a89c1c723840a7f7225fee3d7213c86dd72019314971ef62b5071dd346af71cb07b4071b8da0b371a6aa56471947f6e071825a63d71703dbd5715e21288714c091d77139f1f4b7127dac427115c89147103b93a470f1ae93970dfa70f3 else 0x7565cde5375532b16e75408dd5e752deecb8751b5170d7508b254174f6156cc74e3784f974d0e2a2974be4f2f974abc08d274993600c7486ac499747422873746197490744f0b77a743c824167429f903774176fbda7404e682673f25c18173dfd14df73cd46a4c73babbf9373a835df87395b42777383368dc7370bdaa0735e45300734bd3485733964f657326f4d71)) else (if b < 94 then (if b < 93 then 0x77c02e9b477ad2ea08779a2f65c778734c6677743a234776141ff0774e4e5ac773b605b877287ca3777159a6ee7702ba37176efdbd2176dcfe91b76ca22a9776b74d52076a47563276919b026767ec5968766bf76b276592ed6f76466429776339c03c7620d58a0760e0fe2175fb4ae4c75e8890eb75d5cffab75c31e31475b06f59f759dc0f03758b19f67757875bbc else 0x7a26074997a12af04d79ff551be79ebfccdd79d8a3a8579c55031979b2021cc799eb4ed6798b6d52779782b0267964e473f7951a00a1793e5bceb792b1b1ba7917e39da7904b113678f182a5b78de5233e78cb2a2a478b80abd878a4ef7287891d3d4b787eb9f95786ba013c78588a7817845762cd78326224f781f4f76b780c405a177f938e2277e63378c77d32db62) else (if b < 95 then 0x7c95510587c81ac7e97c6e09cb27c5a6dc737c46d429d7c333c0137c1fa266e7c0c0ca437bf8793b07be4e5ce67bd154bd07bbdc0ee07baa2da2c7b969d55e7b830ee8f7b6f8990d7b5c09f0b7b4891ace7b3521cdc7b21b78977b0e4d38e7afae2dc67ae77d1f07ad41acd37ac0be5187aad634d87a9a0c1037a86b6eb47a7360b557a60072b27a4cb24fb7a395f591 else 0x7f0f266ff7efb1b7cc7ee71a2f77ed31c2357ebf2213b7eab30d8a7e974939b7e8362de67e6f7e7007e5ba0b757e47c760c7e33ef04a7e20155df7e0c42e9f7df87066f7de4a0fb87dd0d236e7dbd089447da9447387d957f8157d81c1a587d6e044877d5a4617c7d4689d057d32cd4727d1f18b1b7d0b652ab7cf7b199c7ce3fe7847cd050cbb7cbca663b7ca8f9d40))) else (if b < 100 then (if b < 98 then (if b < 97 then 0x81955c59e81810ff4f816cc3acc815874538814425ad2812fd875d811b89e7581074139d80f2fe87f80deb993880ca747eb80b63106680a1ef299808db4d7180797d64f806549de980511c2a3803cf306e8028ca9178014a216c8000781b67fec511657fd82985d7fc403d0a7fafe89327f9bd02447f87b64187f7399d6d7f5f7fb407f4b654207f374b61a7f233840c else 0x84273d0ac84127f9e683fdc72d683e90d2b283d4549d983bf9cce883aae44b783962eb61838177843836cbed07835809b9683435ee67832eb7fc1831a193fb830586e7f82f0fa65982dc7161c82c7ec72782b367ce5829ee442b828a6502c8275ec855826172a13824cf68f4823882c2f82240d18a820f996e781fb2b76081e6c56ef81d261fb681be0647d81a9ae9dd) else (if b < 99 then 0x86c583b3586b05ccf4869b3ce7b86861e53a867100bdc865be53138646cf8078631be943861caefad8607a0bcd85f29dc3185dd9e8c585c8a080a85b39ff6c859ea5bfc8589b086e8574b7978855fbff38854acad178535db09d8520f2855850c1166c84f734b8484e25cbcd84cd86cea84b8b8b1884a3ec7c0848f22dc6847a56bf084658f2278450c67d2843c021e6 else 0x897158c61895bc854289464095e8930bad5b891b39fc98905bb7f788f03e82888dac8a3588c554e3788afe0959889a71b89888500ff0886f8fab6885a22ebb8844c002b882f5f527881a022698804ab74087ef5b82e87da0886187c4b423187af64840879a19a948784d0a8c876f86377875a41fea8744fedbf872fba940871a7603887053041b86efeecfd86dab50f7)) else (if b < 102 then (if b < 101 then 0x8c2aacab28c14a68c18bfe9f6b88be89a7d98bd2952588bbc8f15c8ba68c34a8b909463a8b7aa7da38b64c28248b4ee148b8b3901c518b2329e578b0d534918af7829528ae1bc6da8acbfb78e8ab63a5788aa081d2b8a8acc73b8a751d6288a5f70bb38a49c04788a3410f748a1e6224e8a08bada789f31277089dd6b33089c7c637b89b227167899c896b38986eea1d else 0x8ef19b5798edb329c68ec4d31798eae7ba548e9825f9c8e81d420a8e6b7d6f18e552dbbf8e3ee78708e28a3adc8e12675348dfc2c12f8de5efa108dcfb2e208db9772788da3398eb8d8cfcc308d76c55328d608ffc38d4a5d4828d342f0888d1e010fe8d07da8a88cf1b7d508cdb906098cc56a53b8caf443f58c99229b98c82ffecb8c6ce11648c56ca43b8c40b883b) else (if b < 103 then 0x91c46fe1a91adaa59c9196e74b291802896591696ea4f9152b49e9913bfc90d912543727910e8d9b290f7d9c7990e12521190ca7cb1c90b3db28b909d3bb1690869d5c8907009c929059795fd9042eba71902c5f3489015d1d4d8fff44a308fe8b8be08fd22dd008fbba63c58fa51f6878f8e9d6958f78244d98f61b2f138f4b3f43b8f34cb1328f1e620b98f0800934 else 0x94a0c316e9489a27bf94728cf0d945b7cc29944472d55942d70ff594166f02593ff6f27f93e8732fa93d179a5d93ba86bee93a395ed2938ca90a19375c1ce6935edbdab9347fdaec93311f169931a445df93036e73792ec9947692d5c49d492bef522392a8278c0929159347927a90c7b9263c9be6924d0335392363ff18921f79b559208b6c2891f1f5a7f91db3398e)))) else (if b < 111 then (if b < 107 then (if b < 105 then 0x97892b55f9771b22a2975a41a119742d46f8972b697f2971400dcb96fc9b28196e53bfc896cded8f096b6a17f7969f53b569688062209670b8c9a96596fd259642270e6962ade8eb96139364d95fc4f55995e51425995cde096395b6ac6d5959f798509588503a09571237079559fb9709542d2f0b952ba8cb395147db5194fd54a4794e632ab994cf0ea3a94b7e9d8f else (if b < 106 then 0x9a7fd7c659a67ef6019a5007f449a3819e229a202dc549a0847b3299f064c2899d885bae99c0a9c0999a8d380f999101252997937423996173fec9949b4dcb9931f974b991a43dd5990292b0a98eae682098d34041998bb9b76698a3f7b8c988c560709874bb0b3985d1f7ed984583f04982deb6179816575c097fec8afa97e73f6bb97cfb85b997b830ddd97a0aa98c else 0x9d82e2ebd9d6a839049d52307e99d39e661b9d21a3a6e9d09681cb9cf12a9769cd8ef9b99cc0b52059ca880c4c9c90538f39c7827bfb9c5ffb7f39c47d92019c2fbeba39c17a819f9bff9ca5d9be790efd9bcf8468c9bb773f159b9f656679b87526f59b6f45c0e9b5743a719b3f454a69b274d7af9b0f59cdd9af7690c89adf7ab019ac78fe999aafa41029a97bedfa)) else (if b < 109 then (if b < 108 then 0xa0973fb42a07e6aa21a0659b9d5a04ccfe1ea033fde52a01b2810aa002577fa9fe98c6a59fd0c739d9fb8064f09f9f4c06c9f869563c9f6dde9fc9f55297cc9f3c7195f9f23baebc9f0b08d409ef25d2849ed9bdf699ec120e169ea8832e69e8fec4269e775bb629e5ecf5b59e4649eac9e2dcb8be9e154c4669dfcd812c9de46db159dcc061759db3a2b2c9d9b417ef else 0xa3b7f49e3a39eab592a3856d4e9a36c33bb8a352fd65aa339d21ffa320adb81a3078d98ea2ee6cca7a2d54eb45a2bc352b6a2a3229aca28a17365a2710c414a258052b7a23f0628da2260a325a20d0d5f1a1f415451a1db23f67a1c232676a1a93e198a19047db5a1774d85ca15e536e2a1455ece8a12c71e81a1138d44ba0faac635a0e1cfca7a0c8f509fa0b0169ce) else (if b < 110 then 0xa6e59c1c1a6cc0304fa6b271973a698e6c71a67f5e118a665dbab0a64c57b1ea632d396ea61953090a5ffd5017a5e65e4baa5cce8a59a5b370b7aa599f8327a58089948a56719750a54daa9d3a5343dc4ca51ad0948a5015db59a4e7f2657a4ce8ae3fa4b525f9ba49bc869ea48269518a469104bea44fbd31ca4366e3c2a41d1ffd7a403d3c7da3ea87ea6a3d13f115 else 0xaa1f0a477aa0503731a9eb0ae5ea9d113522a9b721e9ba99d2f755a98346ad2a96969015a94f8b9b9a935ab7d1a91bc976ca901e820ca8e810379a8ce44677a8b48164da89abf9d3a880fb4afa86739ffaa84d77f14a833b7382a819ef02da8002b5d9a7e67566ea7ccc4e71a7b3156aba79963f97a77face7fa765f63bca74c43bbba7329357aa718e5380a6ff3c4fa))) else (if b < 115 then (if b < 113 then (if b < 112 then 0xad67c6282ad4d3863aad32b08d8ad1830136acfdb09ebace334ea0acc8c4933acae55fc8ac93e5d89ac79789e0ac5f176b5ac44b99f3ac2a59efaac100040aabf5a823dabdb5582aabc10ab52aba6cb80dab8c94f6eab7262cf3ab5837381ab3e08bc9ab23e16f5ab09b670aaaef92e3daad57b81caabb67429aaa1565ceaa874bc4faa6d3e6ecaa5330856aa39193ab else 0xb0c241cc9b0a740669b08c40d71b0713b71db0563770db03b3b6d9b0203c6d1b005433cdafea4d37bafcf53080afb45c168af9968e01af7e75006af6389f23af48a499faf2dc1037af12e0e97aef80dad4aedd4494faec283600aea7c1be9ae8d02876ae724ddd2ae579a7e2ae3ce8668ae223b37eae078a5b9adecdd10dadd232561adb78975aad9cef427ad825b2c8) else (if b < 114 then 0xb42b78b08b40ffd7c1b3f4886f0b3d910236b3bd9fafcb3a238bd2b386d9f4ab36b7dd0cb3501c78eb334bb3d3b3195f413b2fe08ca0b2e2b146eb2c75d09eb2ac02523b290ace22b27558b60b25a02e69b23eab130b22353e31b20804e43b1ecc1f30b1d18a863b1b656eb5b19b2919fb17ffbaa1b164d1f93b149abdf3b12e8bf90b11373e5db0f861429b0dd4f926 else 0xb7a2e4270b786f9925b76b12c59b74f25069b7333d465b7175c2f9b6fb8224cb6dfa5a73b6c3c337fb6a7edf3eb68c253a9b6705e06ab6549355bb638ca9ebb61d07873b60140a18b5e577527b5c9b1131b5adf6dc3b5923e5fdb57686f67b55adc80db53f336b5b5238b359b507eab2eb4ec4d1e0b4d0b42c0b4b5210ffb4999203fb47e05140b4627a4a3b446f6fbf)) else (if b < 117 then (if b < 116 then 0xbb278f5febb0b1c621baeeb2753bad2504c9bab5f0572ba9994cc9ba7d424dcba60f64f9ba44b4020ba2875101ba0c36efdb9f00168cb9d3cdaadb9b79e522b99b77872b97f542d9b96338edbb9471cea8b92b00e3fb90eedd47b8f2e0561b8d6d5943b8bacb85db89ec6595b882c5d6ab866c197db84abfa46b82ec4840b812c7e7cb7f6cd9dfb7dad0be0b7beda2ef else 0xbec184db9bea46b0f2be8754562be6a455efbe4d3d91abe3035858be1330ef3bdf62f035bdd92c810bdbc2f94dbd9f36901bd82445c1bd65546f8bd486d873bd2b91ab1bd0eb05b6bcf1d4d4ebcd503ccbbcb837e8fbc9b6eb15bc7ead302bc61f2f9bbc453c1d3bc288ac23bc0bd7a58bbef2e590bbd29163bbbb5feae8bb9979cedbb7cfdbe4bb607e97ebb44040df) else (if b < 118 then 0xc26ac5860c24d37ee0c22fad82fc212267acc1f4a7a31c1d7309ddc1b9b98cec19c4ce44c17ee49e8c16180849c14428d62c126ce869c10975c0cc0ec1f419c0cec830fc0b175a08c0942d37ec076f56a7c059c8f6ec03c9b4f2c01f6d006c0023dce6bfe50f902bfc7e9481bfaacb0c5bf8dae6ebbf708aa07bf536873fbf363dcd6bf190ef7fbefbdee6fbedeac36d else 0xc5ecdc709c5e65054cc5c8610f8c5aa74200c58c8bd09c56ea683cc550cf7ebc532fedbac5153381ec4f7675adc4d99e2b1c4bbd539bc49e09462c4803a8abc462773f9c444bac2cc42701623c4094d751c3eba11eac3cdfd27ec3b05e1c5c392be33ec3751ad8cc35778666c339d3f2bc31c3be7cc2fea750dc2e1121bac2c37d47cc2a5ec230c28858957)))))))
def anchorCenter (k : ℕ) : ℕ := (centerBlock (k/32) >>> (36*(k % 32))) % 2^36
def center (i : ℕ) : ℤ :=
  let k := i/32
  let t := i % 32
  let n := max 1 (min 32 (121767-32*k))
  (((n-t)*anchorCenter k+t*anchorCenter (k+1))/n : ℕ)
def longRad (i : ℕ) : ℤ := (xAt i / 43573 : ℕ)+1
def shortRad (i : ℕ) : ℤ := (xAt i / 87962 : ℕ)+2
def midpoint (i : ℕ) : ℤ := (xAt i / 4 : ℕ)
def longBounds : Bounds := fun i _ =>
  ((center i-longRad i)*DD,(center i+longRad i)*DD)
def shortBounds : Bounds := fun i _ =>
  ((midpoint i-center i-shortRad i)*SD,(midpoint i-center i+shortRad i)*SD)
def lowWhole (i : ℕ) := midpoint i-longRad i-shortRad i
def highWhole (i : ℕ) := midpoint i+longRad i+shortRad i
theorem combinedLo (i : ℕ) (c : Fin 4) :
    (combine longBounds shortBounds i c).1 = lowWhole i*DEN := by
  dsimp only [combine,longBounds,shortBounds,lowWhole,DEN]
  ring
theorem combinedHi (i : ℕ) (c : Fin 4) :
    (combine longBounds shortBounds i c).2 = highWhole i*DEN+11*logHi i*86822723*PP*SD := by
  dsimp only [combine,longBounds,shortBounds,highWhole,DEN]
  ring

-- The inequality takes its node data as arguments, so unfolding it never exposes the
-- node tables to the kernel.
def quickLe (a b : ℤ) : Bool := decide (a ≤ b)

theorem quickLe_sound {a b : ℤ} (h : quickLe a b = true) : a ≤ b := of_decide_eq_true h

def gapOk (u v lw hw k : ℤ) : Bool :=
  quickLe (840*k*max ((v-4*lw)*PP) ((4*hw-u)*PP+44*k)) (4*u*PP*PP)

def quickPoint (i : ℕ) : Bool :=
  gapOk (xAt i) (xAt (i+1)) (lowWhole i) (highWhole (i+1)) (logHi (i+1))

theorem den_eq : DEN = 86822723*PP*PP*SD := by
  unfold DEN DD PP
  ring

theorem gapOk_sound {u v lw hw k : ℤ} (ok : gapOk u v lw hw k = true) :
    840*k*max ((v-4*lw)*PP) ((4*hw-u)*PP+44*k) ≤ 4*u*PP*PP := by
  exact quickLe_sound ok

theorem gapOk_of {u v lw hw k : ℤ} (h : 840*k*max ((v-4*lw)*PP) ((4*hw-u)*PP+44*k) ≤ 4*u*PP*PP) :
    gapOk u v lw hw k = true := by
  unfold gapOk
  exact decide_eq_true h

theorem gap_scale {u v k lw hw : ℤ} (ok : 840*k*max ((v-4*lw)*PP) ((4*hw-u)*PP+44*k) ≤ 4*u*PP*PP) :
    840*k*max (v*DEN-4*(lw*DEN)) (4*(hw*DEN+11*k*86822723*PP*SD)-u*DEN) ≤ 4*u*PP*DEN := by
  have s : (0:ℤ) < 86822723*PP*SD := by unfold PP SD; norm_num
  have e1 : v*DEN-4*(lw*DEN) = ((v-4*lw)*PP)*(86822723*PP*SD) := by rw [den_eq]; ring
  have e2 : 4*(hw*DEN+11*k*86822723*PP*SD)-u*DEN = ((4*hw-u)*PP+44*k)*(86822723*PP*SD) := by
    rw [den_eq]; ring
  have e3 : 4*u*PP*DEN = (4*u*PP*PP)*(86822723*PP*SD) := by rw [den_eq]; ring
  rw [e1,e2,e3,← max_mul_of_nonneg _ _ s.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ok s.le

theorem quick_sound (i : ℕ) (c : Fin 4) (ok : quickPoint i=true) :
    compare (combine longBounds shortBounds) i c=true := by
  have h := gap_scale (gapOk_sound ok)
  unfold compare
  rw [decide_eq_true_eq]
  rw [combinedLo,combinedHi]
  exact h

end ModEightGridBridge
end

noncomputable section
namespace ModEightGridBridge

-- A walk over consecutive nodes. Anchors advance by one micro-anchor step and the
-- stored centers shift by one block, so a node needs no table lookup of its own.
structure Geo where
  m : ℕ
  A : ℕ
  kc : ℕ
  c0 : ℕ
  c1 : ℕ

def geoNext (i : ℕ) (g : Geo) : Geo :=
  if g.m < j i / 256 then
    if g.kc < i/32 then Geo.mk (g.m+1) (ModThreeMicroAnchor.next g.A) (g.kc+1) g.c1 (anchorCenter (g.kc+2))
    else Geo.mk (g.m+1) (ModThreeMicroAnchor.next g.A) g.kc g.c0 g.c1
  else
    if g.kc < i/32 then Geo.mk g.m g.A (g.kc+1) g.c1 (anchorCenter (g.kc+2))
    else Geo.mk g.m g.A g.kc g.c0 g.c1

def geoOk (i : ℕ) (g : Geo) : Bool := (g.m == j i / 256) && (g.kc == i/32)

def xOf (A r : ℕ) : ℕ := (A/2^49*(2*524288^2+2*524288*r+r^2)/2^70)*1048577/1048576

def cOf (i c0 c1 : ℕ) : ℕ :=
  let t := i % 32
  let n := max 1 (min 32 (121767-32*(i/32)))
  ((n-t)*c0+t*c1)/n

def geoInit (i : ℕ) : Geo :=
  Geo.mk (j i / 256) (ModThreeAnchorCheckpoints.anchor (j i / 256)) (i/32)
    (anchorCenter (i/32)) (anchorCenter (i/32+1))

def GeoInv (g : Geo) : Prop :=
  g.A = ModThreeMicroAnchor.bound g.m ∧ g.c0 = anchorCenter g.kc ∧ g.c1 = anchorCenter (g.kc+1)

theorem geoInit_inv {i : ℕ} (h : i ≤ 121767) : GeoInv (geoInit i) :=
  ⟨ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega), rfl, rfl⟩

theorem geoNext_inv {g : Geo} (h : GeoInv g) (i : ℕ) : GeoInv (geoNext i g) := by
  obtain ⟨hA,h0,h1⟩ := h
  have hn : ModThreeMicroAnchor.next g.A = ModThreeMicroAnchor.bound (g.m+1) := by
    rw [hA]
    rfl
  unfold geoNext
  split
  · split
    · exact ⟨hn,h1,rfl⟩
    · exact ⟨hn,h0,h1⟩
  · split
    · exact ⟨hA,h1,rfl⟩
    · exact ⟨hA,h0,h1⟩

theorem geoX_eq {g : Geo} (h : GeoInv g) {i : ℕ} (ok : geoOk i g = true) (hi : i ≤ 121767) :
    xOf g.A (j i % 256) = xAt i := by
  simp only [geoOk,Bool.and_eq_true,beq_iff_eq] at ok
  rw [h.1,ok.1,← ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega)]
  rfl

theorem geoC_eq {g : Geo} (h : GeoInv g) {i : ℕ} (ok : geoOk i g = true) :
    (cOf i g.c0 g.c1 : ℤ) = center i := by
  simp only [geoOk,Bool.and_eq_true,beq_iff_eq] at ok
  rw [h.2.1,h.2.2,ok.2]
  rfl

structure Walk (σ : Type) where
  g : Geo
  e : σ
  ok : Bool

def wstep {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (i : ℕ) (s : Walk σ) : Walk σ :=
  if 121768 ≤ i then Walk.mk s.g s.e s.ok else
    let g := geoNext i s.g
    let p := f i g s.e
    Walk.mk g p.1 (s.ok && geoOk i g && p.2)

def wrun {σ : Type} (f : ℕ → Geo → σ → σ × Bool) : ℕ → ℕ → Walk σ → Walk σ
  | 0,i,s => wstep f i s
  | h+1,i,s =>
    let u := wrun f h i s
    if u.ok then wrun f h (i+2^h) u else u

theorem wrun_sound {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (I : σ → Prop) (Good : ℕ → Prop)
    (hf : ∀ i g e, GeoInv g → geoOk i g = true → i ≤ 121767 → I e → (f i g e).2 = true →
      I (f i g e).1 ∧ Good i) :
    ∀ (h i : ℕ) (s : Walk σ), GeoInv s.g → I s.e → (wrun f h i s).ok = true →
      GeoInv (wrun f h i s).g ∧ I (wrun f h i s).e ∧
        ∀ p, i ≤ p → p < i+2^h → p ≤ 121767 → Good p := by
  intro h
  induction h with
  | zero =>
    intro i s hg he ok
    change (wstep f i s).ok = true at ok
    change GeoInv (wstep f i s).g ∧ I (wstep f i s).e ∧ _
    unfold wstep at ok ⊢
    by_cases big : 121768 ≤ i
    · simp only [big,↓reduceIte] at ok ⊢
      exact ⟨hg,he,fun p lo hi cap => by omega⟩
    · simp only [big,↓reduceIte,Bool.and_eq_true] at ok ⊢
      obtain ⟨⟨_,gok⟩,pok⟩ := ok
      have hg' := geoNext_inv hg i
      obtain ⟨he',good⟩ := hf i _ _ hg' gok (by omega) he pok
      refine ⟨hg',he',fun p lo hi cap => ?_⟩
      have : p = i := by simp only [pow_zero] at hi; omega
      subst this
      exact good
  | succ h ih =>
    intro i s hg he ok
    change (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).ok = true at ok
    change GeoInv (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).g ∧
      I (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).e ∧ _
    dsimp only at ok ⊢
    by_cases hu : (wrun f h i s).ok = true
    · simp only [hu,↓reduceIte] at ok ⊢
      obtain ⟨g1,e1,good1⟩ := ih i s hg he hu
      obtain ⟨g2,e2,good2⟩ := ih (i+2^h) _ g1 e1 ok
      refine ⟨g2,e2,fun p lo hi cap => ?_⟩
      by_cases lt : p < i+2^h
      · exact good1 p lo lt cap
      · exact good2 p (by omega) (by rw [pow_succ] at hi; omega) cap
    · simp only [hu,Bool.false_eq_true,↓reduceIte] at ok

theorem walk_all {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (I : σ → Prop) (Good : ℕ → Prop)
    (hf : ∀ i g e, GeoInv g → geoOk i g = true → i ≤ 121767 → I e → (f i g e).2 = true →
      I (f i g e).1 ∧ Good i)
    (init : ℕ → σ) (hinit : ∀ T < 119, I (init (1024*T)))
    (tiles : ∀ T < 119, (wrun f 10 (1024*T) (Walk.mk (geoInit (1024*T)) (init (1024*T)) true)).ok = true)
    (i : ℕ) (hi : i ≤ 121767) : Good i := by
  have hT : i/1024 < 119 := by omega
  have r := wrun_sound f I Good hf 10 (1024*(i/1024)) _ (geoInit_inv (by omega))
    (hinit _ hT) (tiles _ hT)
  exact r.2.2 i (by omega) (by change i < 1024*(i/1024)+1024; omega) hi

def logN (i : ℕ) : ℕ := (512*j i+257)*2^28

theorem logHi_nat (i : ℕ) : logHi i = (logN i : ℤ) := by
  unfold logHi logN
  push_cast
  ring

def fastQuickP (P u v k : ℕ) : Bool :=
  let lw := u/4-(u/43573+1)-(u/87962+2)
  let hw := v/4+(v/43573+1)+(v/87962+2)
  Nat.ble (840*k*((v-4*lw)*P)) (4*u*(P*P)) && Nat.ble (840*k*((4*hw-u)*P+44*k)) (4*u*(P*P))

def fastQuick (u v k : ℕ) : Bool := fastQuickP (2^56) u v k

theorem fastQuickP_sound {P u v k : ℕ} (mono : u ≤ v) (big : 7000000000 ≤ u)
    (ok : fastQuickP P u v k = true) :
    840*(k:ℤ)*max (((v:ℤ)-4*((u/4-(u/43573+1)-(u/87962+2) : ℕ) : ℤ))*(P:ℤ))
      ((4*((v/4+(v/43573+1)+(v/87962+2) : ℕ) : ℤ)-(u:ℤ))*(P:ℤ)+44*(k:ℤ)) ≤
      4*(u:ℤ)*(P:ℤ)*(P:ℤ) := by
  simp only [fastQuickP,Bool.and_eq_true,Nat.ble_eq] at ok
  have f2 : 4*(u/4-(u/43573+1)-(u/87962+2)) ≤ v := by omega
  have f3 : u ≤ 4*(v/4+(v/43573+1)+(v/87962+2)) := by omega
  generalize u/4-(u/43573+1)-(u/87962+2) = lw at ok f2 ⊢
  generalize v/4+(v/43573+1)+(v/87962+2) = hw at ok f3 ⊢
  obtain ⟨o1,o2⟩ := ok
  have z1 : ((840*k*((v-4*lw)*P) : ℕ) : ℤ) ≤ ((4*u*(P*P) : ℕ) : ℤ) := by exact_mod_cast o1
  have z2 : ((840*k*((4*hw-u)*P+44*k) : ℕ) : ℤ) ≤ ((4*u*(P*P) : ℕ) : ℤ) := by exact_mod_cast o2
  push_cast [Nat.cast_sub f2,Nat.cast_sub f3] at z1 z2
  rw [mul_max_of_nonneg _ _ (by positivity),max_le_iff]
  constructor
  · linarith
  · linarith

theorem fastQuick_sound {p : ℕ} (hp : p < 121767)
    (ok : fastQuick (xAt p) (xAt (p+1)) (logN (p+1)) = true) : quickPoint p = true := by
  have dom := domain p (by omega)
  have mono := (geometry p hp).1
  have main := fastQuickP_sound mono dom.1 ok
  have f1 : xAt p/43573+1+(xAt p/87962+2) ≤ xAt p/4 := by omega
  have e1 : lowWhole p = ((xAt p/4-(xAt p/43573+1)-(xAt p/87962+2) : ℕ) : ℤ) := by
    unfold lowWhole midpoint longRad shortRad
    push_cast [Nat.cast_sub (show xAt p/87962+2 ≤ xAt p/4-(xAt p/43573+1) by omega),
      Nat.cast_sub (show xAt p/43573+1 ≤ xAt p/4 by omega)]
    ring
  have e2 : highWhole (p+1) = ((xAt (p+1)/4+(xAt (p+1)/43573+1)+(xAt (p+1)/87962+2) : ℕ) : ℤ) := by
    unfold highWhole midpoint longRad shortRad
    push_cast
    ring
  have pp : PP = ((2^56 : ℕ) : ℤ) := by norm_num [PP]
  apply gapOk_of
  rw [logHi_nat,e1,e2,pp]
  exact main

-- Kernel-facing copies with explicit Nat operations; each equals its counterpart by rfl.
def jmodR (i : ℕ) : ℕ := Nat.mod (Nat.add 11955180 (Nat.mul 16 i)) 256
theorem jmodR_eq : jmodR = fun i => j i % 256 := rfl

def xOfR (A r : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.div (Nat.mul (Nat.div A 562949953421312)
    (Nat.add (Nat.add 549755813888 (Nat.mul 1048576 r)) (Nat.pow r 2))) 1180591620717411303424)
    1048577) 1048576
theorem xOfR_eq : xOfR = xOf := rfl

def logNR (i : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 512 (Nat.add 11955180 (Nat.mul 16 i))) 257) 268435456
theorem logNR_eq : logNR = logN := rfl

def fastQuickR (u v k : ℕ) : Bool :=
  let lw := Nat.sub (Nat.sub (Nat.div u 4) (Nat.add (Nat.div u 43573) 1)) (Nat.add (Nat.div u 87962) 2)
  let hw := Nat.add (Nat.add (Nat.div v 4) (Nat.add (Nat.div v 43573) 1)) (Nat.add (Nat.div v 87962) 2)
  let rhs := Nat.mul (Nat.mul 4 u) 5192296858534827628530496329220096
  Nat.ble (Nat.mul (Nat.mul 840 k) (Nat.mul (Nat.sub v (Nat.mul 4 lw)) 72057594037927936)) rhs &&
    Nat.ble (Nat.mul (Nat.mul 840 k)
      (Nat.add (Nat.mul (Nat.sub (Nat.mul 4 hw) u) 72057594037927936) (Nat.mul 44 k))) rhs
theorem fastQuickR_eq : fastQuickR = fastQuick := rfl

def quickF (i : ℕ) (g : Geo) (e : ℕ × ℕ) : (ℕ × ℕ) × Bool :=
  let x := xOfR g.A (jmodR i)
  ((i,x), if i = 0 then true else (e.1+1 == i) && fastQuickR e.2 x (logNR i))

def quickInit (i : ℕ) : ℕ × ℕ := (i-1,xAt (i-1))

def quickTile (T : ℕ) : Bool :=
  (wrun quickF 10 (1024*T) (Walk.mk (geoInit (1024*T)) (quickInit (1024*T)) true)).ok

theorem quickF_sound (i : ℕ) (g : Geo) (e : ℕ × ℕ) (hg : GeoInv g) (go : geoOk i g = true)
    (hi : i ≤ 121767) (he : e.1 ≤ 121767 ∧ e.2 = xAt e.1) (ok : (quickF i g e).2 = true) :
    ((quickF i g e).1.1 ≤ 121767 ∧ (quickF i g e).1.2 = xAt (quickF i g e).1.1) ∧
      ∀ p, p+1 = i → quickPoint p = true := by
  have hx := geoX_eq hg go hi
  simp only [quickF,jmodR_eq,xOfR_eq,fastQuickR_eq,logNR_eq] at ok ⊢
  refine ⟨⟨hi,hx⟩,fun p hp => ?_⟩
  have nz : i ≠ 0 := by omega
  simp only [nz,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨o1,o2⟩ := ok
  have ep : e.1 = p := by omega
  rw [he.2,ep,hx,← hp] at o2
  exact fastQuick_sound (by omega) o2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q0 : PLift (quickTile 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q1 : PLift (quickTile 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q2 : PLift (quickTile 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q3 : PLift (quickTile 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q4 : PLift (quickTile 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q5 : PLift (quickTile 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q6 : PLift (quickTile 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q7 : PLift (quickTile 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q8 : PLift (quickTile 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q9 : PLift (quickTile 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q10 : PLift (quickTile 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q11 : PLift (quickTile 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q12 : PLift (quickTile 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q13 : PLift (quickTile 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q14 : PLift (quickTile 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q15 : PLift (quickTile 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q16 : PLift (quickTile 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q17 : PLift (quickTile 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q18 : PLift (quickTile 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q19 : PLift (quickTile 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q20 : PLift (quickTile 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q21 : PLift (quickTile 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q22 : PLift (quickTile 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q23 : PLift (quickTile 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q24 : PLift (quickTile 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q25 : PLift (quickTile 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q26 : PLift (quickTile 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q27 : PLift (quickTile 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q28 : PLift (quickTile 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q29 : PLift (quickTile 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q30 : PLift (quickTile 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q31 : PLift (quickTile 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q32 : PLift (quickTile 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q33 : PLift (quickTile 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q34 : PLift (quickTile 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q35 : PLift (quickTile 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q36 : PLift (quickTile 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q37 : PLift (quickTile 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q38 : PLift (quickTile 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q39 : PLift (quickTile 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q40 : PLift (quickTile 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q41 : PLift (quickTile 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q42 : PLift (quickTile 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q43 : PLift (quickTile 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q44 : PLift (quickTile 44=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q45 : PLift (quickTile 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q46 : PLift (quickTile 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q47 : PLift (quickTile 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q48 : PLift (quickTile 48=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q49 : PLift (quickTile 49=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q50 : PLift (quickTile 50=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q51 : PLift (quickTile 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q52 : PLift (quickTile 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q53 : PLift (quickTile 53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q54 : PLift (quickTile 54=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q55 : PLift (quickTile 55=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q56 : PLift (quickTile 56=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q57 : PLift (quickTile 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q58 : PLift (quickTile 58=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q59 : PLift (quickTile 59=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q60 : PLift (quickTile 60=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q61 : PLift (quickTile 61=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q62 : PLift (quickTile 62=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q63 : PLift (quickTile 63=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q64 : PLift (quickTile 64=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q65 : PLift (quickTile 65=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q66 : PLift (quickTile 66=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q67 : PLift (quickTile 67=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q68 : PLift (quickTile 68=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q69 : PLift (quickTile 69=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q70 : PLift (quickTile 70=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q71 : PLift (quickTile 71=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q72 : PLift (quickTile 72=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q73 : PLift (quickTile 73=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q74 : PLift (quickTile 74=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q75 : PLift (quickTile 75=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q76 : PLift (quickTile 76=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q77 : PLift (quickTile 77=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q78 : PLift (quickTile 78=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q79 : PLift (quickTile 79=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q80 : PLift (quickTile 80=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q81 : PLift (quickTile 81=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q82 : PLift (quickTile 82=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q83 : PLift (quickTile 83=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q84 : PLift (quickTile 84=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q85 : PLift (quickTile 85=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q86 : PLift (quickTile 86=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q87 : PLift (quickTile 87=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q88 : PLift (quickTile 88=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q89 : PLift (quickTile 89=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q90 : PLift (quickTile 90=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q91 : PLift (quickTile 91=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q92 : PLift (quickTile 92=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q93 : PLift (quickTile 93=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q94 : PLift (quickTile 94=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q95 : PLift (quickTile 95=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q96 : PLift (quickTile 96=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q97 : PLift (quickTile 97=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q98 : PLift (quickTile 98=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q99 : PLift (quickTile 99=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q100 : PLift (quickTile 100=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q101 : PLift (quickTile 101=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q102 : PLift (quickTile 102=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q103 : PLift (quickTile 103=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q104 : PLift (quickTile 104=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q105 : PLift (quickTile 105=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q106 : PLift (quickTile 106=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q107 : PLift (quickTile 107=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q108 : PLift (quickTile 108=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q109 : PLift (quickTile 109=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q110 : PLift (quickTile 110=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q111 : PLift (quickTile 111=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q112 : PLift (quickTile 112=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q113 : PLift (quickTile 113=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q114 : PLift (quickTile 114=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q115 : PLift (quickTile 115=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q116 : PLift (quickTile 116=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q117 : PLift (quickTile 117=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q118 : PLift (quickTile 118=true) := ⟨by decide +kernel⟩
theorem quick_checked (b : ℕ) (hb : b < 119) : quickTile b = true := by
  interval_cases b
  exacts [q0.down,q1.down,q2.down,q3.down,q4.down,q5.down,q6.down,q7.down,q8.down,q9.down,q10.down,q11.down,q12.down,q13.down,q14.down,q15.down,q16.down,q17.down,q18.down,q19.down,q20.down,q21.down,q22.down,q23.down,q24.down,q25.down,q26.down,q27.down,q28.down,q29.down,q30.down,q31.down,q32.down,q33.down,q34.down,q35.down,q36.down,q37.down,q38.down,q39.down,q40.down,q41.down,q42.down,q43.down,q44.down,q45.down,q46.down,q47.down,q48.down,q49.down,q50.down,q51.down,q52.down,q53.down,q54.down,q55.down,q56.down,q57.down,q58.down,q59.down,q60.down,q61.down,q62.down,q63.down,q64.down,q65.down,q66.down,q67.down,q68.down,q69.down,q70.down,q71.down,q72.down,q73.down,q74.down,q75.down,q76.down,q77.down,q78.down,q79.down,q80.down,q81.down,q82.down,q83.down,q84.down,q85.down,q86.down,q87.down,q88.down,q89.down,q90.down,q91.down,q92.down,q93.down,q94.down,q95.down,q96.down,q97.down,q98.down,q99.down,q100.down,q101.down,q102.down,q103.down,q104.down,q105.down,q106.down,q107.down,q108.down,q109.down,q110.down,q111.down,q112.down,q113.down,q114.down,q115.down,q116.down,q117.down,q118.down]

theorem quick_all {p : ℕ} (hp : p < 121767) : quickPoint p = true :=
  walk_all quickF (fun e => e.1 ≤ 121767 ∧ e.2 = xAt e.1) (fun i => ∀ p, p+1 = i → quickPoint p = true)
    quickF_sound quickInit (fun _ _ => ⟨by unfold quickInit; omega,rfl⟩) quick_checked (p+1) (by omega) p rfl

theorem compact_point {i : ℕ} (h : i < 121767) (c : Fin 4) :
    compare (combine longBounds shortBounds) i c=true :=
  quick_sound i c (quick_all h)

def NodeBoundsInput : Prop := ∀ i, i≤121767 → ∀ c : Fin 4,
  (((combine longBounds shortBounds i c).1:ℤ):ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i) ∧
  (DEN:ℝ)*psi (residue c) (xAt i) ≤ (((combine longBounds shortBounds i c).2:ℤ):ℝ)

theorem compact_middle (nodes : NodeBoundsInput) (c : Fin 4) {x : ℕ}
    (lo : 8000000000 ≤ x) (hi : x ≤ 328800000000) :
    |psi (residue c) x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  obtain ⟨i,h,ux,xv⟩ := covered x lo hi
  exact compare_sound c h (nodes i (by omega) c).1 (nodes _ h c).2 (compact_point h c) ux xv
end ModEightGridBridge
end

noncomputable section
namespace ModEightGridBridge
open Finset
theorem encloses {old new : Bounds} (ok : ∀ i, i≤121767 → ∀ c,
    (new i c).1 ≤ (old i c).1 ∧ (old i c).2 ≤ (new i c).2)
    (i : ℕ) (hi : i≤121767) (c : Fin 4) {v : ℝ}
    (h : ((old i c).1:ℝ) ≤ v ∧ v ≤ ((old i c).2:ℝ)) :
    ((new i c).1:ℝ) ≤ v ∧ v ≤ ((new i c).2:ℝ) := by
  obtain ⟨l,u⟩ := ok i hi c
  exact ⟨(Int.cast_le.mpr l).trans h.1,h.2.trans (Int.cast_le.mpr u)⟩

theorem node_le_last {i : ℕ} (h : i≤121767) : xAt i ≤ xAt 121767 := by
  have step (n : ℕ) (hn : i≤n) : n≤121767 → xAt i ≤ xAt n := by
    induction hn with
    | refl => exact fun _ => le_rfl
    | step hn ih =>
      intro cap
      exact (ih (by omega)).trans (geometry _ (by omega)).1
  exact step _ h le_rfl

end ModEightGridBridge
end

noncomputable section
namespace ModEightGridMerge
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments
open ModEightGridMoments

def pack (n : ℕ) (f : ℕ → ℕ) := word (2^96) n f
def biasWord (n : ℕ) := (1 <<< 94)*ModEightGridMoments.ones n

theorem bias_eq (n : ℕ) : biasWord n=pack n (fun _ => 2^94) := by
  have h := ModThreeSampleWords.unit_eq n
  change ModEightGridMoments.ones n=word (2^96) n (fun _ => 1) at h
  rw [biasWord,h,Nat.one_shiftLeft]
  simp only [pack,word,Finset.mul_sum,one_mul]

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f+pack n g=pack n (fun i => f i+g i) := by
  simp [pack,word,add_mul,Finset.sum_add_distrib]

theorem lane_signed (n i : ℕ) (hi : i<n) (a b c d e f g : ℕ → ℕ)
    (bound : ∀ t<n, a t<2^91 ∧ b t<2^91 ∧ c t<2^91 ∧ d t<2^91 ∧ e t<2^91 ∧ f t<2^91 ∧ g t<2^91) :
    let w := biasWord n+pack n a+pack n c+pack n e+pack n g-(pack n b+pack n d+pack n f)
    (lane 96 i w:ℤ)-2^94 =
      (a i:ℤ)+c i+e i+g i-b i-d i-f i := by
  let pos := fun t => 2^94+a t+c t+e t+g t
  let neg := fun t => b t+d t+f t
  let diff := fun t => pos t-neg t
  have safe (t : ℕ) (ht : t<n) : neg t ≤ pos t ∧ diff t < 2^96 := by
    obtain ⟨_,hb,_,hd,_,hf,_⟩ := bound t ht
    have more := bound t ht
    dsimp only [neg,pos,diff]
    omega
  have wordEq : pack n pos-pack n neg=pack n diff := by
    apply Nat.sub_eq_of_eq_add
    rw [pack_add]
    unfold pack word
    apply sum_congr rfl
    intro t ht
    exact congrArg (· * (2^96)^t) (Nat.sub_add_cancel (safe t (mem_range.mp ht)).1).symm
  have raw : biasWord n+pack n a+pack n c+pack n e+pack n g-(pack n b+pack n d+pack n f) =
      pack n diff := by
    rw [bias_eq]
    simp only [pack_add]
    exact wordEq
  dsimp only
  rw [raw,pack,lane_word _ _ _ (fun t ht => (safe t ht).2) hi]
  change ((pos i-neg i:ℕ):ℤ)-2^94=_
  rw [Int.ofNat_sub (safe i hi).1]
  simp only [pos,neg,Int.natCast_add,Int.natCast_pow]
  omega

theorem bounded_at (F : ℕ→ℕ) (k n top : ℕ) (h : n≤top) (fit : upperScore F k top<2^91) :
    lowerScore F k n<2^91 ∧ upperScore F k n<2^91 := by
  have grow (G : ℕ→ℕ) {i j : ℕ} (h : i≤j) : total G i ≤ total G j :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; exact Nat.zero_le _)
  have cnt := grow F h
  have wt := grow (fun i => i*F i) h
  have trunc := grow (fun i => i*F i) ((Nat.sub_le n k).trans h)
  change moment F n ≤ moment F top at wt
  change moment F (n-k) ≤ moment F top at trunc
  dsimp only [lowerScore,upperScore] at fit ⊢
  constructor
  · apply lt_of_le_of_lt _ fit
    apply Nat.mul_le_mul_right
    apply (Nat.sub_le ..).trans
    exact Nat.mul_le_mul_left 4096 (trunc.trans (Nat.le_add_right ..))
  · apply lt_of_le_of_lt _ fit
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (Nat.add_le_add wt (Nat.mul_le_mul_left k cnt)))
end ModEightGridMerge
end

noncomputable section
namespace ModTenFiniteBridge
open Finset ModFiveGridBridge ModThreeLogShort ModThreeLogSplit
open ModThreeLogMass (shortMass largeMass)

def psi10 (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 10 = a % 10, ArithmeticFunction.vonMangoldt n

theorem psi10_mono (a : ℕ) : Monotone (psi10 a) := by
  intro y z yz
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem adjacent10 {a u x v : ℕ} {lo hi L : ℝ} (ux : u ≤ x) (xv : x ≤ v) (one : 1 < u)
    (logCap : Real.log v ≤ L) (low : lo ≤ psi10 a u) (high : psi10 a v ≤ hi)
    (left : (v:ℝ)/4-lo ≤ (u:ℝ)/(840*L)) (right : hi-(u:ℝ)/4 ≤ (u:ℝ)/(840*L)) :
    |psi10 a x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  have ux' : (u:ℝ) ≤ x := by exact_mod_cast ux
  have xv' : (x:ℝ) ≤ v := by exact_mod_cast xv
  have xp : (1:ℝ) < x := by exact_mod_cast one.trans_le ux
  have lp := Real.log_pos xp
  have xl := (Real.log_le_log (by linarith : (0:ℝ)<x) xv').trans logCap
  have bud : (u:ℝ)/(840*L) ≤ (x:ℝ)/(840*Real.log x) := by gcongr
  exact abs_le.mpr ⟨by linarith only [left.trans bud, low.trans (psi10_mono a ux), xv'],
    by linarith only [right.trans bud, (psi10_mono a xv).trans high, ux']⟩


def ModTenTailInput : Prop := ∀ a n : ℕ, a.Coprime 10 → 306700000000 ≤ n →
  |psi10 a n - (n:ℝ)/4| ≤ (n:ℝ)/(840*Real.log n)

theorem mass_bounds (b a x : ℕ) (odd : a % 2 = 1) (same : b % 5 = a % 5)
    (h1 : 1 ≤ x) (hx : x ≤ 700000000000) :
    let s := prefixMass (shortMass 16000000) b x + prefixMass (largeMass 16000000) b x
    s ≤ psi10 a x ∧ psi10 a x ≤ s+11*Real.log x := by
  let F := (range (x+1)).filter (fun n => n % 5 = b % 5)
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel 16000000 (by decide)
  have rough (n : ℕ) (hn : n ∈ F) :
      shortMass 16000000 n + largeMass 16000000 n =
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
    have nx := mem_range.mp (mem_filter.mp hn).1
    have eq := hs n (by omega)
    rw [short_expansion _ (by decide) V hV n (by omega)] at eq
    exact eq.symm
  have sub : (range (x+1)).filter (fun n => n % 10 = a % 10) ⊆ F := by
    intro n hn
    obtain ⟨hr,hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr, by omega⟩
  constructor
  · change (∑ n ∈ F, _) + (∑ n ∈ F, _) ≤ _
    rw [←sum_add_distrib]
    have eq : psi10 a x = ∑ n ∈ F, if n % 10 = a % 10 then ArithmeticFunction.vonMangoldt n else 0 := by
      rw [←sum_filter]
      unfold psi10
      congr 1
      ext n
      simp only [F,mem_filter]
      constructor <;> intro h
      · exact ⟨⟨h.1, by omega⟩,h.2⟩
      · exact ⟨h.1.1,h.2⟩
    rw [eq]
    apply sum_le_sum
    intro n hn
    rw [rough n hn]
    split
    · rename_i hc
      have h2 : n.Coprime 2 := hc.of_dvd_right (by decide : 2 ∣ wheel)
      obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp h2
      have hb := (mem_filter.mp hn).2
      simp only [show n % 10 = a % 10 by omega, ite_true, le_refl]
    · split <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  · exact (sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      (ModFiveGridBridge.mass_bounds b x h1 hx).2

theorem combined10 {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (i : ℕ) (h : i≤59744) (c : Fin 4) (a10 : ℕ) (odd : a10 % 2 = 1) (same : residue c % 5 = a10 % 5) :
    ((combine l s i c).1:ℝ) ≤ (DEN:ℝ)*psi10 a10 (xAt i) ∧
    (DEN:ℝ)*psi10 a10 (xAt i) ≤ ((combine l s i c).2:ℝ) := by
  have e := domain i h
  have z := mass_bounds (residue c) a10 (xAt i) odd same (by omega) e.2
  have a := hl i h c
  have b := hs i h c
  have g := (logs i h).2
  dsimp only at a b z
  simp only [combine, DEN, logBound, DD, SD, PP, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow] at a b g ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,z.1,z.2,g]

theorem compare10 {w : Bounds} {i : ℕ} (c : Fin 4) (a : ℕ) (hi : i<59744)
    (left : ((w i c).1:ℝ) ≤ (DEN:ℝ)*psi10 a (xAt i))
    (right : (DEN:ℝ)*psi10 a (xAt (i+1)) ≤ ((w (i+1) c).2:ℝ))
    (ok : compare w i c = true) {x : ℕ} (ux : xAt i ≤ x) (xv : x ≤ xAt (i+1)) :
    |psi10 a x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  let u := xAt i
  let v := xAt (i+1)
  let K := logHi (i+1)
  let A := (w i c).1
  let B := (w (i+1) c).2
  have eq : 840*K*max ((v:ℤ)*DEN-4*A) (4*B-(u:ℤ)*DEN) ≤ 4*(u:ℤ)*PP*DEN :=
    of_decide_eq_true ok
  have kp : 0 < K := by dsimp [K,logHi]; positivity
  have cap (g : ℤ) (hg : g ≤ max ((v:ℤ)*DEN-4*A) (4*B-(u:ℤ)*DEN)) :
      840*K*g ≤ 4*(u:ℤ)*PP*DEN := (mul_le_mul_of_nonneg_left hg (by positivity)).trans eq
  have a := cap _ (le_max_left ..)
  have b := cap _ (le_max_right ..)
  have lo : (840:ℝ)*K*((v:ℝ)*DEN-4*A) ≤ 4*(u:ℝ)*PP*DEN := by exact_mod_cast a
  have up : (840:ℝ)*K*(4*B-(u:ℝ)*DEN) ≤ 4*(u:ℝ)*PP*DEN := by exact_mod_cast b
  have hu := (domain i (by omega)).1
  have pos : (0:ℝ)<K := by exact_mod_cast kp
  have lg := (logs (i+1) hi).2
  apply adjacent10 ux xv (by omega) lg (lo:= (A:ℝ)/DEN) (hi:= (B:ℝ)/DEN)
  · apply (div_le_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using left
  · apply (le_div_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using right
  all_goals
    change _ ≤ (u:ℝ)/(840*((K:ℝ)/(PP:ℝ)))
    apply (le_div_iff₀ (by dsimp only [PP]; positivity)).2
    norm_num [DEN,PP,DD,SD] at lo up ⊢
    linarith only [lo,up]


theorem finite_to_last (a x : ℕ) (ha : a < 10) (hc : a.Coprime 10)
    (lo : 8000000000 ≤ x) (hi : x ≤ 306714000710) :
    |psi10 a x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) := by
  have odd : a % 2 = 1 := by
    obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 10))
    omega
  have ex : ∃ c : Fin 4, residue c % 5 = a % 5 := by
    interval_cases a <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exfalso; revert hc; decide
  obtain ⟨c,hc5⟩ := ex
  have short5 := ModFiveGridShortAdapter.short_input_of_checked ModFiveShortTerm.words
    ModFiveGridRealAssembly.checked ModFiveGridRealAssembly.short_input
  have node (i : ℕ) (h : i ≤ 59744) := combined10 ModFiveGridLongAdapter.long_input short5 i h c a odd hc5
  have hw : ∃ i, x ≤ xAt i := ⟨59744, by rwa [kLast.down]⟩
  let n := Nat.find hw
  have hv : x ≤ xAt n := Nat.find_spec hw
  have cap : n ≤ 59744 := Nat.find_min' hw (by rwa [kLast.down])
  have hn : n ≠ 0 := by
    intro h
    rw [h,kFirst.down] at hv
    omega
  let i := n-1
  have h : i < 59744 := by dsimp [i]; omega
  have ux := Nat.le_of_lt (Nat.lt_of_not_ge (Nat.find_min hw (show i < n by dsimp [i]; omega)))
  have xv : x ≤ xAt (i+1) := by rwa [show i+1=n by dsimp [i]; omega]
  exact compare10 c a h (node i (by omega)).1 (node _ h).2 (compact_point h c) ux xv

theorem finite_mod10 (a x : ℕ) (ha : a < 10) (hc : a.Coprime 10)
    (lo : 8000000000 ≤ x) (hi : x ≤ 306700000000) :
    |psi10 a x - (x:ℝ)/4| ≤ (x:ℝ)/(840*Real.log x) :=
  finite_to_last a x ha hc lo (by omega)

end ModTenFiniteBridge
end

namespace ModEightGridBridge
open Finset
theorem target_b6f8882b_of_inputs (tail8 : TailInput) (tail10 : ModTenFiniteBridge.ModTenTailInput)
    (long8 : LongInput longBounds) (short8 : ShortInput shortBounds) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → (6 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro q a x _ _ _ he h10 h6 ha hc hx
  obtain ⟨k,hk⟩ := he
  rcases (show q = 8 ∨ q = 10 by omega) with rfl | rfl
  · rw [show Nat.totient 8=4 by decide, Nat.cast_ofNat]
    by_cases far : 328800000000 ≤ x
    · exact tail8 a x hc far
    · have ex : ∃ c : Fin 4, residue c = a := by
        interval_cases a <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exfalso; revert hc; decide
      obtain ⟨c,rfl⟩ := ex
      exact compact_middle (combined_bounds long8 short8) c hx (by omega)
  · rw [show Nat.totient 10=4 by decide, Nat.cast_ofNat]
    by_cases far : 306700000000 ≤ x
    · exact tail10 a x hc far
    · exact ModTenFiniteBridge.finite_mod10 a x ha hc hx (by omega)
end ModEightGridBridge

noncomputable section
namespace ModEightGridShortAdapter
open ModEightGridBridge ModThreePackedRank

abbrev Words := Fin 4 → ℕ → ℕ × ℕ

noncomputable def raw (words : Words) : Bounds := fun i c =>
  let w := words c (i/1024)
  ((lane 96 (i % 1024) w.1 : ℤ)-2^94, (lane 96 (i % 1024) w.2 : ℤ)-2^94)

noncomputable def join (s a b : ℕ) :=
  (a % 2^(96*s)) ||| (b <<< (96*s))

theorem lane_join (s a b j : ℕ) :
    lane 96 j (join s a b) = if j<s then lane 96 j a else lane 96 (j-s) b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : j<s <;> simp only [h,ite_true,ite_false,lane,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,join,Nat.testBit_or,Nat.testBit_shiftLeft]
  all_goals by_cases hk : k<96 <;> simp only [hk,decide_true,decide_false,Bool.false_and,Bool.true_and]
  · simp [show 96*j+k<96*s by omega,show ¬96*s≤96*j+k by omega]
  · simp [show ¬96*j+k<96*s by omega,show 96*s≤96*j+k by omega,
      show 96*j+k-96*s=96*(j-s)+k by omega]

noncomputable def pairJoin (s : ℕ) (a b : ℕ × ℕ) :=
  (join s a.1 b.1, join s a.2 b.2)

noncomputable def tree (u : ℕ) (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,b => f b
  | h+1,b => pairJoin (u*2^h) (tree u f h b) (tree u f h (b+2^h))

def pick (high : Bool) (p : ℕ × ℕ) := if high then p.2 else p.1

theorem tree_lane (u : ℕ) (f : ℕ → ℕ × ℕ) (high : Bool) (h b k t : ℕ)
    (hk : k<2^h) (ht : t<u) :
    lane 96 (u*k+t) (pick high (tree u f h b)) = lane 96 t (pick high (f (b+k))) := by
  induction h generalizing b k with
  | zero =>
    have : k=0 := by simpa using hk
    simp [this,tree]
  | succ h ih =>
    have eq (s : ℕ) (a d : ℕ × ℕ) : pick high (pairJoin s a d) = join s (pick high a) (pick high d) := by
      cases high <;> rfl
    rw [tree,eq,lane_join]
    by_cases lt : k<2^h
    · have h1 := Nat.mul_le_mul_left u (show k+1≤2^h by omega)
      rw [Nat.mul_add_one] at h1
      have e : u*k+t<u*2^h := by omega
      simp only [e,ite_true]
      exact ih b k lt
    · have h1 := Nat.mul_le_mul_left u (show 2^h≤k by omega)
      have e : ¬u*k+t<u*2^h := by omega
      simp only [e,ite_false]
      have h2 := ih (b+2^h) (k-2^h) (by rw [pow_succ] at hk; omega)
      rw [Nat.mul_sub,show b+2^h+(k-2^h)=b+k by omega] at h2
      simpa only [show u*k+t-u*2^h=u*k-u*2^h+t by omega] using h2

noncomputable def cell (q f a b n t : ℕ) : ℕ × ℕ :=
  let x := ((((q*f) >>> 70)*1048577) >>> 20)
  let c := ((n-t)*a+t*b)/n
  let mid := 19807040628566084398385987584 + (x/4)*901943132160 - c*901943132160
  let rad := (x/87962+2)*901943132160
  (mid-rad,mid+rad)

noncomputable def slot (b t : ℕ) : ℕ × ℕ :=
  let r := (236+16*t) % 256
  cell (ModThreeAnchorCheckpoints.anchor ((46699+(236+16*t)/256)+2*b)/562949953421312)
    (549755813888+1048576*r+r*r) (anchorCenter b) (anchorCenter (b+1)) (max 1 (min 32 (121767-32*b))) t

noncomputable def group (b : ℕ) : ℕ × ℕ :=
  let a := anchorCenter b
  let z := anchorCenter (b+1)
  let n := max 1 (min 32 (121767-32*b))
  let q0 := ModThreeAnchorCheckpoints.anchor (46699+2*b)/562949953421312
  let q1 := ModThreeAnchorCheckpoints.anchor (46700+2*b)/562949953421312
  let q2 := ModThreeAnchorCheckpoints.anchor (46701+2*b)/562949953421312
  let v0 := cell q0 550003333520 a z n 0
  let v1 := cell q0 550020118544 a z n 1
  let v2 := cell q1 549768396944 a z n 2
  let v3 := cell q1 549785174800 a z n 3
  let v4 := cell q1 549801953168 a z n 4
  let v5 := cell q1 549818732048 a z n 5
  let v6 := cell q1 549835511440 a z n 6
  let v7 := cell q1 549852291344 a z n 7
  let v8 := cell q1 549869071760 a z n 8
  let v9 := cell q1 549885852688 a z n 9
  let v10 := cell q1 549902634128 a z n 10
  let v11 := cell q1 549919416080 a z n 11
  let v12 := cell q1 549936198544 a z n 12
  let v13 := cell q1 549952981520 a z n 13
  let v14 := cell q1 549969765008 a z n 14
  let v15 := cell q1 549986549008 a z n 15
  let v16 := cell q1 550003333520 a z n 16
  let v17 := cell q1 550020118544 a z n 17
  let v18 := cell q2 549768396944 a z n 18
  let v19 := cell q2 549785174800 a z n 19
  let v20 := cell q2 549801953168 a z n 20
  let v21 := cell q2 549818732048 a z n 21
  let v22 := cell q2 549835511440 a z n 22
  let v23 := cell q2 549852291344 a z n 23
  let v24 := cell q2 549869071760 a z n 24
  let v25 := cell q2 549885852688 a z n 25
  let v26 := cell q2 549902634128 a z n 26
  let v27 := cell q2 549919416080 a z n 27
  let v28 := cell q2 549936198544 a z n 28
  let v29 := cell q2 549952981520 a z n 29
  let v30 := cell q2 549969765008 a z n 30
  let v31 := cell q2 549986549008 a z n 31
  (pairJoin 16 (pairJoin 8 (pairJoin 4 (pairJoin 2 (pairJoin 1 v0 v1) (pairJoin 1 v2 v3)) (pairJoin 2 (pairJoin 1 v4 v5) (pairJoin 1 v6 v7))) (pairJoin 4 (pairJoin 2 (pairJoin 1 v8 v9) (pairJoin 1 v10 v11)) (pairJoin 2 (pairJoin 1 v12 v13) (pairJoin 1 v14 v15)))) (pairJoin 8 (pairJoin 4 (pairJoin 2 (pairJoin 1 v16 v17) (pairJoin 1 v18 v19)) (pairJoin 2 (pairJoin 1 v20 v21) (pairJoin 1 v22 v23))) (pairJoin 4 (pairJoin 2 (pairJoin 1 v24 v25) (pairJoin 1 v26 v27)) (pairJoin 2 (pairJoin 1 v28 v29) (pairJoin 1 v30 v31)))))

theorem group_eq (b : ℕ) : group b = tree 1 (slot b) 5 0 := rfl

theorem slot_eq (b t : ℕ) (ht : t<32) :
    slot b t =
    let i := 32*b+t
    let x := xAt i
    let c := (center i).toNat
    let mid := 19807040628566084398385987584 + (x/4)*901943132160 - c*901943132160
    let rad := (x/87962+2)*901943132160
    (mid-rad,mid+rad) := by
  have hj : j (32*b+t) = 256*(46699+2*b)+(236+16*t) := by unfold j; ring
  have hq : (j (32*b+t))/256 = 46699+(236+16*t)/256+2*b := by omega
  have hr : (j (32*b+t)) % 256 = (236+16*t) % 256 := by omega
  simp only [slot,cell,xAt,center,hq,hr,Nat.shiftRight_eq_div_pow,
    show (32*b+t)/32=b by omega,show (32*b+t) % 32=t by omega,Int.toNat_natCast]
  simp only [Nat.pow_two]
  congr 1

noncomputable def mask := (((1 <<< 98304)-1) / (2^96-1))*2^95
def k64 : PLift (scan (fun j => mask.testBit (96*j+95)) 10 0=true) := ⟨by decide +kernel⟩

noncomputable def leWord (small large : ℕ) : Bool :=
  (small ≤ large) && (((small ||| (large-small)) &&& mask) == 0)

theorem leWord_sound {a b j : ℕ} (hj : j<1024) (ok : leWord a b=true) :
    lane 96 j a ≤ lane 96 j b := by
  obtain ⟨le,bits⟩ := Bool.and_eq_true_iff.mp ok
  have hab : a≤b := of_decide_eq_true le
  have hz : (a ||| (b-a)) &&& mask = 0 := of_decide_eq_true (by simpa using bits)
  have hh := congrArg (fun w : ℕ => w.testBit (96*j+95)) hz
  have hm := scan_sound _ 10 0 j k64.down (by omega) hj
  simp only [Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,Nat.zero_testBit,
    Bool.or_eq_false_iff] at hh
  have half (v : ℕ) (h : v.testBit (96*j+95)=false) : lane 96 j v < 2^95 := by
    have e : (lane 96 j v).testBit 95=false := by
      simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show 95<96 by decide,decide_true,Bool.true_and]
      exact h
    rw [Nat.testBit_eq_decide_div_mod_eq] at e
    have bound : lane 96 j v < 2^96 := Nat.mod_lt _ (by decide)
    norm_num at e bound ⊢
    omega
  have ha := half a hh.1
  have hd := half (b-a) hh.2
  change (a >>> _) % _ ≤ (b >>> _) % _
  simp only [lane,Nat.shiftRight_eq_div_pow] at ha hd ⊢
  have eq := @Nat.add_div a (b-a) (2^(96*j)) (by positivity)
  rw [show a+(b-a)=b by omega] at eq
  rw [eq]
  split <;> omega

noncomputable def compareWords (w : Fin 4 → ℕ × ℕ) (v : ℕ × ℕ) (n : ℕ) : Bool :=
  let d := 2^(96*n)
  let test := fun (c : Fin 4) =>
    leWord (v.1 % d) ((w c).1 % d) && leWord ((w c).2 % d) (v.2 % d)
  test 0 && test 1 && test 2 && test 3

noncomputable def reference (b : ℕ) := tree 32 group 5 (32*b)

noncomputable def checkTile (words : Words) (b : ℕ) : Bool :=
  compareWords (fun c => words c b) (reference b) (min 1024 (121768-1024*b))

theorem lane_cut {j n : ℕ} (hj : j<n) (v : ℕ) :
    lane 96 j (v % 2^(96*n)) = lane 96 j v := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : k<96
  · simp [h,show 96*j+k<96*n by omega]
  · simp [h]

theorem biased (x c : ℕ) (xc : x≤700000000000) (cx : c<2^36) (high : Bool) :
    let mid := 19807040628566084398385987584 + (x/4)*901943132160 - c*901943132160
    let rad := (x/87962+2)*901943132160
    ((lane 96 0 (pick high (mid-rad,mid+rad)):ℤ)-2^94) =
      if high then ((x/4:ℕ)-(c:ℤ)+((x/87962:ℕ)+2))*901943132160
      else ((x/4:ℕ)-(c:ℤ)-((x/87962:ℕ)+2))*901943132160 := by
  dsimp only
  cases high <;> simp only [pick,Bool.false_eq_true,ite_false,ite_true,lane,Nat.mul_zero,Nat.shiftRight_zero] <;> omega

theorem ref_lane (i : ℕ) (hi : i≤121767) (high : Bool) :
    let v := tree 32 group 5 (32*(i/1024))
    ((lane 96 (i % 1024) (pick high v) : ℤ)-2^94) =
      (if high then (shortBounds i 0).2 else (shortBounds i 0).1) := by
  let b := i/32
  let t := i % 32
  have ht : t<32 := Nat.mod_lt _ (by decide)
  have iEq : 32*b+t=i := by dsimp [b,t]; omega
  have q := tree_lane 32 group high 5 (32*(i/1024)) (i % 1024 / 32) t
    (by change i % 1024 / 32<32; omega) ht
  rw [show 32*(i % 1024 / 32)+t=i % 1024 by dsimp [t]; omega,
      show 32*(i/1024)+i % 1024 / 32=b by dsimp [b]; omega, group_eq] at q
  have p := tree_lane 1 (slot b) high 5 0 t 0 ht (by decide)
  simp only [one_mul,add_zero,zero_add] at p
  dsimp only
  rw [q,p,slot_eq b t ht,iEq]
  have cx : (center i).toNat < 2^36 := by
    let a := anchorCenter b
    let z := anchorCenter (b+1)
    have ha : a<2^36 := Nat.mod_lt _ (by decide)
    have hz : z<2^36 := Nat.mod_lt _ (by decide)
    let n := max 1 (min 32 (121767-32*b))
    have tn : t≤n := by dsimp [n,b,t]; omega
    have hn : 0<n := by dsimp [n,b]; omega
    change ((n-t)*a+t*z)/n < 2^36
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    have h1 := Nat.mul_le_mul_left (n-t) (show a≤2^36-1 by omega)
    have h2 := Nat.mul_le_mul_left t (show z≤2^36-1 by omega)
    omega
  have xc := (domain i hi).2
  have cc : (0:ℤ)≤center i := by unfold center; positivity
  have ce := Int.toNat_of_nonneg cc
  have h := biased (xAt i) (center i).toNat xc cx high
  simpa only [shortBounds,ModEightGridBridge.midpoint,shortRad,show SD=(901943132160:ℤ) by decide,ce] using h

theorem allFour (f : Fin 4 → Bool)
    (h : (f 0 && f 1 && f 2 && f 3)=true) (c : Fin 4) : f c=true := by
  simp only [Bool.and_eq_true_iff] at h
  fin_cases c
  exacts [h.1.1.1,h.1.1.2,h.1.2,h.2]

theorem decoded (w : Fin 4 → ℕ × ℕ) (v : ℕ × ℕ) (n j : ℕ) (c : Fin 4)
    (hj : j<n) (cap : j<1024) (ok : compareWords w v n=true) :
    lane 96 j v.1 ≤ lane 96 j (w c).1 ∧ lane 96 j (w c).2 ≤ lane 96 j v.2 := by
  let d := 2^(96*n)
  let f := fun (c : Fin 4) =>
    leWord (v.1 % d) ((w c).1 % d) && leWord ((w c).2 % d) (v.2 % d)
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp (allFour f ok c)
  have L := leWord_sound cap l
  have H := leWord_sound cap h
  simpa only [d,lane_cut hj] using And.intro L H

theorem transfer (w : Fin 4 → ℕ × ℕ) (v : ℕ × ℕ) (j : ℕ) (c : Fin 4) (lo hi : ℤ)
    (cmp : lane 96 j v.1 ≤ lane 96 j (w c).1 ∧ lane 96 j (w c).2 ≤ lane 96 j v.2)
    (hl : (lane 96 j (pick false v):ℤ)-2^94=lo)
    (hh : (lane 96 j (pick true v):ℤ)-2^94=hi) :
    lo≤(lane 96 j (w c).1:ℤ)-2^94 ∧ (lane 96 j (w c).2:ℤ)-2^94≤hi := by
  change (lane 96 j v.1:ℤ)-2^94=lo at hl
  change (lane 96 j v.2:ℤ)-2^94=hi at hh
  omega

theorem within_of_checked (words : Words) (checks : ∀ b<119, checkTile words b=true)
    (i : ℕ) (hi : i≤121767) (c : Fin 4) :
    (shortBounds i c).1 ≤ (raw words i c).1 ∧ (raw words i c).2 ≤ (shortBounds i c).2 := by
  let b := i/1024
  let n := min 1024 (121768-1024*b)
  have hj : i % 1024<n := by dsimp [n,b]; omega
  let w := fun c => words c b
  exact transfer w (reference b) (i % 1024) c _ _
    (decoded w (reference b) n (i % 1024) c hj (Nat.mod_lt _ (by decide)) (checks b (by dsimp [b]; omega)))
    (ref_lane i hi false) (ref_lane i hi true)

theorem short_input_of_checked (words : Words) (checks : ∀ b<119, checkTile words b=true)
    (short : ShortInput (raw words)) : ShortInput shortBounds := by
  intro i hi c
  have h := within_of_checked words checks i hi c
  exact ⟨(Int.cast_le.mpr h.1).trans (short i hi c).1,
    (short i hi c).2.trans (Int.cast_le.mpr h.2)⟩

end ModEightGridShortAdapter
end

noncomputable section
namespace ModEightGridLongData
noncomputable def rankBlock (k : Nat) : Nat := (if k < 82 then (if k < 41 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 0x5014050140501404c1204811044110400f03c0f03c0f03c0e0380d0340d0300c0300c02c0b02c0a0280902008020080200701c0701c0701c0701806018050140400c030080200802004010040100400 else 0x982509425094240902408c23088210842108421084200802007c1f07c1f07c1f0781e0781e0781d0701c0701c0701c0701c0701c0701b06c1b06c1a0681a064190601705c1605415054150541505014) else (if k < 3 then 0xdc370dc370dc360d4350d4350d4350d0340d0330cc330cc330cc320c8320c8320c4310c4300bc2f0bc2f0bc2e0b82e0b82d0b42c0ac2b0ac2b0ac2a0a82a0a4290a4290a0280a0280a02809c2709826 else (if k < 4 then 0x118461184511445110441104410c4310c4310c43108421084110440100401004010040100400fc3f0fc3e0f83e0f43d0f43d0f03c0f03b0ec3b0ec3b0e83a0e83a0e83a0e4380e0380e0380e0370dc37 else 0x1605815c571585615856158561545515455150541505314c531485214451144511445114451144511405013c4e1384d1344d1344d1344d1344d1344d1344c12c4b12849124481204811c461184611846))) else (if k < 7 then (if k < 6 then 0x1b46d1b06b1ac6b1ac6b1a8691a4691a06819c6719c6719c6719c661986519465190641906318c6318c621886218461184601806017c5f1785e1785d1745d1745c1705c16c5b16859164581605816058 else 0x1f87d1f47d1f47d1f07c1f07c1f07c1f07c1f07b1e87a1e4791e4791e4791e4791e4781e0781dc761d8751d4751d4751d4751d0741d0731cc721c4711c4711c4701c0701c06f1bc6e1b86e1b86d1b46d) else (if k < 8 then 0x24c9324892244902408f23c8f23c8e2388e2348d2348c2308c22c8b22c8b22c8a22489224892248922088220882208721c872188521485210842108320c82208822048120480200802007f1fc7f1f87e else (if k < 9 then 0x28ca328ca328ca2288a2288a2288a1284a1284a0280a027c9f2789e2789e2749d2749d2749d2749d2749c2709c2709c26c9a2689926499264982609825c97258962589525495250942509324c9324c93 else 0x2d4b52d4b52d0b42d0b42d0b42d0b42d0b32ccb22c8b22c4b12c4b12c0b02c0b02c0af2b8ae2b8ae2b8ae2b4ad2b4ac2b0ab2a8aa2a8aa2a8aa2a8aa2a4a82a0a82a0a82a0a729ca6294a5290a4290a4)))) else (if k < 15 then (if k < 12 then (if k < 11 then 0x31cc6314c5314c5314c430cc330cc330cc2304c1304c1304c1304c1300bf2fcbf2f8be2f8bd2f4bd2f4bd2f0bc2f0bc2f0bc2f0bb2ecba2e4b92e4b92e4b82e0b82dcb72dcb72dcb72dcb62d8b62d8b6 else 0x368da364d8360d835cd7358d6358d6358d6358d6358d6358d6354d4350d334cd334cd334cd3348d2344d1344d033ccf33ccf33cce334cd334cc330cc330cc32ccb32ccb32ccb328ca328ca324c9320c7) else (if k < 13 then 0x3b0ec3b0ec3b0ec3b0ec3b0eb3a8ea3a4e93a4e839ce739ce6398e5390e4390e338ce338ce338ce2388e2388e2384e0380df378de374dd374dd374dd374dc370dc370dc36cdb36cdb36cdb36cda368da else (if k < 14 then 0x3fcff3fcff3f8fd3f4fd3f0fc3ecfb3ecfa3e8fa3e8fa3e8f93e0f83e0f73dcf63d8f63d8f63d8f63d8f63d8f63d8f63d4f53d0f33ccf33ccf33c8f23c8f23c4f13c4f03c0f03c0f03bcee3b8ed3b4ed else 0x4491244911445114451144511445114411043d0f43d0e4350d4350d4350c42d0b42d0a4290a42509421084210741d07419064190641906415044110340902409024090240902409024090240501400ff))) else (if k < 17 then (if k < 16 then 0x49926499254952549124491244912448d22489224892248922489214812047d1f47d1f47d1f47d1e4791e4751d4711c4711b46d1b4691946519461184611745d1745d174591645915455154551445113 else 0x4e9394e1384e1384e1374d9364d9354d5354d5354d5354d5354d1344cd324c9324c9324c5314c5314c5314c5314c5314c5314c12f4bd2e4b92e4b52c4b12c4ad2b4ad2a4a92a4a5294a1284a12749926) else (if k < 18 then 0x5354d5354d5354c52d4b52d4a5294a5294a52949525485214851d4651946515455114451143509425094250941505415054150540501405013f4fd3f4fd3f4fd3f4fd3f4f93e4f53c4f13b4ed3b4e93a else (if k < 19 then 0x585615856057d5f57d5f57d5e5795e5795d5755c56d5b5695a5695956559565585615855d5755d565595655956555555555555555555545515454d53549525495154551545505415053d4f5394e5394e else 0x5c5715c5715c5705c16f5b96e5b96e5b96e5b96e5b96e5b96e5b96e5b56d5b56c5b16c5ad6a5a96a5a96a5a9695a5695a1685a1685a16859d6759d66599665956559164591645916458d625896258962))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then 0x615856118360d8360d8360d8360d826098260982609826058160581605805fd7f5f97d5f57c5f17c5f17b5ed7b5e97a5e5785e1785e1785e1785e1775dd775dd765d9755d1745d1735cd725c9725c571 else 0x655956559465194651946519464d93649926499264992645916459164591645906418f63d8f63d8e6398d6358d6358c6318c62d8b6298a6298a62589621886218861d8761d8761d87619866198661985) else (if k < 23 then 0x69da769da769da6699a6699a6695a4691a468da368da2689a1685a1681a0681a0681a06819f67d9e6799e6759c6719c6719c6719c6719c6719c6719b66d9b6699a665996659865d9765d9765d9765996 else (if k < 24 then 0x6edbb6edbb6edba6e9ba6e9ba6e9b96e5b96e1b76ddb76d9b66d9b56d5b46d1b46cdb36cdb26c5b16c5b06c1b06bdaf6bdae6b9ad6b5ad6b1ac6b1ac6adab6adab6adaa6a9aa6a5a96a5a96a1a86a1a7 else 0x745d1745d1745d1745d0741cf739ce735cc731cc731cc731cb72dcb72dcb729ca729c9721c871dc771dc771dc771dc6719c6715c5711c370dc2709c2705c0701c06fdbf6f9be6f9be6f5bd6f5bd6f5bc))) else (if k < 27 then (if k < 26 then 0x795e478de378de378de2785e1785e0781df779de775dd775dd775dd775dc771dc771dc76ddb76ddb769da765d9765d875dd775dd775dd7759d6759d6759d5755d5751d4751d4751d474dd2749d2745d1 else 0x7e1f87ddf77ddf77ddf77ddf77ddf67d5f57d5f47d1f37cdf37cdf27c9f17c5f17c5f17c5f17c1f07bdee7b9ed7b1ec7adeb7adeb7adeb7adea7a9e97a5e97a1e87a1e779de779de779de7799e6799e5) else (if k < 28 then 0x8360c8320c8320c82e0b82e0a826098220882208822088220781e0781a0681604812048120480e0280a028060180600801ff7f9fe7f9fe7f9fd7f5fd7f5fd7f5fc7edfb7edfb7edfa7e9fa7e9f97e5f9 else (if k < 29 then 0x87e1f87e1f87a1e87a1e87a1e87a1d8761c8721c86e1b86e1a86619866188621885e1785a1685a1585615856148521484e1384e1384e1384a12846118461084210842108420f83a0e83a0d8360d8360d else 0x8d2348d2338ce328ca328c6318c6318c6318c22f8be2e8b62d8b22c8b22c8ae2b8ae2a8aa298a6298a6288a22789e2789a2689a2689625896258962589224892248922388a2288a21886218822087e1f)))) else (if k < 35 then (if k < 32 then (if k < 31 then 0x9224791e4791a469164491244912449124390e4390a4290641906419064190641906408fe3f8fe3f8fe3e8fa3e8f63c8f23b8ee3b8ea3a8ea3a8e6398e2378de378de378de378de378da368da358d634 else 0x9665895e5795e5795e5795e5795a5695a55956559525394e5394a5294a519465194651946519465194651946509425093e4f93a4e93a4d9364d9364c9324c9324c9324c9324b92e4b92a4a92a4992248) else (if k < 33 then 0x9ae6b9aa6a9aa6a9aa6a9aa699a6689a2689a26799e6799e6799a6699a6699665996649926398a62986619866198661986619866097e5f97e5e97a5e97a5e97a5d9765d9765d9725b96e5a9665996659 else (if k < 34 then 0x9fe7e9fa7d9f67d9f67d9f67d9f27c9f27c9f27c9f27c9ee7a9ea7a9ea7a9e6789e2789de779de779de769da769d6759d6759d6759d6749d2739ca729ca719c6709c2709be6f9be6f9ba6e9b66d9b66c else 0xa5294a5294a4e92a4a92a4a92a4a92a4a92a4a92a4a92a4a91a4290a3e8ea3a8da368da368ca328ca2e8ba2e8ba2e8aa2689a2288a2287a1e87a1e87a1e87a1a86a1684a1283a0e83a0a81a0681a0280))) else (if k < 38 then (if k < 36 then 0xaaeabaaaa9aa6a9aa6a9aa6a8aa2a8a9ea7a9aa6a9aa5a92a4a92a3a8ea3a8aa2a86a0a82a0a82a0a7e9fa7e9fa7e9fa7a9da769ca6e9ba6e9ba6e9aa6699a6698a6297a5e97a5a96a5a96a5a96a5694 else (if k < 37 then 0xafabeafabdaf6bdaf6bcaf2bcaeebbaeab9ae6b9ae6b9ae2b8ae2b8adeb7adeb6adab5ad2b4ad2b4ad2b3aceb3aceb3aceb3acab2acab1ac6b1ac6b1ac2b0ac2b0abeafabeaeabaadab6adab2acab2ab else 0xb3eceb36cdb32ccb32ccb32ccb32ccb32ccb2ecbb2ecbb2ecbb2acab26c9b26c8b1ec7b1ec7b1ec7b1ec7b1ac6b1ac5b16c5b16c4b12c4b12c4b0ec2b0ac2b06c1b06c1b06c0afebfafebfafebeafabe)) else (if k < 39 then 0xb8ee3b8ee2b8ae2b86e1b82dfb7edfb7edfb7edeb7adeb7adeb76dcb72dbb6adab66d9b66d8b62d8b62d7b5ed6b56d5b56d5b56d5b56d5b52d4b52d4b4ed3b4ed2b4ad2b46d1b46d1b46d0b42d0b42cf else (if k < 40 then 0xbd6f5bd6f5bd2f4bd2f4bd2f4bcef3bcef2bcaf1bc6f1bc6f1bc6f1bc2f0bc2f0bc2efbbaeebb6edbb6edbb2ecbb2ebbaeeabaaeabaae9ba6e8ba2e8b9ee6b9ae6b9ae6b9ae6b9ae5b96e5b92e4b92e4 else 0xbe6f9be6f9be2f7bdef6bdaf6)))))) else (if k < 61 then (if k < 51 then (if k < 46 then (if k < 43 then (if k < 42 then 0x5815050140501304c1304812048110441104411040100401003c0f0380e0380d0340d0300c0300c02c0b02c0a0280902409024080200701c070180501405010040100300c0200401000000000000000 else 0xa4290a4290a4290a0280a02709c2709c27098260982509425090240902408c23088220882108421084210842008020080200801f0781e0781d0741c0701c06c1b06c1b0681a064180601705c1705816) else (if k < 44 then 0xe8390e4390e0380dc370dc360d4350d4340d0340d0340d0340d0340d0340d0340d0340cc330c8310c4310c0300c0300c0300c0300c02f0bc2e0b42d0b42d0b42c0b02c0b02b0ac2b0ac2b0a82a0a82a else (if k < 45 then 0x13c4f1384e1344c1304b1284a1284a1284a1244912448120481204811c4711c4711c4711c4611846114451144411043108421044110440100401003f0fc3f0fc3f0f83d0f43d0f43d0f03b0ec3b0ec3b else 0x184611805f17c5f17c5f1785e1785d1705c1705c1705b1685a1685a16859164591605715c5715c5715c5715c571585615454150541505414c5314c5214852148521485114451144501404f13c4f13c4f))) else (if k < 48 then (if k < 47 then 0x1d0741d0741d0741cc721c8721c8721c4701c0701bc6f1b86e1b86e1b86e1b86d1b46c1ac6b1ac6a1a8691a4691a4691a4691a06819c6719c6619465190641906318c6318c6218862188621886118461 else 0x224882208821c862188621886214842108420c8320c8320c8320c83208822088220481204802007f1f87e1f47c1f07c1f07c1ec7a1e87a1e87a1e8791e4781e0781dc771dc761d8761d8761d8761d475) else (if k < 49 then 0x26c9b26c9b26c9a2689a264982609725c9725c9725c9725896254942509324c9324c9324c9324892248912449023c8f23c8e2388d2348d2308c2308c2308c22c8b22c8b2288a22489224892248922489 else (if k < 50 then 0x2bcaf2bcaf2bcaf2bcae2b8ae2b4ad2b0ac2b0ab2acab2acaa2a8aa2a8aa2a8aa2a8a92a4a92a0a82a0a7298a6298a5294a5290a4290a328ca2288a2284a0280a027c9f2789e2789e2749d2749d2749c else 0x308c1300c0300c0300bf2f8be2f8be2f8bd2f0bc2ecbb2ecbb2ecbb2ecba2e8ba2e8ba2e4b92e4b92e0b82e0b82e0b72dcb72dcb62d8b62d8b62d4b52d4b42d0b42ccb22c8b22c8b22c4b02c0b02c0b0)))) else (if k < 56 then (if k < 53 then (if k < 52 then 0x350d4350d4350d334cd3348d2348d2344d1344d0340d033ccf33cce338cd334cd330cc330cc32ccb328ca328c9324c9320c8320c8320c8320c8320c731cc7318c6318c6318c6314c4310c430cc330cc2 else 0x3a4e83a0e83a0e839ce739ce6394e5390e4390e438ce338ce2388e2384e1384e0380df37cdf37cde378de374dd370db36cda368da368da368d9364d9364d9364d9360d8360d735cd6358d6354d4350d4) else (if k < 54 then 0x3e4f93e4f93e0f83e0f83e0f83dcf63d8f53d4f53d4f53d4f43ccf33ccf33ccf23c8f23c4f13c4f13c4f13c0f03c0f03c0f03c0ef3bcef3b8ee3b4ed3b4ed3b4ed3b4ed3b4ec3aceb3acea3a8e93a4e9 else (if k < 55 then 0x4310c4310c4310c4310c4310c4310c42d0b42d0a429094210841d0741d07419064190541505415054110340d024090240902409024050140500401003fcff3f8fe3f8fe3f4fd3f4fd3f4fc3ecfb3e8f9 else 0x4892248922485214852148520481204811f47d1f4791e4791d4751c46d1b46d1b46d1a4651946519465184611845d1645915455154511344d1344912449114451144511441104410f4390e4390d4350c))) else (if k < 58 then (if k < 57 then 0x4dd364d5354d5344d1334c9324c9324c9314c5314c12f4bd2f4bd2f4b92d4b52d4b12c4ad2b4ad2b4ad2b4ad2a4a92a4a5294a1284a1284a1284a12749d2749d2749d2749d2649525491244912348922 else 0x51d4751d4751d4751946519455154451144511445114350d435094250942505415054150540501404fd3f4fd3e4f93e4f93d4f53d4f13c4f13c4f13c4f13c4ed3a4e93a4e93a4e5384e1384dd374dd37) else (if k < 59 then 0x5715b56d5a5655956559565595655956559565585615855d56559555555555554551545515454d525495254952545515455154551545505414f5394e5394d5354c5314c52d4b52d4b5294a5254952548 else (if k < 60 then 0x5bd6f5bd6f5bd6f5bd6f5bd6f5b96e5b96d5b56d5b56c5b16c5ad6b5a9695a5685a1685a16759d6759966599665996659565591645916358962589625896258561581605815f57d5f5795e5795e5755d else 0x61585615846118460d8360d8260981601805fd7f5fd7e5f57d5f57c5f17c5f17c5ed7a5e97a5e97a5e97a5e97a5e97a5e5785e1775dd775d9765d9755d1745d1745d1735c9725c5715c5715c5715c16f))))) else (if k < 71 then (if k < 66 then (if k < 63 then (if k < 62 then 0x665986619765d9765d966599665595651946519364d9364d9364d92649926499164590641906418f63d8f63d8f6398e6398e6358d6358c6318c62d8b6298a6298a6258962589625886218861d8661985 else 0x6b5ac6adab6a9aa6a9aa6a9aa6a9a96a5a96a1a869da769da769da7699a6699a5691a4691a368da3689a2685a0681a0681a067d9f67d9f67d9f6799d6759c66d9b66d9b66d9b66d9b66d9b66d9a66599) else (if k < 64 then 0x6f5bd6f5bd6f5bc6f1bc6f1bb6edbb6edbb6e9b96e5b96e5b96e5b86e1b76d9b66d9b66d9b66d9b66d9b56d5b46cdb36c9b26c9b16c5b16c5b06c1b06bdaf6b9ae6b9ae6b9ae6b9ae6b9ad6b5ad6b5ad else (if k < 65 then 0x749d2749d2745d1745d0741cf739ce739ce739cd735cd731cc731cc72dcb729c9725c9725c9721c8721c871dc771dc6719c5715c5715c4711c370dc3709c2709c2705c1705c1705c06fdbf6fdbf6fdbe else 0x795e5795e5791e4791e378de378de2789e2789e2785e0781df77ddf779dd775dd771dc771dc771db769da769da769da765d9765d9765d8761d8761d8761d775dd7759d5755d5751d4751d374dd374dd3))) else (if k < 68 then (if k < 67 then 0x7e9fa7e5f87e1f77d9f67d9f67d9f57d5f57d5f47d1f37c9f27c5f17c5f17c5f17c1f07c1f07bdef7bdee7b9ee7b5ed7b1ec7b1eb7adeb7adeb7adea7a5e97a1e779de779de779de6799e6795e5795e5 else 0x8360d8360d8360d8320b82e0a82a0a8260982609822088220781e0781e0781a05816048120480e0280a0280a0280a0180601802007fdff7fdfe7f5fd7f5fd7f5fc7f1fc7f1fc7f1fc7f1fc7edfa7e9fa) else (if k < 69 then 0x8821f87e1f87a1e87a1e87a1e8761c8721b86a1a86a1a86a1a86619866198661986619862188621785e1785e1685a1685a1685615856148521484e1384e1284611846108421083e0f83e0e83a0d8360d else (if k < 70 then 0x8d2348ce338ce328ca328c6308c2308be2f8ba2d8b62d8b22c8ae2b8ae2a8aa2a8aa298a6298a6298a6288a22789e2789e2789e2789a26896258962589625896258962488e2388e2288a228862188220 else 0x92e4a92a49926499224791e4791e4791a459164591244912449124390a4290641906408fe3f8fe3e8fa3d8f23c8f23c8f23c8f23c8f23c8f23c8f23c8f23c8f23b8ea3a8e6398e6388de378de368da35)))) else (if k < 76 then (if k < 73 then (if k < 72 then 0x97a5d9765d9765d9765c96e5b96a5a96a5a96a5a966589625895e5795e5695a5595655952549525394a5294a5294a5294651946509425094250942509425093e4f93a4d9364c9324c92e4b92e4b92e4b else 0x9c2709be6f9be6e9ba6e9ba6e9ba6e9ba6e9b66c9b26b9ae6b9ae6b9ae6b9aa6a9a6699a66899e6799e6799e6799a6699a6599665992649926398e6398e6398e6298a62986619825f97e5e97a5e97a5e) else (if k < 74 then 0xa1a85a1684a1284a0e83a0e83a0a82a0a81a0681a02809fe7f9fe7f9fe7f9fa7d9f67d9f67d9f27c9f27c9ee7b9ea7a9ea799e2789e2779de769da769da769da759d6759d2739ce739ca729c6709c270 else (if k < 75 then 0xa6298a5e97a5e96a5a96a5a96a5a96a5a95a5294a5294a5294a4e93a4e92a4a91a4691a4290a4290a4290a3e8ea3a8da328ca328ca328ca328ca328ba2e8aa2a8aa2688a2287a1e87a1e86a1a86a1a86 else 0xaaeabaaeaaaaaaaaaaaaaa6a9aa6a8a9ea7a9ea7a9ea7a9ea7a9ea6a9aa6a96a5a92a4a92a3a8ea3a8aa2a8aa2a86a1a86a1a86a0a7e9fa7e9fa7e9ea769da769da769ca6e9ba6a9aa6a99a6699a6298))) else (if k < 79 then (if k < 77 then 0xafebeafabeafabeaf6bcaf2bcaf2bcaf2bbaeebaaeabaae6b9ae6b9ae2b8ae2b8ae2b7adab6adab6adab5ad6b5ad6b4ad2b4ad2b4aceb3aceb3acab2ac6b1ac6b0ac2b0ac2afabeaeabaaeab6acab2ab else (if k < 78 then 0xb4ed3b4ad2b4ad1b46d1b46d1b42d0b42d0b3ecfb3eceb3acdb32ccb32ccb32ccb2ecbb2ecbb2ecab2acab2ac9b26c8b22c8b1ec6b1ac6b16c5b16c5b16c5b12c4b0ec3b0ec3b0ec3b0ec2b0ac1b02c0 else 0xba2e8ba2e7b9ee7b9ae6b96e4b92e4b92e4b8ee3b8ee3b8ae2b86e1b86e0b7edfb7edfb7edeb76ddb76ddb76ddb72dcb6edab6adab6adab66d9b66d9b66d9b62d7b5ed6b5ad6b5ad6b5ad5b52d4b52d3)) else (if k < 80 then 0xbeafabeaf9be6f9be6f9be6f8bdef7bdaf6bdaf5bd6f5bd2f4bd2f4bcef3bcef2bcaf2bc6f1bc6f1bc6f0bc2f0bc2efbbeeebbaeebbaeebbaedbb6edbb6ecbb2ecbb2ecbaeebbaeeabaaeaba6e9ba6e9 else (if k < 81 then 0xc3f0ec370dc330cc330cc2f0bc2f0bc2f0bc2f0bc2b0ac2b09c2709c2307c1f07c1f07c1f07c1f06c1705c1304c1304c1304c1303c0f02c0701c02ffbfeffbfeffbfefebfafebfafebf6fcbf2fcbeefb else 0xc4711c4711c4711c4310c430f))))))) else (if k < 123 then (if k < 102 then (if k < 92 then (if k < 87 then (if k < 84 then (if k < 83 then 0x5415054150541505014050140501304c1304811044100401003c0f03c0f0380e0380d0340c02c0b02c0b02c0a0280a028090240801c070180501405014050100300c0300c0300801004000000000000 else 0xa4280a02709c2709c2709c270982609826098260982609425094240902408c220882208421084200801f07c1f0781e0781d0701c0701b06c1a06419064190641806018060180601805c170581605816) else (if k < 85 then 0xec3b0e83a0e8390e4390e4390e0380e0370dc370dc370dc360d4350d4350d4350d4350d4340d0340cc330cc330cc320c4310c0300c0300bc2f0bc2f0bc2f0bc2f0b82d0b42c0b02c0ac2a0a82a0a82a else (if k < 86 then 0x13c4f1384d1344d1304c1304b12c4b1284a1244912449120481204711c46118461184611846118461144511445114451104310c43108421044110440100401003f0fc3e0f43d0f03c0f03c0f03c0ec3b else 0x188611846118461184601806017c5f17c5f17c5e1785e1785e1785d1705c1705b16c5a16459164581605715c571585615856154551505314c5314c53148521485214451144511445114451144501404f))) else (if k < 89 then (if k < 88 then 0x1d0731c8721c4711c4711c4711c4711c4711c0701c0701c06f1b86e1b86e1b86e1b46d1b46c1b06c1b06c1ac6a1a8691a4691a06719c6719c67198651946419064190641906418c6318c6318c6318c63 else 0x21886218852148420c832088220882208822048020080200802007f1fc7e1f47d1f07c1f07c1f07c1f07c1f07b1e87a1e87a1e8791e4791e0771dc771dc771d8761d8761d4751d4751d4741d0741d074) else (if k < 90 then 0x26098260982609826098260972589625895254952549525495254952509424c9324c9224491240902409023c8f23c8e2388e2388e2388e2388d2348d2308b22c8b2288a2288a22889224892208822087 else (if k < 91 then 0x2b4ac2b0ac2b0ac2b0ab2acab2acaa2a8aa2a4a92a4a82a0a729ca7298a5294a5290a4290a328ca2284a1284a1284a1284a1284a1284a027c9f27c9e2789e2789e2749c2709c26c9b268992649926499 else 0x300c02fcbf2fcbe2f4bd2f4bd2f4bc2ecbb2ecbb2ecbb2e8ba2e4b92e4b82e0b82dcb72dcb72d8b62d4b52d4b52d4b52d0b42d0b32ccb32ccb22c8b22c4b12c0b02c0b02c0b02c0af2bcaf2b8ae2b4ad)))) else (if k < 97 then (if k < 94 then (if k < 93 then 0x348d2348d2348d2344d0340cf33ccf33ccf33ccf338ce338cd334cc330cc32cca328c9324c9324c8320c8320c8320c731cc7318c6314c5314c5310c4310c330cc330cc3308c1304c1304c1304c0300c0 else 0x3a0e739ce7398e5394e5390e4390e338ce2384e1384e1384e037cdf37cdf37cdf37cdf378de378dd374dd370db36cdb36cdb368d9364d9364d9364d9364d835cd735cd6358d5350d4350d334cd2348d2) else (if k < 95 then 0x3f0fc3ecfb3ecfb3ecfb3ecfa3e8fa3e4f93e4f83e0f83e0f83dcf73dcf63d8f63d8f53d4f43d0f43ccf23c8f13c4f13c4f13c4f13c0f03bcef3bcee3b4ed3b4ed3b4ec3aceb3acea3a8ea3a4e93a0e8 else (if k < 96 then 0x4390e4390d4350d4350c4310b42d0b4290a4290a4290a429094250842108421084210741d0741d0641905411044110340d0340d0340902409024090240501405014050140100400ff3f8fe3f8fe3f8fd else 0x49123489224892248921485214811f47d1e4791e4751c4711c46d1b46d1a4691946519465194651946118461184611845d1745d16459154551545114451144511444d12449114411043d0f43d0f4390e))) else (if k < 99 then (if k < 98 then 0x4d5354d5354d5354d5354d5344d1334c9324c5304c12f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2e4b52d4b12c4b12c4ad2b4ad2a4a92a4a5294a5284a1284a12849d2749d274992649525495244912449124 else 0x5354c5314b5294a5294a52949521485214751d46515455114350d4350d435094150541505415013f4fd3f4f93e4f53d4f53c4f13c4f13b4ed3b4ed3b4e93a4e9394e5394e1384e1384dd374d9354d535) else (if k < 100 then 0x5795e5795e5755c5715b56d5b5695a5695956559565595655956559565585615755d575595655956559565555455153549525455154551541505414f53d4e5394e5394e5394e5394e5394d5354d5354d else (if k < 101 then 0x5c9725c9715c5715c1705bd6f5bd6f5b96e5b56d5b56c5b16c5b16c5b16c5ad6b5ad6a5a96a5a96a5a9695a5695a16859d66599655916459164591635896258962589615816057d5f57d5f57d5f57d5e else 0x61d8661986619866198561585615856118360d826098260581605805fd7f5fd7e5f97e5f97e5f97e5f97d5f57d5f17b5ed7b5e97a5e5795e5795e1785dd775dd765d9765d9755d5745d1745d1735cd72))))) else (if k < 112 then (if k < 107 then (if k < 104 then (if k < 103 then 0x6699a6659966598661986619865d9765d9765d9765d96659956519464d9364d9364992649926499164591641906418f63d8f6398e6398e6358d6358d6358c62d8b6298a6298a62589625886218861d87 else 0x6bdaf6bdaf6bdaf6b9ae6b5ac6b1ab6adab6a9aa6a9aa6a5a96a5a86a1a869da769da769da6695a5695a5695a468da3689a1685a1685a1681a0681a067d9f6799d6759c6719c6719c6719b6699a6699a) else (if k < 105 then 0x705c1705c1701c0701bf6fdbe6f9be6f5bd6f5bc6f1bc6f1bb6edbb6e9ba6e5b86e1b86ddb76ddb76ddb76ddb76ddb76ddb66d9b66d5b56d5b46d1b46d1b46d1b46cdb36cdb36cdb26c5b16c5b16c5b0 else (if k < 106 then 0x751d3749d2745d1745d1745d1745d0741d0741d073dce739ce739ce735cc731cc731cc731cc731cb72dcb729ca729ca725c9725c9725c871dc771dc6719c6719c6719c6719c6719c6715c4711c3709c2 else 0x7a1e879de6799e5795e5795e5795e4791e4791e4791e478de3789e1785e0781e077ddf77ddf77ddf779dd775dc771dc771dc771db76ddb76dda769d9761d8761d8761d775dd7759d6759d6755d5751d4))) else (if k < 109 then (if k < 108 then 0x7edfa7e9fa7e9fa7e5f97e5f97e1f87ddf77ddf77ddf77ddf67d9f67d9f67d9f57d5f47d1f47d1f37cdf37c9f27c9f27c9f17c5f17c1f07c1f07bdef7bdee7b9ee7b5ed7b1ec7b1eb7adeb7a9e97a5e9 else 0x83a0e83a0e8360c8320c82e0b82e0b82e0b82a0a826098260882208822088220781a068160481204812048120481204812048120380e0280601806018060180200801ff7fdfe7f5fd7f5fd7f5fc7f1fc) else (if k < 110 then 0x886218821f87e1e87a1e87a1e87a1e87a1e8761c8721b86e1b86a1a86a1986218862188621785e1785e1785e1785e1785a1685a168561585614852148521484e1384e1384a1284a11846108421083e0e else (if k < 111 then 0x8da358d6348ce338ca328ca328ca328ca318c6318c2308be2f8be2f8ba2e8b62d8b62c8ae2b8ae2b8ae2b8ae2b8aa298a6288a2288a2288a2288a22889e2689a2589224892248922388a2288a2288a21 else 0x9264892248922489224891e4791a4591645916459124491244912449124390e4390a429064190641902409023f8fe3e8f63d8f63d8f63c8f23c8f23b8ee3b8ea3a8e6388e2388e2388de378de368da36)))) else (if k < 117 then (if k < 114 then (if k < 113 then 0x9725c96e5b96e5b96e5b96e5a96a59962589625795e5695a5695a5695a5695655952549525494e5394e5394e5394a5294a51946509425093e4f93e4e93a4e93a4d9364d9324c9324b92e4a92a4a92649 else 0x9c6719c6719c2709be6f9be6e9b66d9b66c9b26c9ae6b9ae6a9aa6a9aa6a9a6699a6699a26899e6799e6699665996659966498e6398e6398e6298661986609825f97e5f97a5e97a5e97a5e9765d9765c) else (if k < 115 then 0xa1685a1685a1685a1684a0e83a0e83a0e82a0681a0681a0680a02809fe7f9fe7e9fa7e9f67c9f27c9ee7b9ee7a9ea7a9e6799e2789e2789e2789e2779de779da769d6749d2739ce739ce729ca729ca72 else (if k < 116 then 0xa5a96a5695a5695a5695a5293a4e92a4a92a4691a4691a4290a4290a4290a4290a428fa3e8fa3e8fa3e8ea3a8ea368da368ca328ba2e8ba2a8aa2a89a2288a2288a2287a1e87a1e87a1e87a1e87a1a85 else 0xaa6a8aa2a8aa2a8a9ea6a9aa6a96a5a92a3a8ea3a8aa2a8aa2a8aa1a82a0a82a0a82a0a82a0a829fa7e9ea7a9ea7a9da769da729ca6e9aa6a99a6699a6298a6297a5e97a5e96a5a96a5a96a5a96a5a96))) else (if k < 120 then (if k < 118 then 0xaf2bcaeebbaeabaaeabaaeabaae6b8ae2b8ae2b8adeb7adeb7adab6ad6b5ad6b4ad2b4ad2b4ad2b3aceb3acab1ac6b0ac2b0ac2b0ac2b0abeafabaaeabaaeabaaeab6adab6acaaeabaaeaaaaaaaaa6a9 else (if k < 119 then 0xb3ecfb3eceb3acdb36cdb32cbb2ecbb2ecbb2ecbb2ecbb2acab2ac9b26c8b1ec7b1ec7b1ec6b16c5b16c5b16c4b12c4b0ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ac1b06c0afebfafabeafabeaf6bdaf6bc else 0xb8ae2b8ae1b82e0b82e0b82dfb7adeb7adeb7addb76ddb72dbb6edbb6adab6adab6ad9b66d9b62d8b62d8b5ed7b5ed6b5ad5b56d5b56d4b52d3b4ed3b4ad2b4ad2b46d1b46d0b42d0b42d0b3ecfb3ecf)) else (if k < 121 then 0xbdaf6bd6f5bd6f5bd6f4bd2f4bd2f4bd2f3bcaf2bc6f0bc2efbbeefbbeeebbaeebbaeebbaeebbaedbb2ecbaeebbaeebbaaeabaae9ba6e9ba6e9ba2e8ba2e8ba2e8b9ee6b9ae6b9ae6b96e4b92e3b8ae2 else (if k < 122 then 0xc2b0ac2b09c2708c2308c1f07c1f06c1705c1704c1303c0b02c0b02c0b02c0b02c0700c0300c0300bfeffbfeffbfeffbfafebfafdbf6fdbf6fcbf2fbbeafabeafabeafabeafabe6f8be2f8bdef7bdef6 else 0xc3b0dc370cc330cc2f0bc2f0b)))))) else (if k < 143 then (if k < 133 then (if k < 128 then (if k < 125 then (if k < 124 then 0x5c16058150501404c1304c120441104411044110401003c0e0380e0380e0380d0340d0340d0300b02c0b0280a024090240801c0701c060180501405010040100300c030080100401000000000000000 else 0xa0280a02809c260982509425094250942408c2308c220882208421084200801f07c1f07c1f07c1f07c1f0781d0741c06c1b06c1b06c1b06c1b06c1a06819064190601705c1705c1705c1705c1705c17) else (if k < 126 then 0xf03c0f03b0ec3b0e83a0e4390e4380dc370d8360d8350d4350d4340d0340d0340cc320c8310c4310c0300c0300c0300bc2e0b82e0b82e0b82e0b82e0b42d0b42d0b42d0b02c0ac2b0ac2a0a82a0a428 else (if k < 127 then 0x1384d1344d1344d1304c1304c1304c12c4b12c4a1284a1284a12849120481204711c461144511445114441104410c4310c4310c4310c4310c4310c4310842108421084210841104400fc3f0f83d0f43c else 0x1846017c5f17c5f17c5e1785e1745d1745d1705c1705b16c5b1685a164591645916058160581605715c57158551545515455150541505414c5314c5214852148521445114451140501404f13c4f1384e))) else (if k < 130 then (if k < 129 then 0x1c8721c8721c8721c4711c4701c0701c0701c0701c0701bc6f1b86d1b46c1ac6b1ac6b1ac6b1ac6b1ac6b1ac6a1a86a1a4691a4691a4691a06719c6719866194641906318c6318862188621846118461 else 0x214852148420c8320c8220881204812048120480200802007f1fc7f1f87e1f47d1f47d1f07c1ec7b1ec7a1e87a1e87a1e8791e4791e4781e0781e0781e0771dc771d8761d8761d8751d0741d0741d073) else (if k < 131 then 0x2649825c9725c9725c9725c9725c962589625896254942509324c93248912449124491244902408f23c8f2388e2388e2388e2388d2348d2348d2308b22c8b22c8b22c8a2288a2288a224882208721886 else (if k < 132 then 0x2b0ac2acaa2a8a92a0a82a0a82a0a729ca729ca729ca7298a6294a5294a4290a428ca2288a2288a2288a1284a0280a0280a0280a027c9f27c9f27c9e2749d2749d2749c2709c26c9b26c9b2689a26499 else 0x308c2308c2304c1304c0300c02fcbf2f8be2f8bd2f4bd2f4bc2f0bb2e8ba2e8b92e4b82e0b82e0b72dcb72d8b62d4b52d4b52d0b42ccb32ccb22c4b12c4b12c4b12c0b02bcae2b8ad2b4ad2b0ac2b0ac)))) else (if k < 138 then (if k < 135 then (if k < 134 then 0x358d5354d5354d4350d4350d4350d4350d3348d2344d1344d033ccf33ccf33cce338ce334cc330cc330cc330cb32ccb32ccb328c9324c9320c8320c8320c831cc731cc6318c6314c5310c4310c330cc3 else 0x3a0e83a0e83a0e83a0e839ce739ce7398e6394e5394e4390e4390e4390e338ce338ce2388e2384e1384e0380e0380e037cdf37cdf378de374dc370db36cdb368da368da364d9364d9364d8360d835cd6) else (if k < 136 then 0x3f4fd3f4fd3f0fc3ecfa3e8fa3e8fa3e8f93e4f93e0f83e0f83e0f83e0f83e0f83e0f73d8f63d8f53d4f53d4f53d0f33ccf23c8f23c4f03c0f03bcef3b8ed3b4ec3b0ec3b0ec3b0eb3a8ea3a8ea3a8e9 else (if k < 137 then 0x4551444d1344d12449124451144510441104411043d0e4390e4390e4350c4310b4290a4250942509421084210741d0641505411044110340d0340d02409024050140100401003fcff3f8fe3f8fd3f4fd else 0x48d23489224892148521485204811f4791e4791d4751d4751d4711c4711c46d1b46d1b46d1b4691a4691a4691a4691a469194651846118461184611745d1745d1745d174591645916459154551545515))) else (if k < 140 then (if k < 139 then 0x4d9364d9354d1344d1344d1344cd334cd324c9324c9324c9314c5304c1304c12f4bd2f4bd2f4b92e4b92d4b12c4b12c4b12b4ad2b4ad2b4ad2a4a5294a1284a12749d274992649926495254952449123 else 0x5254952549525485214751946515455154451144511445114450d4350942509425094250540501404fd3f4f93d4f53d4f13c4ed3b4ed3b4ed3b4ed3b4ed3a4e93a4e5394e5384e1384e1374dd374dd37) else (if k < 141 then 0x5755d5715c5715c56d5b56959565585615855d5755d57559565595555555555555515354d5354d5354d52549525455154551545505415053d4f53d4e5354d5354c5314b5294a5294a5294a5294a52549 else (if k < 142 then 0x5c16f5bd6f5bd6f5b96e5b96e5b96e5b56c5b16c5b16c5b16c5b16c5ad6b5ad6b5ad6a5a96a5a5685a16759d6759965595655956559164591645916458d6358d6258561585605815f5795e5795d5755d else 0x619866158561184611846118460d82609826098260580601805fd7f5fd7f5fd7e5f97e5f97d5f57c5ed7b5e97a5e9795e5795e5795e5795e1785dd775dd765d5755d5755d5745cd735cd725c9725c571))))) else (if k < 153 then (if k < 148 then (if k < 145 then (if k < 144 then 0x6659966599665986619865d9665995655956519364d9364992649926499164190641906418f63d8f63d8e6398d6318c6318c6318c6318c62d8a6298a6298a629896258962589621886218861d8761d86 else 0x6adab6adaa6a9aa6a9aa6a9aa6a5a96a5a86a1a86a1a869da6699a6695a5691a4691a368da3689a2689a2689a2689a2689a1685a1685a06819f67d9f67d9f67d9f6799e6759c6719b6699a6659966599) else (if k < 146 then 0x709c2709c2705c1705c0701c0701c0701c06fdbf6fdbe6f9bd6f5bd6f5bc6f1bc6edbb6e9ba6e9b96e1b86ddb76ddb76d9b66d9b56d5b56d1b46d1b36cdb26c9b26c5b06c1b06bdaf6b9ad6b5ac6adab else (if k < 147 then 0x75dd775dd6759d5751d4751d4751d474dd374dd374dd3749d2745d0741d0741d073dce739ce739ce735cd735cc731cc731cc731cb72dcb72dca729c9721c871dc771dc6719c6715c4711c470dc370dc2 else 0x7a1e779de779de7799e5795e5795e5791e4791e478de378de2789e2789e2789e1785e0781e0781e0781e077ddf779dd775dc76ddb76ddb76ddb76ddb76ddb76dda769da765d9765d8761d875dd775dd7))) else (if k < 150 then (if k < 149 then 0x7f5fc7f1fc7f1fc7f1fc7f1fc7edfb7edfa7e5f97e1f87e1f77d9f67d9f57d5f57d1f47d1f47d1f37cdf37cdf27c9f27c5f17c5f07c1ef7b9ee7b9ee7b9ed7b1ec7b1ec7b1eb7adeb7adea7a9e97a5e9 else 0x83e0f83a0d8360d8360d8320b82e0b82e0b82a098260881e0781e0781e0781a0681a0681a05816058120481204812048120380e0380a0280a01806018020080200801ff7fdff7fdfe7f9fe7f9fe7f5fd) else (if k < 151 then 0x886208822087e1f87e1e87a1e87a1e87a1e87a1e8761d8761d8761d8721c86e1b86e1b86a1a86a1986618862188621785e1685a168561585615852148521384e1384e1384a1284a1184611846108420f else (if k < 152 then 0x8da368d6358d6358d6358d2348ce328ca328ca328c6308c2308c2308c2308c22f8ba2e8ba2e8ba2e8b62d8b62d8b62c8ae2b8aa298a6288a22889e2789e2789a26896248922388e2388e2388e2288621 else 0x92649922489224791a4691a459164490e4390a4290a4290a429064190641906419024090240902409024090240902409023f8fe3e8f63d8f23b8ee3a8ea3a8ea398e6398e6398e6398e6388de378da36)))) else (if k < 158 then (if k < 155 then (if k < 154 then 0x9765d9765d9725c96e5b96e5b96a5a96a599665996659962589625795e5795a559565595254952549525394e5394a5294a51942509424f93e4e9364d9364d9364d9364d9324c9324c9324c92e4a92a4a else 0x9ce739ce739ca719c6719c2709c2709c26f9ba6e9ba6e9ba6d9b26c9b26b9ae6a9aa6a9aa6a9aa6a9a6699a26799e6699a669966599664992649926398e6298a6298a61986609826097e5f97e5f97a5e) else (if k < 156 then 0xa1685a1283a0e83a0e83a0a81a0681a0280a0280a027f9fe7f9fe7e9fa7e9f67d9f67d9f67d9f67d9f67c9f27c9ee7b9ea7a9ea799e6799e2789e2779de779de769da769d6759d2749d2749d2749d273 else (if k < 157 then 0xa729ba6e9aa6a9aa6698a6298a5e97a5e97a5e96a5695a5294a5293a4a92a4a91a4690a3e8fa3a8da368da368da368ca328ca328ca2e8aa2a89a2689a2689a2688a2288a2288a2288a1e87a1a86a1a85 else 0xabaadab2acab2acab2abaaeabaaaaaaaaaaaa6a9aa2a7a9ea6a9aa6a9aa6a9aa6a96a5a96a5a96a4a92a4a92a4a92a3a8ea3a8aa2a8aa2a8aa2a86a0a82a0a7e9fa7e9fa7e9fa7a9ea7a9da769ca729c))) else (if k < 161 then (if k < 159 then 0xb06c1b06c0b02bfafebfafabeafabeafabeafabdaf6bdaf2bcaf2bcaf2bbaeebbaeabaaeab9ae2b8ae2b7adeb7adab6ad6b4ad2b3aceb3acab2acab2ac6b1ac6b0ac2b0abeafabeafabeaeabaaeabaae else (if k < 160 then 0xb4ed3b4ed2b46d1b46d1b46d0b42d0b3eceb3aceb3aceb3aceb3aceb3aceb3acdb36ccb2ecbb2acab2ac9b22c8b22c8b22c8b22c8b22c8b22c7b1ec7b1ac6b1ac6b16c5b12c3b0ec3b0ec3b0ac2b0ac1 else 0xb9ae5b96e5b92e4b92e4b8ee3b8ee2b8ae1b86e1b86e0b82dfb7edfb7edfb7edfb7edfb7addb76dcb6edbb6adab6adab6adab6adab6adab6adab66d8b62d8b62d8b5ed6b5ad6b56d5b56d4b52d4b4ed3)) else (if k < 162 then 0xbeafabe6f9be6f8bdef7bdef7bdef6bdaf6bdaf5bd6f5bd2f4bd2f4bd2f3bcef3bcaf1bc6f1bc2f0bc2f0bc2efbbeefbbeefbbeeebb6edbb6edbb6edbb2ecbb2ebbaeeabaaeaba6e8ba2e8ba2e8b9ee6 else (if k < 163 then 0xc3b0ec3b0ec3b0ec370dc370cc2f0bc2f0bc2f0ac2709c2708c2308c1f07c1b06c1b06c1b06c1704c1304c1304c0f02c0b02c0b02c0701c0701c0701c0700c02ffbfafebf6fdbf6fcbf2fcbf2fbbeefb else 0x310c3f0fc3f0fc3f0fc3f0f))))))))
def rank (a j : Nat) : Nat := ((rankBlock ((if a < 2 then (if a < 1 then 0x0 else 0x29) else (if a < 3 then 0x52 else 0x7b)) + j / 64)) >>> (10 * (j % 64))) % (2^10)
noncomputable def wordBlock (k : Nat) : Nat := (if k < 25 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0xc8b79a5c304f63df887cf4004691441691fd21c1f450fc74f44578c282189f3a3af165290f610b2280691aa35a988cc4603d8a31ff46ccae84d08304f71b9adb02aa0620d4f0192aa6327b1dbf258791489612082ba5ba185ec20bd2fa0bfd358408ae04a5f389322d3efb90ee295eeb4f2712d7440b9cc3492de91959e87ed8c0c4cb18cbea4f95221d4535850350244768a16c2ebe3ea95321330f93681e99713e6c0fb976c398a7ed08da7da8ed182c99933a8e75422ba1e9750492f3b884697837907115265c36d626b7a38575aef04cac0480783c0fe0aa55e27e7d1f09710de2a9e96d972194f480ab09549d3ede27b1075e1c1848b0607a355d6dc1b455e5fa1a698e1e9214ec45c62a8344c070e74a8368a9762139e8001c358ad2c0fb6f9473d2828eeee132b32c8d521c59d07906eb7f222f8b5306915d1c2444fb06ca58500cbd035d8ddd11037952109e8e136cf04fa4a0ce2bfefc0c48e9df4c09c796533abb2a23b06cedc2437f31132a3c76ac19458b804d07065769a131bb8044124107be0d56184e635c16606262534318b2f1429f2f6ad53825517b239bbfceb0a1a1cd0a8a9d296ae899663061168fc4b7e526e9a7848d838e47bd8bb364331b6169152864f2f5c6b00be2d84983d756e655008e1bc1c157396c08063f9c301aa2c41b659d9701745bd48f36cbe15ea211516355fe03370990c377866233c7c142cd95c02d8b94ce29420444d4821bf7185fdd7ef11a17df70d81f146674b7375e859175f7609bbc6e8a9841b911948d81def6c2ea061c7ebfc57496d7cae0ae2f2c0ed207388f5407fe75b3aaad46dcb85b03c3bf3033c1a2265c621545f33d9d4fb5806aa0f8c1e1a0fc4f975e0b18d87dcedf18746ce0ea4298c02e6b0f6e5c95581e374deb14722b82c15a271076cbe2b68dc6818051183fd9a082ff0bab83aae965b54e7ede3c2a266226701feec8f185f609e30f72eb4125c5f58071e2dbdadd2198ab85210447bf69ea6132a3ad813462e84389d23c4ab20dcd5054a466de42509fa689560a3dac92c5ef74258c7cc111d0f4845681abd4aee8bc8460161369913681e576da12208b049193a75b503156fad833c1fa6f307f1f0c025bc62847cc651f7b1061108e32fb13c429476f5c06415ed01ebd192b00494ac537dec76f12a2dc0411467093a11524a1aba0c1541fec65898edb08e3c8acd76adee8ac85694218d041fe1b8a13cd78174fd2f8bd60c570a113c516564e0a7623e450d0411a4ecb330bda09af82ceda9185ad58e6942161e2e228425feb738d1a07e35325d279e3dd1600567ae1895bb24f7b0409645f2ff62b68d5871d20f46b969d0909b382c20a643a331fe08dcdc07cd48c43217ba29d3c30801d8d9b54bca8f726d8813f3cfd06ea203b7a0f0f51940208a1ebc76e2f0391b8be266584187b18263f01cba2062ab481d07e33f3d16456bcd606906e37c40159fa2ef7640493c82b84cb21d4b037e2c6acad4b600391c3880d4710d86b26ed9f2ca08c027c5762d525cb06b6d8db58ef1d77e7c1eb0198e54cf96cda81fd9810b2b70400026ac360ce291c233872cf4d3f43d0311d13d6c6b573eeb381fcbeb73abf950e6418aee39b63a657e11d0c1a05e3b01c48dd7f35f6803c6688da86cc8a1902f30c764b9a03c556099400b477bd99834bbf0ad20727176280dd1b50105a098f253be55f46faf3b8158f307d812922b25a80d832db3777064c740ab611f01ec7c865aa2e698291ed428733fd31db581975fd31828ec81d8145623f715961323e373b404e3ea3e4ccf2a0d56c02fdc04c2edfe34858268f481b981dfff2d2783c0947f8568217538b6da0599ca3abc135a354048e69091f80a1aeddc4b48119039a7e28b04985b80a7150f9b39b0e47c0895921d935608c38daa73821210aaa3a25ffbbb781361c13dde8ba803c101d6451c0bc94510c381203e4355cca15ce5cf70023c4485af5351cc801e1ec8d0ab7d05102f5f1c0748939530944f7aee2041aabfdc2adb96f10380591fb287423bbb58ca80d9183fe243da6f05c8077b19dcf69f91bb40679924a994dd50609be9f81923ca744e8f0e11b980d8671eee65c86de00be524ab883082cee5009e02e4937ab459a6def740183b2e42b6b446a7815ae49838452cb446b3f8805496143c1fb46742ea02ae9cc4559c4899202724935f951d497482d1f80993420803770c68dd804adb613cf672d4dc04615276fbf852f17972408112793ff07fe07d3bb807fe8e573afaf4bdc07bca50401f59419878cd501e515a88800da3fb7800d5b7cd970cc1d7100d6d4a33b785d596446b8e034a8035352584bf2f2015cb75d42c381412016c394bd7751d89f25b5cc0595ef99216acdb2de8022227f7b3eae7afa0259d2a2574c1cadf8aa610092e232932f9dad5bd8031f87ded9810ff5803b62559d846283c8b632400e618d9460ac73b17c00400841abd30c15080570caddd7d6359eea622a014ce9c98ef5ea81efa003b6aca8b1d5896b006ec960f335150fd20ec14019b94738e23f1125f8000000000000000000062b2cc0d0754cc326a860013d6757802ee863bf800000000000000000000025878380fcf11dc8470007aceaf005dd0c77e else (if k < 2 then 0x1c51a57a89a22071391ac8b6d85a58f8d16159aa3f43de531e656047a2238204e0f120d97219230f46e13ce22248d8969147d87c5c4f23190c0c486f3ad93960b05a05c458b2db61771db306255ca8f90f792d1339e308888dc6ae552cf1189a9089ef1b84f0a5e2d14866811ee1f177e593b437f121b4c2d3db520f372591190b73b5a4248216e60743d43e7ad12777578a263616051f7f418068921e866ed9a4123da012a5707987d8da546fd8764506b27859e8955401e6433d8de791db9fdc5ce0288f10fc4cbb3afbe0c8a8d4475d427b3739be485549be7d8fcd6bdcdebaa1de1fb096dee159d3161a480496378c48f481085b379e4b19ce36662cf83b43f129f3421fb8a2a340e44dd1539032f520c1a6f9f617e2581cc4de07587ec2bc2384549c586719289332511fc2c40efee0044fb36e460acdb8e90fec1f92a854cc8b8cc2ca627424cbc4e880b91c19373016f95e77f31ce20007d659c1e53181944ee8aaa0282ca38ff24b80117b6451269a6763943fafe555ca68d62e3208a4f317003de651f9ae7064d7abcc03217df47188002c410b9585460630eee075f66c7f5c3ea26e18efabcb0e6e87ca0e11014c4af157e2b8c8c419f1d37778cdce07c1e5c4a858e2fe17729691be2052e5b3cc259f1a1842d5bc1a12b613b8f5eeb8c652574e48955f1637440f95c17dd7f12363004ef6d65faf77ee1e74271ef2de802b8e42dd06d8829ab4e7cb65d4705f08bb3289be6b4403c54ce4a359277b39e1d518d910688de3ff797e8e8bc1004a00d2ec6ec47782dcad0779b027bb8a721ae20fc18d7b2603b1e1741d7bcd1a2a2f758ecb8398b4644859ed2b130354424e65b5ca9cf23e2e0394074ac4ec27f1d4d47378ed9c53fad81994698854b7fc13aa1e4805b070707e63da7fb63a074e62d1e8996e86bb7e0d110938a7c0b9dcb8f8b40e4feae8d728c4472e7dcde39577312e5252619e21533a901aae87201641dd49caa0c8d668e382b9ed9af72412df7d9233442ff3ac84da31a422c042f985a65baa321c269743d72e3c979d1031465886b36f77afdd248857097698d3373baa837b9ce7b6773435545b3910c910bfae8881ef34908ac15a510a307bf09c6e4c9d0f5a94b75f6d59b018e21ad3db47424a92215431ce4cb9b7fc458da4aba4fc8341a3ec6dd5c31443b703ad956c4e462a0738d68e84674011aff97501aadba947501264618882935253e67ac905310b645a46e3eb32356bceac778fe95ef7ca308c1111cc021ef9d06928a42683f2d388f887069b0dd71714fe13a84b93e17e22691c94963ae52614458559f41cff4a78d113bb13e28435589f86d82f44532482b84d39a4e280c8c80f3e60011319d8c7689becbda635af4205d88b25d06927a8eca04f1c656691972cbbc331e0edd75eebef8e234cf0b9117d194107a2939489c4027bb750bf723065155dd364f7715195045016e232b8732f4f77f2a1349032a7fd7380420c7dcbbd7b77d77a449e3722d446ba9e00cc15b25626141bb2792f2b8d518b1d781143da4385812b245988e3d92df42482cb04b2c7b3492b249c8430d00f0e62b2e04303e35f0b111e0d0dffabb6e9689461e2d1a8728e17860791e353841cb2116ee0315e23f42e23def4592e124d869e2b6b12c548bea53c3995f93a8ad003122b4478108399d6ac65a241dbbae380476df7178ae78d4da8caf6727f6705588fd208538c1264b8474171bb221807bea2e826f26ceaef1784c1f7f0a91214c13231bded9788c8fad97197c8f4845bde1e6600c30c42ad513214e245f349329b29b301153a3335191c21898b56ebcfcc341563b5cb940294492ade814ed74a62222aca478beaf7d56166437a5affc124e1f8cef05189330d4a70accdcc8435cd345e8a038e0a2c350f578e441facb97db68a11281acba93292599884ca54e28e5d7b20c57435ec7705c910c45e74f13e253c696519d6cf34105b6eb7ecb937ce08ac38bdbf84cd94abb7d6e42744aebbf99281e4e6a203b340b20034d9c4153d67be04e2b0a5054733c4d896be27e93805acd83f7f4f2b2e881bf0029e76f6fe21adeb06d0ae309912babb93199e5f9a87d1334a369c2a80f052a81ef8086a35d557666a12e25b21e6b805b6f360f6500f691746aedb8a3023e2097573bea3774a02544bddfec5a4905a6e1e4f553f006b337591416a7ca23410b310f3c83449898b15427bc9bfce03ba96fdb4ac223a42279a0fa066b3778e130ed20911334f2d8a837089c87568e60982f2183904e0d5f590bdb500db5eb4111e26a7edb0584e153a0e6ff4f0a18580edb899cd3ee28ec61d202a7f9c2344dcd5840b48812761c65a9f776ca284f212efe7e2607bd5feda7a7d04589c96a1405580d4f037d7d400ac9b0856025506fd0da3e3b553d9ebb08913b3520fed3e009e86dc96c4392b1ecd204981dfb9e3f91a6bd2de1f10e27a8684455483f3e0d7c87371bf93936e890c5bf43714285f1d689de2144ecb22c7112c5e7a1a80274d343d3cea511d117ee77683ff6e16b9984189ea8566aabea34f8340ee7c5230dfefbc2312afe8ffb2ab57184b3708113f7bc55cdd5189f8663b8d3d2c7222eb045069fea1efc37bc1f13e00fe28357379fe58df40 else 0x2d1ccb450d8f4fccd9b1092ea403c8de118b96145f4345204599a6c1dce59b00802599c754a435d565dacc56a5f20be0608bd86904d1d52f750ba0b24d175541c3518546b134bc22fd6dffd91adbe9790d2cc127540c597496274b744d0b91ad3cd4f7576b33427c88a62ddd2ee1a4105f73c2894e82c09fd8594593b95e9a790af08b9f913cf546fe05d434b389271043a1d2578ad4a9366bd2a1134a665e7617c156cd6e4870b9869ca5984149a7ba8ae0368f9d7aac86f268b56bdb5740638204c51a1710d45b8e924891d75959e2ce05067452224d03bd7cfd51e2e4ed596a52de1aa47de79d5c64ec2af7e2acdb9754cf099e18afd1f51ca73a06ada05b4357b4f0ff44bc9da556703780dcde858a33775600874e86b6959f2a0b586b5c5ca58c169bb8a9bcc3035f656827266572c0d9ef396b1a8693d1690d785cddf18c707795157650a0d813a93ccb7ed8345cf8cccfbe3ae72ce1b0a85a31928b4f029e6c5bc33dc63a88194a0309af0c63662fb834c594364960ee649bb9e253454ac9127eac0f232484619a4beef4b19a1d14b186cfbc30aac9b63c8a57a3bac39cc01a5063f92c3fd62c4c969c26479610daca8c1c754ac79948d42d66fa49ab1acc6c31898c40e0bb9b8bece2be1b73de0956c37cf428d68d17d0f51973f18b27b0ff5cdb7a8fdc683857436b233ff058fc5e651252fb7ee4f074453119362630e8b94a39fff58ad86dcfa4fe9e9373d0a13adb53f391ac650619aec3fd87a2c9c9ef0fa1590dac6af93288737994056ffddb3fc3c1e4c2069898c25d2ead2166252ae1b740bc868ffaef427c70ff2cba6db368981afb163a5d7f15efc029a554371eb1aabc22adea4f0686a879efb5e852fea2632b8c35dcb2946c6ca986eaac632b2f84bd89cfe48f63a16b8b0a5f3cec71f7defcd118e2cd9510de334814327557b937df24f4789e6dec4bd4b18fcfbff8637b4e4ef29e1be22c7e6e3b26f826b84bed754efe96f17838b22c0b46ac2f2bb68453437fc71f7fc4a7df24ce974851eee4de152ebb664bc39997de75f862ca58706978943972a3e898c4b074541443d725cdf6ca40b5c5db7b0d9339490e1b47da15f7527d92f6d2838d87aefaf4b88fd92f0f484f896445a628e1c1a453811303cfa25aa2c22ef7be333316ec1322c133c3adf5bc11451437fb90b9b0c285f24acd8a417566d956e2d8c664bc343042c00f0c0ca18706a14b5ab0c2be8948dcf257e22d8a385a816ca406e2545e50d26a9410e1bc81e909f867d927018826525213034b3d419610caae80bb72f6427e1c54d06559765afc249cf93fd0205ca8796549b2f4146267f075efc84f438e471c012ac61fa48b391b0af1851d812c5d8664c1b2f3ec82203c89d8723ef1e967b223f8905a9d01651b7002e5823acd600c63e10fc97ee1390e56bb758e0b1d7f91e9d3b063bc3f11c8af17d9c4f8161b030bfd0426e1ccbafb3cd2af3002390ba7b22ed94c2495bd233bbd880f87760755a4d439d4610365318202469ba2cd020b412482b2e767db7fc2f47fd748c09987422ff8135b484088c2bbfe57c0c6f11455c58d07e9560703c6beb71310e93b6451ae9218191640ef8ac45bbb30caa5c1a28c37abb7dc91ab625e1d4654747ac18b0422855788b7377295f9525a348365aaf89f218c764b43acad2cc2f1f6a0a448531d235a46f42629ff8696a84dc720dfcd9549587612729716a4bc1887ff981533cd18a485367ad39c710a173523b6b9290ed1fee4ff253f8390de9f774e58d8c620a5a09a8c7991c5961e1bf324e1dc38d5a8b540d08217aa3b68c8179748148e3354ac70ce886d860d84943bc697c329a0fa12427048ebb70e6a42928d2a6af927f0dc27ef30d0918780de890519f9c2883d6b51325f8af81c5111ed6b97b802f93202d79210f11e4720425308590599d0f4a5ecfa21ca0fd1af014627931bcaa9623e1e4427fb5cd2b30c2070cf1440802d7f793fac35ae60e704058eca724743c475006f9a15a16405ce8b4ff4c13b2c27abb6bc049619b154bad788d87911aa19986744307fb097cca1331682c4ec3ed6b98fee79971abc19190f11bab3a76e7e858fd4f1f8a937282cc09c60dabe532fe7cfcda1d822e1e024d0eb710490a1f67ae68518d673749367435ae60dd692663aefe4543c475282082846163e4b1ba8969b5bdf52684b6bc02c3b8809c0475489879157528ed3aa4307b8dc5df8a4bd532a4c75ed8472940de0871bcb1110f33918e3a155b868f50b74c2329c8dbc097c49b21bc11bbf041bb9d21e1e895533d468b30e1e5f8134b855919e592d3a36752097b4ae91a04a4343d57c7396d4a161e3c3b41a237bd3ca4b255d76d4d8b97ea35b92c1c8587b3aa969f4baa440776f131e179d71f944a274db61a7a6cf9cecb751090f78c204105fa7888eccfaed24ba90324c9327db53648985be0f06ee20e1ece710e5c9eb5101d58341f0684cccd392400b6752b88e1717b0e7a4143d564815b0e5ba1e3a2cf677cc66284f7243676d4d8dba05a8eeb5308187b3a60aacb1df44073533ebda920478d047d98db617b6dec771839d9010f7923cc4e4ec4888e4998c7faae27d7188e8b9b53651c224a23b3d41fe1ece5c14edb74910)) else (if k < 4 then 0x3e98eb3c670d79137a489229185cd0da7c7e891e7f42fd2f2a53c2451967ca3e30fdd49c2b0d48c66529690b2a3ca6535d0fd85fef704c15f69330f82be8808b6ece03a90f54a5f8cd3a789830cf29f90c07220e8b3193669ee204d12b6d6114f520bb14a5a509e8eba0e2403ee17fbcc23b980c4cc3d7d1dc3decbca72da3f17a9186200da84f5bd327d42fd292f6efb2b1967a6c71b2d50399e0347972529690ada1cc0681ccf985fef7105454ba330f3bd87a4e5e4d7b9a8e966a46195fdad553d9bc1f10bf49475c2c6e5659e5446a7e55447c9a11bfdd4a5a3e0902c03905e3de17fbe1b9c14d96cc3c61bfbebfa256b152359d297e2840bc68237c3c7b4301d560923de119a7835edc2d18edfa8a4667e53620f26d6dad6acfcf586085fd751923ab38ef513360f2ace4b588c384a78f7cc43f0c1c8cf1e90c1a4e691575a0679dc6d3cbedde5603c51741150b5ace40a69c47dc3ce1847c5b8fba7dcd03b4704bcf380be8cc22c24aa498b6e94aac2116a79430b5e8bbcf5f9da27600dbd06e2e620fa4538c54f8bc7e3a27672b54f1861b8ffb532e3e348eae782fc61201a8de89da2aabcba92f858314701e10c40d16ede667c699d39ad6f31a2f36f3d12859570fe9c22529133003be1895177c4510c4d43a2ce12fd87e00d16a22acaaaf31b148a49ac93277431030a3c507c71a673ccd3e7f2a1530c14409d55c3f937337cfd7e18ed8625475e9433ea350e67fde7ec70b68414877c2ac53193013c202fdf1d90c5460eeccdec26a9cacc6563acdabf7ad0dc99570ff39ee4c090eda3ae18950b53d71cd0d4391338058aefcdf34a19342b14c0b8f09182bfbe7543151f238fb6915aa7199cbb9796fc3a6142dab568f04bcfadc17d5a4e9862f3b46ed8b24b58e21a62c9f45145c44851deade90b119a95f89949d10c6876c9dc7e526b9c202985f8681a786d090c95d680a4b18289b4b239e18e500de429ce4d837fa0fe832b3a9b10a0fbbabdfbf2dabdac45c5873431f234edb5ddbdb26f67a8a33a2467fb241abb575a06595a47b1abe0e586393b770f4578b60ddb6771f170e0d10e82bfcaf7ef7a9f1184c9d29c90c7c939b7215dd6c9b93b4e2c01002ee890450d6093c03337ec0520a38e190d66f79cf17ada36e13d5ebf98b3bd5206432c45303b706de34f0871432437405da5691b66d364089bfa9edf08407ca5824f7b33e5ccc0874e186434ffcd50c5a368d9544006459f7962c8061cb114b4173060e93c81c10c90ed7cd2dd6d6d9b0781290700be2e10ff94963beec683203078a337e19367ca4763894dc35c8f9cc9faf50a2f9fccb2caa8cc9bb237a02926f43296574a4c1035ba6b05e7baf8fc3dd693f4db59ba76c1ba7ca926fcdd8657f855cfa2ca378d4f3cc75cdc4f52167e03eb2aa385606b23844e1b90ca58f1aa6c6166e9a7b824e7412175398fad8d66e9b687ee72fee4236e196010e93e53d6de34b1233ecfae319ad9f3522d0fdc43dd3a6d42a26d432ea4c3c25ef75be68d6a8d156a3ca49e3e1e859ba76e5f5a998173cd98657f7f6a0b4cab78d0964ba62908f8ab47ba56b43f63b8719d0fb4a9b10cbaa4daa4e8f06f99efea0c0ba3bcebd4f61b96a13adee93a41927c35e198ababc9df3e2e0339a1d55142ce6aac9e9d92d751089ec89b613326b4334082cd1c1ef1c266a8d7eb177a913683cef55b4f53fa4fe8577430d5866d75a54e06f7b88cc3b6cdff5e919aba79472b5d462c9ac537451e1a90ccff454292e9e709964a69c52947c9ad8f15f96a1440b9dd8fdd6d034e1989f33540a6c0e03283c4b88ca9588839e060ad7517529b2071fc02694333fef88647d8dc2647c9f2792b220d983bc035b4f436e4a86244bccd1866d8c767f4c89388c7e37ffde9a6b7cca76e90b768aade4935e39d31a10ce63db5681d5c7198d9bc65913c6713f4eca3570658d000cc1f7e8e33e19e2dc5cc87304e4316e14636617bfe819d6e82e3f37d549ff10b01467433f28a496e9599ca62517c12ef51ceeef3a9135c196a46ea2998f4c4cd8678ad3705b842390c38daa0846ce075d2748aeb8fcdc829f82d015c1990cfca68dfebae172984f0fbc21c74d92b0e7e6d7065ba16d84761fb632e19e29cd46113bee43058e2a9426cc93001cd6fae3f3391f49feedfc665433f2eb366f6c85ca60276e1e9524132d8396245ce3572797ca59d22cc986841feecab024b98bf3a5c0ad7e14c730722d2ba9082c92968a2aa59910d13d59c258de77397c4be618d41215de4e32b976b4a2ec5431d72ea31e1a3ee78858e79ee82f44656b9027c5eb39c3f92ea4216c4ea10d9826634344f458b4f2531ce5dfea7cea9dc30d27383365ce35fdfcd08283c38c586841342cd0554398bae9153965141fda86fcf4b8fcfcb9392d079fb1890cfc7765ca3d0c72973aa2aed5509f8460de6f5738d622e9a161233430e1a107803107466e62e30485ead8b53b011ba812e3f3feabaaeb956b261433f1cc413cc2b1ca5bd6b450fdaf2bc8b370475ce351273f546dd940c1868428ee951e04b98b699bbaa4193ff4a46d712b8fd02a32afc0d3a91810cfc6ea7705a387296b0cdcb5409ec4780d9b35738d14c8f10eda1452fe1a10eb36eada4ee6 else (if k < 5 then 0x509046d7472357e78ae1c3a24d7b724885cb4bf89f42b72d551034bed52a08f4673e11b499b65bea744344adf3323a0d7f13d856a9eea6936982a13ffc0d64e3de7781eb73948935ea0c8317812a2a790adcb8d1eddd4f54a7db32abbc530d54496d3b9140678f7514679de34ee15c86b1e32f1a2aa4f6dcb14f76cf2fa6ad80922b422cae3c5a74a929d42baed73b6e5b0d569e4a6ce942a9c99d55ab3545ceea1ca53471f18d3985799dac57c9adab13b729de9c2e1cc262b4cb08c6b17a0e03f8e354a710afac634105c2d56a74a0d3197f03afdc5685e11a70b24b0ca387a0e4de1604a5adee0e8eae4e4b96c14fdf614162ce4d2381644d32e34445ec9b42c27a1b08810715e9c062a0a1d6f66d52597be469c2d859295956d5d35858128852eb0fbab936ea63f17a077a25eb25c48e058b813a9b3848da690b09edd711d29c57a6b9171375971b24456380d1da555882652322dd4ce16233626bf56a8b04d29c7290207174a8ac49323e7f18bd8629c287e9942c6530016cc56d6299c2c42f1e9f24ce25844948366fd71cbe1709413185907f638139c62c932641aad8cb8e4a8aafeda8f9fcfd4a8209c6f72610b1942b295cd9e58a628614aae67583f415ea4520d990b02774bb5044be16422af02044c8b24c088074450c0dd67abadaa44e6fb9a42dce374c9742ca3a89e93cd05669780847cf55a5e2b7570d8490358c4e0282815812d859861571fdc48ad12de027b501548fb56ad7f892d39e485fe293e06a590b38a0fe7846725aa597e9c9ebff6b47c159c7d240d670324a41c38d4ae1661817cf47d04b44ae7a324cf01e709d2b120a4b4e61780224d8bcc9542ce29b4e14ca496a953ef14910cce18d555d6349d03ba5d62f727fb92985a04963235c5bad9295d505db6ec2921aab10c92d39e512c79461b0a510b38a0ed119f4d5aa50799c21e3ba8ced954ea52740e6a385ee6ea5a49e16812d7445c262b649c718eba063e3660aa766a51b5095f1113785e09342d2249f18ebb116e92fe00a4694ef4ab4549f149d03aa879a71e50792585a04a5de0ee242d924dbc6f0eda29ed6ca8a66946d385451c747ccfa490b489c834b294b5ba47774972eab8e7eb1501d52740f6b21cf7095d048e16811d57008924b648a6ecbe6b6fe12eb29ddca51b4b0d99673e424e9142d22a2fdc1c6916e90bde4aa80675c40a536fc4a9ced867b09b251d52185a86270827657ae1205c20d37f206793ca64789606799abbb9316b32410b58f1957fed5b5ca3e7900ff7acdfd3e54b6012da62c3a22c38868c47e16c240c238a78aba47873c2370ea2b4992946225e7eba1bd42e447a88f42da54d78c8cf3d768e7ecd1a35e25b07a524084c361c45581f63b8351d85b8ca954339942f11bde5caa143f91deea3e94979fb4bab52345fe2a390b694cf4f358995da357e5f68e5aecbc5546a312da66a1fcf1e0531e46e16c200e757154eba466806eb826a618e628ae825e7eb9fb9c52cc3d08d42da54dbb8f9199768c4090552adb84406511134b699da84a6eed9d751985b07cf7cbb44bae917622e01381e8c5c0a18b0979fac68417e32d01a310b69559d2f85105da2c86a8e9f6af5b37541e5930d82e716bd44618d45e16e36fb90b7f1cbc45492506590814d2f2816ca64e1eef403c8c8b1c8b42de882dfd776117a8a02fef2e7438e90a4fe1d4d026adba5c95c218d1585c14a576c6bac2f912e781182f378e5e09f2c4993882167e849c2c22290b7a19ffc39c285ea23924c8ea4d336ddd3d29530d86de9c42dce14644e16e32c94cc3be0bc442ab7209a7917125a77f4264e1f74e05c9bd7e88942de87a287ee78d7a87c64da3723f41e984eb254d026147e4030f04bd1185c154886c61772f90e6e73b53afaa826c9ccce9ad100e197a14d80a2210b8b3a73e13a9d5fa1aa1333b175374fe5386ad373a57a9d15f82ed243e1727c15d338a8cc0430cb435c01ceb68026e77271a549cfc2ddf4e9a8742e722e6351ebd582858a910de522ad7244d8324e9ab94811bea53aa90d85d29ec9ef7ce530909f77c13bdc6123509a6ec9e01907f8bd7552d3a190badf1ec696e6b61a11b4035e3f6dbcdf933ae93d9b470c312ab555242e176d6457b674cac441ef2402fce8acf7fa64fea7e66d1712352776a68542efdd3425dc0c58a834f9c5dc338ef2bc4c5415032df4ee4ad85e45d0985e41f568c0dc93190581fbd391506073a98106a131c2452bdda3cdca110bd10fcd4be83063a08c9a125745b6c3f12ef1543fb83058dc10dddd41e17b3cb97f848c4c840d1eff7b7f51fa9e25b8428b26e8748ac43563e8342f8b0c8a13206992811564e70e122c1944b24c51cad6075c6ba7c1210585f5d3ee924225329010e0946676a3b11a95b22a461909e0b400f567a090bf49b8529d4f6659ffe2a36736f5cb0152a34d472b5c97e6140318240e17d74ab6bb6c08ca3fb52b048a7e5db2b2520aa91863086d292571688142fd28233c0ba89967edc07b696769cf1c49f5951cad8458813a712d50185f5d16aade5a8328fc9bdf644b597d2a29353aa46170faadc675e00a010bf4bf451c9609659f6ff8332f6e150fdd257854a5a59b58df5c72dc3fe17fbc1d0074e64cc else 0x62eb47163fa077ceab7d5f1e4697081edf2f5764bf42957f2177f8e552ac5425a5df2e956cae6f5df3c25c6e5e80b5c47197d8527e226da1425a51895c5357a01f31918de200791a5a9246bdd01c62f90a55fdbb93ead44ab1067fcd145596d431bb088f3d24876d6a94ecaf5ee14b8732c8b74289661c2f09cb308088bfb73a29e469834241dd278babd42957e371006fb52ac2f1cca252a93e0686e2683cf48fc4bfb275fc5979852e1ea1638c9b25984bb7ca1c0a86b70cdbb18791a63f361002f6b7af10a55f666d842f84ab0726cc8cab33011a5b62b8f3d23bef41fc4562f5de14b87cfc68b3ae96609ae094d1144a2f4b69e89eadf2d872a29c4ca2bb4298a420a00630d2ec0a1dbd9230e0879f6cef33dc3393bb7a8f7d8f975853473c4881747a61801bf9c1d8cf7e4e4d94287c551660efdf4ce87ae90a6f4113bdc2444cafde884572f1a3f749b14dcfa477167cad43a3515ce14eb37c273e5a49a5f73276adbb0fca2c3602d9f7c95905535a83cd8b9429efe9e894183936be5282f580cfb09bd6bb7e3f60784f6aacfeeaa57185412dce9a72e1a717b7d8153b90daa022d6d427df25b0b9dfb57a1c2e10a7bf6a71f77634daf4ac533d2ce5ff39dac714fd81cacc97b8759035be1504c9370a10a89c5e4bb7b1fcaff28d7356739fe3db225680d02bbeb742a2354997ee9813abc03cd313feebda586a80a402ef9080dfb067b5d6d8547a37e9e8e77a7976e0b0b6f0cd08d22d465c7f8f8337d2f7b7f25ad90a88c2c6c3e5924eaeb73b53c009c16805a7948fd823288633b804f65ae150475256d0d909c5d24c608eb9d002d3b4cba9fe3df940ad39ed5e4b542a231b24f8f3ad3ab9b62e1b1f5b3e59e694973f608d73b51270f8916985411c9dbabd16a717245c7b25d0d001d4d1f767df2c1590c804a655ad10a7ba3968ff1ad4dae23e8deb0ad5e1771a2b7cfd822beb4f460d95a59e15047a9d0c7fce9c5bfe3b7ae4d7b6ea6b43019f7cb2d1717972480cb3429ee6d84ebbc9936b7695466cdb708614681263f60887d548e1a338565854120b86eb7f5a716dac77a80c5b92eb2cf8947f8f51b1721b0c69eac90a88eba801b4224ead90ca7b36626d57d99ddb900bb1e24db4e9e04158e151f314e15668c9e5ad8160c9e9efe581b3949204af09a6841d8f9aab142a59382efee8413eb51d31a0ad5bddee966db6402ec85ff9ee0e0fd9618547cb9f5a942627969148ff3e4611ca90cd1b2812bba00b6abfc79cac10a96551e50dfee4facfdda1cce78efc0a198ff503f3bc62f019395fa57e153a2e86de4f96a059b24626f7c672e4932f8fa0b2002c609c907666af42a8f6b5909e7c542b2d1c11a8a25c13e865a4241cb0d5c4d300655fd5d855552cb5bd1b4a89647e0704da438af62caaca82c8077f26a3d6641ab90aa3d50d25ca3950ac6b132f1366f5b1a194221072c2e9f37420c96e56e155550fdf396cca2588cccb0221e90690325d5a0b2024d0c6ddcbac2ad42a8f4e6059806142b086ecda978b4f384646ce40fcff41fb1228dc0159854e7de29abb4a2815fe89537e6f23a54ec83e4812bf8f73ee1004af2b10a961f8ba5a39a4fabd86d86e9fa9b1d858f45503f3ef4993c52264655e153a035893f4cca0576795f8f1cc5afb8b1c1c20b1fc49c451693fb0ab42a8fa103b1df6942ae3cac2558d4dd92e6335b41caf2bd5df0e4def555855569a7a9ee6c2895b547b5ba3cd306eec5cfc8463d123e49324f8b2a90ab1c5e04d8a1351ab45f9e674dd94320d8a6850a636136920b027ac54e15718620de5916a45642ce0286fa9ca7331261a118f598e042af4694a942ac70523ee20bd46abf357739921f46b861fe64298d68cd0574c0c6951855c6311ab408b29156c23ad9c84b06f06c36128463dba8e0f6273902a10ab1bca78eb0cf51aab3bc5fd6c00e59b9858b50a634c1a1586099d653e157198b2e221eea4551e68166fdfe5dd7308a8a17fdac8eb675d0c6ea742aff82ec7912654aa9aab5f0579ab776560c7543669657ab751b70854d85637c200f2cf0299523153d24d3aaa91ac0f2e879ae72054a32084e2990ace16142405a553aa21abed9cd1bc791980ae90d9a6b332b7b6cd9052e158de09afa3b0aa653fa5c8b84c00e3022feef21e6b955abf6d66ee6a542b385eb4cb94154ea762cd364a15d9a5f5f901443447da3a6559d2e949856aa1ee30c5b22a14da1edd13ab919940be84a879af0203933d4d1b2910ace0dfabe6f8953a98fc9f49cac3b31f97bd250d9aa84f7d4798d4f51e158da9af91ceaea652d6b1cad4a12f44aaf53621e6baace2255305b4a342b384b890249e14ea51ba2f84e06b3c085e58f44343fb7cdb6ad042545856aa9485a13f22a14913da7c57e53f3f8bc166879af02525291791c2890ace0df1d426fc53a8fe0fb293f5d6a0b576f5910d0f798f0e1e55a950e15aaabbecc2b46a851b34da30a01db1cd2eb7ca1e6bd673d533a08a2a142b3823d8821f854ea2d4fb68b77acc20d5d21c44343cfc8465cade0141856aabc5132d3faa14486dbb48513c9956b9a808935f52da87e41f41a810adcae7f65f93f54a86c7d97f8804d58717219110d10a0625ff63b2f4fe15aa9ac4bdf022a8))) else (if k < 9 then (if k < 7 then 0x759e0a2155aa99b0c4190d1a385a02ceaf8698b4df42797f9cc49597d02eaa552834fababfd282d3c3408a95f13d78f253dbd84f05896f5c0b7201d41d36c406bd8b0b5050bc68e162bc330fca13537909e601f8e8c91740ba5dfc640e98a7297e08e00d362d824f9902e2086ee13d6ae6399de02827470a534a3600463ec0f511aa05d04d6f4e6631add427c2b5396f0f5906e84ab09f2d7401dec819c535a8bab2e6d9eac701b984fb03f0db5bc8211cf684dd9c6c7a73c3029d26a817c1f43718607837109f0a7e91aad6741b9c7695325bbc423f204030d3630dc36ff9d83466de13d68a73900ba6827343932eee15f60b3405979aa05eb19ea62db8fcdb427c2a34523805506e5f0af86901a4fc1e8065134d8c576b7aad829c5b584f5a13fb3a537a09cab4819598bc4fe0d002e86a8176b8b66dfcc95b6909f0ab8e6e132b41b930f5de4082cf67c1ff258d6a2bf9e01a354fe46ce13ec2ce4dd55b8847216bb24cf5c04ba73fbdc9b08513505ed5f4850d9427ee1060ea87250ae3971d40c730e970d7f2dc367892e2f459a2d82db185007a4150e1a5a19c6018de0c01e340ecfdbfa6dc1055b817e65f233610a0665d9dd506743b89a9e33046d36b6d9fa484d9e253b7ea2e1bec16be1401e37480524a8670ea196c056bba687bf2229b08549d231b88a2aad7427edeb3d9e01090ae13df5187e7655e947df68367892e0dbec7545c9ad85007a442cfb24219c14f79a7362e83f4cfb5146dc0f6518ec2ad101b590a067021a26a9f43b80463328ede1ebb79f56b0d9e253bef372224766ae1401e36adcf712866fbdb3e0bde8dd58e3e8679b703c344fb1aa73b4d542819cfa84239b90edee550843067021ef7cbf13678986299eb8a8fa1a985007679c57f97219bc9e8326fad1e987ef8e246dc0ecaaf2905459e3510a0676c8c005d343b76e4f6e930b0987adf08d0dd214609e0d1e873369e141808ec5f5aa4886e91a11be57c8bdfcbdeab9bd8154ce58f2cfd8ed3428465425377b0512dc8d576fbec8a9df47b879374855b11575224ff5a58505ff50dbc12c221b7eef54ba4473edb8f67326f604e3486770265d3490a1199ee6459f044b6d8682a72aeb0c23debaf0e05fdf3fdecb524a968e142e6c6d6ddc728a6d65e78d339677c09bd4ef1c3fe3354199b2dd90d14287355d03509b116da3605fc1956e146b7a50038e792e8c94605904da185113bd4c37d03231b3408501fe3a4f738f4042729ebbfc84e3207433410a281bdb81a4cf46b642a1df9b601fd315e6d0ce6dc9bd665d75a70067e145b8615bef1628e6c3a7028a3cc60840bcb329ca7b179ceaf656beecf428a05354e007a91ad7df3ed359bacf8ea7918738e7a05d6f4a32466d9d8511324d47527c231ae934bc0163675b24f1952729ec1a1eb1e6774b3390a2817df6d941246b5ad03f1a7fbd2a4f9e1f30e6dc82380bdd3048c66e145b9850d954668e6b0f4e05dd28510423c1781d0f6bd9b77e093dcecd428ce32fdb097991ed58930f40ba1c9f9577e143a868cb00d44e4c5dd99851ca8391dcfc2241a9e7974233ae0c198ef26a75dc8076f8a9640f23310a3f16397449fd48b5179bbe4ae21c1a8ddd164ed57c670aa15cedae65e1489be44392e5c9269e48a9afa41cc999bb7bd1dded121d571e2e584cb4292aa45aada73126d333ccda0ed198e8e76a9d3c254e9156ed6224259585283cad4ec1f5251a53d149ef767e50c2ecb7a7919f2d55ca3d006db290a564bbc15bfc54ab4825420b76f63af99d8384f095430350dccb79b64e14a0ec56dfad089468ba159766773d58fbae021e467a2645840a1408c9429594cdf20fe0d2ad0df0bb8dbc5e2727757263cf49660b9ef567e7d91852e19358012a3259a093fbd47bc8d8ee8ea4927ab868162809a087a3210a62181c5afa154bb3ed41333a1baf4015d35acf70f32246ffd61a0663e14d00ae637adbc98679008cf01856816dba4479eae1ac35804a0802ec74298857a5ce7da12ece8b2a529a96935d1743b33cf4a17d234f1599218d852e10fa8a0c59a599bec91f88490de6fee7da67ab86812d7ff75d1fb190a621821473c674bb3585ce5ad794c7d21ce7d8f3d291e559273d94362e14b83b00e774dc9666665395cf94e6328b9a8d1eae18e5674ae287b6c5429886df48361192ecc37e0bfa4a231cf07303d3cf4a5f91d56c236d589852e0da08f4017a5997464cb14975aa522e56be7ab85d931fdb6b4dbb110a622000ddcd224bb2c39c7de1a9086921c9a08f3d29dea572bb24a961e14b831f965e68296653ce4d47edc61119390d29e46919820797c3f9cc34295835aa34dc1d2ac9e533877a3c6282971cc73c25a3712d76c46401858527fd7b3c37f125192a15936a20fa2bf4e2fd6791a3ec5d4c209e683090a561332d885fa4ab22f0bb587ffaefa8dc4c38f3d2642ba5019a5c960e14b85dd9643738966413da0f8b45afc2db87179e4690133a2339a578c14295848208725e12ac79351ee6174f48fe709533cf492e954292a4ee981852e1c294695082598dfe0aa46feca22f2e08ee7ab8008e224bdee703010a6266edec87034bb19ab20c83a72277f9bfe6cf3d25b2150c985ca05fe14b864a8185eba96 else (if k < 8 then 0x889601a2bea3e1a80cb4bc92e39b2097503019f4ff424c536273f9938bb109340e50b236f56a9649d262fc10ffdc69178c9fd849afd920cb2e217a1ff51475c619384832bf7e4b8e725d824780f223f909314a1be848772ec3d8786a81fb72d55256b8498bef626aa2243cd47ee126bfe907d22105e87649db9f7a8d68454ab02134c20a6f1a65a6680fd424ead497ef18e8bf0e30a108d89696a4b951262700c21f5b9896ac89f9849fb73ee6a2e11821b302026796bdd1dd298944ed28126ea5bb9f103f109442aa163413630c33fe18e5a8ea959a251dac9c030f9937c7b9ed57de127ed8c599d6b6608633808f4539fc8ac4a147134c243471b1939a00fb424eab2ef5997a8bf0bce91706bccca22093db12700be8b1daa0f3769f5849fb961716629982166c484afc864b73f271a84ed268291753292febe90944398055a2a030c2a76f8192010fc01e4cfd89f469f4c2f59aa3387ce129204c4861d46628502ae58557e6cb044978b141d0d2f92dab01db8f94253732cba4e1c4c7096d04f28eb47dbb192a3928a28a855f64936b55f184a94cf1ca966899211a96404b759cfa7f24ab65215f2f03d872a5753e1095768858fbabe32c20f1bfb8f9cf53d3e481fca5cd90cf62bbd8a7b7be12b87875f056da6683d2195748975b7a648dd114857d569d60493b66f74255d9c414c907ccb070bf7d9a7f67b589916c52973639927abbda461ed84ae1e7af5882a19a0ce783b6bf161366b223ce53b7969ed8c76ca87bd90961145212797f33c176e3923d0608731a4342ca5cd90d07ba7809db7ae12b878749c89ca6682a1afc7ae24466c9c841714ede50c9bbd70d560f5425845727daaccccf04ab41d842b950109903502a442bbdb07bcd2375e984b2fa4223dfa29a20826520142bd043171fce25559185496df39cffbd1096ad4ba861abb34c0dec5debf7440a53a3e64cac53ab099bc0643df79e12df6e58b6a7266a817186a5597e0b096c7a5a955646ffd0cee0ddf2f3425ab49f38b3d38d3024b1443ff6a16f1e8efd92b14e678011f5dcaa5e584b7de376fd9a19aa0366453bd3f2e05471d5f456fa7a307231478643c90974a8a5687f6735c046cd793345aa500e39874af9649f4cbb9c710a78e12f32cc04691f46c8041a5d15f15bb7c3c709f15be9edafe4b447f92f1425d29f8bd70e74d6ffeb6db9aaac8c4658dc602be58f66f4135ff239e184bccd17f356349b1fea72493dd35376b91af06589bc0f32b69f0b9cbc1097e8d40b3c47236bfaeef92214e1e7d2e34a9cb2d8bec28aaa744eb77e1307053d03340e6e7f11f79e9f3ed9965c66e49626f0db8f2f67974cef425fa2edb600ee0dafd8c22ad9ce78ff1b8c8ec2be5945c835c2a2cc5dd84bcca04f26b9d1b1f9e8b62cdbab69feb1881e589bc0f2037b7a5fcbb9097e8d42232a4336bf17293c40a7af0ebe2fcc4b2d8a0e43ca25e9e276e130717d3001c746e7de27da68ddcd9c75c5d2a1626f1ccb1691ca4b2ed425fa2564c0d57cdafb2d5bb179f987a7f8b5762cb625b6fddf6089a1d984c1c78756c1679b9f52b8238af55521e7161325a3ccd25f22068ecb3b1098896583d1ded37be7f8b84fad979422e2aef0b61a962f1afa06fa075e131b40038a8c24707cb34ec84356416924536f96f771f1a944fb4952eb4264aa9d9d53cd4e2f8cf1c33aa0e2986f8a2012e571e713c4ea92c05d584cbdcd9acd9871c9f06f4f03d07e692ed13a465bddce1c327b9f7a1ba90992a67355e49e38bde80e9bb5ab12df0e26110b95c722640fe9929a74e132f783d5e43de727b846e52089ec0f55c49b3975fa7197a1c3a7aa8e9426735a9e94e5b0e6f6718166c467822da88e8a2e571d2cee65d8d2f9d184cbdda716897b9c9ebb45ba8a7968f5531135a5d7e98907a5407748ba1099cd91abb743839bd50bc56271a698c7a21344b95c8bca72d1fca4173e132f67cd78ff8e727a55dd01767ff634d43ffa175fa57f5d9604f0cee7426736b0b6b62c0e6f4148540e0c010cff87b162f277265f0d91d0e95cd84d10139b7b0201d1e6faab4eb3b5b4e6d0ec6e5f1f31060a5f0dd8939909a72bcdbde3443abcb98a28ad5ac2d38a1c56cbfdef7eb83a25bf0772e1358abfaa0eaea767927859212945e6f84363e982fefc89bcb236f38e5426c614c89a3bbceef1b7faa0dbbb9b9b98679e30c7fde8bc8eab75ddc984db5c4ec28b431e1e241e3d935b850fb50c58262603498fec74907c39109bbee934d46903cbc227af4e2cd2993461778cc660d825d7aa855a471e13824ac4e14ee87a77f97579122f362ce42c811900283c411ea60cfee34271977947cba54f6ef5bfc60fdfe4b27685426326866537e7270ad19c584e5ce327e8c2b1f1dd8a2b5f0e2425e0f09e9065a0f46d1d953602c38909d0dd7a26348f3ebb8b8d10009695e636129b0cce233248a569877370e13ac40932d079c7e76cbaab90e5df4eb2422c799683d6f7b48773d0ae142743727255dd4cfaed007be8c20466997840b133388b77ffdbeb8fd5c184eb1102c97cc29f9d8d35492f31d733c1077a86741342d092ce62a738109db6a0ab0be7a3fbaf4b6d39addbfd02e0dbe0d022a02feae5f7cc46fe13c165de2e1b4080 else 0x9bcac11aa2eab1e7dd507c0ecb99e7378faaf1b71f4236639e1ed118c9336fb06f5501c3f1e1a9c1b1e002cd51f2abb565e3d846ee0eea00e5492a6cc124075f00852c952e7a3b2e6ac408cd4002ac7908d98cd05105e624cd7187cb2e316df0bea49787800b139d2c97bf2e8ee11bb84d5dbd7ce4a9a95d845f540b3696d46c00ecb9b37c7421746cf1d423662ed215de88933491483e6dc71d76ca88a21d2e42257cb880038639846aa9a9a97c8812267edd0c7dc5230e41507863b2e68a59e7a3b168c7108d98defa1464724ccd7233126814226e69fb8c74b90cd11e5bf58a58de11aaa469c4d2a448996119a1a38d8df8753d038ecb99e5a7774a69e31b4236639fc49b30c933227ecdca54912478a75281e001f9baa003384ae35846ee7ed78c1a092a631b59b2a718faa8f4e0923cd213a66218ea10046908e212ea139ffe25cc3cdc4668970a11d29adac7b47cbe73fd69a4768ce11ccae3847b6ea4c982c9ef24e498bcb1d33460f9d6cfee20283825719423aa76578b09709b2fbf0ef6a2dca5854a61ac1fa3bfeff50fbfcf7e318477729a3197bf93a5e49cceac1e1e345f4b99e4019488df04f921d346108f32e8b2c038b27cba2b2b554448eec5295fc081d61596baf24b4658be11eef6ad5d26965096f858ade5f9748e2d2989906f32fd6150c1dead17423ef22d8c0c9d8a32d569c303a82bb64fa4e352147457c599aab71be2d84800b9f13b97914a59791258245460205492b241bccd0939ced8d2ec5908fbc821b9806128cb089e9de6b93e043e911e8851d11a1b5575abf48ae120030cf19d5605295c43a3301c41ee47d1fcd10d81011c2e510c4331542411ac083563aca72aee74d1a49dcefc1a3abd2218fa3f5021d982262984845faedbaecf95254a8f3246edb88e9746bbc4503a68bbc15f0d51c51090d14e59d39c42aca6ea1c00cff4ef3228c3f48863f1aaaa46e835b89e12117a06ad5cae5494904c6354ec41004d160f1140e917dfdc02637d1342434584f0c6d84ab2886b1140cf9fc958a27412218fe0c65e34739222584845d9e74bbc61524fd9a432fb134e8bf444c24503a00378b8f1a73449090d1873ec7c002ac9d4c00efc55f24eae8760c8baa7abf48183273d88e1222f2801b531656935c9caa11c9e646b50c5291a9b5503c0a14076b11424577433cfb18caf261f749e62d116a35a13c622ea9f3c55465e613e218488bc52e7030295a4b0b6d0130cafa7d741dd446a6d1f4f4fcc201d4410915dedcb14ed52bc93affbf5f430ce4de828348baa838c042bc98c187e1222eda922ffb656922925f182a1c01c2d02981140ecf2d83dd4ac950f424343655ce46f8ab23b8a609c6d452d74a005122191638ae42c1cdd21d84845056a988fb152463e1f6a71e8b9e893f6e44503ac0908afb71a4439090d11e25609952ac8a15f749f849721de7da508baa52cf96b5dfbb886e122308a6d882b05690f5f94e68969df2bcf8db91a9a8dc01c1ee2ef50d42457e27fa54b30af21526e16fc8948b029ecd922ea965fdbbdc35d82198488c13b3bdae995a4171d798c8e3067533cff64503b72d06356b9a1431090d0badb133a32ac807dc0d58262e82ba78c708baa52cbdab8117e185e122308ab031bce568fc2fdaa605d92f94cef1f91a9a610e8a142d6110b42457fb77b81600af1eec8aef49df4f2cb9d96022ea95d1c0ee73c796158488c18a1c820615a3ca64289d79ec75373a90046a694e6161f15ddd429091600c12cffc52bc76e70261b7f27426673e8c8eeff35374856375e84e123501e9dea600588e903356d56a63a49ce563921256c32044354a0b094247c0c3eab3610b31c871a4ef26ef75c99c5ea248d5ad4a13efad5c6118491c47e97ca8416a37dba4ed96b16937d3821648495d4fc9b89be50c21091f01c7f65c732cc6d5245ab9650c47826f0b49235648643aa2c62283e124715d43538e45a8d5daf00195e18f62cdba8927b0019781ed395bd07424a05fac0ace84b71a222cdc29c78e87c9b274248d59b33b63621f420d8491c5222abfad96a3312051c20e34734d35b2a49ebfcfae8abf2425419092819dd6d912c2dc63bf97d27defa784a6a2dc957a7f6a0cc20f58182e12595ac0bcb5a05c8c2b6a6807756eb374d1ec92e39f2d2cf8f19d9105424c510ad4d9ba8bb17bdca8f2a473540e99efc255ea1936e2bdcfe8e09849655b30c4c439722e498535a50f542733343a4b8e7b8e6d71b820e411093144d47657e32ec5a2efd024a064ff3a65500957a8ae7d068e95ec81e125954268161445c8af966060cf724f9c4c83192e39cdee26e14904903424c525f1bfa3f8bb1559dfc8403709e2398b85262fcf056de7156b7205849af573ad825c97a2981f04cfa29fa9a130d524b8e75cc9502ec26240909314824fa92922ec50a04b591889b070e60730957a9d6e289ed64f280e1259496d29900c5c89c79c916c7a3983a4be77927b0b5bfe1f8d8dbd014249ff7a4986d34b712f661c2fdc83760597813255ea6c6a5a7464bba01849652b1e364a097224bb22bfc1cf83a8f2e66a4b8e6a2c3ef8ffea7c0109314ee72c477b2ec47131ff2434008ef65b96098bf0696987e3087b7fe126bf4ea3d31c45e)) else (if k < 10 then 0xaf3730d0d62690930dee9609ddf2b8d47a55351b3f421e317f9ef0324635dd2290318b29d642bd82c14254dd0007867a1c67d843e454b8368338caba6be8531e92d5d1d7a65a291d6a7a2adfa10f4cf908805012f03e9619d72673222b1f00c4c6f38bc53e0657003011b1099ee1108315be59a4e34adfeda08b154f17105e4988ab0bcd842e8f58bbb3d4221f9382417f106b5b619d804f00f5373bc43314f819d58e4a9379ae7984420c1d424b848d2b58b20e35ab43fe7d77e6c2ac2ee9fd2a2ca2314f10887e723538b451ad68a6152a7479cb582ee8e453e0693dca95765bf9de11082f8ce287ba34acc6bfedcedf86c0c5da9d8a475f5e80183407653b422011c32bbbee06758f183f947bdff0fcbb03e14f817ec484dc7f2427584420d07094b9d0d2b0ab1ba8f6a11322775680291d8058c52a9cbf14e9088045ad32148b19d5ee69472896a905d2e99085095af1ee6eae337e9ce10f8dc28ab07d832ab8ee01e6c36ba7e75d0a18a475f9b2f69906dd139422011a66753bb4675681dd496ebb0c0a6b9c4614f81229ebdcd75f4a7184420fcaa2ad6a8d2abcc0039127ae5ffd72e90291d814fffc0a9d32ce108804535d1822619d55289b29e82b8a776e492853e044ccd928552499be110841060da5a634aa5729a13551828fddc6a68a47610d3fe980db4537422010f41605fe067541287759e80e93a5b885014f80f446578a4f6ea6d844211309e12ba0d2a6ed7f0fb63aab55f706a62ac2b6ed11dd4c4394d9088801e1e87f521ad4b6bf5a99c01655eedf95853e042e1e5292b6799ae110841f16b748c34a91f9e9ec2caa72d4dbcac8ab0ad7d322114f01b354222009693e60b06b51a380f27e4d5144cb745b14f811b0efd30e67ae6984421003c7ec9d8d2a20fa48ac4b50a2316debc291d979dec727e4f94d108803a652e742b19d41b09df9896cb55b6da98450961b9a0e713418299e10f8a79f2a5da632a7e842433a899bceb5b2b209de21f8ead699b24d33421e1ad489ed588634f34eb56be44550fab60661425847475fe084f1665843e2b19ff264d8ca9d32b3fd6db98882b6b6d227788bcf830e0fd0dcc9087869661d2d9718d37f73a2be762caf9ed59b050960bed8d94a240b98e10f8af4c87011232a6b12382fc548c07b5a8b78a475f89ab2715c17d31422011b776983d0674cc6c178b23d2439bb4c7114f7faad5a8644bf726184421b48ab98158d298567fb736af08ee568ee82ac26a96a5b991ee3cc10888273cfb654d1ad2e3f400d8c5a10ed2d09dc5729ade04e289534797e111838967fdf7e36a57a3112e8a619275d9ebc8b19d093154ceb07a72f42240475b6d26186f4a58fa39ab57027b9b387c169cd557e6b43e4b1e5d844a046d9ab6a68e2937b3c6e0105db2cf666fe2e0c0d1e880cbf96dcb9089802d457d5281cd248930a171a53a5fecba005a735f53a18b6f62e96e11280cc25ccc1e38a4437e0c08d72b643594c10b830307d6d75b09d52d422600d4e136f747347ebb005389bdd8e4b2485176f334b169070a93a59844e00a24a47e28ea8ea0cbe2efe5fd15563f102e0c0d1ee792396a7cb1089802d3f88cb71cd1ad49773beb4008dec6aac5dbcc32d21dee256495e1138078861b3d43aa30cf3e47fca6d346d8ae68bec2d437b8d6f25632b4228014d2d5260c77457eb9c2dcb0b0860b10f1176f34cebbc4b79efe55844dffdea377c08ea89c7238c20a126327618262fb0b20942f3b6817ca908a006b96432411dd1121bf53895ca41c2c1cd46105eede7e55482f594e11481e76ac99e43ca1d6a7f40af11c22f5812b0bec2cc2dced7cd43d294228018dcc426c07743123609f50738ca3afd7918417a33f4aed5cdee51845208615a8b208f284ee44799765d8d155f134315532bbe3420a59c4a108a81cd6c0e98c1ed07709b2a6ae1b3edabceec644ec9c4c1f3053b093e11585e31409eb23ea0a098ba7b9ac29765776e8cbe64fea5fd4bc43b27422c10ba3a1b7347f40a64033a911af580ae9fd19e5e0845220a944ba4d845a2be1ba8a389028016aa259dcdd310d5ca40349deb067690edfe549908b86e2e679e9f20cfdc1c883880586f1eb81086ae021d9a47bd4e2c92e11790d622b5040429f6acfccb464a04e756db20d908ba77d050ce39125423028da6bbdb8c873e3ad33e35273d929ad6871b8a249c798fb6d03e49846260dc5e602d1127b401a23536b482c95a35237e660bc9e1272ebbc9108c8e19f795b1722cf41523d4ceae8f9feb332c7170ee707ca3571ff91e119a041cc1ff52469e3545854b6a4cdf9d63f50df998f562aafb855d2342323801894cd088b3bcfd3543a1cd5cf8ac3091b8a29c67b8ae9dbba4584625e31abc870112766a3f8412b57e68f57c5637e661c374b11792148908c8e1188cf5ec22cea69b9095630b1b22ae5387170dde167a53306390e119a0cae571da4469cffe49b9ab786b48d5a390e629d78ea46d864772142344bb44bd2cc08f39652a6a03e0566afaaf941d2e3cdbd38e7acf0241846aac7565124f92271951f8eed84b52435556c398a77f8fb53bf4b6c8108d12dbb6b6b5823ce0c01fc91aaaa04aaa975874b8e0a1f133a23098fe11aabba785f1aa48 else (if k < 11 then 0xc2d3e036b49cac369e8e55062854fdd1c65f988f5f420dadc8973a2103f850a2641844e28cc5d17ac0be6e939f7b4d715d2bd8419a1273fdef607b08d92ceef126066fda255c18a14ec65a817983f5790836b9613ef2590fe0f3c36744bfeec46f436c02f9babd784fb3a156aee1066819b3d57421ec198c4fc31f43e752e845905be97eb016df164375d420bf1c61e88d183b829409cdcaa4a4453d03b40b137594a9edd06c12b984162650f4eef687303ed16c109bad11bf9fd6c155377854bbdca965d710828d1ca842d2d0de056456a2df9fa3a573e6e02c4dcd9d2ee585ed8ade10589d0ea316181cc05dd375f512748d067a5d8554dec0b2d5c2aa3d5b420a34112cee29c37801e3d6d5c23a50cacefbd0a4008eb0f8e181e0eb58412a86e6cef1606aff01aedd2fd2776279d57a13acaa6957c4c3283d690821d0b117bb320cdfb8dccc0085048f6f396fc290021ec0fd320e02ace104aa27ddc573e1abf230bda9a7c889176706104eb2bb2cf0875df2159420873b15be0744337da8c887caa88920fcdbc40a400567ab422a05cab18412a9f9665cb506afa16fd460746549979ad8e1553642f1f413c03c5610828da49f480780ddf1b8f6421262cb353347242c4d724b880160a32abe1058c5264859981cbde881c813d5f14276666505be82a4d5ec5440f957420bfb1b1344c883b7b33cedf720e03bb0cc7cd0b135de6cbd4149c66ad841630b32060e7872f52d3b744df0d5ec59859c16fa08cda26d2e295d59082fed3553d4d40ede7e5c79dd42d7da672f7402f9aa648c13bd8fb7aae1066f46530abde1ebcae25b4911401d6d65c69862826b43bd274ba7155420dc217b5ee2703f78bf2a40f55e3ebbbcb3d50be6aae7b9d55c0552a98419bc81699b9607af04415c11fe2f7fcf95dae18a099ed0b9b51f75d51083708c44681b40fdde13d8cc0702a25fb2a76032e7b1626fdbe8718a9e107535d05bcd6a20bb73f370c79180fc06526d8691c531d59dc005b153420f8b8fa09286443764adb23d92f8fdf1c9fdd0d8d2789cb5578d8aaa58420e130c8c8c988aeb5ba98a7d18d3a69935c01bed86b04936bd454d49084557b865206c11dd44340c5a40d11c872578436349ff1f26fe45d1a8e108383f599acbe22ba39e87f8bb37e6296487186fb60ffe1d013a4c7514211563b4f6a25c4773d6d730199860839c8be60e605aaa35b0eaa0faa18424788aab93fa092e673c1f3569b8593590dd01d93e4dd07c15cad0541084c8a0c55258312dca73b23f4999d40c7207a439816c756c26fac72a7e1091e15b8402ae24b9000093f7479d94a63e760764f817034e54b7a34f42132304e74b2544b71632095e6b45d527c77eb0f3382893b307d2c129d842814f5d1214689ae18c83a5ca0d9194f8e5da1d93e143904ff7adfd39084c8baaee417b12dc0a59aba335f0c8ab1b7c03cce06864343661fea6e10a0557a8e5ae026b7c646acec08dcfbae347907ce8916b84fbc0ced4d4214f28e258a5104f6eefbd1668d56722bc63f31006a074ff0ba9161299842bb5e10c5ff68a2dca5dd47b1755a1e78bdec20e05c90ab5ee7c3f531085b0db5208a3c14db6d896948ba1162fb167e0401a8747d676f7384a5e10aed509f26b8828b68cb02503933d2af62a7c87ce8b223e081766bf4b4214f1a03bd05244f6c7ca065e03f26ca7c4ffa1006a07438671ff76a95842bb5e1c118058a2d7bfd6ea7f4e252f1895fa20e04fce265482965d29085b1385b604cf14dad0ce1626b8fa8ee3118004366bb93bbe09ea4da4e10bd7765b3e4062ab55347318251586db6208108a199cc8392c92425494218997e0772c10576a09e642abe330a1bc3c0410d9af5a3e589606ca91842f5da3ab52318aad2daafc3aa650c64786e0c22865a524d43b9d36d2108626be377729015da3432d659f3d6a2970c8244366bf4162afd732aa3e10bd75b4bc2a462ab41a2141384dbabbbe168408a1961e648b05ac3d4742189b2f6d03e08576797bb84866288266c280b11aca832f64162f3c68d84330f872714818b2cdf67072b44a97d6d8461c242c4678e7db9c931d190869d239bc4dcf16d997af158ed638c15b0784449fe71afb8f813285a2e10db0e380566622eb2e12301b3bdb73eee0c8989748a1baae93f198345421c4f521da0e545f6525d8fab4983fe67c1415127f9ebe767c965a1a898436c279db9c780bac912db9c8f88918fb81e2e25d22780889d60d19d1108713db739172f17d8fb4196c354b5d0930286049fe7eb30c54df515a1e10db082bc96a742eb1a8523f9f708e7936028c8974892d34a76157af43421c4fc12db2d645f62b44fb70ad3c30cdc001b127fa2f1a9ae5002e6858436c08418b60e8bac42ffd5a86c925c917f63a25d222d59c4e70a80d0908713fe4f9de3d17d85eebe0c19aafb4c6fd8804d49fdb0400b267daa0e10e9fe64167c8030b06fb20c4374f600e5f8918974892d5ec2bc5c0141421c4fc10642da85f60431e4f49c80c713bec2613527e03bf6b0ce32e81843a80421137958c2bf4db4cdd1c7324777ce4e25d225a5e929a7b9750108713e9331b6d017d7c2a7089bf2932f92f88a84d49f26b15e10cf479fe10ea03aeef793630 else 0x3530759f48096c7763c7c64031d5aae712af6100df107e0905dc20bbe02ea3933bd4d2052569f8e4cc07e2fc3cb894779cfbde0fc783dbe9e35206d422f944829bf8722f1a1a80c756deb7dad5cb517b41f82403088628c0ba7a7194f09746b288e2f3601249d383e27adf49af583eeaec36f351c8134e1089c31b7dcefcdc547201751bcc593a61adfde907da2a0bf6dc5d01e99a5db71405e19ee7894e804926e78ba90957b0bce0fbabd9e928f7e04d2e5593c20d48f1707101e00c75376f26e6ddc997941f825604aae6e00ba52bf2e6f817a257ae1b3f01f8b108e9de56f5d2f183f1e69599b94f81b491a6d1b56d561cfbc2c8404c574abdf4d5f319de107e7057afeec0a03e8fba15f5bfe4d24eb845140b330342c480abd38bbe0fd4802205c3ce08d1a7ee40dac3b086d7062281315e2d87f34cf0277741f9c0f649cb5e80fa2b135242bf3c3ce9e074802ccc06924e89d771aed83f5203263927e0234425220703b0517c1c0496066d8750041941048dd907ed7d9822824604e85cfcd7a3a22dee4f7f5340e83151fc5f6642a1bae0fe1783781741e0ad06aad4c0f1fadea2efc27820562d820168625657541fcfee7111179017a036c51182eb1649bdf3500474c548999f39f482e983fb9de2db2b298333f306c1919f0a6d81bdca409bd868113720de5f5d107fa7d41d3b0b606e7be6a9259feed56077a550152301a016552afc0b9e0ffb7ecf5c48ec0ecf2d91b51d84ac7ae6f22b82d95e2b41b77f0f4f73420040a329819901f9dbc9e2cb5dd5458addf590548c0d06f86e0c442e583fedf8940d21083b3a3c4c04defa5e795bb4b809bd911e56a376945dc907fa78ec85cf7606e71fecb088cc1484bf755781522fe57c4083b6e9b8e0ffb802826c7740ecdf0a308bf1997e4f6e82f02d95a7c666f39da7f714200422501275ec1f9b42de4e5b4f4b9e4dcb5f061ca92048348906f6e18402290b7d26f30433548f6f47f064b0b3b8cc00d0d381803895da865c108079c9d944ae408e68186fc4040eb72bb705801872a7cbfe1ed2c9cb7e1008a2d3120b1c10ccb3df06b91efacd6ede3183434dd14aeb1f82bf6f4201e73d19ee4a82398c96a0f931642f23db76506f08ad8c03d47f6b2dd84057544d9b61b84b30563cab96d4b8a23b64d00eb4effbc98abbcc05b9080e39d449440209e5e33510efbce06c2f6b5a81f1192e46a00c3549b6e102312ed15445014cb7746c0d63f5ca416d4368417285028dd3f9b296d4205367216617302b96504867d8e9231cdda36e07c465232a37fd786ad98408c48f544bde0532b640d3e0df78dd95b3ce0105c9f9822a0e19705b10814da7854464c0ae544f27440770d8d53665c41f11998775adc1aa5b5e1023102c4ee98814ca3ac9d49149144c3eca3a0417271143ed880c696b420536f680490a42b93d760d55fbe10dd4d8f770898350e2b2d324ea6d5840c18278fd5bb85b26725f57db4ffca41b14f4105c9d1a381522f185a90814db814309d90ae4a6c2f6d0a41f2e97615f42260c6dfe5b63896db4e1030662f57a3b616c8fe775d950efc226ec0400481099b5913a5c50f694206e305067b2a82f915ed6a156321df81d7b82096bf373d9bf5e645ad1840f730ee872698632181871eb6727442baed06120428f150c812772da1081b8b06279eff0be408ae38d3d043664f5c61825afc56977fcc2929b3e103dcfc268980a18c7c25a7931d0e85aceb64384eae646a5c20e124f6742089189acd87b8338ee6b4601851294cad67880a3fa6e890f56245eacd8412d290ef1bee06b1c916afac2a38cdb7ac516155301afe2a4ae895d9908290477fba5d20de36aae7e96de328dd7576342c4d67bd9596ca654b2e1058c9086fa45a1cc68667b03fba1dcf5eac478554c2891de3b9600b65420a40393727948378c6eeef4bde4841fdd53910b135763dec87ce6dac98416335677997887317a223de419b6ae93a9d2616fa51b7f15699b16d91082fcd2ddb86f20ee2ccce810559b51e77526502f9be435b8888579db1e1066698943f61a1ec54ab1e67649dca576a24b85be94a478a81f2fd363420bf33445836143b89f79b3b6232ff02ad3f9a0b135ceddc1af39a82c5841630fa4a7eeb07312b3af95e9f18081da7536155323b61c5e8f6dfd890828f5ff6f6b6a0de22f06ccfa4755297f4d6742c4d6cde0f0cfb931b0e1058c6d7bc71c01cc40f33985c434c7c6e985005be91378143050b8b61420bf4abcb6dc043b8780b4e541312b485d2ba20be6e93892f881ca42c18419a1287368dd87b0dc60f84224707e51a4d4816fa477228aff7837581082fd1937712e30ee19158cec2d48835234869c2f9b9c4621a5c3410afe10668856b2e4341e)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0xc82f483b321cf317887bbbfc4302612c4cd5c4c1f83706e49588e0267e188f992f6523915c310afd7fe84e78d86eba3f443e06f5007297ef2d5003032bb0ff72f445d020d0700906f32cadda49f587a0e127b99215242a085e8e2162ee59425b84082202a01c6fa0310bea50f01c77f9a0d4e1cf420b96e3fbcc18ee74187ec7c083e8b571c13e159c1d83996d08c22061e8616b8713a88c51cce70f91581678150d9fac876a43a0748413cd302655102c865fe6045b334921e935038e57b2dc7b8b0c38720ebb8a601953f6a285738beeba58fef0603c07e089b18789c35250f80e01dce854b8e0607460aacadbb9fac83f48875d2c1432ab2e216913f7c1b83c4dceb0a863c28e14e4ca07eecdd80430e72a82e5d3f84aed0abd303607a02f656f697752028e09e3bff83c312a1c55d068a99d2f29a4941d86a0f6d894fe60ebea484ff06213873f20aa0378d20e92d319cd9b1cf670d01f36ec978b883b4a09c4a4db4a417ccd306cdd4201e1585cab8b93501983f366ae8f81dfa961316ad5bed5e3b5730d53f8462c3fe15bd62fc6c3208002f1fa6409fd30254854ee801eebd061a18909837ddbe75c613a5862103372cc9157f2a6848c7d3acb8d2533583312e14829a1eab0814a360c020cf01407b23654e08e0584a2990ac8d7863e842bfa8ea0a11f82d3a178427adb0943eaea9e114fa3d3b9f4062f00c35785ddef3aed0c615a682e086b5701d76209d4021bd664eacf9ef68017db70c790b39710e827c585a110f07d2d0e274a8841b94759128e30be42e98a1a6be09ebe6ae19100b02292c6ed7087975207ff33773985241bb05af4437ca68c2b4f12d3a41584615d5300e58a2a60f8f1505afab85bd70b16e87577bc93a12f28ac02a08e1e8328d1ea0d501e4083867e79b925615a270f6b15a111977233e052120420c997da46aa83ac8d08cc4d2031102a2e6204da1bcfbabb14820a0248f3e25c5fbbd56072246831f02b9ec285230443896369729e5e8be1384a334cfce1a916ae0dd796ae4fffeb62b0a00688cec439dc724a336026096a8a5d4818e95601ad61c5c9d28962301375b125881211ed49d18484a131f4cf92fa6a9ac833fbda349d80d16ec25d4e262682be2f51c1f8509026d730263a58f35a0649bd36305fc42990497d44f36cf7380cdbe2581184eeb5ba7c61b76b60c284e51413b41ac708e9e8a43ff2bea97e5b2e0220a05d2fe48a014570177b3a824d4f990841148b15420b4d47b3be82d842145eebec4d9756ae82d4fb7d11ceb664b8217ae2bf72ec23948e108e080296f3508109de15e0575a8dde31f5dc23040c945ad267ab0972e05280f85459c888e7cf36be0a82e535e688d588c07d378bb6c24d8bb8f1cdb81e0abb3311dce1e9d8014361669f58f9020e0f1bd18262608f28ca2e0883a15d9d8bcc82364b0826ce57833cabb39d01d21a31bd2a40db2a91fc10702c7f89a956f1fd6204a65e2df28a0f09d83816c665ad9411f6ba3c300d85aa69249fe896ac608e6bc41de8e84a5106bd48d273565582bf718801a0b8ca4ee19e00159011025ab3c34e7304a0cef51b05e6ac1405cc4b5832178c100658837cb28206f60f372cac94d418c82377a8b4ff77490d7a0603000ef655bff3f6603db7c9b93cbad9b782f63c71d1a660ee08b20bc0b861e11c19cfdccece0752d1f842ea733c305a6f8e9598d289896c849c160c7acaea81efdada00dded645394f0b40a0ac691de1997d4b6e885f282a1978eb81e7a84db481a311a000e867daa4147f23d2fc077fa576803e05033fcc9faf23f676a0314f791554fb9756026e1c7d3701603b9c0b2720986a2aea0656844ad605c86fdfa6bba3b270498890019a337b099176f8120d8f5529ad57c2db00acfa9823a262898a08a9d20b83663a021a328f8221bbb1369f5dfcab681423526c99630a1d41045642d8d5c801720926d04038cffcf2fdfc616e02559ee2c8dff25d801e6e4887faaf0c0feb006007874936f3372bff6de044e684b7de3a6c20038a5916984f34fb401c2f00e0ef56d206fe3fbdc007e58e40c6a5702f6068dd23858ee991eab362e81a1ec0532a5c0757b880e61cd810c1f349c40c0da486eda6e0e94c2c640303f4fcd3a7c5aad7201a0058f75daa2d1d8160f493a1571460b776aee05882b40072ee825ee602e93e8687fcfeff50280892cc383f57a21cc2600a10e6da46c10e52dd005273aa112f66e350047e12647f58713bf55fe101223044d6cbffd1aba8090277211cf85702c07f664dec537134303e63b02048e4d9c6e8612f7600f78ee408ab5fed880de0c9e8e789869180aae40389811f26044faeaee01a02a2d20fa93982017a99427e6307bd728a9f80613edfbfeae60bf5e002a452bc70dee42960272528fb8135d12e1a9c880a29d03e574165a6bc8041d95d835c952b2803e62534b2f2e97cdc3ad1010586975810d8f7d7a006058f1ebf36155e005d04a93697372f9b8d738018bd294789d118d2f6007d6b7813467dfb8007ab9579feb889b89f1d6802198e3c0bf92e90df000785bc05853b03b2007ab2b9950aa6c39c9aea00237733fafcfa6e5be800000000000000000000025878380fcf11dc8470007aceaf005dd0c77e else (if k < 14 then 0x1c1f1ab2615e81d4391a2037005ff5c13e166d723f82356b9a7db5a9e2237bc7879022a5526122fa56e63895d253df4c0fc7e0474b39d725e004486e759ea4885e9d47445610dd8c9bbb0eb3a54e40fa08fd387935b4f5898dae4c05ce058c7dec899adbca43f8bf3f4d85e91f012222c09eea257141b1be169df0973442910e837c5e2b5470d929c7e3d82494c7ef6a95322a35b65fa16997fb6dc21d346fee786dd5d6fc45247a049cad4ee07cc74586a6a72b8d1ef8cb084312ee0a2386b91384ba018f2094dd095ebd08e8b8d2d09e6a03761e3f884ff1c2ceeb73d4ff471e91e012c4c1b4136463181a199a67706a8a23a907b0b88b28e347ef856fa43b825dc643f1df65a3233b26135e8227c96320ac670b3c2a99f1548bfec7604b11c2606294e4606663aeb0f964c9d0e40c58e22c7eaf591cd5e1b0ea09777a25056e438c8cac58b2c56f81a93480645c5e2dac6e3a27b1d01d01319b0c33d5c3d1a1918976d154c05e7e8fe7bb8ed8ef253279ce0fe398268a365d2eff5e3631b105c78a69d38221f85a723d826000f7e41af07204dc28c86ac8e1c70626226f869c2424703e77ce53fb25311ee59f038e209ce608f0656e98e8c2c4b0f0b5684e3347bc8dcc08b4c0f5d8328d21c013c8fd98bc6a171e1818b3260bbe29d370f544b9b23c717ac54c712037827eb2d1aa68f063e2fb1b6b81447fe6a31e5ed730232c742206760006e04f22fc689fb4e4785e64acc011b8d9a783c2a4e54000f51950cd8ea0da09cd83b6ddda378e8bacc33d0ddc799c38772d9cc08b430ce80929631b013c900c8b18ee71e1719e7856fc737fc48ec0db9b22b5e9e1b0f449035827ee3683ca4f123e2db4b3daf59a3c6211d37f73c677bfe95047b4446a0509668da2ca33c805a6b5ff6f449ede7239dc8e85125dcf5956aaac8d20a2a2e8e7098b2908b2dbfb14a99d66b1c72921cf1a31a8d0f8c74221a01424a62d00817320161c32be16dcecc1c8e2d63a144679930357102233828a9495a19022a422bb9f05acbaef6c3b1c112748a847231268315b86605214406da57c8c8856770eb1b78e2abc0378eee9d8f1d2bf7b2f6948ca0a5ad023b60383918aaf4dac60575643b06df6dd5399d27a3d48c37e19014e67a96ffa2a724151f856c0b646fd090d9a03ad8263b7b1baed7703182a2f8b90645c824a29c1109669bff50ca1aea5754e73afd85806d6ac6205397837df2238c905286c3ba99d95572035414eb607329a453eb6228c20a8c59c13d06cd928a317ccabb24dbdf80695b9d847bde0737583156180154c531e74cf6726142448b2d5427b0608d06a3b39d1100fff0db3a82f82b0039001fbbbe4e27cb70e07b1e9b53c19c387611ffc821876886285e0552df8f01cefa4984e9cf005f4ce7d3ae32f3aece7306c68a4b7f278ba0ac04fc5b4c0839389b4631cd4ffc54b2c64c0ddb54b54342260a6ba17015b5ed1ac4991528132a720870e28b5c18c734bb39d480c0aef3655a2d82aff7bcf4e24ba4e25d8493ffb8a39780189cf76d529ec6d89ba603c5a056d86c861539dca04ab7e5eb155eea56e30a6aee6d336b78bb0f71b8b20af6b192eb7767948937f195ccac25ef6c60269de5ffc5013e96d67316016253be17305112a1231d3da92492611f0bdfebbfcb0799d8f8542e42b82cba8b06359bd25623e80923fc945b45c17763785aa2ce37bba302cc5605a5c5b0ba0db4cb046d90f2b63a00197e2e58ef177bad0fa13abcd88aa0b68a89bcbad539688bc452729e0e34b085b8b1e4745175c8e83c50e150170bc0d6ce7af52e113af5abf199ae3058b4c8bcbf1c72aaf59bc64a2982e8e802ae1dece5e21faeef13c0e3163d164f679df5235b2519e914c5205e0d9c5aef17bcc043009b8e99da1abac2c0b6f480a96dc16e07b0d0a20be07479b51a1b9888417aa5a984a06fdc56f05ea851ee6f42b0c15814017ff5add37b61b321045d35ec95d507b80ab93bd8119735a3eebbe7c278307c8f2344c6ca662011d2849991e0e34152ac7b63022ba56523c6e84e061fbc53cd00694d03f303d82ac2ac941a29c64f78792a651c2be39009a0c600f60b210199a87c79ed4703657b978526d5f09231970335f341113019018ed7e2a7ef360f527c5dec7bc21c18a29c3e42a3a0f6b187e05c25832870ba63c9d926e1e2b86ac356d032ff140bd7ce5fdfc88e2cc47c84a06617044876a4d4e03b64f25de74f8ffb827882fa8d372517e26eb2b0920ce4d0e444c9bc9c874e67baf9587882484df11f69cb168087f346e21201a0e5d2f8050393a0e608dbe84f82214a099a5bf03d3b635cca86c3c23834a92321297cf2761c4914cb2f7dc56d112ecf7e68034f94d30ccc884606a73c6c0fb3154f037a2897ca62cdde0e254a6fd90a312fd13fd61688a0d73255352d40b9e86d66b04e6f3cf8efc49765f9a044a0786c594201101a9bf2131de3573c0d711c605025bedb9090af3f642419c7cc915b5a21835cdf1ec7f79e67a1a6ad83a64b40cd9111ce57e6815db4e162a4c1c4206a6e66dd8f381cf033e73b20e13852d4a230d6fd907d78fb727ed990820d73d611ed09569e865f2716bedf52c54844fc9fca1650236784d1c31001b34d1a89921993e else 0x2cc80d04de5f21b2b1afd52ffffd9cbe85819b345f81a2ba130b6f19dda5907aa0c12b117e0535aef6064716f9a2b6a5dacbe034bf0ee2f99eebb8b0feb53ebe58b61386ac68c191bf02f3536bb2a17a06a4f5f031a1e87795fdc46f8301550948d45dd84b52fc204424f6202f00d641ebd21d1c2f02bb76afdc375427929a65c30c8da8bea7a31f5a25d81afcce3cebb45de256e6c87a481271ae1347fc61f612aed747850258ba03663efa5663b3bc8acbdb8ab6dd2dad4a6867ec3237ade00c04f7ca97206bf17bbd52245789575c2c5087c61f8f8cfa0d84b5bb9fa21448a692e00d6335d7a894f0f02aa7add7277488f7799ce3b064946be092ec3caa5b81a9005cb78e651de54c7c792a66ad1aea3350b612d68155de284cf6cb60358d918d6ce7fbc0a880abab55b40f1326609ec19262ded8c26c26296a06a3e3ea999b0e7794ee3e36e313255dd0cae5184b58b929a86bb76a2d00d63884e9d494ef02998d85faf2b267f79936cb0649b5374438046405981a8f471806a751de52aa6f9de67e6bb173221c612d6125f91a1525e8b20358e51f0878cc3c0a446a31fe2fb3629263abec32305c051eecb26516206bfe1785b07b97894670ea3c9cbe15ca0c628d87d68b5c38a01d06c2c00d9bfdd38b3816f2288aa37f8dd7c425a189f3b12cdcf8e1d29168c25781b70ef0722e56de6508e8592408abfe1f30f2c62bdc483ad0b7131d8ae037552beb7a8bdbd0a00fb3a54ea2305fc614e0c64393548bedeec8c15a06f922cd2f056a7a93e04f25bc5815c800c16cd8e172cbf98410fb982b00e0f5a8ff90d0cf6277d5a9cef8d5634d9807b31f4e39eee9f6570fe5581c592ec1f39631ee4e744b34753c1b0a72fc3a644dbbf5ea538b7fd0aa039282806b14823e09bdc39037e434a17a5eefcc7d3ac25145fa39a2952071614b35797047b935a0111cf3bf26790bcb059136d95f756593ba02a00e4a34147af578f82671015254a84d64817701b258c87b9a6f2674ee5381cd0d298785dc5f24c5c08912c738f7c22e948644db83ba309ede390a603928972eb1b903e097ac4a80f19c5415e5c916c7d3ca618706f0a8614a0715db8f97914b7b92d41634c769007890b7f399136ca0b33ac7a9192900e4a51737624aef8256551b503f3097d216d88b258bd09e27bdb52365181cd22fdaf624f1f24a44fd6b9a297c8422d65565153dca1303f887f8a203a1ff074190e9be8937edd524d2bacf965a332caf1f762c50bfc9fb142075386a4820a397d924e79eb384cbc2088b33759772de9c99ef505202800ec62d90febae6fc245a3c0cf517d8b5996410b2bc80c5db0ef40dd84f81d4dbf38bc198df6482f18359a70a97372c36565154f5bef9109eaac9e03a1dcba78abc3be88f53afba03b7cd25857d52caf1f35190a6add1b93a07538ee74dfe877d91c92fd2d3fd63116cae7b99772680f9da8270882700ec717cfbbc71afc234fd75d0f20f292c15aaa33201c2f733a07e7d44d81dce43a5b982d5fa461ac667e4080a2f52b0b766a3ccaa279fa2d2bc9a03c1df34b324fb3f88b2becd8c6c82ad4455836ce0eb5bf74cb78931932079404980f83c07f91444ba5831eafb058a9dfd9dab9c300af4b8e502600f48a6237206ef0022463b8b420f556de95171b3e737914bb8a7bc144b81ed2c8eb601f02024407f94b9e851df4629e496831e8cc0374cef7809603e2a66d64c03ac0887071847f8c54f4d45335ad12abc993d3511a0e92a07d5f8c7c566268190bfc9d51f586b853ca5449a3e346dcc3df8de982500fcd5ad1a58d9704213d69a12f10c4ff914839b4ae207935b28462b24981fddce358aa9f60a41f6ba527f277adbd28bd769bfa16515c0a8d3bc9204043c11cf946641882e575fbe886edd5850e76d2b88eb280d51748c92207f7583b2b086c82903bb334a09a65f2b8a0a75a3e3c65ec55bdea562400fcc4bd5ecbcaf04203573a14477ae0c393f00b4ae22993129516dbc4781fdd85f7a581ba0a3fe71ba0e3df18f8f2796669bf92517e33cfe8d88e04045c8aa88ba2c187ec6c2c0860e891364e992d2b8931546c17d33e91a07f74e9d724a3a828fb7f055303d2557049c0ada6fe2f10da0a1aaba2301011ab671f7645061f2e2b1ad41890a6a135c7b511606157a83ffa10458206a5c8ff6602a0e3dd90ec1135d6feab266f36a85ecd687228892488a0416402a8491abc207aabb27f7afc99b8a4c4aed5d228db1e6edb36c912083e7da96e9c48848f34bd607af1656274976f1ad309e4ed90aded6122010a1afb134d30f0a1e2816b1954f71b0c92c90b5d799e90c94c0428a438218d4747468016163bcd6e8411dd60ebe254846c123dc091f6fd680886043aeb3e1f483c4307695bc683f6b8840449fd0d8ea7816823c01c0f90a0888915877a1cf868eb215d11696ea351c92d31b360dff794468fe3b2101136ae63340c8d0e1d22f64b1fbe489d012358369d96700f3343128641822b8f93d6f687e1e39c3ce397ed3a6a1f242156cd84b123b9f2f4bf482044d7e17a7e865c387283ad1f4ad78ce1847af2da764666c92c873b890208ae6d1c40187c878e2fff0a78c73409788e379b677d00e1f1c75d7f2001184037266a51510)) else (if k < 16 then 0x3e241e130f01a109ca4767a9af5033be340eb3027f8148a21793819519a7bbb209dbd1c03b5348a1253c44180473f0943a4fe02961c8d54a9c1b38f65c310536ada2c4a90aa4a6bd4a85986140f7b1fa05227c931ca469669ea84a3458ce2ff6a92025d4f10ed973355048f13f00a58900286e060ce3d0a1f03511a08aefa3deda9af533e34fb7ca8c27d81489e64ad8f7959a79875d0d52495e1704771e52f91407635f304cb4fa028c528eea0009b30f1f501fdfc70f3ada8e4c2a6bd4a8356010b4591f205227c98a84a0b669e1b6f6796eb8b50f11b68d4f10c1421900d43663e00a58c69a8db9e0ce3bf08c06c5dd95ca2a34732a14d9f5b66d08dfbe7b814d97217898ced9e7754777a1f308112f46428548f3646fa99d8a5e0f602a02c6d9d8656b40ed8fc1cc4e018bac08bed8a9e96c455685c77641ea054a5b6fe56097689d8eda1d8fb2d452c916ac5523cf73ffa61a99553d00a808bdc0cc5fed03ad77a88f18803b3722af9aa7a5a6fe4122c923879815297a7996b001a275229aff3e345653745137555a259b23f861af50f202aa43aac9e97cb48e92ca061e4e5bcf8e898f4ab7f250ad30bb7d631e2055eb9c2f4bc3b699d028905d4b0afeed111ef15893df0a103bff85c3c00ad1ffa9b59ed4d439bf0e0dcb3c6aa40a217fab4529fc12df4b622277815cd74c76a1b75aa72f223b378465f23543e4456efac48dfe8509374ee02bee255764e5db58e4cc6b6c6d30be95c8730ead14ad25b9bf68d489da057356697cee396a9c769dbb9f2af75f3d0d32d5bbe81edf7dfc48f13b00afbc73e8d8ad6d638a75eb71e40bb3cd21807abaa7489204fd3954e7581621d1439dbf25ae70c313cee534898f742b5456efa473b82f4fbcfcea02beec8ef392c5b58e06ee99c8ccdf184c84d30aea9ccd524ffa06c89d205887b5d74d5606b9beafac815705149950876d5ee88c330519658d43a00b2657a4bda840d837903e20f9b3a188720e902c0fac7d863cfb17567381677b8feebfeadb26e951d8f5e60af2134186458848ade6458b7709ce602d45dc93ce741b68dc138888b898bb1948274eb03eb4a9e26d0db0c9ca059dea9906558c6c9b5f9d737f50b13c6903bad621220a4ee582514a3900b5185ce9f955eda36799e8b7ddf9f0a320517ac74d846d74a03a13e71816cea7f4faaf3db66c6814c2fc79f811840571594ed4d96102750940e202df4e21ba5113370d7b9f9c5b23f0f1b880168b1d369554b1d796a79c205b39eb5e926356d9ad47d61e389ebf834fefe1653b42e0aba73b99f3800b7d4f44404d5edc35637c9c7fa644aa11fb9c2cd9f501409eda67de6f81726e0bf90fc41ba6a3c131ae7ccaec953f27b594ed64448c0a1f9f4de02df4c1f981504370d3627b6ae6395a72e7db7cb367cba8b1137d47e9ba05c9c3d64ad3126e9a499cdfdf6308b6dcfa4016863ca62222bf60603700ba9ee7e832f66de344dd7721bce23e349f2212d3efefb06520846626d81780ba550ba0c1be6810f58437efdd3523df855ae30684bf2c477728da02f5b6e6d05fd7b80cf0cbc0b4e8307f407b592b6900d362be9f417e9b205f6c4f022e5b27099befb9a6723eb9078f582d6b8c41f582ada1ab63600bd6a2caaacc84e03338c802108b14b409e8a7ad3f0f56a797f580a86b8177f460854798dbe65e73d22acc43b1163cc945ae30d9c5ee182dcfcd602f5acd790872d380cab9f72db90908a1878fb2b68ff06c0b1d19a649aa05f6ee615d9586709934aff59c77ce5f64f0c716eb385734b53ef37e3500c050e8c18e5bee23224595eae44d460b9df30ada401efed713db5ee69817db317c1562d9c263beb7465591eebe03b9a45bacdcf44f3d8632c0d203014a1d4984bc388c669a6e0dfda2d1d6769ceb8236040f687b10939a2060e6d88ef24b07198aac05a99915ef1d4ec0a571d9fb62c12b6df203400c34a81eee530ce43110a0a41184685c91d5b6ae6da48bf9db91430867818991faf2d8fedca6197931dbd6007bee3a6ae5c768356a7afd4146cce030d234dd34ffb390c21be1f256345d44e743e2b9b68c2cfdbccd43219a062650f48b043d729821183b95d6aba530e74cd7500113f99ad8bac23300c64d1e8548882e62ffd7492eed12f13e9cc3c2ed25e3c5bbb49a62265818fa4d5f76a559ce5f717d8c69f9e40d7393bd5d40075ba7ef589298ca03192fd68b430eb98bdd04895ecd5407ba71e02bb496fc56ee08b990992063ea15d2203b3739797b75da8c4dcc6f4e291978258f39fb8cb56c13200c95e2659f2a5ee82eeae7352e9e50b561c2c42ed262ea5d682e5dd663818f9d8966548cdce5d4cd221a798c3311380cc5e095f1d9ad670901cc603257fef318d54ba0b987f745311c094526f822bcdbdde8226c78f3798a0657a756c0088574970ecade2191fc7338ddd517b49f4d5219375d4c3100cc8a7a43e12ecea2dd9372e40a34518b9b94caf9b83597e2129d10661819c43db9c996e9d65b29c465561f54b6336dde5ed281fe7edb6a1028c20332224670842aba8b5424e7c58e8cbd5a6d242be6e06fdf7c684121182067119b10553207596862420b7a35d42f8d91957e6e0d9207e86a1b23000cfbe7f94307daec else (if k < 17 then 0x500223c3c7f3efd15adf80241afbaa3984dfa2209f810b04907ba4db5629f73aadf5f70665f55ba24489c78b531c4b9db9d3e0219ed84d2ebb1ac93dc63ba0acc2f7f80b6a8e9205ec5f4d4b2175f27a043bab6bcfa89159a794a71f8b6e43889d6c1a925a5c2eb8db321df94f0088703172bbaceb44ee11d51b074fe41e2d5c724817f06becdf3ee929d810ee6fcd2c5db5669d31dcbbdd0d524b55a6b149696fbe11302eb1c93a0221c1bf7983ef2d139432546e8e6b4092b43aa9206060288d928da0a72043b9223f2d04559a70453210de6dbd94d673e525a5baff18fead6d84e008870af04941c2b44dc0892b36876e3e3acc0ea4e7ebc0f5bff62e0a9b8112dfaf7475af16a9af0ec2446100a8c85935d4a363b4527dcbd1e25360229c0ff9230222d934c193e8807060a92b1d4095393c0fb7df9fe4526a045b874298a4915ba6742cf429f0937fa9627912c0bf71dd2a99336a4d008c725250206aeb84ca052dd32c7414142c293254e500598c02addc6998116e0cd4dcba696e98b09bac5402f80d2580694b02fcc56880549eed320231ca4d5d08692e130414bad03209f83eaf75895394a32828d1cb21a62045b78fca7a2095ba5e42f0baf766e0fe55dbc12c0be6e7934541fea4c008c7359242f8fab84b806b4c325c7b3202b919254e530ecdf601ead8978116ddbac5c7b456e96710568b2c702c2456d744b02f4a03b059d042d2e0231d29868c2922e12bc270a153451056ead17295394e470c3ec456ca5a045b74d32855e55ba5545de1799d3669dd58ff128d972e88adb695d44b008a67c4e8027dcb64a60df79f5cde21112af9ea54e528aaa051dff5a958116de432e919a16e9432234a21250826155a804b02e63679450743c12a0231e16f15cff72e127452827cfca353b2aab8696d2487574643dd7d252046c13255b01745ca4c4c34c07e057859d5441d2f3d80a97ba0a94ed4a008e8cf81484026ba4941d1c793fdc08d5aa624a5b495c5b734cb70d893811b00f6d03eea97291f45ba12a3117e9c5478b4b02ff593c59e06261260231c71ba89ee12e122ca2fdd1b30d16f4a859c9539a86bc52d30c58a4a045b1656478c8e5ba435772d8421712f794f8412c0bf4ead1e1769d049008c7256a29ff5cb84823571e9a414be1229ca9a5b49187cf0b22961891811b05765f7c1ad728fb784067bb8850be534974bcf47d3fee5e61fcd22023a4da11671bcae91e50e6e8fd755c62aa5fb2986acc5e6184f038fa42047d2e5e026ad45da3a65e182c1b3aa04d4ac75326dfcab5bcc153a2480090b9a0c97e8c0bc47054749c17f4c33d2932fa61ab5406c7d2a4a888f811f494296ac9e9768d7bb1c7971124182521a34c9b7bea8692cdeef51e0242ea0929af662f119d9c40f0e9c5a172a39ce9a0314227a414ff03a3a048e8a31d624c85ea31786bffdc1bef6b5460a9359e58274f3e42295470092e8a244ff97ebe45e7ac2b37b8aa76ea89b5a6e6d07574290b45d28d8128009534f59857e8b40ab9506f00222550eaf4e33a651f50f8784891a025465cb729a1730115640671b3f0b5542a13e49d33553f65d51b51423204b1974333209960a288dc3a4172992d6d414d53bfea5a96a4c9daf04600974de2d6a80e6c244ca75f138c2537092803ca74cd6f901724de1c48b812c63fa137a2f58289066b4c11faa40da4fbbd4e33b395b864fedb951602545721c605aeb0110efe7339e4bbd0b09ee009b9b76e4ea25628cf22a049fc7adf925d35fa1fa6251c072d925313c90d359f1a9c3c7bda5cd450092db349ab10f2be43ad91b5ec4e1cbfe276c326e6dd2a4603eed13e898127f28b26a59e97e86cccaff1cb6fe3a74e8ca4e33aaa66d9e48b9d5120254611c53f3563010c7d00183c0e324de9c81a9d332f33bfcebc897a2204b1c1d5ac277e60a16c12ea01da22b0d937d3d3bfdfba660b0788eb44009759c56fa4ad2c24291126e1b371d35226d4927b2b1699f83e73ffe878130f88d2d5fb1d868494029b0f03b8d474d5d64fcb459a3b7f8b2b750e02667c68fd6a26b11080bdc034b25b19d29a234a06249ee90f1bee5e21a04d61734382aae62a0ddf8a24e24253cad3316d3f2d1f89ea6cc92394300999e7393564d2c441750973bfb4a14d8a63cf27b2bce1acda20bff4858130eb65b85eb8586825c5134de533ef4b4c2e24fcb4466b496deaf850a02667dd9cc43bf311039d31a61f6040ae897c4ea062196bb5b98539c21204d64f3cd4bfe462a0503946ecf0b0cb652e5ad425b4f6991d4d8b5442009bf4afd668928c640599d5eaa18a28bf25a57a81887860cf9dd3a688381359271b27251d8a8025a3215f7d1ed0f4aff25096cf29c9bde04c9506026fd83f04f89e318ff30334b707052cb09566ea1f9177ecc5873dae20a04e91f85d074a5639fc2a9f445d28e5b49299ed458909ad041348c6341009e539140146fec83f3e9d5dd65358bcc250dfa8e3fbf3a725683a3c81813f0717d058f71927defd728ea48c39eb49d03522dab02b17f683131020282d0edd5493bb28fac52a1880932b10e9308ea526ab811d389ff98a02050f3b568c3c72659f355857134ea1930924e314be3f38cf7f4c04764000a31baf9b61190cc else 0x6246a6854ad9cc84ab7b1e1d45b13f0865599202bf80cef9defeeaa9d1ec3f9c722dd84cbe286f15f3af29e2eb17382b4417e01a13261304da224186cc88f4399a21aecdd90476b3b21f287d1b7b22fa0348e359eebff448b0b4b2e48df57c34e5b9e98ef0446010065c81425f0069ecbd05f30d292611fb17c819050a6a371641dacee91a02780f830bd80d2372cfe6495922c1abfda4be01efb896ddeb3af2a9977c6a3958217a01a12914deea8a241823178e6414817e78db21e76b3a8352cbd9d1fb2f20348eb8a96c76448b0215fa3a2b5deb0b1b50c8ef03f729b9bc3c8a85e0069f0c90363348925ff923a307f15b311b67aa9e1412e99fe4ae40a6bb80d588f029a8d2d26bf5f19ecdeb2c29dc6ca793c8f4b603eb275b8ed7601ae62aafdb5952517d97ed124c98d528cd8b3879ecdcdfbed250039aea03636b0d399b844aaf8e359e287c48be35b02f8f57642aacc7458bcf5d006d4244c805d50965ed2e389438c50ce1b5df01ee2575d7638296678b980dc300c360cdd92ebd12bb03cad632ee56b7013e2bcbf54e1e0abef97201bbb7d058abde26178ff6b4bc8b8c5404d644a7d25cf06f4b3363212e2037e21dccd474f4caefb311ad6500b4949ab518fbe7f8233ef712f965c00709b917a106049a5daceb4740217bd98354339f49742d7370ad975eb780df881c8f947ad32bac70de756f31252e6a3893ef9f4bb63d270cd516e01c27623d4965d26974689eea5d1562056d3d587ec1fd1d41134acfcada038bbc745f52264dae6867aa4c120f3835a673cff2013e14add7adb95b0072524e6edcc8a9c5c877c10bd9a2de4db4a791fb0808fd96aa51f04b580e2ee0402a3f7136b87c5875a1aff0dea690153fc803415bd3813f556a01c94ab21459d12716fd37871a10d57ce6d1672805e090e8575dd876ad2039974319225214eadd5c9b711b3d8aafda196cff2013e5b6c0010745a0072524df5681969c5b624fa497e96f49d340bfa017808a73061ec734b380e65e888cf977d3ab63222150053af1b867ca24095fa98a48925b2f96601d03327fa7223a796b3f7365c05e744c6cef8c81f9ddcfbe5ebe6da2ca03a75b85b0903e4fad435611de6080c8b19cba9058f85e5addf24f8c590075ca786a7e2b6a05a3d80a9ed9431dc6b3706a07e78c2e8a2229850b180e9d5bd37934813eb3e8addf05be7928f669314163e099b93bdc1b1d6201d72aa521f9f428166acdee5fc11a0e26cc8a8839594d6db8cc51f2ac203b55cd760899d50acb10e0403cccc4d9d97dd9058f896ffdcf7a374580075ca46491edf6a0591905a04b067b456b2d4d20e563e3482d44bf9eaf80ed58601ddd72142b19fe90b94da86258655bd4163e5029d70d132d55e01d726c181526f281621baa09aae6960d8ca1be83958875ffcf788222ba03b567c9344e9550ac1ef2067c1266649993009058f9b265000cec39570075c94b4e64b12a057f4df5f13e731605b2392a0e561ab9c5e0ed5ecad80ed5a57a27d38d42af57bc82f9925cfea6424842319e1cb6e83b62e55a01de45c7b51be22895d8b7bb293382bc24c7ad683958877309b1ad0e2b203b567c71535bb50ab8cf9a939cb7735698e23508c650fd8e18dfc7756007793a8185a10ea256d10d22322b97f3cb19d8a14c30c71b6c7fb9f2ab80f0f5e73e573dd46ad1051817828398b962ed442ff2df5a481d9516d5601e589cdc096a229158fd1ff85b5e91a3ac53f086cbf11b537a638cc2aa03d252e0e3f29552aafb373f00a8db50398946d0f32fe119c7513c4955007b33179d8f0e6a655ad9e1a6d23075683101f2219c0f671e8dc6e52a980f839b98bfd61d4eaac99f153156edbb261b62449a436b80aa9d5fa15201f41b5d62fba6aa15470288f29ff4f576c2d0c8a0200ab34bb165402a203ef8ef376ece354aa69a8d0def0039b81846a5159edb354d2a36ffd54007ede618201d82aa548a9cd298521bd4bb0666a280811786f33deddea780fbe2e1f6ae47552a883d3bb155a25d40607f0449a4e7dd476db334d4e01f41126538d992a14fe4f1e5629280f98c06268a01fecd4030619f4a9a03ef90b19cead654a9d849669b200a08497f8d9159eb9cd8f9e4cb4553007ee05177fbed2aa5367eeb86b2f63e692fcad22e72d5a3e0683c44ca580ff9e66ecd19fd56a63ea43c5bc481a535f47e463503384d50b559194a0202fbd4ba59e0ab14b5ae50f611d3b51ebdf448d3753b85576953d5a92040d793b08a02b56a947130655eec513357ab151c0936b9ce3524f0f520082a0031175664ae524594b76f8495d3d2f2f3a3b47847e22b6fd60aa38107222eecae1e15ea3fa1d6e556a0b2c65e10a47025358ef51fb5a3146020a7ab28a8e922b946d2399db1422db86bb8568ed1db6f0242a9699a8a041c8e20dc7ecd57a8b608f279773f409d75d3d1c0954fe474cc82d25100829e3900f43f2ae5123a0d52bd037c082e939a3b473ff13ffb8d914a18107264330b20d95ea1b66b09d0cce95f25cd9747cf77dcfc516f812542021222e99d523d2c1424b4794712196a64b91768ed1d7acc74a97962282041c91a8bcea1d57a8253bf62ad32bfa1d70f751f3dcc25e64dbbb1250008489e48bcebaab0))) else (if k < 21 then (if k < 19 then 0x74dee25a89518a0de416c8186b130add65704ddcdf80ab002c8ca3684eee927c88082eb0f781828b1313dff599155fe0b35be0158c883b253189e1d1239e28b7795a07b047a661ac4d8fa9da9276237a02abffba61d7fa3bb9fef8e661a018ec8607bdcc4f7ef74f365df5816f005632bc71436627873b301a7760e40e9740d0c18d2e7134b07c64a30dd80adcbfd88eb3ccf2e6d0310ba4d7347be8153b313dff5f11a11d0b8dba0158c87c00bbaa9e1cc74c33037b782d7d020bc61ac6296f98a4828f37202abf0fced73073bb96928c35c1cdf791e02e08c1b99dc87d37dbfe26e0054c9619b6e4347672877514da486ddfac0353186b17f0e071dde7aadb80aafcbf0438fd0eee479341a304b81a02801c8313df79c54922e9dadb60158cdf5afd5179e1c7c72f2e7837f998aff9d061ac6c89c9d2626b4b6a02abe9eb26b62d3bb8d38031d2f8513ac5fe02cc4f7d8be4e53edd1f6d005633be62a226a78715c3668d059a5a483f99618d2dab1d87ecb11c8d980add4bfda4a35cf2e222de9206ab9ee6e7ee4d320d732a4a1c9d82a9b2015e850acfe2171e9c31ab1ceb5717e4ecfd2e064ea5d974f6ce372236202c2c43d66ac723db83df7ad4679c8866df9250cb739e3baa1fd50c06c005910503791b107c703136914912a15d43efdb993a9879cafd309c10d780b0b0490665470f6dfcd01527143ae4c57dadb320d7bc8db24dfe981ae015e7ed9de24b91e9be6f5f0dcc0e0cb28fabfa64ea54e4e1224c59a35a02c2ca8af9cce13db7a89bcad766cdf349f4484cb7353001524d85976b005913b6fd3f9247c6f0698dcd7c5d3a9b3e62219a23f2991b51b3daad580b39c7d1ed07a0fadd77fa1d4e22039647c76632dcd6355872b158f9aa01644dcbbf42531f1b9c5adf8914a4ed3af85106688f26898de0955435202ce79723b65533eb7136f2a9dea6ab7f1ef6accb7361a4964c255426a0059130b767b3fc7c6ddc541d68ffec81a3dc6799a23bdde0cd4d0956d380b39ee704e1b54fadb23a57eb489994da7b3f233ac12a17b9546469da6016a32b1c9eb551f9b51d5747713fb2672f5e2a6827569dda59a527534a02da52741519a33fb67e6d2fe2cef03691ea8dcceb04d7cbcdac129069005a8c894dcc2367e6cb263618b23226f1bd2ac9a09d48a7f8895c7e8d180b695707e049a0fed8cfe1b351579688c7a07b347b3c8fa2e9f36bb9a2017025458ab495a01b0760532e33835f2ef373c69c59d199aebdd2c2b4202e6418ca50e9440b5e9899ed676849789e5b00d5297f2c180e340dd68005d8735619d2ec826b88aca84402f05f43c8f21ad8f6a6368adad8f0cf80bc8dd7fb6adb106d67c9e28f4ad9896878d063619764d0488e4026d9e017c1deb9f1c9b211abcfcc07cae40868cf10526d01fd19f5e9cac2fb3a02fe417072a7f542b554ccf964738af49de0d2cdba2152d09ebdf0216700608929d6d4952866a5f4265bb09646e93bf371ba805a43e03766230cd80c2949409b28050ed429f705809eb22a07799037b788f0ac010eb7b59a018833f884567b221a72ad8954b5f5b7c6ee9646ea01816855062d35b32030a5127c37c0943b4c03aad25414b6801dbf50dede1a9de5bfb6df16600620d6d9b1bc2c886936379cf9d5b00c23b57c1c0f7fde6a31beb01ccb80c5a201ac33a7912d1d7fffd33b09d0c37661c388675c2b6ff4a69c196018e54a7b4d52c229a28733ea0c63f1528ec27e71dbd2f6e9f81f920b2a0322ce2003a50545b42bce84b5e4d1bfd9d7188e5556eaacd0361e816500651ea9aee13828c680d71b70bd13addd3abc29cde65c54aed1488bec980cbc80266b25f11acf869f54469f7def7752a73955604d6efc4eeb5d9201947711d873d1a319de4cf461ff79d19ce9b9471dbf054dd6c8dbf4b220322b76dfd124345b3978d8a710f6c4761d23b4e5557afdd10baa0816400651e11cc90ffc8c66e50893c98d983433a2071cde611b5994537aeec780cbcba276dfd291acd35fbc7f7cc3747173f313a2421c54c998184b98e019ab950ec158f2399943e5eaeedf70d88e74aa7516fc613e9b7b03e31a033bbba61782fd47b3037ce4d16720014dcd5dce890908580ef4cd46630066addd71f3fdc8e65bcfed37b85196173984d1cde6637ccfd11d8b8c580cbc79d96880f51acae60e0c5cf7a8b3472bbc3955765240d864fa758a019465c11dfe7523194a456395b1f81f14e4dbe73799289be9ef65f4b12032f237a1b475446b26f960432c7f837c1c8808e555e92cd0599bd8a62006518a64a0d3f88c6495474a97c076a6738e929cde637066cda0109cc380cbc9d26cf4ebd1ac896c84af11be38ce718493a2412aa0fd19ed7bd86019ac553a6e215239900610caae3edfb3ce26d87516b9b451dbb0160b0a033bf092dc197e47b1dbd5542d3be1bcc1c3a38ebca8f58105bba2d26100684b740f256be90636dd5efc6e73ca83b84d91d45afa183d8c777c8c180cefb2cf986ee11ec6480c17b3aed3ddd704d53af2a16bb0d69492c18201a12fc20ea967a418b68e587ed93d00eadffee7516c1c01e007ad41b02033bea19857e9c47b148372ad0aa754ed5bec64ebca8273ba95798e66000684c1a42f11ee90 else (if k < 20 then 0x87c1ceba87d5b22bd4b28193212d86c9b19acb26ff8089658a994b4b8bb0eeb7f2221c8e513e9602525d9f942254d799249fe01105bcfc0bfca1721ca6c67d51914a7bf2b68e4c84b4e36c554b9ca3fa022596e83070de2ec36ed4e382b11fbe66559a49aaae25241232e97d7f00454f3d27a6c305e8691acf50dfbbd6ecca8c49389889a1f4c9479c4fd808bd8eabc50000bf0c8b62bb3e506ce6094cad277b6936a8a008b7f1fa011a2716ef797f98217e6efb6c5937186528f9c4fc77c4aa43da40e73f202393c7a6a2b3930c2d6e3dcb78b8367c250bbc9deda751f96b2c2c77e004689ad67e7f32608561d5fd15d18ab71c9f0813f1de74aecd52aef0fb808e4f801775494c30a2bcaf9f479f01ce93933284c0f601e020af8bdf6011f17ac684c7198a1327ecb3c4e18577d268ac5168bd7daa42e52f0bea02432485741fd031c23f0ae9cf5ea7e78a4bde4a472ae88c3f05e95f7d00490398d0d67b864843232f6cfab1d0844954d94c27ba3a59126a7b8f9809345a4d0260e4cb07cca2b1191834c06925be29ed424d1f4eeaea01f201290893153da999a0e69c8dfd87828bc5241c254ab18283a461e9233e202570d462d98e833c1a74d4a88395baab247010aaf748710a5753f1e7c004b81c269ce656688302c7f4890fc6dea48b93952ac74aa623a04702f78095c288cdbc2d8cf056df22fb0d0f78de9124a2abdd03a5738026065ee012e08380eaed29a209acb80313b79401f21ada54ab20f035bb35942bda025707c42d2ce133c10fb2b7366e5c35064223caaf73bdfe60d356f67b004b8240c1a7bc86881d3a0a4ab1a9209ec81d9959305c9c680be6936f5809847aaad61d10d3030fc6e2f0efa5e238fed52abdd2c341130112f1ea012e069cd7c8e19a204f09e0aef238918d1f3f2564c15e2a40f2b5dd3d202611f7852eb7134c078370ec2b02ea2fe3d46cae39076a7f63d1d647a004cc66a5e99ce46a80a4b5fd5f6b2006bc781f15fb3c10b2b857addcf3809ad1fefe0530cd700b20affb528a84ac8eb602b8e45abf0682d37f9e60133173ba38d999aa003563598e720d1651cd02564c2a41049e5129fbca0261128141b7b634bfe0db35b276faf36638684ae390232d10e2e2bd79004cc6a0ca487ea6a7f7617db37a4c18a5c6e6115fb3505bec2a0ffdef1809ad681581e488d6fe54fce3632931b678d7e52b8e432007e0117519e2013318daa32e869a9fb7badf4a8206c0c91a60e564c3ede22f96cabf3c202610539d50bca34bf49ace9ee0fb0c51e3389cae3909e9ac38bd64078004cc65171ad5846a7e47cac1a25ed96b8c64a51593105d4dc8678b4aef809840e31dab664d2fbf87f273422503328c46e2b8e40885254c40615de01331a88d2cd031a9f6c2d6c8382b959cd17f2057ecbf5f95ea034ba3ba026b676ebdd1ba35beb297db9d99e0e34e2eac4ae3909eebbb14e89c77004cc6510884f326a7d19b0412f9f81cfe45aea15fb2e36b3a9c7f22aed809adaeba40b594d6f99c643311d2f96ea8b0f72c5e75b7ed4baeb725da013852d7a0f0be9b1f20aef32f4b1c425715830598d162a0b8ea1a963b20275e4d4359abe36be1ba608c8a443cc9629cf0b4ba74a53959874d376004f650939745326e7bebe43f7db514002c512e96634784c8f7c5e9dceb809d77e74f97ed0daf74100c9ce4a0819489d7f2d2e9b2d8fd4b01409d6013d9574948eac1b9ed547774fe676005913144598d1f6612e3fbb6abaa0275debce05b2836bd84dfa7db1645efc224f18b4ba64c2031700cb275004f65b180384346e7abe64be45fbb5ab8c477496cb5057f5bda3c9a6e980a01fc0272ef10def4e621aad8522624688a0a2d2e9c84cbf4da138dd2013d948e7fd85f1b9e89f0910f8e6dbfaf10a585b2d3c082b1348c7aba202808291f482cb37bcee3bdb94f254cc2620138b7fa760549451d766740050bbd6e1ca7347079912fd89b20abe32c3db817334dd3a628313f5ae780a2cf2a1b0be04e2f28bd2a34b0a89f19876932ece992179bb323a6dce01484dc02ff7929c9e3eaa61041f10a9a90e36e5e6d267dedb99f540b9a0295feddcde83339bc57b6e10393e7c3321b364bb3a6c9cfe55e79b47300521318c741a787278643767e8939ac00433fe179b484580be584844e580a580a13e54f5ce6f03207863d5c0aaef8631f2ece9c81e9ecc9a931ca01484b786491b31c9df3745e55ce3335d70bc845ccd524ca72a226c1b92028b2a7169241438bbc152fd08070c248216588bb3a6472a71e1f0f37200521371ad012367277377fedbf8ab019b42a42179b432cc2532c1100e380a58417e3ddd48e6edd8bbf431e40f17184fa72f9e718a0a8fc8af9dc6014dc3fed4c8279d1da84fb0ae447d29c109590600cb6b8da39dcd0e38a02a1017aa863363abb2b12835b4a3feefe117a4c1b909c483e3144e1710054cfd7294e5bc76760b0e09cc0a8d4dfc2083986b1413246d6d5110e180aaff76ab6aab0eeeb7ff65a95a50522a83c29306e448155a1b910b9c201533df15cc5759d9d5d3b7529f22123e706e9461ac4ac8b387a8b04b8202ac01a8012f483bba94f3b31bc2fd8f520c9b0c4f80b491208d55cb7000563186ab2b15678 else 0x9ae411ed98e6c0e73d4e410ea1508a745e3a9da11f8070be9ebc36e708f352e2c670ea6d3e3da97a51dab7928a4233cfc723e00e3a8850850cb92269287294229227bef525903c28a04d2c2f9288247a01cba8c69df92424ccfe921645fb557416a37a479f49a661c2f5439a8f003a002343efc0c4a99b03e40e34df9f44d44860f72f9e306fea4e7711d807518e324474c09732c6b2dbd4f9c3c91a842d1f4ec0663d02f21d523a00ec634c71a6659326459db3313772c6454fe9e3f6f17db04df3393347201dd2ad975522e26cc64cbbbbeb7b597f29e9c07d3b0830b06d3687b8e003b189928b853e4c987cb93bcd67e7a4f53ac90fdbc5b05b5e15d6f91b80774add150bc689b305fbc9b985bcce4fa70b42020530e69f6488dba3600f0c9f87f9a6f93a5f8c16515c47755db4d7ae41123343ae42d2c3946a01e5fda4e8a8cc27cbcb16fab135a00c9699be483c77ea01047511dd8d003d4cfe9637d18509749588be3b21b0755310d10ad5249bb05c18b7919807bb4df2ed19a8a32df90ce7760b0721fa5d3b20f1e150af181b28b23200f5330f86898f9425abedeb924cd29c5b4b0ba42b545d4353ca7fe0c6201eed553e66dfa28cb3175025c2197787694e00870d8fd656cdf81738c003e68a4c4a8ba45296161fafb65e1f2f0d2751911611ab64a19116a317807dedb466b884ca72b92af27b283a6892a49c52294e19b6a6e64690e2e00fe14dcb2d16695255f2425327937bbdb489ce45fb3ea34973f5b45c5a02009d3f9cf6bc2aca97e67688db02d6be900208d996d70cdba0f06d8b0040a254445c9bc5694e30b805a5c89a4b51d9591e78b24a0dc2f06511580826250c400c10af292c9ada9e65f3741a364d23665d09098679e43a2a010288619d3de195a51264f501086ceff1462de479e2818c358724fd45202098bc40d10ea2bc9fe707b07494d3c568b2448d99819ad11e414528a0040a19f8f07fa25693b03057cdb1277a2d13d911e7897643aab30b8d1380826341ee16fc8af26c70f3b06c0cd3b1a22d523666458af8fe975b6260102844500b0c595a4c5b849726720917f43bee45fb6dcc4021b62db44a020082c566218a2ac9652270c437b773ce864688d997cfbcd1204324890040a1ca3fdc76856927da9c03f12f7cdcd0a1e91e783832547ec700111808266a0fcb61a0af24622411ab06f202ba0f5f2437ad18b1f4b48cc62201071453896da09624791f6f305057143341502479e1177ea6d1402d442020998911d71942bc8cbf5dc85a877435a8169090deafd20b2f74b3f880041c53e91cf6c058914b5d231bf60e86550062125026bb168b34b9e10f8084af5367a57e4b321fda3f8d8131aa1d9fbe72437adac22830ca5fa1e010713fea02bda96242c936e2aa5968a6b3ee12494094096bb385004c3a0212c14150cc1d2cc832e54da7a796fa527c8b0942397285869d384c870042eb65d5157865a901949cb3f7412c30cf6a712502595adc7e58aa90d8084affb8bf019cb31f99944429e2cdb5e9e8712437b12013b158ee321a01071201ee853a1623e014597219aa8e2f3c728479e3516759dbcd404320209841a689c8c2bc799f0f755d9a32e5e77adc90deb1f5ef16b27a2860041c52c5bd478a588ee775f447cdaba75cecec92501e58b02acb1fe30b8084b42c8b861d4b31d361d451c769e6939d4fb2508ca90efbbe0bfb216010bbd5c05f9eb96a393ab49df38ab5eeb3a03c4ae2ab0a560a9bc5642a021c282691f4642dc7012797a1c85c36c672cf8942331496efcdca23850042ef1541d15185a8db5f4bb6d70ee89bce33012b8a9e17cb61c30810980870a8d9790860b71ad33b9b0e15bdc669c1822508ce15539c145aaa12010bbb4c387a2d96a3475203278f50b6e1379464ae2a658f53ffd4a2422021c2ae74feeae2dc6687ae9dbff55ccce6df18976759fe81719a3238400441c294793ea65c8c84a7246409d3cd4cd97313212c06fe79f75ca50780896670c37ce04bb1870b80066f7255079ae0a26aad7d6c7d82b92560e01152a29cea55f97a2fb04ce692e230753352584c84b2799bb31833941a0225985cdc68b02ec5cfea908f7659b1ce6913097677fe7615a0e2778300441ac1fdf728e5c8b539839430425ad34cfb693212c523c73f355d105808966448997d3cbb160ebb6685f6cc05599a8f25d9e12ac6466aa34a0a01106a525cdfd71722aec9b05873182a2132b624c84adb4d2f6132dd41202259b348ddf652ec5377a4bbef585e2766434c9aab28983823413d08200454c93fcdb7805e8a22c6057902b3d784c5f993212c532c7bc412bd03808966436aaeca4bb13ad3ae855bd0f1759871526aac725b2a6ba91f2060115341d2dffbe97a2629d85afc2832c07304704e266a16365c288c840a022f3820318dc42fc49f2890d16980182e5f56c9aab216769d5c74d38100454cd8ed85a305e88f22fca5a54b253ccbc3e93212ebbc1cc9758f901808964d026de8e4bb114c1f5015afce17e9739c25d9f32fa93dacdaf20201105f7fab5c0a1722167db1d9b1d094072dd7c4c84b3ad5bc636fed402022597a3f5d0112ec406f0c508e7301d465a7809aaafab02bf2a342f8000454e4fa8203525e)) else (if k < 23 then (if k < 22 then 0xae3d1f2d9ab87414cdeaf28b59184c913e6e7a333f8060292b9a812f46f5bdeac85963a25575bd0e7171b6f453ce7a9f0027e00c248aebe2b498e2b686394cdab9d7981797d42f095ae773782933bcfa01887e87d5344c1cd6a9e5a6cc9c4a25caf1bb45fb7a4b4ec5086b879f00318dc38ab58b03aad060c38886fae0cd5e0f70c2b91773b0ad88a473d806417e8602c9787759709e38f0f4e2680bbcf118c05bb330ad6bc7fe7a00ca290fdc65360f2b1aa53db4e2f474f576fe830ae48d35731ffc9a4f201905e2b065a1b1dd60e6de71db5a75c0aecbd85fb7b67ab3ae888f79e00318d37285833a3aabcf259d858503f965d6fc0c2b9176dd3df1e5213b806417e8bce4d20775702e2d0068097b3fba8fb17edee9c46bc6b877a7600c6345f04ae9e8eaaccf0c9c3d04520bb747f82f097a8a343f6751bcea01886ee485d4b51cd5730bf1066734eb2ee7bfc5c6e35af9925087e09d00308e71e1bfa4c38aa986d9bef95c761e5cd008bc25e62d3c157d0653980621bd8daeac507354958ca68136b02afb950417edeaa0b19d038e067200c6365a9c5aa90eaa7f48425e8f16e22f7200a30ae2ef88ed33c36ece201906b05eea8901dd4d7be5fabff5c0c0ae2c205fb7ac820eb6c0c039c00318d86b2906a83aa961dd7549eb11499dc3158c2b8a7e1eaa4feee93780641b6180b9e347752288259915a23e9db814d18c03d573090bbceb66e00ca382bff463e8f2a31ab7beeb8a72e656f8dc3252c258d4262565e4da019877b57569ca1ed43c8dda4a592ed41edde3c6300f76091775bdcc9b00328dfac2a437c3ca82b8b7d9f3a12c13db9580c2b8dc2fb824aa84f35806419bc9fef270774fbc04b2af12cb4b4b6dd118c03a4ecd7a0824fa6a00ca39b46e08680f29e41ecee328cb46b96d1e630ae39126ad39f590cd2019065ebf86b2d1dd3a17b9439af58e4bed90585fb80123d8a9d742f9a00318adc8a01f763aa6f574192c7ed1353daf9c0c2b8e03a61bc130b5338064199bf487664774d4fee47135de0c78b5a5918c034b8d03c8f10b66600ca3c8a9795cf0f29969f4f1e156836e76aaf8325297c6170ca636a4ca01988d494114531ed306833291f67ae30ed427c6300d902bad38575f9900328ef0a91dc503ca5bf929eb8d49004eda5df8c2b91136345c924e9318064180c0df2174774ae449fb522df35e5b46e318c0332e010779bb366200ca3d558c5e010f29492e9c434d0e393b6840e30ae476200f1fa4604c201905e9b7e30c41dd26ba8f95e5c49271acf4a45fb854ec967836924980031882faca4f1e3aa489ea7bc4b0e20f7d9c250c2b9196aa1f81053f2f806417c8bc67d787748790a27c67af7fe0b336b18c03017f795d1594a5e00ca3eebe6cb678f28fbc9771d57e030cf65d1c325273d4c243d67b6cba01989fbde0ed721ed1d0e66d24509ef192ca6b06300ccca6096b66a59700328f5433fefb83ca35474e17422f7912d92670c949cb2da80f6850f2d80662811d935c5c7b460e3df76ebbc85f6b1fef19923e8f460193016a5a00ce63804e497e0fa8ae73d49f84942a496362233f681352a88f2167cb201a0f0f7891ac51fd1364059e9ecfc577ec58d46991088273f7053b5960034a36f278e96e40a21f3535a744dbd8d588ab8cfda1156a0b0b58572b80683bd596e049c7f43a3d9b2635f519c6b0c791a64408fc17dcc7c8a5600d28e8dd8766310286129a4f92aaf7d4b60f30359a7bd2353abc5f4caa01a94bf8b4fe5b20d09bb1b92d86bb9c6ac0adc6cd8e6c248247751a950035af8f4a3507442a0ea2375d0c64495cd7eed0dcf99f2c4e4e9b63b29806c6ba8747405c874139c90bc3f76b03faf8fd1b363a36dfc76faf7a5200d6bdf6b3592a10a813eaf91f6502c7f35e840359a875ef5ecfc969ca201a945e86ef87820d0013b361e541af8eabbd0469913af29f8dde04f940034a1c7273599a409fb54a76eb3435b87575318d669f77019d49f23d27806a52bbc5deb68833ed0414079183eff7ae5831b362e100d2bbb476a4e00d6c462415d2a10a7c6bdf6454f82c2295c14c373e3954a6dfc392fc9a01b1c729ede61421cf66e898b45de72f6eb6f20702028d371387193b930036c0d5f973adc449e80adba03368aa2a56b760dcf8f213b772f29df25806c715e089c118873c672370709928ed8ad20d1b36360adedc470aba4a00d6c023813b1310a7799df653bc229e4d59a62373e3a620c4ed0a00c9201b1c69c342c0b21ceccb097e50dd2692ab214870200af1ecbbdda81920036c1d514b206a449d4c4b985ab9657d4d61ba0e3873df72be99ad8b23806e95d1f3fa8cc8b39fe76bafbb1240daabe961cd9ca13068ab95cde4600df516372ebd291a72c8b0d64cc47414b5736e38e1d090bd33c551ec8a01ba56b42a35fc22ce329023ae79e5042ead360736721d8b156a1b7b910037d49058a81ba469c1819bc38e0e96a5d57fd8ea152f9387e1a81bb218070bd4e1204eb08f3796288aa99f108d1aab1e1cd9c9004c56683e7a4200df51f6dc1b8311a6df843dd829054e6954c7e38e1da453f472509e48201ba5178957c7722cd988873f65010af32a858873671d84310aa2e46900037d4b5d86e51e46 else 0xc1c91e432313a68a468aad859581e8a1abd1e5e75f8045b852f29a3643782f51924a771e9c5fd105b0ac160c2290d2ec516be0089a93738553606b04affd55580b50db3a16ba1656032eb50ab6c4757a0116e347492d5b0de06eb97e4d9d67f3fb419802e5287e9aa19e742baf00234e90bcaaa6c1cc08eebff894d2c5cce80b085958222977945ec035d8045b838b565910378080cd98f835cc003cfc620b94a1156828cb4d6eba008d3aa96148d9072ffc79124d929ad53d9eec816560b3a2546e3898d720116dfaedd9f030ddfd1b2ae3118ace7df3c99c2e527d28bd345b39aae00234eddd4a21ae1cbf54eaede0a3be613e76b485ff1b5c115880665b5b8047840cd42f0dc3b7e0ce2cb7a6acb3b0ce86c0b949fbd5e5cb837c6b6008d3b437f37ac072fadff17bd6d346d819c6da165616068ffea421e56a0116dad30c5c430ddf34c57a5959dcdfef379c02e5277bc7073e94c3ad00234f050b01c161cbe1b1e10616dc55a9e6cb9859586a3206e71f6ad598045b631d234220377b99699886dd0fa58cd4760b949c1f02799ef84eb2008d3ce683474f072f5f93563740f3207999ef217fc541ed09831cf8d62011e1ba5aacd1b0ede97f44fa7f5e8f543329e82e5275efbc8bfda40ac00234f11ff20d681cbce18789ac6c4673b662be85ff141eb9bff0b5b957804787536e1c1a43b7926508d39dcb316fcc0800c67b215addbf42696ae0090e17007d2f387af1132f00cbf71e4c99770417fc53378c8d1deead5a011e1c0e1ecbf20eddfb3811c570083ae32da10319ec68333ca1b344ab00243869591b09c1ebba8165ab68232033e58c306689c5df4df4926b15580495ad74b9d3783f76b38075956f3cac1cac870d3abe029240f86b0aaa00948a8e1864f9882ec2dbac1768fbaf0f94f141b4881fcf6cfd8fdf552012cc0f52039a010dd5e8ff3a656d4ec7328a3038370a66da00acdecaa00260dc23f3821022ba6ed20990728cf9fe4ec686d220ba12e2c04a9553804b30223d78ec043744118ed26410c784c988e0e0dbe74570ba03b26a6009838f1ed16ea88ae74926a453444db13927201b4885adca8d95404d4a012cbf413c6a8810dcc2045a8f456501b723a443836f61e4c1c2e6e9a900260e57da85ab222b935ca8841dbfcc61e44ca073b9b6a59fdc740ab51804d09e168494904771cf1e46ec04d8313c84970ee0aebdcc85731f1ea2009beecb443311092e2655dd65ec9c9e2b8ff321e944996dc95186c4542013b9560f8a9c112dc25923768441bec4f1ea6c3b82c44560614acc1a80026fb6d8b565f824b7fcf25694695e24663acf07a5122a14626dea154f804ee57407050e44b6f5d89d161f51718dc70a00fb39541cd196167329e009fa93089ee4389add8261a7ff0431ac58d7441e94499783bf0b46e53a013b95605caf6412db89384c76a9da13df19a903ece4babf6cd3830aa70027ea922b2b9b826b6c449b7b5308ff39e30d2880e80492630fe36a54d8050c50cacacb344f6cec496d0bef915b1c5ca810866d49969b7c575a9a00a36a5a8a32c88a2d8a00a18dd61a109b8af5221dfb130e11091a7f532014a9689c8cc7b14daecf193e3b4f2f71714ab0456509f96c7299148a60029cb3637d23ce2ab58bc78d62339ecc5e26d788e15541202a730e894b805487a7e01dcc8576a7b5d8e5e94ec648c48b1115943e87443359cf29600a72c2e263b558aad3be76445341277538876623854d74683ad01cf52a01522232a7d46b15da50c6a6bf241fc0ab0fad048b0244ac7fa260e1a5002abd8f7c41e662cb45382bb5bb5303eae1cdb08e154c9770bf2d78f49805487dfcc67d4457680af606f18fdb915c34b811594b804a0428410a9200a72893a9ff6d8aaceddd4cbef10c1c6f85f742385513e764646671d22015220672eda2d15d9b4b91f38b09e39bb0aaf0456533b90d5234055a40029c9f951173902ab31b7504dedddb8c5e12df8877fa0d63bae02d5b4780529f1c575f98853659af18062920ea64c20c211594c73d0dd46be5a8e00a7281fd5a9d40aac9fdf99695f3171e183788238547af92c107966d1a015224f892801e15d918c2802b4c49bfcb05b1848afeb048dbee4d8ea3002abf44de0fc1c2cb1e3943f59432635e608e4894aa6ac2a5bc6110d45805674dedcdaab45b632b4ad682f53f307c0ccb12fe9ef91338ebb7fa8a00aed6de9b90a60bac51ee5ed82e6a281780f9826cfde4f6c6d06f5f51201618963b28e6517d87ce7413c3d8e3a3f00b384f44fb6b73cb975fda2002cacb029e832830b0abe577daac537895fee80a1d46cb6f3bb34e7b43805a50a361334a86360bc0096706516740bf8d314a3da63e2516703468600b690bc232f610cac04083bc490aa58fd7e7ac2a1a48914fcce86aad0a0171033440babd19d7e121c2034fc325aafbb60528f6d71bddf19d7ca1002da410de92ace32af74690384f57ef2d5f4ed8a869169b174f3349d41805c4127c5dec80675e4d24d01bf385750be4de15766857d104e0cc6a8200ba754e4ff8580d2bb62fae67833489037bfc22bbf58cb7730eabd5d020178d2076b771e1ad74576fca3c2a7dcaaf6b8c5923bbf265e54b6c5a0002f975c10b9e3a36) else (if k < 24 then 0xd583917b866da306672a7281dcf7084b90fc47177f80367d0ae8c7a7c13aa68a3d9388eed71ee4fe60423e80ebed22afbf6fe006e9c72e4ac3482b539459d298f9ecaa5c95d2091bc002d8e78a145dfa00e07f4c1ac90e05ea4aede72a422c987b917ac108fa1de43e65f692bf001ba711fe4fe7a0ad446a39d7097d2dc2720768246ef635ac67ba5df7d80382013823aeac17a7eeda212d8d474d1e3bee04f7d443d512ab2d9afa0071e45c35d19d8334ea0e3e9b748d9befc6dde091bc0041bf6b0be3df200e07f4b11c02c05e9ac84e9f7379270778c7c813df47300127f5b63be001c7958073d6380cd309db805731d9a957167a8246f035c1071dcf577b80381fbd0c39f6c17a5755da5a2e7dce46e27f504f7d0f8f78a4d8152f60071e5b718ac0203349ae127c24e79c6cbc45f00ac380931c88dae7bdea00e718edab955a06e90e2e72e16defb6e3877ec172eb973904236466bd001d4cee6837c160ed1cd387bb137b830ef0c7e02b0e0f89450aee00d798039c5e3ccf49041ba2fc2d1bdad9e8b15e13fe05cbad1ebd23dbf346f20075343d6d1e1183b44bbdc74f5adc7ec3c1e020c6b2e1b8f8372d23de200edba6ebd3c5507e86fedea091cf68fc7828081a7dfba43fde6077bbc001e21c38e6ff5a10d090c3df4606997ddf0281831acc5bfba0690d0177803b6e42ff0a5401fa0835b2a5cff6f679e000505cbb35c38e04501e6ee007531a4daaf7983b3fca71352dc19d42dbf60e0c6b2c6dba0a12f4fdda00edbb23285b7e07e7d1c72efa6cec54277d8201a7ddd94ebb5b4570bb001e228c5b1a7ac10cf54849f4696feb64ef8850384ab3da255fb2ae775803d1bd8ff304e8239e0afaca7d338426fdec0d0773344efb47b0ee3eea007be5b9d76d4784b3ad9e2c2a032dc5fbbce200fba21bff256a5661dd200fb289299c3bd09e733bbacf2d37a271b788481dccd7f7956d546c7ba001ef9412067a6a12ce18788a70b2d90566ee8983ee87ce29393f834b73803eca68d8ccaac279b92f8862c106dba3dd8150846e7f6b264ec61c6e6007f45279cac6d05335ea06b0fbc4d91e3ba62c11617ef1a11b11e73dca0101ebb1be95300ae695c3f6e5f4d6e55773858246a5a3af2b9a5e48b90020a9adf70a46e16ccdc926aa4a9780ea6e48c845860cb3b389934057180407a79d5610dc2b991b40977b7caba48dc4190846ee50505e8516c6e2007f42776d134885330fabf7e04b8000bfb7e340fba37c6fef27bf81dc200fb1f3ddd44eb09e5f7e0fff8a8251aef6e874211bb427e814d4a69b8001fd0c085f07f614cba0d4fa1e99deb26eda8f84585ee1cafec399356f80407b49c6b7d442b96a3d86cb2db52d4cdb022091a8c5c2b30be1d76de0082ab0d15e6b005b2c0c1133729cefe45b56481308b50f3862223a55ba0108bf6a4c6c6f0be55a10c17ddbfd515f6989827b8988cfd17383d8b70021855d4d9d36218ca65406f09a8381786d09404c22db149d0684b596d80422fabc0848fc2f942cc06c645650107d9c2809ee25b5b1fc74e56ada008615a4181354863271e1118fec78c393b2e541308bb0e0c456c6abdb20108bcd90440e10be4bc56bece48b8bffb648b427b88c8829402d0e4b6002185afd90e98018c929d7912eb85a27d6c69804c22efa906331b2376b80422f1e939c7b82f91b606bae5061f514d8832091a99a4900ea1f1c2d60082a55c15d36585b2230d158154744513b06641308b6bdf288bb0605aa0108beb533f9580be41eb315d1a7ff271b5f8d0246a684c56995fb38b50020a94b17afd0a16c7ee9a98f225c21eb6bc9b84c22d09906c4925d56980422ff4fe8e9502f8f3fa33d925b2e8d8d7438091a9b5f59bf60ac9ed20082a49c9e825185b1d442cf801379d069ade741308b18ce198a9ec75a20108c0f435a2be0be381249a07189ef1275a8f027b8500871df17b3cb400218752265379e18c6b38aa47a80cf18d6b29f04c22d41d001392a916780422fdc47c1cec2f8cc99d6358091409bd603f09ee12b3b9ddb1262ece00861dda30748b863185851f4bf1f628afab68014af940955324c3c9d9a010fb8ba2b77b50ce2e3ad940094ef63675590827b84c8d82b433f50b30021876a5f97ff218c578a710a4841f20c6a8a2052be3b2e0ce848ba9658043eec110eacf8338a53eeb42fe1de435d4c450ac17977ba83bd5deeca00899e502061f486b136d2c97b1233238fa8e8a14af924de4251fc24592010fb97a2e22360ce2465059c284c333a75091c27b866dc2f57426a5b2002186b1d1db82c18c43df8e47dd1b0cfe69ea504c235cc6ace64cde76380422c1e7e69ae82f87dea3ed90477635bd384d091abdeb4828b28e36c6008295811e1d0d05b0e82b6b66fd7c56bba669e1308d48d21b9676a758a0108b1a3f567e60be1a907581158785cf34b94027b84ff0007141333b1002187537ed3df818c303717757704b90fe94a9052bde678c2cdf9427618043f1170565138338569b4e4060b4a1e2d245409ee1715bb874fb446c200861bee69b873863099914cc828f818dfa3eaa14af77d7beaa9ca24582010fc525c3bfb60ce10bd86bce8e66c617469602b0581414ed7d00f4b000226a5a759783c1a else 0x36c5f108c46aa007edd5d9605cba01784d220341e2200d38cb1ba59da03ed642b432d0dbbe0cbaa7300d3f84434336c240bc4001ad7da19fb86408da78eb4f95d9d1339f526701dcf87172c5d00f1b8780367c7952f916413b4530365099caaa84e9fd0034fe1ddaa68c5fb670e006b5f167229c282367686389b078c8eb9d35a205cba67dd6e73077661a00d38a226e615c03ecc558d640dce7c11fa574c0d3f84424d0b977c4c3001ad7da264d1a608d93b4dabeab47010d7486a81dcf6a3c8b158ef698580367d32561c01c13b1d7e033b252dc7d9e8bd70423f6474cc54f0ee30a006e96abaf132982b627253ca3e4fb14c1d0dae091bfc23485a5897b61200e066deaae01a05ec269e1b6490dd61dba0760108fddf4395bdd447c2001ba58bb0078de0ad7fde449ad674b6fff3e6c81dcf8a7e6ee51ba178380367c623a7ff9c13af5d25a9afc3681d1e77db034fee5eb07cbb906306006b5a0b4b6c778235d7d08bda5c426065ce5ba0773e1d034a45a3bd60a00d9f1dcedeea604eb87f994841be822f39b77c0d3fbcb8dc61d133fc1001ad66dcb7c38008d6c0a9d1ed0fa417e7347001dcf7083ba4d355878180367d0af5bfc1013ace2c436b5fc0963ce63e2034feffe7ba3bac4fb02006b596276363f82358886cd4b50383a79cbdc80773db508a3ed1e00e0200d9f480a8976504eae96af803ea5936ff96790108faa0629ca71d43c0001ba6dcc7791c60a))))) else (if k < 38 then (if k < 31 then (if k < 28 then (if k < 26 then 0xc84120a87dc3456f887afc0238f422a180a52601f835727ffbac0dd6821891e35f1c5587f3610ae380a708e883a5e918683e06c286f4e0bd44d0830376dd9dc757da3420cd3020ddc7783936f4ba87a0dadaf29b7523aa185e96cd3fb97c066c4407be059b2566d1770ce1d0f01bad713dcaa7ab440b98165952f94605d87ebac0e3429bdc8afe70a41d838041e79999b5e8a16bafb963e5fa3fec0f8fb8166deb9ec9426aaf83a06eaea130a065d5102c8c179757a42c0721e903038ce9c687a94cdd80720e01b96660ddeba2857462cf5aba218ba83c01e0897bcf61ab09aa3e0e01c5da8022438ef460aaea773da707a51c875c74142ac44d36593a85a1b83972c2220571b28e14e99e84b7a8112df0e71482e49ed918b67c73183607461290ff3e6ed2028ec0bdb61621de541c5330687be6b1a22b28dd86a0ebbe084a0b3afa48500d27e08825df3743787e0e8ba1a68d616d5470d01ddc804c5ac9914a09c86d23551ddc81806cd34200ef4659f473a6641983c864890b0c37696131eecef96351d7a20d52d8460b4192b87aa73f83207ab467bd6c49e530255a3457e3f1bbf241a167097f06018e67ad3268620f8be014370382a6848edf45437399f1b0330e2147911f4cb6e41ab30c01f83ce8255f7d34e08e526bff839fe039063df42be754c9667a3cfd81783fe594c7fa30429e115a02204120f2b8f0c34385db57a7cb4126383c2e081a088ac9a4ea54021d3a86312a436bea17d930c737ab457a3f0a7405a106f29528448ada8841e78724fe38a15702e93a1a6050abc380456c10b021563e0893757d5208052529065b1fef105aea437b2a1fb81993def415843a1b54d42b276a60f9ad19f83ebca1dc0b15b87548ca2c502e172f82a089318fc2d0ac9d501e57ecaa1693da79a15a050f653b582b90e9df58521166621c7529e3aa83af4ed0c00e0d86282a2aa20429a9d2ca7fbf4b0a0234e280b6d3bc556072760b3875bf86c40522844374faa7d139648d813847a33ee2baa0a2ae0de13452ced67d17109ff688cc5cd0bcbca5c6882609173a6d9dca265601ae98f806c81a7866137371253a4582afe58c0004a12792f175d70b0ac834233353aec075c0c25d06261cac766b01d8e4f090258c072606cf615a064ea367acf63f9a984973c4f2336ad8e73d063c1184c5445e1d2f272b60c31e881df0a172b908e8c8a41989fc3243053602209b27248db43cd570178e0773fdbcbd49011467153d5810db987573384213b71f07461baeae82d7270bbf7bc3baa02176a2bee80878294abb250802817ce1e71b8db5e05794527e500fc34a040c0c5ac3f68301ec668ae0f85189e7502a1f8abe0a88fc6723392b18507d288bb53c813c8cdc6a101e0a5df12080e658580143fedb387ae5b9880f19f1823b0368e04f003183a15185176ce8701b0826dc7f1d04f6989141d1d631b9a05a6917d8c010702aeb9d7346238f6204a76bb2ca84ede428380dc6656a32dbf80285c00d8575a71bb0fdec2c608e6f0fb27e2dc2a806bc28d27283705d6e1376c1a0b1ce0ffffffb7d9010fe78e1df2deae4e0ced11b06df208d0dee53d832169e1e854ae077b2820622b4604f2eddd818c3a377dd8bb52ea87b4b0602e120f1a74581d6603d9b0cbaafbda84382f5a471d8d5a09147fe6b20b85dfac0e827a782ce074eafbeec0d1f62805a5c8e96a160df40c17b54160bfbe9dbb7d357da00dd5ef470576e64200ac451de3d33cd864919f602a187894d9223281b481a2354f618ec74728147ae3d3331ba77bdea52e050320d7be20633096a0314134ee10a58054826da47d3a926a0cb190e960986689a33e458ed2d605c86869c9e64c4b40497c90019c10f23ee750f4120d23be667e89dfdb00ad1fb2f3ace70b9408a8520b7a1f85ff7912130221aeff5e405a1e6b681428fb3a68586e0601042e42d76b948db4b02d4040373f520b4dd6ad6e025648375a5e5b04081e69c887d059e7b050d6d0078716dc518cf061ede04506bf88501d79de03899916904080dec758c280e0e95171f778e64dc007eb13f7b1180f254068c323842d7bd74e0ba5d81a1e09da5e635136b880e6e380842e2edb7c0c0aa486bbfcc40e3d48020303dece3def88a677201a10508fe2cc64c6815f9c939d592e3f6ee8ca00587fa84b12a3feeee602eb198b808c6994b027dc92cbc17e197e421db80a108420dc2e7da1dd0052d2315bcf7b52e20478d26467b69e93f044118122254ed40cf563aba8090d91fe958677cc007ebe4de98cb9d60cb6340020477e021bc91ac97600f8784ee127d9ef700dccc9e8ad2ed072622aba03894e74cb9ca70c6ee01a00a3bc1e792738017839427ee2cd39be8f3b806136da0370520715e0029ff42382efeb8be026db28fc98dc0ca9d8c5100a28931731e7e41bbc80413a93bd5ca86c9803dde534daa55afcd76a9601055d8ad3730135f7a005d89632c81dc7a8005c0ca941d5722d61a0e4e018b5d4d6a11193bef600794ca2acba08c68007ac957b066de35bbc6aa40218d3c8fe19cdbf5f000738ca3b8eb1eebc007ab2b9a84719413ee027802367c193afe79afbe800000000000000000000025878380fcf11dc8470007aceaf005dd0c77e else (if k < 27 then 0x1c1e6e99e54c7c6dc11a20b763e507b598b4ff9e3f820d8713caf37162637bac61177b05af7422fa76e64ea1023da2653187e041168bcf346114486e71712ef1f24b67a4561add8f8f4aac4a1fd2e0fa083627f7bf6b20898dadaf9fec4b44fb20899c1bcaa8187ead4c28331f010932be270f2a5141b1a8e6492757c720910e9b7c6b183283169d4383d82175c1a0be38be2a35b38502e9bb3d9ab21d386f2aa2de0ef9c8a3047a0424c4cc27536a4506a643e9767945648443136df1aad051e26530c60f2085daf0df568e58a8d2c35fa570cbf0ae084ff5bfc00a475e58462791e010e3f5b1ff462f161a17cd5811ad200b9907b13829560b6c34ae6a3c3b822194e2eaa10122e33ae90a6311bb676320ac770b548d007961b823876044d76dedc94d2460665b600c1ab320bbc40c5ae0a56ce29810eb9220ea08861df30da0fc8b8cab40f0ad6f3ba3d080641c2d4eee35232ea0901d0113664935a69e91819164b9d53ecbfaf40fe79b88bd888c5515949fc39822c26cfce3d43e3231ac356aab1c4c2261f85670b53e66d8d64991dc72044d91f67b5b6c4606257d240e7d0c73003e778e22f57603280bff3e0e208b0b832c248978c8c2b028b7a9f6a24cc7bc81c5e7f68db8e0ac02a1c0118dc3daa71c391a181631824197a14d28f542b8ee20d23d54706230378237565d5133eae362facc71ad33955e501e5e9723e82d599437837386e0479f0673531b6c705e5adeaf09954a0363c29ce54165fa3ef8816b18da090ac8ea5545748e8bab8e855e919255d8772c9cc0b6a1152e9cf9691b01243c543ed685b1e17179f7e78ef785fc0ec0b39b279c094b8b3289035824e543b066ab023e2db04f9fdaa3e24d81d37a73c7098f21dd4633246a04a868356e38c8c805a62efa728cab60f639dc0e6c9f2cabb61105d38d209392e369bd20b8f8b2cb0e8873194d30072911cf1c02a1b8d5998c31a012a20a7a118d8f20161a0db04da18b2528e2d4ba148277c099a8f47c33825a3b84de4281a422bb5af55f244c740c1c10d73c70fb62456a1f3806604a8554be48441480566e9ee345c9e51b2378e4e85203cbd59766cb98ca096900873e9fc1908aae41fd75e89053846df59d22bb7ee40e5efecc1901302f765e5018d22151d8b88e9b9d40048d99dba766235a1f11f4a083182669f317f949264629bd8b6fe563b3f0f1aea0754e818a720357dd786204da0f07fd756f4905280194781bab25dc35408eb6076e85b8415a700c209cdd3f1a65aa6928a30b6ed625d941a706959dd53a5407b52cb1bc918013673f7b4d86ef241422e9231ba88db8c8d0653ad818ca3a38caf95c2f8273853c33d858e4a27c90b861b4a59adc19c307611bd7b2e1062a9285e04f47ca818b1d9c984e992c8271467e12832f26ece66a0632ae8b2fa0ba0a046801dc4e609389b40bae64d0a7057864bdddb52a46ed5322a68b170143fdc981884ad281329f8587f2acf8a88c72e3b9b096a4692730ff02d828eef1574ac71a5225d7ce8eb8303fecf189c177977593d14b5a2f685a052bdd82f138854a84ab774e3da289c8da30a48eff1a9a36d5ee5bcf0b20a73d24926251c958937f42bf93202ab7c60225e168a5e3ad7e8028c160152068972d22a52c123201b494c50bf168bdf7bc5dbb80a6661c813a2b82ab324056114ba5a23e8613b55f66426917752791cb9c3744e42370c560564d58da5b43fcb846d9f275f745ee73a2e570f2fbdbf47b00736f70aa0ae6f6facb3c8e9788bc6ba85cfcc393dc5b875e77c6b5d482540df41501608f1c3553be930113b3967d8a2562ef0b4c13d2022013aa9027cda2982c88585ce7c74e6221fb81b455e2da76d164e779df2d84ebdc744cdc520581f6aa1121e94c043019abaa852c720a2c098f48069a2bdcfdc97f8a20b22897cc9a9d1988841a948e68361702856ec1ea84645a00300815b14016846cae1973913210464e5b1f3046e198ab8abd80fab444ca2e25242782d88898e13ba9e662012c4732bf331c421529c7b62c5b000cccf8f044e05c1378cdad1294d03f31f8bd414ef07d029c3cf603f2e856b989f5109a0b6201a85702f99987c7d94e3199118ef452695ed8ae5d1522ab700b1301705a5bc1adbc7340f52ffcc89726c2880a294bde1b6897a03d2bff22582e902915dbab5e6a1e2ccc1ab10100d9a140ac7c2414293f1db7a2c44a05e2d53171824b4d83b6774bfe76d7d15a27862f909659d421ac8f6f0920be791c0c8cba49b874ebb414f0c3d67884deddf3950170062fcbee8120181416718b2083380e6129da7fa0433f08999ebea2e07361b295845023830b3d624f656da721c49dd75632e500f912ec27da638ad5d06d4e940460628165952b8b34e837a411a73ebea2e5e25490fc0d1019012f61aac88a0c74ceaeecfdc79d86d6a8e6084fb8bdf849729f99aee484af3a2e4d1101934e6724a529d3c0d71a89d01720c800890a7bf63753026785bbe14218330110fdfd15827a1a6c37faebcda0bc111cd57f270ae6c55371d2244206734e9cfa34974f833ea8a861ad16333c230aeff0e4396df1393bf78820d0d52fb5a7a6b9f865fa3418bc5c1c04444f6dff9ca84566ed432bd1001a692e7a01305b40 else 0x2ccf1bbd6f2e50a9d9afffb062ca4606f47697f85f817c3123e0e04cdde5915b275822adec7e35b44612a100417927a18e4be02fed68e8d29213c0b11a67cb74be99c9a6ad0ec18b2c52e604f2da197a05f0bf5864b65b77960135724c10138540d472d818491ae7776761812f00bc76e80bb941eee2bbe3f1903133e0e59a687b062ca440d8097250e5d817c312a491b889de56f44df34f5ee7655348526129face7b502fbdfcba02fef9292cdadf3c0acd855cf6447f3b146872cc31cbb902a780ece5972060b2adf3c530d78957906ef4f2c286b88cfb6987caef2594d7e6df42e00c30e7c715fee6f22aae1046607ecda5799d0e312b8a661b5febcb545b818973621f661d5e654d44025ef5c855f03356162bb671c9dc53957a4b603199ecd1057ce3d0a898da69ae4056b2e66148c63f6c1f2ce2d83e216a0640b8fe73e52c7a94f130ba586c34310ccafa58e0feb6499a97c2982d00c9cad9cf3b470f6299e968bdc6252c7c19396b1f41d4221a1430ec85981970185a5a04ddee52b5b2bc239105c0c32270638401b6ab5881f6ccb203271f9ebf8c2abd8a45c9a306fd4d4b5e63b68c7d06aacb1be8a2c8962065c17f8dbbf937b9469bd54c23af14dd0c63dd8e1014b96a09fe6912c00c9c666ede157cf6288fe73c7d882cc9798a1db18ff0a09237443f0e57819008ee97d1d85ea5098bcc41b9efa88c30f7f6383ffe50ee7fc86acae032722ec5e4a4f3d8a023726f3872abe3c61586c7d035fdc2bd03e4d15a065c747e28aa1d7b93e2b2bfd17e894d1cc181d9130c30ea62da99f22b00cd56c300d639af8278203e2a6ab0e91d180a5b2581de46d28c4590055819e478d18ea695f24e7d61759e6a3183b2fc8f65143f9378a99fe000aa0343d038be0b753e89beda1f04b5b02ccc5efa4caf07bd312ebd05ab95206963685a79ecf7d935c159ab3a2b52f1cbcc599451143e0440833f32a00d0f18c7b709d6fa2674f5472adc327d51772d325827f0d81f34562253819e35313991435f24c6394d4942a3d3352e99f644c603c8d3dc2875ca60335045db5c77dbe097ba8d051b8fdd43c5c9c6c9609c0f82e6e4e3794a0678db9faef5e17c92d5c39f17e4ba5214b80999450d8fffe774038a2900d0f867538c68efa25687670a3897b1fc16db5b2bc0c6ebc2d748b2e5181a5aff19a0ad41f64a4ada49c38747c8b2d6b065dbf7ba0bdaf0fa10a20352e5347689a4bf093899e72ac96094ce5a3e8cc7fa969b38e3c11494206b4dc20c238e77e924fc5f8fda0d6ea8cb34e59a8e730391589236d2800d887b08dcb3a8fe245cb4209123845b69643f3383b17026012ac8464f81b4e99407e7991fe4833cfcc41cc3fc3f2c3c2676b233436be2413489e037192bf7553584008f5cbc8914387d8f457e0ece0ed9372c6a0f42413a06d3806e5aea287f91ca3d245136287a2cae9319a8edfe0491c10d942700d87a767f223eafe2351d13937590a2db95ac8b383b35b3d36e1efd04d81b4e5e647dbec1fe461e601f4725d30792b0d566a3bbeafded9757949a0361e20df7c338bf88b324b6fa78b67b6455834ce0ec9771ac576d1613206d39f70bb6ee87f914504c9887c56638ca9df59dac0e5ab1d3b905d2600dc744e29713dd002247a4a30e86747de95170b3e74822b0259355c84b81bcfbb5da8e71e02440a878e5f339bed229e4768321aea025e9634b896038221c770fb76c08870bbcd110ba9acda53354d12b3ed455628c37a92a0714b16da3a6328190c05ff780025ab93ca543da3e4450dfd8d6c0732500e4ad9376e402d04213e990bb5adfbbde14839b44ad1cd93cd70fa364981c527f716bb1820641f8fd97e2d9dcda728bd668f90af1bc5884e248920392c39d9ed5ffc1082e9a31c8c1947ec250e76d12b4b71451034ec3922071496e9b923b281903c2d9f7e1ed44418a0a79a3e41acda2262dd442400e4b327a150fa70420365ecb5782177bc13f0134ae2f91f6c23820664781cdb001f1c40f20a3fe8de7e5b1571bff2796669bfb120b51d3bd4348e03a40149ab925e4187eca8a0db697a26484e992d445e36a8f59807a511a075990dfbc5d2d838fb8717ea46f4750e49c0b1aa18aebc32b625f972300ed67881f93ee1081f2f27e335100839c135c83574b1b96498f47bf24581df3c5a540b91e123ddaf438239d4a2ec266f56b4c948d0d6fb6ce948a03c762141bbb84c287aaf8aee73bd1ab7c4c4b0d75f74e7f4f90491a91207a0c915905d58858f352c75289d9e4cb8976f1b04b664d4bce8e6262200f65d94ea056ef0c1e28dcbf5135dcf1312c90b5d7e0a39029ebc8b24381e82a820ff577e163bceca4c8dc6ace5d254856c12d74a581a37160c8603d97b8c61afe34307697ed4b7359c210a49fced8ebccd57f7b8ca5f10a07c563c5c7e885868eb24d5d8d9dcd60c092d2db363c3b54ca135e742100fafcb857d2a0b0e1d233ec52fec5054d92357369dfc8f7db6877ad64181fa9c9e8d96e8a1e39c3d83609c1d9f88242136d9efcaac38fdce7788203fe8a661628114407282d6566fa07ad1647af2dc03e4485552c0a1d102080ff91fb5f187888e2fc1e556a2e9eb488e371b9939501525e881552001045d1422880c312)) else (if k < 29 then 0x3e2cf0c5fe80c953da478b2947a64becd661ca127f8117708b54e887d967bccebbccb8b0042748a5a52f4e44258a7847378fe0233c4eec7765e330f6801ce72874e875e90b3aa6b4eb96b2318776c1fa04716096ba15ab669eaccd859ed05cc535203854f00186547d0812bb3f008f674ae7935c4ce3d1333cb162818663a3e132a12c9f80c26c691827d8121468b0255f8d9e7999bbcacf84380b84776a548b1919a21da79944fa024787c1b8e50cb40f21a3dece673c08748e55ea84b2f5bb0dbeae871f2048510d744a818679e202449c8eef4a6151b7cd4f00680d47c5575943e008f611898b8bfece3bfa0e3fdf58fc9a52349b29ad51516308e1a5287b811c3c380daed919a7767b7035ec83f2f44647953c0163890a94e11b0f6023d892d6d017db38edb6cbada6858a5a08bf7ca6b54f6d7655a6bc19ea0470e3fba45ca0669d93c7b6f9648548d516c014f004eb0a4d06e9a13d008f631b2f2c404ce3ae1739bce36736b022b222a12bde5f70d41bfee79812155e1356811d9e7536b4b37b0c251e545188548ae2a3a90fd033ccf20247ccbc726d17340e95518e931c70de9a89994a9e08dd4286e280871e20499e204af0673689d07a217161a0489b1120395556889b5bcc35f703c0094883cdb6b868d239c94753ac4d434fca21a92add7d6564c1c652c877812baa21e01e5ada67306a493e9f08adc043e9556204f8657cb27dc7cee025c8cab2dbddfb50e4f57f7379ce8a6d6873b2ad0b45e72b552b17a9da04c38d8e6258046a9c7bbd45e2e4c2ca690d4755babbf4b5273015473b0099c25ebd20b66d638b197dc75caf888fa18302ba81db0979c91908875813626f50805435ae70d77a2f6bb026be342ba457b582fa41cfb1fc04ea02719792125ac0b60e097a9158c4c4f9ee84dceb0358d343b9e9bfb79d204edccfac162db6c9bf00e61df9e4938ed088ad5ed6168a651bc43ee3a009c6502827573ed8379a5741c6bedf2a4a0eb82c0d614d2411737cc073813b75e922cdf01b26ea9338f01f0c9104418b357b589a672a28d7558e602718eaa6b7dc9b60dc3b7bf1093a27fac827eeb035828589292e0029ca04eddb3e6ed6516c9b649621c207079d6903ce95ed636becb5cf5ac439009c624f137d2f8d8368381a573a39951aa053f2c0d5e9ab6d4ca52d471813b798c2d7dbbdb26c7bb8e62a0014308405c2587fea054f98788860e2027c60a0b021c2b68d7e0e7dfc1e9fa7c28020cb1ca2af328f0b51601c20503a00210e7416d9ad9528f69f89da120ff12961ffc3594e5a72a6238009f15d56d7fc6cda356d130284eaceaa19fbc72c728a0d96db779dd06f8140e8f052cd37db66a4f2ddd39f6bd4b63f2d1587ffbda87221b0658de027c482a1c73e3368d3888cb667afa05787dc26b035cf86a5fa8716b9ba04ed715af4a8b36c9a4e5be416f71792c4fa55d61ffdeb2ee64f126337009f137f1308c3eda34574f2de6270b2db1f24d2c728318490cf545c06d8140f29f47652cdb66823e934102c270883dfde594a0db133bf82a63cda028786569d3727b70cf32735cd3ad520307b642b35e27929fe3fcdc09b2051a52d4c685096e99c3ade059da8c1190f598d68503a2d0ca8e38b83600a4b723b12c2eade33421d8446c1969111e8d42d3c83f016208af8f46b814c48ddd603ff9be65f9cfb86a7f280fb3ccea5addfceae79f337c90d6029e4d0ae2b4c1380cadedfc606489461e7905ab685de2de8260e7491aa054818f0a29c7a70993945738470ae3f6cf0dc16e9f7f4b8c221f3483500aa737dc52f006e2322d66837a5ddc0451df59ae06661dae73b22836698157cad966b1465c663d08fd37e4f6c91c3b9f75c71b5beed1f937428d202b5619eb2084bb90c68d0e4235088711a76a76b9ad2444715ef3f8d1a20576815ee03c147298af2113b6e0b9cd84ec1f574edb435ec33b55c93400b0487a224fa12e6311946a1b18f8a60c1d5e0aed0228385e17f1d2667816383bb8eee091ce61a8bfb46b5b2c8f13a7065e0512a17c51148ce8ce02ccfc63b5f14b3a0c23e081c772a092b474490bcd3b78375bf75a2a19a05a5effddfe5647498255518ef7a9cdd70e763178145681a35fe95913300b33df9bbe4ac2e83005db61d81866e9e9cc682f34eb9f8f71c002626581697f636372251d25f821f2ba52cf1d1f394145e05172269856cd138ca02ccf5a0e980bfba0bdf12754ebe58b89c71eb2bcd3a872cfe22834f99205a606aff88e9374979bc81ca20f747198e2a757b3a2cf857edb58083200b6469195741c8ea2ef2e8f71439f3b729c2f0af999c8af045821e1463816f9f9e57e2cc9d65d5c95e352265cbd2381245f97e24f48bb832e7cc602e56b4f655e4fbb0b9a6cc6acd8ea48c86f8d0be66785a368d48bb618a05be74ebe3109675971293d787b593e350ddeb17e5f70667f800547d3100b95d3ccc6dc08ec2de0a5a0a02a6a5b31b9782ffe3babc50ebe26d8618175db5f8ae07d9da5b38668c1b6ed89ae36e3460610abb85f4179a94c202f204df1a7b93bb8b55f104ca9d7f791c6d2f0c18b39175463d62a318205f0aaf85f7e09779689b3f4584494a784d92f1818450feea79925d43000bc7d71c513c1cee else (if k < 30 then 0x5009feb312672bcf9adfc722e6370c2ccaade0909f80d2317dad4904d569f835be134ba345d95bab24632f0b0483780d80d3e01a84630984130ab13de5844926b66337ab6ba88b98e014da8547e9127a0348c22da4814955a7988d06e16a2754056c3e118cbb70d8d319537f4f006a1242b6f951cac4ee8dadcf704755a42d60da2e639fa2563ae3a029d80d22ea14e3646d569d414aff4c62559175a73f4632e8d9a5ce1e034d3a01a84ddeba96b92b13961d835bdbf7a1e8b44c68d32b592e797c0d4ba72035882cc2eb3e256a70826455b6f0a0d1d676191bff27060ac7879e64e006c0df7424908aae4dc82af8dbce31564acc5523b31a60916b77c80a9b80da1922738a04d5e9b001ac4cc4c65909593ce47cc9dc310480b1d993601b82ea82d1c922c134dfc72986e19523ab1de08ecc6b80b6e81055aa6a0368628cea7a7a57a677f723604e8248cd628d11f3246e37a7b533204d006e0eaf288da98b04ca7eecd9ac725d8d2c2bba41975d612137037769980de231eac1e2316298bfe2b4ed92f787f580b94899449c68c2d1bf653201c052c419210a2c9305fdfd380ca1fe6eaf7f69065db65d5b4774e62620378885f67aa0258a5e8004b6ad79e1c955dcf922650e628ae3f73604c007014f2ecdce2ab24b880d496f6236f1dab940247fcbbb043e4e5b9a9780e232bc3cf8df9669680651746365a3cc56dc048994fe06fbbfb9a652e01c0473a61f17dac92be16774e7075bc3cad20691ff2cdcae0b85ee4a5a0388cd103020f259a55842a7973022190d5911d25976bb03d4ea27254b007221fdabc9d6ab44a68b90847137ef17aafc624e60da31acb93c1729580e656d6d382b316a9441e5f8bd644391855ad04a325882dc64f25d452a01d0d6a0c0036aad92764ccc14ce0fa610aac269531253f297e00771a5203aa05aa13e5525ba4c8bcd4852146472d545512bfb2667af5bd61a44a00764c93e823ca2b84949ca9f519270e072a64b25b27daabd660fd1c89380eeb3a56e454797292044807fe565e2b2547d84bcb28d9d69cdccf0d2601e1a0b778f90dae922ea068cdd25b427ea86389862a881da55b435ba4a03cbb8c098b8995da43972cf3986a923594f97d325df1e807980f0a249007a86d9f947f90bc482b5660f4c9751cd29cd1267ecf27b9d2874ec09180f7309e9df0eb17a8fc7928d5489b2ebb534e74c977d8b9bc5a496f12201ea1a437b92b52f11e711b93f007b4f20a605099fb31e64b086df35a4203dccdf90218d25ea3aa657c7f1cd87c954adad325e0319d00bf293b48007a85b2522b0b0bc470d51356485ee9fb29357a67ecbef79bcfd0bd68f80f734133e7f09d7a8d8bb788a57cb60cd521f44d63acce2efae02a511e01f2bbd98cb6242f919f9b34dc3f989088a3a709b937cfaa4eff1a4f23a03ee26244bfc465fa31b80073b7b518705461e938bf3c5a0863d2ca447007edade223aa78c045ef99d0bfb37a12ca89df274aee36082bd2bb1a8d80ffe3b611b6ef9828b50743f46c99545350f014e2fd25ccf93318b091a01fb67e57e4646b0115837b3d00a2663d6a148a9d2bb477679cccb55a3203ff93a2dbf44360a28cc9722f066778e54162538bf683e408d9363446007ed7db897a766c044d25443a990fac9428066a6e4f04441a42f48bc8b80fb76d77810ab17e891638a0b908c7fb24fc114e2fd6b8dc6bc63d551601fb6325574f7e301110fa34f11bba6ffa9eea89d2b955bb6273f44622a03ffb632a9df8960a1fe5e06f5612640613ca613beeed1dea1c2a1f245008115b3bc088f6c243b59cc68cf50ea1ca76ee274ae8b68c81a7b29c8980ffe9c183d7b918286dcff824d446e1014e9204efbba267ec9d7781d12020458152785a83090c9d9d0665f776cac9c8c69ec34139eff240d1a2220411be6bc0103b61a1702882f76353555937e953f1e17c5ffc760cb744008359e7bec3502c442993f53f66662e0e26d73a816b480975f8b2ee8878108f94d854355d8a84a46d7a45cb902ff4d6284fc78a7f1261acc6490e020d627042f59d311082ce65b91618e7109a2d69ec3636a80fbbcaab21a04119774b9660361a0e222d1ac9deb027d332bd3f1e1796e2a5059c043008359ee7b84c30c4417d564d222434af7a63f927b0da01f5402a44968581046488794afed86826cdbcfd5295cf7a4c3364fc7826d38e533e9050a020d6bbdd5de2ab1103be573268225613e97cf4a05a91632790b954ea1204242fc90efd3362a054612f6702fa6a312e6f1424c327cb19b25233420085b1b1dc52506c64061fd0a0f76b730e25a7ea87c64c01f25c2304e83810dbef92e32f0d8e803682527472e49bc4b03f515e81a75b874318290602203ab2f65c55b20ff52281a34dca082e95702a1f197bea4d2039d020a0436f645183c2d639fc6eaa20155a4aa7129b15424c5d1d6a17d8d60410085ae8a3e3bd9ec63f4727a61dee70abca5104a87c64267fc0bf680881810dbfb1898c8958e7e010bfc6e05bf9a749d4b515e7357a5946385650202204bc4642ec7b20fae7cb21dc9c84d6e9311ea3882e52703ebe2e5202044a41af5da397649f39b70f91dc1b143d24f4d48a6ced251cfc38f340008a7faf2bffe24ca else 0x624b9450afd9ea3c937b6b1cdf1129c69ed885cabf809cef2f4cdb8151ac403bbf2efc4fe7ab6f1fa3a2557b5dbd682d1b57e013d2223534b39a3986e0d2f01c1798f36dda3a75190d168dc3d730fafa0280d68a29380447b0b74836e707e1c809ba104ebcecba457e864d595f0050ed9b91ad51c906124edc5551cc432f371b29dad6f3a02885a953cbd80a38122968adf522c1b6a0204c95df1946de893af3b562bb0aaea43d7a0143b4637b67c8a418246d6a6202ab34badb35a76b5b999798fd88f3af2028e07463a2a6748b02410f213c974910db5340ebcee2cd67bbb8f085e0050ec690cff360905ffe91717698e7791b67f99d464b21a76a689a46bb80a02f21f8523d91ebf6a0bfac9a90d7046cb163af3b6340a541ddb91760143b3b8638e012417dae04dc1349e9b18d8c6e751933344f6bf7053aea0280b6f49b1b1247af90ffe4cb0b2b0e75b0560ebced21e46c4a7c3a5d0050ed47bd58066905ed88512408bdcdbfb5e3e1dad660cf789c16bf2b980a388ca245fc0122bd1e1b702a93784916b79e3bc1e1fdb751af7a2972014a6f73b8d270a4979167471ffa7f0c4ed658276b59ef27409669adae2028e1d78f3fac048aefe18c9cc6a1f30a9ab788ef077dd180b2b9efc5c00529c662f23266925db2c96e45aa53fef354829e1476dede2f5ff9d4b780a6eaf242c4f6526bad2d028d7f0476a46a4293c8ff8a15bd4f45f156e01513d13056b4c25174802889e91522bc0d3e9679ee03a20e96fc5162da02a94b6971c3fb4aae6b58a78f0f141be5a69bcf23fecc29a6b46e805b00544eb8f95c312945c8d647a969d228c2b4ac91e7b7de8ce7c386b2cb580aa556c25cbf612ab888399f4f8a7566b690b43c8ffdc572ef60b6dd6a015138ab55f557a516feb7e07ce460b03cd17b079eded45ff4cb1ed2ad202a95ea423d00f4aadd8d3b3f505b9badda1be8f577b39adc19f38af5a00560a0e83fd016965b6872c789a3f875e3410f1ee270b6ccebab5496b380add15243836d52eb63e7fc91dc65a3c467d423e2bd515c9d4d89b9166015f1dd0b8bdea2616b5841f609c4d4e0ecf0c87d258e000555e1aa22ca02c53502ba23dd4cad46716a7f7dfbb5799ce1cf8af57d4394cd6ed6590057c7438015aae985a43bdeae1710084fb37549f49615067dae6ba70b180b14f29fb6098532b3f5358330183547c669cc3ef9ae6c27055cabf5620166205ea6f9c1a6966c60188edf3714b6cc9dc7d258e0b8c4142a0bac202c534ee846bcb4cacb433e3022692a8e198044fbe6b62a5156645dc58005988495a89e4a9a591f52b1426ee3491b2d999fb04925d3f0eb3128af80b4d4b10fdd81d36b1ac9405d8905273f656573fc770d985924fb0655e016d371ca960c9271623528ef6bdcda20aca2f2805c95e781afca9fb2ba02e1919bb9890d4eac22261eea9de840619326d025490a5d94ad268657005d16d2c3b00ea9e57fb51d3191b65654b23df207dfdcac38003372ead80bbf7b0a7d54f53eaf64b990985338391642e04162d051a0160759495a017b85dfd6f0b9a815da5b48434fac04c6c7c06839344b7e451334912b202fe3d93c7d94d50ab9047c55bb04e90b58e49d08c1ad773ed2fd8f9560060aff733514caa256d7b5964768587a9b1a24214b99475d26fefeeeab80c3314af7b845546ad1dc22f93a79c64b62f6b42306e18c8e69ca6a9560182bd60a68faba8959185e41b1f570c3cc5518852e5a26545de3dbdaaa030ccf30f7747e51aafea7ef3069d4fb79896bd0bf7ac8b8a839d45d55006284a9da7f414a455b48bd83ba48942fb1068a14b97748eb61d6232a980c332f4908fec546aad79351574c6b62361bf54230739aa2cff4c861520182b85296382fa89548c2c9e2ba3e7748c2e2e852e5a23cb975df1d2a2030ccf35a00bda51aa6d2a0430d1db0179848e90bf78b60b42db4b225400628692c69c824a45491a2772e00f6243306aea1b24aebbcbcf4b138a780c6e7c6cb3009d4aa891e93832392ca5c6088143cb46fbb68935919d4e01918688db5c1a299500165a677ec02fc8c074a8863dd974d6e3944029a032a8c708441f153a9dbe4bf10151607d97fb1d126243e060f28d01153006642cd0e52d28a8536f3d5881efae217afcf4a27f98a0ccfb7f3ef6a580ce68fbdb3571d52a64d662cfd10b64355f50d4565d0994e47c444594a01a0999f97f12a2a94b78c934e00a727cabe0608b98d669484f7f9842920348cb8793544855a94ad9b51ea6b414597ad4d15974631d0c025774520068262e29bce12aa524d3a3cdc5d916d42f33b22e6342ceba2888108a380d2343d98694ad56a40989c04d687fe005e1974632fd3ee4b6d607414601a83a0f7e08042b146f145b1d63c1f88ebb9768d33225edfcd1ca9528a0358191aa79d7c56a8b9f0e6162540654175f7918cbfca2629cba56e51006a0e0ec762704ac512b741646d28ff522e980a2e6370b79a70cfbfaa180d2317f075b8f956a1c61ff677842237a5ce254565e1d2bb28be58394201a089242566672a9426ab7356406ee1c4b92908b98da40be4c0ad242820348c7d71f961755a8292aa41da28eb365711ad18cbce668285c2ff350006a10d74f0e62cac))) else (if k < 34 then (if k < 32 then 0x74e0f5000240adc3e41712186d061f0d25b82678df807b2bcad48b860eee92c09022bb658b14829443141deb4431b4d4925be00f9247f95cb109e1d12c60da8c4055405048ce63535e205e3bea27eb7a01f7e5c57222d63cba001811706da49c8607e24c507833e6d99cb5576f003e48c1345d00e7873b54db0d5737067840d5618d4d61fa9dbbdc254dd807dfa6f16eebecf2e6d4def55d6c56d8f815d03211759119b33a48b1ba00fec835f85b2f1e9cc7e50617e7c4079d021e463535b527f1520dd337201f7e7bcb0c31a3cb96a5d102e30dbce1e03054c50799da2d3b1fe9a6e003e47c1a270402787289e468bddc9f8a3c039b98d4d5c486973824fadb807dfaaffa8d8e0f2e47e3cb6aec85e15a8025b3141ee4ba7551bd72db600f91972cf3ece1e1c7d17263ed53d84f2ffaf6635352c70ff3a9328b6a01f7edd24d59bb3cb8d4cf91fc5b3d8049fe27cc507c1c95035eb7256d003e45f9fd9597e78715eebc1cf3e28a2c3f9e1186d1e45465a1abd4cd9807b1aa37c93d88eee2287f32f55da132a7eee53141ecd56998fdc5d9b200f91a844c608a1e1c326538f99584631cfd40e61b47a87d99f0418ab6201ec69817a37953bb83f78b802376e9665f94acc1ca454d24fb2ea5b6c003cd316c96f9ca7670344f707729abad23f026986d1e44e13f4057e6d7807b1aa40f506fceedfd36c60ef287ba937db6e3141e36074e653e2a1ae00f921656f26ef9e1be7c7f7478516b2a4fad2063531181a886c35c635a01f81d28d61e803cb7aa45803f2c44dc21f46ccc507906f472173c7d6b003e48371394a86786f09f9122014e9b0b3e66b18d4c3a4d9c3a49e22d5807e07d3a1c3f98f2dd7ed71650af5ccc17c7fa32112843e20303281daa00ff000ff81a141e9b9d38f9cafb344cb4f863864f18c9925ab1c108b520203e5463bc7ed3db715305822b9c81f49ef8fccb81887ae2bd2b23b6a004139b60c7f6e07c6ddfe1e8e92cfaa273dcb099a3fddc8cb7d8eec4d38083ee58822e1c0fadb2ad51732dd6dd8b7b48532e065d3bef373cf69a60104e418904d751f1b52bd2aae4f8018d8f5f4e64f1a159387bf8afb34a0203d5e58ace283db680431e16d843af45eab28c844fcfa8f688e89669003fbbc1cc5ed427a6cb6194bbb8fcb0963d2f6193c67f6c7c3cf09bcd18080f5c0acb0204f6d8d75eb0a4d229c187a10d32e05f1df6b8156e59a20104e919491d569f1b0851b8f641422ed8f3862668fdb1dcc0e6f8f1b42020fce80d9ea6f3eb5eb72f721abd2eaa1e5d54cebde1018dec16048680042ba0daef69f47e6b8c8afcdcdb77b4c3c93c19a3f8487ecfe91ee6cf8083f27ea42e708fad684661e825aef72f78d9c33af76be7e13ee81f59e010ae95995c4c19f9abdf728fe04ecd824f117c682df855aa7bd9e9eb3a021bdc8f44eaf53fb556c49f1783133175e0f84d1fa0051b1873ee946700443d1674beb9a806a633eefc502d622cbbf819a72ffb92a004a1076cd8089feeed0f496902d431ec4c83a2dd23777a26354d7e0dc836642ffd9a011707f523f6ff209a73ada00ed941be30eea906b69f02efc1368860b3202342b0ef0e51941b4c23db7f0427e0d11dc1acd871bf59785b57e3766004749368d3169484693a48097f17e81413b5c71ada7df63d6197e160cb808d094bd28591506d1e03ed48c0369b12766af361c6a72c9eb65a71196011d2900487d66211a297e78838f375cf8ec3a66d07aedb30d5db3fdb2a02408134de301d42b42deaf2e4e7b4bce5d73d4dbad0e89b4fb0f8e1650048d6336bfa3c2866811b5025202278303ac0c1b41ec7cff5d835a86c980901fb3c45df0d0acf8f34a81cf80402a7533c361c716c2a5ad7c12192011d2398c94f8aa119df61dbc628aaa90ae9cc06d07aa2aafc93f6c7322024084df1fcc4e42b399bc9ce20390e3a9d2610dbacd99ad33e01aca640048d8c6b32157a8666e96fb6d0f7014c2ba2541ba94aaf707a5677a0c7809342ce52effb10ecd3ed5d205f9902e073fcb37b9f1fc7a8ee5d05d8e0129a9f74675fe2219955b1998d86cfaaee75dc6ea53108f0487f0e4b1a024d0645c3695143b305bae45d4faeacfdcd848dee7b827fc8a1c58263004a6b453f6269a8865c180c032fa69b4eb98999ba94ca78459788836c5809341414ca0a910ecaef1dc5bc9892f3c72c5537b9ec7465a71d747d8a0129ae564d0c1b22194b68d7ed7e1db37ee4eee704278d958dc4621fb120259b95f3cdff944b271de51c03ca4c7b5c8a6cdee7bb5f7c45c0fa862004a6b1bdcd926a886499dab119ca56411b8edf1c109d03e283031628c380966f4c5fc91f912c89ffb16c2aaf9b06718e037b9f13e362e7d44c9860129aa8406ac332219018a81ec5aa99178e280670426a6d818209a8f30a0259c4ed18c94744b1de2f49f736f0890dc3c98e221d49d53720ed3961004c076a43f41388a637294bdee7bef9ceb85249c77da2483b94c5b02c18099acc1617af6516c6519c48df779943a7056b388876c595756b05658201301c59e54c502298b7c31a0a22745064e011e71df63b4d75709f813020266b6f7019c6845b14aa7c607e8185c5dbeecce55ba9fcaa95c61be60004da72610889228c else (if k < 33 then 0x87c0a814ed3f3d2f9cb2be93f4d351b1e2a77772ff805dd52d9e73990c30ee949a57f14637eb960a02852027b2d3cf0ed8dfe00be1d42c4c1b318a1ca28b2876612c0672b7844fd34e80534dc2b733fa017753f676464730c36e5372040c46d03255b909e053c59b12799dfa7f002e4d347b91c68608690aeae8a408d842ca90413f4d2b3eee9816644fd805dd58ed6dcc40c30c896f6895144eaf894d2c27814fb40b5ab38341fa00b93470e1c97818217e31b946bd50c5cb2909c4e31fa2b81e64a5fc3f2016d77ba2b82b92fc2d66d844d30171d5e50dc09e0534eacf6b2f9297e002e4d7e2692c44608560f1a6978eb01ee49f49938c7f297fea7851d2fb805b5d8c41ad3c4bf0a2a21eebbdc518ef939b626b0b3c4b06790c4ddf600b43d84a82aaa17a1324df117d0000497269b24e31f529c4b782cbebea016d7adc51ea462fc23eb088d710391d4e4bfe09e050093b6229261b7d002e4f87f68f53a6084318f61f1e9356ab4958d138c7e8b2e67f4feb2f9805b5dee27a5770bf07cb82ecfbc3865329263d27813e42c970bf647df200b93f4e88e7ec9820e67e75881d69ea3f242c04e320077d03b2ae23be2016d73c2b5d3de2fc1a71aff65f5d4762a4720c9e04f17913fec457e7c002e50200d5213260830277364e142329848bd293f4bafc9b44481ef6f7805de45c31d368cc3056d78761738a8e07912c62851adad8a6193e121ee00be5224e5be1618a09ac143b4f780975f21bd25173c6f4b1bbb26213da0181b98dc2d3f531c10fa836d2c57a439e42430a146bbcc3c5cd84b57b002f94557c27d6e6281d39f9e8a0929a14c8218145cf0c8a7ba9be628f580606eff2435a08c7030fe546aaa5441a48ff50292212459c6d97dcf9ea00c36bdf317dac99204f11bbcacaffea891f4e4531484acc83c0aaa0bd2018bf4511b1ea732c0784f88ad417df0923d654a48850c324b19cf5c7a0030daa943fa4466480a4f9c37656286a84785b94c5208736eff69fa6f38062fd7d50886f4cb00b2ab7bae7f259238ebda292214d4ebb7863b85e600c36a3bd3a1ef9920036d12581686cdbf1cdf853147f8bb38ebc9643ca018bf79afdf9f732bfe10d46ab78ee7d5638878a48862c489d88be79790030d9f00295b0c647f7689dc97705c92fc6ea114c51da01a69ffba20f18062ff5cabf70a4cafe55f78679450d5358d86529f25c8394d806af71e200c8968988df8e999fb7dbbd79354c75771a710531477cc6ca88024ebc2018bfc9b63f70632bf49f2609a56bc56d633aa8a7c96cdd0414e3b4678003225d84f69240667e485e7315206d9b4c64e6952d3c4a81b46d5e68ef806598dcafd257ccefbf9bfefa028a81fa8c4f02ac29209588c03c915de00cdce9e6870fb1a1f6c58b2c637a29b131802854b4f27894a805887bba019662982413fd33beb2f41e10bb3c9c322ecd4ab0a42e9e2949e93077003373de5bbd034687d1a758b8f8cb934945b2c152d3e95be8995b7e2ed8065975bcf8f36ccef99e103c7806413a98b17b2ac28e18d9751401f1da00cdd134909b799a1f20e754f525340dd71593a56553b697f92b0f6ebb201a0e91fdc3b6c34be1c19ed9b577e378629f04ae4ab29f05657a988760034c616ae2b8ce6a7becd0fece203e3034517215fd5c26541eed060aeb806adf2a66e9b64d6f742e438b3072998a89e072b92aea4bb52692711d600d31709684f1a1a9ed586228fc67903891325056554f49f700e929cbaa01a0dbf46da4ab34bd8560d0d29c77684a2512cae4ab53fec382de8d750034c5fb0bfd0c86a7abf6eb8f6186a036447b715fd587d829db513aae9806ae199b82422cd6f4e83a4c0e341ff9f88a902c62b3fb2f57b37115d200d86eecbef76b1b1e8a338fd0e94dd23510b6259956b4a875e782373a201b63715397cee36bceec45d136111c44e20350b4caca7a12f788e1774003772d34a0f1026e799249ef4393bf55143dfb16cd561d5479184c56e780703ea981707bcdef28e18fb00caff4fe877192e02a52a3d266cb5c5ce00e32fcd2f570d9c1e3ef57331ee86d6310e4745cd5357298327647db9a01cbc91e862c0c38bc58503b46b345d4361b578bb4a3e6c6f807d0a773003a2671a5518de72786575fc8c2566b7ec3441179d3f87678ee700b0e58075a956bba1fb4e6f0349f31e0b7a4cd8863a62ed291a64e9be7a5b9ca00e8986227ccb09c9df3cbaaf20e7209650bd945e74f8a72a941219ab9201d6a915d918cb39bbc20a4bf9da20116e167acbe898e50c8a7a553072003b84c307499a8747738fbe37de99a63842a86980525128fd62c3d7ce380786902ef7d4dceaeddbce9d1d28ac75c8503030722ea649f416d5d1c600f3926a4d4c569d9da8b87a8a86572e03096a861b4171e5d9d5fbb838a01ecb01a45bf293bbb2beef45ae49bc2b6119dcc5079f1a6e4f7af6671003e478abfee44a78760cdcadda8f030ffc20cc986d06793dacd427e6e1807b2b8b4a167a0eeeb83b9ad50d56279583cbc3141e714c708ed7ffdc200f91ea68751fa9e1d5db7f1e07ccf193306fbe61b41cad02602dc1f38201ecac3e0818673bba95f425ad9aa7366e0cc04c1c8e186ecd00ec7b70003ce2e99694da876 else 0x9ae1c0f23d27dd97954e760f0db8e7737d4166651f8042179324718a093352996ee1199a3132a980f1e8446c333c5251a523e00865c20033b2912a691f5c4990ff7fc6f526663dda365871517459847a011112cb0978ed25ccfd741064159bc5b6a395c7d57b36ee540aa99b8f0022ae09c80a8164c99adfd8de0a0a609ad44bd0f768eadc976e2d93d1d80444419fcef4349732c22c872475878fda849b1f55eb376cbdd319ea3a008ab90d23f4f29326450c4a9a761b41cb4ff7a3dda3ce84bdf170cec7201110f3471d2d625cc63a695071560e3669eb7c7a1148f515ee66ccc8e00219576937082a4a987a6ea7f4a838ad1d3b010f0dc462c30e9c79a31b8042114c123345893305b26e6d9b4d1528a71231e8450967ca13d3bc236008656c30c09d912a5f82f2a1c885f6e8f4d88a3c3715f4994f5722546a010842c14b074b24cbc9f40993f4186bd299d9c7a113dee9185b92408d002195d7d3271e04a97471498f091b5d60531448f7689b7b954e4082f19804446d61a33114972df486aaa8f9f1bb4a5da91f55d647f35142d32232008ac495de8d689325ab5e756b76a8dddd4b1983f7d2a7cf27f139984620119fb4dbe0ae526cb3059d6296702323294fb8809d4a27658bd67358c0023cde95c779724e9613efbd45b4d353f527890fdf4b2dd01ca070c51780467e84078eba09b2b8e6089639f88c9da4a332027504e9cc8e49f9e2e008f38e41bc00913a55e9cc212774b708948aac4120124706be986f145a0122eac005e21527ca96dc93a7fff47e6e901e083e3012acbac2b82e8b0024ecb31673c725094e100652061ab9f451dcd10b0bb713eaba2eb0915804af84481673b8a32928a13dda0287f3ca36ba21ca28fc49a495ef562a009830cb6a756914a511e87e3bc6d08ddf463bc4465b50bf669662e1c520134e2bde0684329c9fd7ac9eaf9e080d68b4048a6e2bbce9963fe1f8a00272ca53dae2885493ae535aa48707cb15141111821b2142dc846d2d13804f7b5559f498cab26c364872509430e1a2345229b8b804a1ab9854226009cb242c3ec501524c544dc4eb00ddd5543cd046086a40513415a94c4a013dee9ebef0b12ac9643ae0bef367b60a8662c8a6e30465e40ea73c8900272c7c12c568654927bddc1337148d19d0a571182192437b40d185b11804f7c768de80b0ab245e8dc8f8494311fa0fd1229b8ca36124aa595222009cb19d451c9d952478ad6f0525bb66bd415e846085edc8f11412dbc42013df51b3abbc22ac8cb1400e8db57d2368185c8a6e3969cded95a218800272c288ff2f645491499b6c997b509c4d009c111976ec92604cd8b10f804d333182f11b4a721fa2243e8e47455a9fc59229b8d3529e24130ae1e009cb14a4093da95242c244bc3278fcf713eef846084ecaa0d2b5db7c3a013dfe5458d4e72ac832093194ff7d35767ca788a6e3722b1f27144f8700272c3d5054f3e54901795e5d166a604bcf6e11182131f05b2f1656d0d804f7fea3a3df78ab1f9639bf0f359a7b59e8e4236cbcf7e2e8eb74ee1a00a14fb3cc493715a3dfa9d4735e46a8533c81047aaa3eae52dc2134432014741284e5f3a2bc79919764c7d93887e77cac8db2f63096eb2c39986002853d77bbd3d6568ee5c454860292f224ed2691821604b4d0b265f30b804f7e3c76faabcab1d32c070aa5235bd39d56e236cb84e34ab3d1c3a1600a1526b891a2615a393403259cddc092f3a12047aa8478bc825d7f6c2a0147537833e97f2bc700526f1bd324c2b272ecc8db2e8404f6dfcf3d850028545900e1fd6568db44ed20b4ccc8b5ce36a11ea9fa66e52ad0045098051d5baa92fab0af1acffaf6c832ad1f69c1f6243dc22ee2dc3144ea1200a606e96f2cc9162346ebebacd564339937a32494c8697dbb660d834220150c6d172b5002cc667b21f6d920c89e66e0dc90f70d753c95616ee840029818db355928588c831c5b9741a37e74d9ac11eaa29a7d4b80aefd078051d3fc142291caf186dab4f12453fe869ae7c243dc2c5b4439f699e0e00a60690956a711622faa5388aa7f568f33533e494c7abe2c4441b0b41a0150cdd6f5fe7d2cc5cf2aa68814690d6e69304943add8157eafb8d783002ab1e8323feea5a8b521949d16c8f73f4cff192bb97cc53fafe3eaf05805694b2f8e2a3cb7160bc8de2a1ddfd9f99b0725dfa43cb8c1e8875e0a00af8d4dab1bd59722ae6c7e26f9a7da2532c504c902f5d4fe65a2044120163e3d8dd41a22ec536c18cefa531b9da645289ac22552e3799d44782002d15e7a3c69ea5e8a215b6f768b06ad84c63513240da468f0ce5d79038058f7e165bc56cbb13aa69f225ac274859878c26b088bab65932862a0600b457fb3622f197a262443ad114d825a73055c4e31e9f0a06f50a6fc0a016d81da85336b2fc49e7709030a3ab0ae5f73c9ac22553f9ec5a17281002d15e78ed16ae5e88f0d9bdc71cbcca8cbc789324127a16310f03a7018058f4f56bfe660bb11498faf33f0ce2549741526b0881df5916529c60200b4585b2e9b2e97a2162dca2f29d79c8d2de704e31d5582dae0b810c02016d8e5453f9a42fc40656e4d14e506f565a96c9e05264959e60343480002e4e0cd82165860)) else (if k < 36 then (if k < 35 then 0xae3b38e10c341d7b4deb060c2eb517b210bac3793f80337da179f7ff4775bdae1654c2d324e5bd10f18c6a87d49cd53f80a7e0068f1c8b622638f2b67eadda4dd9494677982030bad7511bc028b45cfa00cdf5137534fa1dd6a8f39b17e51af646f1c48631a9ffdc94cfb4f09f001a3c81a49143c3cad0425e992c448a99de10a0c2eb691389995ff9b3d80337ce7e568c2077596ccf23a76695820bbd1717f433bfdf0d90d7d67a006500de8a0d428eab1a2b0c02ad2ea16f770322f15f7b08fe2590e3cf200c60e648baf7c1cd60d796416391cfa6eecc6c5fd0cb0ba6be245a69e00194056e1030303aabcd404ede7cd5eb6dd70f0bc57fa7c80bdd6f673b803182bd795d0547356ff219fde6a9f056ba92017f43145ba589a5a367600650218b609678eaacc78d37738edd4757484230bac47aec3d05736cea00cdfe69d21e861dd5721b65343f6b2e02e7c905fd0c714253bd82ee9d0019407659a62243aaa968c448efe3f0935cd130c2eb09f54562efe173980337fd9db9ccdc775491cb76d09d896dab952818c68eb9eea1376c6a720068fe8c61f6e68f2a7ed10c3b88c2fe0572090325f736bbca86024bce200d5fd48c62de91ed4d6d353d2338b36e6e2da866638ac4d73d1c7839c001b3fef3f22b803ea9600b1fb3958ca77dc3470d010555f06a9423dd37803780ab21576287f5224e53573705a1a7b81af1998e432b1495c47866e006cfefb8053018faa3136c5bf58c5f6156f9a4340414568422065104da00de032dc3aaee1fd43ba34bddde9cd6aaddfcc666396d3ba83df7fb9b001b3f8e505344c3ea829b51e18932b8f8db98a0d01045439698d9ab1358037812cd9dba247f4fb84d56711c9a927b6e361a6b2a189572a69f166a0071073d8b85ed9029e3a7518a9f8691796d2ac35a892039e2fb8ceacd200e61ad0abcd1820d3a08bf73c47c5776ad91e069acb07d0e0de222e9a001c418db491ed440a6f3949e39ff58c3bdafce0d6a23ff0ab456f26533803986f60b436a8834d4c28b43fb30fc46b5abf1a6b2da555b8a940f26600710570b3c6dc902996254694fbd4e9936abc43404279d7a4ce5dfd4ca00ddf9664a8d1b1fd3058d79002f89bb86d441069acac66662ebd38599001c41af22e278440a5bda1cec225883715a6130d6a20f0f5a2c89a4f31803988844177388834ae05b8dc58fade6bb47471a6b2da748f99c5fae620071056eb69b8b102948aeb138435cdacf684d4340433df2afe9cd114c200ddf323e5b9ab1fd26aa56aa0afa039fecf63066641f044c2c62e7598001b3b3af87b1243ea487dcf28b00fe659d9c570d010c74906bab03c92f80377d0c3e2e0787f4874e4485e659045db33d01999094b40531eb3265e006cec21921be30fa8fb4360864d5f865765de634042ba5fbddbffcecba00ddf75de208481fd1cfd5fbf827c31d26ca85069ac833b13fbe0d2397001c43021d8bc5240a3524d86e730dbc8f5929c0d010bafc6e94364672d80377d711641ee07f4609ecaa56e94e1adb205b1a6b1d2f1e4dbd6d1a5a00710de8ac1e381028ade84daec70d3743636f8340430d26708d043acb200ddf4b0b090aa1fd1352691121715f8dec5a7869ac72a8c6622378296001c438b6c4503840a21cfc2be8cd0c759d88df0d6a0fae00f31a71572b80399169423aabc83439f5a952f1e55395b0cde1b3d21035d224215ba560075380203967d10a860996db0334c99d96100035a846057e48539004aa00e641d5e1638d20d09a901d2388b2c0f2c0c8c6cf47fdeba7cb205295001d4e237d955f042a0e7deee2bf16d6fcd7f220dd30d6a376622687329803ba8a4dec3ae487413547dd7ce4684a7af9671c0f128ad828fdbcb65200796bacd09ab39128135b05e13cc91d2b5e912374c38d11198b362b4a200eea0ea39a74721d0001b2de51846d93ebbeb0703c45f4632b0563e94001e5b0ebb9e44c449fb303ca585e67c55575660dd30efed6a24917a927803ba7cfb1ac29c873ecba8c8e123e9824ae5ee1c0f0fe753c7e7f7f64e00796d1151776c9127c62a4ea2d46080b35c22038efff65f20a7b3b5c9a00f7174443eca622cf65c09f9094c40e7ab70c4703c45fa455091deb93001e5b0e57f7962449e7e5c73768571e3956baa8e3bff0d8ca1a5ed7125803dc63d5fdc4e08b3c627390ab3ecddf9ad2761c0f128ed6332a2dea4a00796ba896a7451127790693c4cc058af759b3038eff904540fddacdc9200f71aa8fc6a3322cecb7f047b2beed49ab22e47383936fac449d79492001f6bf6b4a4578469d49e93f2f20a2f03561ee8e3c00202a6c36e75f23803dc5aa15919a48b39f9ad34702606053abeff1ce0e3c982fc5a0c1646007db06de40dac91a72bf141f812a6b7195743e3a938d92c2fb54cb8c8a00ffaba2869a2223ce315c6a6725f91cb2ad504738399e49784e784c91001f6bbf1ed0bec469c15b42d32b294477558310ea4e181d32582905d21803febecdaa47188f379165871609c9890aab841db29def2cbef928be42008201972920439226deece0faed339e0754d4c3a93883154f3a39eec8200ffae87a8829b23cd975c4d0fc70f79f6a872076ca6f110ca91760690002080b0f7c6b3848 else 0xc1c942266bb18fb6e68ac3873cb589cbcecf0fa95f801d63e60959bc44782f5507ee98f62364d10880ee3123dc5afa9b442be003c8d683587be09304b04791fd3d8b031a17141e996f43e611da50fd7a007ca79b44065212e06ebf19c9bf551f7741a2c3b8c4e4b2a0dd2d1faf000f23343239e4a24c08eed2d94c435874680c607a65b263e3ee5abb15d801f2a32b9d88b04b8080bbdebad058647cfc8c0fb658224ac8ec48faba00401c5f8d44a189affc7502b77f37a51d9ef1c1e9971f2b0ec528e0572007ca6682f3a0112dfd1a585808784505f3ca403ed95ebfe628c21faae00100724a66e95e26bf54c683d00efc4eb676c9880ffa152253a97bfb5b8020f37882c2ca04f7e0c8b2452a2a95fdce89610898ed9caa3430e62b60043b21cfad0e60a2fadf19af8828578619c73021e6514741c7fd79456a008afb5ff416da14df34a4fbb5b077591f37a6c457304523b56ba6d3ad0011d27777bfcaa2abe1ad2e95085f26c3e6cce88e32b6927702482ad5980248ba164bbd5c577b98bd1f842be017ccd4a0115cc26ed50b2ba21ab200474941be5f118aaf5f7ac7504ce4f9f799f44238cacbd9032ebf6556200922eedd7aaa115de97bcbc94d763feff32a9048bfa59e19e3e0dc9ac0012b9852056c8e2cbce10e2abb1546553e62d2894cbca2b8316aa94b5780265b107bd868c5b792549591b19bf36acc0a51303083b39c424f69eae004e8696ab84c40baf11102866fde014699775026d928eeca57e1c4fd5a00a0b0926dfd5317ddfaefa8d6b830cd132daac4f587d583c3272151ab00148aa6b42785e30bba77eeaf4fcc9460e58d68a1fd4e00ef1c27b2f558029fe90c38e2906376b24280fc898633bcacaf14a932cc0bdca45382aa0055d047dce7a88caec2b194ce424f392794f5e287f563d6d438a0b9d5200a7f902f4ddf318dd5e37120ad7c4952728ac052a4c5b3ebaeeca81aa0015743a15d974032ba6e1a8942c54bbc4e4ed90a1fd6b46f6cc01ff9538029fdba873013c63743f8fb26de82d969c98b513d629da2653c9945ea6005225cbf135490c2e745dfa88856a70659276e287f5810c6c038c08d4a00a7f82da9f46d18dcc194e8c7115c387323ae44f58ab159b261e136a900148957f66027430b934dca463349eda9644dd89b654fc0f5aaf434f51802827395fc43b05f71cd24742bb84154fc84bd13d62963f7feb9e5b6a2005226027fc0a50c2e26131b00ed8046af8ff80287f4d03675dcbe93d4200a7fd449e948418dc2503c5278d74d8431eb0c4f58a7689b10f831ba800148972fc267d230b7fbcafcb37c30c4c63ae28a1fd12bd3985b64ad4f802a0047c866b5c636f5b2094251b7c443c70c813d62ac7a41c6144f29e0052255dc7f02e8c2dd7d653ac7e7232f58d79426d96a26826a94cd753a00a0929e2837e217db88928ef2073cfc6b19b304f58a5896b20385d1a700148980ffc951230b6c2f2ca0291e699d630e78a1fce617f11ba06e74d802a0193fd18ee8636ce982c981f25494fc5cd014a90fac518cee7c8a9a0055e08390aa660cad89a47744a85d02d38afa6287f3b638f87ee53bd3200a8057138dd7818daec3291491e0b517714b544f58b47753d0b10a6a6001489118e7f82e30b58a3b363b4673062626ec0a1fce2559860d2c034b802a01b04012744636a782a11f297ec7ebc48da14a9099806a6750276960055e35b5833168cad3b7e4c9187375287887b82a24e37425b63b88452a00af8b880902b419da4ff182669e11ab1f0fb7855ef5c1e07a25c147a500166a60a1efb9834b451cdc941e689e7ce1cf00af29dedfd184001b149802dc6bd19a1cd46b680774e3cee9022a3c34e2164e9fbe5a06a0b3c692005d71e457e5918daced6a7c6b4fa9dcd785fc82d70046a537d5397652200beadf52fc1aa1bd9b3ce9e42ce624f930ab98593a868f8d4270ba0a400175c3f87e091436b3199916e100ff568e12f48b5bfef6b41dcd8ceb47802fac81dc895c46f65973556b2f7b59c1c20eb164ea480f1dbeca2828e005d6fa04566e50dac9f67c79ab4e1effd837dc2d6ff8fc379a64e12d1a00beb366c4fb771bd917d3388e7265e22b05bc45c854c2dd586b2d5ba30018511da9d1eba38b1e1afaecd1141b5a608f98bc55451a7f44701e945803197d7d124de4736327779baec5a1615c0cf617f3fcca7d5ce2cd568a00651b9998a67b8eac5172b3d16c8de4fb80ff230ba9f00f1a497457d1200ce106a1426bd1dd87bed6388458e367700bf0631a86ed180bd5f51a2001a3d42f03fb003cb0a9ef9067611f8cddfefd8c97f8c6a69a881a334380357185d4eb60c7b60b81a1aef68c42d6bf8fb18c6a61522c195463e860068f2f1426f010f2c038ae0a9108a1bc57e7fa325fe2227e2f9cc2350a00d5c68f8f07e81ed7e028de77d1a9b1eafbc00631aa7dec8ad1ea19a1001a3c4391a23963caf7278f066ecc59c15f5018c97f84a5491d569a741803571c234903047b5e494a07028de5a8abe50518c6ac6783b3a53c5a820068efde4098da8f2bb5b4841f7cd9774b7c00e30bad16e9ed9851b650200cdf7f63b1c711dd7448200582f87637af6c24631aa7d7a350297f6a0001a3c44013cde03c) else (if k < 37 then 0xd587066ac83b778e072a8801091ff3a935b6a6997f800402e8f0058400baa6f74df059505a9ae5012027c401ba7c103f0d6fe0009a5a73c6a4f81b53a1c39171cfbbdc9c962605cc7e2fdb12d44d7dfa00168bf6cadb3403ea4c954d43f0dc881b918540d40f1ce29be85850bf000339be45f1b7008d449e5f1db7b3865ff208b01dd1c7f499ffefeb77d80074425e14e7fc13a7f54433c6182abcce3c1803503cdbe46b50468efa000ce6ce8e8ab40234ead932a26e570d47c6e3607746b748763924475f2001d13428b4c5804e9ae1426523bdf6cd78c86c1090b8bfa3bed05c1be00040b27b51bf440ad30cee439c0f335437168e824712b58fe08b10677b8008e80e8f758cc17a57b6d6063a942f9fe281f04f81b6b877b7b5376f60013741c744b5f03349ba064c9e4fd4261c46420ac420617e71dba87dea002a313a481a5106e90fa849369b37e74f8789013e075e6bdb43c0edbd0004dcd10b0f8160cd1d024834477e008ff0c9302b106dbfb34b996c979800a8cd0ea0d3941ba301f28eaae2c38abe142705cbfd8ca089ce9672f20016c02b0e038583b44c73ec86d055e545c1e500ac41d16a1a95a9675e2002a32952a079606e87153782e1c58782b828a813e07fcefaccf7171bc0004dc8f9bbd1ee0cd0937fd5d50db14f77029602b106dbda72eceea177800a8cd1051cb881ba088b81588b03fd56e002e04f8219b79edf4f7ceee0013718f17e0bd8333fd4fb8afdbe39aa7bf6600ac414cc5dfeb3fdcdda002a3604daf58906e7d31147bf9f6737437d8c8172fcb1a06d3590ffbb0005b1287e2baf40ecf5707e60ad996079ef89982b1059d8a728eeebb75800a8d54f3587981b9e0fe1226ff7e74efdec3405cbf11c30f10b5496ea0016c55374ea9483b3ae36ef31e1ff1cc5bce6e0ac418f68c33e70e9dd2002a3448d0ac0806e734e58ab1c401401f788e8172fbc16aadc331f0ba0005b18cab0bedc0ece1abf73bd9806c1c6ee9d82b1077f1290f95ab973800a8c8babde0e41b9b97695161204081bdd83c05cbee9a5e43023cf6e60016c65fa52f9803b35f2b83fc777c81b9ba67c0c6b983ae0726b41fdca0030e912baa6d007e696d42729a9f073d373900172fbc17b95c43792b90005b18c9cdb6cc0eccdea43b38f08d59f6e4a1031ae5a31712eb761771800c3a71eead44c1f991f41ff052ababf4dc442069fa71abbf08b306ae2001a23c295929b043310287e852c552be3b7e880e1301a84aff579f05c20037a708c90fd708e5f8d1e6498b2606e36e9181dcd688663a9319dcb8000760dceecb1d012cba2a9d804e620dd66daa403ee98a9494fbf23576f800f9a23a4497882796a76177d7d943c35db04a0847081751b95a0b96de0020e5489779f48532c12ef6dd2d3ecdddb56981161b97c7fe4934f7dba00452e5e7e99df0ae55ae4c31f7d3d1ed76993c246ac07e35b299aeab700091267fde901016ca66d80a4d21feefded0a804c2418a1c7b002cd16d8012fe1f64827782f942fd23562b9ee0d9d9c50091ab165b876603206da0024491571c18305b2723f9b0792df10efb2ea2130901e7693873b53db2004bfa4cd995940be4bd0b26069e9a66136494c27b93ce9bf01e775db60009ec70b68d87818c92b3195ef680caf5ec6aa052c0de618a41519756b8014b38ce03838c3391b89ee07a26e3763d88560ac1e715bd0f93f416d6002b1cfce9eea206b2235bc0272fc5e5ebb06ae165763087fadba99bdaa0059a67b8f40e50de41f48ff1cf61c15e35f9682b07a3316f41458f5b5000ac71042411121ac7efb6b302eb0c817ebcae052c107806d94fadcf698014b2730ebed1c338f41bbf67cd66417bd745d0ac1e782a28fa8dd7ed2002b1cce983f9386b1d4822d0204b5b6ddadebc165758b9e0b1e57985a20059aae8c03cab0de3819b011a933a68375a9842e55bfb231b100253b4000ba3aa2337f621cc6b467a08e1c27d8eeb2b205ff98aa094741660b67801824656cb08003b8ccb3e9951ce0f001d60660c68efb4b7c62f3f92ce0032043c36a22987b185b62d19460c0ca7ab6d217fe6463c6834ecb8d9a006090d580c1d00ee2e40a5b23e2e07c03559b02e55d7f087ed4e559b3000ba302359b7d01cc57951966776b9998ea8b785ff98e1625ff9c5d5658018244d7dec8883b8a552c95d8d8fdaeed4c710c68e99f34e22d33c2ca003206e11172ad87b136f76752005c4a67a8ee619a540597369a0a3759200678b726aadd40fe246935756405ea847509d434f1576ae8491a153b2000d613cbb4ff8220c43e709fba120bf5de9ebb86d3058c72f35dbcd963801ba22ebf9412c4387df7de107e6b4717d38790d3c580a983a46680ec6003583fe0ad5e20830e8438862753bf603a66f61b4c15518fcd2fbee58a006e891d32d7ab10e1a930da96488069eb4b9f0383eec56a496aea27b1000e4185533fba422c303b7eb887371fefe94bf873cb51896e8c7ad0961801d6418191929c47856a316b00ec978bad24820ee31402e46d3ebdaec2003c8c9fb40dbd0930999e986f2e59a9ffa3f081cf2d5449fe35ff75d8200758ffc661abc11e10beee96644c68fe346a183b8c4c81ea9ae41b5b0000f2340f4e150a24 else 0x1b45b93a0ee5eb5364e9ff00000000000000000030e000000000000000036779600c3fc49ac4bd35e400d4263acc786c78161a000330730333a400ecc773e70574b58c6ba57d4035095ba6d74c13cfc30000cc311c9694a02d93f79fe320c70879f487b809f1b469d3464ef7385800264e4e3690d407b1e01ec20ec8ec03be8bf901a846128259e368d30a00066372bd282481362829caad9c143ed3d0df6027c6f814e856964ee120009929d6ecc6701ec28a047594c706b4ba07f80350a8efcae781b41c20000cbb61f9045802d801dc5abcb61149373e8080350ef5a295ae39a1838000c9f35d166f803af64f51f1ca0306d1e780300d429078efb7543a30600032f5453a50b00b5d8c66488431c32bbce60c00d43ca44b790ab57e0a0003277ac4e85700eb89dd7f39aa018b439b82003509f4abcd761effc10000cbf4232e16c02d6c45e0702404518d73485809f18428d2e69e0ef818002661b58b270407acea03bb9d41e70a6e640d01a838d066c998d2bb02000668c65fcef70135896b0a5d00057d37cbe1c04247bc28d6e47c3ee0200100d4714ab0e02eaeb2ba20934beb5179684009f10a2aa87e31b96c00002692aa292f4c06)))) else (if k < 44 then (if k < 41 then (if k < 39 then 0xc9c3c5d8fe26a485887e53fbdde2f9b94a695ee1f84925cfc8ae22167e18c2c2cb38a09786010b4e7fdb8411e38f78b38c3e0939a343beb0d2500309a43a4a4b64beec20dab00768d0d9f7be2b8587a129d500da5c6cba085f5eac6a32ebd58f04096e026bf9adcf0c671840f0258f9256070833420bb1451cd5b9e5f0d87ef1407d506d2f590035c61d84bcca23726f82e8616edaaed8e81497250f968815a32e4188bbd4c603a098f9d92d0e6995102cf1efe259e6002a81e9db037373b3c718d7d14872134bc875dc46aca2858122157741a8ea943c1d20864bfdda8927d2160e026f225e2b2b6c1460ac817b7f0490dd38875fd413c5033cdef6ec7121b84e9a7788e8e59a8e151c04562227786350e77f82d80564be16a2a4143609ea55f5405f71d2029503dd08b84103ca1c607066eb1edcf9a35f4b06a140384352975e0a4850d2610639a03ab5c37a260e5a535d2102d66e30d02866ea73affead4a09e0c59f9f175388686d07c1fad927477615e3d8198519360c4a6677696134e97018b61b53550d5968454c994ae3c848388320a4b43eb8d9e8c53025b7a9828aca866ca1a23b0967a8b6e4b17a90806214c8d3ad746f97a6849a57a9b5ae1d1e1833292144b3063028434f2d0c029f8224049f29b4e08fbc29d18fc8337686414c2b8ce554e3702820c17854c5383b88df9a9e1185c68241d8e463d0c3ae85d0668f4b1329cbd82e0ab372121e0234540222a00a2dc50c7d2e17e690c5de4a46538cc5ed85a159fd4599d3674a884293a26cd089e67f82eaea1a3549d9ceebf41b30b02bb67dc33e239352081a865f743b581cd05b20c375d1d21ca185d2aa158585e2535f0db0ea60fc58c55a75b8de1b0b1c78749ddf53c26f0804c2a0b2a981922c5e3d501eacd2ec2c8c8f9c415a9b0f5001c7a612bc945852169443a9474550aa83b9d98fdfbcc827002a34e20186fa0aded116ec0a02da7a8d7e532fb56073c828e808e7766b0523dc4320733bec6f689e61385c57d8040129c6ae0e0ac52da7d41c3d00a02188c1f89a067d3dfc60260bac50aeb9f5d35601b3990ec302252b981378f123fa3fd3a162df1d84a179c671f812846ac834be712019937941025db625f5dd03504d180220902fc76e244455915a066149f4f22b11c3f0498a44ed89c7879a087b8c11860ae9d564da80eb60c55f8e68d40bdced08ebb8a389486979686a9d4220c3ac4f2a712ced7017d39c7be9ce3e1c4114c3152bf2cee094153cf84218c17a787042b0ae82df85c6d8818cae40218162bcd059b1e7d87e12080321f2e4df0b1535e0589576b4f97fde07040d6c5a83ad7557905fd620f8657ce25d0c000ebe0aa8bd8f91b1f58b907d538bad4c3720eea9cc941e0cdb3e367f123ed80147df04cb4e86b8760f1f318142f9042b66c06103a1a0eb0cc169b04b0827562fa0bba0862d01d27e319b34397b6d5d56807034d1ac3f16528f6204b6267e50ebcb0c5038234661bb7ffa5e4b3b600d86b0ff0e1de5062c60904be41a4e34bc6606bec8d1fb4e56696c54fcc1a0d94a38056b1e9d90113b2c2ee76909a140cf231af7b24d4aff26a378321b91234cf32bd7b2820dc3307dd8d4734418ce2375f56cadcc3f15c606037fa35bb37bd556603e85ce212077ed4402f704719e2546f5196d2580b871aa0e4b452b2ece076d323a9528a1b4105aa78e8f00c1f4f9e0e5c4160e7666f098fef95a00e145e32aedc77f5c0acdf1dd43781ee0b2d30082a1d736003e3aae4b481a9dbf40dd1397434148de3d149727c6b42199f0503bf8630961ca4d6a03229dd77759d9bc3026fec7d006847b3738a04a0987a26f59fc1ebfad605e3e192e038ad206049c58ffabdc6acaa4f1a88120f8f8326440c83db00b05a59709d17604408b1520aab75e6c36cfcc30221fb7148dde391bb68148e9e93212344cfc1054242be02be5f81fa76804040c462976437676e026295a409e0e278681e8c4884bcfebbcfaef92e07884530f1f6fd826de046709316b9ba942d038e091635cb9d4460121d00e10e5a87c880226dc008166600a7c367c9e06951237958f999a3357a781a229e0b014b48a0b880ec642e3ee87cf5240c1c64855bd1555fa9c151030471fbf1a3452e97201ac3496ff8d26ec28161d493709af639ed6642205892243cfced072ae60300c995c045cb7870282192c6557b898fe9a3b40a12cda266d88a675d005548b9e6842c54ee04811263ca147be6c4036d81226c126f4b91dfeba8095651bb3708b254c07fca4dd75ccaadac278da0205014f525e8960b760100c58f788834d9d80dedc9e699deaa9a4b6f9c038a586659ae546e6ee01afa7d176390c3f7017c4942406c766878a7fb806157503e2e2065f5e002bec2147ab215f320275d28f4e55fceb94e29380a2c9c0b29cad4ccbc804477cffaf6147dc403eda5340b564b967c660c0105d402673d62a9d7a0063dbb32b3a01268805e04a9288c3232810e2ce018c47163461ea9bef60081ce242fb53c869007cb9578e60d829cef7a24021a2cf55214d875df0007b3468be43c2d02007ad2b989a8052bdc509580237f4f5754a244dbe800000000000000000000025878380fcf11dc8470007aceaf005dd0c77e else (if k < 40 then 0x1c38869af558236ea91a5e375bc395298cafda123f8363ee78c0adb022637eeea095b501a134230226f1a6a2c298e872c247e06d17b1ca2a4c9c506ed9b449772f223504570edefa90b808338b5fa8fa0db649cba747508a8dbabc458f2f99340489ba5bf80735959b4b41ff1f01b9399008ea705161b348dcb30c3143bf11126382176367fec2c31c83d837759c729a5b4a2e35e7639997d1289eb21daf70a5b4a2e4e2b49f647a06f89301a32037c606acbce9077cca46e643224e210dbdbdcf50cfd98f20e052f17635da18c8d3924cee2828cf66c851d5c296fad03d998ad161e01be1e6adde0c1f181a31be2b32149b22e107edb8842f5205bddf2f683b83815f406efae0a3233e2845d8d2980f5120b3e716af6d8f3d8c7f88476070d174238930ec6866c380e9ab90c38d640d44e210d75026c6c7f3b0ea0e05393df4380b8c8cb841c28c6883dc2480821c5abd0e5bc28535371d01c34788ec92a931a1930413f0f48cb6c30feb5b8e6b7c99335a7a03839838be14c8c3cda23631e0089a0c90756151f8d1716af6e36f4deaaf9872070d170acc9e0cc6862bf9e797ecf0c3c43e86ae39abee2ea6a858bd0e20e2fdbf0d87e688d8c37eda15cf85714e87be65c8beff57eacfa5f831c01c8b6c6bfa3a5d1c183000abbeb2ca5c00f57eb94903ac1577fbd53c3783970685e355a3a3a2fe0629d21b4e10291e662722fc572e166ae8a086e0722cb5a657e2a4705ec19e50dde52ef403c38ce524090d8168ba6360da0e5c29f97d1e5f8e8bb85495bf446b0fc4774adcbd0f7c73f26d117b1b01ce5ba8b517ded1e1730f0719ce6294af0ec48b9ab3a42b99c137ada3583a2682def90ee23e2de2ee9677b582c481d3f573b88b4f565af72f906a07508df37d89e04805ac83f52f4aaa23a639eb4e835328290a03fbdc8d20eb8cb39c9063f908b39661a852a03dbc872afdd1f2551f5162323fa1a01da1cb2d3d1f9d2216338e9e34cb469cf8e3123a6f4724f8dd04b15a3383ba448a3304eea462be8c67aef418b9531c18775407e3102ec66116c660780bb00c5b173c9056d5105fef4514204379d8eb44cff4e6e2857060ca0f19ff4147e978928abb158b95956e0bfc6e149d8113ac639864dd6e1901e6536bf513df12615371e6dea07cc6da8d9dbbb33179e70c81bc8303183d2d764baab45e4e29f048d7fb9c108f61af1b7604580538d6394a5062079930b0ab1d5ac9852e50e3665039711a35500eccc45563b73cda2e8c20f4bac91d970c1938a3d41462916f75d3469795db1f7589cf81fa6fd1801ecaba94ff3fd928143bc7f9cea4a47470d0a5bb94ca7134212002362f83dfc8acec9d9665227fa5bbf352b3edff19caf778b3c2634e6decc2c5e07cca8c5c046874a84efa9e03282ad57343302aee533d8034089b1f08ba0f7ee1cf3edf779489c01ddee28eb1998c64de5de2cbb613c604ba791701f335418af55b12a1341e42a5019f75ec0c76fbbf65a6c5e1b728cc62d83ed2d8cb33c61e56260741f3b7a472d0c18a43784e30a7a8f7e05a405a07e803cf3c6d744b04b15adf74f470631430b52f15f4b38bf2a711b88b20feb87feba2bcd968943a8d8ef66b96f246043de44432e432d1f0a91160200ed065fd1b9d2e12495b0aecd23b0b78be393cb931219c279a2c9a2b8408f0fae9f45165e2416f38a7b2443aec177d579d3ad1cc28c5d38c856082035e9bd12d64c047367eb2fd6be48182e674f2e4cbb3a1a7595468aa1023aa2b51b5589788c7f4ec04eac4b6705ba7de74e6beb78ce0325d1502081deaf97a3dd301152517e90bd345e70b502bd1a60af26ae63cb14298417a84a68576d66222299f135de8336951656979d3a62d29db1e0e305208204de2549c8fcc0435dcdd2984c802f22c19ef4695cdcc1d16e5038a2105f309d1ec54098884d1b17bff12831cc570d5ea569d1e9a78ed06c14020fc7844ca74cd32105d10552216dc85f8abcdbd7b4a35c41088bafe27842768c32bc49a66620400455c6d6a0fca153017b5775b75a13f3bf4c4e085eb3be2ed585cd03f8c2fdee829a0d7e29d06f770960f42c30851089a10dd8ba50b6e879a87d31f2bfe68b7eee452821f0643038ca6c7266713021fca8e5f17805360f69a27f10a72059a8a2c6be3cda18ada6b05056258447faef57b472e6e1e5a3fff370f06b44141137c1918baee2075edd44a087ef4ac99e362cd83bc344a490acc2bf027930f8f334b9b8d7771008921120ca261c7a9d9b875a4587d1fdd1a9c04e06df3685e813c8279ecb1202287a24100b909380e785f66e11d753dc099d0be9d43d5b19668e584238459d327d4b0b3e721c788b1f4ddf30cb912f267d9aeecdb2e0dc7c044608c58bbf17f93ece83800d2c0a544a788c25558fbf6a2e8489a6005988a11af0a92d487589d86e228a04da1270018498b9f96e758a77c6e8e3611023a7983bea3def3c0d88899222d26fe65090da3f5dedb8466362c56221847e4382e7aaffa7a1a9a69a7cab69adac11d397f1be0065e1f730c3c4209103b48ed5a9dcf8344898f2b4b21835c2317efef7831159a7e602608212493ea78500be9f866b9611d46e6921d445111fc6fa915e03bf3a4e10024401b28199d173e else 0x2ceac71888ddd32ff1b03c2f8fd4a0bea4ffbb9c5f82c9a3a28a86f69d6594d34f84fd33864d35bbc5f8419c66061373c00be0599cd4f2c6589bb0b189debb5c373081e6ae02bfd10ac776d87715f17a0b40b6bba39c8776960f310436944068e8d49198133a9b68beff5e132f0169bd0f03e3410ee2bda52fd9b5bef19a1a6c53058a614df3fb14d345d82d6c947c1f8aa1de572c8e8545628522d348cf6115ac3ded71d52484ba05b433a0f801483c0ad4915fddd9876fca68826c2f40eac6b6907a751720b75b9f43cb8b778958725343667dd31c8cfd5d87797c61b673471de2e017062f8fb66026f22aca5cba6cf5b713b99d4db1215813101377dab45b82e423059142451e6550cf25414eabd2de335e061de64273c49a743f0b605c1835cf2747c3c8a90a717ccc1602ea266248c4855986b53d64f0516a0b90978d02be797994ff66985e1d585a28cb1a58a9bba452284db0512d0173c7f10a2002ef429bb04d92eb786b67193d731859679e0fff4031a5982eafccd5da1465ea52ee8d9e04d05cf4b322f3636f662f8ac4b06a40b205dcdc498ee1823d8a4ce30dbad732e97e63c70c7a73b6491cefc34e1620bc783e0705d737b9477f3355c68e811a4c65f190df2b3c5328608732c017aae670b29214f828ac47993cba3a0ae98a6031e9d097d2109871445782f1ddecba81ab9ee50d1588ecb744ea70310046437c90f423e568440ae05eabcab8da23a3e0a0945fe5cd56de4e861692c937dad9dc1b5554615a0be38748f136bb7c93f0c71e771922f82cc1a35940032078cf1ff0762b017e34faff5bdfafa279e19cd825878cae980e8b2b2107825e3414d4a5582fffb8db8ae7ddf64eb551e0f47613ac12fd1565c833958272565b08aa06071d7b686d043f09c5cfcf417b5372365f0aecc58854bde6ca14f59520c1c9489f557d27e9369ec906248e293e0bce6d9720d5846fadc09032a0181c690922ab9afc26908510d671592271776fb3161ccfe2cc61365c5383072d4735e52bdfa4c9a95151492688542ea23669031199e49f122a4a60615b225562a5dbf898285d7cd68084d7a5cacecde849cbf6772dde094a0c3a20fef902967f92e377a488f2cfa654b82ad9d604c9efed7d0a6a2901891e457e3c82d002583d2578efd99a4016df7337a153c25d26a912051830e8313476d8edfe4a817240c404c46722d7326758114a94bf8d207ca206247c8f622395c0093f6d9aff6d8071905a4eccde86b735ff8816d81420c39e21290a44e7f925d5da3584bdf40c8b36e99d60360c24a1fa7c728018920ecf2a6513002477dacf02995abac9647f33ddebfac9626664424f831617e4cdfba8202486a1b395ce0f4d682c443681f98c56f765936489e0633ee70f7dfd6c088fc9112a78be992c057f10cf77b3cb6971a5e6293a0c585810309cd28091d7c73b1fa0cfd6b4aeb319d6093134a92cdc4d27018915a81eec7f100236ce46aa56358b8c15b0833ddea00a9187998c64d83161bcd515c29e0246549461325707bcf2b155681f7b550ae9f9e4b09a0634283870f8b74088b9edfac782f81c1455934d1063d5cf62dcfc389320c78417ee4cebf81915298d1b2cb73006ca9ff5a07e054fb0fd39dbd26018d070f3a3e84b022262af5eefdd9c3c3151b0b4418e566cdc87cf664b831e1262fd4e67e064440a3271304ceb5229ec368e6a5c93f83c65528960644524302166441087782150a01ba3c1a5344ed294493f45bd439f812a0c9929b7e65c688290cde19b9226c940aca562da39a9f69b99369949250191137f47cdd0904215986654a7741f3894878b4a5103d06f68f78c44983264eba84f5cfa0a422eac28c9d2f9b4f28c5569ad92d933511dc394920654f9f4499c30c188354a7cb5c0a87e3850f6ed422064159c34ef3d9220cbab5a8d20ef28390498b8ddcba222d4ca0c6da9d19b0bb917ca3a52401997596d13a6150820510cc4a532a71a913f3fb56be3129581eeba0e4783372d751ab41ca12401e1e7d4c58ec324279e36b3b1f1edd24123a588e0676ed298e44664287f34bfc54a2c00b584ea8ed73cd1f87323d2eb791a0cff400f045753858fc5b34077435d51209c2adb0069fac78c4a20342301a21ab2f464b9b0c1f49a177224f1a5e613607363272535b750a74244583489d33cc037ae1a3e0fee106b7602dd4267736cc81414dfd13da5a88a069a27819af4c2c387b198c2590ce7a59c4c5b2da567095f66416ae79120d465b8fefc2bf878f4269c77e0ce634ec978f9b63968fb877042cc22201ab0e4a11c13ab101e434d2515014d08192ccfb6f8bbd54402b654bc43835aa766edc8702223c03968e969c4403d255026d8e5c84f08ebaf34c8606ac33fce00c1344077014a261380f29ec4a0d0dbe2e6350cc593cbc90a0d6ab26cc84f98888ebf73c7b29c36514892f31b9520b39234f38b7e2101afa38e6832bbf121d3d81311ac60da211239836f8bab4387ec13d5241835aa9f3814f9fe2239f8516ca744d2c0e242926e547bdc872c70e1008206be9e4cc581dac4872eb662d6dfbd406247becdd6efb516bb68eabf1020d8fe7126f16ab898e3cd348c596b9f6308e565bc69c5714284909852001b45a78e35c70914)) else (if k < 42 then 0x3e429c75e42c1a35ca47c6293f9012200e3fb79a7f826f1282b4b1a85967bf841e3acce61c7648acf52e4b81cf99c105e48fe04e3087de82f56330f6d6b3196f0e0fa4290c22a69498d2d316064351fa09cfe0eb417a9e669eb7a4eca63515c085205514b9302f0bd04eaea53f0138bf77d116efecc3d28ebe05bb8333d023e4ca9a524f7ad1ba9914c7d8273f9c36c660ed9a79c520c54291507e9477dd53afd1e4ea0c34e778fa04eceab876cde6b38f2710f61ae973302a8e640a82aa4c16ef57dd9a1f209e3d67508067c679e2aff69400132fab51b98d4ebf569c3c2fbd5073e013b3980c61b5d2ce3c0fd5995ac6740aba34d429a53369e4e86d15d87b8273e79d8e996819a77935dd8026aee244464ec52e4f9466a6b3f7c50f604e2b6d440964ab30ee0e3f9baba2f2b248c060a4ff1f1a594f8c2ce9ea09bb331510db65659d9ebedaa7c7cdb47916dd14b93cb72b3c5cbf923d0138afc37e1f1facc3af76e16dff7c5b25a2b5c29a52a714bad3d0fcc798273f31cdd910ed9a7562c7428b693c746451fd53afb45417192a21acf204ed10b958faa5338e9ad83bcb8376b04c89a7ca694b188b151586431e209cfc267b758ab669d12b06aa266933ffd122094ebecc1fff988a62e3c013b449a094b388ce39df6888f6f862d05221e3aa0a84b26cb6d05b467782792457b3a18f19e7332eae9478f0a80643f0b547a5d25b5a32bc4a0ee04f7825e2a7a1bb40e54e13f6551d7016a8749aa9bf5f2fdf00b94fe1da09f97b84b374f9689c86cce1d0d86cc12d0d6455513fdae6fa2e8be73b01407f252f5e456d238c7be55b3bab81cfa186aaad523aca2c0739428758283a2e679005a5a67103cb19a378165d142c18554500be21e4747e04ea0501fad517622b348e0f0682963ae693ec84eb4ab54816c21d39266f9d20a0e9d394fb012699bfb28991ac0bbf4ed08a6d583dfd6354efdab1e3a0143290ab8c6a06d437b09dccf228347d6a0eefab3a59a114c2da545a738289040cc4b92d5aa6ed5ea6dac7c403b94192356d9e1c3ea17db1e88e6051773559c3e53358dc954837343eb5bf8828ceace96bf165c70b2901ca0a2408d6c58a1b6a9b6fdb87a6635d308903ea55b6776ba96946d87d390145de390fd6b94d6369a2c7f0b00f313820575ab3a5f17e9128dc40c718288fc95dddcca5aa6ca959eba0e54cb6e4062f56d9d82b22095e2a24e20517807ded9196358d83cd6ef82122adde802e6ae7ddbfd993b108449c20a3a1b22740d5c6b9ae4e36cf2ef8dfe58ff2d95e8ffe99f2356f964380148a81c6a06dfad8358465f34d1e5c3691fbfc2c0485283dc56c07566f82941e8c37cbfb9b26a7e209bd1d2ebf563f33c586e0f59e0426772a0de052de1a9ea5e9cb68d3e7013c525bfe9a27dcfcb1a6231ffa117dc581ba0a6714724a10336d9a5a39928409353668fa70564e0496ed7a09716937014e4d325799c38dc346f2ba78e6ea7bfb9f2822c698a33233c941e026d8299c3197146cb1b66853d96908057b75a3e04959380e167e4c398478da05393add859cb2b70cf92e4cbe8b53ca5e7b718b33a041beba81a2659b20a7def6ec018a16e99cfca0b3e4641e6a0f5b3d64e05524119a2cc7f36014e4c204fffd42dc335a77a98573884f89e909acce7edb1948129b6e6b829f7f006311ed5ba662abc47a9dbf6c603cd575a01e4afbd7007f324d60544cd9bcefe21378cb4129bf72f87be6e79136b4cd9180d84a24db99aa0a9542e4f086c16f9945a1360bca29d974f0f816b2e9be4055c515cd3501541f74bf663d2e0324651fc71ab0d16b9df922d983cb3c37469f5a86982ab35c995080b1c26402c90871280730c3ba685b954a5a561174f080d2055c5b868c2ae6388c6f1f3f89ff591b4276b5ab7f430a821f3c19859a20ac49fca865aeb7198bbcf35d2d2ac0530ec3c5717b8750130c0d0e134015a12bc5749fcae43132c2d73890a10851d61a2e61d4ea76f53d854a6782b7241d4bfca61ca61dbec942edbf51b93a7795d286a523118ea8dd8ce057450cecab16a398c2a4cb3bdbee066707457cbb1a4c8ce7de869bb99a0af4c07c345fc1739832392e109f417280e780977c782da45ab7bb903301601c7e7abd78ee8301fc43356fefd79f1cca3af2b4900d493def4e46582c348d2dbbdd3dd25fb64ad0e60e0c22e3948b5df1e865848ea60274ca0580662b550e0bba0be5a26cf92afc65c871fa0bcad20ecfcb2990b39920b0d280f6946e97497a8fba4c1ca98548ce2c517aeccf898607250a9320163324548dca1aea2f0d779418f1c1cfe9c32baf8fe6f9e4b84e7aa26382c9865baf870d5d65d92029355457206d3819c5ebb3897dfabfc5bf0c6058cc1b0ee4583ba8ba1251d57052aea966f9c0bcad4fee0b8fb2f8a98a0b0cde69846d6574972016fb0545610318de0897aecd5b584a7aa51d31016331acfc3bd36ea2dfbd0ffa421e429b1b9b32f2b565dbdac2fb9906182c333d0a3334f1d25b6efb3b275eca4fb36eab5ebb30a3362ebb3a0cc2058cce599c6aebba8b5ccdc4cf56b462d66d3debe3f5c3e27ec429ca1820b267ec1d0ea607596977d1c26381839d0d94cd7aecd5eba38ed23d830016331a21fec404ea else (if k < 43 then 0x501c94845bb920abfadfeba410a1bb435c749e6a9f82368e28c4e05a5629fa8868b019cd76e85bafa4887c64ca6cb5ffdb93e0470ff4a5780082c93e2fcfe17b0295a5eb6c3a91dc9053d4debed64a7a08e9c66a2228c359a7a1d5419f54dd2e3d6c501221f24e29f1b36c644f011c3f1c740822cb24efb64f5d5ac7cfd62d631a410a61da0558967789d823689e34728ac1629d666225c4abbd6e15a7864887c0636cf37e38a53a0471051d148e262c939ac0c7085f254a36b455491dc632afffa7e8c827208e9f2bfdc30a859a7116d8afc6f806e0d6773925527f3d1ba496cc94e011e3c24dcf1edcb44ddabb02286259eb6acc7924dd8507f0e24ab9009b823e75dcaec96416a9b2549d0d96a45f9d594354a216f5372384d2f49360480ebd95e92d0ad9352a53448938ad07cb1eec950fa32b9411caa5aa6a0909ddf7a2f92f5ba681435dd4c7f1f6b962ae52885c1516c3295d604d01203ab5e305414b64cba84bbb9751a368ac2fd2543e5c582db934b829982427a88b74d3396e98e5119ad9ce97faa5813e4aee23b8de9b29f9a5320489025d0ebfe22e130aa6441235d37342af90296a8eb9c46808aafa262091a2bb47a8caa5ca5f156b3d6134cc4855df192bb8970c892b3c0af4c0122401214a9cf4b84b9ac9ee61bc30afe2b985a543ece7e53c3f318a978242734344b7ab16e96a5e17825d6f0b1256e4f4aee209fa47df6d4c12e048905904ae86e2e12c2c76eaddac739b6ad32496a8c8ae09b681a74a5a091a4f978f10f75ca561a6655f074c462d593512eea9c16d09a7d1bc4b012452c63c765fcba4a7b8639bb9d7510fab00ba610724273fe26a55495824ab9e36b6039176946798590f6bcea9b55b594bbaad479b6b6a39852a049144924e1ae6ae927b050dcd0a11ca2caad309841c6f1ef9ead2b6252092ae9be8b42565da4d23039a3564dbda1547692eeabd8139d1922f94a01245097edbd27eba495cb2fd940a911a52a68e25aa3f37614321942c9382468647f7a22d972922a17b6310b41b985485e4bbaac36b2e5d78d2d26049145b52f4eea2e92335b4bd80867de70a87429841ab868369e9096a4a092b06a948d9885da442ea714fd75688f54fb81321bf081522e27fae4901267115804fcd0bc483e40d8028822f3ba9d12a676902e2addf5a9e891824f03cdd2196417a8fed6669babc504645356a4c86ff541089d1b871220499c0eb0cee21af11ebcaff952f48eb0ea615c99da3a4c0eeee073d242093c16182fe9555ea3b3d6b0558f4e037d4afc5354cdaae3b8f414a44801289672edc234ebe47203312ea6d4b387a939a26dca70490ecca7fec8f8253556f2ea5b317e8db175dbfb4b1cc27522754e1f64524ada8fb1891e04aafd1b783376b011a45251c38b7e3122a3b729d0aeeb8ea66ed8bca3a095ea5b776c93660a324f13eee9bb892d9463f9387da704a86c5b0d947012abdcd0791018c046028470be743e34a28a202742b97f360ce640fc8d8257abd0385e7fd828b76671f6dacba37a50f804e1f705735adbfc27d1a04aaeff95d39d9b0115cfda675a182947aa15869b72ef4b25d0f454ea32094cfa99dfab325fa2965f0befd25c6af541811387db87503d8fcba146012abc9cf58ac3ec044e593009751ec73fa80a4a6dcbf2d7517de653c8b82533ae66b61cf17e893cef5a2b7c802da4fc8d4e1f663b5d96af3f111604aafb541923c6301115d9ebda96788dec9efa29d0a90e1cbcbf4e94a2a095f0e900ac7b560a20832b0a46b147a6d3cc513bac8f3aa513cd70645012d06c273346b0c243c9655d5c137eeafa772ca7a87f03a921b2538489825c580d94d2bb1868704d877fded0fcca4e99c4fb6d4ceb36efc6f651204bd491fcbdc21b110cede80c8e14f50189c9c0a0395043a7897c10c2220983cc3d11dcf462a17a475c63098f1d9d380914209dff6d46ba743e440131a1c792081f8c642adaf094ec68deeba6db42874210611af271e9e878265976cf4465d18e84cda35c18142a4354d6aa50827927cf62f5a3a10e04c685c326eb9d3190880000819fc7e9ee9a3daa1d07869098b194d421a09966b5af29fc063a0ec98572707ae6431334bd4537f8544e6a29716430133f9bded86158c84192660d40b7ff14ba6437a8d9dece2671aabe2085826a4d821a2cc2d9282973b8d245a660d94c3b352197bf656c5d7c93d0a04d950730b1c91329041368dad7159672c97deaa3677fef6be9a9c23a1209a9307a20665764a05f100e6da40253ed2e8dd4865dced5742868654201365582cd11de2ca40776d22e133bf2b525abd28d9e1c3d314b1581e83826a4a011ab73b99280617dd8b5c7938854b0be521974d99bee79a9d50604d958e14f536ab28ffa84c627cb16dfc895800a4fe49f458ce9a24ca0a09bc3e597785bf659fd1b6064e19003cd129d014865dcf5e1340d7244101365581871a4b6ca3f5ccc318d9a96abca5140293f90b0d91aea44c881826f11bdfb1b905967e2c6bee66fb6544349dc252e4c6b591e162d4750204e2f6bce9e371330fb3e9bf40bd86fad49320ca4fe4a038e00f68bfa0209bc3e34dcaac7659f448e6df6568f936925125486616ea24fb82c2a4001365121f530674ca else 0x62604cac8014dda6437b931ed754365bfb91b0b2bf82084e979899ad92ec42d2bd9a460985206f2473e15de0341868866957e0413e0c94ac08da61873396dc0f4147ba8ddad47cfa20a9b6a743949afa082e4e1ee04e6e4cb0c19c6413a9c91645ba22cf8577e9ae9e096d8b5f0104f7dc680aee69861398d7d44cba17dab71d71ed757e54b4b8895d4bd82084b93c8926352ec1dfcaf6b1c89db0b6ded03e15de023f27d6c4dd7a0413e0caf29e08a61829909a59f2f2f394db3e67b5d648527fcf2198af208212a3f00097a4bb02e557453c35af1f5b5458f85760e69af8812205e0104f96490628a898601316b909f345f27b681c9f3e7e4414127a43e0bb820b9bb289fc81532bf930f0b6bef90c396cb5c3e15dab7cb8a198c55760413e38002ff042617dffe7f203597fe78d8cfe7cf9f766316fd40da2ea082e702ccd4c104caf9b3a658deeb93f61b0680f8577b8ece795c58b5d0104f801437302e985eecf145ec51fe867b5e611f3e7d6e7f0096ac6eb9820b9c64bba97e932bd46e58eee8f3f8c56b7e43ee41452eb2378ff9172041a93a8d572642697967e54b9ca9a0e48d660e7e965687cb9e62193ae2083be14b9fce364daf08419e049adcb9a1ab8a4fb90580710def5da65c0106a48f919c3da9a5dc70ed48c711b9deb54a61fa595361a9b9453e6b7820ef8adc5007b936bafb45be99618f82d6a4703fb23a9d87b46edc916e04215409f1a189a7174d10462404eb18dad3f2680328b6f314031a432da084976144287194eae757082c0f15e4ab1a6add02013fdf4956b3fe85b010a08b0ebdd37c9e5ca19053f663be02ab4aed2073a943a5592447c2b58215c887c504fa13eb8b0907589ca0a0b1690fe414e50ca960ec154996a042f030d0253d0281703c1538ee90dec18d183e81ceaa3b3da27cede2d208571da8af243e4fade2e20dff3c040929a1d0505393fb5c011ca3215a010bc0f30342008a05b7c865f786c6fbad3413220daa48132d3ad7f66b382193d2167fc94142b6669baca9d44b32867d87421c3f7daa059c561d660435f2fa9679c4a896ba85c26f61c0f50ccf15685066a3550a892fe52ca0872d8e6b522a951ad507478c758cee5719cf350ba89975c9706329759010f3a6d804f1e2a45a57c558070a27d0933777a1a889307466780708b1822035c7bd75d214ab41d4e06025c93eb266a1243b7fbc21e57fb4219620443efb8e7f3b1299671629c10613f5e64cca68883dc88461937b8d4ac2088ee950a7679753acbe399353d078fe91981590edff99ac4ea6f556580110fb5937f612ca659335f65189c35b24b2dbca1a88d279b8d90be6caf822032492d2e8e94ab1d49ad049b3a41b86569d42ea371a0a9cd377815e043cdaf7c7b901a91628502ed70f077b4aca38086a22f4e4311939caaba0880cdd92bf8ad52ac2c1e78b297e608f59338d0edfcf0b3eb03c09f570110fdb506292d2a6580f404a6b208e53532403a1a88d9c5003a9f80ead822031ded5f30354aaf8c8e6ea8573d5c96432b43b7f1f8de1ee809255a0443f86db0d2792995df53fbb222af7ea0c7c9e86a2383bcb62b6f85ab20880c5e0ac600a52ab9a2e1e4402d505698e5c50edfc0b6e24406ea4560110fe825c2c632a656eb6deebe00bdbef31a4a220f60c5a8184a1384ab8223c9c770e32354ead450dae7c3a6094c62fb843b7f3c8dda1b139ad560443f6c9376644299596694b2f552f5010c55b486a25179d540b70312aa0880af1f09fa5852ab08664ab845137a79897f10edfbcfd0e8b0bb6f550110feb9d7de2caa655c7f5d004a5f6b6731090220f5a6c5618fba9c0a98223cf899753e3d4eaafe53fd3099abbfe61c44448574f814fba4054552044b483eaedeb1aa154d98eb34219b120cc2ece883d6f30fcf6a60ca2a2088f391c5a0a5c53aa76d346c4b75d1a4184a291215c17b5291215ac540112d31e5bde762a854a4eef80d8b3df96306d6a27613302299915d64a782277f7984d0b5952a8b879e06a11afb92608cf4552d99ae411720fbd4e0452b3fe8927152a9504e330c651fb39dcc07e48b7317d0491e07a1aa9a08acd3cc411f4b55a9e5711464bc899c697fc511880edaffc4e33bac530116889919733ceac53823b47d5b2f1f33afd1b22dcc6e26949b00c68a5822b34152a5e31156a6732c886d229ee1e5f55946203a7d54c14da07d4a045a2342e6f0352b14bc400ebd9c244804be0fa8d0dbf714edd921ee29208bbcabc6a7d3456a9543bb1f913a8fae17ae7d1bb5f96b70c213ac95201186b6c6a3bf0aae525ff2562685795f1af360a3aa0d8c3a4f46be82a38232bbe7e633ba95ea42ede5b46df238805e1e546ed7f4d80767d7c65460461accbadf0fc2b9473bbf442bca0523ebba0e8ea83264fea44400ea8a08caf33a143ed657a8c33b14daa98a4e89760a51eeac0f372fbd273d51011a52495eb1a74b0513e09e3e7d306317ae9a62410a04b3b0e0c0ca4a182368f897af403962a1eb42e9e6fda1f2e5ce6f4887cf04a2e34efbd5420470f6d81ded12ac942b5125694af8b032b932490428cbc92397758da8208da330281f56158a83274d29f075799a9712d51eeafabd8bc416ca750011a4ececcef864b0))) else (if k < 47 then (if k < 45 then 0x74f75fa6069972b1ac173d99967a43ec391d5d64df81e0510db5a8354fae958f4110f00885078299e32c5278266488742fdbe03bdd15fd87f551f1d1865cf10ba6a6ea50498064bab7cb22c03bb22b7a0775ff4c90af063dba0b5d0ab788492c2607f8cc7d64c6dd359d7d376f00ee0afba8beece7a73cbe12d4ecc0eded40d8398c6e638590b8c0286dd81daab5b49ca298f2e7021635ce396845a8162931f591b0988be1a999ba03b82cefccdea31e9ccd8e52bdd7f8d7110229a64baa99e860ecca6cb720776095837551e3db975b4738310a4bd9a031bccb145cdfb90f3e29e6e00ef773a73592367c72a09b5bd42d12646c03c819966c1a1ced83ae36db81e05b156799048fae4aba70a5918c02dc802b43394965640487cc9b5b603c391749cb6cd1f9c82c3fe2673343830ffbae67f8a4a6788ac1569b6a078cdc8dd864193fb8e0285c34f6d6d62dfe3ecd19030a81b483a3016d00f25328d8f7aba80717595c6ed69971473fa0f1a65e1ecbbd89b0f40d981e61645d6512b502e255bb6bbb0ae67d47ef4135337a18b240644ff1b203cf0d7cc38192a09c380a7dd8808d0b9efd4c469978c0583c351299362079855fa22ca1540b84abbd523d2cb1775f960cd4cde58006b44f6c86c00f3c3808073df882704ac9b2e1204c81d3f0529a65e416cde6a968c0d781e614b61ab15e902e0003d412cddcc23f7dbc9353377ed73c3224ff1ae03cf0f0e3115e1209bed5d404f945ce9c8fadd6699791ce2a2e99cee35a079851cba9b7fb40b7b567244a94d033f5f4838d4cdd9e871214b3656b00f3c406e11bb0a826f202903a8944dcc5be6981acd91a9a2980c30f4d581e8fbec138464506ddab160ac33b8da027c8533602cc891b48782695aa03d4e23a6a8092a11ba2bdd07e8ea98d5cf86ea6b3650e169f3974c635207a3e836a85d8441b72033f27b80c97c69efa5cd80b2957a4cdc62c36a00f538f5db14450846df5dfe2aa5df53f2bdcdb9b353446e1112e573ad381ebeb23e98c1250adb56b2b3715ed1d717b4db3602cb1296adfa5191a603d4e34c5d0f28a11b5835cf9e7061ce86f5ffe6cd4ccadd1840ee19b4a07afafd46a3a0742b68b2c0c3248b9c1e9eac8cdb48008297dcb649d6900f6b367feca9e4866ccbdd641bdf95fb73d3239b9ccbd8be769c4e94d181eee27d95b7e790ed902ce4832566b1d77a16936d2025ac8f5ec33b9a203dacbf8bb2bcf219b0dbf93f747f607ccf391a6cd4e773f0a64291c34207af9bead2c04142b5f64dbcf2ee37ad89e5ebcd80ba061285142cef6800f5336cd8ece90846ba23ba4c0db89b50bc9681b35391cc798efe6a8cf81ebe78b03957ed0ad6afccb6cb167737078df336d1f714ef7723209d9e03dad471877079219ac36505fdf906bd88f122c6e72f4dab1cf9f73ab3a07bbb5e2fcb9f343b561a1abf76cdb6e19e10e4db47df5a871605e726700f6b4f7be466ba866a78f59f8b23b3c98bbfae9b353b61dea6b1deb0cd81ebe5d3584275d0ad45d52d6d0b9ec6ca77a8036d1f714814ddecd859a03dad4722e5390a19a79181029229dbb32eeb446cd4f090d98f05eb5b3207af94ff3ca04b42b4cd126730d502b015dc314db47c0e10353600a16600f6b66b3a402b686694fedf43429480cabb5f49b9cb2ee0519297964cb81eef54e3a0d8090ed20b7145481bad9757670d36d1f0fc8f877e1f359603dad916606678219a2ee198cc3488ce36ec45c6e72c8a5f784e85e5b2a07bbd7946591b643b438ac608fe6dec251d7544de83556adb870d3f46500f8401115b52028868272ca971d23d9823ac399c0422cea03e4fc64ec981f20aab301005912cfba0a656adcab61b75396386fb38f514bafc6c99203e72c31791adb2299e4b95e36639acfe6e9d7071ae3b45e3b1828beb2207d48c15e802b145b3a463a60873e0af75d2770e4fa1bc02324c9f346400fb581f9a0424a8c66feb0e52e638e5123a27f1c6b90c2f274fe616cc781f52182c96fcad16cd69417757b6a3f9474021393e83d158cb3733a18e03ed62ed5b9b4223199aa4ecab5ec53254e768671ae462c4dfbf8cdcb1a07d483995727a745b310441d335216f695cd998e4fa0c23f41a306e06300fb58e28ac7fce8c65d68952eef8243eb398c49cd2ee59b5bcd69ca2c581f8451b6b2ed591acb1917fdeabd001d072caa3a0d35941ae39b97ed8a03f3b1827f26e7239950a6099ecc02513ee4f9674e9136e152fe686831207edb91a86dafd47b27c561ec51cc9d821c8bb4eb6f6788d6c12950a6200fe82af8738f2c9064aec6b383acaaff838f081da1936ef5c9ed7988c381fe9dbc2cadaa922c8c9cbe806efbf0b2719343baa71745e4b5cf68d8604006e1c4977b6a49906c2807a7866c4dae28ac782373483b6736ec5b0a0807455873aef249b1e898a28265298d39c3de4eea9cc3be22b6d1a76101001b34c00ec94926387622f7c276a41a3854d1e08da6837bcb5fccac18201d347275d0cd26c67b296df59df95e2705be3c78f5c362c2bf0961820406e0f0355b40a518bcf3d520bfb93faae01c279c06556a28fce503b0208143d2e11f1d44ab15505c88450a86ca9bf010f51dbb0f044f36054600103573982b15e896 else (if k < 46 then 0x87d5be3970320f0b14b2f313e569e2cdcb2262d6ff81bb7e449988b8cc30f137a382d2e3b13d9610728332e8afb00d9ccd1fe03797018d1517318a1cf70887f8b15ba932b85051370c7d73a6b2c663fa06f7cb15436f9831c378e56c75306b403655d2ca0ccc18df541f3ecb7f00de5bbd86ed12e6286a5dead27e3d15fdca93793e5700b74ba6f1be8fd81bb7a7990745b0c30cb3ec728de52875094d8f276291a6465f237211fa037479c933a23698218383c0c4e68a98e1291644df487a8f42ba4a6fbf206e3fc797105f02fc2e1152467b7376ece50f549d8a41a13b233173e7e00dd1ea3aacc2c46085764949e4df7189b49f7c13e56d8f3b56b3a6bafb81bb7c04dbd984cc30a54d313a14dfdbee93a1b283325353366bce91df6037975e80a823298a137a361da6c5b7a8726a785136dada32fd4354b3ea06f7e9e1d4277b31c2495aa23851d6a5624c178a40ecf15228a790247d00df9d495b98a60648446e3446d8ddd5dac95c094b5fb7dfe65513ed2f981c07ba7e67b1eccb07f62c94a528074ed926a42903b6483cb0996f71f2037e7391bb15a29920ebd345ae280fa6492438e52d7ea31788f307a3be20701f0ffc24c4232c1b1c3d5b4543e6cca473a0a750c8145b82558dd7c00e0dfa7cecce50668317c4c69e0c6162c48c05151e36d71765dfb2b4f781c302c556f65c8cf0598064ac56eefa97913292aa4a8b57f13507305ee03888cdc5d5d8b1a20a011f63d12ce49d321c985619c124d1cd18208bda07162c5e45392834c11a46e8a48012d386425b8add45f33c4a4c85bc7b00e367fa39df0026a81e8da24739a699d6c8248958671dfe9ec9bef86f581c58a151c68190d3033a5721762665f858ffb52aa4b23f44f8805b59ea038886cbb0a0d21a20545fe2b258c47f531f5b05619c4f1e0db5a42a3d2071629f5d9a3de34c082ebad84f6f761923d7f0add4431e0b156c13a7a00e369190c5f1126a80ba30731955dc6b3c788f15ee9f3916d7403bb4f381c81a1b3357670d700dd1fea8fd46ae1f8ec3d2b7513fc925b90c735e6038da255852df91aa008bc3020572ce0551cebe57ba7b9b507edc0b2bca0720694043d5ca35bfebabfe05fb442c9a38a04b115919a563e7f80c7900e4b23f598dc4a6c7f8bc461fbaca750846ed11656c4352828d6558cf181caaf82cd0c8bcdafe806953d181213698d8c42d15aa7d0c64d44c41e20397f64f6ca2749b9fbd2b2edf1c2f21b31a7ce595b189e473f9c1ddbc2072ab8fd5f7f3a36bf5493b3a698140ad633c28b456a4bfb774d23817800e5fdca0a3726c6e7e5dab35a43d73a39c651696bee0bfba79d586caef81cd4a664875e7cdefc2463441a89f92d28c5502de5d87ff30d02daa1de039d334c35405c9c1f71ae5774648c1101180e25c9bddb187070a94f3ba073fa4735b2ac038bebda1dc78aade9dc62ee48bad80f8798fb6c5517700e89c80ce7fcfa727d2fcf64116e0b38945b5a978f0c218467e82ea4ed81d2891d83507d8e6f9c8d31afad70fbf68b1d82f862565056e2e5041da03a7b738fb04901d1f2641ebd89b7c221b159f85e3c347e8aa48ce313b2074a21d56266c639be26d4e5dcf825c3ea2a078be188d9f30b8d4e187600e9ee22a7d1fae747c024fe47f65571974519f978f0e1ebe25cf670eeb81d287cbde12a3ce6f76dfea40be51002689e612f861ebd6ba222a0c9d603a7bba6ae98e41d1edaec5b037268526b133065e3c3b2779e12623e3aa074a1d65e77d3e39bd90326e5611fb596625298be1878488182128fa7500e9ef06530e3c6747ad520598873e82edc47e5178f10ccedf5b0976ee981d286000ca65a4e6f513c7d586ebf2e6088aec2f861a07f10774d355d203a7bed19cdf801d1e8faa8bd1262e323310c1c5e3c45e6fdf770964ba2074a162d89ab1339bcf9b8e6e02f98066e204c0be18656bced663bea7400e9efd1a0901c87479a8403190311f3aec3e29178f132b1480ba29cee781d28465fbac7bce6f2ba1fe1757791e51877742f8618ad46593bbe59ce03a7bfbc5604f69d1e44799f082f5a3e090e52e5e3c53788d79df1c239a074a0cf8f593aa39bc63608f38f85e06761b6e8be185a8743018928d7300e9f04847a790474787ba3f4e46af8e684346f17f6ffb6a5103011f6e581d53f49cfb89e4eaf06118903a83995e1863ff3055e57a6052128639ca03ad3de7e95d309d9df95dd6c8d0cea3790be405fdc019a616b5a8523920754fb4384c09d3abbcd31e73550d3aad61690cc1579328fe8e4c94d7200eb4f98459466476774f5302eab1abaebc2ab3185ee3b3591c569f9ae381d80009a0b7900eeee088cb60fe1f2c29850873125a7f1563622ac7dc603b2c332e9bbf31e1dae4f7639ede43dc509754631b0cd231dfe650438a076b0f831523873cbb371b5c96bb58bdf211b38c7d590bea2b5fcb0f7100ee1332b4bcb827a762333c215aae3e8ac20f8992e9ff0f398411e30e181dd89a288a1a8cf6ebb069eb95cab168e83d1332c5197ebf30641d09c203bddb31c6492a1f1d634f4815c1299e210706e6659df40577bb3030b8207814b169291113ebaa124bdc10d55b7a60cd64ce530ea5233fcd32b7000f0dc56d427e2c7e else 0x9af65230f579976b4d4eab0efe5b6cd2d12246e11f819fbb2f45ae180933552c1963ff51539fa98771e6589c342fee73b7a3e0341a474db088792a6971c1f1a29e8d299527323bf96eca6970aebe347a067eec24ed544024cd07c12e2ff3023f5ea3af0764f9879f6e9af18c8f00cf51c5eaa6eea4899c29553e79e525e1544ee8e958ab1c77cbb41651d819d8be845bf3208f32eb54f605c244c95a84fe1d93e506b3f52ac60e3a033d47b08f522c92264a3100c42e184d29500443bf964f2bf4d4f492c72067ef186afca4f24cc6df32a1d7542aed69ed107995ee1df4aac75a78e00d06b0fe7b3fd04a988f09bf36a3158e353b330f67220458f5c302731b81a1f004ba920289730845ebc93b4a1d4aa71891e657ca188ea077fe2360341aba43fddef92a5fd5659d7c08708514d95a3d9c83a761e67c55dc6a0687c28268fbd325cbd4450a05bf7d792a99f3c7cdc0ed03547ac23c8d00d1862d13fe59c4c975bbcf879c2cf273531798fcfe23c44668e9a831981a42862687a1349b2e1de1f207f630245a5e16200884aef64e15061232034a892425716293a5b08aa21a96577bef4b26c3f3f8e7fedc037838c6206909e72ccbcf626cb3ab29a6cf60cd44e951647cdc297df03175ac88c00d1853fd3faea84c9628a8cf2bb181186527bd0f6728faf928fa77f91781a1ec23afdc3ec972bb7db0fdaebf4093a4a9c1f3709d0440cd4c0622e0346154f6f8786932563ce3ea69fff4ab148b7c3f3f7c9b4049dee7b45a0690a8742aa91526caa1450645b6f0ffae903888021bfed692c654048b00d2a52e545a5364e94f5dc3ed044abe1851e021038908c753e6852c51581a66ac4de5c09c9f295261646da1621d3a37262008711beb25b709022a034a9416ae494d93a51721919acffdbad74649040e24111071660c25c520699abb66162e127ca07ef0e5ae0395e168b5a883673b5043a03afd48a00d3c610b803e725093c3395753c260940d144690a13db6ba421a0cf51381a8adcffffcc60a326ed3233e897260daa23af21ab25c2d6dcb72712260353a045a55ae214a4ca7ec863366a415943da044279deb7a6590dcb44a06abcb2032ac4229c96eaf25efa1ae3e8e867c889f1de5d1a6c2be428900d60acb45ee28e549290c3bc215138434d0a8a11728f8aec189cae3f1181ad38b7b8a818cab248860042a04f4715a1035227c7b021f6cbe241a220358293ad0126b15247de75b0df6c5c0b9416b04427af00fc77e0ac444206abc1659fdbc529c8d58721f14cece812819e089f1e52d6de6acd858800d60a8d5ef260654915e828a8de1b70c8d00cd91728caf5c396c6f350f81ad3a59d55bb94ab2223f4836732f881e9fcbd227c7b0398b19f458a1e035829392045f61524315f14cc32369f253efbc45ca2863196e18dc943a06b4ef5bb5c3152ac83c82a985f7f3af167cc048d36a7a14702891018700d73208c10333c56902c90a3b2028b3c8cf71111db1f3b58aa364db30d81af8ca1e14eca4af1fc0412fe34ac461d9e944234dac3a1e88bbe2821a035cc6caae6c7415a3e4ed022a4fe29f6f3c8d0476c7970eab188053c3206be348e134d532bc7a3a4e699ec36c37a77e2c907b30338aa5bb1228600d85b9c2f2c55e588efae43b6d72e306a4ed5711db1f86a66cc6a8a70b81af8c759549c60af1d5d01ff07b5e4d249d5cf234db338a57078cf7a16035cc2b71081d715a39888516b4d79959b3a1e2476c7a9886c0363ec42a06be33e36c026b2bc70ae31dd586e105827304c907b141fdc45262e88500d85ca2f483120588dc96eb7567080d084e39b11db1f878d12c65da70981af8c748708bf8af1afa3a2a843a0ef0d9c25a241ec216d6ec65adde1203617446f1bfab16234c33bf40b5335cb337af8490e86b3525b3dee742206c7a15fde38dc2cc67242cf7d69e904c26e274907b11cfca40143e08400d85cb857b2eb4588c983e9f1b0e767744d9e01243a1154a87e78f950781b1e8b1abb6e88b31897f65b9116356c79aee224efbe19f0ee99463a0e036630f334205596a2ffee3b1520003d6d354084ab072e2bb2284da141a06d121ba79d7092dc5d9be4e6f44dbc20e6949c9702c73f2ca60db178300dabca2ed36acc5c8b67417e5681a476ccd025131494cae0e5549cc70581b6aa4a7d2362cbb163618ae3d34efff899b6e26919e60105b5bbb960a036fb865da080997a2b3b618797f8b6bef32d1e4c52545d82e034c0fc1206daa8731365b22ec54153689aa15b4e22646c89a4674b731abc8c308200dbee474351f265e8a3676730d38961b6cc66a937d07c9c9868f5bdb0381b90f2e29d0910bf13d49a8fbe8c75aed987f72691a0c74976d4e2a206036fb6f439a30c97a2678a885e269fd2ab306324df419225ed39ddf1c0a06e44057ff3e7d2fc4a9054cdb8d8c79ee5f8e49d89da2f0b1a798628100dd229ed26489a608905f38a85a63482e4bcae137d0866bbb787fafd0181b90ecdf78c594bf1173c03eee739966197480276274b9b14260246a0203748b96202e9598221b74168d364f5f552df484f95ada60a1f880b940206edf55854104630c410e21e348613784e5ab149d89da35b230723168000dd229e50f867c60)) else (if k < 49 then (if k < 48 then 0xae4f46cf9ae82cbd6deb250a7b22e5bf5f8260273f8188e5040e26e00675c02f4ecdd276d6efbd14d148d056835f7ad8a427e030fd487d7bd370cab6cec43833be78d51798a029ec88a632cdac24ccfa0623958129dc6e19d6b2f83f4697bda092f1d48557dfb462f900f4e09f00c4f0c97b72d0834ad1832e431583c749de12a8ae45beab6365fc0673d818ade22f1396546b5994ee866795ad57abbd57155f7fce3b08f069567a0313c2a939265e0d2b1f2fa64b72fd3203770b42b916cb3e14afb4484f2062b7a02ca11c51ad61784739c83ed3ea6ecd70557e05290e99512739e00c4f07b4ad217434abe1562e6ffc2bd045d72f8ae45a6ead64a3f3ad3b818adedeff651bc6b57274edc89802bfddba9611631e67423046f1712760317ba8b24a1518daad17eea76e53dab61748c62b916cb677a3867694ea062b7a00387f551ad57c28f19e6ff0997ae7d9858c795d4f725a8fe69d00c5eec2829e4a836aaaaaf18ccb331dbddcd348ae45ceca98afb307d39818adda1022ceac6b54ba229ec1ca42b90b958b155f90bdea91d1ee3a720313ba397bf3810d2a83dd21a25b4a16c37215a29ecd04598717274d4e2062371e152991d19d4e0ed60180755b78ee2f38557e3cf2ae144fdbc9c00c4eebeaee1c4834a974460083b8173cc5c3790a7b3553115e56d559378188dbd6a841c0467524d64851c9ac67e9b8212148d4690756a3778e26e030fb41f094dc60caa3648e3c4b49bde5b6fa6429ecd041cb899b44ccda062371e52605f719d445caef08b5a5a57ade148557e24c06455f000d9b00c4ef81d6d2b4234a83e0b35423504a38db9ba8a7b34d27f6e9e3cb7358188dc173a27908674fe105251ad243b69b6e98155f882d0be04a24166a0313be8a6d28ac8d29e8c0424ffe2ad0b16d3742b914650ca6b436dccd2062b8d6661b5061ad3aac0c42eb2b90446d936858c6f47e24716a6a59a00c5f3d80cb5bf036a708030be1e09b5bf5affe8b4d6b4a3cbdf11bb533818cec27b6999c86f4d750d312fc455f8cb5b201703ef04d11836adba66031be1c34ae4018e299b434d044d04fe856ac862eda0bdb8e18bcead4ca063bd7fd38d1c01cd30fcb6fbcbb4cbeded45985c0fc23322421410a9900c6f83ecf9054c38a5d224a1f3f23740cda6440bb681f11ef7e9349731818ef6852367dd0734b0968e1811d5d16ab47ab17d616318a3eb30a7262031ff99f8b68f70ea94dd2167133475e336859c307e4ce775792fb47cc206440e842d9d4d1dd274ef28578b6036eacf7c85f585ce1f5113486b9800c7fe46200f4903aa49c775d6ffcf47a759c8a0c1f927467b727b0f52f8191040694eecb077489e2912538054751b343718a83089a529d0c8665e032418118be6e68f29006cf14b008ff83765eb0307e4be1e75b7ed0f4ba06440f09c8f1b11dd1da2b91ac612b7202ca9ec5f5875a55dc2badbe9700c7fd79b7b42b23aa366fc93680ece072592ce0c1f92740133c7b5fd2d81910406feddd887746334c51b0e2f9947b20bf18a82a53fcd35450f65a03241b48248b4d0f28b314b6eeced5b91f637c432225c627c170714bcb2064c5ea299a74d1ed13f826132c830bcf2c5c1065e8bdd26df86a18d9600ca112d37bf0363ea231b9c9c1b1c0474d89130c8897e0cb78d6dceb2b819317404d6b7987b43c8e3e6124a03833b0d48197a2de3a5d529433a56032845863487f50fa865cac9f937d0bfe1610d633c656ffd52a49d59caa0654b9a373c31f1fd0a4f3c027b8c2ba46c0e3869309e299fa47fdb49500cb1d3bdc01c6040a0fca916bb9c7702fd7f580d5a907af23861bb13298197473673a153c83415edba805abcc7dcaf9d41b1e18cdf371281eb6520330a8be49d88390a8188d6e58df1216175e9ec370e1e23eb7626b10ca2066587c87e4d4e21d00a7f56346e61d63abc0646fc0133c969fc7d409400cd37d44d56caa449fc7cac931afc46f45759c8e2c7c7bb9edc6ed1727819b7dc9cf528608b3ef5320508763b417ae65b1cc1ec117d32fd87fe4e03391864b2993b11a7cb5a12944b038caf5c2f838b1f2fd621cb33bd49a066df6985a157c22cf7020057d861528fab727873079f543aed9f5369300ce46a8ba715cc469e931e2c33270e9a3d6be10e95697d92a588fb9d25819d9dd5b914d308f3c8bfabc0352ac742ad2e51d93bd98f0a70a6dd64a033d5cfc8a8af892277e37f09b555c658759c0c3bf94d3adadc320cc492067efe4f8dfe5c24ced5e224a68f5eddf6b24a0764efaa8aad68b98d9200cf571aaf067d8489d5eac04ecd84e673d62250efe528186bafb6b8d23819fc001876d85c933a2329a4d614651cdabf6a1d93bf3319f1ccb79e46033d5c217d0a5d12273120359829b9ff255751a3bf946cfa3811c8e248a067f01be8395a024ce3bb77faecca9153aad6b079961a281791d5dae9100d0698c0d66b7a4a9c2a5e3b15721b50bd58670f6734916e4a9695112181a1e5e56f493789737ba9f39638037593aabf21e65879cf81f1124fe420341a59c8fe4a812a6e411dcdcdf2280e954e203d9ccbd093bbec802c8206879b0f5a5df925cda1a2e24aa5e4ec26a88c879962b68a0a1e7dd59000d068f73bf177e4a else 0xc1da9fdbdb8c1ba7868adf0589e09be8bf1691715f817272fc41cc93437831827ea978c65051d10c00b7d6161cbfe3dfc6abe02e6aeb146d7a287304f6393ecf2969b89a178417cdfcd695328c9b557a05d0f19f3ac3ec0ee07785acde59bb4ee341b1031426873e30751f39af00ba90e1f7ab2401ec0a08cdfd3cca8f0a680e185f38054a8d8a8b9a15d81743be717e59c03b80a4222feb3df9d08cfcc40c5098c3f36543be82ba02ea4422de7f3b87b000e600c2be27cd579ef8a19745f0a36ab1dbe0d7205d82225eb5b9e0fdfda8fea52ab48608b3cb20348f174c030ec980cae00bb778dbc6ba9e20bf66aa5a6a98d5eb8676e5065d186f9863dc612b5b8176083b8081c383f7e306f2a89fb32177ce8cd0d23c4787632737942b602edded34ff95b082fb271a7abfa90cafd9c7a01b1aae54e6b275605d6a05df5b30315e4910df3dab47c52737deeb37b4c37dba5a2e31102b91ad00bc5f244bfee2622be2ce84f92264d263e6cea86c6ac0905098997b3598177d697ac00508437bbcf98e45a090356cd4d70d23c8171fcaf4768eb202eddd30060060082f640537e1274fa34d99fb41b1aac8343032b08ad6205df5c03eda58b10dea0d7d8cc0ec2653f32b70348f25cfe29271bf9ac00bb7724644f17620bcf34d3e4b5155534662ef865d1f01cfd0b4409b5781760541255a1903f7949deb2e1475dcffcc0e20d23c72cbf9557fde2ae02eddd9b4f0d34082f15a5bbf051269379977c81b1a9b3093c3fd23f55a05df63e9908a0910de041fb8260341ffe72db9c37db4e3adc7898003ab00bc61a0f54451422bbb9ec858be90eda6658f407302b9d64e4fe6ce9558179ae0fbe054dc4776d738b75d0c45ab1cacea0ec9d9866b188f234aaa02f5325ce05670092ec753f7c907d80b6594fd81e66b3f6c5d2197ca55205ee12e532b1bc12dd67829cf2d3ffaf4b28bb83e736612d30765b37aa00be383d31dafcc26ba80bb8075da73e5d64ef808032c4c0fa2ddb82553817d5c56a161e004f7464e73de9c83dd2ac98f30f9cda70ac2d74bef6a602f8e08807542089ae790c8d2495db7dad927ea1e66bf0990940025254a05ee0dc93ee42812dccafab5cf90644e2723bdc3b279ba6704644c92a900bd4b0bb02f27624b947be34bd93a6204e44fc8799ae5ddfba9f5bab51817b8417cfee8344b71f31390b3d1bc4eec84fc0f9cd128a3e7befacaa202f8e4d6ac887f89ae2ad6bcf7e0e7ae298fffc200c8593276ef5f27d4205f58596e2a82013dc2e968736b9a189ff1ec003e734680a048c3cf5a800be3927b8192f826b80f01f6bbf3a1fffe3b01880320b159b78ee26f4f817d61b99202b484f6f81b8faffe6eb692c7105106fae56040c50319e9e02fca3982ee0ff8a2ddcae753e91352ec38d810200c85961d2fc7038d3a05f585941d053f13db924c86bd97e17ed319c2441beb59602fe229e2a700bf29024a86cb028b6d67c095cc46545ee3105880322565f765ecc4d4d817d60f3bc3c2f04f6d10c1cf31a784c12c5d0e106fac7453822b524e9a02fca47ac536770a2d8e92268c7841607b8b02021b225a373314c115d3205fd0f71be470014daf6189f3c1e95e8db14c4c4509e2d9241ebc9f4a600c01acc00c06442ab59e1cb871d2faef3e270a88d5ee97ff6cf1f00d4b818127a94acccc8576aa019dc50137ff56c491711427b1427582a32c29603006a113baa828aad407f85a353787ffd8883221b232e34eba3e049d2a05fd092cbbc03a14da59f8925381ca383f0fc6c41bee308066b701dfa500bf27aa13db9f828b465e70c27a33bbb461d0e886c8c0279f412549349817f42a1c6beb7453682fbbce08adadaadc351f114276ce382b73631e9203006c18a188308aacf275e728be1ac5df860422357a85436ef8b1245220604a73714424415d9bde99cff49023c530ac8c4854c2488120547e6a400c10ee4a6b2c102cb32dcfcb643d9220a61313093f46401007b5495147818311e1ea20cfc5b65bf9c8a6ab725052c212812e7e779ea1d86a8b68e03080c6988f2f60baca4736cd9f9fd452b8385626a283f306e8e34d651a0613ea9320387d17d921e96f2454f7463305cb04b9fa96104e148bdea300c202c29d3d2d02eb1f5dcd4367dd09e1e0917093f4a8e42c29382a14581830fd2a386b945b634fcf7fcb4d928d4c0d301215405baa7c8726728a030434051e3e678b2c567d25dc01000d038106424fd284d2fd60fed9512060c4036cec18f16d886039aa927046cdf00cd048550cfb59cbc05a3a200c10ca859ed6622cb0be2095397db6d95dff1b893f4862cabc1aaee343818310de798ff245b60e077c8f0365d36cbf93912e7dd54a8c695c3ce86030811504cf1d38bac089686e6b238547b7e87826a250df9419b15f250a0614032f927bb617d7ea3d9dd80e677882fbcfc4ee9c859c7fff89c3a100c2fca4fac9e3e30af869d54529631a295f5208a11dda069b0348aa9418186f1e630c1784635e718892f81bdfea1be543148d01fcf141a6332282030fd6335a51300cabbabb0dfa0b28e10f7c08829ec9078db9ed1653502062391adff9c1819d74e8b89693d020d4af6d1c52340dccc163f32aca000c3f55f3ee07a832) else (if k < 50 then 0xd5956e550ef7d512272aa103e239b2c4a87520a57f816bcf1edbe389827aa8c5b18ee1467308e5042082e6e0087e4d7454efe02d9405abbd28f05353dbb9989b5267811c96881130cf94c53980d0b5fa05b5c59a5b4ef20aea53d8d9f14648522b9191c24098168dd7785356bf00b72170016ccf216d45878482f8ae987af20a384b62ba361bde891617d816f14af45bc0cc2fa81282a4963e14bfce3c47090261951ea8c55bcafa02dc853ee6f5fe05b4ee83002c5d4417d3c6e941130d96b3e6d5850d5f205b5c192038ea70ae9b56c9314e9bf7b578c934240981665692448f0be00b72170229d3a816d31ba71e28c7f6bf6f16a804b629ca2463b8c3357b816f1571adb3e242fa598f2681b866453ae28520902626888a7f3088af602dc84e79b54d005b49f53a5a614f9f5edc46aa1130e5c636a66358cdea05b5bc7b5bf7300ae9171339c1ff6863778795c20ba126b7a2e27c3bbd00b64dc4300d1c614d1df0273719a90f4f70cac83e24c32115e26ea6f79816bc78463c70a827a31fc1df9c08f2564e1459082e835ca7247600daf202d937949a1add05345030101ed62a115bc1eb61130dbd6062ef57585e205b5c098e45e2b0ae878d1074fce1e88df8297424095cea8e4b326e9bc00b72262246c50816d0a28804ee78dc67af02af04b61f3b1760cc9bdf77816f19d0efdcfc42fa0a6e5f631ab0a0eee005f090259ba9152d1548eee02dc887df6330485b40117b1b8129eaa67bf6c21130ead384e05fe51dda05b5ba5af9f2a10ae7daa7cb1584fc916b7d98c24095ce33eb633f3fbb00b7226286079ec16cf6642e8659319a31ef8b204b61be332830c81f575816f1b36a1485f42f9e2e6fcf606af0d00dec6709d6177d725205e87eea02dfe3aa50e20a0633b20bdaceee0653dbbced412d872110aec74523dd205bc6bcc4c0b240be73c93e2da4b6f4c73789ac24096bfc3d22026b1ba00b721fd37af21c16ce2a24542319f0abe6eeb604b61b77455209ec2b73816f1b64213e8682f9bb643740d47b36b5dd86d09d612724b7c3b9a82e602dfe5c8fbaf5d0633630833c611e27d2fba6da147fda3cea8eff841dca05c32a48f8d4cc0ce69e9135ccbbedbfcb739b82aa71a1b9d31cd0ecb900b8d1421c0f2c21accee276898eb705b6ee4b78589cf1f8d17e28e6b7181727ad16cacfac37993e5dddcdbf86aabdc4720aa9c7cb8e8cd266bae202e3447f32f8ce06b3140e09a193a1e73fb7eea147fe461574e30aeedc205c325ffbc00160ce600a260ee0f8c007b6e9e02aa71866cd6fb1b20b800b8d14dc1325521acbb2530f9724e50acedabd851ff984ef20db5f2d6f8170c951dd4ad143396c6d20921f259c8fdb07d0aa9c24613f4af188ede02e346d789dcf986b2c51ff4ec14bb67cfb56fc147fe6ede208e685b5ba05c324ea8334c70ce562cc2bb03cbdb70b69a002aa705af2e392289eb700b8d1cd2663b121aca76b1b57bf148a62ed0c1851ff9f213568985b96d8170c923556ec0c33944f999167f43cbe1d9c850aa9c0913d45c4760eda02e34791e4e06a86b2763c88916c8d1671b2f0e162710364e0dab7f7db205c9fe2057554b0de4c50c2bd12c485d4764a242df53cdcad430f599b600b9adaf67ea83a1cc93b42d95804d4de26c6c60589c520a9c4e4da8f6b81727f11d8b17003791d8dc6ecd04b85ecd888e0b7d4ec8fee822538ad602e6b6ed09dbba073227670ac375806b41b0720162717183fe9b1be8daa05c9fb2a6afe730de427665a91ff5e1ac35fa442aa72669e1b067c1cb500b8d0eba240e921ac7ffffd67f861efd86bcc98589c5203ea2c269bf6981727f123519b38378f626e9659cab6d6bd74950b7d48bcd93302e39ed202e6b989c7418b0731d89be7663cf7238fadf2e17ce0d94ab91bd3275a205d0ea3e5203c90ee389d6231390938fd35aa682df52b9fa9099ebb6b400b9ae2644dc04c1cc6c4eb89eb121337beb2ce0589c8298ccee0c3e96781727dc10a36f54378cec57588d35890c9d609e0b7d4a789e76852796ce02e6b8c976415f873189dd9148c0a4990dab74217cdfec5c5bf74ff559a05d0f0b165554e0ee2ec614edfcaa17beb55a902df52d61fa2fda599b300b9ae19e48b0ee1cc58a0fd660f847326ea8d285f37f79703bc860156581743c44da62ef43b8a76bd9eab190a1ccd4ca80b7d4c38a824937b12ca02e6b8056dc2ed87313b2c1a5fc9294fe5a8f5417cdfb448beb3f530d9205d0f23a782ff70ee24f0172207a14396f50aa83142ba6e5eabe95bdb200ba8e999346fc81ec44f5f0bec1947a9669ed6865d2d5f3a5ac3815d638175fee80420d703f88017bb24bbefe7d9d38b00c50afee5efb869a5ac602ea39d0dc214b07b0ec880bc96f01783da676617ce0dc558995b70b58a05d0ea13a908750ee1b1c2250f5a41117f4bad02df57ae5d8af3e992b100b9abf7a734c741cc314e947b9d28b9d6694da85f38338ad9cf398136181743a9dfe984403b858ca567f0ec9a293d24b70b7d60f0c7eeabb8aec202e6aee32a8b3a07309defb28b7525b52fa3f7417ce0a38bfb9463f4d8205d0eba6c2d2e60ee114973786fd639af346af02df58ae0754a7c749b000b9ab862c979cc1c else 0x6d6d2669e181aab567aa87c13789de6382a43950c400b3175c4a75a9e0cda8adb9f770eb0baf7529102a41d253350ffc21b878166fae498a86241bb476e19e2fd7981aaea02305b249e948d08e22170e02cf8f67e9b31303b67b02b3418cb66399d364c0c38ae42089447512e1a05a253f9fd395e07ecce539998630ebd4fa58a01a198c92867677e61c300b4b1436c4313a10d94d4466ee03846137489483783760bace0366a585816a3023d4450bc23b1fbcb3f7d173d96ee8c2c075a785bbff515df330a02d5fc5075da3a84b62ba1e9a775f123b5d0e5e0de0de50f9fc191b9e1205a8c03c6331f008ec2f960c12f90db28ba08c41d69dc99ae37f5a6ec200b57f334333da812d80fd2f511f59863df3e998378382f17794fdb0583816a2fd0a79dfd423af80f6dea6d34e758e7835075a7657c0d5b491a30602d5fd207868ea84b5dc4a30e2a84cfc65ce66c0de0e59653a8bd73ee0a05a8bd4c83af7808eb90eb7384b87e36bf9b8e41d69d7c074265b0c2c100b57f529b6800812d6d28918295e0559b7349e03783a68fd317f830981816a2ee9fc0bb5823ad0678321e1f1c3dee643c075a75883a2756ea870202d5fd7495fb2f04b58cfcca838f0425f1cbe7a0f88e86cda5c63ea5e0205af3bd0fc7b2709eaf257f7555e55868f968fc1d69e18823458bf31c000b57f12d7633f412))))))
def word (a j : Nat) : Nat := ((wordBlock ((if a < 2 then (if a < 1 then 0x0 else 0xc) else (if a < 3 then 0x19 else 0x26)) + j / 64)) >>> (235 * (j % 64))) % (2^235)
structure State where
  m : Int
  h : Int
  dh : Int
  t : Int
  dt : Int
  s : Int
  deriving DecidableEq
def state (a i : Nat) : State :=
  let u := word a i
  ⟨((u >>> 0) % 2^9 : Nat) + (-382 : Int), ((u >>> 9) % 2^57 : Nat) + (-17283599089723491 : Int), ((u >>> 66) % 2^10 : Nat) + (0 : Int), ((u >>> 76) % 2^70 : Nat) + (-692294320968188151879 : Int), ((u >>> 146) % 2^20 : Nat) + (0 : Int), ((u >>> 166) % 2^69 : Nat) + (0 : Int)⟩

def beta (a : ℕ) : ℤ :=
  if a = 1 then 611416 else if a = 3 then 611412 else if a = 5 then 611411 else 611408

def PP : ℤ := 2^56
def C : ℤ := 86822723
def DD : ℤ := C*PP*PP

structure Agg where
  m : ℤ
  h0 : ℤ
  h1 : ℤ
  t0 : ℤ
  t1 : ℤ
  num : ℤ
  absLog : ℤ

def part (a t inv d : ℕ) (l0 l1 : ℤ) (v : Agg) : Agg :=
  let k := rank (t/2) ((d+8-t)/8)
  let w := state (t/2) k
  let b := beta ((a*inv) % 8)
  ⟨v.m+w.m,v.h0+min ((l0-PP)*w.h) ((l1-PP)*w.h),
   v.h1+max ((l0-PP)*(w.h+w.dh)) ((l1-PP)*(w.h+w.dh)),
   v.t0+b*w.t,v.t1+b*(w.t+w.dt),v.num+(k : ℤ),v.absLog+w.s⟩

def agg (a d : ℕ) (l0 l1 : ℤ) : Agg :=
  let v := part a 1 1 d l0 l1 ⟨0,0,0,0,0,0,0⟩
  let v := part a 3 3 d l0 l1 v
  let v := part a 5 5 d l0 l1 v
  part a 7 7 d l0 l1 v

def long (x a : ℕ) (l0 l1 : ℤ) : ℤ × ℤ :=
  let v := agg a (x/16000000) l0 l1
  let err := 88*((2*l1-1195298523793788101)*v.num-v.absLog)*C*PP
  let base := 3317760*16000000*v.m*PP*PP
  (3317760*(x : ℤ)*v.h0+base-err-v.t1*C*PP, 3317760*(x : ℤ)*v.h1+base+err-v.t0*C*PP)

end ModEightGridLongData

namespace ModEightGridLongAdapter
open ModEightGridBridge

def raw : Bounds := fun i c => ModEightGridLongData.long (xAt i) (residue c)
  (logHi i-2^29) (logHi i)

abbrev State8 := ModEightGridLongData.State

-- Class sums of one register snapshot. The two weighted sums are reduced to the
-- largest and the smallest value over the four residues.
structure Summary where
  m : ℤ
  h : ℤ
  pos : ℤ
  hd : ℤ
  neg : ℤ
  s : ℤ
  t1 : ℤ
  t0 : ℤ

def dot (b1 b2 b3 b4 v1 v2 v3 v4 : ℤ) : ℤ := b1*v1+b2*v2+b3*v3+b4*v4

def summary (w1 w2 w3 w4 : State8) : Summary :=
  let u1 := w1.t+w1.dt
  let u2 := w2.t+w2.dt
  let u3 := w3.t+w3.dt
  let u4 := w4.t+w4.dt
  Summary.mk (w1.m+w2.m+w3.m+w4.m) (w1.h+w2.h+w3.h+w4.h)
    (max w1.h 0+max w2.h 0+max w3.h 0+max w4.h 0)
    ((w1.h+w1.dh)+(w2.h+w2.dh)+(w3.h+w3.dh)+(w4.h+w4.dh))
    (min (w1.h+w1.dh) 0+min (w2.h+w2.dh) 0+min (w3.h+w3.dh) 0+min (w4.h+w4.dh) 0)
    (w1.s+w2.s+w3.s+w4.s)
    (max (max (dot 611416 611412 611411 611408 u1 u2 u3 u4) (dot 611412 611416 611408 611411 u1 u2 u3 u4))
      (max (dot 611411 611408 611416 611412 u1 u2 u3 u4) (dot 611408 611411 611412 611416 u1 u2 u3 u4)))
    (min (min (dot 611416 611412 611411 611408 w1.t w2.t w3.t w4.t) (dot 611412 611416 611408 611411 w1.t w2.t w3.t w4.t))
      (min (dot 611411 611408 611416 611412 w1.t w2.t w3.t w4.t) (dot 611408 611411 611412 611416 w1.t w2.t w3.t w4.t)))

def J (d t : ℕ) : ℕ := (d+8-t)/8

-- The WS2 decoding of one 235-bit register word.
def stOf (u : ℕ) : State8 :=
  ⟨((u >>> 0) % 2^9 : Nat) + (-382 : Int), ((u >>> 9) % 2^57 : Nat) + (-17283599089723491 : Int),
   ((u >>> 66) % 2^10 : Nat) + (0 : Int), ((u >>> 76) % 2^70 : Nat) + (-692294320968188151879 : Int),
   ((u >>> 146) % 2^20 : Nat) + (0 : Int), ((u >>> 166) % 2^69 : Nat) + (0 : Int)⟩

theorem state_eq (a i : ℕ) : ModEightGridLongData.state a i = stOf (ModEightGridLongData.word a i) := rfl

def partR (a inv k : ℕ) (w : State8) (l0 l1 : ℤ) (v : ModEightGridLongData.Agg) :
    ModEightGridLongData.Agg :=
  let b := ModEightGridLongData.beta ((a*inv) % 8)
  ⟨v.m+w.m,v.h0+min ((l0-ModEightGridLongData.PP)*w.h) ((l1-ModEightGridLongData.PP)*w.h),
   v.h1+max ((l0-ModEightGridLongData.PP)*(w.h+w.dh)) ((l1-ModEightGridLongData.PP)*(w.h+w.dh)),
   v.t0+b*w.t,v.t1+b*(w.t+w.dt),v.num+(k : ℤ),v.absLog+w.s⟩

theorem part_eq (a t inv d k : ℕ) (w : State8) (l0 l1 : ℤ) (v : ModEightGridLongData.Agg)
    (hk : ModEightGridLongData.rank (t/2) ((d+8-t)/8) = k) (hw : ModEightGridLongData.state (t/2) k = w) :
    ModEightGridLongData.part a t inv d l0 l1 v = partR a inv k w l0 l1 v := by
  unfold ModEightGridLongData.part partR
  simp only [hk,hw]

theorem agg_eq (a d k1 k2 k3 k4 : ℕ) (w1 w2 w3 w4 : State8) (l0 l1 : ℤ)
    (a1 : ModEightGridLongData.rank 0 (J d 1) = k1) (b1 : ModEightGridLongData.state 0 k1 = w1)
    (a2 : ModEightGridLongData.rank 1 (J d 3) = k2) (b2 : ModEightGridLongData.state 1 k2 = w2)
    (a3 : ModEightGridLongData.rank 2 (J d 5) = k3) (b3 : ModEightGridLongData.state 2 k3 = w3)
    (a4 : ModEightGridLongData.rank 3 (J d 7) = k4) (b4 : ModEightGridLongData.state 3 k4 = w4) :
    ModEightGridLongData.agg a d l0 l1 =
      partR a 7 k4 w4 l0 l1 (partR a 5 k3 w3 l0 l1 (partR a 3 k2 w2 l0 l1
        (partR a 1 k1 w1 l0 l1 ⟨0,0,0,0,0,0,0⟩))) := by
  show ModEightGridLongData.part a 7 7 d l0 l1 (ModEightGridLongData.part a 5 5 d l0 l1
    (ModEightGridLongData.part a 3 3 d l0 l1 (ModEightGridLongData.part a 1 1 d l0 l1
      ⟨0,0,0,0,0,0,0⟩))) = _
  rw [part_eq a 1 1 d k1 w1 l0 l1 _ a1 b1,part_eq a 3 3 d k2 w2 l0 l1 _ a2 b2,
    part_eq a 5 5 d k3 w3 l0 l1 _ a3 b3,part_eq a 7 7 d k4 w4 l0 l1 _ a4 b4]

theorem low_factor (l h : ℤ) :
    min ((l-2^29-ModEightGridLongData.PP)*h) ((l-ModEightGridLongData.PP)*h) =
    (l-ModEightGridLongData.PP)*h-2^29*max h 0 := by
  rw [sub_right_comm l,sub_mul,mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤2^29),mul_zero]
  simpa only [sub_zero] using min_sub_sub_left ((l-ModEightGridLongData.PP)*h) (2^29*h) 0

theorem high_factor (l h : ℤ) :
    max ((l-2^29-ModEightGridLongData.PP)*h) ((l-ModEightGridLongData.PP)*h) =
    (l-ModEightGridLongData.PP)*h-2^29*min h 0 := by
  rw [sub_right_comm l,sub_mul,mul_min_of_nonneg _ _ (by decide : (0:ℤ)≤2^29),mul_zero]
  simpa only [sub_zero] using max_sub_sub_left ((l-ModEightGridLongData.PP)*h) (2^29*h) 0

theorem fields (a k1 k2 k3 k4 : ℕ) (w1 w2 w3 w4 : State8) (L : ℤ) :
    let v := partR a 7 k4 w4 (L-2^29) L (partR a 5 k3 w3 (L-2^29) L
      (partR a 3 k2 w2 (L-2^29) L (partR a 1 k1 w1 (L-2^29) L ⟨0,0,0,0,0,0,0⟩)))
    let b := fun inv => ModEightGridLongData.beta ((a*inv) % 8)
    let sm := summary w1 w2 w3 w4
    v.m = sm.m ∧ v.h0 = (L-ModEightGridLongData.PP)*sm.h-2^29*sm.pos ∧
    v.h1 = (L-ModEightGridLongData.PP)*sm.hd-2^29*sm.neg ∧
    v.num = ((k1+k2+k3+k4 : ℕ) : ℤ) ∧ v.absLog = sm.s ∧
    v.t0 = dot (b 1) (b 3) (b 5) (b 7) w1.t w2.t w3.t w4.t ∧
    v.t1 = dot (b 1) (b 3) (b 5) (b 7) (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) := by
  simp only [partR,summary,low_factor,high_factor,dot]
  refine ⟨by ring,by ring,by ring,by push_cast; ring,by ring,by ring,by ring⟩

theorem t_bounds (c : Fin 4) (w1 w2 w3 w4 : State8) :
    let b := fun inv => ModEightGridLongData.beta ((residue c*inv) % 8)
    dot (b 1) (b 3) (b 5) (b 7) (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) ≤
      (summary w1 w2 w3 w4).t1 ∧
    (summary w1 w2 w3 w4).t0 ≤ dot (b 1) (b 3) (b 5) (b 7) w1.t w2.t w3.t w4.t := by
  fin_cases c
  · exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),le_trans (min_le_left _ _) (min_le_left _ _)⟩
  · exact ⟨le_trans (le_max_right _ _) (le_max_left _ _),le_trans (min_le_left _ _) (min_le_right _ _)⟩
  · exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),le_trans (min_le_right _ _) (min_le_left _ _)⟩
  · exact ⟨le_trans (le_max_right _ _) (le_max_right _ _),le_trans (min_le_right _ _) (min_le_right _ _)⟩

-- Natural-number form of the node test constants. Every field is computed once per
-- register change; the flag records that the two sums of h stay nonnegative.
structure Coef where
  e1 : ℕ
  e2 : ℕ
  e3p : ℕ
  e3n : ℕ
  f1 : ℕ
  f2 : ℕ
  f3p : ℕ
  f3n : ℕ
  g : ℕ
  ok : Bool

def fm (u : ℕ) : ℕ := (u >>> 0) % 2^9
def fh (u : ℕ) : ℕ := (u >>> 9) % 2^57
def fdh (u : ℕ) : ℕ := (u >>> 66) % 2^10
def ft (u : ℕ) : ℕ := (u >>> 76) % 2^70
def fdt (u : ℕ) : ℕ := (u >>> 146) % 2^20
def fs (u : ℕ) : ℕ := (u >>> 166) % 2^69

def dotN (b1 b2 b3 b4 v1 v2 v3 v4 : ℕ) : ℕ := b1*v1+b2*v2+b3*v3+b4*v4

def mkCoef (n H HD POS NEG M S T1 T0 : ℕ) : Coef :=
  ⟨3317760*(H-69134396358893964),1781208836997120*POS,
   (275628717205960155405333432019732251279360000000*M+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+10592481168616363172475941637840583442729782229336064)-
   (421160679890707117459349484126150879954862080000000+6256236527201468681289728*T1),
   (421160679890707117459349484126150879954862080000000+6256236527201468681289728*T1)-
   (275628717205960155405333432019732251279360000000*M+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+10592481168616363172475941637840583442729782229336064),
   3317760*(HD-69134396358893964),1781208836997120*NEG,
   (275628717205960155405333432019732251279360000000*M+10592481168616363172475941637840583442729782229336064)-
   (421160679890707117459349484126150879954862080000000+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6256236527201468681289728*T0),
   (421160679890707117459349484126150879954862080000000+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6256236527201468681289728*T0)-
   (275628717205960155405333432019732251279360000000*M+10592481168616363172475941637840583442729782229336064),
   1101097628787458487906992128*n,
   Nat.ble 69134396358893964 H && Nat.ble 69134396358893964 HD⟩

def sumH (u1 u2 u3 u4 : ℕ) : ℕ := fh u1+fh u2+fh u3+fh u4
def sumHD (u1 u2 u3 u4 : ℕ) : ℕ := (fh u1+fdh u1)+(fh u2+fdh u2)+(fh u3+fdh u3)+(fh u4+fdh u4)
def sumPos (u1 u2 u3 u4 : ℕ) : ℕ := (fh u1-17283599089723491)+(fh u2-17283599089723491)+
  (fh u3-17283599089723491)+(fh u4-17283599089723491)
def sumNeg (u1 u2 u3 u4 : ℕ) : ℕ := (17283599089723491-(fh u1+fdh u1))+(17283599089723491-(fh u2+fdh u2))+
  (17283599089723491-(fh u3+fdh u3))+(17283599089723491-(fh u4+fdh u4))
def sumM (u1 u2 u3 u4 : ℕ) : ℕ := fm u1+fm u2+fm u3+fm u4
def sumS (u1 u2 u3 u4 : ℕ) : ℕ := fs u1+fs u2+fs u3+fs u4
def topT (u1 u2 u3 u4 : ℕ) : ℕ :=
  let a1 := ft u1+fdt u1
  let a2 := ft u2+fdt u2
  let a3 := ft u3+fdt u3
  let a4 := ft u4+fdt u4
  max (max (dotN 611416 611412 611411 611408 a1 a2 a3 a4) (dotN 611412 611416 611408 611411 a1 a2 a3 a4))
    (max (dotN 611411 611408 611416 611412 a1 a2 a3 a4) (dotN 611408 611411 611412 611416 a1 a2 a3 a4))
def botT (u1 u2 u3 u4 : ℕ) : ℕ :=
  min (min (dotN 611416 611412 611411 611408 (ft u1) (ft u2) (ft u3) (ft u4))
      (dotN 611412 611416 611408 611411 (ft u1) (ft u2) (ft u3) (ft u4)))
    (min (dotN 611411 611408 611416 611412 (ft u1) (ft u2) (ft u3) (ft u4))
      (dotN 611408 611411 611412 611416 (ft u1) (ft u2) (ft u3) (ft u4)))

def coefN (n u1 u2 u3 u4 : ℕ) : Coef :=
  mkCoef n (sumH u1 u2 u3 u4) (sumHD u1 u2 u3 u4) (sumPos u1 u2 u3 u4) (sumNeg u1 u2 u3 u4)
    (sumM u1 u2 u3 u4) (sumS u1 u2 u3 u4) (topT u1 u2 u3 u4) (botT u1 u2 u3 u4)

theorem stOf_m (u : ℕ) : (stOf u).m = (fm u : ℤ)+(-382) := rfl
theorem stOf_h (u : ℕ) : (stOf u).h = (fh u : ℤ)+(-17283599089723491) := rfl
theorem stOf_dh (u : ℕ) : (stOf u).dh = (fdh u : ℤ)+0 := rfl
theorem stOf_t (u : ℕ) : (stOf u).t = (ft u : ℤ)+(-692294320968188151879) := rfl
theorem stOf_dt (u : ℕ) : (stOf u).dt = (fdt u : ℤ)+0 := rfl
theorem stOf_s (u : ℕ) : (stOf u).s = (fs u : ℤ)+0 := rfl

theorem pos_term (a : ℕ) : max ((a:ℤ)+(-17283599089723491)) 0 = ((a-17283599089723491 : ℕ) : ℤ) := by
  omega

theorem neg_term (a b : ℕ) :
    min ((a:ℤ)+(-17283599089723491)+((b:ℤ)+0)) 0 = -((17283599089723491-(a+b) : ℕ) : ℤ) := by
  omega

theorem diff_nat (a b : ℕ) : ((a-b : ℕ) : ℤ)-((b-a : ℕ) : ℤ) = (a:ℤ)-b := by
  omega

theorem dot_shift (b1 b2 b3 b4 v1 v2 v3 v4 : ℕ) (c : ℤ) :
    dot b1 b2 b3 b4 ((v1:ℤ)+c) ((v2:ℤ)+c) ((v3:ℤ)+c) ((v4:ℤ)+c) =
      (dotN b1 b2 b3 b4 v1 v2 v3 v4 : ℤ)+(b1+b2+b3+b4)*c := by
  unfold dot dotN
  push_cast
  ring

theorem mkCoef_spec (n H HD POS NEG M S T1 T0 : ℕ) (ok : (mkCoef n H HD POS NEG M S T1 T0).ok = true) :
    let f := mkCoef n H HD POS NEG M S T1 T0
    (f.e1 : ℤ) = 3317760*((H:ℤ)-69134396358893964) ∧ (f.e2 : ℤ) = 1781208836997120*(POS:ℤ) ∧
    (f.e3p : ℤ)-f.e3n = 275628717205960155405333432019732251279360000000*(M:ℤ)+
      658070185121244803644920328851524844953534464*(n:ℤ)+550548814393729243953496064*(S:ℤ)+
      10592481168616363172475941637840583442729782229336064-
      421160679890707117459349484126150879954862080000000-6256236527201468681289728*(T1:ℤ) ∧
    (f.f1 : ℤ) = 3317760*((HD:ℤ)-69134396358893964) ∧ (f.f2 : ℤ) = 1781208836997120*(NEG:ℤ) ∧
    (f.f3p : ℤ)-f.f3n = 275628717205960155405333432019732251279360000000*(M:ℤ)+
      10592481168616363172475941637840583442729782229336064-
      421160679890707117459349484126150879954862080000000-
      658070185121244803644920328851524844953534464*(n:ℤ)-550548814393729243953496064*(S:ℤ)-
      6256236527201468681289728*(T0:ℤ) ∧
    (f.g : ℤ) = 1101097628787458487906992128*(n:ℤ) := by
  have hok : (mkCoef n H HD POS NEG M S T1 T0).ok =
      (Nat.ble 69134396358893964 H && Nat.ble 69134396358893964 HD) := rfl
  rw [hok,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at ok
  intro f
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · show ((3317760*(H-69134396358893964) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub ok.1]
    ring
  · show ((1781208836997120*POS : ℕ) : ℤ) = _
    push_cast
    ring
  · show (((_:ℕ)-(_:ℕ) : ℕ) : ℤ)-(((_:ℕ)-(_:ℕ) : ℕ) : ℤ) = _
    rw [diff_nat]
    push_cast
    ring
  · show ((3317760*(HD-69134396358893964) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub ok.2]
    ring
  · show ((1781208836997120*NEG : ℕ) : ℤ) = _
    push_cast
    ring
  · show (((_:ℕ)-(_:ℕ) : ℕ) : ℤ)-(((_:ℕ)-(_:ℕ) : ℕ) : ℤ) = _
    rw [diff_nat]
    push_cast
    ring
  · show ((1101097628787458487906992128*n : ℕ) : ℤ) = _
    push_cast
    ring

theorem summary_m (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).m = w1.m+w2.m+w3.m+w4.m := rfl
theorem summary_h (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).h = w1.h+w2.h+w3.h+w4.h := rfl
theorem summary_pos (w1 w2 w3 w4 : State8) :
    (summary w1 w2 w3 w4).pos = max w1.h 0+max w2.h 0+max w3.h 0+max w4.h 0 := rfl
theorem summary_hd (w1 w2 w3 w4 : State8) :
    (summary w1 w2 w3 w4).hd = (w1.h+w1.dh)+(w2.h+w2.dh)+(w3.h+w3.dh)+(w4.h+w4.dh) := rfl
theorem summary_neg (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).neg =
    min (w1.h+w1.dh) 0+min (w2.h+w2.dh) 0+min (w3.h+w3.dh) 0+min (w4.h+w4.dh) 0 := rfl
theorem summary_s (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).s = w1.s+w2.s+w3.s+w4.s := rfl
theorem summary_t1 (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).t1 =
    max (max (dot 611416 611412 611411 611408 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt))
      (dot 611412 611416 611408 611411 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt)))
    (max (dot 611411 611408 611416 611412 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt))
      (dot 611408 611411 611412 611416 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt))) := rfl
theorem summary_t0 (w1 w2 w3 w4 : State8) : (summary w1 w2 w3 w4).t0 =
    min (min (dot 611416 611412 611411 611408 w1.t w2.t w3.t w4.t) (dot 611412 611416 611408 611411 w1.t w2.t w3.t w4.t))
    (min (dot 611411 611408 611416 611412 w1.t w2.t w3.t w4.t) (dot 611408 611411 611412 611416 w1.t w2.t w3.t w4.t)) := rfl

theorem tdt_eq (u : ℕ) : (stOf u).t+(stOf u).dt = ((ft u+fdt u : ℕ) : ℤ)+(-692294320968188151879) := by
  rw [stOf_t,stOf_dt]
  push_cast
  ring

theorem doff (p q r t : ℤ) (P Q R T : ℕ) (hp : (P:ℤ) = p) (hq : (Q:ℤ) = q) (hr : (R:ℤ) = r)
    (ht : (T:ℤ) = t) (hs : p+q+r+t = 2445647) (v1 v2 v3 v4 : ℕ) :
    dot p q r t ((v1:ℤ)+(-692294320968188151879)) ((v2:ℤ)+(-692294320968188151879))
      ((v3:ℤ)+(-692294320968188151879)) ((v4:ℤ)+(-692294320968188151879)) =
    ((dotN P Q R T v1 v2 v3 v4 : ℕ) : ℤ)-692294320968188151879*2445647 := by
  subst hp hq hr ht
  rw [← hs]
  unfold dot dotN
  push_cast
  ring

theorem summary_spec (u1 u2 u3 u4 : ℕ) :
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).m = (sumM u1 u2 u3 u4 : ℤ)-1528 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).h = (sumH u1 u2 u3 u4 : ℤ)-69134396358893964 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).pos = (sumPos u1 u2 u3 u4 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).hd = (sumHD u1 u2 u3 u4 : ℤ)-69134396358893964 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).neg = -(sumNeg u1 u2 u3 u4 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).s = (sumS u1 u2 u3 u4 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).t1 = (topT u1 u2 u3 u4 : ℤ)-692294320968188151879*2445647 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4)).t0 = (botT u1 u2 u3 u4 : ℤ)-692294320968188151879*2445647 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [summary_m,stOf_m,stOf_m,stOf_m,stOf_m]
    unfold sumM
    push_cast
    ring
  · rw [summary_h,stOf_h,stOf_h,stOf_h,stOf_h]
    unfold sumH
    push_cast
    ring
  · rw [summary_pos,stOf_h,stOf_h,stOf_h,stOf_h,pos_term,pos_term,pos_term,pos_term]
    unfold sumPos
    push_cast
    ring
  · rw [summary_hd,stOf_h,stOf_h,stOf_h,stOf_h,stOf_dh,stOf_dh,stOf_dh,stOf_dh]
    unfold sumHD
    push_cast
    ring
  · rw [summary_neg,stOf_h,stOf_h,stOf_h,stOf_h,stOf_dh,stOf_dh,stOf_dh,stOf_dh,
      neg_term,neg_term,neg_term,neg_term]
    unfold sumNeg
    push_cast
    ring
  · rw [summary_s,stOf_s,stOf_s,stOf_s,stOf_s]
    unfold sumS
    push_cast
    ring
  · rw [summary_t1,tdt_eq,tdt_eq,tdt_eq,tdt_eq]
    have e0 := doff 611416 611412 611411 611408 611416 611412 611411 611408 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4)
    have e1 := doff 611412 611416 611408 611411 611412 611416 611408 611411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4)
    have e2 := doff 611411 611408 611416 611412 611411 611408 611416 611412 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4)
    have e3 := doff 611408 611411 611412 611416 611408 611411 611412 611416 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4)
    rw [e0,e1,e2,e3,max_sub_sub_right,max_sub_sub_right,max_sub_sub_right]
    simp only [topT]
    push_cast [Nat.cast_max]
    rfl
  · rw [summary_t0,stOf_t,stOf_t,stOf_t,stOf_t]
    have e0 := doff 611416 611412 611411 611408 611416 611412 611411 611408 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1) (ft u2) (ft u3) (ft u4)
    have e1 := doff 611412 611416 611408 611411 611412 611416 611408 611411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1) (ft u2) (ft u3) (ft u4)
    have e2 := doff 611411 611408 611416 611412 611411 611408 611416 611412 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1) (ft u2) (ft u3) (ft u4)
    have e3 := doff 611408 611411 611412 611416 611408 611411 611412 611416 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ft u1) (ft u2) (ft u3) (ft u4)
    rw [e0,e1,e2,e3,min_sub_sub_right,min_sub_sub_right,min_sub_sub_right]
    simp only [botT]
    push_cast [Nat.cast_min]
    rfl

structure Reg where
  d : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  u4 : ℕ
  cf : Coef

def ksum (k1 k2 k3 k4 : ℕ) : ℕ := Nat.add (Nat.add k1 k2) (Nat.add k3 k4)

def RegInv (r : Reg) : Prop :=
  r.d ≤ 20550 ∧
  ModEightGridLongData.rank 0 (J r.d 1) = r.k1 ∧ ModEightGridLongData.word 0 r.k1 = r.u1 ∧
  ModEightGridLongData.rank 1 (J r.d 3) = r.k2 ∧ ModEightGridLongData.word 1 r.k2 = r.u2 ∧
  ModEightGridLongData.rank 2 (J r.d 5) = r.k3 ∧ ModEightGridLongData.word 2 r.k3 = r.u3 ∧
  ModEightGridLongData.rank 3 (J r.d 7) = r.k4 ∧ ModEightGridLongData.word 3 r.k4 = r.u4 ∧
  r.cf = coefN (ksum r.k1 r.k2 r.k3 r.k4) r.u1 r.u2 r.u3 r.u4

def regAt (D : ℕ) : Reg :=
  let k1 := ModEightGridLongData.rank 0 (J D 1)
  let k2 := ModEightGridLongData.rank 1 (J D 3)
  let k3 := ModEightGridLongData.rank 2 (J D 5)
  let k4 := ModEightGridLongData.rank 3 (J D 7)
  let u1 := ModEightGridLongData.word 0 k1
  let u2 := ModEightGridLongData.word 1 k2
  let u3 := ModEightGridLongData.word 2 k3
  let u4 := ModEightGridLongData.word 3 k4
  Reg.mk D k1 k2 k3 k4 u1 u2 u3 u4 (coefN (ksum k1 k2 k3 k4) u1 u2 u3 u4)

theorem regAt_inv {D : ℕ} (h : D ≤ 20550) : RegInv (regAt D) :=
  ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Read the four ranks once when the quotient changes. Reuse the decoded
-- words and coefficients throughout a run with the same four ranks.
def adv (D : ℕ) (r : Reg) : Reg :=
  if D = r.d then r else
  let k1 := ModEightGridLongData.rank 0 (J D 1)
  let k2 := ModEightGridLongData.rank 1 (J D 3)
  let k3 := ModEightGridLongData.rank 2 (J D 5)
  let k4 := ModEightGridLongData.rank 3 (J D 7)
  if (k1 == r.k1 && k2 == r.k2 && k3 == r.k3 && k4 == r.k4) then
    {r with d := D}
  else regAt D

theorem adv_inv {r : Reg} (h : RegInv r) {D : ℕ} (cap : D ≤ 20550) :
    RegInv (adv D r) := by
  unfold adv
  split
  · exact h
  · dsimp only
    split
    · rename_i eq
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      obtain ⟨_,_,w1,_,w2,_,w3,_,w4,cf⟩ := h
      simp only [RegInv]
      exact ⟨cap,eq.1.1.1,w1,eq.1.1.2,w2,eq.1.2,w3,eq.2,w4,cf⟩
    · exact regAt_inv cap

theorem dd_eq : DD = 450809351882339525044650179844393201041408 := by norm_num [DD]

-- The node test in natural numbers; f carries the signed constants split by sign.
def nodeOk (x l cen : ℕ) (f : Coef) : Bool :=
  let xl := x*(l-72057594037927936)
  let rad := x/43573+1
  let cD := cen*450809351882339525044650179844393201041408
  let rD := rad*450809351882339525044650179844393201041408
  let lg := l*f.g
  f.ok && Nat.ble (cD+x*f.e2+(lg+f.e3n)) (rD+xl*f.e1+f.e3p) &&
    Nat.ble (xl*f.f1+x*f.f2+(lg+f.f3p)) (cD+rD+f.f3n)

def nodeOkR (x l cen : ℕ) (f : Coef) : Bool :=
  let xl := Nat.mul x (Nat.sub l 72057594037927936)
  let rad := Nat.add (Nat.div x 43573) 1
  let cD := Nat.mul cen 450809351882339525044650179844393201041408
  let rD := Nat.mul rad 450809351882339525044650179844393201041408
  let lg := Nat.mul l f.g
  f.ok && Nat.ble (Nat.add (Nat.add cD (Nat.mul x f.e2)) (Nat.add lg f.e3n))
      (Nat.add (Nat.add rD (Nat.mul xl f.e1)) f.e3p) &&
    Nat.ble (Nat.add (Nat.add (Nat.mul xl f.f1) (Nat.mul x f.f2)) (Nat.add lg f.f3p))
      (Nat.add (Nat.add cD rD) f.f3n)

theorem nodeOkR_eq : nodeOkR = nodeOk := rfl

theorem low_nat2 {x l cen e1 e2 e3p e3n g : ℕ} {E1 E2 E3 : ℤ} (hl : 72057594037927936 ≤ l)
    (q1 : (e1:ℤ) = E1) (q2 : (e2:ℤ) = E2) (q3 : (e3p:ℤ)-e3n = E3)
    (o : cen*450809351882339525044650179844393201041408+x*e2+(l*g+e3n) ≤
      (x/43573+1)*450809351882339525044650179844393201041408+x*(l-72057594037927936)*e1+e3p) :
    ((cen:ℤ)-(((x/43573:ℕ):ℤ)+1))*DD ≤ (x:ℤ)*((l:ℤ)-72057594037927936)*E1-x*E2-l*g+E3 := by
  generalize x/43573 = q at o ⊢
  have z : ((cen*450809351882339525044650179844393201041408+x*e2+(l*g+e3n) : ℕ) : ℤ) ≤
      (((q+1)*450809351882339525044650179844393201041408+x*(l-72057594037927936)*e1+e3p : ℕ) : ℤ) := by
    exact_mod_cast o
  push_cast [Nat.cast_sub hl] at z
  rw [q1,q2] at z
  rw [dd_eq,← q3]
  linarith

theorem high_nat2 {x l cen f1 f2 f3p f3n g : ℕ} {F1 F2 F3 : ℤ} (hl : 72057594037927936 ≤ l)
    (q1 : (f1:ℤ) = F1) (q2 : (f2:ℤ) = F2) (q3 : (f3p:ℤ)-f3n = F3)
    (o : x*(l-72057594037927936)*f1+x*f2+(l*g+f3p) ≤
      cen*450809351882339525044650179844393201041408+(x/43573+1)*450809351882339525044650179844393201041408+f3n) :
    (x:ℤ)*((l:ℤ)-72057594037927936)*F1+x*F2+l*g+F3 ≤ ((cen:ℤ)+(((x/43573:ℕ):ℤ)+1))*DD := by
  generalize x/43573 = q at o ⊢
  have z : ((x*(l-72057594037927936)*f1+x*f2+(l*g+f3p) : ℕ) : ℤ) ≤
      ((cen*450809351882339525044650179844393201041408+(q+1)*450809351882339525044650179844393201041408+f3n : ℕ) : ℤ) := by
    exact_mod_cast o
  push_cast [Nat.cast_sub hl] at z
  rw [q1,q2] at z
  rw [dd_eq,← q3]
  linarith

theorem node_sound {x l cen : ℕ} {r : Reg} (inv : RegInv r) (hd : r.d = x/16000000)
    (hl : 72057594037927936 ≤ l) (ok : nodeOk x l cen r.cf = true) (c : Fin 4) :
    ((cen:ℤ)-(((x/43573:ℕ):ℤ)+1))*DD ≤
        (ModEightGridLongData.long x (residue c) ((l:ℤ)-2^29) l).1 ∧
      (ModEightGridLongData.long x (residue c) ((l:ℤ)-2^29) l).2 ≤
        ((cen:ℤ)+(((x/43573:ℕ):ℤ)+1))*DD := by
  obtain ⟨_,a1,b1,a2,b2,a3,b3,a4,b4,hcf⟩ := inv
  have s1 : ModEightGridLongData.state 0 r.k1 = stOf r.u1 := by rw [state_eq,b1]
  have s2 : ModEightGridLongData.state 1 r.k2 = stOf r.u2 := by rw [state_eq,b2]
  have s3 : ModEightGridLongData.state 2 r.k3 = stOf r.u3 := by rw [state_eq,b3]
  have s4 : ModEightGridLongData.state 3 r.k4 = stOf r.u4 := by rw [state_eq,b4]
  have ae := agg_eq (residue c) r.d r.k1 r.k2 r.k3 r.k4 _ _ _ _ ((l:ℤ)-2^29) l a1 s1 a2 s2 a3 s3 a4 s4
  rw [hd] at ae
  obtain ⟨fm,fh0,fh1,fnum,fs,ft0,ft1⟩ :=
    fields (residue c) r.k1 r.k2 r.k3 r.k4 (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4) l
  obtain ⟨tb1,tb0⟩ := t_bounds c (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4)
  obtain ⟨sm_m,sm_h,sm_pos,sm_hd,sm_neg,sm_s,sm_t1,sm_t0⟩ := summary_spec r.u1 r.u2 r.u3 r.u4
  have hok : nodeOk x l cen r.cf = (r.cf.ok && Nat.ble (cen*450809351882339525044650179844393201041408+
      x*r.cf.e2+(l*r.cf.g+r.cf.e3n)) ((x/43573+1)*450809351882339525044650179844393201041408+
      x*(l-72057594037927936)*r.cf.e1+r.cf.e3p) && Nat.ble (x*(l-72057594037927936)*r.cf.f1+
      x*r.cf.f2+(l*r.cf.g+r.cf.f3p)) (cen*450809351882339525044650179844393201041408+
      (x/43573+1)*450809351882339525044650179844393201041408+r.cf.f3n)) := rfl
  rw [hok,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at ok
  obtain ⟨⟨okf,o1⟩,o2⟩ := ok
  rw [hcf] at okf o1 o2
  unfold coefN at okf o1 o2
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := mkCoef_spec _ _ _ _ _ _ _ _ _ okf
  have L1 := low_nat2 hl q1 q2 q3 o1
  have H1 := high_nat2 hl q4 q5 q6 o2
  rw [q7] at L1 H1
  generalize summary (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4) = sm at *
  have hk : ((ksum r.k1 r.k2 r.k3 r.k4 : ℕ) : ℤ) = ((r.k1+r.k2+r.k3+r.k4 : ℕ) : ℤ) := by
    unfold ksum
    simp only [Nat.add_eq]
    push_cast
    ring
  rw [hk] at L1 H1
  unfold ModEightGridLongData.long
  rw [ae]
  dsimp only at fm fh0 fh1 fnum fs ft0 ft1 tb1 tb0 ⊢
  rw [fm,fh0,fh1,fnum,fs]
  rw [← ft1] at tb1
  rw [← ft0] at tb0
  have cp : (0:ℤ) < ModEightGridLongData.C*ModEightGridLongData.PP := by
    unfold ModEightGridLongData.C ModEightGridLongData.PP; norm_num
  have m1 := mul_le_mul_of_nonneg_right tb1 cp.le
  have m0 := mul_le_mul_of_nonneg_right tb0 cp.le
  rw [sm_t1] at m1
  rw [sm_t0] at m0
  rw [sm_m,sm_h,sm_pos,sm_hd,sm_neg,sm_s]
  generalize ((r.k1+r.k2+r.k3+r.k4 : ℕ) : ℤ) = n at *
  simp only [ModEightGridLongData.C,ModEightGridLongData.PP] at m1 m0 ⊢
  constructor
  · linarith
  · linarith

theorem logN_big (i : ℕ) : 72057594037927936 ≤ logN i := by
  unfold logN j
  have : 1 ≤ 512*(11955180+16*i)+257 := by omega
  calc 72057594037927936 = 1*2^28*2^28 := by norm_num
    _ ≤ (512*(11955180+16*i)+257)*2^28 := by
      apply Nat.mul_le_mul_right
      nlinarith

def logL (i : ℕ) : ℕ := Nat.add 1643107496757297152 (Nat.mul 2199023255552 i)

theorem logL_eq (i : ℕ) : logL i = logN i := by
  unfold logL logN j
  simp only [Nat.add_eq,Nat.mul_eq]
  ring

def longF (i : ℕ) (g : Geo) (r : Reg) : Reg × Bool :=
  let x := xOfR g.A (jmodR i)
  let D := Nat.div x 16000000
  let r := adv D r
  (r,Nat.beq r.d D && Nat.ble D 20550 && nodeOkR x (logL i) (cOf i g.c0 g.c1) r.cf)

theorem longF_sound (i : ℕ) (g : Geo) (r : Reg) (hg : GeoInv g) (go : geoOk i g = true)
    (hi : i ≤ 121767) (hr : RegInv r) (ok : (longF i g r).2 = true) :
    RegInv (longF i g r).1 ∧
      ∀ c, (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2 := by
  have hx := geoX_eq hg go hi
  have hc := geoC_eq hg go
  have dv (a : ℕ) : Nat.div a 16000000 = a/16000000 := rfl
  simp only [longF,jmodR_eq,xOfR_eq,nodeOkR_eq,dv,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok ⊢
  rw [hx] at ok ⊢
  obtain ⟨⟨hd,hD⟩,hn⟩ := ok
  have inv := adv_inv hr hD
  refine ⟨inv,fun c => ?_⟩
  rw [logL_eq] at hn
  have ns := node_sound inv hd (logN_big i) hn c
  rw [hc] at ns
  simp only [longBounds,raw,longRad,logHi_nat]
  exact ns

def longInit (i : ℕ) : Reg := regAt (xAt i / 16000000)

def longTile (T : ℕ) : Bool :=
  (wrun longF 10 (1024*T) (Walk.mk (geoInit (1024*T)) (longInit (1024*T)) true)).ok

theorem init_cap {i : ℕ} (h : i ≤ 121767) : xAt i / 16000000 ≤ 20550 := by
  have last := node_le_last h
  rw [kLast.down] at last
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t0 : PLift (longTile 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t1 : PLift (longTile 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t2 : PLift (longTile 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t3 : PLift (longTile 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t4 : PLift (longTile 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t5 : PLift (longTile 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t6 : PLift (longTile 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t7 : PLift (longTile 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t8 : PLift (longTile 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t9 : PLift (longTile 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t10 : PLift (longTile 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t11 : PLift (longTile 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t12 : PLift (longTile 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t13 : PLift (longTile 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t14 : PLift (longTile 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t15 : PLift (longTile 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t16 : PLift (longTile 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t17 : PLift (longTile 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t18 : PLift (longTile 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t19 : PLift (longTile 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t20 : PLift (longTile 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t21 : PLift (longTile 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t22 : PLift (longTile 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t23 : PLift (longTile 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t24 : PLift (longTile 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t25 : PLift (longTile 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t26 : PLift (longTile 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t27 : PLift (longTile 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t28 : PLift (longTile 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t29 : PLift (longTile 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t30 : PLift (longTile 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t31 : PLift (longTile 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t32 : PLift (longTile 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t33 : PLift (longTile 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t34 : PLift (longTile 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t35 : PLift (longTile 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t36 : PLift (longTile 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t37 : PLift (longTile 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t38 : PLift (longTile 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t39 : PLift (longTile 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t40 : PLift (longTile 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t41 : PLift (longTile 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t42 : PLift (longTile 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t43 : PLift (longTile 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t44 : PLift (longTile 44=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t45 : PLift (longTile 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t46 : PLift (longTile 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t47 : PLift (longTile 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t48 : PLift (longTile 48=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t49 : PLift (longTile 49=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t50 : PLift (longTile 50=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t51 : PLift (longTile 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t52 : PLift (longTile 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t53 : PLift (longTile 53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t54 : PLift (longTile 54=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t55 : PLift (longTile 55=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t56 : PLift (longTile 56=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t57 : PLift (longTile 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t58 : PLift (longTile 58=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t59 : PLift (longTile 59=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t60 : PLift (longTile 60=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t61 : PLift (longTile 61=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t62 : PLift (longTile 62=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t63 : PLift (longTile 63=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t64 : PLift (longTile 64=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t65 : PLift (longTile 65=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t66 : PLift (longTile 66=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t67 : PLift (longTile 67=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t68 : PLift (longTile 68=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t69 : PLift (longTile 69=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t70 : PLift (longTile 70=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t71 : PLift (longTile 71=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t72 : PLift (longTile 72=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t73 : PLift (longTile 73=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t74 : PLift (longTile 74=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t75 : PLift (longTile 75=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t76 : PLift (longTile 76=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t77 : PLift (longTile 77=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t78 : PLift (longTile 78=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t79 : PLift (longTile 79=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t80 : PLift (longTile 80=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t81 : PLift (longTile 81=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t82 : PLift (longTile 82=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t83 : PLift (longTile 83=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t84 : PLift (longTile 84=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t85 : PLift (longTile 85=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t86 : PLift (longTile 86=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t87 : PLift (longTile 87=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t88 : PLift (longTile 88=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t89 : PLift (longTile 89=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t90 : PLift (longTile 90=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t91 : PLift (longTile 91=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t92 : PLift (longTile 92=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t93 : PLift (longTile 93=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t94 : PLift (longTile 94=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t95 : PLift (longTile 95=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t96 : PLift (longTile 96=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t97 : PLift (longTile 97=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t98 : PLift (longTile 98=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t99 : PLift (longTile 99=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t100 : PLift (longTile 100=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t101 : PLift (longTile 101=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t102 : PLift (longTile 102=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t103 : PLift (longTile 103=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t104 : PLift (longTile 104=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t105 : PLift (longTile 105=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t106 : PLift (longTile 106=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t107 : PLift (longTile 107=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t108 : PLift (longTile 108=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t109 : PLift (longTile 109=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t110 : PLift (longTile 110=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t111 : PLift (longTile 111=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t112 : PLift (longTile 112=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t113 : PLift (longTile 113=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t114 : PLift (longTile 114=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t115 : PLift (longTile 115=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t116 : PLift (longTile 116=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t117 : PLift (longTile 117=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t118 : PLift (longTile 118=true) := ⟨by decide +kernel⟩
theorem long_tiles (T : ℕ) (hT : T < 119) : longTile T = true := by
  interval_cases T
  exacts [t0.down,t1.down,t2.down,t3.down,t4.down,t5.down,t6.down,t7.down,t8.down,t9.down,t10.down,t11.down,t12.down,t13.down,t14.down,t15.down,t16.down,t17.down,t18.down,t19.down,t20.down,t21.down,t22.down,t23.down,t24.down,t25.down,t26.down,t27.down,t28.down,t29.down,t30.down,t31.down,t32.down,t33.down,t34.down,t35.down,t36.down,t37.down,t38.down,t39.down,t40.down,t41.down,t42.down,t43.down,t44.down,t45.down,t46.down,t47.down,t48.down,t49.down,t50.down,t51.down,t52.down,t53.down,t54.down,t55.down,t56.down,t57.down,t58.down,t59.down,t60.down,t61.down,t62.down,t63.down,t64.down,t65.down,t66.down,t67.down,t68.down,t69.down,t70.down,t71.down,t72.down,t73.down,t74.down,t75.down,t76.down,t77.down,t78.down,t79.down,t80.down,t81.down,t82.down,t83.down,t84.down,t85.down,t86.down,t87.down,t88.down,t89.down,t90.down,t91.down,t92.down,t93.down,t94.down,t95.down,t96.down,t97.down,t98.down,t99.down,t100.down,t101.down,t102.down,t103.down,t104.down,t105.down,t106.down,t107.down,t108.down,t109.down,t110.down,t111.down,t112.down,t113.down,t114.down,t115.down,t116.down,t117.down,t118.down]

theorem long_within (i : ℕ) (hi : i ≤ 121767) (c : Fin 4) :
    (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2 :=
  walk_all longF RegInv
    (fun i => ∀ c, (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2)
    longF_sound longInit (fun _ _ => regAt_inv (init_cap (by omega))) long_tiles i hi c

theorem long_input (raw_semantics : LongInput raw) : LongInput longBounds := by
  intro i hi c
  have h := long_within i hi c
  exact ⟨(Int.cast_le.mpr h.1).trans (raw_semantics i hi c).1,
    (raw_semantics i hi c).2.trans (Int.cast_le.mpr h.2)⟩

-- This is the long-term producer's contract before specialization to grid nodes.
theorem long_input_of_envelope
    (envelope : ∀ (c : Fin 4) (x : ℕ) (l0 l1 : ℤ), 3 ≤ x → x / 16000000 ≤ 20550 →
      (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ) →
      let b := ModEightGridLongData.long x (residue c) l0 l1
      let v := (DD:ℝ) * ∑ n ∈ Finset.range (x+1) with n % 8 = residue c,
        ModThreeLogLargeSum.contribution 16000000 n
      (b.1:ℝ) ≤ v ∧ v ≤ (b.2:ℝ)) : LongInput longBounds := by
  apply long_input
  intro i hi c
  have hn := (domain i hi).1
  have logPair := logs i hi
  rw [logHi_eq] at logPair
  have logInterval :
      ((logHi i-2^29:ℤ):ℝ) ≤ (2:ℝ)^56 * Real.log (xAt i) ∧
      (2:ℝ)^56 * Real.log (xAt i) ≤ (logHi i:ℝ) := by
    unfold logHi
    push_cast
    constructor <;> linarith only [logPair.1,logPair.2]
  have hc : residue c < 8 := by fin_cases c <;> decide
  simpa only [raw, prefixMass, Nat.mod_eq_of_lt hc, ModThreeLogMass.largeMass,
    ModThreeLogLargeSum.contribution] using
    envelope c (xAt i) _ _ (by omega) (init_cap hi) logInterval

end ModEightGridLongAdapter
end

-- Register checks for the modulus 8 (namespace ModEightLongRegister): Moebius bits, rounded
-- logarithms, the update rule and 161 scan certificates that tie the rank and state tables
-- of ModEightGridLongData to the Moebius function (written by py/layout8.py).
namespace ModEightLongRegister
noncomputable def positives : Nat := 0xa20000200020000a00000208020000000000000020008800000020808008000000220020000200008000008200000000000000220800000208008000000000020000008020800200000000200000000800000020000000008008000000800820020200000820000220000808020000000000000808000200000800000000200800208008008000800808200000000000008200000220200000820000020200000020028000200200000000000000208800800020020208000000000000200800000028020000200800000020800820000000800000000000000000800800000000820008800000000800200008800000000808008020008200000020000000000008800000020000800008820020000000020008008000000800800020020008000020200020208208000000800000000008000020000200000000200000208000200800000028800008020200200000000000200000020000200800000000000000800020808008000000008008020220000000000028000000220808000000800008000000020008028000000200000200008008000000800000200000000000000000800208000028020000800000020020000a00000020008a00000000008000800800200008000000808000820000000000000000200220000220020020200200820008000800808000800008220000020000000000008000000008200000820800028000000220000000220200000000000a00000808008000000000000800208000000000008000000000008028008800000000000000200008000000000020800000000000000200208820000000000a08020000000000000800000000000020020000200200800000220000008008800200a20008000800020800000000000008800200000000200000008000000008200200800000000820000000000000000000808800020000a00000800000800200820000020820200000000000000000020000200000008000020000820000000000000220000a00000000000008020808228000000800000008000808000800000220000808800200000000000020000020008020808000220008000000000000000000020000000000000008008000000008000020200000000008008820000000000020800200200000000200000020008000000800200800200000a00000000000800000000000200000200000008200020208000000020000200000020220000800008000220000800028008000000200000020008000000000800200800000800000200220000000000020000800000020000000000000000020000000228828000800000200000000020000008020008000000808000200820200208000028020000000000200020000020808200020000020000000200000008000000000008808000000020000800820000800800000000000000800000008208200000000000000020008000000008000800800000020020008800000008020208000000008a00200000000020000000020000208000800a08000000000000000000020000200808000200000000008000000000000000000008000800a00000008800800200000000200008000008000020000020800000000200820000000000208800800008000008008020000000008000020000220800200820208000000000008000200000200820020800000020008000800000808000000000000800000208000a00200000008800000200008028000800000000020000008000000000a00000000800000000208000000008820000000000200800800800000000000008a00028000000000000800200000000000000220200000000028200000000000800200200008008000000000800020000000220000020800000020008028000200000000020000008200000000008000000008000000000000000000808000a00208000008000200000a00000000200800028000000000808200000000000200800000020000000000000020020000020800000020000200028020200200000000008020000200000020000000200000200000a00808000000800800200000000800208800020000000208008000000000808000000020020000a08008000a00000000008000000800200800000020200000000000000008800028200000200000000028800800000000000000800220008200000800000020000000000000020008800000200000000000000008000000020008220008020020008000020000000000200000000820000000000008800000008000200000000008800020000200000008000800800020000000000200000000028000008000808000200000000020200200000820000200820000200000020800000000000000000000808020020200000800800000020000000008000000000000800008000800020000200000200000000200200008808000000020200800008000020000020808200000000008000000220200008020020000000000008000820000000800220000008800000000000000000020008820000200020000000800000800000000008000000008000000008020000800200808020000000200008000200800000800008000000000020000200000000020000000a00208000020000000800020828200000000200000000000000000020008200000008008000020000000000000000800020000000020800008008208000000200000200000800200000028000000000800000800200000008008000000000000200000000000000020000200000000000800000008820020000000a00000000800000000800000000000028000020000000a00800000000808800000000000800220000200000000000000020000800800000000020000000008000020000028000000200200000000000000008828008000800008008020208000000200020008000000000020000000000020000008000800a00000008000208000000020000000020800000000208000000008000000008000000000000008020020a00200000020000200800000028000000000220000000200008000800200800008000000000200000000008020000000000000000000000820020208220000800000000200800000020000000008200008000800200000000000000800200000020000200000800008000000000800000820000000000000020000020808000200808000000200800000200000000200200020800000000000a00000000200000008800000200000000000000000000200000220020008020000000800200000800000000000000000000000200800000200000000020820008000808800000000000800000008028000008000000000000200028000008000000200000020020000000000008020200000020000000808000000000000800200000000000000000000000000000008008200200800000000000020200000000028000000828000200000000020008000800000200000000200000800000000000a00000000200200000000008000020800000000000820000008000000800008008008000020000000000200020000000000020000800008800000800000000808020000000200000000a00000000000000020000008000000000000800000200000000000008000200000000808208800000800000200800200000020000000000000000000200a00000020000000000220020008000000008000020800000000000000800000000020208000000000800000000000000000008000800008000000020008000800020000008000000000000000200000208000000a20000000000000a08000008200000000000000000000820000000800000000000000000000008008000220000000000020000000200008000000800000000020020208800000000020000028000000000000000000020000000200800000000008000008000000800000000200020200000800000200000000000200000000000028000000200000000000000800020000000000800020000000000800000000008000008000000000a00008000000000000208000000020000000000000000000000000000000020800000008008200000800000000000000200800000020000800800000200000020000000200000000008000000000000000000000200020000020000000800800000000008008000008000000000000000000008000000028a0080000002000000000000080000000000002000000000000020000820000000000002000000020000000000800080000000000080000020000020000000000000002000000000000802000020000800000000000000000000000000000800000082000000000000002000000000020000000000000820000000000000000000020080080000000000000800020000000000000020000000000000000080080000002000800000000000000000000002000000800000000002000000000000000000880000000000000000000020000000020080080000000000000080000000000000000000000000000000000800002000000000000000000802000000000000000000000000000000000000020000000000000020000000080000000000000000000000000000000000000000800000800000000000000000000000000000000000080000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
noncomputable def negatives : Nat := 0x220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a2000000000
noncomputable def mu (d : Nat) : Int := if positives.testBit d then 1 else if negatives.testBit d then -1 else 0
def P : Nat := 2^56
abbrev Box := Nat × Nat
def ceilDiv (a d : Nat) : Nat := (a+d-1)/d
def bounds (a b d : Nat) : Box := (a/d,ceilDiv b d)
def mulBox (a b : Box) : Box := bounds (a.1*b.1) (a.2*b.2) P
def term (a : Box) (k : Nat) : Box := bounds (2*a.1) (2*a.2) (2*k+1)

structure LogState where
  power : Box
  acc : Box

def loop (init square : Box) : Nat → LogState
  | 0 => ⟨init,(0,1)⟩
  | k+1 =>
    let prev := loop init square k
    let t := term prev.power k
    ⟨mulBox prev.power square,(prev.acc.1 + t.1, prev.acc.2 + t.2)⟩

def logratio (n d : Nat) : Box :=
  let u := bounds (n*P) (n*P) d
  (loop u (mulBox u u) 25).acc

def logn (n : Nat) : Box :=
  let e := n.log2
  let r := logratio (n-2^e) (n+2^e)
  (e*49946518145322860 + r.1, e*49946518145322893 + r.2)

def lb : Nat × Nat := (1195298523793788101,1195298523793788889)
def step (v : ModEightGridLongData.State) (d : Nat) (m : Int) : ModEightGridLongData.State :=
  let u : Int := (P / d : Nat) * m
  let w : Int := (ceilDiv P d : Nat) * m
  let z := logn d
  let l : Int := ((z.1 + lb.1 : Nat) : Int) * m
  let h : Int := ((z.2 + lb.2 : Nat) : Int) * m
  ⟨v.m + m, v.h + min u w, v.dh + max u w - min u w, v.t + min l h, v.dt + max l h - min l h, v.s + (z.1 : Int)⟩
noncomputable def valid (d : Nat) : Bool :=
  if d % 2 = 0 then decide (mu d = 0) else
    let a := d % 8 / 2
    let j := d / 8
    let k := ModEightGridLongData.rank a j
    let z := ModEightGridLongData.rank a (j + 1)
    let m := mu d
    if m = 0 then decide (k = z) else
      decide (z = k + 1 ∧ ModEightGridLongData.state a z = step (ModEightGridLongData.state a k) d m)
noncomputable def scan : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, d => valid d && scan n (d+1)
noncomputable def initial (a : Nat) : Bool :=
  decide (ModEightGridLongData.rank a 0 = 0 ∧ ModEightGridLongData.state a 0 = ⟨0,0,0,0,0,0⟩)
def init0 : PLift (initial 0 = true) := ⟨by decide +kernel⟩
def init1 : PLift (initial 1 = true) := ⟨by decide +kernel⟩
def init2 : PLift (initial 2 = true) := ⟨by decide +kernel⟩
def init3 : PLift (initial 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1 : PLift (scan 128 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k129 : PLift (scan 128 129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k257 : PLift (scan 128 257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k385 : PLift (scan 128 385 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k513 : PLift (scan 128 513 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k641 : PLift (scan 128 641 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k769 : PLift (scan 128 769 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k897 : PLift (scan 128 897 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1025 : PLift (scan 128 1025 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1153 : PLift (scan 128 1153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1281 : PLift (scan 128 1281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1409 : PLift (scan 128 1409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1537 : PLift (scan 128 1537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1665 : PLift (scan 128 1665 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1793 : PLift (scan 128 1793 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1921 : PLift (scan 128 1921 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2049 : PLift (scan 128 2049 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2177 : PLift (scan 128 2177 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2305 : PLift (scan 128 2305 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2433 : PLift (scan 128 2433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2561 : PLift (scan 128 2561 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2689 : PLift (scan 128 2689 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2817 : PLift (scan 128 2817 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2945 : PLift (scan 128 2945 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3073 : PLift (scan 128 3073 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3201 : PLift (scan 128 3201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3329 : PLift (scan 128 3329 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3457 : PLift (scan 128 3457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3585 : PLift (scan 128 3585 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3713 : PLift (scan 128 3713 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3841 : PLift (scan 128 3841 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3969 : PLift (scan 128 3969 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4097 : PLift (scan 128 4097 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4225 : PLift (scan 128 4225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4353 : PLift (scan 128 4353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4481 : PLift (scan 128 4481 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4609 : PLift (scan 128 4609 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4737 : PLift (scan 128 4737 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4865 : PLift (scan 128 4865 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4993 : PLift (scan 128 4993 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5121 : PLift (scan 128 5121 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5249 : PLift (scan 128 5249 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5377 : PLift (scan 128 5377 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5505 : PLift (scan 128 5505 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5633 : PLift (scan 128 5633 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5761 : PLift (scan 128 5761 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5889 : PLift (scan 128 5889 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6017 : PLift (scan 128 6017 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6145 : PLift (scan 128 6145 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6273 : PLift (scan 128 6273 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6401 : PLift (scan 128 6401 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6529 : PLift (scan 128 6529 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6657 : PLift (scan 128 6657 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6785 : PLift (scan 128 6785 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6913 : PLift (scan 128 6913 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7041 : PLift (scan 128 7041 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7169 : PLift (scan 128 7169 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7297 : PLift (scan 128 7297 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7425 : PLift (scan 128 7425 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7553 : PLift (scan 128 7553 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7681 : PLift (scan 128 7681 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7809 : PLift (scan 128 7809 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7937 : PLift (scan 128 7937 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8065 : PLift (scan 128 8065 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8193 : PLift (scan 128 8193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8321 : PLift (scan 128 8321 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8449 : PLift (scan 128 8449 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8577 : PLift (scan 128 8577 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8705 : PLift (scan 128 8705 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8833 : PLift (scan 128 8833 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8961 : PLift (scan 128 8961 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9089 : PLift (scan 128 9089 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9217 : PLift (scan 128 9217 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9345 : PLift (scan 128 9345 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9473 : PLift (scan 128 9473 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9601 : PLift (scan 128 9601 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9729 : PLift (scan 128 9729 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9857 : PLift (scan 128 9857 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9985 : PLift (scan 128 9985 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10113 : PLift (scan 128 10113 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10241 : PLift (scan 128 10241 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10369 : PLift (scan 128 10369 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10497 : PLift (scan 128 10497 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10625 : PLift (scan 128 10625 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10753 : PLift (scan 128 10753 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10881 : PLift (scan 128 10881 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11009 : PLift (scan 128 11009 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11137 : PLift (scan 128 11137 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11265 : PLift (scan 128 11265 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11393 : PLift (scan 128 11393 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11521 : PLift (scan 128 11521 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11649 : PLift (scan 128 11649 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11777 : PLift (scan 128 11777 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11905 : PLift (scan 128 11905 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12033 : PLift (scan 128 12033 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12161 : PLift (scan 128 12161 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12289 : PLift (scan 128 12289 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12417 : PLift (scan 128 12417 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12545 : PLift (scan 128 12545 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12673 : PLift (scan 128 12673 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12801 : PLift (scan 128 12801 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12929 : PLift (scan 128 12929 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13057 : PLift (scan 128 13057 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13185 : PLift (scan 128 13185 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13313 : PLift (scan 128 13313 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13441 : PLift (scan 128 13441 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13569 : PLift (scan 128 13569 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13697 : PLift (scan 128 13697 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13825 : PLift (scan 128 13825 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13953 : PLift (scan 128 13953 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14081 : PLift (scan 128 14081 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14209 : PLift (scan 128 14209 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14337 : PLift (scan 128 14337 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14465 : PLift (scan 128 14465 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14593 : PLift (scan 128 14593 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14721 : PLift (scan 128 14721 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14849 : PLift (scan 128 14849 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14977 : PLift (scan 128 14977 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15105 : PLift (scan 128 15105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15233 : PLift (scan 128 15233 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15361 : PLift (scan 128 15361 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15489 : PLift (scan 128 15489 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15617 : PLift (scan 128 15617 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15745 : PLift (scan 128 15745 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15873 : PLift (scan 128 15873 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16001 : PLift (scan 128 16001 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16129 : PLift (scan 128 16129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16257 : PLift (scan 128 16257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16385 : PLift (scan 128 16385 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16513 : PLift (scan 128 16513 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16641 : PLift (scan 128 16641 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16769 : PLift (scan 128 16769 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16897 : PLift (scan 128 16897 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17025 : PLift (scan 128 17025 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17153 : PLift (scan 128 17153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17281 : PLift (scan 128 17281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17409 : PLift (scan 128 17409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17537 : PLift (scan 128 17537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17665 : PLift (scan 128 17665 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17793 : PLift (scan 128 17793 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17921 : PLift (scan 128 17921 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18049 : PLift (scan 128 18049 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18177 : PLift (scan 128 18177 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18305 : PLift (scan 128 18305 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18433 : PLift (scan 128 18433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18561 : PLift (scan 128 18561 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18689 : PLift (scan 128 18689 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18817 : PLift (scan 128 18817 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18945 : PLift (scan 128 18945 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19073 : PLift (scan 128 19073 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19201 : PLift (scan 128 19201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19329 : PLift (scan 128 19329 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19457 : PLift (scan 128 19457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19585 : PLift (scan 128 19585 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19713 : PLift (scan 128 19713 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19841 : PLift (scan 128 19841 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19969 : PLift (scan 128 19969 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20097 : PLift (scan 128 20097 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20225 : PLift (scan 128 20225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20353 : PLift (scan 128 20353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20481 : PLift (scan 70 20481 = true) := ⟨by decide +kernel⟩
end ModEightLongRegister

-- Long-term part for the modulus 8: the semantic proof starts here.
noncomputable section
namespace ModEightLongResidue

noncomputable abbrev U (r : ℕ) : Prop := r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7

noncomputable def tableProp : Prop := ∀ r < 8, U r → ∀ s < 8, ∀ a < 8, ((r*s) % 8 = a ↔ s = (a * r) % 8)
noncomputable def unitRow (r : ℕ) : Prop := ∀ a < 8, U a → U ((a * r) % 8)
noncomputable def unitProp : Prop := ∀ r < 8, U r → unitRow r
noncomputable def coprimeProp : Prop := ∀ a < 8, (a.Coprime 8 ↔ U a)

noncomputable instance : Decidable tableProp := by unfold tableProp; infer_instance
noncomputable instance (r : ℕ) : Decidable (unitRow r) := by unfold unitRow; infer_instance
noncomputable instance : Decidable unitProp := by unfold unitProp; infer_instance
noncomputable instance : Decidable coprimeProp := by unfold coprimeProp; infer_instance

def kTable : PLift tableProp := ⟨by decide +kernel⟩
def kUnit : PLift unitProp := ⟨by decide +kernel⟩
def kCoprime : PLift coprimeProp := ⟨by decide +kernel⟩

theorem unit_lt {a : ℕ} (h : U a) : a < 8 := by
  rcases h with h | h | h | h <;> omega

theorem unit_pos {a : ℕ} (h : U a) : 0 < a := by
  rcases h with h | h | h | h <;> omega

theorem mul_mod_iff {p m a : ℕ} (hp : U (p % 8)) (ha : a < 8) :
    (p*m) % 8 = a ↔ m % 8 = (a * (p % 8)) % 8 := by
  rw [Nat.mul_mod]
  exact kTable.down (p % 8) (Nat.mod_lt _ (by norm_num)) hp (m % 8) (Nat.mod_lt _ (by norm_num)) a ha

theorem unit_mul {r a : ℕ} (hr : U (r % 8)) (ha : U a) : U ((a * (r % 8)) % 8) :=
  kUnit.down (r % 8) (Nat.mod_lt _ (by norm_num)) hr a (unit_lt ha) ha

theorem unit_of_coprime {a : ℕ} (h : a.Coprime 8) (ha : a < 8) : U a :=
  (kCoprime.down a ha).mp h

theorem coprime_of_unit {a : ℕ} (h : U a) : a.Coprime 8 :=
  (kCoprime.down a (unit_lt h)).mpr h

theorem coprime_two {n : ℕ} : n.Coprime 2 ↔ n % 2 ≠ 0 := by
  rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

theorem unit_of_two {n : ℕ} (h : n.Coprime 2) : U (n % 8) := by
  have k := coprime_two.mp h
  simp only [U]
  omega

end ModEightLongResidue
end

noncomputable section
namespace ModEightLongWheel
open Finset ModEightLongResidue

noncomputable def points (w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % 8 = a)

noncomputable def wheelCount (w a : ℕ) (t : ℝ) : ℕ := (points w a t).card

theorem mem_points {w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % 8 = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  constructor
  · rintro ⟨⟨hl, hu⟩, hc, hr⟩
    exact ⟨hl, hu, hc, hr⟩
  · rintro ⟨hl, hu, hc, hr⟩
    exact ⟨⟨hl, hu⟩, hc, hr⟩

theorem split {w p a : ℕ} (hp : p.Prime) (hc : p.Coprime w) (hu : U (p % 8)) (ha : a < 8)
    {t : ℝ} (ht : 0 ≤ t) :
    wheelCount w a t = wheelCount (w*p) a t + wheelCount w ((a * (p % 8)) % 8) (t/p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points w a t).filter (fun n => ¬p ∣ n) = points (w*p) a t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points w a t ↔ m ∈ points w ((a * (p % 8)) % 8) (t/p) := by
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m:ℝ) (p:ℝ), mul_mod_iff hu ha]
    simp [hp.pos]
    tauto
  have removed : (points w ((a * (p % 8)) % 8) (t/p)).card =
      ((points w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm
      exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hn, rfl⟩
  unfold wheelCount
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

noncomputable def ErrorBound (w : ℕ) (density err : ℝ) : Prop :=
  ∀ a : ℕ, U a → ∀ t : ℝ, 0 ≤ t → |(wheelCount w a t : ℝ) - density*t| ≤ err

theorem lift {w p : ℕ} {density err : ℝ} (hp : p.Prime) (hc : p.Coprime w) (hu : U (p % 8))
    (bound : ErrorBound w density err) :
    ErrorBound (w*p) (density*(1-1/(p:ℝ))) (2*err) := by
  intro a ha t ht
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have lhs := abs_le.mp (bound a ha t ht)
  have rhs := abs_le.mp (bound _ (unit_mul hu ha) (t/p) (div_nonneg ht pp.le))
  have eq : (wheelCount w a t : ℝ) = (wheelCount (w*p) a t : ℝ) +
      (wheelCount w ((a * (p % 8)) % 8) (t/p) : ℝ) := by
    exact_mod_cast split hp hc hu (unit_lt ha) ht
  have den : density*(1-1/(p:ℝ))*t = density*t - density*(t/p) := by ring
  rw [den]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩

theorem wheel_error (base : ErrorBound 510510 ((23040:ℝ)/510510) (92552/17017)) :
    ErrorBound 200560490130 ((3317760:ℝ)/86822723) 88 := by
  have h19 := lift (p:=19) (by norm_num) (by norm_num) (by decide) base
  have h23 := lift (p:=23) (by norm_num) (by norm_num) (by decide) h19
  have h29 := lift (p:=29) (by norm_num) (by norm_num) (by decide) h23
  have h31 := lift (p:=31) (by norm_num) (by norm_num) (by decide) h29
  intro a ha t ht
  have k := h31 a ha t ht
  have e1 : (510510*19*23*29*31 : ℕ) = 200560490130 := by norm_num
  have e2 : (23040:ℝ)/510510*(1-1/((19:ℕ):ℝ))*(1-1/((23:ℕ):ℝ))*(1-1/((29:ℕ):ℝ))*
      (1-1/((31:ℕ):ℝ)) = 3317760/86822723 := by norm_num
  rw [e1, e2] at k
  exact k.trans (by norm_num)

end ModEightLongWheel
end

noncomputable section
namespace ModEightLongPeriod
open Finset ModEightLongResidue

noncomputable def period : ℕ := 510510
noncomputable def slope8 : ℕ := 23040
noncomputable def E : ℕ := 2776560
noncomputable def hit (a n : ℕ) : ℕ := if n % 8 = a ∧ n.Coprime period then 1 else 0
noncomputable def before (a n : ℕ) : ℕ := ∑ i ∈ range n, hit a i
noncomputable def fits (n v : ℕ) : Prop := period*v ≤ slope8*n+E ∧ slope8*(n+1) ≤ period*v+E
noncomputable def swap (a : ℕ) : ℕ := (a + 2) % 8

theorem swap_unit {a : ℕ} (h : U a) : U (swap a) := by
  simp only [swap, U] at h ⊢
  omega

theorem shift (a n : ℕ) (ha : a < 8) :
    before a (period+n) = before a period + before (swap a) n := by
  have eq (j : ℕ) : hit a (period+j) = hit (swap a) j := by
    have mc : (period+j) % 8 = a ↔ j % 8 = swap a := by unfold period swap; omega
    have gc : (period+j).Coprime period ↔ j.Coprime period := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm period j, Nat.gcd_add_self_left]
    simp only [hit, mc, gc]
  unfold before
  rw [Finset.sum_range_add]
  simp only [eq]

theorem cycles (k r : ℕ) (top : ∀ a, U a → before a period = slope8) :
    ∀ a, U a → ∃ b, U b ∧ before a (k*period+r) = k*slope8+before b r := by
  induction k with
  | zero =>
    intro a ha
    exact ⟨a, ha, by simp⟩
  | succ k ih =>
    intro a ha
    obtain ⟨b, hb, e⟩ := ih (swap a) (swap_unit ha)
    refine ⟨b, hb, ?_⟩
    rw [show (k+1)*period+r = period+(k*period+r) by ring, shift a _ (unit_lt ha), top a ha, e]
    ring

theorem count_eq (a : ℕ) (t : ℝ) :
    ModEightLongWheel.wheelCount period a t = before a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime period ∧ n % 8 = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % 8 = a ∧ n.Coprime period) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases hn : n=0
    · subst n
      simp [period]
    · constructor
      · rintro ⟨⟨_, h⟩, c, r⟩
        exact ⟨by omega, r, c⟩
      · rintro ⟨h, r, c⟩
        exact ⟨⟨by omega, by omega⟩, c, r⟩
  simp only [ModEightLongWheel.wheelCount, ModEightLongWheel.points, eq, card_filter, before, hit]

theorem real_bound (top : ∀ a, U a → before a period = slope8)
    (fit : ∀ a, U a → ∀ i < period, fits i (before a (i+1)))
    (a : ℕ) (ha : U a) (t : ℝ) (ht : 0 ≤ t) :
    |(ModEightLongWheel.wheelCount period a t : ℝ) - (23040/510510:ℝ)*t| ≤ 92552/17017 := by
  let m := ⌊t⌋₊
  let k := m/period
  let r := m % period
  have hm : k*period+r=m := Nat.div_add_mod' m period
  have hr : r < period := Nat.mod_lt _ (by decide)
  obtain ⟨b, hb, he⟩ := cycles k (r+1) top a ha
  have ff := fit b hb r hr
  have he' : before a (m+1) = k*slope8+before b (r+1) := by
    rw [← hm, Nat.add_assoc]
    exact he
  have bounds : period*before a (m+1) ≤ slope8*m+E ∧ slope8*(m+1) ≤ period*before a (m+1)+E := by
    rw [he',← hm]
    constructor <;> nlinarith only [ff.1,ff.2]
  have b1 : (510510:ℝ)*(before a (m+1):ℝ) ≤ 23040*m+2776560 := by exact_mod_cast bounds.1
  have b2 : (23040:ℝ)*((m:ℝ)+1) ≤ 510510*(before a (m+1):ℝ)+2776560 := by exact_mod_cast bounds.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [count_eq]
  change |(before a (m+1):ℝ)-_*t| ≤ _
  exact abs_le.mpr ⟨by linarith only [b2,mt],by linarith only [b1,tm]⟩

end ModEightLongPeriod
end

noncomputable section
namespace ModEightLongPeriodMask
open ModEightLongPeriod ModThreePackedRank GoldbachModSix.Wheel

theorem mark_spec {p r k i j : ℕ} (hp : 0< p) (hr : r< p)
    (cover : period ≤ p*2^k) (hi : i< period) (hj : j<64) :
    (ModThreePeriodMask.mark p r k).testBit (64*i+j)=true ↔ i % p=r ∧ j=0 := by
  have rem := Nat.mod_lt i hp
  have hj' : 64*(i % p)+j < 64*p := by omega
  have ht := Nat.div_add_mod i p
  have eq : 64*i+j = (64*(i % p)+j)+(64*p)*(i/p) := by
    nlinarith only [congrArg (fun y:ℕ => 64*y) ht]
  have qlt : i/p<2^k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hi.trans_le cover)
  have h := repK_seed_testBit (k:=k) (per:=64*p) (j1:=64*r) (j5:=64*r) (i:=64*i+j)
    (by omega) (by omega) (by omega)
  rw [Nat.or_self] at h
  unfold ModThreePeriodMask.mark
  rw [h]
  rw [eq,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj',Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj']
  omega

noncomputable def trim (v bits : ℕ) := v &&& ((1 <<< bits)-1)

theorem trim_bit (v bits t : ℕ) :
    (trim v bits).testBit t = (decide (t< bits) && v.testBit t) := by
  rw [trim,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_comm]

noncomputable def mask (a : ℕ) := trim ((ModThreePeriodMask.mark 8 a 16) ^^^
  ((ModThreePeriodMask.mark 8 a 16) &&& ModThreePeriodMask.bad)) (64*period)

theorem exclude (i : ℕ) : i.Coprime period ↔
    i % 2≠0 ∧ i % 3≠0 ∧ i % 5≠0 ∧ i % 7≠0 ∧ i % 11≠0 ∧ i % 13≠0 ∧ i % 17≠0 := by
  have atp (p : ℕ) (hp : p.Prime) : i.Coprime p ↔ i % p≠0 := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  rw [show period = 2*(3*(5*(7*(11*(13*17))))) by decide]
  simp only [Nat.coprime_mul_iff_right,atp 2 (by decide),atp 3 (by decide),
    atp 5 (by decide),atp 7 (by decide),atp 11 (by decide),atp 13 (by decide),atp 17 (by decide)]

theorem mask_at {a i j : ℕ} (ha : a<8) (hi : i< period) (hj : j<64) :
    (mask a).testBit (64*i+j) = true ↔ i % 8=a ∧ i.Coprime period ∧ j=0 := by
  have width : 64*i+j<64*period := by omega
  have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x=true ∧ ¬y=true := by
    cases x <;> cases y <;> decide
  have spec {p r k : ℕ} (hp : 0< p) (hr : r< p) (cov : period ≤ p*2^k) :=
    mark_spec hp hr cov hi hj
  simp only [mask,ModThreePeriodMask.bad,trim_bit,width,decide_true,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,del,Bool.or_eq_true,
    spec (p:=8) (k:=16) (by decide) ha (by decide),
    spec (p:=2) (k:=18) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=3) (k:=18) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=5) (k:=17) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=7) (k:=17) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=11) (k:=16) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=13) (k:=16) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=17) (k:=15) (by decide) (r:=0) (by decide) (by decide), exclude]
  tauto

theorem high_word {w n t : ℕ} (f : ℕ→ℕ) (hf : ∀ i< n, f i<2^w)
    (high : w*n ≤ t) : (word (2^w) n f).testBit t = false := by
  have bound := ModThreePackedRank.word_bound (2^w) n f (Nat.two_pow_pos _) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0<2) high))

theorem mask_word (a : ℕ) (ha : a<8) : mask a = word (2^64) period (hit a) := by
  have hv : ∀ i< period, hit a i<2^64 := by intro i _; unfold hit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t<64*period
  · let i := t/64
    let j := t % 64
    have hi : i< period := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [mul_comm] using small)
    have hj : j<64 := Nat.mod_lt _ (by decide)
    have eq : 64*i+j=t := Nat.div_add_mod t 64
    have h := congrArg (fun z:ℕ => z.testBit j) (lane_word 64 period _ hv hi)
    change (lane 64 i _).testBit j = _ at h
    simp only [lane,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.testBit_shiftRight] at h
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    rw [mask_at ha hi hj]
    rw [h]
    by_cases e : i % 8=a ∧ i.Coprime period
    · rw [hit,ite_eq_left e,Nat.testBit_one_eq_true_iff_self_eq_zero]
      tauto
    · rw [hit,ite_eq_right e,Nat.zero_testBit]
      tauto
  · simp only [mask,trim_bit,small,decide_false,Bool.false_and]
    exact (high_word (hit a) hv (Nat.le_of_not_gt small)).symm

end ModEightLongPeriodMask
end

noncomputable section
namespace ModEightLongPeriodCert
open ModEightLongPeriod ModEightLongPeriodMask ModThreePackedRank ModThreeLogPackedPrefix
open Finset ModEightLongResidue

noncomputable abbrev b : ℕ := 2^64
noncomputable def top (n : ℕ) := (1:ℕ) <<< (64*n)
theorem top_eq (n : ℕ) : top n=b^n := by rw [top,Nat.one_shiftLeft,pow_mul]
noncomputable def unitWord := (top period-1)/(b-1)
noncomputable def indexWord := (period*top period-unitWord)/(b-1)-unitWord
noncomputable def counts (a : ℕ) := (slope8*top period-mask a)/(b-1)
noncomputable def guard := unitWord*2^63
noncomputable def testWord (l r : ℕ) := (guard+r-l) &&& guard
noncomputable def certificate (a : ℕ) : Prop :=
  mask a % (b-1) = slope8 ∧
    testWord (period*counts a) (slope8*indexWord+E*unitWord)=guard ∧
    testWord (slope8*(indexWord+unitWord)) (period*counts a+E*unitWord)=guard
noncomputable instance (a : ℕ) : Decidable (certificate a) := by unfold certificate; infer_instance

set_option maxRecDepth 8192 in
def k1 : PLift (certificate 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k3 : PLift (certificate 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k5 : PLift (certificate 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k7 : PLift (certificate 7) := ⟨by decide +kernel⟩

theorem word_mod (f : ℕ → ℕ) (n : ℕ) : word b n f ≡ total f n [MOD b-1] := by
  have h : (1:ℕ) ≡ b [MOD b-1] := (Nat.modEq_iff_dvd' (by decide)).2 dvd_rfl
  induction n with
  | zero => simp [word,total,Nat.ModEq]
  | succ n ih =>
    change (∑ i ∈ range (n+1),f i*b^i) ≡ (∑ i ∈ range (n+1), f i) [MOD b-1]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (by simpa using (Nat.ModEq.refl (f n)).mul (h.symm.pow n))

theorem total_le (a n : ℕ) : before a n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, 1 := Finset.sum_le_sum (fun i _ => by unfold hit; split <;> decide)
    _ = _ := by simp

theorem wmul (s : ℕ) (f : ℕ → ℕ) :
    s*word b period f = word b period (fun i=> s*f i) := by
  simp [word,Finset.mul_sum,mul_assoc]

theorem wadd (f g : ℕ → ℕ) :
    word b period f+word b period g=word b period (fun i=> f i+g i) := by
  simp [word,Finset.sum_add_distrib,add_mul]

theorem all64 (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i< n, f i<2^63)
    (hg : ∀ i< n, g i<2^63) :
    ((word b n (fun _=>2^63)+word b n g-word b n f) &&& word b n (fun _=>2^63))=
      word b n (fun _=>2^63) → ∀ i< n, f i≤ g i := by
  simpa only [Nat.reduceAdd,b] using ModThreeLogCompare.all_le 63 n f g hf hg

set_option maxRecDepth 8192 in
theorem local_facts (a : ℕ) (ha : a<8) (cert : certificate a) :
    before a period = slope8 ∧ ∀ i< period, fits i (before a (i+1)) := by
  obtain ⟨s,l,r⟩ := cert
  have m := mask_word a ha
  have mmod := word_mod (hit a) period
  change word b period (hit a) % (b-1) = before a period % (b-1) at mmod
  rw [← m,s,Nat.mod_eq_of_lt (lt_of_le_of_lt (total_le a period) (by decide))] at mmod
  have u : unitWord=word b period (fun _=>1) := by
    rw [unitWord,top_eq,ones period b (by decide)]
  have iw : indexWord=word b period id := by
    rw [indexWord,unitWord,top_eq,indices period b (by decide)]
  have rank : counts a=word b period (fun i=> before a (i+1)) := by
    unfold counts
    rw [mmod,m,top_eq]
    exact prefixes (hit a) period b (by decide)
  have gw : guard=word b period (fun _=>2^63) := by
    unfold guard
    rw [mul_comm,u,wmul]
    simp
  have wf : period*counts a = word b period (fun j=>period*before a (j+1)) := by
    rw [rank,wmul]
  have wg : slope8*indexWord+E*unitWord =
      word b period (fun j=>slope8*id j+E*1) := by
    rw [iw,u,wmul,wmul,wadd]
  have wf' : slope8*(indexWord+unitWord) =
      word b period (fun j=>slope8*(id j+1)) := by
    rw [iw,u,wadd,wmul]
  have wg' : period*counts a+E*unitWord =
      word b period (fun j=>period*before a (j+1)+E*1) := by
    rw [wf,u,wmul,wadd]
  unfold testWord at l r
  rw [wf,wg,gw] at l
  rw [wf',wg',gw] at r
  refine ⟨mmod.symm,?_⟩
  intro i hi
  have ba (j : ℕ) (hj : j< period) : before a (j+1) ≤ 510510 := by
    exact (total_le _ _).trans (by change j<510510 at hj; omega)
  have vb1 (j : ℕ) (hj : j< period) : period*before a (j+1)<2^63 := by
    have := ba j hj; dsimp [period]; omega
  have vb2 (j : ℕ) (hj : j< period) : slope8*id j+E*1<2^63 := by
    change j<510510 at hj; dsimp [slope8,E]; omega
  have vb3 (j : ℕ) (hj : j< period) : slope8*(id j+1)<2^63 := by
    change j<510510 at hj; dsimp [slope8]; omega
  have vb4 (j : ℕ) (hj : j< period) : period*before a (j+1)+E*1<2^63 := by
    have := ba j hj; dsimp [period,E]; omega
  have low := all64 period (fun j=>period*before a (j+1))
    (fun j=>slope8*id j+E*1) vb1 vb2 l i hi
  have high := all64 period (fun j=>slope8*(id j+1))
    (fun j=>period*before a (j+1)+E*1) vb3 vb4 r i hi
  exact ⟨by simpa using low,by simpa using high⟩

theorem checked (a : ℕ) (ha : U a) : certificate a := by
  rcases ha with h|h|h|h <;> subst a
  exacts [k1.down,k3.down,k5.down,k7.down]

theorem base_bound : ModEightLongWheel.ErrorBound 510510 ((23040:ℝ)/510510) (92552/17017) := by
  intro a ha t ht
  exact real_bound (fun c hc => (local_facts c (unit_lt hc) (checked c hc)).1)
    (fun c hc => (local_facts c (unit_lt hc) (checked c hc)).2) a ha t ht

theorem count_bound : ModEightLongWheel.ErrorBound 200560490130 ((3317760:ℝ)/86822723) 88 :=
  ModEightLongWheel.wheel_error base_bound

end ModEightLongPeriodCert
end

noncomputable section
namespace ModEightLongRanks
open Finset ModEightLongWheel ModEightLongResidue

noncomputable def base (a n : ℕ) := (n+8-a)/8
noncomputable def extend (p : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a * (p % 8)) % 8) (n/p)
noncomputable def Correct (w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a, U a → ∀ n : ℕ, wheelCount w a n = f a n

theorem base_ok : Correct 2 base := by
  intro a ha n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter (fun k => k.Coprime 2 ∧ k % 8=a)).card = (n+8-a)/8
  rw [Nat.floor_natCast]
  have hu : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := ha
  symm
  calc
    _ = (range ((n+8-a)/8)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => 8*j+a)
      · intro j hj
        have h := mem_range.mp hj
        have mod : (8*j+a) % 8=a := by omega
        have cop : (8*j+a).Coprime 2 := coprime_two.mpr (by omega)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cop,mod⟩
      · intro j _ k _ eq
        omega
      · intro m hm
        obtain ⟨hm,_,hr⟩ := mem_filter.mp hm
        have h := mem_Icc.mp hm
        exact ⟨m/8,mem_range.mpr (by omega),by omega⟩

theorem nat_quot (w a n p : ℕ) :
    wheelCount w a ((n:ℝ)/p) = wheelCount w a ((n/p : ℕ):ℝ) := by
  change ((Icc 1 ⌊(n:ℝ)/p⌋₊).filter _).card = ((Icc 1 ⌊((n/p:ℕ):ℝ)⌋₊).filter _).card
  rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]

theorem step {w p : ℕ} {f : ℕ → ℕ → ℕ} (hp : p.Prime) (hc : p.Coprime w)
    (hu : U (p % 8)) (old : Correct w f) : Correct (w*p) (extend p f) := by
  intro a ha n
  have eq := split hp hc hu (unit_lt ha) (Nat.cast_nonneg (α:=ℝ) n)
  rw [nat_quot,old a ha,old _ (unit_mul hu ha)] at eq
  unfold extend
  omega

noncomputable def f := extend 31 (extend 29 (extend 23 (extend 19 (extend 17 (extend 13
  (extend 11 (extend 7 (extend 5 (extend 3 base)))))))))

theorem exact_rank : Correct 200560490130 f := by
  have s3 := step (p:=3) (by decide) (by decide) (by decide) base_ok
  have s5 := step (p:=5) (by decide) (by decide) (by decide) s3
  have s7 := step (p:=7) (by decide) (by decide) (by decide) s5
  have s11 := step (p:=11) (by decide) (by decide) (by decide) s7
  have s13 := step (p:=13) (by decide) (by decide) (by decide) s11
  have s17 := step (p:=17) (by decide) (by decide) (by decide) s13
  have s19 := step (p:=19) (by decide) (by decide) (by decide) s17
  have s23 := step (p:=23) (by decide) (by decide) (by decide) s19
  have s29 := step (p:=29) (by decide) (by decide) (by decide) s23
  exact step (p:=31) (by decide) (by decide) (by decide) s29

noncomputable def betaProp : Prop := ∀ a < 8, U a → (f a 16000000 : ℤ) = ModEightGridLongData.beta a
noncomputable instance : Decidable betaProp := by unfold betaProp; infer_instance
def kBeta : PLift betaProp := ⟨by decide +kernel⟩

theorem beta_eq (a : ℕ) (ha : U a) :
    (wheelCount 200560490130 a (16000000:ℝ) : ℝ) = (ModEightGridLongData.beta a : ℝ) := by
  have h := exact_rank a ha 16000000
  have k := kBeta.down a (unit_lt ha) ha
  rw [← k]
  exact_mod_cast h

end ModEightLongRanks
end

noncomputable section
namespace ModEightLongAbel
open ModEightLongWheel ModEightLongResidue

noncomputable def hit (a n : ℕ) : ℝ := if n.Coprime 200560490130 ∧ n % 8 = a then 1 else 0

theorem count_hit (a : ℕ) (t : ℝ) :
    ModThreeLogAbel.count (hit a) t = (wheelCount 200560490130 a t : ℝ) := by
  classical
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime 200560490130 ∧ n % 8 = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime 200560490130 ∧ n % 8 = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n
      simp
    · omega
  unfold ModThreeLogAbel.count hit
  rw [Finset.sum_boole, sets]
  rfl

theorem weighted (a : ℕ) (ha : U a) {b u L : ℝ}
    (hb : 0 < b) (hu : b ≤ u) (hlog : 0 ≤ L + Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k)*hit a k) -
      ((L + Real.log u)*(3317760/86822723)*u -
        (L + Real.log b)*(wheelCount 200560490130 a b : ℝ) - (3317760/86822723)*(u-b))| ≤
      88*(L + Real.log u + Real.log (u/b)) := by
  have bound := ModThreeLogAbel.weighted (hit a) hb hu hlog (ρ := 3317760/86822723) (E := 88)
    (fun t ht => by
      rw [count_hit]
      exact ModEightLongPeriodCert.count_bound a ha t (hb.le.trans ht.1))
  simpa only [count_hit] using bound

end ModEightLongAbel
end

noncomputable section
namespace ModEightLongSum
open Finset ModThreeLogShort ModThreeLogSplit ModThreeLogLargeSum ModEightLongResidue
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable def factors (B n : ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel ∧ dm.2.Coprime wheel)

theorem mass_eq (B n : ℕ) : contribution B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ) := by
  change ((rough wheel μ * largeFactors (rough wheel ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d,m⟩ h
  obtain ⟨eq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*m=n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel ∧ m.Coprime wheel then (μ d : ℝ) * Real.log (d*m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel <;> by_cases hc : m.Coprime wheel <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]

noncomputable def mults (B x d a : ℕ) := (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ (d*m) % 8=a)

theorem sum_eq (B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => n % 8=a), contribution B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults B x d a, Real.log (d*m : ℕ) := by
  classical
  let rows := (range (x+1)).filter (fun n => n % 8=a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults B x dm.1 a := by
    obtain ⟨d,m⟩ := dm
    change (d,m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion,rows,mem_filter,mem_range,factors,Nat.mem_divisorsAntidiagonal,
      divs,mults,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx,hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d*B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m*d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos,(Nat.le_div_iff_mul_le hB).mpr hdx⟩,hd⟩,
        ⟨⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr hmx⟩,hc,hr⟩⟩
    · rintro ⟨⟨⟨hdp,hdx⟩,hd⟩,⟨⟨hm,hmx⟩,hc,hr⟩⟩
      have pos : 0 < d*m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0< d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d*m, ⟨by omega,hr⟩,⟨rfl,pos.ne'⟩,hm,hd,hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults B x d a, weight (d,m) :=
      sum_finset_product pairs (divs B x) (fun d => mults B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl

theorem unit_of_wheel {d : ℕ} (hc : d.Coprime wheel) : U (d % 8) :=
  unit_of_two (Nat.Coprime.of_dvd_right (by decide : 2 ∣ wheel) hc)

theorem residue_of_mem {B x d a : ℕ} (hd : d ∈ divs B x) (ha : a < 8) :
    mults B x d a = (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ m % 8=(a * (d % 8)) % 8) := by
  have nz := unit_of_wheel (mem_filter.mp hd).2
  ext m
  simp only [mults,mem_filter,mul_mod_iff nz ha]

end ModEightLongSum
end

noncomputable section
namespace ModEightLongRows
open Finset ModThreeLogShort ModEightLongSum ModEightLongWheel ModEightLongAbel
open ModThreeLogLargeSum (contribution divs)
open ModEightLongResidue
open scoped ArithmeticFunction.Moebius

noncomputable def mainTerm (B a x d : ℕ) : ℝ :=
  let L := Real.log d
  let b : ℝ := B
  let u : ℝ := (x:ℝ)/d
  let density : ℝ := 3317760/86822723
  Real.log x*density*u - (L+Real.log b)*(wheelCount wheel ((a * (d % 8)) % 8) b : ℝ) -
    density*(u-b)

noncomputable def errorTerm (B x d : ℕ) : ℝ :=
  let u : ℝ := (x:ℝ)/d
  88*(Real.log x + Real.log (u/B))

theorem row_error {B a x d : ℕ} (hB : 0 < B) (ha : U a) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults B x d a, Real.log (d*m : ℕ)) - mainTerm B a x d| ≤ errorTerm B x d := by
  obtain ⟨hdI, hc⟩ := mem_filter.mp hd
  have hdp : 0 < d := (mem_Icc.mp hdI).1
  have cap : d*B ≤ x := (Nat.le_div_iff_mul_le hB).mp (mem_Icc.mp hdI).2
  have hdreal : 0 < (d:ℝ) := by exact_mod_cast hdp
  have hbu : (B:ℝ) ≤ (x:ℝ)/d :=
    (le_div_iff₀ hdreal).mpr (by exact_mod_cast (Nat.mul_comm d B ▸ cap))
  have hxpos : 0 < x := (Nat.mul_pos hdp hB).trans_le cap
  have nz := unit_of_wheel hc
  have hr0 : U ((a * (d % 8)) % 8) := unit_mul nz ha
  have dl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hdp)
  have ul : 0 ≤ Real.log ((x:ℝ)/d) :=
    Real.log_nonneg ((show (1:ℝ) ≤ B by exact_mod_cast hB).trans hbu)
  have logeq : Real.log d + Real.log ((x:ℝ)/d) = Real.log x := by
    rw [Real.log_div (by exact_mod_cast hxpos.ne') hdreal.ne']
    ring
  have wt := weighted ((a * (d % 8)) % 8) hr0 (b := (B:ℝ)) (u := (x:ℝ)/d)
    (L := Real.log d) (by exact_mod_cast hB) hbu (add_nonneg dl ul)
  have s : (∑ m ∈ mults B x d a, Real.log (d*m : ℕ)) =
      ∑ m ∈ Ioc B (x/d), (Real.log d + Real.log m)*hit ((a * (d % 8)) % 8) m := by
    rw [residue_of_mem hd (unit_lt ha), sum_filter]
    apply sum_congr rfl
    intro m hm
    have mp : 0 < m := hB.trans (mem_Ioc.mp hm).1
    by_cases h : m.Coprime wheel ∧ m % 8=(a * (d % 8)) % 8
    · simp only [ite_eq_left h]
      have eval : hit ((a * (d % 8)) % 8) m = 1 := ite_eq_left h
      rw [eval, mul_one, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast hdp.ne') (by exact_mod_cast mp.ne')]
    · have eval : hit ((a * (d % 8)) % 8) m = 0 := ite_eq_right h
      rw [ite_eq_right h, eval, mul_zero]
  rw [s]
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast,mainTerm,errorTerm,wheel,logeq] using wt

theorem total_error {B a x : ℕ} (hB : 0 < B) (ha : U a) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % 8=a), contribution B n) -
      (∑ d ∈ divs B x, (μ d:ℝ) * mainTerm B a x d)| ≤
      ∑ d ∈ divs B x, |(μ d:ℝ)| * errorTerm B x d := by
  rw [sum_eq B a x hB, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (row_error hB ha hd) (abs_nonneg _)

end ModEightLongRows
end

noncomputable section
namespace ModEightLongGrouped
open Finset ModThreeLogShort ModEightLongSum ModEightLongWheel ModEightLongRows
open ModThreeLogLargeSum (contribution divs)
open ModEightLongResidue
open scoped ArithmeticFunction.Moebius

noncomputable def divClass (B x c : ℕ) := (divs B x).filter (fun d => d % 8=c)

noncomputable def mainBlock (B a x c : ℕ) : ℝ :=
  let F := divClass B x c
  let ρ : ℝ := 3317760/86822723
  ρ*x*(Real.log x-1)*(∑ d ∈ F, (μ d:ℝ)/d) + ρ*B*(∑ d ∈ F, (μ d:ℝ)) -
    (wheelCount wheel ((a * c) % 8) B : ℝ)*(∑ d ∈ F, (μ d:ℝ)*(Real.log B+Real.log d))

noncomputable def totalBudget (B x : ℕ) : ℝ :=
  88*((2*Real.log x - Real.log B)*(∑ d ∈ divs B x, |(μ d:ℝ)|) -
    ∑ d ∈ divs B x, |(μ d:ℝ)| * Real.log d)

theorem block_eq (B a x c : ℕ) :
    ∑ d ∈ divClass B x c, (μ d:ℝ)*mainTerm B a x d = mainBlock B a x c := by
  simp only [mainBlock, mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have eq := (mem_filter.mp hd).2
  simp only [mainTerm,eq]
  ring

theorem class_empty (B x c : ℕ) (hc : ¬ U c) : divClass B x c = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨h, z⟩ := mem_filter.mp hd
  have u := unit_of_wheel (mem_filter.mp h).2
  rw [z] at u
  exact hc u

theorem four {M : Type*} [AddCommMonoid M] (B x : ℕ) (g : ℕ → M) :
    ∑ d ∈ divs B x, g d = ∑ d ∈ divClass B x 1, g d + ∑ d ∈ divClass B x 3, g d +
      ∑ d ∈ divClass B x 5, g d + ∑ d ∈ divClass B x 7, g d := by
  rw [← sum_fiberwise_of_maps_to (fun d _ => mem_range.mpr (Nat.mod_lt d (by norm_num : 0 < 8))) g]
  have z (c : ℕ) (hc : ¬ U c) : ∑ i ∈ (divs B x).filter (fun i => i % 8 = c), g i = 0 := by
    change ∑ i ∈ divClass B x c, g i = 0
    rw [class_empty B x c hc, sum_empty]
  simp only [sum_range_succ,sum_range_zero,zero_add,z 0 (by decide),z 2 (by decide),
    z 4 (by decide),z 6 (by decide),add_zero]
  rfl

theorem main_rearrange (B a x : ℕ) :
    (∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B a x d) = mainBlock B a x 1 + mainBlock B a x 3 +
      mainBlock B a x 5 + mainBlock B a x 7 := by
  rw [four]
  simp only [block_eq]

theorem error_rearrange {B x : ℕ} (hB : 0 < B) :
    (∑ d ∈ divs B x, |(μ d:ℝ)| * errorTerm B x d) = totalBudget B x := by
  simp only [totalBudget,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hi := (mem_Icc.mp (mem_filter.mp hd).1)
  have hdpos : 0 < d := hi.1
  have xpos : 0 < x := (Nat.mul_pos hdpos hB).trans_le ((Nat.le_div_iff_mul_le hB).mp hi.2)
  have hn : (x:ℝ) ≠ 0 := by exact_mod_cast xpos.ne'
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have bn : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [errorTerm,Real.log_div (div_ne_zero hn dn) bn,Real.log_div hn dn]
  ring

theorem grouped_error {B a x : ℕ} (hB : 0 < B) (ha : U a) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % 8=a), contribution B n) -
      (mainBlock B a x 1 + mainBlock B a x 3 + mainBlock B a x 5 + mainBlock B a x 7)| ≤
      totalBudget B x := by
  simpa only [main_rearrange,error_rearrange hB] using total_error (x:=x) hB ha

end ModEightLongGrouped
end

noncomputable section
namespace ModEightLongRegLog

theorem loop_eq (init square : ℕ × ℕ) (k : ℕ) :
    (ModEightLongRegister.loop init square k).power = (ModThreeRoundedLog.loop init square k).power ∧
      (ModEightLongRegister.loop init square k).acc = (ModThreeRoundedLog.loop init square k).acc := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [ModEightLongRegister.loop,ModThreeRoundedLog.loop,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem ratio_eq (n d : ℕ) :
    ModEightLongRegister.logratio n d = ModThreeRoundedLog.logratio n d :=
  (loop_eq _ _ 25).2

def kThird : PLift (ModThreeRoundedLog.logratio 1 3 = (49946518145322860,49946518145322893)) :=
  ⟨by decide +kernel⟩

theorem logn_eq (n : ℕ) : ModEightLongRegister.logn n = ModThreeRoundedLog.logn n := by
  simp only [ModEightLongRegister.logn,ModThreeRoundedLog.logn,ratio_eq,kThird.down]

theorem lb_eq : ModEightLongRegister.lb = ModThreeRoundedLog.logn 16000000 :=
  ModThreeRegisterInputs.inputs.2.2

theorem mu_eq (d : ℕ) (hd : d ≤ 28438) :
    ModEightLongRegister.mu d =
      if d.Coprime 200560490130 then ArithmeticFunction.moebius d else 0 := by
  have h : ModThreeRegisterPrimitives.mu d = ModThreeLogCertifiedEndpoint.table.value d :=
    ModThreeRegisterInputs.inputs.1 d hd
  exact h.trans (ModThreeLogCertifiedEndpoint.table.sound d (by omega))

end ModEightLongRegLog
end

noncomputable section
namespace ModEightLongRegScan
open ModEightLongRegister

theorem scan_valid {n d : ℕ} (h : scan n d = true) : ∀ i < n, valid (d+i) = true := by
  induction n generalizing d with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [scan,Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih h.2 i (by omega)
      rwa [show d+1+i = d+(i+1) by omega] at this

theorem scan_append {m n d : ℕ} (l : scan m d = true) (r : scan n (d+m) = true) :
    scan (m+n) d = true := by
  induction m generalizing d with
  | zero => simpa using r
  | succ m ih =>
    simp only [scan,Bool.and_eq_true] at l
    rw [show m+1+n = (m+n)+1 by omega]
    simp only [scan,Bool.and_eq_true]
    exact ⟨l.1,ih l.2 (by rwa [show d+1+m = d+(m+1) by omega])⟩

set_option maxRecDepth 8192 in
theorem all : scan 20550 1 = true := by
  have h := scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (k1.down) (k129.down)) (scan_append (k257.down) (scan_append (k385.down) (k513.down)))) (scan_append (scan_append (k641.down) (k769.down)) (scan_append (k897.down) (scan_append (k1025.down) (k1153.down))))) (scan_append (scan_append (scan_append (k1281.down) (k1409.down)) (scan_append (k1537.down) (scan_append (k1665.down) (k1793.down)))) (scan_append (scan_append (k1921.down) (k2049.down)) (scan_append (k2177.down) (scan_append (k2305.down) (k2433.down)))))) (scan_append (scan_append (scan_append (scan_append (k2561.down) (k2689.down)) (scan_append (k2817.down) (scan_append (k2945.down) (k3073.down)))) (scan_append (scan_append (k3201.down) (k3329.down)) (scan_append (k3457.down) (scan_append (k3585.down) (k3713.down))))) (scan_append (scan_append (scan_append (k3841.down) (k3969.down)) (scan_append (k4097.down) (scan_append (k4225.down) (k4353.down)))) (scan_append (scan_append (k4481.down) (k4609.down)) (scan_append (k4737.down) (scan_append (k4865.down) (k4993.down))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (k5121.down) (k5249.down)) (scan_append (k5377.down) (scan_append (k5505.down) (k5633.down)))) (scan_append (scan_append (k5761.down) (k5889.down)) (scan_append (k6017.down) (scan_append (k6145.down) (k6273.down))))) (scan_append (scan_append (scan_append (k6401.down) (k6529.down)) (scan_append (k6657.down) (scan_append (k6785.down) (k6913.down)))) (scan_append (scan_append (k7041.down) (k7169.down)) (scan_append (k7297.down) (scan_append (k7425.down) (k7553.down)))))) (scan_append (scan_append (scan_append (scan_append (k7681.down) (k7809.down)) (scan_append (k7937.down) (scan_append (k8065.down) (k8193.down)))) (scan_append (scan_append (k8321.down) (k8449.down)) (scan_append (k8577.down) (scan_append (k8705.down) (k8833.down))))) (scan_append (scan_append (scan_append (k8961.down) (k9089.down)) (scan_append (k9217.down) (scan_append (k9345.down) (k9473.down)))) (scan_append (scan_append (k9601.down) (k9729.down)) (scan_append (k9857.down) (scan_append (k9985.down) (k10113.down)))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (k10241.down) (k10369.down)) (scan_append (k10497.down) (scan_append (k10625.down) (k10753.down)))) (scan_append (scan_append (k10881.down) (k11009.down)) (scan_append (k11137.down) (scan_append (k11265.down) (k11393.down))))) (scan_append (scan_append (scan_append (k11521.down) (k11649.down)) (scan_append (k11777.down) (scan_append (k11905.down) (k12033.down)))) (scan_append (scan_append (k12161.down) (k12289.down)) (scan_append (k12417.down) (scan_append (k12545.down) (k12673.down)))))) (scan_append (scan_append (scan_append (scan_append (k12801.down) (k12929.down)) (scan_append (k13057.down) (scan_append (k13185.down) (k13313.down)))) (scan_append (scan_append (k13441.down) (k13569.down)) (scan_append (k13697.down) (scan_append (k13825.down) (k13953.down))))) (scan_append (scan_append (scan_append (k14081.down) (k14209.down)) (scan_append (k14337.down) (scan_append (k14465.down) (k14593.down)))) (scan_append (scan_append (k14721.down) (k14849.down)) (scan_append (k14977.down) (scan_append (k15105.down) (k15233.down))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (k15361.down) (k15489.down)) (scan_append (k15617.down) (scan_append (k15745.down) (k15873.down)))) (scan_append (scan_append (k16001.down) (k16129.down)) (scan_append (k16257.down) (scan_append (k16385.down) (k16513.down))))) (scan_append (scan_append (scan_append (k16641.down) (k16769.down)) (scan_append (k16897.down) (scan_append (k17025.down) (k17153.down)))) (scan_append (scan_append (k17281.down) (k17409.down)) (scan_append (k17537.down) (scan_append (k17665.down) (k17793.down)))))) (scan_append (scan_append (scan_append (scan_append (k17921.down) (k18049.down)) (scan_append (k18177.down) (scan_append (k18305.down) (k18433.down)))) (scan_append (scan_append (k18561.down) (k18689.down)) (scan_append (k18817.down) (scan_append (k18945.down) (k19073.down))))) (scan_append (scan_append (scan_append (k19201.down) (k19329.down)) (scan_append (k19457.down) (scan_append (k19585.down) (k19713.down)))) (scan_append (scan_append (k19841.down) (scan_append (k19969.down) (k20097.down))) (scan_append (k20225.down) (scan_append (k20353.down) (k20481.down))))))))
  exact h

theorem valid_all (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 20550) : valid d = true := by
  have := scan_valid all (d-1) (by omega)
  rwa [show 1+(d-1) = d by omega] at this

end ModEightLongRegScan
end

noncomputable section
namespace ModEightLongRegState
open ModEightLongRegister ModEightGridLongData Finset ModEightLongResidue

noncomputable def eu (d : ℕ) : ℤ := ((P / d : ℕ) : ℤ) * mu d
noncomputable def ew (d : ℕ) : ℤ := ((ceilDiv P d : ℕ) : ℤ) * mu d
noncomputable def el (d : ℕ) : ℤ := (((logn d).1 + lb.1 : ℕ) : ℤ) * mu d
noncomputable def eh (d : ℕ) : ℤ := (((logn d).2 + lb.2 : ℕ) : ℤ) * mu d
noncomputable def es (d : ℕ) : ℤ := if mu d = 0 then 0 else ((logn d).1 : ℤ)
noncomputable def ek (d : ℕ) : ℕ := if mu d = 0 then 0 else 1

noncomputable def tot (c j : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range j, f (8*i+c)

noncomputable def expected (c j : ℕ) : State :=
  ⟨tot c j mu, tot c j (fun d => min (eu d) (ew d)),
    tot c j (fun d => max (eu d) (ew d) - min (eu d) (ew d)),
    tot c j (fun d => min (el d) (eh d)),
    tot c j (fun d => max (el d) (eh d) - min (el d) (eh d)), tot c j es⟩

theorem initial_at (c : ℕ) (hc : U c) : initial (c/2) = true := by
  rcases hc with h|h|h|h <;> subst c
  exacts [init0.down,init1.down,init2.down,init3.down]

theorem invariant (c : ℕ) (hc : U c) (j : ℕ) (hj : 8*j+c ≤ 20558) :
    rank (c/2) j = ∑ i ∈ range j, ek (8*i+c) ∧
      state (c/2) (rank (c/2) j) = expected c j := by
  have hu : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 := hc
  induction j with
  | zero =>
    have hi := initial_at c hc
    simp only [initial,decide_eq_true_eq] at hi
    refine ⟨by simp [hi.1],?_⟩
    rw [hi.1,hi.2]
    simp [expected,tot]
  | succ j ih =>
    obtain ⟨hr,hs⟩ := ih (by omega)
    have hv := ModEightLongRegScan.valid_all (8*j+c) (by omega) (by omega)
    have e0 : ¬((8*j+c) % 2 = 0) := by omega
    have e1 : (8*j+c) % 8 / 2 = c/2 := by omega
    have e2 : (8*j+c) / 8 = j := by omega
    simp only [valid,e0,e1,e2,ite_false] at hv
    by_cases hm : mu (8*j+c) = 0
    · simp only [hm,ite_true,decide_eq_true_eq] at hv
      have z : ek (8*j+c) = 0 := by simp [ek,hm]
      refine ⟨by rw [← hv,hr,sum_range_succ,z,Nat.add_zero],?_⟩
      rw [← hv,hs]
      simp only [expected,tot,sum_range_succ,eu,ew,el,eh,es,hm,mul_zero,min_self,max_self,
        sub_self,ite_true,add_zero]
    · simp only [hm,ite_false,decide_eq_true_eq] at hv
      have z : ek (8*j+c) = 1 := by simp [ek,hm]
      refine ⟨by rw [hv.1,hr,sum_range_succ,z],?_⟩
      rw [hv.2,hs]
      simp only [expected,tot,sum_range_succ,step,es,eu,ew,el,eh,hm,ite_false,add_sub_assoc]

noncomputable def J (N c : ℕ) : ℕ := (N+8-c)/8

theorem reindex {α : Type*} [AddCommMonoid α] (c N : ℕ) (hc : c < 8) (f : ℕ → α) :
    ∑ i ∈ range (J N c), f (8*i+c) = ∑ d ∈ (range (N+1)).filter (fun d => d % 8 = c), f d := by
  symm
  apply Finset.sum_nbij' (fun d => d/8) (fun i => 8*i+c)
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    simp only [mem_range,J]
    omega
  · intro i hi
    simp only [mem_range,J] at hi
    simp only [mem_filter,mem_range]
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    omega
  · intro i _
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    rw [show 8*(d/8)+c = d by omega]

end ModEightLongRegState
end

noncomputable section
namespace ModEightLongRegMoments
open ModEightLongRegister ModEightGridLongData Finset ModEightLongRegState ModEightLongGrouped
open ModEightLongResidue
open ModThreeLogLargeSum (divs)
open scoped ArithmeticFunction.Moebius

theorem to_class (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 20550) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (zero : ∀ d, mu d = 0 → f d = 0) :
    ∑ d ∈ (range (x/16000000+1)).filter (fun d => d % 8 = c), f d =
      ∑ d ∈ divClass 16000000 x c, f d := by
  have hc0 := unit_pos hc
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h, r⟩ := mem_filter.mp hd
    have h1 := mem_Icc.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), r⟩
  · intro d hd no
    obtain ⟨h, r⟩ := mem_filter.mp hd
    have le : d ≤ x/16000000 := by have := mem_range.mp h; omega
    apply zero
    rw [ModEightLongRegLog.mu_eq d (by omega)]
    have pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with z | z
      · subst z
        omega
      · exact z
    have nc : ¬ d.Coprime 200560490130 := fun hcop =>
      no (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos, le⟩, hcop⟩, r⟩)
    simp [nc]

noncomputable def kc (x c : ℕ) : ℕ := rank (c/2) (J (x/16000000) c)
noncomputable def wc (x c : ℕ) : State := state (c/2) (kc x c)

theorem class_eq (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 20550) :
    kc x c = ∑ d ∈ divClass 16000000 x c, ek d ∧ wc x c = expected c (J (x/16000000) c) := by
  have hcl := unit_lt hc
  obtain ⟨h1, h2⟩ := invariant c hc (J (x/16000000) c) (by simp only [J]; omega)
  refine ⟨?_, h2⟩
  rw [kc, h1, reindex c _ hcl (fun d => ek d),
    to_class x c hc cap (fun d => ek d) (fun d h => by simp [ek, h])]

theorem tot_eq (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 20550) (f : ℕ → ℤ)
    (zero : ∀ d, mu d = 0 → f d = 0) :
    tot c (J (x/16000000) c) f = ∑ d ∈ divClass 16000000 x c, f d := by
  rw [tot, reindex c _ (unit_lt hc) f, to_class x c hc cap f zero]

theorem mem_facts {x c d : ℕ} (cap : x/16000000 ≤ 20550) (hd : d ∈ divClass 16000000 x c) :
    1 ≤ d ∧ (mu d : ℝ) = (μ d : ℝ) := by
  obtain ⟨h, _⟩ := mem_filter.mp hd
  obtain ⟨hI, hcop⟩ := mem_filter.mp h
  have hI := mem_Icc.mp hI
  have hc : d.Coprime 200560490130 := hcop
  refine ⟨hI.1, ?_⟩
  rw [ModEightLongRegLog.mu_eq d (by omega), ite_eq_left hc]

theorem sign_bounds (s : ℤ) {p1 p2 : ℕ} {v : ℝ} (lo : (p1:ℝ) ≤ v) (hi : v ≤ (p2:ℝ)) :
    ((min ((p1:ℤ)*s) ((p2:ℤ)*s) : ℤ) : ℝ) ≤ s*v ∧
      (s:ℝ)*v ≤ ((max ((p1:ℤ)*s) ((p2:ℤ)*s) : ℤ) : ℝ) := by
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_natCast]
  rcases le_total 0 (s:ℝ) with h | h
  · exact ⟨(min_le_left _ _).trans (by nlinarith),
      (by nlinarith : (s:ℝ)*v ≤ (p2:ℝ)*s).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith),
      (by nlinarith : (s:ℝ)*v ≤ (p1:ℝ)*s).trans (le_max_left _ _)⟩

theorem recip_bounds (d : ℕ) (hd : 0 < d) :
    ((P/d : ℕ):ℝ) ≤ (2:ℝ)^56/d ∧ (2:ℝ)^56/d ≤ ((ceilDiv P d : ℕ):ℝ) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^56 = ((P:ℕ):ℝ) := by norm_num [P]
  constructor
  · rw [le_div_iff₀ hdR, two]
    exact_mod_cast Nat.div_mul_le_self P d
  · rw [div_le_iff₀ hdR, two]
    have h := Nat.lt_mul_div_succ (P+d-1) hd
    have k : P ≤ ceilDiv P d * d := by
      unfold ceilDiv
      rw [Nat.mul_succ, Nat.mul_comm d] at h
      omega
    exact_mod_cast k

theorem log_bounds (d : ℕ) (hd : 0 < d) :
    ((((logn d).1 + lb.1 : ℕ)) : ℝ) ≤ (2:ℝ)^56*(Real.log 16000000 + Real.log d) ∧
    (2:ℝ)^56*(Real.log 16000000 + Real.log d) ≤ ((((logn d).2 + lb.2 : ℕ)) : ℝ) := by
  have a := ModThreeRoundedLog.logn_sound 16000000 (by norm_num)
  have b := ModThreeRoundedLog.logn_sound d hd
  rw [ModEightLongRegLog.logn_eq d, ModEightLongRegLog.lb_eq]
  simp only [ModThreeRoundedLog.Covers, ModThreeRoundedLog.P] at a b
  push_cast at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem point (d : ℕ) (h1 : 1 ≤ d) (hmu : (mu d : ℝ) = (μ d : ℝ)) :
    ((min (eu d) (ew d) : ℤ) : ℝ) ≤ (2:ℝ)^56*((μ d:ℝ)/d) ∧
    (2:ℝ)^56*((μ d:ℝ)/d) ≤
      ((min (eu d) (ew d) + (max (eu d) (ew d) - min (eu d) (ew d)) : ℤ) : ℝ) ∧
    ((min (el d) (eh d) : ℤ) : ℝ) ≤ (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) ∧
    (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) ≤
      ((min (el d) (eh d) + (max (el d) (eh d) - min (el d) (eh d)) : ℤ) : ℝ) ∧
    ((ek d : ℕ) : ℝ) = |(μ d:ℝ)| ∧
    ((es d : ℤ) : ℝ) ≤ (2:ℝ)^56*(|(μ d:ℝ)| * Real.log d) := by
  have hd : 0 < d := h1
  have r := recip_bounds d hd
  have g := log_bounds d hd
  have sr := sign_bounds (mu d) r.1 r.2
  have sg := sign_bounds (mu d) g.1 g.2
  have hmu' : mu d = μ d := by exact_mod_cast hmu
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast h1)
  have lnd := (ModThreeRoundedLog.logn_sound d hd).1
  have two : ((ModThreeRoundedLog.P : ℕ) : ℝ) = (2:ℝ)^56 := by norm_num [ModThreeRoundedLog.P]
  rw [← ModEightLongRegLog.logn_eq d, two] at lnd
  simp only [add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (mu d : ℝ) * ((2:ℝ)^56/d) = (2:ℝ)^56*((μ d:ℝ)/d) := by rw [hmu]; ring
    rw [← e]
    exact sr.1
  · have e : (mu d : ℝ) * ((2:ℝ)^56/d) = (2:ℝ)^56*((μ d:ℝ)/d) := by rw [hmu]; ring
    rw [← e]
    exact sr.2
  · have e : (mu d : ℝ) * ((2:ℝ)^56*(Real.log 16000000+Real.log d)) =
        (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) := by rw [hmu]; ring
    rw [← e]
    exact sg.1
  · have e : (mu d : ℝ) * ((2:ℝ)^56*(Real.log 16000000+Real.log d)) =
        (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) := by rw [hmu]; ring
    rw [← e]
    exact sg.2
  · rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [ek, hmu', h]
  · by_cases z : mu d = 0
    · simp only [es, z, ite_true, Int.cast_zero]
      positivity
    · have one : |(μ d:ℝ)| = 1 := by
        rw [← hmu]
        rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp_all
      simp only [es, z, ite_false, one, one_mul, Int.cast_natCast]
      exact lnd

theorem class_moments (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 20550) :
    let F := divClass 16000000 x c
    let w := wc x c
    ((w.m:ℤ):ℝ) = ∑ d ∈ F, (μ d:ℝ) ∧
    ((w.h:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)/d) ∧
    (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)/d) ≤ ((w.h+w.dh:ℤ):ℝ) ∧
    ((w.t:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)*(Real.log 16000000+Real.log d)) ∧
    (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)*(Real.log 16000000+Real.log d)) ≤ ((w.t+w.dt:ℤ):ℝ) ∧
    ((kc x c:ℕ):ℝ) = ∑ d ∈ F, |(μ d:ℝ)| ∧
    ((w.s:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, |(μ d:ℝ)| * Real.log d) := by
  intro F w
  obtain ⟨hk, hw⟩ := class_eq x c hc cap
  have z1 : ∀ d, mu d = 0 → (fun d => min (eu d) (ew d)) d = 0 := fun d h => by simp [eu, ew, h]
  have z2 : ∀ d, mu d = 0 → (fun d => max (eu d) (ew d) - min (eu d) (ew d)) d = 0 :=
    fun d h => by simp [eu, ew, h]
  have z3 : ∀ d, mu d = 0 → (fun d => min (el d) (eh d)) d = 0 := fun d h => by simp [el, eh, h]
  have z4 : ∀ d, mu d = 0 → (fun d => max (el d) (eh d) - min (el d) (eh d)) d = 0 :=
    fun d h => by simp [el, eh, h]
  have z5 : ∀ d, mu d = 0 → es d = 0 := fun d h => by simp [es, h]
  have em : w.m = ∑ d ∈ F, mu d := by
    change (wc x c).m = _
    rw [hw]
    exact tot_eq x c hc cap mu (fun _ h => h)
  have eh0 : w.h = ∑ d ∈ F, min (eu d) (ew d) := by
    change (wc x c).h = _
    rw [hw]
    exact tot_eq x c hc cap _ z1
  have eh1 : w.h + w.dh = ∑ d ∈ F, (min (eu d) (ew d) + (max (eu d) (ew d) - min (eu d) (ew d))) := by
    change (wc x c).h + (wc x c).dh = _
    rw [hw, sum_add_distrib]
    exact congrArg₂ (· + ·) (tot_eq x c hc cap _ z1) (tot_eq x c hc cap _ z2)
  have et0 : w.t = ∑ d ∈ F, min (el d) (eh d) := by
    change (wc x c).t = _
    rw [hw]
    exact tot_eq x c hc cap _ z3
  have et1 : w.t + w.dt = ∑ d ∈ F, (min (el d) (eh d) + (max (el d) (eh d) - min (el d) (eh d))) := by
    change (wc x c).t + (wc x c).dt = _
    rw [hw, sum_add_distrib]
    exact congrArg₂ (· + ·) (tot_eq x c hc cap _ z3) (tot_eq x c hc cap _ z4)
  have es0 : w.s = ∑ d ∈ F, es d := by
    change (wc x c).s = _
    rw [hw]
    exact tot_eq x c hc cap _ z5
  have P (d : ℕ) (hd : d ∈ F) := point d (mem_facts cap hd).1 (mem_facts cap hd).2
  rw [eh1, et1, em, eh0, et0, es0, hk]
  simp only [Int.cast_sum, Nat.cast_sum, mul_sum]
  exact ⟨sum_congr rfl (fun d hd => (mem_facts cap hd).2), sum_le_sum (fun d hd => (P d hd).1),
    sum_le_sum (fun d hd => (P d hd).2.1), sum_le_sum (fun d hd => (P d hd).2.2.1),
    sum_le_sum (fun d hd => (P d hd).2.2.2.1), sum_congr rfl (fun d hd => (P d hd).2.2.2.2.1),
    sum_le_sum (fun d hd => (P d hd).2.2.2.2.2)⟩

end ModEightLongRegMoments
end

noncomputable section
namespace ModEightLongEnvelope
open Finset ModEightLongGrouped ModEightLongRegMoments ModEightLongRanks ModEightLongResidue
open ModEightGridLongData
open ModThreeLogLargeSum (divs contribution)
open scoped ArithmeticFunction.Moebius

noncomputable def longSum (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a), contribution 16000000 n

theorem signed_products {l h A B u t : ℝ} (lo : l ≤ u) (hi : u ≤ h)
    (pos : 0 ≤ u) (tl : A ≤ t) (th : t ≤ B) :
    min (l*A) (h*A) ≤ u*t ∧ u*t ≤ max (l*B) (h*B) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left tl pos)
    by_cases sign : 0 ≤ A
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right lo sign)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hi (le_of_not_ge sign))
  · refine (mul_le_mul_of_nonneg_left th pos).trans ?_
    by_cases sign : 0 ≤ B
    · exact (mul_le_mul_of_nonneg_right hi sign).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_right lo (le_of_not_ge sign)).trans (le_max_left ..)

theorem group_bounds {X Lx H Mt T β h dh tt dt l0 l1 : ℝ}
    (hX : 0 ≤ X) (hL : 1 ≤ Lx) (hβ : 0 ≤ β)
    (lo : l0 ≤ 2^56*Lx) (hi : 2^56*Lx ≤ l1)
    (hh : h ≤ 2^56*H) (hh' : 2^56*H ≤ h+dh) (ht : tt ≤ 2^56*T) (ht' : 2^56*T ≤ tt+dt) :
    3317760*X*min ((l0-2^56)*h) ((l1-2^56)*h) + 3317760*16000000*Mt*2^56*2^56 -
        β*(tt+dt)*86822723*2^56 ≤
      86822723*2^56*2^56*((3317760/86822723)*X*(Lx-1)*H + (3317760/86822723)*16000000*Mt -
        β*T) ∧
    86822723*2^56*2^56*((3317760/86822723)*X*(Lx-1)*H + (3317760/86822723)*16000000*Mt -
        β*T) ≤
      3317760*X*max ((l0-2^56)*(h+dh)) ((l1-2^56)*(h+dh)) + 3317760*16000000*Mt*2^56*2^56 -
        β*tt*86822723*2^56 := by
  have u0 : (0:ℝ) ≤ 2^56*Lx - 2^56 := by nlinarith
  have sp := signed_products (sub_le_sub_right lo (2^56)) (sub_le_sub_right hi (2^56)) u0 hh hh'
  have e : (86822723:ℝ)*2^56*2^56*((3317760/86822723)*X*(Lx-1)*H +
      (3317760/86822723)*16000000*Mt - β*T) =
      3317760*X*((2^56*Lx-2^56)*(2^56*H)) + 3317760*16000000*Mt*2^56*2^56 -
        β*(2^56*T)*86822723*2^56 := by ring
  rw [e]
  have xp : (0:ℝ) ≤ 3317760*X := mul_nonneg (by norm_num) hX
  have bp : (0:ℝ) ≤ β*86822723*2^56 := mul_nonneg (mul_nonneg hβ (by norm_num)) (by norm_num)
  have b1 := mul_le_mul_of_nonneg_left sp.1 xp
  have b2 := mul_le_mul_of_nonneg_left sp.2 xp
  have c1 := mul_le_mul_of_nonneg_left ht' bp
  have c2 := mul_le_mul_of_nonneg_left ht bp
  constructor <;> linarith

noncomputable def Good (x : ℕ) (v : Agg) (M N A : ℝ) : Prop :=
  ((3317760*(x:ℤ)*v.h0 + 3317760*16000000*v.m*PP*PP - v.t1*C*PP : ℤ) : ℝ) ≤ (DD:ℝ)*M ∧
  (DD:ℝ)*M ≤ ((3317760*(x:ℤ)*v.h1 + 3317760*16000000*v.m*PP*PP - v.t0*C*PP : ℤ) : ℝ) ∧
  ((v.num:ℤ):ℝ) = N ∧ ((v.absLog:ℤ):ℝ) ≤ (2:ℝ)^56*A

theorem good_part {x a t : ℕ} {l0 l1 : ℤ} {v : Agg} {M N A : ℝ}
    (ha : U a) (ht : U t)
    (hx : 1 ≤ Real.log x) (cap : x/16000000 ≤ 20550)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1)
    (g : Good x v M N A) :
    Good x (part a t t (x/16000000) l0 l1 v) (M + mainBlock 16000000 a x t)
      (N + ∑ d ∈ divClass 16000000 x t, |(μ d:ℝ)|)
      (A + ∑ d ∈ divClass 16000000 x t, |(μ d:ℝ)| * Real.log d) := by
  obtain ⟨cm, ch0, ch1, ct0, ct1, ck, cs⟩ := class_moments x t ht cap
  simp only [wc, kc, ModEightLongRegState.J] at cm ch0 ch1 ct0 ct1 ck cs
  have htm : t % 8 = t := Nat.mod_eq_of_lt (unit_lt ht)
  have hr0 : U ((a * t) % 8) := by
    have h := unit_mul (r := t) (by rwa [htm]) ha
    rwa [htm] at h
  have hbeta : (ModEightLongWheel.wheelCount ModThreeLogShort.wheel ((a * t) % 8)
      ((16000000:ℕ):ℝ) : ℝ) = (beta ((a * t) % 8) : ℝ) :=
    beta_eq _ hr0
  have bnn : (0:ℝ) ≤ (beta ((a * t) % 8) : ℝ) := by
    rw [← hbeta]
    positivity
  have mbe : mainBlock 16000000 a x t = (3317760/86822723)*(x:ℝ)*(Real.log x-1)*
      (∑ d ∈ divClass 16000000 x t, (μ d:ℝ)/d) +
      (3317760/86822723)*16000000*(∑ d ∈ divClass 16000000 x t, (μ d:ℝ)) -
      (beta ((a * t) % 8) : ℝ)*
        (∑ d ∈ divClass 16000000 x t, (μ d:ℝ)*(Real.log 16000000+Real.log d)) := by
    simp only [mainBlock]
    rw [hbeta]
    push_cast
    ring
  have gb := group_bounds (X := (x:ℝ)) (Mt := ∑ d ∈ divClass 16000000 x t, (μ d:ℝ))
    (by positivity) hx bnn logs.1 logs.2 ch0 (by push_cast at ch1; exact ch1) ct0
    (by push_cast at ct1; exact ct1)
  rw [← mbe] at gb
  obtain ⟨g1, g2, g3, g4⟩ := g
  unfold Good
  simp only [part, DD, C, PP] at g1 g2 ⊢
  push_cast at g1 g2 g3 g4 cm ck cs gb ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← cm] at gb
    linarith [gb.1]
  · rw [← cm] at gb
    linarith [gb.2]
  · rw [g3, ck]
  · linarith

theorem good_agg {x a : ℕ} {l0 l1 : ℤ} (ha : U a) (hx : 1 ≤ Real.log x)
    (cap : x/16000000 ≤ 20550)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    Good x (agg a (x/16000000) l0 l1)
      (mainBlock 16000000 a x 1 + mainBlock 16000000 a x 3 + mainBlock 16000000 a x 5 +
        mainBlock 16000000 a x 7)
      (∑ d ∈ divs 16000000 x, |(μ d:ℝ)|) (∑ d ∈ divs 16000000 x, |(μ d:ℝ)| * Real.log d) := by
  have g0 : Good x ⟨0,0,0,0,0,0,0⟩ 0 0 0 := by simp [Good]
  have g1 := good_part (t:=1) ha (by decide) hx cap logs g0
  have g3 := good_part (t:=3) ha (by decide) hx cap logs g1
  have g5 := good_part (t:=5) ha (by decide) hx cap logs g3
  have g7 := good_part (t:=7) ha (by decide) hx cap logs g5
  simp only [zero_add] at g7
  rw [four (g := fun d => |(μ d:ℝ)|), four (g := fun d => |(μ d:ℝ)| * Real.log d)]
  exact g7

theorem envelope {a x : ℕ} (hac : a.Coprime 8) (ha : a < 8) (hx : 3 ≤ x)
    (hd : x / 16000000 ≤ 20550)
    {l0 l1 : ℤ} (logs : (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ)) :
    ((long x a l0 l1).1 : ℝ) ≤ (DD:ℝ) * longSum a x ∧
      (DD:ℝ) * longSum a x ≤ ((long x a l0 l1).2 : ℝ) := by
  have hu := unit_of_coprime hac ha
  have hlog : (1:ℝ) ≤ Real.log x :=
    (by linarith only [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hx))
  obtain ⟨g1, g2, g3, g4⟩ := good_agg hu hlog hd logs
  have e := abs_le.mp (grouped_error (B := 16000000) (by norm_num) hu (x := x))
  have two : ((ModThreeRoundedLog.P:ℕ):ℝ) = (2:ℝ)^56 := by norm_num [ModThreeRoundedLog.P]
  have lbB : (1195298523793788101:ℝ) ≤ (2:ℝ)^56*Real.log 16000000 := by
    have h := (ModThreeRoundedLog.logn_sound 16000000 (by norm_num)).1
    rw [← ModEightLongRegLog.lb_eq, two] at h
    exact_mod_cast h
  have Npos : (0:ℝ) ≤ ∑ d ∈ divs 16000000 x, |(μ d:ℝ)| := sum_nonneg (fun _ _ => abs_nonneg _)
  have slack : 0 ≤ ((2*(l1:ℝ)-1195298523793788101) - (2*((2:ℝ)^56*Real.log x) -
      (2:ℝ)^56*Real.log 16000000)) * ∑ d ∈ divs 16000000 x, |(μ d:ℝ)| :=
    mul_nonneg (by linarith [logs.2]) Npos
  unfold longSum
  unfold totalBudget at e
  simp only [long, DD, C, PP] at g1 g2 ⊢
  push_cast at g1 g2 g3 g4 e ⊢
  rw [g3]
  constructor <;> linarith [e.1, e.2, g1, g2, g4, slack]

end ModEightLongEnvelope
end

noncomputable section
namespace ModEightLongEnvelope
open ModEightGridLongData
open ModThreeLogLargeSum (divs)
open scoped ArithmeticFunction.Moebius

theorem mu_bits (d : ℕ) (hd : d ≤ 28438) :
    ModEightLongRegister.mu d = ModThreeLogMobiusBits.value d :=
  ModThreeRegisterInputs.inputs.1 d hd

theorem envelope_double {a x : ℕ} (hac : a.Coprime 8) (ha : a < 8) (hx : 3 ≤ x)
    (cap : x/16000000 ≤ 20550) {l0 l1 : ℤ}
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    let S := ∑ d ∈ divs 16000000 x, (μ d : ℝ) *
      ∑ m ∈ ModEightLongSum.mults 16000000 x d a, Real.log (d*m : ℕ)
    ((long x a l0 l1).1 : ℝ) ≤ (DD:ℝ) * S ∧ (DD:ℝ) * S ≤ ((long x a l0 l1).2 : ℝ) := by
  intro S
  have h := envelope hac ha hx cap logs
  rwa [longSum, ModEightLongSum.sum_eq 16000000 a x (by norm_num)] at h

noncomputable def finProp : Prop := ∀ c : Fin 4, (![1,3,5,7] c).Coprime 8 ∧ ![1,3,5,7] c < 8
noncomputable instance : Decidable finProp := by unfold finProp; infer_instance
def kFin : PLift finProp := ⟨by decide +kernel⟩

theorem envelope_fin (c : Fin 4) (x : ℕ) (l0 l1 : ℤ) (hx : 3 ≤ x) (hd : x / 16000000 ≤ 20550)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ)) :
    let b := ModEightGridLongData.long x (![1,3,5,7] c) l0 l1
    let v := ((ModEightGridLongData.DD:ℤ):ℝ) * ∑ n ∈ Finset.range (x+1) with n % 8 = ![1,3,5,7] c,
      ModThreeLogLargeSum.contribution 16000000 n
    (b.1:ℝ) ≤ v ∧ v ≤ (b.2:ℝ) := by
  intro b v
  obtain ⟨r0, r8⟩ := kFin.down c
  exact envelope r0 r8 hx hd logs

end ModEightLongEnvelope
end

noncomputable section
namespace ModEightLongMass
open Finset ModThreeLogShort ModThreeLogSplit

noncomputable def cumulative (B a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a % 8),
    (ModThreeLogMass.shortMass B n + ModThreeLogMass.largeMass B n)

theorem cumulative_eq (B a x : ℕ) (hB : 1 ≤ B)
    (ht : x < (B+1)*(B+1)) (hx : x ≤ 700000000000) :
    cumulative B a x = ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a % 8),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion B hB V hV n (hn'.trans hx)] at h
  exact h.symm

def kPrimes : PLift (wheel.primeFactors.card = 11) := ⟨by decide +kernel⟩

theorem full_mass_bounds (B a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B+1)*(B+1)) (hx : x ≤ 700000000000) :
    let ψ := ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a % 8), ArithmeticFunction.vonMangoldt n
    cumulative B a x ≤ ψ ∧ ψ ≤ cumulative B a x + 11*Real.log x := by
  intro ψ
  let F := (range (x+1)).filter (fun n => n % 8 = a % 8)
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  have split : ψ = cumulative B a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [cumulative_eq B a x hB ht hx, hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime wheel <;> simp [hc]
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [kPrimes.down] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg], by linarith only [split,sup,h]⟩

end ModEightLongMass
end

noncomputable section
namespace ModEightLongInterface
open Finset ModEightLongEnvelope ModEightGridLongData

noncomputable def residue (c : Fin 4) : ℕ := ![1,3,5,7] c

noncomputable def residueProp : Prop := ∀ c : Fin 4, (residue c).Coprime 8 ∧ residue c < 8
noncomputable instance : Decidable residueProp := by unfold residueProp; infer_instance
def kResidue : PLift residueProp := ⟨by decide +kernel⟩

noncomputable def psi (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a % 8), ArithmeticFunction.vonMangoldt n

noncomputable def shortSum (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 8 = a % 8), ModThreeLogMass.shortMass 16000000 n

noncomputable def L0 (j : ℕ) : ℤ := (((512*j+255) <<< 28 : ℕ) : ℤ)

theorem logs_of_node {x j : ℕ} (lo : ((j:ℝ)+1/2-1/512)/524288 ≤ Real.log x)
    (hi : Real.log x ≤ ((j:ℝ)+1/2+1/512)/524288) :
    ((L0 j : ℤ) : ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ ((L0 j + 2^29 : ℤ) : ℝ) := by
  unfold L0
  rw [Nat.shiftLeft_eq]
  push_cast
  constructor <;> linarith

theorem power_term {x : ℕ} {l1 : ℤ} (h : (2:ℝ)^56*Real.log x ≤ l1) :
    (DD:ℝ)*(11*Real.log x) ≤ ((11*l1*C*PP : ℤ) : ℝ) := by
  unfold DD C PP
  push_cast
  linarith

theorem cumulative_split (a x : ℕ) (ha : a < 8) :
    ModEightLongMass.cumulative 16000000 a x = shortSum a x + longSum a x := by
  unfold ModEightLongMass.cumulative shortSum longSum
  rw [sum_add_distrib, Nat.mod_eq_of_lt ha]
  rfl

theorem psi_envelope {a x : ℕ} (hac : a.Coprime 8) (ha : a < 8) (hx : 3 ≤ x)
    (cap : x < 328816000000)
    {l0 l1 : ℤ} (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    ((long x a l0 l1).1 : ℝ) + (DD:ℝ)*shortSum a x ≤ (DD:ℝ)*psi a x ∧
      (DD:ℝ)*psi a x ≤ (((long x a l0 l1).2 + 11*l1*C*PP : ℤ) : ℝ) + (DD:ℝ)*shortSum a x := by
  have env := envelope hac ha hx (by omega) logs
  have mass := ModEightLongMass.full_mass_bounds 16000000 a x (by norm_num) (by omega) (by omega)
    (by omega)
  dsimp only at mass
  rw [cumulative_split a x ha] at mass
  have pw := power_term (x := x) logs.2
  have dd : (0:ℝ) ≤ (DD:ℝ) := by unfold DD C PP; positivity
  have m1 := mul_le_mul_of_nonneg_left mass.1 dd
  have m2 := mul_le_mul_of_nonneg_left mass.2 dd
  unfold psi
  push_cast at pw ⊢
  constructor
  · linarith [env.1, m1]
  · linarith [env.2, m2, pw]

theorem node_bounds (c : Fin 4) {x j : ℕ} (hx : 3 ≤ x) (cap : x < 328816000000)
    (lo : ((j:ℝ)+1/2-1/512)/524288 ≤ Real.log x)
    (hi : Real.log x ≤ ((j:ℝ)+1/2+1/512)/524288) :
    ((long x (residue c) (L0 j) (L0 j + 2^29)).1 : ℝ) + (DD:ℝ)*shortSum (residue c) x ≤
        (DD:ℝ)*psi (residue c) x ∧
      (DD:ℝ)*psi (residue c) x ≤
        (((long x (residue c) (L0 j) (L0 j + 2^29)).2 + 11*(L0 j + 2^29)*C*PP : ℤ) : ℝ) +
          (DD:ℝ)*shortSum (residue c) x := by
  obtain ⟨r0, r8⟩ := kResidue.down c
  exact psi_envelope r0 r8 hx cap (logs_of_node lo hi)

end ModEightLongInterface
end

-- The long-term input: the adapter applied to the envelope on the four classes.
namespace ModEightLongMerge

theorem long8 : ModEightGridBridge.LongInput ModEightGridBridge.longBounds :=
  ModEightGridLongAdapter.long_input_of_envelope ModEightLongEnvelope.envelope_fin

end ModEightLongMerge

-- Modulus six from the modulus three bound Conjectures.Cuts.Taskc76ab08e32ccf356d2990596,
-- which carries the margin log x: a class modulo six differs from the class modulo three only
-- by the powers of two in it, and their von Mangoldt weights add up to at most log x.
-- The argument follows Conjectures.Cuts.Taskd1a0655de05f4b03e80615bb.
namespace ModSixEvenLayer

open Finset

theorem even_part_le (x : ℕ) (hx : 1 ≤ x) (s : Finset ℕ) (hs : s ⊆ range (x + 1))
    (he : ∀ n ∈ s, n % 2 = 0) :
    ∑ n ∈ s, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
  classical
  set m := Nat.log 2 x
  have hsub : s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ (2 ^ m).divisors := by
    intro n hn
    obtain ⟨hns, hne⟩ := mem_filter.mp hn
    have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have h2 : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero (he _ hns)
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    have hle : 2 ^ k ≤ x := Nat.lt_succ_iff.mp (mem_range.mp (hs hns))
    have hkm : k ≤ m := Nat.le_log_of_pow_le (by norm_num) hle
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 2 hkm, by positivity⟩
  have h1 : ∑ n ∈ s, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
    rw [sum_filter_ne_zero]
  rw [h1]
  calc _ ≤ ∑ n ∈ (2 ^ m).divisors, ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((2 ^ m : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)

theorem six (a x : ℕ) (ha : a < 6) (hc : a.Coprime 6) (hx : 8000000000 ≤ x) :
    |∑ n ∈ range (x + 1) with n % 6 = a % 6, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤
      (x : ℝ) / (840 * Real.log x) := by
  classical
  have ha2 : a % 2 = 1 := by
    interval_cases a <;> first | rfl | (exfalso; revert hc; decide)
  have ha3 : a.Coprime 3 := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 by norm_num) hc
  have h3 := Conjectures.Cuts.Taskc76ab08e32ccf356d2990596 a x ha3 hx
  set A := (range (x + 1)).filter (fun n => n % 3 = a % 3)
  set B := (range (x + 1)).filter (fun n => n % 6 = a % 6)
  have hBA : B ⊆ A := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h1, by omega⟩
  have hsplit : ∑ n ∈ A, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ B, ArithmeticFunction.vonMangoldt n + ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n := by
    rw [← sum_sdiff hBA, add_comm]
  have hdiff0 : 0 ≤ ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdiff : ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    apply even_part_le x (by omega) (A \ B)
    · intro n hn; exact (mem_filter.mp (mem_sdiff.mp hn).1).1
    · intro n hn
      obtain ⟨hA, hB⟩ := mem_sdiff.mp hn
      have h1 := (mem_filter.mp hA).2
      have h2 : ¬ n % 6 = a % 6 := fun h => hB (mem_filter.mpr ⟨(mem_filter.mp hA).1, h⟩)
      omega
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  change |∑ n ∈ B, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤ _
  change |∑ n ∈ A, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤ _ at h3
  rw [hsplit] at h3
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

end ModSixEvenLayer

noncomputable section
namespace ModEightShortCount
open Finset ModThreeAtomTuples ModThreeBinTransfer

/-- Index the units 1, 3, 5, 7 by their two character bits. -/
def dl (n : ℕ) : ℕ :=
  if n % 8 = 1 then 0 else if n % 8 = 3 then 1 else if n % 8 = 5 then 2 else 3

def res (c : ℕ) : ℕ :=
  if c = 0 then 1 else if c = 1 then 3 else if c = 2 then 5 else 7

def unit8 (n : ℕ) : Prop := ¬ 2 ∣ n

instance (n : ℕ) : Decidable (unit8 n) := inferInstanceAs (Decidable (¬ 2 ∣ n))

theorem unit_mod {n : ℕ} (h : unit8 n) : unit8 (n % 8) := by
  unfold unit8 at *
  omega

theorem dl_lt (n : ℕ) : dl n < 4 := by
  unfold dl; split_ifs <;> omega

theorem dl_mod (n : ℕ) : dl (n % 8) = dl n := by
  simp only [dl, Nat.mod_mod]

theorem dl_mul_small : ∀ a b : Fin 8, unit8 a.val → unit8 b.val →
    dl (a.val * b.val) = dl a.val ^^^ dl b.val := by decide

theorem dl_mul {m n : ℕ} (hm : unit8 m) (hn : unit8 n) : dl (m * n) = dl m ^^^ dl n := by
  have h := dl_mul_small ⟨m % 8, Nat.mod_lt _ (by decide)⟩ ⟨n % 8, Nat.mod_lt _ (by decide)⟩
    (unit_mod hm) (unit_mod hn)
  simp only [dl_mod] at h
  rw [← dl_mod, Nat.mul_mod, dl_mod, h]

theorem res_dl_small : ∀ a : Fin 8, unit8 a.val → res (dl a.val) = a.val := by decide

theorem res_dl {n : ℕ} (hn : unit8 n) : res (dl n) = n % 8 := by
  have h := res_dl_small ⟨n % 8, Nat.mod_lt _ (by decide)⟩ (unit_mod hn)
  simpa only [dl_mod] using h

theorem dl_res {c : ℕ} (hc : c < 4) : dl (res c) = c := by
  interval_cases c <;> decide

theorem mod_eq_res {n c : ℕ} (hn : unit8 n) (hc : c < 4) : n % 8 = res c ↔ dl n = c := by
  constructor
  · intro h; rw [← dl_mod, h, dl_res hc]
  · intro h; rw [← res_dl hn, h]

theorem wheel_two : 2 ∣ ModThreeLogShort.wheel := by
  unfold ModThreeLogShort.wheel; decide

theorem wheel_three : 3 ∣ ModThreeLogShort.wheel := by
  unfold ModThreeLogShort.wheel; decide

theorem atom_coprime {B p : ℕ} (hp : p ∣ ModThreeLogShort.wheel) (hp1 : p ≠ 1) (a : Atom B) :
    ¬ p ∣ value a := by
  intro h
  have g := Nat.dvd_gcd h hp
  rw [show Nat.gcd (value a) ModThreeLogShort.wheel = 1 from a.prop.2] at g
  exact hp1 (Nat.dvd_one.mp g)

theorem product_coprime {B k p : ℕ} (pp : p.Prime) (hp : p ∣ ModThreeLogShort.wheel)
    (t : Tuple B k) : ¬ p ∣ product t := by
  unfold product
  intro h
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp h
  exact atom_coprime hp pp.one_lt.ne' (t i) hi

theorem product_unit {B k : ℕ} (t : Tuple B k) : unit8 (product t) :=
  product_coprime (by norm_num) wheel_two t

theorem xor_eq_class (a b c : ℕ) : a ^^^ b = c ↔ b = c ^^^ a := by
  constructor <;> intro h
  · rw [← h, Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [h, Nat.xor_comm c a, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Number of `k`-tuples of atoms with bin sum `i` and product in class `c`. -/
def count8 (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  ∑ t : Tuple B k, if index bin t = i ∧ dl (product t) = c then 1 else 0

/-- Packed generating value of the tuples of class `c`. -/
def ev (B : ℕ) (bin : ℕ → ℕ) (X k c : ℕ) : ℕ :=
  ∑ t : Tuple B k, if dl (product t) = c then X ^ index bin t else 0

theorem index_append {B a b : ℕ} (bin : ℕ → ℕ) (u : Tuple B a) (v : Tuple B b) :
    index bin (Fin.append u v) = index bin u + index bin v := by
  simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem product_append {B a b : ℕ} (u : Tuple B a) (v : Tuple B b) :
    product (Fin.append u v) = product u * product v := by
  simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem ev_add (B : ℕ) (bin : ℕ → ℕ) (X a b c : ℕ) :
    ev B bin X (a + b) c =
      ∑ d ∈ range 4, ev B bin X a d * ev B bin X b (c ^^^ d) := by
  unfold ev
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if dl (product t) = c then X ^ index bin t else 0 : ℕ)),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if dl (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  rw [product_append, index_append, dl_mul (product_unit u) (product_unit v), pow_add]
  have hu := dl_lt (product u)
  rw [Finset.sum_eq_single (dl (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : dl (product u) ^^^ dl (product v) = c
    · rw [ite_eq_left h, ite_eq_left ((xor_eq_class _ _ _).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((xor_eq_class _ _ _).mpr e)), mul_zero]
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd), zero_mul]
  · intro h; exact absurd (mem_range.mpr hu) h

theorem ev_word (B : ℕ) (bin : ℕ → ℕ) (X k c L : ℕ) (hL : ∀ t : Tuple B k, index bin t < L) :
    ev B bin X k c = ∑ s ∈ range L, count8 B bin k c s * X ^ s := by
  unfold ev count8
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : dl (product t) = c
  · simp only [h, and_true, ite_true]
    rw [Finset.sum_ite_eq (range L) (index bin t) (fun s => X ^ s), ite_eq_left (mem_range.mpr (hL t))]
  · simp [h]

theorem shift_count (B : ℕ) (bin : ℕ → ℕ) (s : ℕ) (hs : ∀ a : Atom B, s ≤ bin (value a))
    (k c j : ℕ) : count8 B (fun a => bin a - s) k c j = count8 B bin k c (k * s + j) := by
  unfold count8
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : index bin t = k * s + index (fun a => bin a - s) t := by
    unfold index
    have : ∑ i : Fin k, bin (value (t i)) = ∑ i : Fin k, (s + (bin (value (t i)) - s)) :=
      Finset.sum_congr rfl fun i _ => (Nat.add_sub_cancel' (hs (t i))).symm
    rw [this, Finset.sum_add_distrib]
    simp
  rw [e]
  by_cases h : dl (product t) = c <;> simp [h]

theorem count_split (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count8 B bin k c i ≤ count B bin k 1 i + count B bin k 2 i := by
  rw [count_tuples, count_tuples, count8, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h3 := product_coprime (p := 3) (by norm_num) wheel_three t
  have : product t % 3 = 1 ∨ product t % 3 = 2 := by omega
  split_ifs <;> simp_all

theorem count_small {k c i : ℕ} (hk : 1 ≤ k) (hK : k ≤ 7)
    (hi : i < ModThreePowerProfiles.keep k) :
    count8 ModThreeBasisBins.top ModThreeBasisBins.bin k c (k * ModThreeBasisBins.first + i) < 2 ^ 23 := by
  have a := ModThreePowersBound.coefficient_small (a := 1) (Or.inl rfl) hk hK hi
  have b := ModThreePowersBound.coefficient_small (a := 2) (Or.inr rfl) hk hK hi
  have s := count_split ModThreeBasisBins.top ModThreeBasisBins.bin k c (k * ModThreeBasisBins.first + i)
  omega

theorem count_zero_below (k c i : ℕ) (h : i < k * ModThreeBasisBins.first) :
    count8 ModThreeBasisBins.top ModThreeBasisBins.bin k c i = 0 := by
  unfold count8
  apply Finset.sum_eq_zero
  intro t _
  have lb : k * ModThreeBasisBins.first ≤ index ModThreeBasisBins.bin t := by
    have v := Finset.sum_le_sum (s := univ) (fun (r : Fin k) _ => ModThreeBasisBins.first_atom le_rfl (t r))
    simpa [index] using v
  rw [ite_eq_right (fun e => by omega)]

end ModEightShortCount
end

noncomputable section
namespace ModEightShortMass
open Finset ModThreeAtomTuples ModThreeBinTransfer ModEightShortCount

theorem cls_iff {B k c : ℕ} (hc : c < 4) (t : Tuple B k) :
    product t % 8 = res c ↔ dl (product t) = c :=
  mod_eq_res (product_unit t) hc

theorem weighted_power_as_tuples8 (B k x a : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = a),
      Real.log n * (ModThreeLogShort.atoms B^k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ product t % 8 = a then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem weighted_counts8 (B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count8 B bin k c i : ℝ) =
      ∑ t : Tuple B k, if index bin t ∈ S ∧ dl (product t) = c then w (index bin t) else 0 := by
  classical
  simp_rw [count8, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : dl (product t) = c
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds8 {B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    (hc : c < 4) {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (hi : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = res c),
      Real.log n * (ModThreeLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j), lowWeight k i * (count8 B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count8 B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples8 B k x _ hB, weighted_counts8, weighted_counts8]
  simp only [cls_iff hc]
  have transfer (t : Tuple B k) : (index bin t+k ≤ j → product t ≤ x) ∧
      (product t ≤ x → index bin t ≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k ≤ j ∧ dl (product t) = c
    · simp [H.1, H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

def lo8 (B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j), lowWeight k i * (count8 B bin k c i : ℝ)

def hi8 (B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count8 B bin k c i : ℝ)

def bound8 (upper : Bool) (B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, ModThreeBinShortMass.shortWeight m *
    (if upper = decide (0 ≤ ModThreeBinShortMass.shortWeight m) then hi8 B bin (m+1) c j
      else lo8 B bin (m+1) c j)

theorem short_mass_bounds8 {B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hc : c < 4) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (jh : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = res c), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
    bound8 false B bin c j ≤ mass ∧ mass ≤ bound8 true B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % 8 = res c)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, ModThreeBinShortMass.shortWeight m * v m := by
    simp only [sm, ModThreeBinShortMass.shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound8 false B bin c j ≤ (∑ n ∈ f, sm n) ∧ (∑ n ∈ f, sm n) ≤ bound8 true B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo8 B bin (m+1) c j ≤ v m ∧ v m ≤ hi8 B bin (m+1) c j :=
    weighted_power_bounds8 hB hx (by have := mem_range.mp hm; omega) hc good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ ModThreeBinShortMass.shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ ModThreeBinShortMass.shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

/-- The short-term part `D S * V` summed over `n ≤ x` in the class `res c` mod 8 lies
between the two bin bounds. -/
theorem short_term_bounds8 {c x j : ℕ} (hc : c < 4) (hx : 0 < x) (hxN : x ≤ 700000000000)
    (V : ModThreeLogSplit.AF)
    (hV : ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough ModThreeLogShort.wheel
      ↑ArithmeticFunction.zeta) ModThreeBasisBins.top * V = 1)
    (jl : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (jh : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = res c),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n
    bound8 false ModThreeBasisBins.top ModThreeBasisBins.bin c j ≤ mass ∧
      mass ≤ bound8 true ModThreeBasisBins.top ModThreeBasisBins.bin c j := by
  dsimp only
  have e : (∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = res c),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n) =
      ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 8 = res c), ∑ m ∈ range 7,
        (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms ModThreeBasisBins.top^(m+1)) n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ 700000000000 := by
      have := (Finset.mem_filter.mp hn).1; rw [Finset.mem_range] at this; omega
    exact ModThreeLogShort.short_expansion _ (by decide) V hV n hn'
  rw [e]
  exact short_mass_bounds8 (by decide) hx hc (ModThreeBasisBins.bin_good le_rfl) jl jh

end ModEightShortMass
end

noncomputable section
namespace ModEightShortFourier
open Finset

/-- Values of the trivial character and the three real characters of the unit group modulo 8. -/
structure F4 (R : Type) where
  s : R
  t : R
  u : R
  v : R

section Ring
variable {R : Type} [CommRing R]

def fwd (f : ℕ → R) : F4 R :=
  ⟨(f 0 + f 2) + (f 1 + f 3), (f 0 + f 2) - (f 1 + f 3), (f 0 + f 1) - (f 2 + f 3), (f 0 + f 3) - (f 1 + f 2)⟩

def fmul (x y : F4 R) : F4 R :=
  ⟨x.s * y.s, x.t * y.t, x.u * y.u, x.v * y.v⟩

def conv (f g : ℕ → R) (c : ℕ) : R := ∑ d ∈ range 4, f d * g (c ^^^ d)

theorem fwd_conv (f g : ℕ → R) : fwd (conv f g) = fmul (fwd f) (fwd g) := by
  simp only [fwd, fmul, conv, Finset.sum_range_succ, Finset.sum_range_zero, F4.mk.injEq]
  norm_num [Nat.xor, Nat.bitwise]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Four times the class values, recovered from the transform. -/
def inv4 (x : F4 R) (c : ℕ) : R :=
  if c = 0 then (x.s + x.t) + (x.u + x.v)
  else if c = 1 then (x.s + x.u) - (x.t + x.v)
  else if c = 2 then (x.s + x.t) - (x.u + x.v)
  else (x.s + x.v) - (x.t + x.u)

theorem inv_fwd (f : ℕ → R) {c : ℕ} (hc : c < 4) : inv4 (fwd f) c = 4 * f c := by
  interval_cases c <;> simp only [inv4, fwd] <;> norm_num <;> ring

end Ring

/-- Reduction modulo `2 ^ N`. -/
def md (N x : ℕ) : ℕ := x &&& ((1 <<< N) - 1)

/-- A representative of `a - b` modulo `2 ^ N`. -/
def sb (N a b : ℕ) : ℕ := a + ((1 <<< N) - md N b)

theorem md_eq (N x : ℕ) : md N x = x % 2 ^ N := by
  rw [md, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem md_lt (N x : ℕ) : md N x < 2 ^ N := by
  rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem md_cast (N x : ℕ) : ((md N x : ℕ) : ZMod (2 ^ N)) = x := by
  rw [md_eq, ZMod.natCast_mod]

theorem sb_cast (N a b : ℕ) : ((sb N a b : ℕ) : ZMod (2 ^ N)) = a - b := by
  rw [sb, Nat.cast_add, Nat.cast_sub, md_cast, Nat.one_shiftLeft, Nat.cast_pow, Nat.cast_ofNat]
  · rw [show ((2 : ZMod (2 ^ N))) ^ N = ((2 ^ N : ℕ) : ZMod (2 ^ N)) by push_cast; rfl,
      ZMod.natCast_self]
    ring
  · rw [Nat.one_shiftLeft]; exact (md_lt N b).le

def castF (M : ℕ) (x : F4 ℕ) : F4 (ZMod M) := ⟨x.s, x.t, x.u, x.v⟩

/-- Forward transform of four class words modulo `2 ^ N`. -/
def fwdN (N : ℕ) (P : ℕ → ℕ) : F4 ℕ :=
  let e := P 0 + P 2
  let o := P 1 + P 3
  ⟨md N (e + o), md N (sb N e o), md N (sb N (P 0 + P 1) (P 2 + P 3)),
   md N (sb N (P 0 + P 3) (P 1 + P 2))⟩

/-- Multiply the four Walsh coefficients modulo the power of two. -/
def mulN (N : ℕ) (x y : F4 ℕ) : F4 ℕ :=
  ⟨md N (x.s * y.s), md N (x.t * y.t), md N (x.u * y.u), md N (x.v * y.v)⟩

def sqN (N : ℕ) (x : F4 ℕ) : F4 ℕ := mulN N x x

/-- Four times the selected class word, reduced modulo the power of two. -/
def invN (N : ℕ) (x : F4 ℕ) (c : ℕ) : ℕ :=
  md N (if c = 0 then (x.s + x.t) + (x.u + x.v)
    else if c = 1 then sb N (x.s + x.u) (x.t + x.v)
    else if c = 2 then sb N (x.s + x.t) (x.u + x.v)
    else sb N (x.s + x.v) (x.t + x.u))

theorem fwdN_cast (N : ℕ) (P : ℕ → ℕ) :
    castF (2 ^ N) (fwdN N P) = fwd (fun c => (P c : ZMod (2 ^ N))) := by
  simp only [castF, fwdN, fwd, md_cast, sb_cast, Nat.cast_add]

theorem mulN_cast (N : ℕ) (x y : F4 ℕ) :
    castF (2 ^ N) (mulN N x y) = fmul (castF (2 ^ N) x) (castF (2 ^ N) y) := by
  simp only [castF, mulN, fmul, md_cast, Nat.cast_mul]

theorem sqN_cast (N : ℕ) (x : F4 ℕ) :
    castF (2 ^ N) (sqN N x) = fmul (castF (2 ^ N) x) (castF (2 ^ N) x) :=
  mulN_cast N x x

theorem invN_cast (N : ℕ) (x : F4 ℕ) (c : ℕ) :
    ((invN N x c : ℕ) : ZMod (2 ^ N)) = inv4 (castF (2 ^ N) x) c := by
  simp only [invN, inv4, castF]
  rw [md_cast]
  split_ifs <;> simp only [sb_cast, Nat.cast_add]

end ModEightShortFourier
end

noncomputable section
namespace ModEightShortFourier

/-- The power schedule used for level `k`. -/
def pw (N : ℕ) (b : F4 ℕ) : ℕ → F4 ℕ
  | 2 => sqN N b
  | 3 => mulN N (sqN N b) b
  | 4 => sqN N (sqN N b)
  | 5 => mulN N (sqN N (sqN N b)) b
  | 6 => sqN N (mulN N (sqN N b) b)
  | 7 => mulN N (sqN N (mulN N (sqN N b) b)) b
  | _ => b

end ModEightShortFourier

namespace ModEightShortChain
open Finset ModThreeAtomTuples ModEightShortCount ModEightShortFourier ModThreePackedRank

/-- Bins measured from the first atom bin. -/
def binS (m : ℕ) : ℕ := ModThreeBasisBins.bin m - ModThreeBasisBins.first

/-- Packed generating value of level `k`, class `c`. -/
def E (k c : ℕ) : ℕ := ev ModThreeBasisBins.top binS (2 ^ 24) k c

def EZ (M k : ℕ) (c : ℕ) : ZMod M := (E k c : ZMod M)

theorem conv_E (M a b c : ℕ) : conv (EZ M a) (EZ M b) c = EZ M (a + b) c := by
  simp only [conv, EZ, E, ev_add _ _ _ a b c]
  push_cast
  rfl

theorem fwd_congr {R : Type} [CommRing R] {f g : ℕ → R} (h : ∀ c < 4, f c = g c) :
    fwd f = fwd g := by
  simp only [fwd, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

theorem fmul_E (M a b : ℕ) : fmul (fwd (EZ M a)) (fwd (EZ M b)) = fwd (EZ M (a + b)) := by
  rw [← fwd_conv]
  exact fwd_congr (fun c _ => conv_E M a b c)

theorem chain_cast (N k : ℕ) (h2 : 2 ≤ k) (h7 : k ≤ 7) (P : ℕ → ℕ)
    (hP : ∀ c < 4, (P c : ZMod (2 ^ N)) = EZ (2 ^ N) 1 c) :
    castF (2 ^ N) (pw N (fwdN N P) k) = fwd (EZ (2 ^ N) k) := by
  have base : castF (2 ^ N) (fwdN N P) = fwd (EZ (2 ^ N) 1) :=
    (fwdN_cast N P).trans (fwd_congr hP)
  interval_cases k <;> simp only [pw, sqN_cast, mulN_cast, base, fmul_E]

theorem four_cast (N k c : ℕ) (h2 : 2 ≤ k) (h7 : k ≤ 7) (hc : c < 4) (P : ℕ → ℕ)
    (hP : ∀ c < 4, (P c : ZMod (2 ^ N)) = EZ (2 ^ N) 1 c) :
    ((invN N (pw N (fwdN N P) k) c : ℕ) : ZMod (2 ^ N)) = 4 * EZ (2 ^ N) k c := by
  rw [invN_cast, chain_cast N k h2 h7 P hP, inv_fwd _ hc]

theorem read_exact {M y T : ℕ} (hy : (y : ZMod (2 ^ M)) = 4 * (T : ZMod (2 ^ M)))
    (hyM : y < 2 ^ M) (hT : 4 * T < 2 ^ M) : y = 4 * T := by
  have e : y % 2 ^ M = (4 * T) % 2 ^ M :=
    (ZMod.natCast_eq_natCast_iff' y (4 * T) (2 ^ M)).mp (by push_cast; exact hy)
  rwa [Nat.mod_eq_of_lt hyM, Nat.mod_eq_of_lt hT] at e

/-- True level-`k` class word on `K` lanes. -/
def Wt (K k c : ℕ) : ℕ := word (2 ^ 24) K (fun s => count8 ModThreeBasisBins.top binS k c s)

theorem binS_le (a : Atom ModThreeBasisBins.top) :
    binS (value a) ≤ ModThreeBasisBins.last - ModThreeBasisBins.first := by
  unfold binS
  have := ModThreeBasisBins.le_last (show value a ≤ ModThreeBasisBins.top from
    Nat.lt_succ_iff.mp a.val.isLt)
  omega

theorem index_lt (k : ℕ) (t : Tuple ModThreeBasisBins.top k) :
    index binS t < k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1 := by
  unfold index
  have v := Finset.sum_le_sum (s := univ) (fun (r : Fin k) _ => binS_le (t r))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at v
  omega

theorem E_eq_word (k c L : ℕ) (hL : k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1 ≤ L) :
    E k c = word (2 ^ 24) L (fun s => count8 ModThreeBasisBins.top binS k c s) := by
  unfold E word
  exact ev_word _ _ _ k c L (fun t => (index_lt k t).trans_le hL)

/-- The class word `E k c` agrees with its first `K` lanes modulo `2 ^ M`, `M ≤ 24 K`. -/
theorem E_split (K k c : ℕ) : ∃ Q, E k c = Wt K k c + 2 ^ (24 * K) * Q := by
  let L := K + k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1
  have h := E_eq_word k c L (by omega)
  refine ⟨word (2 ^ 24) (L - K) (fun i => count8 ModThreeBasisBins.top binS k c (K + i)), ?_⟩
  rw [h, show L = K + (L - K) by omega, split, ← pow_mul, Nat.add_sub_cancel_left]
  rfl

theorem E_modle (M K k c : ℕ) (hM : M ≤ 24 * K) :
    EZ (2 ^ M) k c = (Wt K k c : ZMod (2 ^ M)) := by
  obtain ⟨Q, hQ⟩ := E_split K k c
  unfold EZ
  rw [hQ, show 24 * K = M + (24 * K - M) by omega, pow_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul, add_zero]

theorem E_mod4 (K k c : ℕ) :
    4 * EZ (2 ^ (24 * K + 2)) k c = 4 * (Wt K k c : ZMod (2 ^ (24 * K + 2))) := by
  obtain ⟨Q, hQ⟩ := E_split K k c
  unfold EZ
  have z : ((4 * (2 ^ (24 * K) * Q) : ℕ) : ZMod (2 ^ (24 * K + 2))) = 0 := by
    rw [show 4 * (2 ^ (24 * K) * Q) = 2 ^ (24 * K + 2) * Q by ring, Nat.cast_mul, ZMod.natCast_self,
      zero_mul]
  rw [hQ, Nat.cast_add, mul_add, show (4 : ZMod (2 ^ (24 * K + 2))) * ((2 ^ (24 * K) * Q : ℕ) :
    ZMod (2 ^ (24 * K + 2))) = ((4 * (2 ^ (24 * K) * Q) : ℕ) : ZMod (2 ^ (24 * K + 2))) by push_cast; ring,
    z, add_zero]

end ModEightShortChain
end

noncomputable section
namespace ModEightShortWords
open Finset ModThreePackedRank

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp only [word, ← Finset.sum_add_distrib, add_mul]

theorem word_smul (b n a : ℕ) (f : ℕ → ℕ) : a * word b n f = word b n (fun i => a * f i) := by
  simp only [word, Finset.mul_sum, mul_assoc]

theorem word_congr (b n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : word b n f = word b n g :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  exact word_congr b n (fun i hi => (Nat.sub_add_cancel (h i hi)).symm)

theorem word_zero (b n : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) : word b n f = 0 := by
  unfold word
  exact Finset.sum_eq_zero (fun i hi => by rw [h i (mem_range.mp hi), zero_mul])

theorem word_extend (b n e : ℕ) (f : ℕ → ℕ) (h : ∀ i, n ≤ i → i < n + e → f i = 0) :
    word b (n + e) f = word b n f := by
  rw [split, word_zero b e (fun j hj => h (n + j) (by omega) (by omega)), mul_zero, add_zero]

theorem word_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) : word (2 ^ w) n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) hf

theorem word_shl (w n s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) n f <<< (w * s) = word (2 ^ w) (s + n) (fun i => if i < s then 0 else f (i - s)) := by
  rw [Nat.shiftLeft_eq, split, word_zero _ s (fun i hi => by rw [ite_eq_left hi]), zero_add,
    ← pow_mul, mul_comm]
  congr 1
  exact word_congr _ _ (fun j _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left])

theorem word_shr (w n s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (hs : s ≤ n) :
    word (2 ^ w) n f >>> (w * s) = word (2 ^ w) (n - s) (fun j => f (s + j)) := by
  have low := word_lt w s f (fun i hi => hf i (by omega))
  rw [Nat.shiftRight_eq_div_pow, show n = s + (n - s) by omega, split, ← pow_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add,
    show s + (n - s) - s = n - s by omega]

theorem word_mod (w n t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : t ≤ n) :
    word (2 ^ w) n f % 2 ^ (w * t) = word (2 ^ w) t f := by
  rw [show n = t + (n - t) by omega, split, ← pow_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (word_lt w t f (fun i hi => hf i (by omega)))]

theorem lane_and (w i x y : ℕ) : lane w i (x &&& y) = lane w i x &&& lane w i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (j < w) <;> simp

theorem word_and (w n : ℕ) (hw : 0 < w) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  apply eq_word_from_lanes hw (Nat.and_le_left.trans_lt (word_lt w n f hf)) _
    (fun i hi => Nat.and_le_left.trans_lt (hf i hi))
  intro i hi
  rw [lane_and, lane_word w n f hf hi, lane_word w n g hg hi]

theorem and_ones (w x : ℕ) (hx : x < 2 ^ w) : x &&& (2 ^ w - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- Regroup `t` lanes of width `w` into one lane of width `w * t`. -/
theorem regroup (w t B : ℕ) (e : ℕ → ℕ → ℕ) :
    word (2 ^ w) (t * B) (fun L => e (L % t) (L / t)) =
      word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) := by
  induction B with
  | zero => simp [word]
  | succ B ih =>
    have e1 : word (2 ^ (w * t)) (B + 1) (fun b => word (2 ^ w) t (fun r => e r b)) =
        word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) +
          (2 ^ (w * t)) ^ B * word (2 ^ w) t (fun r => e r B) := by
      rw [split]; simp [word]
    rw [Nat.mul_succ, split, ih, e1]
    congr 1
    congr 1
    · rw [← pow_mul, ← pow_mul]; ring_nf
    · apply word_congr
      intro r hr
      have h1 : (t * B + r) % t = r := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have h2 : (t * B + r) / t = B := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, zero_add]
      simp only [h1, h2]


open Polynomial in
/-- Polynomial with coefficients `f i` for `i < n`. -/
def wpoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range n, C (f i) * X ^ i

open Polynomial in
theorem eval_wpoly (b n : ℕ) (f : ℕ → ℕ) : (wpoly n f).eval b = word b n f := by
  simp only [wpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, word]

open Polynomial in
theorem coeff_wpoly (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (wpoly n f).coeff i = if i < n then f i else 0 := by
  simp only [wpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range n) i f]
  simp only [mem_range]

open Polynomial in
theorem natDegree_wpoly (n : ℕ) (f : ℕ → ℕ) : (wpoly n f).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

/-- Coefficient `L` of the product of two truncated sequences. -/
def conv (f g : ℕ → ℕ) (n m L : ℕ) : ℕ :=
  ∑ x ∈ antidiagonal L, (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0)

theorem conv_high (f g : ℕ → ℕ) (n m L : ℕ) (h : n + m ≤ L + 1) : conv f g n m L = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro x hx
  have := mem_antidiagonal.mp hx
  by_cases a : x.1 < n
  · rw [ite_eq_left a, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right a, zero_mul]

open Polynomial in
theorem word_mul (b n m : ℕ) (f g : ℕ → ℕ) :
    word b n f * word b m g = word b (n + m) (conv f g n m) := by
  rw [← eval_wpoly, ← eval_wpoly, ← eval_mul]
  have deg : (wpoly n f * wpoly m g).natDegree < n + m + 1 :=
    (natDegree_mul_le).trans_lt (by have := natDegree_wpoly n f; have := natDegree_wpoly m g; omega)
  rw [eval_eq_sum_range' deg, ← word_extend b (n + m) 1 (conv f g n m)
    (fun i h1 h2 => conv_high f g n m i (by omega))]
  unfold word
  refine Finset.sum_congr rfl (fun L _ => ?_)
  rw [coeff_mul]
  simp only [coeff_wpoly, conv]

theorem single_word (w t : ℕ) (v : ℕ) (ht : 0 < t) :
    word (2 ^ w) t (fun r => if r = 0 then v else 0) = v := by
  rw [word, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr; rw [ite_eq_right hr, zero_mul]
  · intro h; exact absurd (mem_range.mpr ht) h

theorem sparse_word (B : ℕ) (c : ℕ → ℕ) :
    word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then c L else 0) =
      word (2 ^ 384) B (fun b => c (16 * b)) := by
  have h := regroup 24 16 B (fun r b => if r = 0 then c (16 * b + r) else 0)
  rw [show (24 : ℕ) * 16 = 384 by norm_num] at h
  calc word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then c L else 0)
      = word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then c (16 * (L / 16) + L % 16) else 0) :=
        word_congr _ _ (fun L _ => by rw [Nat.div_add_mod])
    _ = word (2 ^ 384) B (fun b => word (2 ^ 24) 16 (fun r => if r = 0 then c (16 * b + r) else 0)) := h
    _ = word (2 ^ 384) B (fun b => c (16 * b)) := by
        apply word_congr
        intro b _
        rw [← single_word 24 16 (c (16 * b)) (by norm_num)]
        apply word_congr
        intro r _
        split_ifs with hr
        · rw [hr, add_zero]
        · rfl

/-- Mask selecting the first lane of every block of 16 lanes. -/
theorem mask_word (B : ℕ) :
    word (2 ^ 384) B (fun _ => 2 ^ 24 - 1) =
      word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then 2 ^ 24 - 1 else 0) :=
  (sparse_word B (fun _ => 2 ^ 24 - 1)).symm

theorem block_stat (n d B : ℕ) (g p : ℕ → ℕ) (hc : ∀ L, conv g p n d L < 2 ^ 24) :
    (word (2 ^ 24) n g * word (2 ^ 24) d p) &&& word (2 ^ 384) B (fun _ => 2 ^ 24 - 1) =
      word (2 ^ 384) B (fun b => conv g p n d (16 * b)) := by
  let T := 16 * B + (n + d)
  let ind : ℕ → ℕ := fun L => if L % 16 = 0 ∧ L < 16 * B then 2 ^ 24 - 1 else 0
  have e1 : word (2 ^ 24) T (conv g p n d) = word (2 ^ 24) (n + d) (conv g p n d) := by
    rw [show T = (n + d) + 16 * B by ring]
    exact word_extend _ _ _ _ (fun i h1 _ => conv_high g p n d i (by omega))
  have e2 : word (2 ^ 24) T ind =
      word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then 2 ^ 24 - 1 else 0) := by
    rw [word_extend _ _ _ _ (fun i h1 _ => ite_eq_right (fun h => by omega))]
    exact word_congr _ _ (fun L hL => by simp only [hL, and_true])
  have e3 : word (2 ^ 24) T (fun L => conv g p n d L &&& ind L) =
      word (2 ^ 24) (16 * B) (fun L => if L % 16 = 0 then conv g p n d L else 0) := by
    rw [word_extend _ _ _ _ (fun i h1 _ => by
      simp only [ind]; rw [ite_eq_right (fun h => by omega), Nat.and_zero])]
    apply word_congr
    intro L hL
    simp only [ind, hL, and_true]
    split_ifs
    · exact and_ones 24 _ (hc L)
    · exact Nat.and_zero _
  rw [word_mul, mask_word, ← e1, ← e2, word_and 24 T (by norm_num) _ ind (fun L _ => hc L)
    (fun L _ => by simp only [ind]; split_ifs <;> norm_num), e3, sparse_word]

end ModEightShortWords



end

noncomputable section
namespace ModEightShortCompact
open Finset ModThreePackedRank

/-- `G` copies of `v` at spacing `L`. -/
def rep (L G v : ℕ) : ℕ := ((1 <<< (L * G)) - 1) / ((1 <<< L) - 1) * v

theorem rep_eq (L G v : ℕ) (hL : 0 < L) : rep L G v = word (2 ^ L) G (fun _ => v) := by
  have h := ModThreeBitCompact.repeat_eq L G v hL
  simpa only [ModThreeBitCompact.repeatWord, rep, Nat.one_shiftLeft] using h

theorem rep_bit (L G v bl j : ℕ) (hL : 0 < L) (hv : v < 2 ^ L) (hb : bl < G) (hj : j < L) :
    (rep L G v).testBit (L * bl + j) = v.testBit j := by
  rw [rep_eq L G v hL]
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word L G (fun _ => v) (fun _ _ => hv) hb)
  simpa [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj] using e

/-- Merge pairs of blocks: each block of `S * h` bits holds `h` values of `w` bits. -/
def cstep (S w h G x : ℕ) : ℕ :=
  let m := rep (2 * S * h) G ((1 <<< (w * h)) - 1)
  (x &&& m) ||| ((x >>> ((S - w) * h)) &&& (m <<< (w * h)))

def Layout (S w G h x : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ bl < G, ∀ i < h, ∀ j < w, x.testBit (S * h * bl + w * i + j) = (f (bl * h + i)).testBit j

theorem cstep_sound {S w G h x : ℕ} (f : ℕ → ℕ) (hw : 0 < w) (hS : w ≤ S) (hh : 0 < h)
    (old : Layout S w (2 * G) h x f) : Layout S w G (2 * h) (cstep S w h G x) f := by
  let L := 2 * S * h
  let k := w * h
  let low := 2 ^ k - 1
  have hL : 0 < L := by dsimp [L]; have := Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh; exact this
  have hk : 2 * k ≤ L := by dsimp [k, L]; nlinarith
  have hpos := Nat.two_pow_pos k
  have lv : low < 2 ^ L := by
    dsimp [low]
    exact (Nat.sub_lt hpos one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv : (low <<< k) < 2 ^ L := by
    rw [Nat.shiftLeft_eq]
    have : low * 2 ^ k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by dsimp [low]; omega) hpos
    rw [← pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have spread : rep L G low <<< k = rep L G (low <<< k) := by
    simp only [rep, Nat.shiftLeft_eq, Nat.mul_assoc]
  intro bl hb i hi j hj
  have pos : S * (2 * h) * bl + w * i + j = L * bl + (w * i + j) := by dsimp [L]; ring
  have ij : w * i + j < L := by
    have : w * i + j < w * (2 * h) := by nlinarith
    dsimp [L]; nlinarith
  change ((x &&& rep L G ((1 <<< k) - 1)) ||| ((x >>> ((S - w) * h)) &&&
    (rep L G ((1 <<< k) - 1) <<< k))).testBit _ = _
  rw [Nat.one_shiftLeft]
  change ((x &&& rep L G low) ||| ((x >>> ((S - w) * h)) &&& (rep L G low <<< k))).testBit _ = _
  rw [pos, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, spread,
    rep_bit _ _ _ _ _ hL hv hb ij, rep_bit _ _ _ _ _ hL lv hb ij, Nat.testBit_shiftLeft]
  by_cases ci : i < h
  · have ji : w * i + j < k := by dsimp [k]; nlinarith
    simp only [low, Nat.testBit_two_pow_sub_one, ji, decide_true, Bool.and_true,
      Nat.not_le.mpr ji, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
    have o := old (2 * bl) (by omega) i ci j hj
    rw [show bl * (2 * h) + i = 2 * bl * h + i by ring]
    rw [← o]; congr 1; dsimp [L]; ring
  · obtain ⟨l, rfl⟩ : ∃ l, i = h + l := ⟨i - h, by omega⟩
    have hl : l < h := by omega
    have jlo : k ≤ w * (h + l) + j := by dsimp [k]; nlinarith
    have jhi : w * (h + l) + j - k < k := by
      have : w * l + j < w * h := by nlinarith
      dsimp [k]; rw [show w * (h + l) + j - w * h = w * l + j by rw [mul_add]; omega]; exact this
    have nlt : ¬ (w * (h + l) + j < k) := by omega
    simp only [low, Nat.testBit_two_pow_sub_one, nlt, jhi, jlo, decide_true, decide_false,
      Bool.and_false, Bool.false_or, Bool.and_true]
    have o := old (2 * bl + 1) (by omega) l hl j hj
    rw [show bl * (2 * h) + (h + l) = (2 * bl + 1) * h + l by ring, ← o]
    congr 1
    have e1 : (S - w) * h + w * h = S * h := by
      rw [← add_mul, Nat.sub_add_cancel hS]
    dsimp [L]
    nlinarith [e1]

def compactN (S w n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | d + 1, x => cstep S w (2 ^ d) (n / 2 ^ (d + 1)) (compactN S w n d x)

theorem layout_all {S w n G : ℕ} (hw : 0 < w) (hS : w ≤ S) (d x : ℕ) (f : ℕ → ℕ)
    (size : n = G * 2 ^ d) (initial : Layout S w n 1 x f) :
    Layout S w G (2 ^ d) (compactN S w n d x) f := by
  induction d generalizing G with
  | zero => simpa [compactN, size] using initial
  | succ d ih =>
    have sd : n = (2 * G) * 2 ^ d := by rw [size, pow_succ]; ring
    have old := ih (G := 2 * G) sd
    have nd : n / 2 ^ (d + 1) = G := by rw [size, Nat.mul_div_left _ (Nat.two_pow_pos _)]
    rw [compactN, nd, pow_succ']
    exact cstep_sound f hw hS (Nat.two_pow_pos _) old

theorem final_size (S w x h : ℕ) (hS : w ≤ S) (hh : 0 < h) (hw : 0 < w) :
    cstep S w h 1 x < 2 ^ (w * (2 * h)) := by
  have rr : rep (2 * S * h) 1 ((1 <<< (w * h)) - 1) = 2 ^ (w * h) - 1 := by
    rw [rep_eq _ _ _ (Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh), Nat.one_shiftLeft]
    simp [word]
  simp only [cstep, rr]
  have cap : 2 ^ (w * h) - 1 < 2 ^ (w * h) := by have := Nat.two_pow_pos (w * h); omega
  have cap2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith : w * h ≤ w * (2 * h))
  apply Nat.or_lt_two_pow ((Nat.and_le_right.trans_lt cap).trans_le cap2) (Nat.and_lt_two_pow _ ?_)
  rw [Nat.shiftLeft_eq, show w * (2 * h) = w * h + w * h by ring, pow_add]
  exact Nat.mul_lt_mul_of_pos_right cap (Nat.two_pow_pos _)

/-- Compaction of `2 ^ (d+1)` values of `w` bits stored at spacing `S`. -/
theorem compress (S w d : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (d + 1), f i < 2 ^ w) :
    compactN S w (2 ^ (d + 1)) (d + 1) (word (2 ^ S) (2 ^ (d + 1)) f) =
      word (2 ^ w) (2 ^ (d + 1)) f := by
  let n := 2 ^ (d + 1)
  let x := word (2 ^ S) n f
  have fS : ∀ i < n, f i < 2 ^ S := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by norm_num) hS)
  have init : Layout S w n 1 x f := by
    intro bl hb i hi j hj
    have zero : i = 0 := by omega
    have bit := congrArg (fun v : ℕ => v.testBit j) (lane_word S n f fS hb)
    have hj' : j < S := by omega
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj', decide_true,
      Bool.true_and] at bit
    subst zero
    simpa [x, mul_comm] using bit
  have all := layout_all (n := n) (G := 1) hw hS (d + 1) x f (by simp [n]) init
  have bound : compactN S w n (d + 1) x < 2 ^ (w * n) := by
    rw [compactN, show n / 2 ^ (d + 1) = 1 from Nat.div_self (Nat.two_pow_pos _)]
    simpa only [n, pow_succ'] using final_size S w (compactN S w n d x) (2 ^ d) hS
      (Nat.two_pow_pos _) hw
  apply eq_word_from_lanes hw bound _ hf
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have bit := all 0 (by decide) i hi j hj
    simp only [Nat.mul_zero, zero_add, Nat.zero_mul] at bit
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true,
      Bool.true_and] using bit
  · have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ j)
    have small : lane w i (compactN S w n (d + 1) x) < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (small.trans_le cap), Nat.testBit_lt_two_pow ((hf i hi).trans_le cap)]

end ModEightShortCompact
end

noncomputable section
namespace ModEightShortEngine
open ModEightShortFourier

def lanes (k : ℕ) : ℕ := 13903453 - k * 1893160
def width (k : ℕ) : ℕ := 24 * lanes k + 2
def ones (n : ℕ) : ℕ := ((1 <<< (24 * n)) - 1) / ((1 <<< 24) - 1)

/-- Level-one class word on `n` lanes, read from the histogram `h`. -/
def base (h n c : ℕ) : ℕ := (h >>> (609216 + 4 * c)) &&& (ones n * 15)

def power (h k : ℕ) : F4 ℕ := pw (width k) (fwdN (width k) (base h (lanes k + 1))) k

def fourw (h k c : ℕ) : ℕ := invN (width k) (power h k) c

def word (h k c : ℕ) : ℕ := if k = 1 then base h (lanes 1) c else fourw h k c / 4

def high17 (k : ℕ) : ℕ := ones (lanes k) * ((1 <<< 24) - (1 <<< 17))

def bad (h k c : ℕ) : ℕ := word h k c &&& high17 k

def mu (k : ℕ) : ℕ :=
  if k = 1 then 628877 else if k = 2 then 510554 else if k = 3 then 392232 else if k = 4 then 273909 else if k = 5 then 155587 else if k = 6 then 37264 else 1

def sigma (k : ℕ) : ℕ :=
  if k = 1 then 12 else if k = 2 then 4 else if k = 3 then 12 else if k = 4 then 4 else if k = 5 then 12 else if k = 6 then 4 else 1296956

def polyR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => polyR f n + f n * (1 <<< (24 * n))

def coef (i l : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then l / 8 else if i = 2 then l % 8 else if i = 3 then 1 else l

def plen (k i : ℕ) : ℕ := if i < 3 then 16 else k

def spoly (k i : ℕ) : ℕ := polyR (coef i) (plen k i)

def dmask (n : ℕ) : ℕ := ((1 <<< (384 * n)) - 1) / ((1 <<< 384) - 1) * ((1 <<< 24) - 1)

def shifted (h k c : ℕ) : ℕ := word h k c <<< (24 * sigma k)

def full (h k c i : ℕ) : ℕ := (shifted h k c * spoly k i) &&& dmask (mu k + 121768)

structure Low where
  l0 : ℕ
  lw : ℕ
  lh : ℕ
  ll : ℕ

def low (h k c : ℕ) : Low :=
  let R := (1 <<< 384) - 1
  let cut := (1 <<< (384 * mu k)) - 1
  let a := full h k c 0 &&& cut
  ⟨a % R, a / R % R, (full h k c 1 &&& cut) % R, (full h k c 2 &&& cut) % R⟩

def win (h k c i : ℕ) : ℕ :=
  if i < 3 then full h k c i >>> (384 * mu k)
  else ((shifted h k c >>> (384 * (mu k - 1))) * spoly k i &&& dmask 121769) >>> 384

def window (h k c : ℕ) : ℕ :=
  (win h k c 0 <<< 0) + (win h k c 1 <<< 24) +
    (win h k c 2 <<< 48) + (win h k c 3 <<< 72) +
    (win h k c 4 <<< 96)

structure Level where
  lows : List Low
  packed : List ℕ
  ok : ℕ

/-- Level `k`: seeds below the first node, the twenty node statistics packed in
128-bit digits (five statistics per class and node), and the sum of the checks. -/
def level (h k : ℕ) : Level :=
  ⟨[low h k 0, low h k 1, low h k 2, low h k 3],
   (List.range 4).map (fun c => ModEightShortCompact.compactN 384 128 131072 17 (window h k c)),
   bad h k 0 + bad h k 1 + bad h k 2 + bad h k 3⟩

/-- One class of a convolution level, evaluated independently. -/
structure Column where
  head : Low
  samples : ℕ
  overflow : ℕ

def column (h k c : ℕ) : Column :=
  ⟨low h k c, ModEightShortCompact.compactN 384 128 131072 17 (window h k c), bad h k c⟩

/-- Assemble the four independently checked class words into one level. -/
def fromColumns (h k : ℕ) (a : {z // z = column h k 0}) (b : {z // z = column h k 1})
    (c : {z // z = column h k 2}) (d : {z // z = column h k 3}) : {z // z = level h k} :=
  ⟨⟨[a.val.head, b.val.head, c.val.head, d.val.head],
    [a.val.samples, b.val.samples, c.val.samples, d.val.samples],
    a.val.overflow + b.val.overflow + c.val.overflow + d.val.overflow⟩,
    by rw [a.property, b.property, c.property, d.property]; rfl⟩

end ModEightShortEngine
end

noncomputable section
namespace ModEightShortRows
open Finset ModThreeSmallBinSieve ModThreeOffsetWord ModThreePackedRank ModThreeOffsetScalar
open ModEightShortWords (word_congr)

/-- Four packed counts (classes `1, 3, 5, 7` mod 8, four bits each) for every bin of one row. -/
def four8 (key keep prev : ℕ) : ℕ :=
  let v := endpoints key keep
  let l := live v prev
  let l := l ^^^ (l &&& badP v 3 1431655766 1227133513 2)
  let mask := badP v 8 536870912 4311810305 3
  let cnt := fun a => population (l &&& (mask >>> a))
  ModEightShortCompact.compactN 96 24 32768 15
    (cnt 1 + (cnt 3 <<< 4) + (cnt 5 <<< 8) + (cnt 7 <<< 12))

def cnt8 (l e a : ℕ) : ℕ :=
  ((Ioc l e).filter (fun m => m.Coprime 200560490130 ∧ m % 8 = a)).card

def kPat3 : PLift (∀ (r : Fin 3) (j : Fin 32),
    ((1227133513 <<< r.val).testBit j.val) = decide (j.val % 3 = r.val)) := ⟨by decide +kernel⟩

def kPat8 : PLift (∀ (r : Fin 8) (a : Fin 8) (j : Fin 32), 1 ≤ a.val →
    (((4311810305 <<< r.val) >>> a.val).testBit j.val) = decide ((j.val + a.val) % 8 = r.val)) :=
  ⟨by decide +kernel⟩

def kWheel : PLift (200560490130 = 3 * ∏ i : Fin 10, prime i) := ⟨by decide +kernel⟩

def kPrimes : PLift (∀ i : Fin 10, (prime i).Prime) := ⟨by decide +kernel⟩

theorem coprime_iff (m : ℕ) :
    m.Coprime 200560490130 ↔ ¬ 3 ∣ m ∧ ∀ i : Fin 10, ¬ prime i ∣ m := by
  rw [kWheel.down, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
  simp only [Finset.mem_univ, true_implies]
  apply and_congr
  · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  · apply forall_congr'
    intro i
    rw [Nat.coprime_comm, (kPrimes.down i).coprime_iff_not_dvd]

theorem pat3_bit (e j : ℕ) (hj : j < 32) (je : j ≤ e) :
    (1227133513 <<< (e % 3)).testBit j = decide (3 ∣ e - j) := by
  have h := kPat3.down ⟨e % 3, Nat.mod_lt _ (by decide)⟩ ⟨j, hj⟩
  simp only at h
  rw [h]
  congr 1
  apply propext
  omega

theorem pat8_bit (e j a : ℕ) (hj : j < 32) (je : j ≤ e) (ha : 1 ≤ a) (ha' : a < 8) :
    ((4311810305 <<< (e % 8)) >>> a).testBit j = decide ((e - j) % 8 = a) := by
  have h := kPat8.down ⟨e % 8, Nat.mod_lt _ (by decide)⟩ ⟨a, ha'⟩ ⟨j, hj⟩ ha
  simp only at h
  rw [h]
  congr 1
  apply propext
  omega

theorem bitW {n : ℕ} {h : ℕ → ℕ} (hv : Valid n h) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j < 96) :
    (W n h).testBit (96 * i + j) = (h i).testBit j := by
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word 96 n h hv hi)
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at e
  rw [← e, W, add_comm]

theorem limitW {n : ℕ} {h : ℕ → ℕ} (hv : Valid n h) : W n h < 2 ^ (96 * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (by norm_num) hv

theorem and_shr {n : ℕ} (g f : ℕ → ℕ) (a : ℕ) (hg : ∀ i < n, g i < 2 ^ 32) (hf : Valid n f)
    (ha : a ≤ 64) :
    W n g &&& (W n f >>> a) = W n (fun i => g i &&& (f i >>> a)) := by
  have gv : Valid n g := fun i hi => (hg i hi).trans_le (by norm_num)
  have rv : Valid n (fun i => g i &&& (f i >>> a)) := fun i hi =>
    (Nat.and_le_left.trans_lt (hg i hi)).trans_le (by norm_num)
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 96 ∧ p = 96 * q + j :=
    ⟨p / 96, p % 96, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases hq : q < n
  · rw [Nat.testBit_and, bitW gv hq hj, bitW rv hq hj, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
    by_cases hj32 : j < 32
    · rw [show a + (96 * q + j) = 96 * q + (a + j) by ring, bitW hf hq (by omega)]
    · have z : (g q).testBit j = false := Nat.testBit_lt_two_pow ((hg q hq).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z, Bool.false_and, Bool.false_and]
  · have big : 2 ^ (96 * n) ≤ 2 ^ (96 * q + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((limitW gv).trans_le big),
      Nat.testBit_lt_two_pow ((limitW rv).trans_le big), Bool.false_and]

theorem bad_eq (e : ℕ → ℕ) (he : ∀ i < n, e i ≤ 16000000) (p m pat b : ℕ) (hp : 0 < p)
    (hp31 : p ≤ 31) (low : 2 ^ 32 ≤ p * m) (high : p * m < 2 ^ 32 + p) (hm : m ≤ 2 ^ 32)
    (hb : b ≤ 6) (hpb : p ≤ 2 ^ b) (hpat : pat <<< (2 ^ b - 1) < 2 ^ 64) :
    badP (W n e) p m pat b = W n (fun i => pat <<< (e i % p)) := by
  unfold badP
  rw [ModThreeOffsetActual.ones_word, ModThreeOffsetActual.rem_eq, ModThreeOffsetActual.move_eq,
    word_scale, ModThreeOffsetPrime.rem_word e hp hp31 low high hm he,
    ModThreeOffsetMove.move_word _ _ hb (fun i _ => (Nat.mod_lt _ hp).trans_le (by omega))
      (fun i _ => by simpa only [one_mul] using hpat)]
  apply W_congr
  intro i _
  have r : e i % p < 2 ^ b := (Nat.mod_lt _ hp).trans_le hpb
  have r64 : e i % p < 64 := r.trans_le (by
    calc 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hb
      _ = 64 := by norm_num)
  rw [one_mul, ModThreeOffsetMove.small_count ⟨b, by omega⟩ ⟨e i % p, r64⟩ r]

/-- Bits of the class mask of one bin. -/
def hit (d e a : ℕ) : ℕ :=
  (ModThreeOffsetLive.liveScalar d e ^^^ (ModThreeOffsetLive.liveScalar d e &&&
    (1227133513 <<< (e % 3)))) &&& ((4311810305 <<< (e % 8)) >>> a)

theorem hit_small (d e a : ℕ) (hd : d ≤ 32) : hit d e a < 2 ^ 32 := by
  have l := ModThreeOffsetLive.live_small d e hd
  unfold hit
  apply Nat.and_le_left.trans_lt
  apply Nat.xor_lt_two_pow l (Nat.and_le_left.trans_lt l)

theorem hit_bit (d e a j : ℕ) (hj : j < 32) (hd : d ≤ e) (ha : 1 ≤ a) (ha' : a < 8) :
    (hit d e a).testBit j = true ↔ j < d ∧ (e - j).Coprime 200560490130 ∧ (e - j) % 8 = a := by
  unfold hit
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  by_cases h : j < d
  · have je : j ≤ e := (h.le.trans hd)
    rw [pat3_bit e j hj je, pat8_bit e j a hj je ha ha', coprime_iff]
    have lm := ModThreeOffsetLive.live_mark d e j hj hd
    cases hx : (ModThreeOffsetLive.liveScalar d e).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      intro ⟨_, ⟨_, hp⟩, _⟩
      exact absurd (lm.mpr ⟨h, hp⟩) (by simp [hx])
    · have lt := lm.mp hx
      by_cases h3 : 3 ∣ e - j <;> simp [h, h3, lt.2]
  · have lm := ModThreeOffsetLive.live_mark d e j hj hd
    have hx : (ModThreeOffsetLive.liveScalar d e).testBit j = false := by
      cases hx : (ModThreeOffsetLive.liveScalar d e).testBit j
      · rfl
      · exact absurd (lm.mp hx).1 h
    simp [hx, h]

theorem window_count (u d : ℕ) (hd : d ≤ u) (P : ℕ → Prop) [DecidablePred P] :
    ((range d).filter (fun j => P (u - j))).card = ((Ioc (u - d) u).filter P).card := by
  apply card_bij (fun j _ => u - j)
  · intro j hj
    obtain ⟨h, a⟩ := mem_filter.mp hj
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, a⟩
  · intro i hi j hj eq
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro m hm
    obtain ⟨h, a⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    have eq : u - (u - m) = m := by omega
    exact ⟨u - m, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [eq] using a⟩, eq⟩

theorem hit_count (l e a : ℕ) (hl : l ≤ e) (width : e - l ≤ 32) (ha : 1 ≤ a) (ha' : a < 8) :
    ModThreePopulation.population32 (hit (e - l) e a) = cnt8 l e a := by
  rw [ModThreePopulation.population32_eq_card _ (hit_small _ _ _ width), cnt8]
  have e1 : ((range 32).filter (fun j => (hit (e - l) e a).testBit j)) =
      (range (e - l)).filter (fun j => (e - j).Coprime 200560490130 ∧ (e - j) % 8 = a) := by
    ext j
    simp only [mem_filter, mem_range]
    by_cases hj : j < 32
    · rw [hit_bit _ _ _ _ hj (Nat.sub_le _ _) ha ha']
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hj, h1, h2⟩
    · constructor
      · rintro ⟨h, _⟩; omega
      · rintro ⟨h, _⟩; omega
  rw [e1, window_count e (e - l) (Nat.sub_le _ _) (fun m => m.Coprime 200560490130 ∧ m % 8 = a),
    Nat.sub_sub_self hl]

theorem cnt8_le (l e a : ℕ) (width : e - l ≤ 32) : cnt8 l e a ≤ 4 := by
  unfold cnt8
  rw [← Finset.card_range 4]
  apply Finset.card_le_card_of_injOn (fun m => (m - (l + 1)) / 8)
  · intro m hm
    obtain ⟨hy, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hy
    apply Finset.mem_range.mpr
    change (m - (l + 1)) / 8 < 4
    omega
  · intro x hx y hy eq
    obtain ⟨hxl, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyl, hy'⟩ := Finset.mem_filter.mp hy
    have ex := hx'.2
    have ey := hy'.2
    have hx0 := (Finset.mem_Ioc.mp hxl).1
    have hy0 := (Finset.mem_Ioc.mp hyl).1
    change (x - (l + 1)) / 8 = (y - (l + 1)) / 8 at eq
    omega

/-- The packed nibble value of one bin. -/
def nib (l e : ℕ) : ℕ := ∑ a ∈ range 4, cnt8 l e (ModEightShortCount.res a) * 16 ^ a

theorem nib_lt (l e : ℕ) (width : e - l ≤ 32) : nib l e < 2 ^ 24 := by
  unfold nib
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := cnt8_le l e 1 width
  have := cnt8_le l e 3 width
  have := cnt8_le l e 5 width
  have := cnt8_le l e 7 width
  norm_num [ModEightShortCount.res]
  omega

theorem four8_counts (key keep prev : ℕ) (l e : ℕ → ℕ) (h : ∀ i < n, l i ≤ e i)
    (width : ∀ i < n, e i - l i ≤ 32) (capE : ∀ i < n, e i ≤ 16000000)
    (input : endpoints key keep = W n e)
    (diff : W n e - (((W n e <<< 96) % cap) + prev) = W n (fun i => e i - l i)) :
    four8 key keep prev = word (2 ^ 24) n (fun i => nib (l i) (e i)) := by
  let d := fun i => e i - l i
  have hd : ∀ i < n, d i ≤ 32 := width
  have liveW : live (W n e) prev = W n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i)) := by
    rw [ModThreeOffsetActual.live_eq, diff]
    exact ModThreeOffsetLive.live_word d e hd capE
  have lv : Valid n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i)) := fun i hi =>
    (ModThreeOffsetLive.live_small _ _ (hd i hi)).trans_le (by norm_num)
  have b3 := bad_eq e capE 3 1431655766 1227133513 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := bad_eq e capE 8 536870912 4311810305 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 : Valid n (fun i => 1227133513 <<< (e i % 3)) := fun i _ => by
    have := Nat.mod_lt (e i) (show 0 < 3 by norm_num)
    show 1227133513 <<< (e i % 3) < 2 ^ 96
    rw [Nat.shiftLeft_eq]
    calc 1227133513 * 2 ^ (e i % 3) ≤ 1227133513 * 2 ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 96 := by norm_num
  have v8 : Valid n (fun i => 4311810305 <<< (e i % 8)) := fun i _ => by
    have := Nat.mod_lt (e i) (show 0 < 8 by norm_num)
    show 4311810305 <<< (e i % 8) < 2 ^ 96
    rw [Nat.shiftLeft_eq]
    calc 4311810305 * 2 ^ (e i % 8) ≤ 4311810305 * 2 ^ 7 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 96 := by norm_num
  have l3 : live (W n e) prev ^^^ (live (W n e) prev &&& badP (W n e) 3 1431655766 1227133513 2) =
      W n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i) ^^^
        (ModThreeOffsetLive.liveScalar (d i) (e i) &&& (1227133513 <<< (e i % 3)))) := by
    rw [liveW, b3, word_and _ _ lv v3, word_xor _ _ lv]
    intro i hi
    exact (Nat.and_le_left.trans_lt (lv i hi))
  have small3 : ∀ i < n, ModThreeOffsetLive.liveScalar (d i) (e i) ^^^
      (ModThreeOffsetLive.liveScalar (d i) (e i) &&& (1227133513 <<< (e i % 3))) < 2 ^ 32 := by
    intro i hi
    have l := ModThreeOffsetLive.live_small (d i) (e i) (hd i hi)
    exact Nat.xor_lt_two_pow l (Nat.and_le_left.trans_lt l)
  have cntW (a : ℕ) (ha : 1 ≤ a) (ha' : a < 8) :
      population ((live (W n e) prev ^^^ (live (W n e) prev &&&
        badP (W n e) 3 1431655766 1227133513 2)) &&& (badP (W n e) 8 536870912 4311810305 3 >>> a)) =
      W n (fun i => cnt8 (l i) (e i) a) := by
    rw [l3, b8, and_shr _ _ a small3 v8 (by omega), ModThreeOffsetActual.population_eq]
    change ModThreePackedPopulation.packedPopulation _ (W n (fun i => hit (d i) (e i) a)) = _
    rw [ModThreePackedPopulation.word_population (fun i => hit (d i) (e i) a)
      (fun i hi => hit_small (d i) (e i) a (hd i hi))]
    apply W_congr
    intro i hi
    exact hit_count (l i) (e i) a (h i hi) (width i hi) ha ha'
  unfold four8
  dsimp only
  rw [input, cntW 1 le_rfl (by norm_num), cntW 3 (by norm_num) (by norm_num),
    cntW 5 (by norm_num) (by norm_num), cntW 7 (by norm_num) (by norm_num)]
  simp only [word_left, word_add]
  have hn : n = 2 ^ (14 + 1) := by unfold n; norm_num
  have c := ModEightShortCompact.compress 96 24 14 (by norm_num) (by norm_num) (fun i => nib (l i) (e i))
    (fun i hi => nib_lt _ _ (width i (by rw [hn]; exact hi)))
  rw [← hn] at c
  have inner : W n (fun i => cnt8 (l i) (e i) 1 + (cnt8 (l i) (e i) 3 <<< 4) +
      (cnt8 (l i) (e i) 5 <<< 8) + (cnt8 (l i) (e i) 7 <<< 12)) =
      word (2 ^ 96) n (fun i => nib (l i) (e i)) := by
    unfold W
    apply word_congr
    intro i _
    norm_num [nib, Finset.sum_range_succ, Nat.shiftLeft_eq, ModEightShortCount.res]
  rw [inner, show (32768 : ℕ) = n from rfl, show (15 : ℕ) = 14 + 1 from rfl, c]

open ModThreeBasisBins ModThreeBasisRows ModThreeMicroAnchor in
theorem row_counts (r : ℕ) (hr : r < 209) :
    four8 (ModThreeRowData.data r).1 (retain r) (ModThreeRowData.data r).2 =
      word (2 ^ 24) n (fun i => nib (left (origin r + i)) (endpoint (origin r + i))) := by
  let e (i : ℕ) := endpoint (origin r + i)
  let l (i : ℕ) := left (origin r + i)
  have lower (i : ℕ) (hi : i < n) : l i ≤ e i ∧ e i - l i ≤ 32 := by
    have ii : i < 32768 := hi
    apply ModThreeBasisWidth.interval_bounds <;> unfold origin <;> omega
  have valid (i : ℕ) (_ : i < n) : e i ≤ 16000000 := min_le_left ..
  have v : Valid n e := fun i hi => (valid i hi).trans_lt (by decide)
  have row : endpoints (bound (anchorIndex r)) (retain r) = W n e := row_endpoints r hr
  have prev : W n (ModThreeEdgeBinding.preceding e (left (origin r))) = W n l := by
    apply W_congr
    intro i _
    by_cases h : i = 0
    · simp [ModThreeEdgeBinding.preceding, e, l, h]
    · simp only [ModThreeEdgeBinding.preceding, h, ite_false, l, e, left]
      rw [ite_eq_right (by unfold origin; omega), show origin r + (i - 1) = origin r + i - 1 by omega]
  have diff : W n e - (((W n e <<< 96) % cap) + left (origin r)) = W n (fun i => e i - l i) := by
    rw [ModThreeEdgeBinding.preceding_word _ _ v, prev,
      ModThreeOffsetWord.word_sub _ _ (fun i hi => (lower i hi).1)]
  rw [ModThreeRowData.metadata r hr]
  exact four8_counts _ _ _ l e (fun i hi => (lower i hi).1) (fun i hi => (lower i hi).2) valid row diff

end ModEightShortRows


end

noncomputable section
namespace ModEightShortHist
open Finset ModThreePackedRank ModThreeAtomTuples ModEightShortCount ModThreeBasisBins ModEightShortWords

theorem bit_word {w n : ℕ} {h : ℕ → ℕ} (hv : ∀ i < n, h i < 2 ^ w) {i : ℕ} (hi : i < n) {j : ℕ}
    (hj : j < w) : (word (2 ^ w) n h).testBit (w * i + j) = (h i).testBit j := by
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word w n h hv hi)
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at e
  rw [← e, add_comm]

theorem and_shr (w K N s : ℕ) (g f : ℕ → ℕ) (hg : ∀ i < K, g i < 2 ^ (w - s))
    (hf : ∀ i < N, f i < 2 ^ w) (hs : s ≤ w) (hK : K ≤ N) (hw : 0 < w) :
    word (2 ^ w) K g &&& (word (2 ^ w) N f >>> s) = word (2 ^ w) K (fun i => g i &&& (f i >>> s)) := by
  have gv : ∀ i < K, g i < 2 ^ w := fun i hi =>
    (hg i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rv : ∀ i < K, (g i &&& (f i >>> s)) < 2 ^ w := fun i hi => Nat.and_le_left.trans_lt (gv i hi)
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < w ∧ p = w * q + j :=
    ⟨p / w, p % w, Nat.mod_lt _ hw, by rw [Nat.div_add_mod]⟩
  by_cases hq : q < K
  · rw [Nat.testBit_and, bit_word gv hq hj, bit_word rv hq hj, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hjs : j + s < w
    · rw [show s + (w * q + j) = w * q + (j + s) by ring, bit_word hf (by omega) hjs, add_comm s j]
    · have z : (g q).testBit j = false := Nat.testBit_lt_two_pow ((hg q hq).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z, Bool.false_and, Bool.false_and]
  · have big : 2 ^ (w * K) ≤ 2 ^ (w * q + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((word_lt w K g gv).trans_le big),
      Nat.testBit_lt_two_pow ((word_lt w K _ rv).trans_le big), Bool.false_and]

def join (R : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => R i
  | d + 1, i => join R d i + (join R d (i + 2 ^ d) <<< (786432 * 2 ^ d))

theorem join_eq (R F : ℕ → ℕ) (d i : ℕ)
    (hR : ∀ r, i ≤ r → r < i + 2 ^ d → R r = word (2 ^ 24) 32768 (fun t => F (32768 * r + t))) :
    join R d i = word (2 ^ 24) (32768 * 2 ^ d) (fun L => F (32768 * i + L)) := by
  induction d generalizing i with
  | zero => simpa [join] using hR i le_rfl (by simp)
  | succ d ih =>
    have e2 : 32768 * 2 ^ (d + 1) = 32768 * 2 ^ d + 32768 * 2 ^ d := by ring
    have e3 : (2 : ℕ) ^ (786432 * 2 ^ d) = (2 ^ 24) ^ (32768 * 2 ^ d) := by
      rw [← pow_mul]; ring_nf
    rw [join, ih i (fun r h1 h2 => hR r h1 (by rw [pow_succ]; omega)),
      ih (i + 2 ^ d) (fun r h1 h2 => hR r (by omega) (by rw [pow_succ]; omega)), e2, split,
      Nat.shiftLeft_eq, e3, mul_comm (word _ _ _) ((2 ^ 24) ^ _)]
    congr 2
    apply word_congr
    intro L _
    congr 1
    ring

theorem atom_min {B : ℕ} (a : Atom B) : 37 ≤ value a := by
  have small : ∀ r : Fin 37, r.val.Coprime ModThreeLogShort.wheel → r.val = 1 := by decide
  by_contra! h
  exact (Nat.ne_of_gt a.prop.1) (small ⟨value a, h⟩ a.prop.2)

def hcount (a b : ℕ) : ℕ := (univ.filter (fun x : Atom top => bin (value x) = b ∧ value x % 8 = a)).card

theorem cnt8_eq (a b : ℕ) (hb : 0 < b) (hb' : b / 256 ≤ 59000) :
    ModEightShortRows.cnt8 (left b) (endpoint b) a = hcount a b := by
  classical
  unfold hcount ModEightShortRows.cnt8
  symm
  apply Finset.card_bij (fun x _ => value x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have cell := (bin_interval (atom_min x) (Nat.lt_succ_iff.mp x.val.isLt) hb').mp hx.1
    exact ⟨cell, x.prop.2, hx.2⟩
  · intro x _ y _ h
    exact Subtype.ext (Fin.ext h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hl := left_pos hb
    have hu : endpoint b ≤ top := min_le_left ..
    let x : Atom top := ⟨⟨m, by omega⟩, by exact ⟨by dsimp; omega, hm.2.1⟩⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(bin_interval (atom_min x) (Nat.lt_succ_iff.mp x.val.isLt) hb').mpr hm.1, hm.2.2⟩

theorem count1 (c s : ℕ) (hc : c < 4) :
    count8 top ModEightShortChain.binS 1 c s = hcount (res c) (first + s) := by
  classical
  let e := Equiv.funUnique (Fin 1) (Atom top)
  rw [count8, hcount, Finset.card_filter]
  refine Fintype.sum_equiv e _ _ ?_
  intro t
  have f := first_atom le_rfl (t 0)
  have hu : unit8 (value (t 0)) :=
    atom_coprime wheel_two (by norm_num) (t 0)
  have i1 : index ModEightShortChain.binS t = ModEightShortChain.binS (value (t 0)) := by
    simp [index]
  have p1 : product t = value (t 0) := by simp [product]
  have et : e t = t 0 := rfl
  have key : (ModEightShortChain.binS (value (t 0)) = s ∧ dl (value (t 0)) = c) ↔
      (bin (value (t 0)) = first + s ∧ value (t 0) % 8 = res c) := by
    rw [mod_eq_res hu hc]
    unfold ModEightShortChain.binS
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [i1, p1, et]
  by_cases h : ModEightShortChain.binS (value (t 0)) = s ∧ dl (value (t 0)) = c
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mpr h'))]

theorem nibble (l e t : ℕ) (ht : t < 4) (width : e - l ≤ 32) :
    (ModEightShortRows.nib l e >>> (4 * t)) &&& 15 = ModEightShortRows.cnt8 l e (res t) := by
  have h1 := ModEightShortRows.cnt8_le l e 1 width
  have h2 := ModEightShortRows.cnt8_le l e 3 width
  have h3 := ModEightShortRows.cnt8_le l e 5 width
  have h4 := ModEightShortRows.cnt8_le l e 7 width
  rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [ModEightShortRows.nib, Finset.sum_range_succ, Finset.sum_range_zero]
  interval_cases t <;> norm_num [res] <;> omega

/-- Lane `L` of the joined histogram: the packed counts of bin `1867776 + L`. -/
def F (L : ℕ) : ℕ := ModEightShortRows.nib (left (1867776 + L)) (endpoint (1867776 + L))

theorem F_lt (L : ℕ) (hL : L < 12166509) : F L < 2 ^ 24 := by
  apply ModEightShortRows.nib_lt
  have := ModThreeBasisWidth.interval_bounds (j := 1867776 + L) (by omega) (by omega)
  exact this.2

theorem F_zero (L : ℕ) (h1 : 6829166 ≤ L) (h2 : L < 12166509) : F L = 0 := by
  have hb : last < 1867776 + L := by unfold last; omega
  unfold F ModEightShortRows.nib
  apply Finset.sum_eq_zero
  intro a _
  rw [cnt8_eq _ _ (by omega) (by omega), hcount]
  have : (univ.filter (fun x : Atom top => bin (value x) = 1867776 + L ∧ value x % 8 = res a)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ ⟨hx, _⟩
    have := le_last (m := value x) (Nat.lt_succ_iff.mp x.val.isLt)
    rw [hx] at this
    omega
  rw [this, Finset.card_empty, zero_mul]

theorem ones_eq (n : ℕ) : ModEightShortEngine.ones n = word (2 ^ 24) n (fun _ => 1) := by
  have h := ModThreeBitCompact.repeat_eq 24 n 1 (by norm_num)
  simpa only [ModThreeBitCompact.repeatWord, mul_one, ModEightShortEngine.ones, Nat.one_shiftLeft] using h

theorem lanes_le (k : ℕ) (hk : 1 ≤ k) : ModEightShortEngine.lanes k + 1 ≤ 12141125 := by
  unfold ModEightShortEngine.lanes; omega

theorem base_eq (R : ℕ → ℕ) (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => F (32768 * r + t)))
    (n c : ℕ) (hK : n ≤ 12141125) (hc : c < 4) :
    ModEightShortEngine.base (join R 8 0) n c = ModEightShortChain.Wt n 1 c := by
  have hj := join_eq R F 8 0 (fun r _ h2 => hR r (by simpa using h2))
  simp only [Nat.mul_zero, zero_add] at hj
  have ext : join R 8 0 = word (2 ^ 24) 12166509 F := by
    rw [hj, show (12166509 : ℕ) = 32768 * 2 ^ 8 + 3777901 by norm_num,
      word_extend _ _ _ _ (fun i h1 h2 => F_zero i (by omega) (by omega))]
  have shr : join R 8 0 >>> 609216 = word (2 ^ 24) 12141125 (fun s => F (25384 + s)) := by
    rw [ext, show (609216 : ℕ) = 24 * 25384 by norm_num,
      word_shr 24 12166509 25384 F (fun i hi => F_lt i hi) (by norm_num)]
  unfold ModEightShortEngine.base
  rw [Nat.shiftRight_add, shr, ones_eq,
    mul_comm (word _ _ _) 15, word_smul, Nat.land_comm,
    and_shr 24 _ 12141125 (4 * c) _ _ (fun i _ => by
      simp only [mul_one]
      calc (15 : ℕ) < 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (24 - 4 * c) := Nat.pow_le_pow_right (by norm_num) (by omega))
      (fun i hi => F_lt _ (by omega)) (by omega) hK (by norm_num)]
  unfold ModEightShortChain.Wt
  apply word_congr
  intro s hs
  have width := (ModThreeBasisWidth.interval_bounds (j := 1867776 + (25384 + s)) (by omega)
    (by have := hK; omega)).2
  have fs : 1867776 + (25384 + s) = first + s := by unfold first; omega
  rw [mul_one, Nat.land_comm, F, nibble _ _ c hc width,
    cnt8_eq _ _ (by omega) (by omega), count1 c s hc, fs]

end ModEightShortHist

end

noncomputable section
namespace ModEightShortLevel
open Finset ModThreePackedRank ModEightShortWords ModEightShortCount ModEightShortChain

theorem dmask_eq (n : ℕ) : ModEightShortEngine.dmask n = word (2 ^ 384) n (fun _ => 2 ^ 24 - 1) := by
  have h := ModEightShortCompact.rep_eq 384 n ((1 <<< 24) - 1) (by norm_num)
  rw [Nat.one_shiftLeft] at h
  exact h

theorem polyR_eq (f : ℕ → ℕ) (n : ℕ) : ModEightShortEngine.polyR f n = word (2 ^ 24) n f := by
  induction n with
  | zero => simp [ModEightShortEngine.polyR, word]
  | succ n ih => rw [ModEightShortEngine.polyR, ih, word, word, sum_range_succ, Nat.one_shiftLeft, pow_mul]

theorem spoly_eq (k i : ℕ) :
    ModEightShortEngine.spoly k i = word (2 ^ 24) (ModEightShortEngine.plen k i) (ModEightShortEngine.coef i) :=
  polyR_eq _ _

theorem conv_eq (g p : ℕ → ℕ) (n d L : ℕ) :
    conv g p n d L = ∑ l ∈ range d, (if l ≤ L ∧ L - l < n then g (L - l) * p l else 0) := by
  unfold conv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (if b < n then g b else 0) * (if a < d then p a else 0)) L]
  have e1 : ∀ l ∈ range (L + 1), (if L - l < n then g (L - l) else 0) * (if l < d then p l else 0) =
      if l < d then (if l ≤ L ∧ L - l < n then g (L - l) * p l else 0) else 0 := by
    intro l hl
    have := mem_range.mp hl
    by_cases a : l < d <;> by_cases b : L - l < n <;> simp [a, b, show l ≤ L by omega]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_subset_zero_on_sdiff
  · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
  · intro l hl
    simp only [mem_sdiff, mem_filter, mem_range] at hl
    rw [ite_eq_right (fun h => by omega)]
  · intro l hl
    simp only [mem_filter, mem_range] at hl
    rw [ite_eq_left ⟨by omega, hl.2.2⟩]

theorem conv_le (g p : ℕ → ℕ) (n d L B : ℕ) (hg : ∀ x, g x ≤ B) :
    conv g p n d L ≤ (∑ l ∈ range d, p l) * B := by
  rw [conv_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · rw [mul_comm (p l)]; exact Nat.mul_le_mul_right _ (hg _)
  · exact Nat.zero_le _

theorem four_word (K : ℕ) (f : ℕ → ℕ) (hf : ∀ i < K, f i < 2 ^ 24) :
    4 * word (2 ^ 24) K f < 2 ^ (24 * K + 2) := by
  have := word_lt 24 K f hf
  rw [pow_add]
  omega

theorem count_high (k c s : ℕ)
    (hs : k * (ModThreeBasisBins.last - ModThreeBasisBins.first) < s) :
    count8 ModThreeBasisBins.top binS k c s = 0 := by
  unfold count8
  apply Finset.sum_eq_zero
  intro t _
  have := index_lt k t
  rw [ite_eq_right (fun e => by omega)]

theorem small_of_and (x : ℕ) (hx : x < 2 ^ 24) (h : x &&& (2 ^ 24 - 2 ^ 17) = 0) : x < 2 ^ 17 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj24 : j < 24
  · have b := congrArg (fun z => z.testBit j) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at b
    have m : (2 ^ 24 - 2 ^ 17 : ℕ).testBit j = true := by
      have e : (2 ^ 24 - 2 ^ 17 : ℕ) = (2 ^ 7 - 1) <<< 17 := by norm_num
      rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      omega
    rw [m, Bool.and_true] at b
    exact b
  · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem word_zero_iff (K : ℕ) (f : ℕ → ℕ) (hf : ∀ i < K, f i < 2 ^ 24) (h : word (2 ^ 24) K f = 0) :
    ∀ i < K, f i = 0 := by
  intro i hi
  have := lane_word 24 K f hf hi
  rw [h] at this
  simpa [lane] using this.symm

theorem lanes_keep (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) :
    ModEightShortEngine.lanes k ≤ ModThreePowerProfiles.keep k := by
  unfold ModEightShortEngine.lanes ModThreePowerProfiles.keep ModThreeFourierWindow.slots
    ModThreeFourierRound.keepThrough ModThreePowerProfiles.lastNodeIndex ModThreeBasisBins.first
  rw [max_eq_right hk]
  omega

/-- True level word lanes are below `2 ^ 23`. -/
theorem lane23 (k c s : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hs : s < ModEightShortEngine.lanes k) :
    count8 ModThreeBasisBins.top binS k c s < 2 ^ 23 := by
  have shift := shift_count ModThreeBasisBins.top ModThreeBasisBins.bin ModThreeBasisBins.first
    (fun a => ModThreeBasisBins.first_atom le_rfl a) k c s
  change count8 ModThreeBasisBins.top binS k c s = _ at shift
  rw [shift]
  exact count_small hk hk7 (hs.trans_le (lanes_keep k hk hk7))

/-- Semantics of the level word, from the kernel checks. -/
theorem word_true (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ModEightShortEngine.word (ModEightShortHist.join R 8 0) k c = Wt (ModEightShortEngine.lanes k) k c ∧
      ∀ s < ModEightShortEngine.lanes k, count8 ModThreeBasisBins.top binS k c s < 2 ^ 17 := by
  set h := ModEightShortHist.join R 8 0 with hdef
  let K := ModEightShortEngine.lanes k
  have hw : ModEightShortEngine.word h k c = Wt K k c := by
    unfold ModEightShortEngine.word
    by_cases k1 : k = 1
    · subst k1
      rw [ite_eq_left rfl]
      exact ModEightShortHist.base_eq R hR _ c (by unfold ModEightShortEngine.lanes; norm_num) hc
    · rw [ite_eq_right k1]
      have h2 : 2 ≤ k := by omega
      have hK1 := ModEightShortHist.lanes_le k hk
      have hN : ModEightShortEngine.width k = 24 * K + 2 := rfl
      have hP : ∀ c < 4, (ModEightShortEngine.base h (K + 1) c : ZMod (2 ^ ModEightShortEngine.width k)) =
          EZ (2 ^ ModEightShortEngine.width k) 1 c := by
        intro c' hc'
        rw [ModEightShortHist.base_eq R hR (K + 1) c' hK1 hc', hN, E_modle _ (K + 1) 1 c' (by omega)]
      have four := four_cast (ModEightShortEngine.width k) k c h2 hk7 hc
        (ModEightShortEngine.base h (K + 1)) hP
      rw [hN, E_mod4] at four
      have eq := read_exact (M := 24 * K + 2) (T := Wt K k c) four
        (by rw [← hN]; exact ModEightShortFourier.md_lt _ _)
        (four_word K _ (fun s hs => (lane23 k c s hk hk7 hs).trans (by norm_num)))
      change ModEightShortFourier.invN (24 * K + 2) (ModEightShortFourier.pw (24 * K + 2)
        (ModEightShortFourier.fwdN (24 * K + 2) (ModEightShortEngine.base h (K + 1))) k) c / 4 = _
      rw [eq, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨hw, ?_⟩
  have zero : (ModEightShortEngine.word h k c &&& ModEightShortEngine.high17 k) = 0 := by
    unfold ModEightShortEngine.bad at chk
    omega
  have hf : ∀ s < K, count8 ModThreeBasisBins.top binS k c s < 2 ^ 24 := fun s hs =>
    (lane23 k c s hk hk7 hs).trans (by norm_num)
  rw [hw, ModEightShortEngine.high17, ModEightShortHist.ones_eq, Nat.one_shiftLeft, Nat.one_shiftLeft,
    mul_comm, word_smul, Wt, word_and 24 K (by norm_num) _ _ hf
      (fun _ _ => by simp only [mul_one]; norm_num)] at zero
  intro s hs
  apply small_of_and _ (hf s hs)
  have := word_zero_iff K _ (fun i hi => Nat.and_le_left.trans_lt (hf i hi)) zero s hs
  simpa only [mul_one] using this

end ModEightShortLevel

end

noncomputable section
namespace ModEightShortStats
open Finset ModThreePackedRank ModEightShortWords ModEightShortCount ModEightShortChain ModEightShortLevel
open ModEightShortEngine (mu sigma lanes coef plen)

def jn (m : ℕ) : ℕ := 11955180 + 16 * m

def cnt (k c i : ℕ) : ℕ := count8 ModThreeBasisBins.top ModThreeBasisBins.bin k c i

def off (k : ℕ) : ℕ := k * ModThreeBasisBins.first - sigma k

def ua (k c L : ℕ) : ℕ := if L < sigma k then 0 else count8 ModThreeBasisBins.top binS k c (L - sigma k)

/-- Node statistic `i` of level `k`, class `c`, node `m`. -/
def st (k c i m : ℕ) : ℕ := ∑ l ∈ range (plen k i), coef i l * cnt k c (jn m - l)

theorem facts (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) :
    16 * mu k + off k = 11955180 ∧ sigma k ≤ k * ModThreeBasisBins.first ∧ 1 ≤ sigma k ∧
      1 ≤ mu k ∧ 16 * (mu k + 121767) + 1 = sigma k + lanes k := by
  unfold off ModEightShortEngine.mu ModEightShortEngine.sigma ModEightShortEngine.lanes ModThreeBasisBins.first
  interval_cases k <;> norm_num

theorem binS_count (k c s : ℕ) :
    count8 ModThreeBasisBins.top binS k c s = cnt k c (k * ModThreeBasisBins.first + s) :=
  shift_count ModThreeBasisBins.top ModThreeBasisBins.bin ModThreeBasisBins.first
    (fun a => ModThreeBasisBins.first_atom le_rfl a) k c s

theorem ua_eq (k c L : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) : ua k c L = cnt k c (L + off k) := by
  obtain ⟨_, hs, _, _, _⟩ := facts k hk hk7
  unfold ua
  split_ifs with h
  · rw [cnt, count_zero_below]
    unfold off; omega
  · have e : k * ModThreeBasisBins.first + (L - sigma k) = L + off k := by unfold off; omega
    rw [binS_count, e]

theorem coef_sum (k i : ℕ) (hk7 : k ≤ 7) (hi : i < 5) : ∑ l ∈ range (plen k i), coef i l ≤ 112 := by
  unfold ModEightShortEngine.plen ModEightShortEngine.coef
  interval_cases i <;> interval_cases k <;> decide

theorem shifted_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ModEightShortEngine.shifted (ModEightShortHist.join R 8 0) k c = word (2 ^ 24) (sigma k + lanes k) (ua k c) := by
  obtain ⟨hw, _⟩ := word_true R hR k c hk hk7 hc chk
  rw [ModEightShortEngine.shifted, hw, Wt, word_shl]
  apply word_congr
  intro L _
  unfold ua
  rfl

theorem ua_small (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ∀ L < sigma k + lanes k, ua k c L ≤ 2 ^ 17 - 1 := by
  obtain ⟨_, hb⟩ := word_true R hR k c hk hk7 hc chk
  intro L hL
  unfold ua
  split_ifs with h
  · exact Nat.zero_le _
  · have := hb (L - sigma k) (by omega)
    omega

theorem conv_bound (g : ℕ → ℕ) (n k i L : ℕ) (hk7 : k ≤ 7) (hi : i < 5)
    (hg : ∀ x < n, g x ≤ 2 ^ 17 - 1) : conv g (coef i) n (plen k i) L < 2 ^ 24 := by
  rw [conv_eq]
  calc ∑ l ∈ range (plen k i), (if l ≤ L ∧ L - l < n then g (L - l) * coef i l else 0)
      ≤ ∑ l ∈ range (plen k i), coef i l * (2 ^ 17 - 1) := by
        apply Finset.sum_le_sum
        intro l _
        split_ifs with h
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ (hg _ h.2)
        · exact Nat.zero_le _
    _ = (∑ l ∈ range (plen k i), coef i l) * (2 ^ 17 - 1) := by rw [Finset.sum_mul]
    _ ≤ 112 * (2 ^ 17 - 1) := Nat.mul_le_mul_right _ (coef_sum k i hk7 hi)
    _ < 2 ^ 24 := by norm_num

theorem lt_pow (w : ℕ) (hw : 24 < w) : (2 : ℕ) ^ 24 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw

theorem conv_node (k c i m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hm : m ≤ 121767) :
    conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (16 * (mu k + m)) = st k c i m := by
  obtain ⟨e1, _, _, hmu, e5⟩ := facts k hk hk7
  have hp : plen k i ≤ 16 := by unfold ModEightShortEngine.plen; split_ifs <;> omega
  rw [conv_eq, st]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := mem_range.mp hl
  rw [ite_eq_left ⟨by nlinarith, by omega⟩, ua_eq k c _ hk hk7, mul_comm]
  congr 2
  unfold jn; omega

theorem full_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (hi : i < 5)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ModEightShortEngine.full (ModEightShortHist.join R 8 0) k c i = word (2 ^ 384) (mu k + 121768)
      (fun b => conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (16 * b)) := by
  rw [ModEightShortEngine.full, shifted_eq R hR k c hk hk7 hc chk, spoly_eq, dmask_eq]
  exact block_stat _ _ _ _ _ (fun L => conv_bound _ _ k i L hk7 hi (ua_small R hR k c hk hk7 hc chk))

theorem win_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (hi : i < 5)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ModEightShortEngine.win (ModEightShortHist.join R 8 0) k c i = word (2 ^ 384) 121768 (st k c i) := by
  obtain ⟨e1, _, _, hmu, e5⟩ := facts k hk hk7
  unfold ModEightShortEngine.win
  split_ifs with h3
  · rw [full_eq R hR k c i hk hk7 hc hi chk, word_shr 384 _ (mu k) _
      (fun b _ => (conv_bound _ _ k i _ hk7 hi (ua_small R hR k c hk hk7 hc chk)).trans
        (lt_pow 384 (by norm_num))) (by omega), show mu k + 121768 - mu k = 121768 by omega]
    exact word_congr _ _ (fun m hm => conv_node k c i m hk hk7 (by omega))
  · let n' := sigma k + lanes k - 16 * (mu k - 1)
    have sh : ModEightShortEngine.shifted (ModEightShortHist.join R 8 0) k c >>> (384 * (mu k - 1)) =
        word (2 ^ 24) n' (fun L => ua k c (16 * (mu k - 1) + L)) := by
      rw [shifted_eq R hR k c hk hk7 hc chk, show 384 * (mu k - 1) = 24 * (16 * (mu k - 1)) by ring,
        word_shr 24 _ _ _ (fun L hL => by
          have := ua_small R hR k c hk hk7 hc chk L hL; omega) (by omega)]
    have small' : ∀ x < n', ua k c (16 * (mu k - 1) + x) ≤ 2 ^ 17 - 1 := fun x hx =>
      ua_small R hR k c hk hk7 hc chk _ (by omega)
    have s1 := word_shr 384 121769 1 (fun b => conv (fun L => ua k c (16 * (mu k - 1) + L)) (coef i) n'
      (plen k i) (16 * b)) (fun b _ => (conv_bound _ _ k i _ hk7 hi small').trans
        (lt_pow 384 (by norm_num))) (by norm_num)
    rw [mul_one] at s1
    rw [sh, spoly_eq, dmask_eq, block_stat _ _ _ _ _ (fun L => conv_bound _ _ k i L hk7 hi small'), s1]
    apply word_congr
    intro m hm
    rw [← conv_node k c i m hk hk7 (by omega), conv_eq, conv_eq]
    have hp : plen k i ≤ 16 := by unfold ModEightShortEngine.plen; rw [ite_eq_right h3]; omega
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := mem_range.mp hl
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by nlinarith, by omega⟩]
    congr 2
    omega

theorem blockN (f : ℕ → ℕ) (J d : ℕ) :
    ∑ i ∈ range (J + d + 1), f i = ∑ i ∈ range (J + 1), f i + ∑ l ∈ range d, f (J + d - l) := by
  rw [show J + d + 1 = (J + 1) + d by ring, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  congr 1
  omega

theorem block_sum (g : ℕ → ℕ) (B : ℕ) (hB : 1 ≤ B) :
    ∑ b ∈ range B, ∑ l ∈ range 16, (if l ≤ 16 * b then g (16 * b - l) else 0) =
      ∑ L ∈ range (16 * (B - 1) + 1), g L := by
  induction B, hB using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_one, Nat.mul_zero, Nat.sub_self, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro l _ hl; rw [ite_eq_right (by omega)]
    · simp
  | succ B hB ih =>
    have e : ∑ l ∈ range 16, (if l ≤ 16 * B then g (16 * B - l) else 0) =
        ∑ l ∈ range 16, g (16 * (B - 1) + 16 - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have := mem_range.mp hl
      rw [ite_eq_left (by omega), show 16 * B - l = 16 * (B - 1) + 16 - l by omega]
    rw [Finset.sum_range_succ, ih, show 16 * (B + 1 - 1) + 1 = 16 * (B - 1) + 16 + 1 by omega,
      blockN, e]

theorem shift_sum (f : ℕ → ℕ) (X o : ℕ) (hz : ∀ i < o, f i = 0) :
    ∑ i ∈ range (X + 1 + o), f i = ∑ L ∈ range (X + 1), f (L + o) := by
  rw [add_comm (X + 1) o, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => hz i (mem_range.mp hi)),
    zero_add]
  exact Finset.sum_congr rfl (fun L _ => by rw [add_comm])

def seedC (k c : ℕ) : ℕ := ∑ i ∈ range (jn 0 - 15), cnt k c i
def seedW (k c : ℕ) : ℕ := ∑ i ∈ range (jn 0 - 15), i * cnt k c i

theorem cnt_low (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < off k) : cnt k c i = 0 := by
  obtain ⟨_, hs, _, _, _⟩ := facts k hk hk7
  unfold cnt
  apply count_zero_below
  unfold off at hi; omega

theorem big (w : ℕ) (hw : 100 < w) (x : ℕ) (hx : x < 2 ^ 100) : x < 2 ^ w - 1 := by
  have : (2 : ℕ) ^ 100 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw
  omega

theorem total_le (f : ℕ → ℕ) (n B : ℕ) (h : ∀ i < n, f i ≤ B) :
    ModThreeLogPackedPrefix.total f n ≤ n * B := by
  unfold ModThreeLogPackedPrefix.total
  calc ∑ i ∈ range n, f i ≤ ∑ _i ∈ range n, B := Finset.sum_le_sum (fun i hi => h i (mem_range.mp hi))
    _ = n * B := by simp

theorem moment_le (f : ℕ → ℕ) (n B : ℕ) (h : ∀ i < n, f i ≤ B) :
    ModThreeLogWordMoments.moment f n ≤ n * (n * B) := by
  unfold ModThreeLogWordMoments.moment
  calc ∑ i ∈ range n, i * f i ≤ ∑ _i ∈ range n, n * B := Finset.sum_le_sum (fun i hi =>
        Nat.mul_le_mul (mem_range.mp hi).le (h i (mem_range.mp hi)))
    _ = n * (n * B) := by simp

/-- Block statistic below the first node. -/
def blk (k c : ℕ) (φ : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ l ∈ range 16, if l ≤ 16 * b then ua k c (16 * b - l) * φ l else 0

theorem blk0 (k c b : ℕ) :
    blk k c (coef 0) b = ∑ l ∈ range 16, if l ≤ 16 * b then ua k c (16 * b - l) else 0 := by
  unfold blk
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp [ModEightShortEngine.coef]

theorem conv_low (k c i b : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < 3) (hb : b < mu k) :
    conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (16 * b) = blk k c (coef i) b := by
  obtain ⟨_, _, _, _, e5⟩ := facts k hk hk7
  rw [conv_eq, show plen k i = 16 by unfold ModEightShortEngine.plen; rw [ite_eq_left hi], blk]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l ≤ 16 * b
  · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

theorem recover_shift (w n : ℕ) (f : ℕ → ℕ) (c : ModThreeLogPackedPrefix.total f n < 2 ^ w - 1)
    (m : ModThreeLogWordMoments.moment f n < 2 ^ w - 1) :
    word (2 ^ w) n f % ((1 <<< w) - 1) = ModThreeLogPackedPrefix.total f n ∧
      word (2 ^ w) n f / ((1 <<< w) - 1) % ((1 <<< w) - 1) = ModThreeLogWordMoments.moment f n := by
  rw [Nat.one_shiftLeft]
  exact ModThreeLogWordMoments.recover (2 ^ w) n f c m

theorem low_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4)
    (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    (ModEightShortEngine.low (ModEightShortHist.join R 8 0) k c).l0 = seedC k c ∧
      16 * (ModEightShortEngine.low (ModEightShortHist.join R 8 0) k c).lw +
        off k * (ModEightShortEngine.low (ModEightShortHist.join R 8 0) k c).l0 =
      seedW k c + (8 * (ModEightShortEngine.low (ModEightShortHist.join R 8 0) k c).lh +
        (ModEightShortEngine.low (ModEightShortHist.join R 8 0) k c).ll) := by
  obtain ⟨e1, hs, hs1, hmu, e5⟩ := facts k hk hk7
  have hmu' : mu k ≤ 628877 := by
    unfold ModEightShortEngine.mu; split_ifs <;> omega
  let f := fun i b => conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (16 * b)
  have fb : ∀ i < 5, ∀ b, f i b ≤ 2 ^ 24 := fun i hi b =>
    (conv_bound _ _ k i _ hk7 hi (ua_small R hR k c hk hk7 hc chk)).le
  have cut : ∀ i < 5, ModEightShortEngine.full (ModEightShortHist.join R 8 0) k c i &&& ((1 <<< (384 * mu k)) - 1) =
      word (2 ^ 384) (mu k) (f i) := by
    intro i hi
    rw [full_eq R hR k c i hk hk7 hc hi chk, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
      word_mod 384 _ _ _ (fun b _ => (conv_bound _ _ k i _ hk7 hi
        (ua_small R hR k c hk hk7 hc chk)).trans (lt_pow 384 (by norm_num))) (by omega)]
  have tb : ∀ i < 5, ModThreeLogPackedPrefix.total (f i) (mu k) < 2 ^ 384 - 1 := fun i hi =>
    big 384 (by norm_num) _ ((total_le _ _ _ (fun b _ => fb i hi b)).trans_lt
      ((Nat.mul_le_mul_right _ hmu').trans_lt (by norm_num)))
  have mb : ModThreeLogWordMoments.moment (f 0) (mu k) < 2 ^ 384 - 1 :=
    big 384 (by norm_num) _ ((moment_le _ _ _ (fun b _ => fb 0 (by norm_num) b)).trans_lt
      ((Nat.mul_le_mul hmu' (Nat.mul_le_mul_right _ hmu')).trans_lt (by norm_num)))
  have mbi : ∀ i < 5, ModThreeLogWordMoments.moment (f i) (mu k) < 2 ^ 384 - 1 := fun i hi =>
    big 384 (by norm_num) _ ((moment_le _ _ _ (fun b _ => fb i hi b)).trans_lt
      ((Nat.mul_le_mul hmu' (Nat.mul_le_mul_right _ hmu')).trans_lt (by norm_num)))
  have r0 := recover_shift 384 (mu k) (f 0) (tb 0 (by norm_num)) (mbi 0 (by norm_num))
  have r1 := recover_shift 384 (mu k) (f 1) (tb 1 (by norm_num)) (mbi 1 (by norm_num))
  have r2 := recover_shift 384 (mu k) (f 2) (tb 2 (by norm_num)) (mbi 2 (by norm_num))
  have fl : ∀ i < 3, ∀ b ∈ range (mu k), f i b = blk k c (coef i) b := fun i hi b hb =>
    conv_low k c i b hk hk7 hi (mem_range.mp hb)
  let X := 16 * (mu k - 1)
  have hX : X + 1 + off k = jn 0 - 15 := by unfold jn; omega
  have E0 : ModThreeLogPackedPrefix.total (f 0) (mu k) = seedC k c := by
    unfold ModThreeLogPackedPrefix.total seedC
    rw [Finset.sum_congr rfl (fl 0 (by norm_num)), ← hX,
      shift_sum _ _ _ (fun i hi => cnt_low k c i hk hk7 hi),
      Finset.sum_congr rfl (fun b _ => blk0 k c b), block_sum (ua k c) (mu k) hmu]
    exact Finset.sum_congr rfl (fun L _ => ua_eq k c L hk hk7)
  have E1 : 16 * ModThreeLogWordMoments.moment (f 0) (mu k) =
      ∑ L ∈ range (X + 1), L * ua k c L +
        (8 * ModThreeLogPackedPrefix.total (f 1) (mu k) + ModThreeLogPackedPrefix.total (f 2) (mu k)) := by
    unfold ModThreeLogWordMoments.moment ModThreeLogPackedPrefix.total
    rw [Finset.sum_congr rfl (fun b hb => by rw [fl 0 (by norm_num) b hb]),
      Finset.sum_congr rfl (fl 1 (by norm_num)), Finset.sum_congr rfl (fl 2 (by norm_num)),
      ← block_sum (fun L => L * ua k c L) (mu k) hmu, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [blk, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have := mem_range.mp hl
    split_ifs with h
    · simp only [ModEightShortEngine.coef, ite_true, mul_one, show (1 : ℕ) ≠ 0 by norm_num,
        show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
      have e : (16 * b - l) + 8 * (l / 8) + l % 8 = 16 * b := by omega
      calc 16 * (b * ua k c (16 * b - l)) = ((16 * b - l) + 8 * (l / 8) + l % 8) * ua k c (16 * b - l) := by
            rw [e]; ring
        _ = _ := by ring
    · simp
  have W0 : seedW k c = ∑ L ∈ range (X + 1), L * ua k c L + off k * ∑ L ∈ range (X + 1), ua k c L := by
    unfold seedW
    rw [← hX, shift_sum (fun i => i * cnt k c i) _ _ (fun i hi => by
      rw [cnt_low k c i hk hk7 hi, mul_zero]), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    rw [ua_eq k c L hk hk7]
    ring
  have S0 : ∑ L ∈ range (X + 1), ua k c L = seedC k c := by
    rw [← E0]
    unfold ModThreeLogPackedPrefix.total
    rw [Finset.sum_congr rfl (fl 0 (by norm_num)), Finset.sum_congr rfl (fun b _ => blk0 k c b),
      block_sum (ua k c) (mu k) hmu]
  unfold ModEightShortEngine.low
  dsimp only
  rw [cut 0 (by norm_num), cut 1 (by norm_num), cut 2 (by norm_num), r0.1, r0.2, r1.1, r2.1]
  refine ⟨E0, ?_⟩
  rw [E1, W0, E0, ← S0]
  ring

end ModEightShortStats



end

noncomputable section
namespace ModEightShortTile

/-- Words of one tile: 1024 digits of 128 bits. -/
def unitT : ℕ := ModEightShortCompact.rep 128 1024 1
def m24 : ℕ := ModEightShortCompact.rep 128 1024 ((1 <<< 24) - 1)

def chunk (P t : ℕ) : ℕ := (P >>> (128 * (1024 * t))) &&& ((1 <<< (128 * 1024)) - 1)

def ext (x s : ℕ) : ℕ := (x >>> s) &&& m24

def sel (d : ℕ) : ℕ :=
  ModEightShortCompact.rep (256 * (1 <<< d)) (512 / (1 <<< d))
    (((1 <<< (128 * (1 <<< d))) - 1) <<< (128 * (1 <<< d)))

def istep (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => istep x d + ((x &&& sel d) <<< d)

def idx (x : ℕ) : ℕ := istep x 10

def pre (x : ℕ) : ℕ := ((x % ((1 <<< 128) - 1)) * (1 <<< (128 * 1024)) - x) / ((1 <<< 128) - 1)

def tot (x : ℕ) : ℕ := x % ((1 <<< 128) - 1)

structure LevelOut where
  lo : ℕ
  hi : ℕ
  sc : ℕ
  sw : ℕ

def levelTile (P c t k sC sW : ℕ) : LevelOut :=
  let ch := chunk P t
  let U := ext ch (24 * (5 * c))
  let V := 8 * ext ch (24 * (5 * c + 1)) + ext ch (24 * (5 * c + 2))
  let T0 := ext ch (24 * (5 * c + 3))
  let T1 := ext ch (24 * (5 * c + 4))
  let j0 := 11955180 + 16384 * t
  let Wd := j0 * U + 16 * idx U - V
  let C := pre U + sC * unitT
  let W := pre Wd + sW * unitT
  let jT := j0 * T0 + 16 * idx T0
  ⟨4096 * (W + T1 - jT) - k * (C - T0), 4096 * (W + k * C), sC + tot U, sW + tot Wd⟩

structure TileOut where
  lo : ℕ
  hi : ℕ
  seeds : List ℕ

def tile (P : ℕ → ℕ) (c t : ℕ) (s : List ℕ) : TileOut :=
  let L1 := levelTile (P 1) c t 1 (s.getD 0 0) (s.getD 1 0)
  let L2 := levelTile (P 2) c t 2 (s.getD 2 0) (s.getD 3 0)
  let L3 := levelTile (P 3) c t 3 (s.getD 4 0) (s.getD 5 0)
  let L4 := levelTile (P 4) c t 4 (s.getD 6 0) (s.getD 7 0)
  let L5 := levelTile (P 5) c t 5 (s.getD 8 0) (s.getD 9 0)
  let L6 := levelTile (P 6) c t 6 (s.getD 10 0) (s.getD 11 0)
  let L7 := levelTile (P 7) c t 7 (s.getD 12 0) (s.getD 13 0)
  let B := (1 <<< 94) * unitT + (420 * L1.lo + 140 * L3.lo + 84 * L5.lo + 60 * L7.lo)
  let N := 210 * L2.hi + 105 * L4.hi + 70 * L6.hi
  let B' := (1 <<< 94) * unitT + (420 * L1.hi + 140 * L3.hi + 84 * L5.hi + 60 * L7.hi)
  let N' := 210 * L2.lo + 105 * L4.lo + 70 * L6.lo
  ⟨ModEightShortCompact.compactN 128 96 1024 10 (B - N), ModEightShortCompact.compactN 128 96 1024 10 (B' - N'),
    [L1.sc, L1.sw, L2.sc, L2.sw, L3.sc, L3.sw, L4.sc, L4.sw, L5.sc, L5.sw, L6.sc, L6.sw, L7.sc, L7.sw]⟩

/-- Chain of `n` tiles starting at tile `t`. -/
def chain (P : ℕ → ℕ) (c : ℕ) : ℕ → List ℕ → ℕ → List TileOut
  | _, _, 0 => []
  | t, s, n + 1 => let o := tile P c t s; o :: chain P c (t + 1) o.seeds n

end ModEightShortTile
end

noncomputable section
namespace ModEightShortTileWords
open Finset ModThreePackedRank ModEightShortWords ModEightShortTile

abbrev Wd (f : ℕ → ℕ) : ℕ := word (2 ^ 128) 1024 f

theorem one_shl (n : ℕ) : 1 <<< n = 2 ^ n := Nat.one_shiftLeft n

theorem and_pow (x n : ℕ) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n

theorem shift_mask (w n s q : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (hsq : s + q ≤ w)
    (hw : 0 < w) :
    (word (2 ^ w) n f >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ q - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ q) := by
  have mq : ∀ i < n, (2 ^ q - 1 : ℕ) < 2 ^ w := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos q) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rv : ∀ i < n, (f i >>> s) % 2 ^ q < 2 ^ w := fun i _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos q)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < w ∧ p = w * i + j :=
    ⟨p / w, p % w, Nat.mod_lt _ hw, by rw [Nat.div_add_mod]⟩
  by_cases hi : i < n
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, ModEightShortHist.bit_word mq hi hj,
      ModEightShortHist.bit_word rv hi hj, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    by_cases hjq : j < q
    · rw [show s + (w * i + j) = w * i + (s + j) by ring, ModEightShortHist.bit_word hf hi (by omega)]
      simp [hjq]
    · simp [hjq]
  · have big : 2 ^ (w * n) ≤ 2 ^ (w * i + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((word_lt w n _ mq).trans_le big), Bool.and_false,
      Nat.testBit_lt_two_pow ((word_lt w n _ rv).trans_le big)]

theorem rep_word (G v : ℕ) : ModEightShortCompact.rep 128 G v = word (2 ^ 128) G (fun _ => v) :=
  ModEightShortCompact.rep_eq 128 G v (by norm_num)

theorem unit_eq : unitT = Wd (fun _ => 1) := rep_word 1024 1

theorem m24_eq : m24 = Wd (fun _ => 2 ^ 24 - 1) := by
  rw [m24, rep_word, one_shl]

theorem const_eq (v : ℕ) : v * unitT = Wd (fun _ => v) := by
  rw [unit_eq, word_smul]; simp only [mul_one]

theorem ext_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 128) (s : ℕ) (hs : s + 24 ≤ 128) :
    ModEightShortTile.ext (Wd f) s = Wd (fun r => (f r >>> s) % 2 ^ 24) := by
  rw [ModEightShortTile.ext, m24_eq]
  exact shift_mask 128 1024 s 24 f hf hs (by norm_num)

theorem chunk_eq (g : ℕ → ℕ) (hg : ∀ m, g m < 2 ^ 128) (t : ℕ) (ht : t < 128) :
    chunk (word (2 ^ 128) 131072 g) t = Wd (fun r => g (1024 * t + r)) := by
  rw [chunk, word_shr 128 131072 (1024 * t) g (fun i _ => hg i) (by omega), one_shl,
    and_pow, word_mod 128 _ 1024 _ (fun i _ => hg _) (by omega)]

theorem sel_eq (d : ℕ) :
    sel d = ModThreeLogIndexWeight.selectMask 128 (2 ^ d) (1024 / (2 * 2 ^ d)) := by
  rw [sel, ModThreeLogIndexWeight.selectMask, ModThreeBitCompact.repeat_eq _ _ _ (by positivity),
    ModEightShortCompact.rep_eq _ _ _ (by rw [one_shl]; positivity)]
  simp only [one_shl]
  congr 1
  · ring
  · rw [show (1024 : ℕ) = 2 * 512 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]

theorem istep_eq (x d : ℕ) : istep x d = ModThreeLogIndexWeight.indexStep 128 1024 x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [istep, ModThreeLogIndexWeight.indexStep, ih, sel_eq, Nat.shiftLeft_eq]

theorem idx_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 128) :
    idx (Wd f) = Wd (fun r => r * f r) := by
  rw [idx, istep_eq]
  exact ModThreeLogIndexWeight.index_word 128 10 (by norm_num) f hf

theorem pre_eq (f : ℕ → ℕ) (hf : ModThreeLogPackedPrefix.total f 1024 < 2 ^ 128 - 1) :
    pre (Wd f) = Wd (fun r => ModThreeLogPackedPrefix.total f (r + 1)) := by
  have h := ModThreeLogWordMoments.sampled_prefix (2 ^ 128) 1024 f hf
  rw [← pow_mul] at h
  rw [pre, one_shl, one_shl]
  exact h

theorem tot_eq (f : ℕ → ℕ) (hf : ModThreeLogPackedPrefix.total f 1024 < 2 ^ 128 - 1)
    (hm : ModThreeLogWordMoments.moment f 1024 < 2 ^ 128 - 1) :
    tot (Wd f) = ModThreeLogPackedPrefix.total f 1024 := by
  rw [tot, one_shl]
  exact (ModThreeLogWordMoments.recover (2 ^ 128) 1024 f hf hm).1

theorem compact_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 96) :
    ModEightShortCompact.compactN 128 96 1024 10 (Wd f) = word (2 ^ 96) 1024 f :=
  ModEightShortCompact.compress 128 96 9 (by norm_num) (by norm_num) f hf

end ModEightShortTileWords
end

noncomputable section
namespace ModEightShortTileLevel
open Finset ModThreePackedRank ModEightShortWords ModEightShortTile ModEightShortTileWords

def jn (m : ℕ) : ℕ := 11955180 + 16 * m

section seq
variable (a : ℕ → ℕ)

def Ua (m : ℕ) : ℕ := ∑ l ∈ range 16, a (jn m - l)
def Va (m : ℕ) : ℕ := ∑ l ∈ range 16, l * a (jn m - l)
def Vh (m : ℕ) : ℕ := ∑ l ∈ range 16, l / 8 * a (jn m - l)
def Vl (m : ℕ) : ℕ := ∑ l ∈ range 16, l % 8 * a (jn m - l)
def Da (m : ℕ) : ℕ := ∑ l ∈ range 16, (jn m - l) * a (jn m - l)
def T0a (k m : ℕ) : ℕ := ∑ l ∈ range k, a (jn m - l)
def T1a (k m : ℕ) : ℕ := ∑ l ∈ range k, l * a (jn m - l)
def Ca (m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1), a i
def Wa (m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1), i * a i
def Cm (k m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1 - k), a i
def Wm (k m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1 - k), i * a i
def S0 (t : ℕ) : ℕ := ∑ i ∈ range (jn (1024 * t) - 15), a i
def S1 (t : ℕ) : ℕ := ∑ i ∈ range (jn (1024 * t) - 15), i * a i

theorem blockN (f : ℕ → ℕ) (J d : ℕ) :
    ∑ i ∈ range (J + d + 1), f i = ∑ i ∈ range (J + 1), f i + ∑ l ∈ range d, f (J + d - l) := by
  rw [show J + d + 1 = (J + 1) + d by ring, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  congr 1
  omega

theorem V_split (m : ℕ) : Va a m = 8 * Vh a m + Vl a m := by
  unfold Va Vh Vl
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have := Nat.div_add_mod l 8
  calc l * a (jn m - l) = (8 * (l / 8) + l % 8) * a (jn m - l) := by rw [this]
    _ = _ := by ring

theorem D_eq (m : ℕ) : Da a m + Va a m = jn m * Ua a m := by
  unfold Da Va Ua
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have : l ≤ jn m := by have := mem_range.mp hl; unfold jn; omega
  rw [← add_mul, Nat.sub_add_cancel this]

theorem V_le (m : ℕ) : Va a m ≤ jn m * Ua a m := by
  have := D_eq a m; omega

theorem C_start (t : ℕ) : Ca a (1024 * t) = S0 a t + Ua a (1024 * t) := by
  have e := blockN a (jn (1024 * t) - 16) 16
  have e1 : jn (1024 * t) - 16 + 16 + 1 = jn (1024 * t) + 1 := by unfold jn; omega
  have e2 : jn (1024 * t) - 16 + 1 = jn (1024 * t) - 15 := by unfold jn; omega
  rw [e1, e2] at e
  have e3 : ∑ l ∈ range 16, a (jn (1024 * t) - 16 + 16 - l) = Ua a (1024 * t) :=
    Finset.sum_congr rfl (fun l _ => by
      rw [show jn (1024 * t) - 16 + 16 - l = jn (1024 * t) - l by unfold jn; omega])
  rw [e3] at e
  exact e

theorem C_step (m : ℕ) : Ca a (m + 1) = Ca a m + Ua a (m + 1) := by
  unfold Ca Ua
  have e := blockN a (jn m) 16
  rw [show jn m + 16 = jn (m + 1) by unfold jn; ring] at e
  exact e

theorem W_start (t : ℕ) : Wa a (1024 * t) = S1 a t + Da a (1024 * t) := by
  have e := blockN (fun i => i * a i) (jn (1024 * t) - 16) 16
  have e1 : jn (1024 * t) - 16 + 16 + 1 = jn (1024 * t) + 1 := by unfold jn; omega
  have e2 : jn (1024 * t) - 16 + 1 = jn (1024 * t) - 15 := by unfold jn; omega
  rw [e1, e2] at e
  have e3 : ∑ l ∈ range 16, (jn (1024 * t) - 16 + 16 - l) * a (jn (1024 * t) - 16 + 16 - l) =
      Da a (1024 * t) :=
    Finset.sum_congr rfl (fun l _ => by
      rw [show jn (1024 * t) - 16 + 16 - l = jn (1024 * t) - l by unfold jn; omega])
  rw [e3] at e
  exact e

theorem W_step (m : ℕ) : Wa a (m + 1) = Wa a m + Da a (m + 1) := by
  unfold Wa Da
  have e := blockN (fun i => i * a i) (jn m) 16
  rw [show jn m + 16 = jn (m + 1) by unfold jn; ring] at e
  exact e

theorem C_tile (t r : ℕ) :
    Ca a (1024 * t + r) = S0 a t + ∑ r' ∈ range (r + 1), Ua a (1024 * t + r') := by
  induction r with
  | zero => simp [C_start]
  | succ r ih =>
    rw [← add_assoc, C_step, ih, add_assoc,
      Finset.sum_range_succ (fun r' => Ua a (1024 * t + r')) (r + 1), add_assoc]

theorem W_tile (t r : ℕ) :
    Wa a (1024 * t + r) = S1 a t + ∑ r' ∈ range (r + 1), Da a (1024 * t + r') := by
  induction r with
  | zero => simp [W_start]
  | succ r ih =>
    rw [← add_assoc, W_step, ih, add_assoc,
      Finset.sum_range_succ (fun r' => Da a (1024 * t + r')) (r + 1), add_assoc]

theorem S0_next (t : ℕ) : S0 a (t + 1) = S0 a t + ∑ r ∈ range 1024, Ua a (1024 * t + r) := by
  have h := C_tile a t 1023
  have e : jn (1024 * (t + 1)) - 15 = jn (1024 * t + 1023) + 1 := by unfold jn; omega
  show ∑ i ∈ range (jn (1024 * (t + 1)) - 15), a i = _
  rw [e]
  exact h

theorem S1_next (t : ℕ) : S1 a (t + 1) = S1 a t + ∑ r ∈ range 1024, Da a (1024 * t + r) := by
  have h := W_tile a t 1023
  have e : jn (1024 * (t + 1)) - 15 = jn (1024 * t + 1023) + 1 := by unfold jn; omega
  show ∑ i ∈ range (jn (1024 * (t + 1)) - 15), i * a i = _
  rw [e]
  exact h

theorem C_tail (k m : ℕ) (hk : k ≤ 16) : Ca a m = Cm a k m + T0a a k m := by
  unfold Ca Cm T0a
  have e := blockN a (jn m - k) k
  rw [show jn m - k + k + 1 = jn m + 1 by unfold jn; omega,
    show jn m - k + 1 = jn m + 1 - k by unfold jn; omega] at e
  rw [e]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold jn; omega

theorem W_tail (k m : ℕ) (hk : k ≤ 16) : Wa a m + T1a a k m = Wm a k m + jn m * T0a a k m := by
  unfold Wa Wm T0a T1a
  have e := blockN (fun i => i * a i) (jn m - k) k
  rw [show jn m - k + k + 1 = jn m + 1 by unfold jn; omega,
    show jn m - k + 1 = jn m + 1 - k by unfold jn; omega] at e
  rw [e, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have : l < k := mem_range.mp hl
  rw [show jn m - k + k - l = jn m - l by unfold jn; omega, ← add_mul,
    Nat.sub_add_cancel (show l ≤ jn m by unfold jn; omega)]

theorem low_le (k m : ℕ) (hk : k ≤ 4096) (h0 : a 0 = 0) : k * Cm a k m ≤ 4096 * Wm a k m := by
  unfold Cm Wm
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [h0]
  · calc k * a i ≤ (4096 * i) * a i := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4096 * (i * a i) := by ring

theorem T0_le (k m : ℕ) (hk : k ≤ 16) : T0a a k m ≤ Ua a m := by
  unfold T0a Ua
  exact Finset.sum_le_sum_of_subset (range_subset_range.mpr hk)

end seq

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : ModThreeLogPackedPrefix.total f n = ∑ i ∈ range n, f i := rfl

theorem total_lt (f : ℕ → ℕ) (B : ℕ) (hf : ∀ i < 1024, f i < B) (hB : 1024 * B < 2 ^ 128 - 1) :
    ModThreeLogPackedPrefix.total f 1024 < 2 ^ 128 - 1 := by
  rw [total_eq]
  calc ∑ i ∈ range 1024, f i ≤ ∑ _i ∈ range 1024, B := Finset.sum_le_sum (fun i hi => (hf i (mem_range.mp hi)).le)
    _ = 1024 * B := by simp
    _ < _ := hB

theorem moment_lt (f : ℕ → ℕ) (B : ℕ) (hf : ∀ i < 1024, f i < B) (hB : 1024 * (1024 * B) < 2 ^ 128 - 1) :
    ModThreeLogWordMoments.moment f 1024 < 2 ^ 128 - 1 := by
  unfold ModThreeLogWordMoments.moment
  calc ∑ i ∈ range 1024, i * f i ≤ ∑ _i ∈ range 1024, 1024 * B := Finset.sum_le_sum (fun i hi =>
        Nat.mul_le_mul (mem_range.mp hi).le (hf i (mem_range.mp hi)).le)
    _ = 1024 * (1024 * B) := by simp
    _ < _ := hB

theorem lt128 (w : ℕ) (hw : 100 < w) (x : ℕ) (hx : x < 2 ^ 100) : x < 2 ^ w - 1 := by
  have : (2 : ℕ) ^ 100 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw
  omega

theorem pow_le (x y : ℕ) (h : x ≤ y) : (2 : ℕ) ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) h

theorem jn_tile (t r : ℕ) : jn (1024 * t + r) = (11955180 + 16384 * t) + 16 * r := by unfold jn; ring

theorem jn_lt (t r : ℕ) (ht : t < 128) (hr : r < 1024) : jn (1024 * t + r) < 2 ^ 24 := by
  unfold jn; omega

theorem level_sound (a : ℕ → ℕ) (h0 : a 0 = 0) (k c t : ℕ) (hk7 : k ≤ 7) (ht : t < 128)
    (hc : c < 1) (g : ℕ → ℕ) (hg : ∀ m, g m < 2 ^ 128)
    (hU : ∀ m, (g m >>> (24 * (5 * c))) % 2 ^ 24 = Ua a m)
    (hVh : ∀ m, (g m >>> (24 * (5 * c + 1))) % 2 ^ 24 = Vh a m)
    (hVl : ∀ m, (g m >>> (24 * (5 * c + 2))) % 2 ^ 24 = Vl a m)
    (hT0 : ∀ m, (g m >>> (24 * (5 * c + 3))) % 2 ^ 24 = T0a a k m)
    (hT1 : ∀ m, (g m >>> (24 * (5 * c + 4))) % 2 ^ 24 = T1a a k m)
    (sC sW : ℕ) (hsC : sC = S0 a t) (hsW : sW = S1 a t) :
    (levelTile (word (2 ^ 128) 131072 g) c t k sC sW).lo =
        Wd (fun r => 4096 * Wm a k (1024 * t + r) - k * Cm a k (1024 * t + r)) ∧
      (levelTile (word (2 ^ 128) 131072 g) c t k sC sW).hi =
        Wd (fun r => 4096 * (Wa a (1024 * t + r) + k * Ca a (1024 * t + r))) ∧
      (levelTile (word (2 ^ 128) 131072 g) c t k sC sW).sc = S0 a (t + 1) ∧
      (levelTile (word (2 ^ 128) 131072 g) c t k sC sW).sw = S1 a (t + 1) := by
  have hch := chunk_eq g hg t ht
  have g128 : ∀ i < 1024, g (1024 * t + i) < 2 ^ 128 := fun i _ => hg _
  have ex : ∀ (i : ℕ) (f : ℕ → ℕ), i < 5 → (∀ m, (g m >>> (24 * (5 * c + i))) % 2 ^ 24 = f m) →
      ModEightShortTile.ext (chunk (word (2 ^ 128) 131072 g) t) (24 * (5 * c + i)) =
        Wd (fun r => f (1024 * t + r)) := by
    intro i f hi hf
    rw [hch, ext_eq _ g128 _ (by omega)]
    exact word_congr _ _ (fun r _ => hf _)
  have eU : ModEightShortTile.ext (chunk (word (2 ^ 128) 131072 g) t) (24 * (5 * c)) =
      Wd (fun r => Ua a (1024 * t + r)) := by
    have h := ex 0 (Ua a) (by norm_num) (fun m => by rw [Nat.add_zero]; exact hU m)
    rwa [Nat.add_zero] at h
  have eVh := ex 1 (Vh a) (by norm_num) hVh
  have eVl := ex 2 (Vl a) (by norm_num) hVl
  have eT0 := ex 3 (T0a a k) (by norm_num) hT0
  have eT1 := ex 4 (T1a a k) (by norm_num) hT1
  have bU : ∀ m, Ua a m < 2 ^ 24 := fun m => (hU m) ▸ Nat.mod_lt _ (by norm_num)
  have bT : ∀ m, T0a a k m < 2 ^ 24 := fun m => (hT0 m) ▸ Nat.mod_lt _ (by norm_num)
  have big : (2 : ℕ) ^ 24 ≤ 2 ^ 128 := pow_le 24 128 (by norm_num)
  have eV : 8 * ModEightShortTile.ext (chunk (word (2 ^ 128) 131072 g) t) (24 * (5 * c + 1)) +
      ModEightShortTile.ext (chunk (word (2 ^ 128) 131072 g) t) (24 * (5 * c + 2)) =
      Wd (fun r => Va a (1024 * t + r)) := by
    rw [eVh, eVl, word_smul, word_add]
    exact word_congr _ _ (fun r _ => (V_split a _).symm)
  have eUi := idx_eq (fun r => Ua a (1024 * t + r)) (fun i _ => (bU _).trans_le big)
  have eTi := idx_eq (fun r => T0a a k (1024 * t + r)) (fun i _ => (bT _).trans_le big)
  have eD : (11955180 + 16384 * t) * Wd (fun r => Ua a (1024 * t + r)) +
      16 * Wd (fun r => r * Ua a (1024 * t + r)) - Wd (fun r => Va a (1024 * t + r)) =
      Wd (fun r => Da a (1024 * t + r)) := by
    rw [word_smul, word_smul, word_add, word_sub]
    · apply word_congr
      intro r _
      have := D_eq a (1024 * t + r)
      rw [jn_tile] at this
      have e : (11955180 + 16384 * t + 16 * r) * Ua a (1024 * t + r) =
          (11955180 + 16384 * t) * Ua a (1024 * t + r) + 16 * (r * Ua a (1024 * t + r)) := by ring
      omega
    · intro r _
      have := V_le a (1024 * t + r)
      rw [jn_tile] at this
      have e : (11955180 + 16384 * t + 16 * r) * Ua a (1024 * t + r) =
          (11955180 + 16384 * t) * Ua a (1024 * t + r) + 16 * (r * Ua a (1024 * t + r)) := by ring
      omega
  have bD : ∀ r < 1024, Da a (1024 * t + r) < 2 ^ 48 := by
    intro r hr
    have h1 := D_eq a (1024 * t + r)
    have h2 := bU (1024 * t + r)
    have h3 := jn_lt t r ht hr
    have h4 : jn (1024 * t + r) * Ua a (1024 * t + r) < 2 ^ 24 * 2 ^ 24 :=
      Nat.mul_lt_mul'' h3 h2
    have h5 : (2 : ℕ) ^ 24 * 2 ^ 24 = 2 ^ 48 := by norm_num
    omega
  have eC : pre (Wd (fun r => Ua a (1024 * t + r))) + sC * unitT = Wd (fun r => Ca a (1024 * t + r)) := by
    rw [pre_eq _ (total_lt _ (2 ^ 24) (fun i _ => bU _) (lt128 128 (by norm_num) _ (by norm_num))), const_eq, word_add]
    apply word_congr
    intro r _
    rw [C_tile, hsC, total_eq, add_comm]
  have eW : pre (Wd (fun r => Da a (1024 * t + r))) + sW * unitT = Wd (fun r => Wa a (1024 * t + r)) := by
    rw [pre_eq _ (total_lt _ (2 ^ 48) bD (lt128 128 (by norm_num) _ (by norm_num))), const_eq, word_add]
    apply word_congr
    intro r _
    rw [W_tile, hsW, total_eq, add_comm]
  have ejT : (11955180 + 16384 * t) * Wd (fun r => T0a a k (1024 * t + r)) +
      16 * Wd (fun r => r * T0a a k (1024 * t + r)) =
      Wd (fun r => jn (1024 * t + r) * T0a a k (1024 * t + r)) := by
    rw [word_smul, word_smul, word_add]
    apply word_congr
    intro r _
    rw [jn_tile]
    ring
  have eWm : Wd (fun r => Wa a (1024 * t + r)) + Wd (fun r => T1a a k (1024 * t + r)) -
      Wd (fun r => jn (1024 * t + r) * T0a a k (1024 * t + r)) = Wd (fun r => Wm a k (1024 * t + r)) := by
    rw [word_add, word_sub]
    · apply word_congr
      intro r _
      have := W_tail a k (1024 * t + r) (by omega)
      omega
    · intro r _
      have := W_tail a k (1024 * t + r) (by omega)
      omega
  have eCm : Wd (fun r => Ca a (1024 * t + r)) - Wd (fun r => T0a a k (1024 * t + r)) =
      Wd (fun r => Cm a k (1024 * t + r)) := by
    rw [word_sub]
    · apply word_congr
      intro r _
      have := C_tail a k (1024 * t + r) (by omega)
      omega
    · intro r _
      have := C_tail a k (1024 * t + r) (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold levelTile
    dsimp only
    rw [eU, eV, eT0, eT1, eUi, eTi, eD, eC, eW, ejT, eWm, eCm, word_smul, word_smul, word_sub]
    intro r _
    exact low_le a k _ (by omega) h0
  · unfold levelTile
    dsimp only
    rw [eU, eV, eUi, eD, eC, eW, word_smul, word_add, word_smul]
  · unfold levelTile
    dsimp only
    rw [eU, tot_eq _ (total_lt _ (2 ^ 24) (fun i _ => bU _) (lt128 128 (by norm_num) _ (by norm_num)))
      (moment_lt _ (2 ^ 24) (fun i _ => bU _) (lt128 128 (by norm_num) _ (by norm_num))), S0_next, hsC, total_eq]
  · unfold levelTile
    dsimp only
    rw [eU, eV, eUi, eD, tot_eq _ (total_lt _ (2 ^ 48) bD (lt128 128 (by norm_num) _ (by norm_num)))
      (moment_lt _ (2 ^ 48) bD (lt128 128 (by norm_num) _ (by norm_num))), S1_next, hsW, total_eq]

end ModEightShortTileLevel

end

noncomputable section
namespace ModEightShortTileSound
open Finset ModThreePackedRank ModEightShortWords ModEightShortTile ModEightShortTileWords ModEightShortTileLevel

section bounds
variable (a : ℕ → ℕ) (ha : ∀ i, a i < 2 ^ 17)
include ha

theorem C_le (m : ℕ) : Ca a m ≤ (jn m + 1) * 2 ^ 17 := by
  unfold Ca
  calc ∑ i ∈ range (jn m + 1), a i ≤ ∑ _i ∈ range (jn m + 1), 2 ^ 17 :=
        Finset.sum_le_sum (fun i _ => (ha i).le)
    _ = (jn m + 1) * 2 ^ 17 := by simp

omit ha in
theorem W_le (m : ℕ) : Wa a m ≤ jn m * Ca a m := by
  unfold Wa Ca
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hi))

omit ha in
theorem Wm_le (k m : ℕ) : Wm a k m ≤ Wa a m := by
  unfold Wm Wa
  exact Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))

theorem HI_lt (k m : ℕ) (hk : k ≤ 7) (hm : jn m < 2 ^ 24) :
    4096 * (Wa a m + k * Ca a m) < 2 ^ 78 := by
  have h1 := C_le a ha m
  have h2 := W_le a m
  have h3 : Ca a m ≤ 2 ^ 41 := by
    calc Ca a m ≤ (jn m + 1) * 2 ^ 17 := h1
      _ ≤ 2 ^ 24 * 2 ^ 17 := Nat.mul_le_mul_right _ hm
      _ = 2 ^ 41 := by norm_num
  have h4 : Wa a m ≤ 2 ^ 65 := by
    calc Wa a m ≤ jn m * Ca a m := h2
      _ ≤ 2 ^ 24 * 2 ^ 41 := Nat.mul_le_mul hm.le h3
      _ = 2 ^ 65 := by norm_num
  have h5 : k * Ca a m ≤ 7 * 2 ^ 41 := Nat.mul_le_mul hk h3
  have : Wa a m + k * Ca a m < 2 ^ 66 := by
    have : (2 : ℕ) ^ 65 + 7 * 2 ^ 41 < 2 ^ 66 := by norm_num
    omega
  calc 4096 * (Wa a m + k * Ca a m) < 4096 * 2 ^ 66 := by omega
    _ = 2 ^ 78 := by norm_num

theorem LO_lt (k m : ℕ) (hm : jn m < 2 ^ 24) :
    4096 * Wm a k m - k * Cm a k m < 2 ^ 78 := by
  have := HI_lt a ha 0 m (by norm_num) hm
  have h := Wm_le a k m
  omega

end bounds

/-- Seeds of all seven levels at tile `t`. -/
def seedsOf (A : ℕ → ℕ → ℕ) (t : ℕ) : List ℕ :=
  [S0 (A 1) t, S1 (A 1) t, S0 (A 2) t, S1 (A 2) t, S0 (A 3) t, S1 (A 3) t, S0 (A 4) t,
    S1 (A 4) t, S0 (A 5) t, S1 (A 5) t, S0 (A 6) t, S1 (A 6) t, S0 (A 7) t, S1 (A 7) t]

def LO (A : ℕ → ℕ → ℕ) (k m : ℕ) : ℕ := 4096 * Wm (A k) k m - k * Cm (A k) k m
def HI (A : ℕ → ℕ → ℕ) (k m : ℕ) : ℕ := 4096 * (Wa (A k) m + k * Ca (A k) m)

def posLo (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 420 * LO A 1 m + 140 * LO A 3 m + 84 * LO A 5 m + 60 * LO A 7 m
def negLo (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 210 * HI A 2 m + 105 * HI A 4 m + 70 * HI A 6 m
def posHi (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 420 * HI A 1 m + 140 * HI A 3 m + 84 * HI A 5 m + 60 * HI A 7 m
def negHi (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 210 * LO A 2 m + 105 * LO A 4 m + 70 * LO A 6 m

/-- Hypotheses on one level table. -/
structure Table (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c k : ℕ) : Prop where
  g_eq : ∃ g : ℕ → ℕ, P k = word (2 ^ 128) 131072 g ∧ (∀ m, g m < 2 ^ 128) ∧
    (∀ m, (g m >>> (24 * (5 * c))) % 2 ^ 24 = Ua (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 1))) % 2 ^ 24 = Vh (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 2))) % 2 ^ 24 = Vl (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 3))) % 2 ^ 24 = T0a (A k) k m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 4))) % 2 ^ 24 = T1a (A k) k m)

theorem level_of (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c k t : ℕ) (hT : Table A P c k) (h0 : A k 0 = 0)
    (hk7 : k ≤ 7) (ht : t < 128) (hc : c < 1) :
    (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).lo = Wd (fun r => LO A k (1024 * t + r)) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).hi = Wd (fun r => HI A k (1024 * t + r)) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).sc = S0 (A k) (t + 1) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).sw = S1 (A k) (t + 1) := by
  obtain ⟨g, hP, hg, h1, h2, h3, h4, h5⟩ := hT.g_eq
  rw [hP]
  exact level_sound (A k) h0 k c t hk7 ht hc g hg h1 h2 h3 h4 h5 _ _ rfl rfl

theorem tile_sound (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c t : ℕ) (ht : t < 128) (hc : c < 1)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) :
    (tile P c t (seedsOf A t)).lo =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posLo A (1024 * t + r) - negLo A (1024 * t + r)) ∧
      (tile P c t (seedsOf A t)).hi =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posHi A (1024 * t + r) - negHi A (1024 * t + r)) ∧
      (tile P c t (seedsOf A t)).seeds = seedsOf A (t + 1) := by
  obtain ⟨l1, h1, c1, w1⟩ := level_of A P c 1 t (hT 1 le_rfl (by norm_num)) (h0 1 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l2, h2, c2, w2⟩ := level_of A P c 2 t (hT 2 (by norm_num) (by norm_num)) (h0 2 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l3, h3, c3, w3⟩ := level_of A P c 3 t (hT 3 (by norm_num) (by norm_num)) (h0 3 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l4, h4, c4, w4⟩ := level_of A P c 4 t (hT 4 (by norm_num) (by norm_num)) (h0 4 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l5, h5, c5, w5⟩ := level_of A P c 5 t (hT 5 (by norm_num) (by norm_num)) (h0 5 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l6, h6, c6, w6⟩ := level_of A P c 6 t (hT 6 (by norm_num) (by norm_num)) (h0 6 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l7, h7, c7, w7⟩ := level_of A P c 7 t (hT 7 (by norm_num) (by norm_num)) (h0 7 (by norm_num) (by norm_num)) (by norm_num) ht hc
  have jm : ∀ r < 1024, jn (1024 * t + r) < 2 ^ 24 := fun r hr => jn_lt t r ht hr
  have hiB : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < 1024, HI A k (1024 * t + r) < 2 ^ 78 := fun k hk1 hk r hr =>
    HI_lt (A k) (hb k hk1 hk) k _ hk (jm r hr)
  have loB : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < 1024, LO A k (1024 * t + r) < 2 ^ 78 := fun k hk1 hk r hr =>
    LO_lt (A k) (hb k hk1 hk) k _ (jm r hr)
  have fin : ∀ (p n : ℕ → ℕ), (∀ r < 1024, p r < 2 ^ 88) → (∀ r < 1024, n r < 2 ^ 88) →
      ModEightShortCompact.compactN 128 96 1024 10 (Wd (fun r => 2 ^ 94 + p r) - Wd n) =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + p r - n r) := by
    intro p n hp hn
    rw [word_sub _ _ _ _ (fun r hr => by have := hn r hr; have : (2 : ℕ) ^ 88 ≤ 2 ^ 94 := pow_le 88 94 (by norm_num); omega)]
    apply compact_eq
    intro r hr
    have := hp r hr
    have : (2 : ℕ) ^ 94 + 2 ^ 88 ≤ 2 ^ 96 := by norm_num
    omega
  have pl : ∀ r < 1024, posLo A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold posLo
    have := loB 1 (by norm_num) (by norm_num) r hr; have := loB 3 (by norm_num) (by norm_num) r hr; have := loB 5 (by norm_num) (by norm_num) r hr; have := loB 7 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
    omega
  have nl : ∀ r < 1024, negLo A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold negLo
    have := hiB 2 (by norm_num) (by norm_num) r hr; have := hiB 4 (by norm_num) (by norm_num) r hr
    have := hiB 6 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 385 ≤ 2 ^ 88 := by norm_num
    omega
  have ph : ∀ r < 1024, posHi A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold posHi
    have := hiB 1 (by norm_num) (by norm_num) r hr; have := hiB 3 (by norm_num) (by norm_num) r hr
    have := hiB 5 (by norm_num) (by norm_num) r hr; have := hiB 7 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
    omega
  have nh : ∀ r < 1024, negHi A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold negHi
    have := loB 2 (by norm_num) (by norm_num) r hr; have := loB 4 (by norm_num) (by norm_num) r hr; have := loB 6 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 385 ≤ 2 ^ 88 := by norm_num
    omega
  unfold tile seedsOf
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [one_shl]
  refine ⟨?_, ?_, ?_⟩
  · rw [l1, l3, l5, l7, h2, h4, h6, const_eq, word_smul, word_smul, word_smul, word_smul, word_add,
      word_add, word_add, word_add, word_smul, word_smul, word_smul, word_add, word_add]
    exact fin (fun r => posLo A (1024 * t + r)) (fun r => negLo A (1024 * t + r)) pl nl
  · rw [h1, h3, h5, h7, l2, l4, l6, const_eq, word_smul, word_smul, word_smul, word_smul, word_add,
      word_add, word_add, word_add, word_smul, word_smul, word_smul, word_add, word_add]
    exact fin (fun r => posHi A (1024 * t + r)) (fun r => negHi A (1024 * t + r)) ph nh
  · rw [c1, w1, c2, w2, c3, w3, c4, w4, c5, w5, c6, w6, c7, w7]

/-- The exact output of tile `t`. -/
def tileTrue (A : ℕ → ℕ → ℕ) (t : ℕ) : TileOut :=
  ⟨word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posLo A (1024 * t + r) - negLo A (1024 * t + r)),
    word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posHi A (1024 * t + r) - negHi A (1024 * t + r)),
    seedsOf A (t + 1)⟩

theorem tile_eq (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c t : ℕ) (ht : t < 128) (hc : c < 1)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) :
    tile P c t (seedsOf A t) = tileTrue A t := by
  obtain ⟨e1, e2, e3⟩ := tile_sound A P c t ht hc hT h0 hb
  have eta : ∀ o : TileOut, o = ⟨o.lo, o.hi, o.seeds⟩ := fun o => rfl
  rw [eta (tile P c t (seedsOf A t)), e1, e2, e3]
  rfl

theorem chain_eq (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c : ℕ) (hc : c < 1)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17)
    (n t : ℕ) (hn : t + n ≤ 128) :
    chain P c t (seedsOf A t) n = (List.range' t n).map (tileTrue A) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have e := tile_eq A P c t (by omega) hc hT h0 hb
    simp only [chain]
    rw [e, List.range'_succ, List.map_cons,
      show (tileTrue A t).seeds = seedsOf A (t + 1) from rfl, ih (t + 1) (by omega)]

end ModEightShortTileSound
end

noncomputable section
namespace ModEightShortFinal
open Finset ModThreePackedRank ModEightShortWords ModEightShortTile ModEightShortTileWords ModEightShortTileLevel
open ModEightShortTileSound ModEightShortCount ModEightShortMass

/-- Level-`k` counts of class `c`, truncated after the last grid bin. -/
def Acl (c k i : ℕ) : ℕ := if i ≤ 13903452 then ModEightShortStats.cnt k c i else 0

def SD : ℕ := 420 * 4096 * 524288

theorem filter_range (j k : ℕ) (hk : k ≤ j) :
    (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
  ext i; simp only [mem_filter, mem_range]; omega

theorem Acl_zero (c k : ℕ) (hk : 1 ≤ k) : Acl c k 0 = 0 := by
  unfold Acl ModEightShortStats.cnt
  rw [ite_eq_left (by norm_num)]
  apply count_zero_below
  have : 1 ≤ ModThreeBasisBins.first := by unfold ModThreeBasisBins.first; norm_num
  nlinarith

theorem Acl_eq (c k i : ℕ) (hi : i ≤ 13903452) : Acl c k i = ModEightShortStats.cnt k c i := by
  unfold Acl; rw [ite_eq_left hi]

theorem lo8_eq (c k m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hm : m ≤ 121767) :
    (4096 * 524288 : ℝ) * lo8 ModThreeBasisBins.top ModThreeBasisBins.bin k c (jn m) =
      (LO (Acl c) k m : ℝ) := by
  have jle : jn m ≤ 13903452 := by unfold jn; omega
  have hkj : k ≤ jn m := by unfold jn; omega
  have hle := low_le (Acl c k) k m (by omega) (Acl_zero c k hk)
  unfold lo8 LO
  rw [filter_range _ _ hkj, Nat.cast_sub hle]
  unfold Wm Cm
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 13903452 := by have := mem_range.mp hi; omega
  rw [Acl_eq c k i hi', ModEightShortStats.cnt, ModThreeBinTransfer.lowWeight]
  ring

theorem hi8_eq (c k m : ℕ) (hm : m ≤ 121767) :
    (4096 * 524288 : ℝ) * hi8 ModThreeBasisBins.top ModThreeBasisBins.bin k c (jn m) =
      (HI (Acl c) k m : ℝ) := by
  have jle : jn m ≤ 13903452 := by unfold jn; omega
  unfold hi8 HI
  unfold Wa Ca
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 13903452 := by have := mem_range.mp hi; omega
  rw [Acl_eq c k i hi', ModEightShortStats.cnt, ModThreeBinTransfer.highWeight]
  ring

theorem sw_pos (m : ℕ) (hm : m % 2 = 0) :
    decide (0 ≤ ModThreeBinShortMass.shortWeight m) = true := by
  apply decide_eq_true
  unfold ModThreeBinShortMass.shortWeight
  rw [Even.neg_one_pow (Nat.even_iff.mpr hm)]
  positivity

theorem sw_neg (m : ℕ) (hm : m % 2 = 1) :
    decide (0 ≤ ModThreeBinShortMass.shortWeight m) = false := by
  apply decide_eq_false
  unfold ModThreeBinShortMass.shortWeight
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr hm)]
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [not_le, neg_div]
  exact neg_neg_of_pos (by positivity)

theorem bound_lo (c m : ℕ) (hm : m ≤ 121767) :
    (SD : ℝ) * bound8 false ModThreeBasisBins.top ModThreeBasisBins.bin c (jn m) =
      (posLo (Acl c) m : ℝ) - (negLo (Acl c) m : ℝ) := by
  unfold bound8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [sw_pos 0 rfl, sw_neg 1 rfl, sw_pos 2 rfl, sw_neg 3 rfl, sw_pos 4 rfl, sw_neg 5 rfl, sw_pos 6 rfl]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have e1 := lo8_eq c 1 m le_rfl (by norm_num) hm
  have e2 := hi8_eq c 2 m hm
  have e3 := lo8_eq c 3 m (by norm_num) (by norm_num) hm
  have e4 := hi8_eq c 4 m hm
  have e5 := lo8_eq c 5 m (by norm_num) (by norm_num) hm
  have e6 := hi8_eq c 6 m hm
  have e7 := lo8_eq c 7 m (by norm_num) (by norm_num) hm
  unfold posLo negLo SD ModThreeBinShortMass.shortWeight
  push_cast
  norm_num
  linear_combination (420 : ℝ) * e1 - 210 * e2 + 140 * e3 - 105 * e4 + 84 * e5 - 70 * e6 + 60 * e7

theorem bound_hi (c m : ℕ) (hm : m ≤ 121767) :
    (SD : ℝ) * bound8 true ModThreeBasisBins.top ModThreeBasisBins.bin c (jn m) =
      (posHi (Acl c) m : ℝ) - (negHi (Acl c) m : ℝ) := by
  unfold bound8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [sw_pos 0 rfl, sw_neg 1 rfl, sw_pos 2 rfl, sw_neg 3 rfl, sw_pos 4 rfl, sw_neg 5 rfl, sw_pos 6 rfl]
  simp only [Bool.true_eq_false, ite_false, ite_true]
  have e1 := hi8_eq c 1 m hm
  have e2 := lo8_eq c 2 m (by norm_num) (by norm_num) hm
  have e3 := hi8_eq c 3 m hm
  have e4 := lo8_eq c 4 m (by norm_num) (by norm_num) hm
  have e5 := hi8_eq c 5 m hm
  have e6 := lo8_eq c 6 m (by norm_num) (by norm_num) hm
  have e7 := hi8_eq c 7 m hm
  unfold posHi negHi SD ModThreeBinShortMass.shortWeight
  push_cast
  norm_num
  linear_combination (420 : ℝ) * e1 - 210 * e2 + 140 * e3 - 105 * e4 + 84 * e5 - 70 * e6 + 60 * e7

/-- The real short-term mass of class `c` up to grid node `m`. -/
def mass (c m : ℕ) : ℝ :=
  ∑ n ∈ (range (ModThreeMicroNodes.node (jn m) + 1)).filter (fun n => n % 8 = res c),
    ModThreeLogMass.shortMass ModThreeBasisBins.top n

theorem node_range (m : ℕ) (hm : m ≤ 121767) :
    7000000000 ≤ ModThreeMicroNodes.node (jn m) ∧ ModThreeMicroNodes.node (jn m) ≤ 700000000000 := by
  have h := ModThreeAffineGrid.domain (4 * m) (by omega)
  have e : ModThreeAffineGrid.xAt (4 * m) = ModThreeMicroNodes.node (jn m) := by
    unfold ModThreeAffineGrid.xAt ModThreeAffineGrid.j jn
    congr 1
    ring
  rw [e] at h
  exact h

theorem bracket (c m : ℕ) (hc : c < 4) (hm : m ≤ 121767) :
    (posLo (Acl c) m : ℝ) - (negLo (Acl c) m : ℝ) ≤ (SD : ℝ) * mass c m ∧
      (SD : ℝ) * mass c m ≤ (posHi (Acl c) m : ℝ) - (negHi (Acl c) m : ℝ) := by
  obtain ⟨n1, _⟩ := node_range m hm
  have hj : jn m ≤ 15000000 := by unfold jn; omega
  obtain ⟨l1, l2⟩ := ModThreeMicroNodes.log_bounds (jn m) hj n1
  have jl : ((jn m : ℝ) + 1 / 4) / 524288 ≤ Real.log (ModThreeMicroNodes.node (jn m)) := by
    refine le_trans ?_ l1
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have jh : Real.log (ModThreeMicroNodes.node (jn m)) ≤ ((jn m : ℝ) + 3 / 4) / 524288 := by
    refine le_trans l2 ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have hb := short_mass_bounds8 (B := ModThreeBasisBins.top) (by unfold ModThreeBasisBins.top; norm_num)
    (by omega) hc (ModThreeBasisBins.bin_good le_rfl) jl jh
  have sd : (0 : ℝ) ≤ SD := by positivity
  have em : mass c m = ∑ n ∈ (range (ModThreeMicroNodes.node (jn m) + 1)).filter
      (fun n => n % 8 = res c), ∑ k ∈ range 7, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n *
        (ModThreeLogShort.atoms ModThreeBasisBins.top ^ (k + 1)) n := rfl
  rw [← bound_lo c m hm, ← bound_hi c m hm, em]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 sd, mul_le_mul_of_nonneg_left hb.2 sd⟩

end ModEightShortFinal
end

noncomputable section
namespace ModEightShortLink
open Finset ModThreePackedRank ModEightShortWords ModEightShortTileLevel ModEightShortTileSound ModEightShortFinal
open ModEightShortEngine (mu sigma lanes coef plen)

theorem class_get (f : ℕ → ℕ) (c : ℕ) (hc : c < 4) :
    ((List.range 4).map f).getD c 0 = f c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    Option.map_some, Option.getD_some]

theorem five_sum (f : ℕ → ℕ) :
    (f 0 <<< 0) + (f 1 <<< 24) + (f 2 <<< 48) + (f 3 <<< 72) + (f 4 <<< 96) =
      ∑ j ∈ range 5, f j <<< (24 * j) := by
  norm_num [Finset.sum_range_succ]

theorem packed_sum (h k c : ℕ) (hc : c < 4) :
    ((ModEightShortEngine.level h k).packed.getD c 0) = ModEightShortCompact.compactN 384 128 131072 17
      (∑ j ∈ range 5, ModEightShortEngine.win h k c j <<< (24 * j)) :=
  (class_get (fun d => ModEightShortCompact.compactN 384 128 131072 17
    (ModEightShortEngine.window h k d)) c hc).trans
    (congrArg (ModEightShortCompact.compactN 384 128 131072 17) (five_sum (ModEightShortEngine.win h k c)))

theorem shl_word (n s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 384) n f <<< s = word (2 ^ 384) n (fun m => f m * 2 ^ s) := by
  rw [Nat.shiftLeft_eq, mul_comm, word_smul]
  exact word_congr _ _ (fun m _ => mul_comm _ _)

theorem word_fsum (b n : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ j ∈ s, word b n (F j) = word b n (fun m => ∑ j ∈ s, F j m) := by
  unfold word
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]

/-- Digit `m` of the packed level word. -/
def gk (c k m : ℕ) : ℕ :=
  if m < 121768 then word (2 ^ 24) 5 (fun j => ModEightShortStats.st k c j m) else 0

theorem st_lt (k c i m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < 5) (hm : m ≤ 121767)
    (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (hc : c < 4) (chk : ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ModEightShortStats.st k c i m < 2 ^ 24 := by
  rw [← ModEightShortStats.conv_node k c i m hk hk7 hm]
  exact ModEightShortStats.conv_bound _ _ k i _ hk7 hi (ModEightShortStats.ua_small R hR k c hk hk7 hc chk)

theorem inner_eq (c : ℕ) (hc : c < 4) (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    ∑ j ∈ range 5, ModEightShortEngine.win (ModEightShortHist.join R 8 0) k c j <<< (24 * j) =
      word (2 ^ 384) 131072 (gk c k) := by
  have e : ∀ j ∈ range 5, ModEightShortEngine.win (ModEightShortHist.join R 8 0) k c j <<< (24 * j) =
      word (2 ^ 384) 121768 (fun m => ModEightShortStats.st k c j m * 2 ^ (24 * j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [ModEightShortStats.win_eq R hR k c j hk hk7 (by omega) (by omega) (chk _ (by omega)),
      shl_word]
  rw [Finset.sum_congr rfl e, word_fsum,
    show (131072 : ℕ) = 121768 + 9304 by norm_num, word_extend (2 ^ 384) 121768 9304 (gk c k)
      (fun i h1 _ => by unfold gk; rw [ite_eq_right (by omega)])]
  apply word_congr
  intro m hm
  unfold gk
  rw [ite_eq_left hm, word]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul]

theorem gk_lt (c : ℕ) (hc : c < 4) (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) (m : ℕ) :
    gk c k m < 2 ^ 128 := by
  unfold gk
  split_ifs with hm
  · exact (word_lt 24 5 _ (fun j hj => st_lt k _ _ m hk hk7 (by omega) (by omega) R hR (by omega)
      (chk _ (by omega)))).trans_le (pow_le _ _ (by norm_num))
  · exact pow_pos (by norm_num) _

theorem packed_eq (c : ℕ) (hc : c < 4) (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) :
    (ModEightShortEngine.level (ModEightShortHist.join R 8 0) k).packed.getD c 0 = word (2 ^ 128) 131072 (gk c k) := by
  have comp := ModEightShortCompact.compress 384 128 16 (by norm_num) (by norm_num) (gk c k)
    (fun m _ => gk_lt c hc R hR k hk hk7 chk m)
  rw [show (2 : ℕ) ^ (16 + 1) = 131072 by norm_num, show (16 + 1 : ℕ) = 17 by norm_num] at comp
  rw [packed_sum _ _ _ hc, inner_eq c hc R hR k hk hk7 chk, comp]

theorem field (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) (c i m : ℕ) (hc : c < 4)
    (hi : i < 5) :
    (gk c k m >>> (24 * i)) % 2 ^ 24 =
      if m < 121768 then ModEightShortStats.st k c i m else 0 := by
  unfold gk
  split_ifs with hm
  · have := lane_word 24 5 (fun j => ModEightShortStats.st k c j m)
      (fun j hj => st_lt k _ _ m hk hk7 (by omega) (by omega) R hR (by omega) (chk _ (by omega)))
      (i := i) (by omega)
    exact this
  · simp

theorem stat_zero (a : ℕ → ℕ) (ha : ∀ i, 13903452 < i → a i = 0) (m l : ℕ) (hm : 121768 ≤ m)
    (hl : l < 16) : a (jn m - l) = 0 := ha _ (by unfold jn; omega)

theorem table (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join R 8 0) k c = 0) (c : ℕ) (hc : c < 4)
    (P : ℕ → ℕ) (hP : P k = (ModEightShortEngine.level (ModEightShortHist.join R 8 0) k).packed.getD c 0) :
    Table (Acl c) P 0 k := by
  have az : ∀ i, 13903452 < i → Acl c k i = 0 := fun i hi => by
    unfold Acl; rw [ite_eq_right (by omega)]
  have stat : ∀ (n : ℕ) (φ : ℕ → ℕ) (i : ℕ), i < 5 → n ≤ 16 →
      (∀ l, coef i l = φ l) → plen k i = n → ∀ m,
      (gk c k m >>> (24 * i)) % 2 ^ 24 = ∑ l ∈ range n, φ l * Acl c k (jn m - l) := by
    intro n φ i hi hn hφ hpl m
    rw [field R hR k hk hk7 chk c i m hc hi]
    split_ifs with hm
    · unfold ModEightShortStats.st
      rw [hpl]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := mem_range.mp hl
      rw [hφ, Acl_eq c k _ (by unfold jn; omega)]
      rfl
    · symm
      apply Finset.sum_eq_zero
      intro l hl
      rw [stat_zero (Acl c k) az m l (by omega) (by have := mem_range.mp hl; omega), mul_zero]
  refine ⟨⟨gk c k, ?_, gk_lt c hc R hR k hk hk7 chk, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hP]; exact packed_eq c hc R hR k hk hk7 chk
  · intro m
    rw [stat 16 (fun _ => 1) 0 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    unfold Ua
    simp
  · intro m
    rw [stat 16 (fun l => l / 8) 1 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    rfl
  · intro m
    rw [stat 16 (fun l => l % 8) 2 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    rfl
  · intro m
    rw [stat k (fun _ => 1) 3 (by norm_num) (by omega) (fun _ => rfl) rfl m]
    unfold T0a
    simp
  · intro m
    rw [stat k (fun l => l) 4 (by norm_num) (by omega) (fun _ => rfl) rfl m]
    rfl

end ModEightShortLink
end

namespace ModEightShortTerm

deriving instance DecidableEq for ModEightShortEngine.Low
deriving instance DecidableEq for ModEightShortEngine.Column
deriving instance DecidableEq for ModEightShortTile.TileOut

end ModEightShortTerm

noncomputable section
namespace ModEightShortTerm
open Finset ModThreePackedRank ModEightShortTile ModEightShortTileSound ModEightShortFinal
noncomputable def rowsSpec (g : ℕ) : List ℕ :=
  (List.range 11).map (fun i => ModEightShortRows.four8 (ModThreeRowData.data (11 * g + i)).1
    (ModThreeBasisRows.retain (11 * g + i)) (ModThreeRowData.data (11 * g + i)).2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg0 : {z : List ℕ // z = rowsSpec 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 0 => ?v = rowsSpec 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg1 : {z : List ℕ // z = rowsSpec 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 1 => ?v = rowsSpec 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg2 : {z : List ℕ // z = rowsSpec 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 2 => ?v = rowsSpec 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg3 : {z : List ℕ // z = rowsSpec 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 3 => ?v = rowsSpec 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 3)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg4 : {z : List ℕ // z = rowsSpec 4} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 4 => ?v = rowsSpec 4) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg5 : {z : List ℕ // z = rowsSpec 5} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 5 => ?v = rowsSpec 5) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg6 : {z : List ℕ // z = rowsSpec 6} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 6 => ?v = rowsSpec 6) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 6)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg7 : {z : List ℕ // z = rowsSpec 7} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 7 => ?v = rowsSpec 7) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 7)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg8 : {z : List ℕ // z = rowsSpec 8} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 8 => ?v = rowsSpec 8) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 8)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg9 : {z : List ℕ // z = rowsSpec 9} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 9 => ?v = rowsSpec 9) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 9)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg10 : {z : List ℕ // z = rowsSpec 10} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 10 => ?v = rowsSpec 10) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 10)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg11 : {z : List ℕ // z = rowsSpec 11} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 11 => ?v = rowsSpec 11) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 11)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg12 : {z : List ℕ // z = rowsSpec 12} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 12 => ?v = rowsSpec 12) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 12)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg13 : {z : List ℕ // z = rowsSpec 13} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 13 => ?v = rowsSpec 13) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 13)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg14 : {z : List ℕ // z = rowsSpec 14} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 14 => ?v = rowsSpec 14) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 14)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg15 : {z : List ℕ // z = rowsSpec 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 15 => ?v = rowsSpec 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg16 : {z : List ℕ // z = rowsSpec 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 16 => ?v = rowsSpec 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg17 : {z : List ℕ // z = rowsSpec 17} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 17 => ?v = rowsSpec 17) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 17)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg18 : {z : List ℕ // z = rowsSpec 18} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 18 => ?v = rowsSpec 18) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 18)

noncomputable def groups : List (List ℕ) := [rg0.val, rg1.val, rg2.val, rg3.val, rg4.val, rg5.val, rg6.val, rg7.val, rg8.val, rg9.val, rg10.val, rg11.val, rg12.val, rg13.val, rg14.val, rg15.val, rg16.val, rg17.val, rg18.val]

noncomputable def rowv (r : ℕ) : ℕ := (groups.getD (r / 11) []).getD (r % 11) 0

theorem groups_eq (g : ℕ) (hg : g < 19) : groups.getD g [] = rowsSpec g := by
  interval_cases g
  · exact rg0.2
  · exact rg1.2
  · exact rg2.2
  · exact rg3.2
  · exact rg4.2
  · exact rg5.2
  · exact rg6.2
  · exact rg7.2
  · exact rg8.2
  · exact rg9.2
  · exact rg10.2
  · exact rg11.2
  · exact rg12.2
  · exact rg13.2
  · exact rg14.2
  · exact rg15.2
  · exact rg16.2
  · exact rg17.2
  · exact rg18.2


theorem rowv_lt (r : ℕ) (hr : r < 209) :
    rowv r = ModEightShortRows.four8 (ModThreeRowData.data r).1 (ModThreeBasisRows.retain r)
      (ModThreeRowData.data r).2 := by
  unfold rowv
  rw [groups_eq _ (by omega), rowsSpec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by norm_num)), Option.map_some, Option.getD_some,
    Nat.div_add_mod]

theorem rowv_big (r : ℕ) (hr : 209 ≤ r) : rowv r = 0 := by
  have e : groups.getD (r / 11) [] = [] := by
    apply List.getD_eq_default
    simp only [groups, List.length_cons, List.length_nil]
    omega
  unfold rowv
  rw [e]
  rfl

theorem rows_ok : ∀ r < 256, rowv r = word (2 ^ 24) 32768 (fun t => ModEightShortHist.F (32768 * r + t)) := by
  intro r hr
  by_cases h : r < 209
  · rw [rowv_lt r h, ModEightShortRows.row_counts r h]
    apply ModEightShortWords.word_congr
    intro t _
    unfold ModEightShortHist.F
    rw [show ModThreeBasisRows.origin r + t = 1867776 + (32768 * r + t) by
      unfold ModThreeBasisRows.origin; ring]
  · rw [rowv_big r (by omega)]
    symm
    apply ModEightShortWords.word_zero
    intro t ht
    exact ModEightShortHist.F_zero _ (by omega) (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 1 3)

noncomputable def lv1 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 1} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 1 lv1_0 lv1_1 lv1_2 lv1_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 2 3)

noncomputable def lv2 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 2} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 2 lv2_0 lv2_1 lv2_2 lv2_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 3 3)

noncomputable def lv3 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 3} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 3 lv3_0 lv3_1 lv3_2 lv3_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 4 3)

noncomputable def lv4 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 4} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 4 lv4_0 lv4_1 lv4_2 lv4_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 5 3)

noncomputable def lv5 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 5} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 5 lv5_0 lv5_1 lv5_2 lv5_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 6 3)

noncomputable def lv6 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 6} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 6 lv6_0 lv6_1 lv6_2 lv6_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7_0 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 0 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7_1 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 1 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7_2 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 2 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7_3 : {z : ModEightShortEngine.Column // z = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 3 => ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortEngine.column (ModEightShortHist.join rowv 8 0) 7 3)

noncomputable def lv7 : {z : ModEightShortEngine.Level // z = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) 7} :=
  ModEightShortEngine.fromColumns (ModEightShortHist.join rowv 8 0) 7 lv7_0 lv7_1 lv7_2 lv7_3

noncomputable def L (k : ℕ) : ModEightShortEngine.Level := [lv1.val, lv2.val, lv3.val, lv4.val, lv5.val, lv6.val, lv7.val].getD (k - 1) ⟨[], [], 0⟩

theorem L_eq (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) : L k = ModEightShortEngine.level (ModEightShortHist.join rowv 8 0) k := by
  interval_cases k
  · exact lv1.2
  · exact lv2.2
  · exact lv3.2
  · exact lv4.2
  · exact lv5.2
  · exact lv6.2
  · exact lv7.2

theorem L_ok (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) : (L k).ok = 0 := by
  interval_cases k <;> rfl


theorem chk (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    ∀ c < 4, ModEightShortEngine.bad (ModEightShortHist.join rowv 8 0) k c = 0 := by
  have h := L_ok k h1 h7
  rw [L_eq k h1 h7] at h
  unfold ModEightShortEngine.level at h
  dsimp only at h
  intro c hc
  interval_cases c <;> omega

noncomputable def P (c k : ℕ) : ℕ := (L k).packed.getD c 0

theorem tables (c : ℕ) (hc : c < 4) : ∀ k, 1 ≤ k → k ≤ 7 → Table (Acl c) (P c) 0 k := fun k h1 h7 =>
  ModEightShortLink.table rowv rows_ok k h1 h7 (chk k h1 h7) c hc (P c) (by unfold P; rw [L_eq k h1 h7])

theorem zeros (c : ℕ) : ∀ k, 1 ≤ k → k ≤ 7 → Acl c k 0 = 0 := fun k h1 _ => Acl_zero c k h1

theorem small (c : ℕ) (hc : c < 4) : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, Acl c k i < 2 ^ 17 := by
  intro k h1 h7 i
  unfold Acl
  split_ifs with hi
  · obtain ⟨e1, hs, _, _, e5⟩ := ModEightShortStats.facts k h1 h7
    unfold ModEightShortStats.off at e1
    by_cases hlow : i < k * ModThreeBasisBins.first
    · rw [ModEightShortStats.cnt, ModEightShortCount.count_zero_below k c i hlow]
      norm_num
    · have hw := (ModEightShortLevel.word_true rowv rows_ok k c h1 h7 hc (chk k h1 h7 c hc)).2
        (i - k * ModThreeBasisBins.first) (by omega)
      rw [ModEightShortStats.binS_count, show k * ModThreeBasisBins.first +
        (i - k * ModThreeBasisBins.first) = i by omega] at hw
      exact hw
  · norm_num

def lowOf (k c : ℕ) : ModEightShortEngine.Low := (L k).lows.getD c ⟨0, 0, 0, 0⟩

def s0 (k c : ℕ) : ℕ := (lowOf k c).l0

def s1 (k c : ℕ) : ℕ :=
  16 * (lowOf k c).lw + ModEightShortStats.off k * (lowOf k c).l0 - (8 * (lowOf k c).lh + (lowOf k c).ll)

def init (c : ℕ) : List ℕ :=
  [s0 1 c, s1 1 c, s0 2 c, s1 2 c, s0 3 c, s1 3 c, s0 4 c, s1 4 c, s0 5 c, s1 5 c, s0 6 c, s1 6 c,
    s0 7 c, s1 7 c]

theorem lowOf_eq (k c : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) (hc : c < 4) :
    lowOf k c = ModEightShortEngine.low (ModEightShortHist.join rowv 8 0) k c := by
  unfold lowOf
  rw [L_eq k h1 h7]
  unfold ModEightShortEngine.level
  dsimp only
  interval_cases c <;> simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem seed_pair (c k : ℕ) (hc : c < 4) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    s0 k c = ModEightShortTileLevel.S0 (Acl c k) 0 ∧ s1 k c = ModEightShortTileLevel.S1 (Acl c k) 0 := by
  obtain ⟨l0, lw⟩ := ModEightShortStats.low_eq rowv rows_ok k c h1 h7 hc (chk k h1 h7 c hc)
  have e0 : ModEightShortTileLevel.S0 (Acl c k) 0 = ModEightShortStats.seedC k c := by
    unfold ModEightShortTileLevel.S0 ModEightShortStats.seedC
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact Acl_eq c k i (by unfold ModEightShortTileLevel.jn at this; omega)
  have e1 : ModEightShortTileLevel.S1 (Acl c k) 0 = ModEightShortStats.seedW k c := by
    unfold ModEightShortTileLevel.S1 ModEightShortStats.seedW
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Acl_eq c k i (by unfold ModEightShortTileLevel.jn at this; omega)]
  unfold s0 s1
  rw [lowOf_eq k c h1 h7 hc, e0, e1]
  exact ⟨l0, by omega⟩

theorem init_eq (c : ℕ) (hc : c < 4) : init c = seedsOf (Acl c) 0 := by
  obtain ⟨a1, b1⟩ := seed_pair c 1 hc le_rfl (by norm_num)
  obtain ⟨a2, b2⟩ := seed_pair c 2 hc (by norm_num) (by norm_num)
  obtain ⟨a3, b3⟩ := seed_pair c 3 hc (by norm_num) (by norm_num)
  obtain ⟨a4, b4⟩ := seed_pair c 4 hc (by norm_num) (by norm_num)
  obtain ⟨a5, b5⟩ := seed_pair c 5 hc (by norm_num) (by norm_num)
  obtain ⟨a6, b6⟩ := seed_pair c 6 hc (by norm_num) (by norm_num)
  obtain ⟨a7, b7⟩ := seed_pair c 7 hc (by norm_num) (by norm_num)
  unfold init seedsOf
  rw [a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7]


def lastSeeds (l : List ModEightShortTile.TileOut) : List ℕ := (l.getLastD ⟨0, 0, []⟩).seeds

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_0 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 0 (init 0) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 0 (init 0) 15 => ?v = ModEightShortTile.chain (P 0) 0 0 (init 0) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 0 (init 0) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_1 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 15 (lastSeeds ch0_0.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 15 (lastSeeds ch0_0.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 15 (lastSeeds ch0_0.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 15 (lastSeeds ch0_0.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_2 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 30 (lastSeeds ch0_1.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 30 (lastSeeds ch0_1.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 30 (lastSeeds ch0_1.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 30 (lastSeeds ch0_1.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_3 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 45 (lastSeeds ch0_2.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 45 (lastSeeds ch0_2.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 45 (lastSeeds ch0_2.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 45 (lastSeeds ch0_2.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_4 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 60 (lastSeeds ch0_3.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 60 (lastSeeds ch0_3.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 60 (lastSeeds ch0_3.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 60 (lastSeeds ch0_3.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_5 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 75 (lastSeeds ch0_4.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 75 (lastSeeds ch0_4.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 75 (lastSeeds ch0_4.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 75 (lastSeeds ch0_4.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_6 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 90 (lastSeeds ch0_5.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 90 (lastSeeds ch0_5.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 90 (lastSeeds ch0_5.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 90 (lastSeeds ch0_5.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_7 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 0) 0 105 (lastSeeds ch0_6.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 0) 0 105 (lastSeeds ch0_6.val) 15 => ?v = ModEightShortTile.chain (P 0) 0 105 (lastSeeds ch0_6.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 0) 0 105 (lastSeeds ch0_6.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_0 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 0 (init 1) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 0 (init 1) 15 => ?v = ModEightShortTile.chain (P 1) 0 0 (init 1) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 0 (init 1) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_1 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 15 (lastSeeds ch1_0.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 15 (lastSeeds ch1_0.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 15 (lastSeeds ch1_0.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 15 (lastSeeds ch1_0.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_2 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 30 (lastSeeds ch1_1.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 30 (lastSeeds ch1_1.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 30 (lastSeeds ch1_1.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 30 (lastSeeds ch1_1.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_3 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 45 (lastSeeds ch1_2.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 45 (lastSeeds ch1_2.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 45 (lastSeeds ch1_2.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 45 (lastSeeds ch1_2.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_4 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 60 (lastSeeds ch1_3.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 60 (lastSeeds ch1_3.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 60 (lastSeeds ch1_3.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 60 (lastSeeds ch1_3.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_5 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 75 (lastSeeds ch1_4.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 75 (lastSeeds ch1_4.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 75 (lastSeeds ch1_4.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 75 (lastSeeds ch1_4.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_6 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 90 (lastSeeds ch1_5.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 90 (lastSeeds ch1_5.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 90 (lastSeeds ch1_5.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 90 (lastSeeds ch1_5.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_7 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 1) 0 105 (lastSeeds ch1_6.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 1) 0 105 (lastSeeds ch1_6.val) 15 => ?v = ModEightShortTile.chain (P 1) 0 105 (lastSeeds ch1_6.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 1) 0 105 (lastSeeds ch1_6.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_0 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 0 (init 2) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 0 (init 2) 15 => ?v = ModEightShortTile.chain (P 2) 0 0 (init 2) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 0 (init 2) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_1 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 15 (lastSeeds ch2_0.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 15 (lastSeeds ch2_0.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 15 (lastSeeds ch2_0.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 15 (lastSeeds ch2_0.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_2 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 30 (lastSeeds ch2_1.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 30 (lastSeeds ch2_1.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 30 (lastSeeds ch2_1.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 30 (lastSeeds ch2_1.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_3 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 45 (lastSeeds ch2_2.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 45 (lastSeeds ch2_2.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 45 (lastSeeds ch2_2.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 45 (lastSeeds ch2_2.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_4 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 60 (lastSeeds ch2_3.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 60 (lastSeeds ch2_3.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 60 (lastSeeds ch2_3.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 60 (lastSeeds ch2_3.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_5 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 75 (lastSeeds ch2_4.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 75 (lastSeeds ch2_4.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 75 (lastSeeds ch2_4.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 75 (lastSeeds ch2_4.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_6 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 90 (lastSeeds ch2_5.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 90 (lastSeeds ch2_5.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 90 (lastSeeds ch2_5.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 90 (lastSeeds ch2_5.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_7 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 2) 0 105 (lastSeeds ch2_6.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 2) 0 105 (lastSeeds ch2_6.val) 15 => ?v = ModEightShortTile.chain (P 2) 0 105 (lastSeeds ch2_6.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 2) 0 105 (lastSeeds ch2_6.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_0 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 0 (init 3) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 0 (init 3) 15 => ?v = ModEightShortTile.chain (P 3) 0 0 (init 3) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 0 (init 3) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_1 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 15 (lastSeeds ch3_0.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 15 (lastSeeds ch3_0.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 15 (lastSeeds ch3_0.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 15 (lastSeeds ch3_0.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_2 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 30 (lastSeeds ch3_1.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 30 (lastSeeds ch3_1.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 30 (lastSeeds ch3_1.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 30 (lastSeeds ch3_1.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_3 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 45 (lastSeeds ch3_2.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 45 (lastSeeds ch3_2.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 45 (lastSeeds ch3_2.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 45 (lastSeeds ch3_2.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_4 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 60 (lastSeeds ch3_3.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 60 (lastSeeds ch3_3.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 60 (lastSeeds ch3_3.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 60 (lastSeeds ch3_3.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_5 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 75 (lastSeeds ch3_4.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 75 (lastSeeds ch3_4.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 75 (lastSeeds ch3_4.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 75 (lastSeeds ch3_4.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_6 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 90 (lastSeeds ch3_5.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 90 (lastSeeds ch3_5.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 90 (lastSeeds ch3_5.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 90 (lastSeeds ch3_5.val) 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_7 : {z : List ModEightShortTile.TileOut // z = ModEightShortTile.chain (P 3) 0 105 (lastSeeds ch3_6.val) 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModEightShortTile.chain (P 3) 0 105 (lastSeeds ch3_6.val) 15 => ?v = ModEightShortTile.chain (P 3) 0 105 (lastSeeds ch3_6.val) 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModEightShortTile.chain (P 3) 0 105 (lastSeeds ch3_6.val) 15)

noncomputable def segments : List (List (List ModEightShortTile.TileOut)) :=
  [[ch0_0.val, ch0_1.val, ch0_2.val, ch0_3.val, ch0_4.val, ch0_5.val, ch0_6.val, ch0_7.val],
    [ch1_0.val, ch1_1.val, ch1_2.val, ch1_3.val, ch1_4.val, ch1_5.val, ch1_6.val, ch1_7.val],
    [ch2_0.val, ch2_1.val, ch2_2.val, ch2_3.val, ch2_4.val, ch2_5.val, ch2_6.val, ch2_7.val],
    [ch3_0.val, ch3_1.val, ch3_2.val, ch3_3.val, ch3_4.val, ch3_5.val, ch3_6.val, ch3_7.val]]

noncomputable def chainQ (c q : ℕ) : List ModEightShortTile.TileOut := (segments.getD c []).getD q []

def seedsQ (c : ℕ) : ℕ → List ℕ
  | 0 => init c
  | q + 1 => lastSeeds (chainQ c q)

theorem chainQ_eq (c q : ℕ) (hc : c < 4) (hq : q < 8) :
    chainQ c q = ModEightShortTile.chain (P c) 0 (15 * q) (seedsQ c q) 15 := by
  interval_cases c <;> interval_cases q
  · exact ch0_0.2
  · exact ch0_1.2
  · exact ch0_2.2
  · exact ch0_3.2
  · exact ch0_4.2
  · exact ch0_5.2
  · exact ch0_6.2
  · exact ch0_7.2
  · exact ch1_0.2
  · exact ch1_1.2
  · exact ch1_2.2
  · exact ch1_3.2
  · exact ch1_4.2
  · exact ch1_5.2
  · exact ch1_6.2
  · exact ch1_7.2
  · exact ch2_0.2
  · exact ch2_1.2
  · exact ch2_2.2
  · exact ch2_3.2
  · exact ch2_4.2
  · exact ch2_5.2
  · exact ch2_6.2
  · exact ch2_7.2
  · exact ch3_0.2
  · exact ch3_1.2
  · exact ch3_2.2
  · exact ch3_3.2
  · exact ch3_4.2
  · exact ch3_5.2
  · exact ch3_6.2
  · exact ch3_7.2


theorem last_map (A : ℕ → ℕ → ℕ) (s : ℕ) :
    lastSeeds ((List.range' s 15).map (tileTrue A)) = seedsOf A (s + 15) := by
  unfold lastSeeds
  rw [show (15 : ℕ) = 14 + 1 from rfl, List.range'_concat, List.map_append, List.map_singleton,
    List.getLastD_concat]
  unfold tileTrue
  rw [Nat.one_mul, Nat.add_assoc]

theorem chain_true (c : ℕ) (hc : c < 4) : ∀ q, q < 8 →
    seedsQ c q = seedsOf (Acl c) (15 * q) ∧
      chainQ c q = (List.range' (15 * q) 15).map (tileTrue (Acl c)) := by
  intro q hq
  induction q with
  | zero =>
    have s0 : seedsQ c 0 = seedsOf (Acl c) (15 * 0) := by rw [seedsQ, init_eq c hc]
    refine ⟨s0, ?_⟩
    rw [chainQ_eq c 0 hc hq, s0]
    exact chain_eq (Acl c) (P c) 0 (by decide) (tables c hc) (zeros c) (small c hc) 15 (15 * 0) (by norm_num)
  | succ q ih =>
    obtain ⟨_, hl⟩ := ih (by omega)
    have s1 : seedsQ c (q + 1) = seedsOf (Acl c) (15 * (q + 1)) := by
      rw [seedsQ, hl, last_map, show 15 * q + 15 = 15 * (q + 1) by ring]
    refine ⟨s1, ?_⟩
    rw [chainQ_eq c (q + 1) hc hq, s1]
    exact chain_eq (Acl c) (P c) 0 (by decide) (tables c hc) (zeros c) (small c hc) 15 (15 * (q + 1)) (by omega)

/-- Tile `b` of class `c`. -/
noncomputable def tileAt (c b : ℕ) : ModEightShortTile.TileOut := (chainQ c (b / 15)).getD (b % 15) ⟨0, 0, []⟩

/-- Packed short-term scores: lower and upper words of tile `b`, class `c`
(1024 lanes of 96 bits, bias `2 ^ 94`). -/
noncomputable def words (c : Fin 4) (b : ℕ) : ℕ × ℕ := ((tileAt c.val b).lo, (tileAt c.val b).hi)

theorem tileAt_eq (c b : ℕ) (hc : c < 4) (hb : b < 120) : tileAt c b = tileTrue (Acl c) b := by
  unfold tileAt
  rw [(chain_true c hc (b / 15) (by omega)).2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range' (Nat.mod_lt _ (by norm_num)), Option.map_some, Option.getD_some, Nat.one_mul,
    Nat.div_add_mod]

theorem lo_lt (A : ℕ → ℕ → ℕ) (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) (m : ℕ)
    (hm : ModEightShortTileLevel.jn m < 2 ^ 24) (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    LO A k m < 2 ^ 78 ∧ HI A k m < 2 ^ 78 :=
  ⟨LO_lt (A k) (hb k h1 h7) k m hm, HI_lt (A k) (hb k h1 h7) k m h7 hm⟩

theorem sides_lt (A : ℕ → ℕ → ℕ) (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) (m : ℕ)
    (hm : ModEightShortTileLevel.jn m < 2 ^ 24) :
    posLo A m < 2 ^ 88 ∧ negLo A m < 2 ^ 88 ∧ posHi A m < 2 ^ 88 ∧ negHi A m < 2 ^ 88 := by
  obtain ⟨l1, h1⟩ := lo_lt A hb m hm 1 le_rfl (by norm_num)
  obtain ⟨l2, h2⟩ := lo_lt A hb m hm 2 (by norm_num) (by norm_num)
  obtain ⟨l3, h3⟩ := lo_lt A hb m hm 3 (by norm_num) (by norm_num)
  obtain ⟨l4, h4⟩ := lo_lt A hb m hm 4 (by norm_num) (by norm_num)
  obtain ⟨l5, h5⟩ := lo_lt A hb m hm 5 (by norm_num) (by norm_num)
  obtain ⟨l6, h6⟩ := lo_lt A hb m hm 6 (by norm_num) (by norm_num)
  obtain ⟨l7, h7⟩ := lo_lt A hb m hm 7 (by norm_num) (by norm_num)
  have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
  unfold posLo negLo posHi negHi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem lane_eq (c : ℕ) (hc : c < 4) (i : ℕ) (hi : i ≤ 121767) :
    lane 96 (i % 1024) (tileTrue (Acl c) (i / 1024)).lo = 2 ^ 94 + posLo (Acl c) i - negLo (Acl c) i ∧
      lane 96 (i % 1024) (tileTrue (Acl c) (i / 1024)).hi = 2 ^ 94 + posHi (Acl c) i - negHi (Acl c) i := by
  have bnd : ∀ r < 1024, posLo (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧
      negLo (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧ posHi (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧
      negHi (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 := fun r hr =>
    sides_lt (Acl c) (small c hc) _ (ModEightShortTileLevel.jn_lt _ r (by omega) hr)
  have big : (2 : ℕ) ^ 94 + 2 ^ 88 ≤ 2 ^ 96 := by norm_num
  unfold tileTrue
  dsimp only
  rw [lane_word 96 1024 _ (fun r hr => by have := bnd r hr; omega) (Nat.mod_lt _ (by norm_num)),
    lane_word 96 1024 _ (fun r hr => by have := bnd r hr; omega) (Nat.mod_lt _ (by norm_num)),
    Nat.div_add_mod]
  exact ⟨rfl, rfl⟩

/-- Integer bounds `(lower, upper)` for node `i`, class `c`, scaled by `SD`. -/
def raw (i : ℕ) (c : Fin 4) : ℤ × ℤ :=
  let p := words c (i / 1024)
  ((lane 96 (i % 1024) p.1 : ℤ) - 2 ^ 94, (lane 96 (i % 1024) p.2 : ℤ) - 2 ^ 94)

theorem raw_eq (i : ℕ) (hi : i ≤ 121767) (c : Fin 4) :
    (raw i c).1 = (posLo (Acl c.val) i : ℤ) - negLo (Acl c.val) i ∧
      (raw i c).2 = (posHi (Acl c.val) i : ℤ) - negHi (Acl c.val) i := by
  have hc := c.isLt
  have b := sides_lt (Acl c.val) (small c.val hc) i (ModEightShortTileLevel.jn_lt (i / 1024) (i % 1024)
    (by omega) (Nat.mod_lt _ (by norm_num)) |>.trans_le' (by rw [Nat.div_add_mod]))
  obtain ⟨e1, e2⟩ := lane_eq c.val hc i hi
  have w1 : (words c (i / 1024)).1 = (tileTrue (Acl c.val) (i / 1024)).lo := by
    unfold words; rw [tileAt_eq c.val _ hc (by omega)]
  have w2 : (words c (i / 1024)).2 = (tileTrue (Acl c.val) (i / 1024)).hi := by
    unfold words; rw [tileAt_eq c.val _ hc (by omega)]
  have p88 : (2 : ℕ) ^ 88 ≤ 2 ^ 94 := by norm_num
  unfold raw
  dsimp only
  rw [w1, w2, e1, e2]
  constructor
  · rw [Nat.cast_sub (by omega)]; push_cast; ring
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem short_bounds (i : ℕ) (hi : i ≤ 121767) (c : Fin 4) :
    ((raw i c).1 : ℝ) ≤ (SD : ℝ) * mass c.val i ∧ (SD : ℝ) * mass c.val i ≤ ((raw i c).2 : ℝ) := by
  obtain ⟨e1, e2⟩ := raw_eq i hi c
  obtain ⟨b1, b2⟩ := bracket c.val i c.isLt hi
  rw [e1, e2]
  push_cast
  exact ⟨b1, b2⟩

/-- Same shape as the grid bridge: masses of class `residue c` up to `x`. -/
def prefixMass (f : ℕ → ℝ) (a x : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % 8 = a % 8), f n

def residue (c : Fin 4) : ℕ := ![1, 3, 5, 7] c

theorem residue_eq (c : Fin 4) : residue c % 8 = ModEightShortCount.res c.val := by
  fin_cases c <;> rfl

theorem short_input (i : ℕ) (hi : i ≤ 121767) (c : Fin 4) :
    let v := ((420 * 4096 * 524288 : ℤ) : ℝ) *
      prefixMass (ModThreeLogMass.shortMass 16000000) (residue c)
        (ModThreeMicroNodes.node (11955180 + 16 * i))
    ((raw i c).1 : ℝ) ≤ v ∧ v ≤ ((raw i c).2 : ℝ) := by
  have e : ((420 * 4096 * 524288 : ℤ) : ℝ) * prefixMass (ModThreeLogMass.shortMass 16000000)
      (residue c) (ModThreeMicroNodes.node (11955180 + 16 * i)) = (SD : ℝ) * mass c.val i := by
    unfold prefixMass mass SD
    rw [residue_eq]
    push_cast
    rfl
  dsimp only
  rw [e]
  exact short_bounds i hi c

/-- The same bounds for the short-term sum written as `D S * V`. -/
theorem short_term (i : ℕ) (hi : i ≤ 121767) (c : Fin 4) (V : ModThreeLogSplit.AF)
    (hV : ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough ModThreeLogShort.wheel
      ↑ArithmeticFunction.zeta) ModThreeBasisBins.top * V = 1) :
    let v := (SD : ℝ) * ∑ n ∈ (range (ModThreeMicroNodes.node (11955180 + 16 * i) + 1)).filter
      (fun n => n % 8 = ModEightShortCount.res c.val),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n
    ((raw i c).1 : ℝ) ≤ v ∧ v ≤ ((raw i c).2 : ℝ) := by
  have hx := (node_range i hi).2
  have e : ∑ n ∈ (range (ModThreeMicroNodes.node (11955180 + 16 * i) + 1)).filter
      (fun n => n % 8 = ModEightShortCount.res c.val),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n = mass c.val i := by
    unfold mass
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ 700000000000 := by
      have := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_range] at this
      have : ModThreeMicroNodes.node (ModEightShortTileLevel.jn i) = ModThreeMicroNodes.node (11955180 + 16 * i) := rfl
      omega
    rw [ModThreeLogShort.short_expansion _ (by unfold ModThreeBasisBins.top; norm_num) V hV n hn']
    rfl
  dsimp only
  rw [e]
  exact short_bounds i hi c

end ModEightShortTerm
end

noncomputable section
namespace ModEightShortMerge
open ModEightGridBridge ModEightGridShortAdapter

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st0 : PLift (checkTile ModEightShortTerm.words 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st1 : PLift (checkTile ModEightShortTerm.words 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st2 : PLift (checkTile ModEightShortTerm.words 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st3 : PLift (checkTile ModEightShortTerm.words 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st4 : PLift (checkTile ModEightShortTerm.words 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st5 : PLift (checkTile ModEightShortTerm.words 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st6 : PLift (checkTile ModEightShortTerm.words 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st7 : PLift (checkTile ModEightShortTerm.words 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st8 : PLift (checkTile ModEightShortTerm.words 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st9 : PLift (checkTile ModEightShortTerm.words 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st10 : PLift (checkTile ModEightShortTerm.words 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st11 : PLift (checkTile ModEightShortTerm.words 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st12 : PLift (checkTile ModEightShortTerm.words 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st13 : PLift (checkTile ModEightShortTerm.words 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st14 : PLift (checkTile ModEightShortTerm.words 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st15 : PLift (checkTile ModEightShortTerm.words 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st16 : PLift (checkTile ModEightShortTerm.words 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st17 : PLift (checkTile ModEightShortTerm.words 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st18 : PLift (checkTile ModEightShortTerm.words 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st19 : PLift (checkTile ModEightShortTerm.words 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st20 : PLift (checkTile ModEightShortTerm.words 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st21 : PLift (checkTile ModEightShortTerm.words 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st22 : PLift (checkTile ModEightShortTerm.words 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st23 : PLift (checkTile ModEightShortTerm.words 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st24 : PLift (checkTile ModEightShortTerm.words 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st25 : PLift (checkTile ModEightShortTerm.words 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st26 : PLift (checkTile ModEightShortTerm.words 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st27 : PLift (checkTile ModEightShortTerm.words 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st28 : PLift (checkTile ModEightShortTerm.words 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st29 : PLift (checkTile ModEightShortTerm.words 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st30 : PLift (checkTile ModEightShortTerm.words 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st31 : PLift (checkTile ModEightShortTerm.words 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st32 : PLift (checkTile ModEightShortTerm.words 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st33 : PLift (checkTile ModEightShortTerm.words 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st34 : PLift (checkTile ModEightShortTerm.words 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st35 : PLift (checkTile ModEightShortTerm.words 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st36 : PLift (checkTile ModEightShortTerm.words 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st37 : PLift (checkTile ModEightShortTerm.words 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st38 : PLift (checkTile ModEightShortTerm.words 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st39 : PLift (checkTile ModEightShortTerm.words 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st40 : PLift (checkTile ModEightShortTerm.words 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st41 : PLift (checkTile ModEightShortTerm.words 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st42 : PLift (checkTile ModEightShortTerm.words 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st43 : PLift (checkTile ModEightShortTerm.words 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st44 : PLift (checkTile ModEightShortTerm.words 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st45 : PLift (checkTile ModEightShortTerm.words 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st46 : PLift (checkTile ModEightShortTerm.words 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st47 : PLift (checkTile ModEightShortTerm.words 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st48 : PLift (checkTile ModEightShortTerm.words 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st49 : PLift (checkTile ModEightShortTerm.words 49 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st50 : PLift (checkTile ModEightShortTerm.words 50 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st51 : PLift (checkTile ModEightShortTerm.words 51 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st52 : PLift (checkTile ModEightShortTerm.words 52 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st53 : PLift (checkTile ModEightShortTerm.words 53 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st54 : PLift (checkTile ModEightShortTerm.words 54 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st55 : PLift (checkTile ModEightShortTerm.words 55 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st56 : PLift (checkTile ModEightShortTerm.words 56 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st57 : PLift (checkTile ModEightShortTerm.words 57 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st58 : PLift (checkTile ModEightShortTerm.words 58 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st59 : PLift (checkTile ModEightShortTerm.words 59 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st60 : PLift (checkTile ModEightShortTerm.words 60 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st61 : PLift (checkTile ModEightShortTerm.words 61 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st62 : PLift (checkTile ModEightShortTerm.words 62 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st63 : PLift (checkTile ModEightShortTerm.words 63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st64 : PLift (checkTile ModEightShortTerm.words 64 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st65 : PLift (checkTile ModEightShortTerm.words 65 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st66 : PLift (checkTile ModEightShortTerm.words 66 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st67 : PLift (checkTile ModEightShortTerm.words 67 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st68 : PLift (checkTile ModEightShortTerm.words 68 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st69 : PLift (checkTile ModEightShortTerm.words 69 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st70 : PLift (checkTile ModEightShortTerm.words 70 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st71 : PLift (checkTile ModEightShortTerm.words 71 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st72 : PLift (checkTile ModEightShortTerm.words 72 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st73 : PLift (checkTile ModEightShortTerm.words 73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st74 : PLift (checkTile ModEightShortTerm.words 74 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st75 : PLift (checkTile ModEightShortTerm.words 75 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st76 : PLift (checkTile ModEightShortTerm.words 76 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st77 : PLift (checkTile ModEightShortTerm.words 77 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st78 : PLift (checkTile ModEightShortTerm.words 78 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st79 : PLift (checkTile ModEightShortTerm.words 79 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st80 : PLift (checkTile ModEightShortTerm.words 80 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st81 : PLift (checkTile ModEightShortTerm.words 81 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st82 : PLift (checkTile ModEightShortTerm.words 82 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st83 : PLift (checkTile ModEightShortTerm.words 83 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st84 : PLift (checkTile ModEightShortTerm.words 84 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st85 : PLift (checkTile ModEightShortTerm.words 85 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st86 : PLift (checkTile ModEightShortTerm.words 86 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st87 : PLift (checkTile ModEightShortTerm.words 87 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st88 : PLift (checkTile ModEightShortTerm.words 88 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st89 : PLift (checkTile ModEightShortTerm.words 89 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st90 : PLift (checkTile ModEightShortTerm.words 90 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st91 : PLift (checkTile ModEightShortTerm.words 91 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st92 : PLift (checkTile ModEightShortTerm.words 92 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st93 : PLift (checkTile ModEightShortTerm.words 93 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st94 : PLift (checkTile ModEightShortTerm.words 94 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st95 : PLift (checkTile ModEightShortTerm.words 95 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st96 : PLift (checkTile ModEightShortTerm.words 96 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st97 : PLift (checkTile ModEightShortTerm.words 97 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st98 : PLift (checkTile ModEightShortTerm.words 98 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st99 : PLift (checkTile ModEightShortTerm.words 99 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st100 : PLift (checkTile ModEightShortTerm.words 100 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st101 : PLift (checkTile ModEightShortTerm.words 101 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st102 : PLift (checkTile ModEightShortTerm.words 102 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st103 : PLift (checkTile ModEightShortTerm.words 103 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st104 : PLift (checkTile ModEightShortTerm.words 104 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st105 : PLift (checkTile ModEightShortTerm.words 105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st106 : PLift (checkTile ModEightShortTerm.words 106 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st107 : PLift (checkTile ModEightShortTerm.words 107 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st108 : PLift (checkTile ModEightShortTerm.words 108 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st109 : PLift (checkTile ModEightShortTerm.words 109 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st110 : PLift (checkTile ModEightShortTerm.words 110 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st111 : PLift (checkTile ModEightShortTerm.words 111 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st112 : PLift (checkTile ModEightShortTerm.words 112 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st113 : PLift (checkTile ModEightShortTerm.words 113 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st114 : PLift (checkTile ModEightShortTerm.words 114 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st115 : PLift (checkTile ModEightShortTerm.words 115 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st116 : PLift (checkTile ModEightShortTerm.words 116 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st117 : PLift (checkTile ModEightShortTerm.words 117 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st118 : PLift (checkTile ModEightShortTerm.words 118 = true) := ⟨by decide +kernel⟩

theorem checked (b : ℕ) (hb : b < 119) : checkTile ModEightShortTerm.words b = true := by
  interval_cases b
  exacts [st0.down, st1.down, st2.down, st3.down, st4.down, st5.down, st6.down, st7.down, st8.down, st9.down, st10.down, st11.down, st12.down, st13.down, st14.down, st15.down, st16.down, st17.down, st18.down, st19.down, st20.down, st21.down, st22.down, st23.down, st24.down, st25.down, st26.down, st27.down, st28.down, st29.down, st30.down, st31.down, st32.down, st33.down, st34.down, st35.down, st36.down, st37.down, st38.down, st39.down, st40.down, st41.down, st42.down, st43.down, st44.down, st45.down, st46.down, st47.down, st48.down, st49.down, st50.down, st51.down, st52.down, st53.down, st54.down, st55.down, st56.down, st57.down, st58.down, st59.down, st60.down, st61.down, st62.down, st63.down, st64.down, st65.down, st66.down, st67.down, st68.down, st69.down, st70.down, st71.down, st72.down, st73.down, st74.down, st75.down, st76.down, st77.down, st78.down, st79.down, st80.down, st81.down, st82.down, st83.down, st84.down, st85.down, st86.down, st87.down, st88.down, st89.down, st90.down, st91.down, st92.down, st93.down, st94.down, st95.down, st96.down, st97.down, st98.down, st99.down, st100.down, st101.down, st102.down, st103.down, st104.down, st105.down, st106.down, st107.down, st108.down, st109.down, st110.down, st111.down, st112.down, st113.down, st114.down, st115.down, st116.down, st117.down, st118.down]

theorem raw_eq_adapter : ModEightShortTerm.raw = ModEightGridShortAdapter.raw ModEightShortTerm.words := rfl

theorem raw_input : ShortInput ModEightShortTerm.raw := by
  intro i hi c
  rw [xAt_eq i hi]
  exact ModEightShortTerm.short_input i hi c

theorem short_input : ShortInput shortBounds :=
  short_input_of_checked ModEightShortTerm.words checked raw_input

end ModEightShortMerge
end

namespace ModEightGridFinal
open ModEightGridBridge

theorem tail8 : TailInput := fun a n ha hn => ModEightAnalyticTail.frozen_on_tail a n ha hn

theorem tail10 : ModTenFiniteBridge.ModTenTailInput := fun a n ha hn =>
  ModTenAnalyticTail.frozen_on_tail a n ha hn

end ModEightGridFinal

theorem Conjectures.Cuts.Task53fc5fe67fa7bf4961ca015c : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a x h3 h105 h30 hev h10 ha hc hx
  by_cases h6 : 6 < q
  · exact ModEightGridBridge.target_b6f8882b_of_inputs ModEightGridFinal.tail8
      ModEightGridFinal.tail10 ModEightLongMerge.long8 ModEightShortMerge.short_input
      q a x h3 h105 h30 hev h10 h6 ha hc hx
  · by_cases h5 : q ≤ 5
    · exact Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302 q a x h3 h10 h5 ha hc hx
    · have hq : q = 6 := by omega
      subst hq
      rw [show Nat.totient 6 = 2 by decide]
      push_cast
      exact ModSixEvenLayer.six a x ha hc hx
