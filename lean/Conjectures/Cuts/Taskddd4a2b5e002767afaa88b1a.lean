import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Cuts.Task0a91116ada5cb3f110a24b13

namespace Goldbach.LinnikQuarter

open Filter Topology

noncomputable section

/-- Keep every sum of at most six powers within the quarter-power cutoff. -/
def quarterLen (N : ℕ) : ℕ := Nat.log 2 N / 4 - 3

def radiusDenominator (N : ℕ) : ℕ := 2 ^ (quarterLen N / 2)

def radiusHeight (N : ℕ) : ℕ := (4 * N + radiusDenominator N) / (radiusDenominator N + 1)

lemma quarterLen_tendsto : Tendsto quarterLen atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (4 * (b + 3)), fun N hN => ?_⟩
  have hlog : 4 * (b + 3) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  unfold quarterLen
  omega

lemma quarterLen_le_log (N : ℕ) (hN : 2 ^ 12 ≤ N) :
    4 * (quarterLen N + 3) ≤ Nat.log 2 N := by
  have hlog : 12 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  unfold quarterLen
  omega

lemma log_lt_quarterLen_succ (N : ℕ) : Nat.log 2 N + 1 ≤ 4 * (quarterLen N + 4) := by
  unfold quarterLen
  omega

lemma pow_cutoff (N : ℕ) (hN : 2 ^ 12 ≤ N) :
    6 * (2 : ℝ) ^ quarterLen N ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hp : (2 : ℝ) ^ (4 * (quarterLen N + 3)) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) (quarterLen_le_log N hN)).trans
      (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  rw [Nat.mul_comm 4, pow_mul, pow_add] at hp
  have h8 : 8 * (2 : ℝ) ^ quarterLen N ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    have heq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
      norm_num
    rw [heq]
    norm_num at hp
    simpa [mul_comm] using hp
  nlinarith [show 0 ≤ (2 : ℝ) ^ quarterLen N by positivity]

lemma pow_cutoff_lower (N : ℕ) : (N : ℝ) ^ (1 / 4 : ℝ) ≤ 16 * (2 : ℝ) ^ quarterLen N := by
  have hp : (N : ℝ) ≤ (2 : ℝ) ^ (4 * (quarterLen N + 4)) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (log_lt_quarterLen_succ N))
  rw [Nat.mul_comm 4, pow_mul, pow_add] at hp
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
  norm_num at hp ⊢
  simpa [mul_comm] using hp

lemma quarterLen_bounds (N : ℕ) (hN : 2 ^ 12 ≤ N) :
    Real.log (N : ℝ) / (4 * Real.log 2) - 4 ≤ (quarterLen N : ℝ) ∧
    (quarterLen N : ℝ) ≤ Real.log (N : ℝ) / (4 * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlo : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hhi : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_lo : Real.log (N : ℝ) < ((Nat.log 2 N : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_lt_log hN0 hlo
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hlog_hi : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hhi
    rwa [Real.log_pow] at h
  have hd1 : (4 : ℝ) * ((quarterLen N : ℝ) + 3) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast quarterLen_le_log N hN
  have hd2 : (Nat.log 2 N : ℝ) + 1 ≤ 4 * ((quarterLen N : ℝ) + 4) := by
    exact_mod_cast log_lt_quarterLen_succ N
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma log_div_quarterLen_tendsto :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (quarterLen N : ℝ)) atTop (𝓝 (4 * Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (quarterLen N : ℝ) / Real.log (N : ℝ)) atTop
      (𝓝 (1 / (4 * Real.log 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun N : ℕ => 1 / (4 * Real.log 2) - 4 / Real.log (N : ℝ)) atTop
          (𝓝 (1 / (4 * Real.log 2))) by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogN))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 ^ 12 : ℕ)] with N hN
      have hlp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hb := (quarterLen_bounds N hN).1
      have h := div_le_div_of_nonneg_right hb hlp.le
      convert h using 1
      field_simp [hlp.ne', hl2.ne']
    · filter_upwards [eventually_ge_atTop (2 ^ 12 : ℕ)] with N hN
      have hlp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hb := (quarterLen_bounds N hN).2
      rw [div_le_iff₀ hlp]
      exact hb.trans_eq (by rw [div_eq_inv_mul, one_div])
  have hne : (1 / (4 * Real.log 2) : ℝ) ≠ 0 := by positivity
  have hrecip := hinv.inv₀ hne
  rw [show (1 / (4 * Real.log 2))⁻¹ = 4 * Real.log 2 by field_simp] at hrecip
  exact hrecip.congr' <| Filter.Eventually.of_forall fun _ => by simp [inv_div]

lemma radiusDenominator_pos (N : ℕ) : 0 < radiusDenominator N := by
  unfold radiusDenominator
  positivity

lemma radiusDenominator_sq_le (N : ℕ) : radiusDenominator N ^ 2 ≤ 2 ^ quarterLen N := by
  unfold radiusDenominator
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma pow_quarterLen_le_radiusDenominator (N : ℕ) :
    2 ^ quarterLen N ≤ 2 * radiusDenominator N ^ 2 := by
  unfold radiusDenominator
  rw [← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma radiusHeight_equiv (N : ℕ) :
    4 * N ≤ radiusHeight N * (radiusDenominator N + 1) ∧
    radiusHeight N * (radiusDenominator N + 1) ≤ 4 * N + radiusDenominator N := by
  unfold radiusHeight
  let K := radiusDenominator N + 1
  change 4 * N ≤ ((4 * N + radiusDenominator N) / K) * K ∧
    ((4 * N + radiusDenominator N) / K) * K ≤ 4 * N + radiusDenominator N
  have h0 : 0 < K := by simp [K]
  have ha := Nat.mod_add_div (4 * N + radiusDenominator N) K
  have hb := Nat.mod_lt (4 * N + radiusDenominator N) h0
  rw [Nat.mul_comm K] at ha
  omega

lemma radiusDenominator_tendsto : Tendsto radiusDenominator atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (quarterLen_tendsto.eventually_ge_atTop (2 * b))
  refine ⟨N, fun n hn => ?_⟩
  have hm := hN n hn
  have htwo : ∀ b : ℕ, b ≤ 2 ^ b := by
    intro a
    induction a with
    | zero => decide
    | succ a ha =>
      rw [pow_succ]
      have hpos := Nat.two_pow_pos a
      omega
  calc b ≤ 2 ^ b := htwo b
    _ ≤ radiusDenominator n := Nat.pow_le_pow_right (by decide) (by omega)

lemma radiusDenominator_upper (N : ℕ) (hN : 2 ^ 12 ≤ N) :
    (radiusDenominator N : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
  have hpow := pow_cutoff N hN
  have hr : (radiusDenominator N : ℝ) ^ 2 ≤ (2 : ℝ) ^ quarterLen N := by
    exact_mod_cast radiusDenominator_sq_le N
  have hp : ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [hp]
  nlinarith [show 0 ≤ (2 : ℝ) ^ quarterLen N by positivity]

lemma radiusDenominator_lower (N : ℕ) :
    (N : ℝ) ^ (1 / 8 : ℝ) ≤ 6 * (radiusDenominator N : ℝ) := by
  have hr : (2 : ℝ) ^ quarterLen N ≤ 2 * (radiusDenominator N : ℝ) ^ 2 := by
    exact_mod_cast pow_quarterLen_le_radiusDenominator N
  have hp : ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [hp]
  nlinarith [pow_cutoff_lower N, sq_nonneg (radiusDenominator N : ℝ)]

lemma radiusDenominator_le_N (N : ℕ) (hN : 2 ^ 12 ≤ N) : radiusDenominator N ≤ N := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h := radiusDenominator_upper N hN
  have hpow : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/8:ℝ) ≤ 1)
  exact_mod_cast h.trans hpow

lemma radiusHeight_upper (N : ℕ) (hN : 2 ^ 12 ≤ N) :
    (radiusHeight N : ℝ) ≤ 30 * (N : ℝ) ^ (7 / 8 : ℝ) := by
  have h : (radiusHeight N : ℝ) * ((radiusDenominator N : ℝ) + 1) ≤ 5 * (N : ℝ) := by
    have h' := (radiusHeight_equiv N).2.trans
      (Nat.add_le_add_left (radiusDenominator_le_N N hN) (4 * N))
    have hc : ((radiusHeight N * (radiusDenominator N + 1) : ℕ) : ℝ) ≤
        ((4 * N + N : ℕ) : ℝ) := Nat.cast_le.mpr h'
    push_cast at hc
    linarith
  have hmul := mul_le_mul_of_nonneg_left (radiusDenominator_lower N)
    (show 0 ≤ (radiusHeight N : ℝ) by positivity)
  have h₁ : (radiusHeight N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ 30 * (N : ℝ) := by
    nlinarith [show 0 ≤ (radiusHeight N : ℝ) by positivity]
  rw [← mul_le_mul_iff_of_pos_right (show 0 < (N : ℝ) ^ (1 / 8 : ℝ) by positivity)]
  calc (radiusHeight N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ 30 * (N : ℝ) := h₁
    _ = 30 * (N : ℝ) ^ (7 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      norm_num

end
end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter
open Filter Topology

lemma eventually_log_le_three : ∀ᶠ N : ℕ in atTop,
    Real.log (N : ℝ) ≤ 3 * (quarterLen N : ℝ) := by
  have hl : 4 * Real.log 2 < 3 := by linarith [Real.log_two_lt_d9]
  filter_upwards [log_div_quarterLen_tendsto.eventually_lt_const hl,
    quarterLen_tendsto.eventually_ge_atTop 1] with N hN hquarter
  have hpos : 0 < (quarterLen N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hquarter
  exact ((div_lt_iff₀ hpos).mp hN).le

lemma eventually_six_pow_lt : ∀ᶠ N : ℕ in atTop,
    6 * 2 ^ quarterLen N < N := by
  filter_upwards [eventually_ge_atTop (2 ^ 12 : ℕ)] with N hN
  have hN₁ : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hpow := Real.rpow_lt_self_of_one_lt hN₁ (show (1 / 4 : ℝ) < 1 by norm_num)
  exact_mod_cast (pow_cutoff N hN).trans_lt hpow

end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable section

/- The model coefficient, pair-energy, and assembly arguments are adapted from
   psyear’s accepted Task0a91116ada5cb3f110a24b13 (public commit f1fccd09a).
   The model arithmetic rests on the development cited in Taskd7633dd858178f9bdbc49612. -/

def Q1 (X : ℕ) : ℕ := ⌊x X ^ (1 / 10 : ℝ)⌋₊

def g1 (X : ℕ) : ℕ → ℂ := model (Q1 X)

def f1 (X : ℕ) (n : ℕ) : ℂ := vM n - g1 X n

def Sg1 (X : ℕ) : ℝ → ℂ := expSum (g1 X) (Y X)

def F1 (X : ℕ) : ℝ → ℂ := expSum (f1 X) (Y X)

def coeff6 : ℝ := 1 / 2

def height6 : ℝ := 9 / 100

def quartic (z : ℂ) : ℂ := z ^ 4 - (coeff6 : ℂ) * z ^ 3

def tuples6 (N j : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ t : Fin j → Fin (quarterLen N), v (N - powSum t)

def mangoldtCount6 (N j : ℕ) : ℝ := tuples6 N j goldbachR

def primeCount6 (N j : ℕ) : ℝ := tuples6 N j primeWeight

def pieceCount6 (v w : ℕ → ℂ) (N k : ℕ) : ℝ :=
  tuples6 N k (fun n => (addCount v w N n).re)

def signed6 (l : ℕ) (v : ℕ → ℝ) : ℝ := v 6 - coeff6 * (l : ℝ) * v 5

def scale6 (N : ℕ) : ℝ := (N : ℝ) * (quarterLen N : ℝ) ^ 6

def meanSeries6 (N k : ℕ) : ℝ := tuples6 N k localMass / (quarterLen N : ℝ) ^ k

def signedMean6 (N : ℕ) : ℝ := meanSeries6 N 6 - coeff6 * meanSeries6 N 5

def pairConstant6 : ℝ := 4 * Real.log 2 + (selbergCs - 1) * 2 * C₂ * sigma

def pairEnergy6 (X : ℕ) : ℝ :=
  ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2 ∂haar

def centeredIntegral6 (X : ℕ) : ℂ :=
  ∫ α, F1 X α ^ 2 * zMean (quarterLen (Y X)) α ^ 2 *
    quartic (zMean (quarterLen (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar

def centered6 (X : ℕ) : ℝ := (centeredIntegral6 X).re

lemma quarterLen_pow_sq_le (N : ℕ) (hN : 1 ≤ N) : (2 ^ quarterLen N) ^ 2 ≤ N := by
  have h1 : 2 * quarterLen N ≤ Nat.log 2 N := by unfold quarterLen; omega
  calc (2 ^ quarterLen N) ^ 2 = 2 ^ (2 * quarterLen N) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ N := Nat.pow_log_le_self 2 (by omega)

lemma two_pow_quarterLen_le_sqrt (N : ℕ) (hN : 1 ≤ N) :
    ((2 : ℝ) ^ quarterLen N) ≤ Real.sqrt (N : ℝ) := by
  have h : ((2 : ℝ) ^ quarterLen N) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast quarterLen_pow_sq_le N hN
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ quarterLen N)]
  exact Real.sqrt_le_sqrt h

lemma Q1_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ Q1 X := by
  unfold Q1
  apply Nat.le_floor
  have hx : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  exact_mod_cast Real.one_le_rpow hx (by norm_num)

lemma Q1_le_tight (X : ℕ) : (Q1 X : ℝ) ≤ x X ^ (1 / 10 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma Q1_le (X : ℕ) : (Q1 X : ℝ) ≤ x X ^ (1 / 5 : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [Q1, x]
  · exact (Q1_le_tight X).trans
      (Real.rpow_le_rpow_of_exponent_le (PowerSavingShell.one_le_x hX) (by norm_num))

lemma Q1_gt_sub_one (X : ℕ) : x X ^ (1 / 10 : ℝ) - 1 < (Q1 X : ℝ) := by
  have := Nat.lt_floor_add_one (x X ^ (1 / 10 : ℝ))
  unfold Q1
  linarith

lemma Q1_le_X {X : ℕ} (hX : 1 ≤ X) : Q1 X ≤ X := by
  have hx : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have h1 : (Q1 X : ℝ) ≤ x X :=
    (Q1_le X).trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (show (1 / 5 : ℝ) ≤ 1 by norm_num))
  unfold x at h1
  exact_mod_cast h1

lemma tendsto_Y6 : Tendsto Y atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by unfold Y; omega⟩

lemma continuous_F1 (X : ℕ) : Continuous (F1 X) :=
  LinnikAssembly.continuous_expSum (f1 X) (Y X)

lemma continuous_Sg1 (X : ℕ) : Continuous (Sg1 X) :=
  LinnikAssembly.continuous_expSum (g1 X) (Y X)

lemma continuous_S6 (X : ℕ) : Continuous (S X) :=
  LinnikAssembly.continuous_expSum vM (Y X)

end
end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable section

lemma weightTotal_Q1_le {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q1 X) ≤ 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2 := by
  have hQ1 : 1 ≤ Q1 X := Q1_pos hX
  have htot := (ps_model_weights_of (Q1 X) hQ1).2
  have hWb : weightBound (Q1 X) ≤ 3 * L X ^ 2 := by
    unfold weightBound L
    have hQ1R : (1 : ℝ) ≤ (Q1 X : ℝ) := by exact_mod_cast hQ1
    have hQle : (Q1 X : ℝ) ≤ 2 * x X := by
      have h1 : Q1 X ≤ X := Q1_le_X hX
      unfold x
      have : (Q1 X : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
      linarith
    have hlog : Real.log (Q1 X : ℝ) ≤ Real.log (2 * x X) := Real.log_le_log (by linarith) hQle
    have hnn : 0 ≤ 1 + Real.log (Q1 X : ℝ) := by linarith [Real.log_nonneg hQ1R]
    have hsq := pow_le_pow_left₀ hnn (by linarith : 1 + Real.log (Q1 X : ℝ) ≤ 1 + Real.log (2 * x X)) 2
    linarith
  have hW0 : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
  calc weightTotal (Q1 X) ≤ (Q1 X : ℝ) * weightBound (Q1 X) := htot
    _ ≤ x X ^ (1 / 5 : ℝ) * (3 * L X ^ 2) :=
        mul_le_mul (Q1_le X) hWb hW0 (Real.rpow_nonneg (Nat.cast_nonneg X) _)
    _ = 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2 := by ring

lemma singularTrunc_Q1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ n : ℕ, 0 < n → n ≤ Y X → Even n → |singularTrunc (Q1 X) n - series n| ≤ ε := by
  intro ε hε
  obtain ⟨K, hK0, hsing⟩ := Linnik.singular_uniform_bound lk_twin_of
  obtain ⟨Xd, -, hdiv⟩ := ps_divisor_budget_of fixedExponents
  have hξ_eq : ξ fixedExponents = 1 / 1000000 := by unfold ξ s fixedExponents; norm_num
  have hexp : (0 : ℝ) < 1 / 40 - ξ fixedExponents := by rw [hξ_eq]; norm_num
  have htend : Tendsto (fun X : ℕ => x X ^ (1 / 40 - ξ fixedExponents)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have htend5 : Tendsto (fun X : ℕ => x X ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max Xd 3), htend5.eventually_ge_atTop 2,
    htend.eventually_ge_atTop ((K + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) / ε)] with X hX hQ2 hbig
  intro n hn hnY heven
  have hXd : Xd ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hQ1 : 0 < Q1 X := Q1_pos (by omega)
  have hx0 : (0 : ℝ) < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hn4X : n ≤ 4 * X := by unfold Y at hnY; omega
  have hd_le : (n.divisors.card : ℝ) ≤ x X ^ ξ fixedExponents :=
    (hdiv X hXd n hn hn4X).1
  have hQlo : x X ^ (1 / 10 : ℝ) / 2 ≤ (Q1 X : ℝ) := by
    have h1 := Q1_gt_sub_one X
    have h2 : (2 : ℝ) ≤ x X ^ (1 / 10 : ℝ) := hQ2
    linarith
  have hQpos : (0 : ℝ) < (Q1 X : ℝ) := by exact_mod_cast hQ1
  have hQ4 : x X ^ (1 / 40 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (Q1 X : ℝ) ^ (1 / 4 : ℝ) := by
    calc x X ^ (1 / 40 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ)
        = (x X ^ (1 / 10 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (Q1 X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hQlo (by norm_num)
  have h1 := hsing n (Q1 X) hn heven hQ1
  have hden : 0 < (Q1 X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hQpos _
  refine h1.trans ?_
  rw [div_le_iff₀ hden]
  have hcomb : x X ^ ξ fixedExponents * x X ^ (1 / 40 - ξ fixedExponents) = x X ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hbig' : (K + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ε * x X ^ (1 / 40 - ξ fixedExponents) :=
    ((div_le_iff₀ hε).1 hbig).trans_eq (mul_comm _ _)
  have hK_le : K * (n.divisors.card : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤
      ε * x X ^ (1 / 40 : ℝ) := by
    calc K * (n.divisors.card : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)
        ≤ (K + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) * x X ^ ξ fixedExponents := by
          have h1 : K * (n.divisors.card : ℝ) ≤ (K + 1) * x X ^ ξ fixedExponents := by
            have hK1 : K ≤ K + 1 := by linarith
            exact mul_le_mul hK1 hd_le (Nat.cast_nonneg _) (by linarith)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
          linarith
      _ ≤ (ε * x X ^ (1 / 40 - ξ fixedExponents)) * x X ^ ξ fixedExponents :=
          mul_le_mul_of_nonneg_right hbig' (by positivity)
      _ = ε * (x X ^ ξ fixedExponents * x X ^ (1 / 40 - ξ fixedExponents)) := by ring
      _ = ε * x X ^ (1 / 40 : ℝ) := by rw [hcomb]
  have hQ4' : x X ^ (1 / 40 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (Q1 X : ℝ) ^ (1 / 4 : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ))).1 hQ4
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQ4' hε.le]

lemma addCount_model_right_Q1 {N n : ℕ} (hn : n ≤ N) (a : ℕ → ℂ) (R : ℕ) :
    addCount a (model R) N n =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * classSum a 0 (n - 1) d n := by
  rw [LinnikAssembly.addCount_as_Icc hn]
  have hI : Icc 1 (n - 1) = Ioc 0 (n - 1) := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI]
  have hterm (j : ℕ) :
      a j * model R (n - j) = ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ n - j),
        (modelWeight R d : ℂ) * a j := by
    rw [model, modelR, Complex.ofReal_sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl fun j _ => hterm j]
  rw [sum_comm' (t' := Icc 1 R)
    (s' := fun d => (Ioc 0 (n - 1)).filter (fun j => j ≡ n [MOD d])) (h := by
      intro j d
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hd, hdiv⟩
        have hjn : j ≤ n := (mem_Ioc.mp hj).2.trans (Nat.sub_le _ _)
        exact ⟨⟨hj, (Nat.modEq_iff_dvd' hjn).mpr hdiv⟩, hd⟩
      · rintro ⟨⟨hj, hmod⟩, hd⟩
        exact ⟨hj, hd, hmod.dvd'⟩)]
  exact sum_congr rfl fun d _ => by rw [classSum, mul_sum]

lemma mixed_coeff_Q1 (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
      ‖addCount (f1 X) (g1 X) (Y X) n‖ ≤
        weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X n hX _hn hnY => ?_⟩
  rw [g1, addCount_model_right_Q1 hnY]
  have hclass (d : ℕ) (hd : d ∈ Icc 1 (Q1 X)) :
      ‖classSum (f1 X) 0 (n - 1) d n‖ ≤ C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X) := by
    obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
    have hdX : d ≤ X := hdQ.trans (Q1_le_X (by omega))
    have h₁ := hprime X d n 0 (n - 1) hX hd₁ hdX (Nat.zero_le _) ((Nat.sub_le _ _).trans hnY)
    have h₂ := ps_model_class_of (Q1 X) d n 0 (n - 1) hd₁ hdQ (Nat.zero_le _)
    have hsplit : classSum (f1 X) 0 (n - 1) d n =
        classSum vM 0 (n - 1) d n - classSum (model (Q1 X)) 0 (n - 1) d n := by
      simp only [classSum, f1, g1, sum_sub_distrib]
    rw [hsplit]
    exact (Exc.norm_sub_le_two _ _ _).trans (add_le_add h₁ h₂)
  calc ‖∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) * classSum (f1 X) 0 (n - 1) d n‖
      ≤ ∑ d ∈ Icc 1 (Q1 X), ‖(modelWeight (Q1 X) d : ℂ) * classSum (f1 X) 0 (n - 1) d n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 (Q1 X), |modelWeight (Q1 X) d| *
          (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) := by
        refine sum_le_sum fun d hd => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)
    _ = weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) := by
        rw [← sum_mul]; rfl

lemma abs_signed6_tuples_le {N : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h : ∀ k : ℕ, k ≤ 6 → ∀ t : Fin k → Fin (quarterLen N), |v (N - powSum t)| ≤ B) :
    |signed6 (quarterLen N) (fun k => tuples6 N k v)| ≤ (1 + coeff6) * ((quarterLen N : ℝ) ^ 6 * B) := by
  have htu : ∀ k : ℕ, k ≤ 6 → |tuples6 N k v| ≤ (quarterLen N : ℝ) ^ k * B := by
    intro k hk
    unfold tuples6
    calc |∑ t : Fin k → Fin (quarterLen N), v (N - powSum t)|
        ≤ ∑ t : Fin k → Fin (quarterLen N), |v (N - powSum t)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin k → Fin (quarterLen N), B := sum_le_sum fun t _ => h k hk t
      _ = (quarterLen N : ℝ) ^ k * B := by
          rw [sum_const, nsmul_eq_mul, LinnikAssembly.card_tuples]
  have h6 := htu 6 (by omega)
  have h5 := htu 5 (by omega)
  have hc0 : (0 : ℝ) ≤ coeff6 := by norm_num [coeff6]
  have hl0 : (0 : ℝ) ≤ (quarterLen N : ℝ) := Nat.cast_nonneg _
  unfold signed6
  calc |tuples6 N 6 v - coeff6 * (quarterLen N : ℝ) * tuples6 N 5 v|
      ≤ |tuples6 N 6 v| + |coeff6 * (quarterLen N : ℝ) * tuples6 N 5 v| := abs_sub _ _
    _ = |tuples6 N 6 v| + coeff6 * (quarterLen N : ℝ) * |tuples6 N 5 v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hl0]
    _ ≤ (quarterLen N : ℝ) ^ 6 * B + coeff6 * (quarterLen N : ℝ) * ((quarterLen N : ℝ) ^ 5 * B) := by
        exact add_le_add h6 (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = (1 + coeff6) * ((quarterLen N : ℝ) ^ 6 * B) := by ring

lemma mixed6 (H : DirichletLZerosOnLine) : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |signed6 (quarterLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X))| ≤ ε * scale6 (Y X) := by
  intro ε hε
  obtain ⟨C, hC, hmix⟩ := mixed_coeff_Q1 H
  obtain ⟨X₀, -, hX₀⟩ := ps_log_budget_of ((3 * C + 9) / (2 * (ε / 2))) (3 / 10) 4 (by norm_num)
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 3] with X hX₀' hX3
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 < x X := by linarith
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hbudget := hX₀ X hX₀'
  rw [abs_of_pos (by positivity : (0 : ℝ) < (3 * C + 9) / (2 * (ε / 2)))] at hbudget
  have h39 : (3 * C + 9) * L X ^ 4 ≤ 2 * (ε / 2) * x X ^ (3 / 10 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbudget
    linarith
  have htarget : ∀ n : ℕ, n ≤ Y X →
      |(addCount (f1 X) (g1 X) (Y X) n).re| ≤ ε / 2 * (Y X : ℝ) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 : addCount (f1 X) (g1 X) (Y X) 0 = 0 := by
        unfold addCount; apply sum_eq_zero; intro m hm; simp at hm
      rw [h0, Complex.zero_re, abs_zero]; positivity
    · have h := hmix X n hX3 hn1 hn
      have hW := weightTotal_Q1_le (X := X) (by omega)
      have hW0 : 0 ≤ weightTotal (Q1 X) := sum_nonneg fun _ _ => abs_nonneg _
      have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h710 : x X ^ (1 / 5 : ℝ) * x X ^ (1 / 2 : ℝ) = x X ^ (7 / 10 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have h25 : x X ^ (1 / 5 : ℝ) * x X ^ (1 / 5 : ℝ) ≤ x X ^ (7 / 10 : ℝ) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hbound : weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) ≤
          (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
        have hinner : C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X) ≤
            C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2 := by linarith
        have hinner0 : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X) := by positivity
        calc weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X))
            ≤ (3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) *
                (C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) :=
              mul_le_mul hW hinner hinner0 (by positivity)
          _ = 3 * C * (x X ^ (1 / 5 : ℝ) * x X ^ (1 / 2 : ℝ)) * L X ^ 4 +
                9 * (x X ^ (1 / 5 : ℝ) * x X ^ (1 / 5 : ℝ)) * L X ^ 4 := by rw [hsq]; ring
          _ ≤ 3 * C * x X ^ (7 / 10 : ℝ) * L X ^ 4 + 9 * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
              rw [h710]; gcongr
          _ = (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by ring
      have hfinal : (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 ≤ ε / 2 * (Y X : ℝ) := by
        have hU0 : 0 ≤ x X ^ (7 / 10 : ℝ) := Real.rpow_nonneg hx0.le _
        have := mul_le_mul_of_nonneg_left h39 hU0
        have h10 : x X ^ (7 / 10 : ℝ) * x X ^ (3 / 10 : ℝ) = x X := by
          rw [← Real.rpow_add hx0]; norm_num
        rw [hN]; nlinarith
      exact (Complex.abs_re_le_norm _).trans (h.trans (hbound.trans hfinal))
  have hb := abs_signed6_tuples_le (N := Y X)
    (v := fun n => (addCount (f1 X) (g1 X) (Y X) n).re)
    (B := ε / 2 * (Y X : ℝ)) (fun _ _ t => htarget _ (Nat.sub_le _ _))
  have hpos : 0 ≤ (quarterLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc |signed6 (quarterLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X))|
      ≤ (1 + coeff6) * ((quarterLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * ((quarterLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num [coeff6]) hpos
    _ = ε * scale6 (Y X) := by unfold scale6; ring

lemma model_main6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |signed6 (quarterLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)) -
      scale6 (Y X) * (2 * C₂ * signedMean6 (Y X))| ≤ ε * scale6 (Y X) := by
  intro ε hε
  obtain ⟨-, ⟨C, hC, hpartial⟩, -⟩ := lk_arithmetic_of
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨X₃, -, hX₃⟩ := ps_log_budget_of (27 / (2 * (ε / 2))) (3 / 5) 4 (by norm_num)
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (21 * (2 * |C₂| * C) / (ε / 2)) (1 / 2) 1 (by norm_num)
  filter_upwards [singularTrunc_Q1 ((ε / 2) / 3) (by positivity),
    eventually_ge_atTop (max (max X₃ X₄) 100),
    (quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1] with X hsing hX hl1
  have hX₃' : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX₄' : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 < x X := by linarith
  have hY0 : (0 : ℝ) < (Y X : ℝ) := by rw [hN]; positivity
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hW_sq : weightTotal (Q1 X) ^ 2 ≤ (ε / 2) * (Y X : ℝ) / 3 := by
    have hW := weightTotal_Q1_le (X := X) (by omega)
    have hW0 : 0 ≤ weightTotal (Q1 X) := sum_nonneg fun _ _ => abs_nonneg _
    have hsq := pow_le_pow_left₀ hW0 hW 2
    have hpow25 : (x X ^ (1 / 5 : ℝ)) ^ (2 : ℕ) = x X ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hbudget := hX₃ X hX₃'
    rw [abs_of_pos (by positivity : (0 : ℝ) < 27 / (2 * (ε / 2)))] at hbudget
    have h1 : 27 * L X ^ 4 ≤ 2 * (ε / 2) * x X ^ (3 / 5 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbudget; linarith
    have h25_35 : x X ^ (2 / 5 : ℝ) * x X ^ (3 / 5 : ℝ) = x X := by
      rw [← Real.rpow_add hx0]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le (2 / 5 : ℝ))
    have hsq' : weightTotal (Q1 X) ^ 2 ≤ 9 * x X ^ (2 / 5 : ℝ) * L X ^ 4 := by
      calc weightTotal (Q1 X) ^ 2 ≤ (3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) ^ 2 := hsq
        _ = 9 * ((x X ^ (1 / 5 : ℝ)) ^ 2) * L X ^ 4 := by ring
        _ = 9 * x X ^ (2 / 5 : ℝ) * L X ^ 4 := by rw [hpow25]
    rw [hN]; nlinarith
  have hshift_bd : (7 * Real.sqrt (Y X : ℝ)) * (2 * |C₂| * C * L X) ≤ (ε / 2) * (Y X : ℝ) / 3 := by
    have hbudget := hX₄ X hX₄'
    have hK0 : 0 ≤ 2 * |C₂| * C := by positivity
    rw [pow_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 21 * (2 * |C₂| * C) / (ε / 2))] at hbudget
    have h1 : 21 * (2 * |C₂| * C) * L X ≤ (ε / 2) * x X ^ (1 / 2 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hbudget; linarith
    rw [← Real.sqrt_eq_rpow] at h1
    have hsqY : Real.sqrt (Y X : ℝ) ≤ 2 * Real.sqrt (x X) := PowerSavingGap.sqrt_Y_le X
    have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0.le
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (x X))
    have h2 : (7 * Real.sqrt (Y X : ℝ)) * (2 * |C₂| * C * L X) ≤
        (14 * Real.sqrt (x X)) * (2 * |C₂| * C * L X) := by
      have : 0 ≤ 2 * |C₂| * C * L X := by positivity
      nlinarith
    have h3 : (14 * Real.sqrt (x X)) * (2 * |C₂| * C * L X) ≤ (ε / 2) * (Y X : ℝ) / 3 := by
      rw [hN]; nlinarith
    linarith
  have hpt : ∀ k : ℕ, k ≤ 6 → ∀ t : Fin k → Fin (quarterLen (Y X)),
      |(addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
        2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ (ε / 2) * (Y X : ℝ) := by
    intro k hk t
    have hps_le : (powSum t : ℝ) ≤ 6 * Real.sqrt (Y X : ℝ) := by
      have h1 : (powSum t : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ quarterLen (Y X) := by
        exact_mod_cast LinnikAssembly.powSum_le t
      have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
      have h2 := two_pow_quarterLen_le_sqrt (Y X) (by unfold Y; omega)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (quarterLen (Y X))]
    have hsqrt_le : 7 * Real.sqrt (Y X : ℝ) < (Y X : ℝ) := by
      have hY200 : (200 : ℝ) ≤ (Y X : ℝ) := by unfold Y; exact_mod_cast (show 200 ≤ 2 * X by omega)
      have hsq : (7 * Real.sqrt (Y X : ℝ)) ^ 2 = 49 * (Y X : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hY0.le]; ring
      nlinarith [Real.sqrt_nonneg (Y X : ℝ)]
    have hps_lt : powSum t < Y X := by
      have : (powSum t : ℝ) < (Y X : ℝ) := by linarith [Real.sqrt_nonneg (Y X : ℝ)]
      exact_mod_cast this
    have hn1 : 1 ≤ Y X - powSum t := by omega
    have hnN : Y X - powSum t ≤ Y X := Nat.sub_le _ _
    have hneven : Even (Y X - powSum t) := by
      obtain ⟨a, ha⟩ := LinnikAssembly.powSum_even t
      refine ⟨X - a, ?_⟩
      have hps_lt' : a + a < 2 * X := by
        rw [← ha]; exact hps_lt
      change 2 * X - powSum t = (X - a) + (X - a)
      rw [ha]
      omega
    have hA : |(addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
        (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q1 X) (Y X - powSum t)| ≤
          weightTotal (Q1 X) ^ 2 :=
      GeneralTargets.model_count_approx_sub_one hn1 hnN
    have hT := hsing (Y X - powSum t) (by omega) hnN hneven
    have hS : |series (Y X - powSum t)| ≤ 2 * |C₂| * C * L X := by
      have hn2x : ((Y X - powSum t : ℕ) : ℝ) ≤ 2 * x X := by
        rw [← hN]; exact_mod_cast hnN
      exact LinnikAssembly.series_abs_le (X := X) hC hpartial hn1 hn2x
    have hser : series (Y X - powSum t) = 2 * C₂ * localMass (Y X - powSum t) := by
      have hpos_n : 0 < Y X - powSum t := by omega
      unfold series
      simp only [hpos_n, hneven, and_self, ↓reduceIte]
    have hn_cast : ((Y X - powSum t : ℕ) : ℝ) = (Y X : ℝ) - (powSum t : ℝ) :=
      Nat.cast_sub hps_lt.le
    have hmid : |(((Y X - powSum t : ℕ) : ℝ) - 1) *
        (singularTrunc (Q1 X) (Y X - powSum t) - series (Y X - powSum t))| ≤
          (ε / 2) * (Y X : ℝ) / 3 := by
      rw [abs_mul]
      have hn1R : (1 : ℝ) ≤ ((Y X - powSum t : ℕ) : ℝ) := by exact_mod_cast hn1
      have hnNR : ((Y X - powSum t : ℕ) : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast hnN
      rw [abs_of_nonneg (by linarith)]
      calc (((Y X - powSum t : ℕ) : ℝ) - 1) *
            |singularTrunc (Q1 X) (Y X - powSum t) - series (Y X - powSum t)|
          ≤ (Y X : ℝ) * ((ε / 2) / 3) := mul_le_mul (by linarith) hT (abs_nonneg _) hY0.le
        _ = (ε / 2) * (Y X : ℝ) / 3 := by ring
    have hlast : |(-((powSum t : ℝ) + 1)) * series (Y X - powSum t)| ≤ (ε / 2) * (Y X : ℝ) / 3 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (powSum t : ℝ) + 1 ≤ 7 * Real.sqrt (Y X : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (Y X : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hY0.le]; linarith [show (1 : ℝ) ≤ (Y X : ℝ) by rw [hN]; linarith]
        linarith
      exact (mul_le_mul h1 hS (abs_nonneg _) (by positivity)).trans hshift_bd
    have hsplit : (addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
        2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t) =
        ((addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
            (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q1 X) (Y X - powSum t)) +
          (((Y X - powSum t : ℕ) : ℝ) - 1) *
            (singularTrunc (Q1 X) (Y X - powSum t) - series (Y X - powSum t)) +
          (-((powSum t : ℝ) + 1)) * series (Y X - powSum t) := by
      rw [hser, hn_cast]; ring
    rw [hsplit]
    have htri1 := abs_add_le
      (((addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
          (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q1 X) (Y X - powSum t)) +
        (((Y X - powSum t : ℕ) : ℝ) - 1) *
          (singularTrunc (Q1 X) (Y X - powSum t) - series (Y X - powSum t)))
      ((-((powSum t : ℝ) + 1)) * series (Y X - powSum t))
    have htri2 := abs_add_le
      ((addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
          (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q1 X) (Y X - powSum t))
      ((((Y X - powSum t : ℕ) : ℝ) - 1) *
          (singularTrunc (Q1 X) (Y X - powSum t) - series (Y X - powSum t)))
    linarith [hA.trans hW_sq]
  dsimp only [Function.comp_apply] at hl1
  have hl0 : (quarterLen (Y X) : ℝ) ≠ 0 := by exact_mod_cast (show quarterLen (Y X) ≠ 0 by omega)
  have hmean : scale6 (Y X) * (2 * C₂ * signedMean6 (Y X)) =
      2 * C₂ * (Y X : ℝ) * signed6 (quarterLen (Y X)) (fun k => tuples6 (Y X) k localMass) := by
    simp only [scale6, signedMean6, meanSeries6, signed6]
    field_simp [hl0]
  have hid : signed6 (quarterLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)) -
      scale6 (Y X) * (2 * C₂ * signedMean6 (Y X)) =
      signed6 (quarterLen (Y X)) (fun k => tuples6 (Y X) k
        (fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)) := by
    rw [hmean]
    unfold signed6 pieceCount6 tuples6
    simp only [sum_sub_distrib, ← mul_sum]
    ring
  rw [hid]
  have hb := abs_signed6_tuples_le (N := Y X)
    (v := fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)
    (B := (ε / 2) * (Y X : ℝ)) hpt
  have hpos : 0 ≤ (quarterLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ)) := by positivity
  calc |signed6 (quarterLen (Y X)) (fun k => tuples6 (Y X) k
          (fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n))|
      ≤ (1 + coeff6) * ((quarterLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ))) := hb
    _ ≤ 2 * ((quarterLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num [coeff6]) hpos
    _ = ε * scale6 (Y X) := by unfold scale6; ring

/-! ### Section 6: Pair energy for `Q1 X` and `quarterLen` -/

lemma sum_model_mul_Q1 (X : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ) :
    ∑ m ∈ S, a m * g1 X (v m) =
      ∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) * ∑ m ∈ S.filter (fun m => d ∣ v m), a m := by
  simp only [g1, model, modelR, Complex.ofReal_sum, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp [mul_comm]

lemma rem_class6 {d h m : ℕ} (hd : 0 < d) :
    d ∣ m + h ↔ m ≡ d - Nat.mod h d [MOD d] := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add,
    Nat.cast_sub (show Nat.mod h d ≤ d from (Nat.mod_lt h hd).le), ZMod.natCast_self, zero_sub]
  rw [show ((Nat.mod h d : ℕ) : ZMod d) = (h : ZMod d) from ZMod.natCast_mod h d]
  exact eq_neg_iff_add_eq_zero.symm

lemma subCount_model_right_Q1 (X h : ℕ) :
    subCount (f1 X) (g1 X) (Y X) h =
      ∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) *
        classSum (f1 X) 0 (Y X - h) d (d - Nat.mod h d) := by
  have hconj : ∀ m, (starRingEnd ℂ) (g1 X m) = g1 X m := fun m => by simp [g1, model]
  simp only [subCount, hconj]
  rw [sum_model_mul_Q1]
  refine sum_congr rfl fun d hd => ?_
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  congr 1
  unfold classSum
  have hI : Icc 1 (Y X - h) = Ioc 0 (Y X - h) := by ext m; simp only [mem_Icc, mem_Ioc]; omega
  simp only [hI, rem_class6 hd₀]

lemma subCount_model_left_Q1 (X h : ℕ) :
    subCount (g1 X) (f1 X) (Y X) h =
      ∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) * classSum (f1 X) h (Y X) d h := by
  have hconj : ∀ m, (starRingEnd ℂ) (f1 X m) = f1 X m := fun m => by simp [f1, vM, g1, model]
  simp only [subCount, hconj]
  calc ∑ m ∈ Icc 1 (Y X - h), g1 X m * f1 X (m + h)
      = ∑ m ∈ Ioc h (Y X), f1 X m * g1 X (m - h) := by
        refine sum_bij (fun m _ => m + h) ?_ ?_ ?_ ?_
        · intro m hm; rw [mem_Icc] at hm; rw [mem_Ioc]; omega
        · intro m _ m' _ heq; exact Nat.add_right_cancel heq
        · intro m hm; rw [mem_Ioc] at hm; exact ⟨m - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m _; rw [Nat.add_sub_cancel, mul_comm]
    _ = _ := by
        rw [sum_model_mul_Q1]
        refine sum_congr rfl fun d _ => ?_
        congr 1
        unfold classSum
        refine sum_congr ?_ (fun _ _ => rfl)
        ext m
        simp only [mem_filter]
        exact and_congr_right fun hm => (Nat.modEq_iff_dvd' (mem_Ioc.mp hm).1.le).symm.trans
          Nat.ModEq.comm

lemma centered_to_model_Q1 (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ Y X →
      |(subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
        ((Y X : ℝ) - h) * ModelCount.sing (Q1 X) h| ≤ ε * Y X := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  obtain ⟨X₀, -, hX₀⟩ := ps_log_budget_of ((6 * C + 27) / (2 * ε)) (3 / 10) 4 (by norm_num)
  filter_upwards [eventually_ge_atTop (max X₀ 3)] with X hX
  have hX₀' : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  intro h hh
  have hR := Q1_pos (show 1 ≤ X by omega)
  have hx := PowerSavingShell.one_le_x (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  obtain ⟨hW, htotal⟩ := ps_model_weights_of (Q1 X) hR
  have hcutX : Q1 X ≤ X := Q1_le_X (by omega)
  have hW_le := weightTotal_Q1_le (X := X) (by omega)
  have hW0 : 0 ≤ weightTotal (Q1 X) := sum_nonneg fun _ _ => abs_nonneg _
  have hclass (lo hi d res : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ Y X) (hd : d ∈ Icc 1 (Q1 X)) :
      ‖classSum (f1 X) lo hi d res‖ ≤ C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X) := by
    obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
    have hp := hprime X d res lo hi hX3 hd₁ (hdQ.trans hcutX) hlo hhi
    have hm := ps_model_class_of (Q1 X) d res lo hi hd₁ hdQ hlo
    have hsplit : classSum (f1 X) lo hi d res =
        classSum vM lo hi d res - classSum (g1 X) lo hi d res := by
      simp only [classSum, f1, sum_sub_distrib]
    rw [hsplit]
    exact (Exc.norm_sub_le_two _ _ _).trans (add_le_add hp hm)
  have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have h710 : x X ^ (1 / 5 : ℝ) * x X ^ (1 / 2 : ℝ) = x X ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h25 : x X ^ (1 / 5 : ℝ) * x X ^ (1 / 5 : ℝ) ≤ x X ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hWb_le : weightBound (Q1 X) ≤ 3 * L X ^ 2 := by
    unfold weightBound L
    have hQ1R : (1 : ℝ) ≤ (Q1 X : ℝ) := by exact_mod_cast hR
    have hQle : (Q1 X : ℝ) ≤ 2 * x X := by
      have : (Q1 X : ℝ) ≤ (X : ℝ) := by exact_mod_cast hcutX
      unfold x; linarith
    have hlog := Real.log_le_log (by linarith) hQle
    have hnn : 0 ≤ 1 + Real.log (Q1 X : ℝ) := by linarith [Real.log_nonneg hQ1R]
    nlinarith [pow_le_pow_left₀ hnn (by linarith : 1 + Real.log (Q1 X : ℝ) ≤ 1 + Real.log (2 * x X)) 2]
  have hM2 : ((Q1 X : ℝ) * weightBound (Q1 X)) ^ 2 ≤ 9 * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
    have hW0' : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
    have h1 : (Q1 X : ℝ) * weightBound (Q1 X) ≤ 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2 := by
      have := mul_le_mul (Q1_le X) hWb_le hW0' (by positivity); linarith
    calc ((Q1 X : ℝ) * weightBound (Q1 X)) ^ 2
        ≤ (3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 9 * (x X ^ (1 / 5 : ℝ) * x X ^ (1 / 5 : ℝ)) * L X ^ 4 := by ring
      _ ≤ 9 * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by gcongr
  have hmix : weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) ≤
      (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
    have hinner : C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X) ≤
        C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2 := by linarith
    calc weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X))
        ≤ (3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) *
            (C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 5 : ℝ) * L X ^ 2) :=
          mul_le_mul hW_le hinner (by positivity) (by positivity)
      _ = 3 * C * (x X ^ (1 / 5 : ℝ) * x X ^ (1 / 2 : ℝ)) * L X ^ 4 +
            9 * (x X ^ (1 / 5 : ℝ) * x X ^ (1 / 5 : ℝ)) * L X ^ 4 := by rw [hsq]; ring
      _ ≤ 3 * C * x X ^ (7 / 10 : ℝ) * L X ^ 4 + 9 * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
          rw [h710]; gcongr
      _ = (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by ring
  have hnorm_sum (lo hi : ℕ) (res : ℕ → ℕ)
      (hB : ∀ d ∈ Icc 1 (Q1 X), ‖classSum (f1 X) lo hi d (res d)‖ ≤
        C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) :
      ‖∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) * classSum (f1 X) lo hi d (res d)‖ ≤
        (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
    calc ‖∑ d ∈ Icc 1 (Q1 X), (modelWeight (Q1 X) d : ℂ) * classSum (f1 X) lo hi d (res d)‖
        ≤ ∑ d ∈ Icc 1 (Q1 X), |modelWeight (Q1 X) d| *
            (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB d hd) (abs_nonneg _)
      _ = weightTotal (Q1 X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q1 X)) := by
          rw [← sum_mul]; rfl
      _ ≤ _ := hmix
  have hm₁ : |(subCount (f1 X) (g1 X) (Y X) h).re| ≤ (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [subCount_model_right_Q1]
    exact hnorm_sum 0 (Y X - h) _ (fun d hd => hclass 0 (Y X - h) d _ (Nat.zero_le _) (Nat.sub_le _ _) hd)
  have hm₂ : |(subCount (g1 X) (f1 X) (Y X) h).re| ≤ (3 * C + 9) * x X ^ (7 / 10 : ℝ) * L X ^ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [subCount_model_left_Q1]
    exact hnorm_sum h (Y X) (fun _ => h) (fun d hd => hclass h (Y X) d h hh le_rfl hd)
  have hgg := ModelCount.subCount_model_approx (Q1 X) (Y X) h (weightBound (Q1 X)) hW hh
  rw [one_mul] at hgg
  change |(subCount (g1 X) (g1 X) (Y X) h).re - ((Y X : ℝ) - h) * ModelCount.sing (Q1 X) h| ≤ _ at hgg
  have hcorr : (subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re =
      - (subCount (g1 X) (g1 X) (Y X) h).re - (subCount (f1 X) (g1 X) (Y X) h).re -
        (subCount (g1 X) (f1 X) (Y X) h).re := by
    have hsplit : subCount vM vM (Y X) h =
        subCount (f1 X) (f1 X) (Y X) h + subCount (g1 X) (g1 X) (Y X) h +
          subCount (f1 X) (g1 X) (Y X) h + subCount (g1 X) (f1 X) (Y X) h := by
      simp only [subCount, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [f1, map_sub]; ring
    have hre := congrArg Complex.re hsplit
    simp only [Complex.add_re] at hre
    linarith
  have hbudget := hX₀ X hX₀'
  rw [abs_of_pos (by positivity : (0 : ℝ) < (6 * C + 27) / (2 * ε))] at hbudget
  have hbud1 : (6 * C + 27) * L X ^ 4 ≤ 2 * ε * x X ^ (3 / 10 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbudget; linarith
  have hbud2 : (6 * C + 27) * x X ^ (7 / 10 : ℝ) * L X ^ 4 ≤ ε * (Y X : ℝ) := by
    have h10 : x X ^ (7 / 10 : ℝ) * x X ^ (3 / 10 : ℝ) = x X := by
      rw [← Real.rpow_add hx0]; norm_num
    have := mul_le_mul_of_nonneg_left hbud1 (Real.rpow_nonneg hx0.le (7 / 10 : ℝ))
    rw [hN]; nlinarith
  rw [hcorr]
  have htri (a b c s : ℝ) : |-a - b - c + s| ≤ |a - s| + |b| + |c| := by
    rw [show -a - b - c + s = -((a - s + b) + c) by ring, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact (htri _ _ _ _).trans (by linarith [hgg.trans hM2])

lemma centering_Q1 (H : DirichletLZerosOnLine) : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h ≤ 2 ^ quarterLen (Y X) → Even h →
      |(subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
        ((Y X : ℝ) - h) * series h| ≤ ε * Y X := by
  intro ε hε
  filter_upwards [centered_to_model_Q1 H (half_pos hε),
    singularTrunc_Q1 (ε / 2) (half_pos hε), tendsto_Y6.eventually_ge_atTop 4]
    with X hModel hSeries hY4
  intro h hh hcutoff he
  have h2le : (2 ^ quarterLen (Y X) : ℕ) ≤ Y X := by
    have h1 := quarterLen_pow_sq_le (Y X) (by omega)
    have h2 : 2 ^ quarterLen (Y X) ≤ (2 ^ quarterLen (Y X)) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hhN : h ≤ Y X := hcutoff.trans h2le
  have hhR : (h : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast hhN
  have htrunc := hSeries h hh hhN he
  rw [← GeneralTargets.sing_eq_singularTrunc] at htrunc
  have hc := hModel h hhN
  have hprod : |((Y X : ℝ) - h) * (series h - ModelCount.sing (Q1 X) h)| ≤ (ε / 2) * Y X := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hhR), abs_sub_comm, mul_comm]
    exact mul_le_mul htrunc (sub_le_self _ (Nat.cast_nonneg _)) (by positivity) (by positivity)
  have htri := abs_add_le
    ((subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
      ((Y X : ℝ) - h) * ModelCount.sing (Q1 X) h)
    (((Y X : ℝ) - h) * (series h - ModelCount.sing (Q1 X) h))
  have hid : ((subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
      ((Y X : ℝ) - h) * ModelCount.sing (Q1 X) h) +
      ((Y X : ℝ) - h) * (series h - ModelCount.sing (Q1 X) h) =
      (subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
      ((Y X : ℝ) - h) * series h := by ring
  rw [hid] at htri
  linarith

lemma diagonal_Q1_le (H : DirichletLZerosOnLine) : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ X : ℕ in atTop,
    (subCount (f1 X) (f1 X) (Y X) 0).re ≤ (4 * Real.log 2 + ε) * ((Y X : ℝ) * (quarterLen (Y X) : ℝ)) := by
  intro ε hε hε1
  have htheta := (tendsto_natCast_atTop_atTop.comp tendsto_Y6).eventually
    (Semiprime.eventually_theta_error H (show 0 < ε / 16 by positivity))
  have hlog_sqrt : Tendsto (fun X : ℕ => 2 * Real.log (Y X : ℝ) / Real.sqrt (Y X : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h' := (h.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)).const_mul 2
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards with X
    simp only [Function.comp_apply, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hratio := log_div_quarterLen_tendsto.comp tendsto_Y6
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_hl : Tendsto (fun X : ℕ => (1 : ℝ) / (quarterLen (Y X) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (quarterLen_tendsto.comp tendsto_Y6))
  filter_upwards [centered_to_model_Q1 H zero_lt_one, htheta,
    hlog_sqrt.eventually_lt_const (show (0 : ℝ) < ε / 16 by positivity),
    hratio.eventually_lt_const (show 4 * Real.log 2 < 4 * Real.log 2 + ε / 16 by linarith),
    hinv_hl.eventually_lt_const (show (0 : ℝ) < ε / 16 by positivity),
    tendsto_Y6.eventually_ge_atTop 4,
    (quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1]
    with X hcent hth hls hrat hinv hY4 hl1
  have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hl0 : (0 : ℝ) < (quarterLen (Y X) : ℝ) := by exact_mod_cast hl1
  have hlogY : 0 < Real.log (Y X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y X by omega))
  have hc0 := hcent 0 (Nat.zero_le _)
  rw [ModelCount.sing_zero, Nat.cast_zero, sub_zero, one_mul] at hc0
  have hsel0 : 0 ≤ selbergG (Q1 X) := sum_nonneg fun _ _ => by positivity
  have hv_le : (subCount vM vM (Y X) 0).re ≤
      Real.log (Y X : ℝ) * (Chebyshev.theta (Y X : ℝ) + 2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) := by
    unfold subCount
    rw [Exc.re_sum_vM_conj _ (fun m => m + 0)]
    have hpsi : ∑ m ∈ Icc 1 (Y X), ArithmeticFunction.vonMangoldt m = Chebyshev.psi (Y X : ℝ) := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]; rfl
    calc ∑ m ∈ Icc 1 (Y X - 0), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + 0)
        ≤ ∑ m ∈ Icc 1 (Y X), Real.log (Y X : ℝ) * ArithmeticFunction.vonMangoldt m := by
          simp only [Nat.sub_zero, add_zero]
          refine sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmY⟩ := mem_Icc.mp hm
          exact mul_le_mul_of_nonneg_right
            (ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hm1) (Nat.cast_le.mpr hmY)))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log (Y X : ℝ) * Chebyshev.psi (Y X : ℝ) := by rw [← mul_sum, hpsi]
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith [Chebyshev.psi_sub_theta_le (x := (Y X : ℝ)) (by exact_mod_cast (show 1 ≤ Y X by omega))])
            hlogY.le
  have hth_le : Chebyshev.theta (Y X : ℝ) ≤ (1 + ε / 16) * (Y X : ℝ) := by
    change |Chebyshev.theta (Y X : ℝ) - (Y X : ℝ)| ≤ (ε / 16) * (Y X : ℝ) at hth
    have := (abs_le.1 hth).2
    linarith
  have hsqrt_le : 2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ≤ (ε / 16) * (Y X : ℝ) := by
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 hY0)).1 hls
    have h2 := mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg (Y X : ℝ))
    have hsq := Real.mul_self_sqrt hY0.le
    nlinarith
  have hR_le : (subCount (f1 X) (f1 X) (Y X) 0).re ≤
      (1 + ε / 8) * (Y X : ℝ) * Real.log (Y X : ℝ) + (Y X : ℝ) := by
    have h1 := (abs_le.1 hc0).2
    have h2 : (subCount vM vM (Y X) 0).re ≤ (1 + ε / 8) * (Y X : ℝ) * Real.log (Y X : ℝ) := by
      calc (subCount vM vM (Y X) 0).re
          ≤ Real.log (Y X : ℝ) * ((1 + ε / 16) * (Y X : ℝ) + (ε / 16) * (Y X : ℝ)) :=
            hv_le.trans (mul_le_mul_of_nonneg_left (by linarith) hlogY.le)
        _ = (1 + ε / 8) * (Y X : ℝ) * Real.log (Y X : ℝ) := by ring
    nlinarith [mul_nonneg hY0.le hsel0]
  have hrat' : Real.log (Y X : ℝ) ≤ (4 * Real.log 2 + ε / 16) * (quarterLen (Y X) : ℝ) :=
    (div_lt_iff₀ hl0).1 hrat |>.le
  have hinv' : (1 : ℝ) ≤ (ε / 16) * (quarterLen (Y X) : ℝ) := by
    have := (div_lt_iff₀ hl0).1 hinv
    linarith
  have hlog2_lt : 4 * Real.log 2 < 4 := by
    have := Real.log_two_lt_d9; linarith
  have hfinal_coef : (1 + ε / 8) * (4 * Real.log 2 + ε / 16) + ε / 16 ≤ 4 * Real.log 2 + ε := by
    nlinarith
  calc (subCount (f1 X) (f1 X) (Y X) 0).re
      ≤ (1 + ε / 8) * (Y X : ℝ) * ((4 * Real.log 2 + ε / 16) * (quarterLen (Y X) : ℝ)) +
          (Y X : ℝ) * ((ε / 16) * (quarterLen (Y X) : ℝ)) := by
        have h1 : (1 + ε / 8) * (Y X : ℝ) * Real.log (Y X : ℝ) ≤
            (1 + ε / 8) * (Y X : ℝ) * ((4 * Real.log 2 + ε / 16) * (quarterLen (Y X) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat' (by positivity)
        have h2 : (Y X : ℝ) ≤ (Y X : ℝ) * ((ε / 16) * (quarterLen (Y X) : ℝ)) := by nlinarith
        linarith
    _ = ((1 + ε / 8) * (4 * Real.log 2 + ε / 16) + ε / 16) * ((Y X : ℝ) * (quarterLen (Y X) : ℝ)) := by ring
    _ ≤ (4 * Real.log 2 + ε) * ((Y X : ℝ) * (quarterLen (Y X) : ℝ)) :=
        mul_le_mul_of_nonneg_right hfinal_coef (by positivity)

lemma integral_subCount6 (a : ℕ → ℂ) (N h : ℕ) :
    (∫ α, expSum a N α * (starRingEnd ℂ) (expSum a N α) * e ((h : ℝ) * α) ∂haar) =
      subCount a a N h := by
  let S := Icc 1 N
  have hS : S.filter (fun i => i + h ≤ N) = Icc 1 (N - h) := by
    ext i; simp only [S, mem_filter, mem_Icc]; omega
  have hpt : ∀ α : ℝ, expSum a N α * (starRingEnd ℂ) (expSum a N α) * e ((h : ℝ) * α) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * (starRingEnd ℂ) (a j)) * e ((((i : ℤ) - j + h : ℤ) : ℝ) * α) := by
    intro α
    simp only [S, expSum, map_sum, map_mul]
    rw [sum_mul]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have he : e ((i : ℝ) * α) * e (-((j : ℝ) * α)) * e ((h : ℝ) * α) =
        e ((((i : ℤ) - j + h : ℤ) : ℝ) * α) := by
      rw [← Fourier.e_add, ← Fourier.e_add]; congr 1; push_cast; ring
    rw [Fourier.conj_e, ← he]; ring
  simp_rw [hpt]
  rw [LinnikAssembly.integral_sum_sum_e S S (fun i j => a i * (starRingEnd ℂ) (a j))
    (fun i j => (i : ℤ) - j + h)]
  calc ∑ i ∈ S, ∑ j ∈ S, (if (i : ℤ) - j + h = 0 then a i * (starRingEnd ℂ) (a j) else 0)
      = ∑ i ∈ S, if i + h ≤ N then a i * (starRingEnd ℂ) (a (i + h)) else 0 := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_Icc.mp hi
        by_cases hih : i + h ≤ N
        · simp only [hih, ↓reduceIte]
          rw [sum_eq_single (i + h)]
          · have heq : (i : ℤ) - ((i + h : ℕ) : ℤ) + h = 0 := by omega
            simp only [heq, ↓reduceIte]
          · intro j _ hj
            have hne : (i : ℤ) - j + h ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
          · intro hn; exact (hn (mem_Icc.mpr ⟨by omega, hih⟩)).elim
        · simp only [hih, ↓reduceIte]
          refine sum_eq_zero fun j hj => ?_
          have hj' := mem_Icc.mp hj
          have hne : (i : ℤ) - j + h ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
    _ = subCount a a N h := by rw [← sum_filter, hS, subCount]

lemma pair_identity6 (X : ℕ) :
    let l := quarterLen (Y X)
    (l : ℝ) ^ 2 * pairEnergy6 X =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, (subCount (f1 X) (f1 X) (Y X) (Nat.dist (2 ^ ν) (2 ^ μ))).re := by
  intro l
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcorr : ∀ b c : ℕ,
      (∫ α, F1 X α * (starRingEnd ℂ) (F1 X α) * e (((b : ℝ) - c) * α) ∂haar).re =
        (subCount (f1 X) (f1 X) (Y X) (Nat.dist b c)).re := by
    intro b c
    rcases le_total c b with h | h
    · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.cast_sub h, F1, integral_subCount6]
    · have heq : ∀ α : ℝ, F1 X α * (starRingEnd ℂ) (F1 X α) * e (((b : ℝ) - c) * α) =
          (starRingEnd ℂ) (F1 X α * (starRingEnd ℂ) (F1 X α) * e (((c : ℝ) - b) * α)) := by
        intro α
        rw [map_mul, map_mul, Complex.conj_conj, Fourier.conj_e,
          show -(((c : ℝ) - b) * α) = ((b : ℝ) - c) * α by ring]
        ring
      simp_rw [heq]
      rw [integral_conj, Complex.conj_re, Nat.dist_eq_sub_of_le h, ← Nat.cast_sub h, F1,
        integral_subCount6]
  have hstep1 : (l : ℝ) ^ 2 * pairEnergy6 X = ∫ α, ‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 ∂haar := by
    unfold pairEnergy6
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun α => ?_)
    change (l : ℝ) ^ 2 * (‖F1 X α‖ ^ 2 * ‖zMean l α‖ ^ 2) = ‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2
    unfold zMean
    rw [norm_div, Complex.norm_natCast, div_pow]
    field_simp [hl₀]
  rw [hstep1]
  have hcast : (((∫ α, ‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 ∂haar : ℝ) : ℂ)).re =
      ∫ α, ‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 ∂haar := Complex.ofReal_re _
  rw [← hcast]
  have hofR : ((∫ α, ‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 ∂haar : ℝ) : ℂ) =
      ∫ α, ((‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 : ℝ) : ℂ) ∂haar :=
    (Complex.ofRealCLM.integral_comp_comm
      (LinnikAssembly.integrable_haar_real
        (((continuous_F1 X).norm.pow 2).mul ((LinnikAssembly.continuous_G l).norm.pow 2)))).symm
  rw [hofR]
  have hpt : ∀ α : ℝ, ((‖F1 X α‖ ^ 2 * ‖G l α‖ ^ 2 : ℝ) : ℂ) =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        F1 X α * (starRingEnd ℂ) (F1 X α) * e ((((2 ^ ν : ℕ) : ℝ) - ((2 ^ μ : ℕ) : ℝ)) * α) := by
    intro α
    rw [Complex.ofReal_mul, hnorm_sq, hnorm_sq]
    unfold G
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [Fourier.conj_e]
    have he : e ((2 : ℝ) ^ ν * α) * e (-((2 : ℝ) ^ μ * α)) =
        e ((((2 ^ ν : ℕ) : ℝ) - ((2 ^ μ : ℕ) : ℝ)) * α) := by
      rw [← Fourier.e_add]; congr 1; push_cast; ring
    rw [he]
  simp_rw [hpt]
  have hcont_t : ∀ ν μ : ℕ, Continuous (fun α : ℝ =>
      F1 X α * (starRingEnd ℂ) (F1 X α) * e ((((2 ^ ν : ℕ) : ℝ) - ((2 ^ μ : ℕ) : ℝ)) * α)) :=
    fun ν μ => ((continuous_F1 X).mul (Complex.continuous_conj.comp (continuous_F1 X))).mul
      (LinnikAssembly.continuous_e_mul _)
  rw [integral_finsetSum _ (fun ν _ =>
    LinnikAssembly.integrable_haar (continuous_finsetSum _ fun μ _ => hcont_t ν μ))]
  rw [Complex.re_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [integral_finsetSum _ (fun μ _ => LinnikAssembly.integrable_haar (hcont_t ν μ)), Complex.re_sum]
  exact sum_congr rfl fun μ _ => hcorr (2 ^ ν) (2 ^ μ)

lemma eventually_primePowerError_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ ε * (Y X : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  filter_upwards [(ho.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)).eventually_lt_const
    (show (0 : ℝ) < ε / 4 by positivity), tendsto_Y6.eventually_ge_atTop 2] with X hlt hY2
  have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hlt' : Real.log (Y X : ℝ) ^ (2 : ℝ) / (Y X : ℝ) ^ (1 / 2 : ℝ) < ε / 4 := hlt
  rw [show Real.log (Y X : ℝ) ^ (2 : ℝ) = Real.log (Y X : ℝ) ^ (2 : ℕ) by
    exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 2, ← Real.sqrt_eq_rpow] at hlt'
  have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 hY0)).1 hlt'
  have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt (Y X : ℝ))
  have hsq := Real.mul_self_sqrt hY0.le
  nlinarith

lemma pair_energy6 (H : DirichletLZerosOnLine) : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    pairEnergy6 X ≤ (pairConstant6 + ε) * (Y X : ℝ) := by
  intro ε hε
  have hsum := lk_order_sum_of
  have harith := lk_arithmetic_of
  have Hpb : PairBound selbergC₁ := lk5_selberg_pair_bound_of lk5_mass_lower_of lk5_mass_split_of H
  set K : ℝ := 2 * C₂ * sigma
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) LinnikPairs.C₂_nonneg)
    (tsum_nonneg LinnikPairs.orderTerm_nonneg)
  set δ : ℝ := min (1 / 2) (ε / (8 * (1 + K)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδK : 2 * δ * K ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * (1 + K)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + K))).1 h1
    nlinarith
  set κ : ℝ := selbergCs - 1 + 2 * δ
  have hκ : 0 ≤ κ := by dsimp only [κ]; unfold selbergCs selbergC₁; linarith
  have hsmall_shift : ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ 2 ^ quarterLen (Y X) → (h : ℝ) ≤ δ * (Y X : ℝ) := by
    have htend : Tendsto (fun X : ℕ => Real.sqrt (Y X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)
    filter_upwards [htend.eventually_ge_atTop (1 / δ), tendsto_Y6.eventually_ge_atTop 1] with X hsq hY1
    intro h hh
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast hY1
    have h1 : (h : ℝ) ≤ Real.sqrt (Y X : ℝ) :=
      (Nat.cast_le.mpr hh).trans (by simpa using two_pow_quarterLen_le_sqrt (Y X) hY1)
    have h2 : 1 ≤ δ * Real.sqrt (Y X : ℝ) := (div_le_iff₀ hδ).1 hsq |>.trans_eq (mul_comm _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Y X : ℝ))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hY0.le] at h3
    exact h1.trans h3
  have hpower := eventually_primePowerError_le (ε / 4) (by positivity)
  have hdiag_lim := diagonal_Q1_le H (min (ε / 4) (1 / 4)) (lt_min (by positivity) (by norm_num))
    ((min_le_right _ _).trans (by norm_num))
  filter_upwards [(quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
    tendsto_Y6.eventually_ge_atTop 1, hdiag_lim,
    centering_Q1 H (ε / 4) (by positivity),
    tendsto_Y6.eventually (Linnik5Pairs.weighted_overlap_of_pairBound harith Hpb hδ),
    hsmall_shift, hpower] with X hℓ hY hdiag hcent hweighted hshift hpow
  let l := quarterLen (Y X)
  let S := Icc 1 l
  let R := fun h => (subCount (f1 X) (f1 X) (Y X) h).re
  have hl : 0 < l := hℓ
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hYR : 0 < (Y X : ℝ) := Nat.cast_pos.mpr hY
  have hdiag' : R 0 ≤ (4 * Real.log 2 + ε / 4) * ((Y X : ℝ) * (l : ℝ)) := by
    refine hdiag.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [min_le_left (ε / 4) (1 / 4 : ℝ)]
  let A := κ * (Y X : ℝ) * (2 * C₂)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hκ hYR.le) (mul_nonneg (by norm_num) LinnikPairs.C₂_nonneg)
  have hOff (ν : ℕ) (hν : ν ∈ S) (μ : ℕ) (hμ : μ ∈ S.erase ν) :
      R (Nat.dist (2 ^ ν) (2 ^ μ)) ≤ A * localMass (Nat.dist (2 ^ ν) (2 ^ μ)) + (ε / 2) * (Y X : ℝ) := by
    obtain ⟨hν₁, hν₂⟩ := mem_Icc.mp hν
    obtain ⟨hne, hμS⟩ := mem_erase.mp hμ
    obtain ⟨hμ₁, hμ₂⟩ := mem_Icc.mp hμS
    let h := Nat.dist (2 ^ ν) (2 ^ μ)
    have hh : 0 < h := LinnikPairs.dist_two_pow_pos hne.symm
    have hhl : h ≤ 2 ^ l := LinnikPairs.dist_two_pow_le hν₂ hμ₂
    have he : Even h := LinnikPairs.dist_two_pow_even hν₁ hμ₁
    have hs : (h : ℝ) ≤ δ * (Y X : ℝ) := hshift h hhl
    have hlt : h < Y X := Nat.cast_lt.mp (hs.trans_lt (mul_lt_of_lt_one_left hYR hδ1))
    have hw := hweighted h hh hlt he
    have hc := (abs_le.mp (hcent h hh hhl he)).2
    have hsS := mul_le_mul_of_nonneg_right hs (LinnikPairs.series_nonneg h)
    have hsel : selbergC₁ / 2 = selbergCs := rfl
    rw [hsel] at hw
    have hb : R h ≤ κ * (Y X : ℝ) * series h + (ε / 2) * (Y X : ℝ) := by
      dsimp [R, κ]
      nlinarith only [hw, hc, hsS, hpow]
    unfold series at hb
    simp only [hh, he, and_self, ↓reduceIte] at hb
    change R h ≤ A * localMass h + _
    simpa only [A, mul_assoc] using hb
  have hDiagSum : (∑ _ν ∈ S, R 0) ≤ (l : ℝ) ^ 2 * (4 * Real.log 2 + ε / 4) * (Y X : ℝ) := calc
    _ = (l : ℝ) * R 0 := by simp [S, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (l : ℝ) * ((4 * Real.log 2 + ε / 4) * ((Y X : ℝ) * l)) :=
      mul_le_mul_of_nonneg_left hdiag' hlR.le
    _ = _ := by ring
  have hOffSum : (∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2 ^ ν) (2 ^ μ))) ≤
      (l : ℝ) ^ 2 * (κ * K + ε / 2) * (Y X : ℝ) := by
    let c := (ε / 2) * (Y X : ℝ)
    have hc : 0 ≤ c := mul_nonneg (by positivity) hYR.le
    have hC' : (∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c) ≤ (l : ℝ) ^ 2 * c := calc
      _ ≤ ∑ ν ∈ S, ∑ _μ ∈ S, c :=
        sum_le_sum fun ν _ => sum_le_sum_of_subset_of_nonneg (erase_subset ν S) (fun _ _ _ => hc)
      _ = _ := by simp [S, Nat.card_Icc, nsmul_eq_mul]; ring
    calc _ ≤ ∑ ν ∈ S, ∑ μ ∈ S.erase ν, (A * localMass (Nat.dist (2 ^ ν) (2 ^ μ)) + c) :=
          sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hOff ν hν μ hμ
      _ = A * (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2 ^ ν) (2 ^ μ))) +
          ∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c := by simp only [sum_add_distrib, mul_sum]
      _ ≤ A * ((l : ℝ) ^ 2 * sigma) + (l : ℝ) ^ 2 * c := by
          exact add_le_add (mul_le_mul_of_nonneg_left (lk_order_average_of hsum l hl) hA) hC'
      _ = _ := by unfold A K c; ring
  have hSplit : (l : ℝ) ^ 2 * pairEnergy6 X =
      (∑ _ν ∈ S, R 0) + ∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2 ^ ν) (2 ^ μ)) := by
    have hEq := pair_identity6 X
    change (l : ℝ) ^ 2 * pairEnergy6 X = ∑ ν ∈ S, ∑ μ ∈ S, R (Nat.dist (2 ^ ν) (2 ^ μ)) at hEq
    rw [hEq, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [add_comm, ← sum_erase_add _ _ hν]
    simp
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hlR)).mp
  rw [hSplit]
  calc _ ≤ (l : ℝ) ^ 2 * (4 * Real.log 2 + ε / 4) * Y X + (l : ℝ) ^ 2 * (κ * K + ε / 2) * Y X := by
        exact add_le_add hDiagSum hOffSum
    _ = (l : ℝ) ^ 2 * (((4 * Real.log 2 + ε / 4) + (κ * K + ε / 2)) * (Y X : ℝ)) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ hYR.le) (sq_nonneg _)
        have hconst : pairConstant6 = 4 * Real.log 2 + (selbergCs - 1) * K := by
          unfold pairConstant6 K; ring
        rw [hconst]
        dsimp [κ]
        nlinarith only [hδK]

lemma expansion6 (X : ℕ) (hl : 0 < quarterLen (Y X)) :
    let N := Y X
    let l := quarterLen N
    let T := signed6 l (mangoldtCount6 N)
    T ≤ mangoldtCount6 N 6 ∧
    T = signed6 l (pieceCount6 (g1 X) (g1 X) N) +
        2 * signed6 l (pieceCount6 (f1 X) (g1 X) N) + (l : ℝ) ^ 6 * centered6 X := by
  intro N l T
  have hl' : ((l : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hcent_id : ((l : ℕ) : ℂ) ^ 6 * centeredIntegral6 X =
      (∑ t : Fin 6 → Fin l, addCount (f1 X) (f1 X) N (N - powSum t)) -
      (coeff6 : ℂ) * ((l : ℕ) : ℂ) *
        (∑ t : Fin 5 → Fin l, addCount (f1 X) (f1 X) N (N - powSum t)) := by
    have hpt : ∀ α : ℝ, ((l : ℕ) : ℂ) ^ 6 *
        (F1 X α ^ 2 * zMean l α ^ 2 * quartic (zMean l α) * e (-((N : ℕ) : ℝ) * α)) =
        expSum (f1 X) N α ^ 2 * G l α ^ 6 * e (-((N : ℕ) : ℝ) * α) -
        (coeff6 : ℂ) * ((l : ℕ) : ℂ) *
          (expSum (f1 X) N α ^ 2 * G l α ^ 5 * e (-((N : ℕ) : ℝ) * α)) := by
      intro α; dsimp only [N]; unfold zMean quartic F1; field_simp [hl']
    rw [centeredIntegral6, ← integral_const_mul]
    change ∫ α, ((l : ℕ) : ℂ) ^ 6 *
      (F1 X α ^ 2 * zMean l α ^ 2 * quartic (zMean l α) * e (-((N : ℕ) : ℝ) * α)) ∂haar = _
    simp_rw [hpt]
    have hc6 : Continuous (fun α : ℝ => expSum (f1 X) N α ^ 2 * G l α ^ 6 * e (-((N : ℕ) : ℝ) * α)) :=
      (((LinnikAssembly.continuous_expSum _ _).pow 2).mul ((LinnikAssembly.continuous_G l).pow 6)).mul
        (LinnikAssembly.continuous_e_mul _)
    have hc5 : Continuous (fun α : ℝ => expSum (f1 X) N α ^ 2 * G l α ^ 5 * e (-((N : ℕ) : ℝ) * α)) :=
      (((LinnikAssembly.continuous_expSum _ _).pow 2).mul ((LinnikAssembly.continuous_G l).pow 5)).mul
        (LinnikAssembly.continuous_e_mul _)
    have hc5' : Continuous (fun α : ℝ => (coeff6 : ℂ) * ((l : ℕ) : ℂ) *
        (expSum (f1 X) N α ^ 2 * G l α ^ 5 * e (-((N : ℕ) : ℝ) * α))) :=
      continuous_const.mul hc5
    rw [integral_sub (LinnikAssembly.integrable_haar hc6) (LinnikAssembly.integrable_haar hc5'),
      integral_const_mul, LinnikAssembly.integral_sq_G_pow, LinnikAssembly.integral_sq_G_pow]
  have hf1_im : ∀ m, (f1 X m).im = 0 := fun m => by simp [f1, vM, g1, model]
  have hff_cast : ∀ k : ℕ, ((pieceCount6 (f1 X) (f1 X) N k : ℝ) : ℂ) =
      ∑ t : Fin k → Fin l, addCount (f1 X) (f1 X) N (N - powSum t) := by
    intro k
    unfold pieceCount6 tuples6
    push_cast
    exact sum_congr rfl fun t _ => LinnikAssembly.addCount_real hf1_im hf1_im _ _
  have hcomplex : ((signed6 l (pieceCount6 (f1 X) (f1 X) N) : ℝ) : ℂ) =
      ((l : ℕ) : ℂ) ^ 6 * centeredIntegral6 X := by
    rw [hcent_id]
    unfold signed6
    push_cast
    rw [hff_cast 6, hff_cast 5]
  have hff : signed6 l (pieceCount6 (f1 X) (f1 X) N) = (l : ℝ) ^ 6 * centered6 X := by
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    rw [hre, show ((l : ℕ) : ℂ) ^ 6 = ((((l : ℕ) : ℝ) ^ 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
    rfl
  have hsplit_k : ∀ k : ℕ, mangoldtCount6 N k =
      pieceCount6 (g1 X) (g1 X) N k + 2 * pieceCount6 (f1 X) (g1 X) N k +
        pieceCount6 (f1 X) (f1 X) N k := by
    intro k
    unfold mangoldtCount6 pieceCount6 tuples6
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have hn : N - powSum t ≤ N := Nat.sub_le _ _
    have h1 : goldbachR (N - powSum t) = (addCount vM vM N (N - powSum t)).re := by
      unfold goldbachR; rw [LinnikAssembly.addCount_as_Icc hn, Exc.re_sum_vM_mul]
    have hsp : addCount vM vM N (N - powSum t) =
        addCount (g1 X) (g1 X) N (N - powSum t) + addCount (f1 X) (g1 X) N (N - powSum t) +
        addCount (g1 X) (f1 X) N (N - powSum t) + addCount (f1 X) (f1 X) N (N - powSum t) := by
      simp only [addCount, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => by unfold f1; ring
    rw [LinnikAssembly.addCount_comm hn (g1 X) (f1 X)] at hsp
    rw [h1, hsp]
    simp only [Complex.add_re]; ring
  refine ⟨?_, ?_⟩
  · dsimp [T]; unfold signed6
    have h5 : 0 ≤ mangoldtCount6 N 5 := sum_nonneg fun t _ => LinnikAssembly.goldbachR_nonneg _
    have hc : (0 : ℝ) ≤ coeff6 := by norm_num [coeff6]
    nlinarith [mul_nonneg (mul_nonneg hc (Nat.cast_nonneg l)) h5]
  · dsimp [T]
    rw [← hff]
    unfold signed6
    rw [hsplit_k 6, hsplit_k 5]
    ring

lemma prime_powers6 (N : ℕ) (hN : 1 ≤ N) :
    mangoldtCount6 N 6 - primeCount6 N 6 ≤ (quarterLen N : ℝ) ^ 6 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have key := fun t : Fin 6 → Fin (quarterLen N) =>
    LinnikAssembly.goldbachR_sub_primeWeight (n := N - powSum t) hN (Nat.sub_le _ _)
  unfold mangoldtCount6 primeCount6 tuples6
  rw [← sum_sub_distrib]
  calc ∑ t : Fin 6 → Fin (quarterLen N), (goldbachR (N - powSum t) - primeWeight (N - powSum t))
      ≤ ∑ _t : Fin 6 → Fin (quarterLen N), 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
        sum_le_sum fun t _ => (key t).2
    _ = (quarterLen N : ℝ) ^ 6 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul, LinnikAssembly.card_tuples]

end
end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5
open Goldbach.Linnik6 (γ6 rate6 cell hitCells hitCells_card_le dirichlet_rat il_core_6 kernel_l2
  kernel_sub_expSum_one continuous_kernel_sub continuous_primeSum primeSum_diff_S_l2)

noncomputable section

/-! The dyadic cell and arc estimates use the Fourier lemmas of the accepted
Goldbach task `Task0a91116ada5cb3f110a24b13`. We use the shorter cutoff throughout. -/

def quarterBad (N : ℕ) : Set ℝ := {α ∈ circle | zMean (quarterLen N) α ∉ region γ6}

lemma measurableSet_quarterBad (N : ℕ) : MeasurableSet (quarterBad N) := by
  have h : quarterBad N = circle ∩ (zMean (quarterLen N)) ⁻¹' (region γ6)ᶜ := Set.ext fun _ => Iff.rfl
  rw [h]
  exact measurableSet_Ico.inter
    ((LinnikAssembly.isClosed_region γ6).preimage (LinnikAssembly.continuous_zMean _)).measurableSet.compl

lemma centresQuarter {n k : ℕ} (hk : k < 2 ^ quarterLen n) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ radiusDenominator n ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ cell (quarterLen n) k,
        |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((radiusDenominator n : ℝ) + 1)) := by
  have hR1 : 1 ≤ radiusDenominator n := radiusDenominator_pos n
  have hpow : (0 : ℝ) < (2 : ℝ) ^ quarterLen n := by positivity
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ quarterLen n := by exact_mod_cast hk
  have hξ0 : 0 < ((k : ℝ) + 1 / 2) / 2 ^ quarterLen n := by positivity
  have hξ1 : ((k : ℝ) + 1 / 2) / 2 ^ quarterLen n < 1 := by
    rw [div_lt_one hpow]
    linarith
  obtain ⟨q, a, hq1, hqR, haq, hcop, happ⟩ :=
    dirichlet_rat _ hξ0 hξ1 (radiusDenominator n) hR1
  refine ⟨q, a, hq1, hqR, haq, hcop, fun t ht => ?_⟩
  set R := radiusDenominator n
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hden : 0 < (q : ℝ) * ((R : ℝ) + 1) := by positivity
  have hsc : (q : ℝ) * ((R : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ quarterLen n := by
    have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hR2 : (R : ℝ) ^ 2 ≤ (2 : ℝ) ^ quarterLen n := by
      exact_mod_cast radiusDenominator_sq_le n
    calc (q : ℝ) * ((R : ℝ) + 1) ≤ (R : ℝ) * ((R : ℝ) + 1) := by gcongr
      _ ≤ 2 * (R : ℝ) ^ 2 := by nlinarith [sq_nonneg ((R : ℝ) - 1)]
      _ ≤ 2 * (2 : ℝ) ^ quarterLen n := by linarith
  have hhalf : |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ quarterLen n| ≤
      (1 / 2 : ℝ) / (2 : ℝ) ^ quarterLen n := by
    rw [abs_le]
    unfold cell at ht
    constructor
    · have heq : ((k : ℝ) + 1 / 2) / 2 ^ quarterLen n -
        (1 / 2) / 2 ^ quarterLen n = (k : ℝ) / 2 ^ quarterLen n := by ring
      linarith [ht.1]
    · have heq : ((k : ℝ) + 1 / 2) / 2 ^ quarterLen n +
        (1 / 2) / 2 ^ quarterLen n = ((k : ℝ) + 1) / 2 ^ quarterLen n := by ring
      linarith [ht.2]
  have hhalf' : (1 / 2 : ℝ) / (2 : ℝ) ^ quarterLen n ≤ 1 / ((q : ℝ) * ((R : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hpow hden]
    linarith
  have htriangle := abs_sub_le t (((k : ℝ) + 1 / 2) / 2 ^ quarterLen n) ((a : ℝ) / q)
  have happ' : |((k : ℝ) + 1 / 2) / 2 ^ quarterLen n - (a : ℝ) / q| ≤
      1 / ((q : ℝ) * ((R : ℝ) + 1)) := by simpa only [mul_comm] using happ
  calc |t - (a : ℝ) / q| ≤ _ := htriangle
    _ ≤ 1 / ((q : ℝ) * ((R : ℝ) + 1)) + 1 / ((q : ℝ) * ((R : ℝ) + 1)) := by
      exact add_le_add (hhalf.trans hhalf') happ'
    _ ≤ 3 / ((q : ℝ) * ((R : ℝ) + 1)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hden.le

lemma il_radius_quarter {n q : ℕ} (hn : 2 ^ 12 ≤ n) (hR : 120 ≤ radiusDenominator n)
    (hq1 : 1 ≤ q) (hqR : q ≤ radiusDenominator n) :
    0 < GoldbachGRHArcs.radius n (radiusHeight n) q ∧
    GoldbachGRHArcs.radius n (radiusHeight n) q ≤ 1 / 24 ∧
    1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n (radiusHeight n) q ∧
    4 / ((q : ℝ) * ((radiusDenominator n : ℝ) + 1)) ≤
      GoldbachGRHArcs.radius n (radiusHeight n) q := by
  set R := radiusDenominator n
  set H := radiusHeight n
  have hqn : q ≤ n := hqR.trans (radiusDenominator_le_N n hn)
  have hR₀ : 0 < R := radiusDenominator_pos n
  have hRc : (120 : ℝ) ≤ R := by exact_mod_cast hR
  have hRq : (q : ℝ) ≤ R := by exact_mod_cast hqR
  have hRle : (R : ℝ) ≤ n := by exact_mod_cast radiusDenominator_le_N n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : 0 < (q : ℝ) := by linarith
  have hLoNat := (radiusHeight_equiv n).1
  have hHiNat := (radiusHeight_equiv n).2
  have hLo : (4 : ℝ) * n ≤ (H : ℝ) * ((R : ℝ) + 1) := by exact_mod_cast hLoNat
  have hHi : (H : ℝ) * ((R : ℝ) + 1) ≤ 4 * (n : ℝ) + R := by exact_mod_cast hHiNat
  have hR2 : (R : ℝ) ^ 2 ≤ n := by
    have h₁ : (2 : ℝ) ^ quarterLen n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [pow_cutoff n hn, show 0 ≤ (2 : ℝ) ^ quarterLen n by positivity]
    have h₂ : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/4:ℝ) ≤ 1)
    exact (show (R : ℝ) ^ 2 ≤ (2 : ℝ) ^ quarterLen n by
      exact_mod_cast radiusDenominator_sq_le n).trans (h₁.trans h₂)
  have hHq : (q : ℝ) ≤ H := by
    apply le_of_mul_le_mul_right (a := (R : ℝ) + 1) _ (by positivity)
    calc (q : ℝ) * ((R : ℝ) + 1) ≤ (R : ℝ) * ((R : ℝ) + 1) := by gcongr
      _ ≤ 4 * (n : ℝ) := by nlinarith
      _ ≤ (H : ℝ) * ((R : ℝ) + 1) := hLo
  have hH0 : 0 < (H : ℝ) := hq0.trans_le hHq
  have hRden : 0 < (q : ℝ) * ((R : ℝ) + 1) := by positivity
  have hQden : 0 < (q : ℝ) * (n : ℝ) := by positivity
  have hHr : (H : ℝ) ≤ (n : ℝ) / 24 := by
    have hR₁ : (120 : ℝ) ≤ (R : ℝ) + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hR₁ hH0.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
    linarith
  change 0 < (H : ℝ) / ((q : ℝ) * n) ∧
    (H : ℝ) / ((q : ℝ) * n) ≤ 1 / 24 ∧
    1 ≤ ((n + 1 : ℕ) : ℝ) * ((H : ℝ) / ((q : ℝ) * n)) ∧
    4 / ((q : ℝ) * ((R : ℝ) + 1)) ≤ (H : ℝ) / ((q : ℝ) * n)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hQden (by norm_num)]
    have hm := mul_le_mul_of_nonneg_right hq hn0.le
    linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hHr]
  · rw [← mul_div_assoc, le_div_iff₀ hQden, one_mul, Nat.cast_add, Nat.cast_one]
    have hm := mul_le_mul_of_nonneg_left hHq hn0.le
    nlinarith
  · rw [div_le_div_iff₀ hRden hQden]
    have hm := mul_le_mul_of_nonneg_left hLo hq0.le
    nlinarith

lemma interval_l2_quarter : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (q a : ℕ) (u v : ℝ),
    1 ≤ q → q ≤ radiusDenominator n → a.Coprime q → u ≤ v →
    (∀ t ∈ Set.Icc u v, |t - (a : ℝ) / (q : ℝ)| ≤
      4 / ((q : ℝ) * ((radiusDenominator n : ℝ) + 1))) →
    (∫ t in u..v, ‖GoldbachFourthMoment.primeSum n t -
      muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
      C * (radiusHeight n : ℝ) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hfreq⟩ := SqrtBandGRH.per_denominator_energy_l2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (radiusDenominator_tendsto.eventually_ge_atTop 120)
  refine ⟨C, hC, max N₀ (2 ^ 12), fun n hn q a u v hq1 hqR hcop huv hclose => ?_⟩
  have hn₁ : 2 ^ 12 ≤ n := (le_max_right _ _).trans hn
  have hR := hN₀ n ((le_max_left _ _).trans hn)
  have hne : NeZero q := ⟨by omega⟩
  obtain ⟨hr0, hr24, hrn, hrad_ge⟩ := il_radius_quarter hn₁ hR hq1 hqR
  have hqn := hqR.trans (radiusDenominator_le_N n hn₁)
  have hsum := hfreq n q (radiusHeight n) (by omega) hqn hr0 hr24 hrn
  have hxa := abs_le.mp ((hclose u ⟨le_refl u, huv⟩).trans hrad_ge)
  have hya := abs_le.mp ((hclose v ⟨huv, le_refl v⟩).trans hrad_ge)
  exact il_core_6 _ n q a (radiusHeight n) u v hcop huv hxa.1 hya.2 hsum

set_option maxHeartbeats 400000 in
lemma quarter_cell_bound {X k : ℕ} {Cl2 Cm : ℝ} (hCm : 0 < Cm)
    (hX2 : 2 ≤ X) (hQR : 6 * Q1 X ≤ radiusDenominator (Y X) + 1) (hk_lt : k < 2 ^ quarterLen (Y X))
    (hl2_at : ∀ q a : ℕ, 1 ≤ q → q ≤ radiusDenominator (Y X) → a.Coprime q →
      (∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ quarterLen (Y X)) (((k : ℝ) + 1) / (2 : ℝ) ^ quarterLen (Y X)),
        |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((radiusDenominator (Y X) : ℝ) + 1))) →
      (∫ t in ((k : ℝ) / (2 : ℝ) ^ quarterLen (Y X))..(((k : ℝ) + 1) / (2 : ℝ) ^ quarterLen (Y X)),
          ‖GoldbachFourthMoment.primeSum (Y X) t -
            muOverPhi q * GoldbachGRHKernel.kernel (Y X) (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
        Cl2 * (radiusHeight (Y X) : ℝ) * Real.log (Y X : ℝ) ^ 4)
    (hMod : ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
      (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        Cm * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q))) :
    let N := Y X
    let m := quarterLen N
    let M_err : ℝ := Cm * weightBound (Q1 X) *
      ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator N : ℝ)) * (1 + Real.log (radiusDenominator N : ℝ))) + 1
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
      3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) +
      3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
      3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m) := by
  intro N m M_err
  have hN1 : 1 ≤ N := by dsimp [N, Y]; omega
  have hQ1_1 : 1 ≤ Q1 X := Q1_pos (by omega)
  have hM_err0 : 0 ≤ M_err := by
    have : 0 ≤ Real.log (radiusDenominator N : ℝ) := Real.log_natCast_nonneg _
    have : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
    dsimp only [M_err]; positivity
  obtain ⟨q, a, hq1, hqR, haq, hcop, hclose⟩ := centresQuarter hk_lt
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hxy : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ1_0 : (0 : ℝ) < (Q1 X : ℝ) := by exact_mod_cast hQ1_1
  have hclose4 : ∀ t ∈ cell m k, |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((radiusDenominator N : ℝ) + 1)) := by
    intro t ht
    exact (hclose t ht).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hl2_k := hl2_at q a hq1 hqR hcop hclose4
  have hβ_mod : ∀ t ∈ cell m k, |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q1 X : ℝ)) := by
    intro t ht
    refine (hclose t ht).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (6 : ℝ) * (Q1 X : ℝ) ≤ (radiusDenominator N : ℝ) + 1 := by exact_mod_cast hQR
    nlinarith
  have hMod_pt : ∀ t ∈ cell m k,
      ‖Sg1 X t - (if q ≤ Q1 X then muOverPhi q else 0) *
          expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ))‖ ≤ M_err - 1 := by
    intro t ht
    have ht_eq : (a : ℝ) / (q : ℝ) + (t - (a : ℝ) / (q : ℝ)) = t := by ring
    have hm_b := hMod (Q1 X) q a N (t - (a : ℝ) / (q : ℝ)) (weightBound (Q1 X))
      hQ1_1 hq1 hcop hN1 (ps_model_weights_of (Q1 X) hQ1_1).1 (hβ_mod t ht)
    rw [ht_eq] at hm_b
    change ‖Sg1 X t - (if q ≤ Q1 X then muOverPhi q else 0) *
        expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ))‖ ≤ _ at hm_b
    refine hm_b.trans ?_
    dsimp only [M_err]
    rw [add_sub_cancel_right]
    have hW0 : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqRR : (q : ℝ) ≤ (radiusDenominator N : ℝ) := by exact_mod_cast hqR
    have hQdiv : (Q1 X : ℝ) / (q : ℝ) ≤ (Q1 X : ℝ) := div_le_self (by positivity) hq1R
    have hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (radiusDenominator N : ℝ) := by gcongr
    have hlog0 : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_natCast_nonneg q]
    have hinner_le : (Q1 X : ℝ) / (q : ℝ) + ((Q1 X : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
        (Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator N : ℝ)) * (1 + Real.log (radiusDenominator N : ℝ)) := by gcongr
    exact mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hCm.le hW0)
  have hmu1 : ‖muOverPhi q‖ ≤ 1 := by
    unfold muOverPhi
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    have h1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have h2 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    exact (div_le_one (by linarith)).2 (h1.trans h2)
  have hcont_pS := continuous_primeSum N
  have hcont_diff2 : Continuous (fun t : ℝ => ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) :=
    (hcont_pS.sub (continuous_Sg1 X)).norm.pow 2
  let E1 (t : ℝ) : ℝ := ‖GoldbachFourthMoment.primeSum N t -
    muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ ^ 2
  have hE1_cont : Continuous E1 :=
    (hcont_pS.sub (continuous_const.mul (continuous_kernel_sub N ((a : ℝ) / (q : ℝ))))).norm.pow 2
  have hlen : ((k : ℝ) + 1) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by ring
  by_cases hqQ : q ≤ Q1 X
  · have hpt : ∀ t ∈ cell m k,
        ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ≤ 3 * E1 t + 3 * M_err ^ 2 := by
      intro t ht
      have hdiff_ker : ‖muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ)) -
          Sg1 X t‖ ≤ M_err := by
        have h1 := hMod_pt t ht
        simp only [hqQ, ↓reduceIte] at h1
        have hid : muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ)) - Sg1 X t =
            -(Sg1 X t - muOverPhi q * expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ))) +
            muOverPhi q * (GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ)) -
              expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ))) := by ring
        rw [hid]
        calc ‖_‖ ≤ ‖-(Sg1 X t - muOverPhi q * expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ)))‖ +
                ‖muOverPhi q * (GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ)) -
                  expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ)))‖ := norm_add_le _ _
          _ = ‖Sg1 X t - muOverPhi q * expSum (fun _ => 1) N (t - (a : ℝ) / (q : ℝ))‖ +
                ‖muOverPhi q‖ := by rw [norm_neg, kernel_sub_expSum_one, mul_one]
          _ ≤ (M_err - 1) + 1 := add_le_add h1 hmu1
          _ = M_err := by ring
      have htri : ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ≤
          ‖GoldbachFourthMoment.primeSum N t -
            muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ + M_err := by
        have := norm_sub_le_norm_sub_add_norm_sub (GoldbachFourthMoment.primeSum N t)
          (muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))) (Sg1 X t)
        linarith
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq : ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ≤ 2 * E1 t + 2 * M_err ^ 2 := by
        dsimp only [E1]
        nlinarith [sq_nonneg (‖GoldbachFourthMoment.primeSum N t -
            muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ - M_err)]
      have hE1_0 : 0 ≤ E1 t := sq_nonneg _
      nlinarith [sq_nonneg M_err]
    have hint1 : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), (3 * E1 t + 3 * M_err ^ 2) :=
      intervalIntegral.integral_mono_on hxy (hcont_diff2.intervalIntegrable _ _)
        (((hE1_cont.const_mul 3).add continuous_const).intervalIntegrable _ _)
        (fun t ht => hpt t ht)
    have hsplit_int : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          (3 * E1 t + 3 * M_err ^ 2)) =
        3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E1 t) +
          (1 / (2 : ℝ) ^ m) * (3 * M_err ^ 2) := by
      rw [intervalIntegral.integral_add ((hE1_cont.const_mul 3).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hmid_nn : 0 ≤ 3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) := by positivity
    have hl2_3 : 3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E1 t) ≤
        3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hl2_k (by norm_num)
    linarith
  · let E2 (t : ℝ) : ℝ := ‖muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ ^ 2
    have hE2_cont : Continuous E2 :=
      (continuous_const.mul (continuous_kernel_sub N ((a : ℝ) / (q : ℝ)))).norm.pow 2
    have hpt : ∀ t ∈ cell m k,
        ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ≤ 3 * E1 t + 3 * E2 t + 3 * M_err ^ 2 := by
      intro t ht
      have hSg := hMod_pt t ht
      simp only [hqQ, ↓reduceIte, zero_mul, sub_zero] at hSg
      have hSg' : ‖Sg1 X t‖ ≤ M_err := by linarith
      set a1 := ‖GoldbachFourthMoment.primeSum N t -
        muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖
      set a2 := ‖muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖
      have htri : ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ≤ a1 + a2 + M_err := by
        have hid : GoldbachFourthMoment.primeSum N t - Sg1 X t =
            (GoldbachFourthMoment.primeSum N t -
              muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))) +
            (muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))) + (-Sg1 X t) := by
          ring
        rw [hid]
        calc ‖_‖ ≤ ‖(GoldbachFourthMoment.primeSum N t -
                muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))) +
                muOverPhi q * GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ + ‖-Sg1 X t‖ :=
              norm_add_le _ _
          _ ≤ a1 + a2 + ‖Sg1 X t‖ := by rw [norm_neg]; gcongr; exact norm_add_le _ _
          _ ≤ a1 + a2 + M_err := by linarith
      have h3sq : (a1 + a2 + M_err) ^ 2 ≤ 3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * M_err ^ 2 := by
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - M_err), sq_nonneg (M_err - a1)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h3sq
    have h12_cont : Continuous (fun t => 3 * E1 t + 3 * E2 t) :=
      (hE1_cont.const_mul 3).add (hE2_cont.const_mul 3)
    have h123_cont : Continuous (fun t => 3 * E1 t + 3 * E2 t + 3 * M_err ^ 2) :=
      h12_cont.add continuous_const
    have hint1 : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          (3 * E1 t + 3 * E2 t + 3 * M_err ^ 2) :=
      intervalIntegral.integral_mono_on hxy (hcont_diff2.intervalIntegrable _ _)
        (h123_cont.intervalIntegrable _ _) (fun t ht => hpt t ht)
    have hsplit_int : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          (3 * E1 t + 3 * E2 t + 3 * M_err ^ 2)) =
        3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E1 t) +
        3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t) +
        (1 / (2 : ℝ) ^ m) * (3 * M_err ^ 2) := by
      rw [intervalIntegral.integral_add (h12_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_add
          ((hE1_cont.const_mul 3).intervalIntegrable _ _)
          ((hE2_cont.const_mul 3).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hE2_int : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t) ≤
        (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1) := by
      have hkR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt
      have hsub01 : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t) ≤
          ∫ t in (0 : ℝ)..1, E2 t :=
        intervalIntegral.integral_mono_interval (by positivity) hxy ((div_le_one hpow).2 hkR)
          (Eventually.of_forall fun _ => sq_nonneg _) (hE2_cont.intervalIntegrable _ _)
      have hfull : (∫ t in (0 : ℝ)..1, E2 t) = ‖muOverPhi q‖ ^ 2 * ((N : ℝ) + 1) := by
        have heq : ∀ t : ℝ, E2 t =
            ‖muOverPhi q‖ ^ 2 * ‖GoldbachGRHKernel.kernel N (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
          intro t; unfold E2; rw [norm_mul, mul_pow]
        simp_rw [heq]
        rw [intervalIntegral.integral_const_mul, kernel_l2]
      have hmu_sq : ‖muOverPhi q‖ ^ 2 ≤ 4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ) := by
        have htot := totientLowerBound q hq1
        have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hmu_abs : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
        have hnorm_eq : ‖muOverPhi q‖ ^ 2 ≤ 1 / (q.totient : ℝ) ^ 2 := by
          unfold muOverPhi
          rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_pow]
          have hsq1 : |(ArithmeticFunction.moebius q : ℝ)| ^ 2 ≤ 1 := by
            nlinarith [abs_nonneg (ArithmeticFunction.moebius q : ℝ)]
          exact div_le_div_of_nonneg_right hsq1 (by positivity)
        have hq_sq : (q : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (q.totient : ℝ) ^ 2 := by
          have hpow2 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = (q : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
          have h1 := pow_le_pow_left₀ (by positivity) htot 2
          rw [hpow2] at h1
          nlinarith
        have hQ_le_q : (Q1 X : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show Q1 X ≤ q by omega)
        have hQ32 : (Q1 X : ℝ) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hQ1_0.le hQ_le_q (by norm_num)
        have hdiv : 1 / (q.totient : ℝ) ^ 2 ≤ 4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hQ1_0 _)]
          linarith
        exact hnorm_eq.trans hdiv
      calc (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t)
          ≤ ∫ t in (0 : ℝ)..1, E2 t := hsub01
        _ = ‖muOverPhi q‖ ^ 2 * ((N : ℝ) + 1) := hfull
        _ ≤ (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hmu_sq (by positivity)
    have hl2_3 : 3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E1 t) ≤
        3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hl2_k (by norm_num)
    have hE2_3 : 3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t) ≤
        3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hE2_int (by norm_num)
    linarith

set_option maxHeartbeats 400000 in


theorem outside_mass_quarter : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    mass (quarterBad (Y X)) (F1 X) ≤ ε * (Y X : ℝ) := by
  intro ε hε
  obtain ⟨Ch, hCh, m₀, hhit⟩ := hitCells_card_le
  obtain ⟨Cl2, hCl2, Nl2, hl2⟩ := interval_l2_quarter
  obtain ⟨Cm, hCm, hMod⟩ := modelMajorArcBoundSharp
  let a : ℝ := (1 - rate6) / 4
  let b : ℝ := 1 - a - 7 / 8
  have hb : 0 < b := by norm_num [b, a, rate6]
  have hlog_l2 : ∀ᶠ X : ℕ in atTop,
      (2 : ℝ) * (3 * (Ch * (Y X : ℝ) ^ a *
          (Cl2 * (radiusHeight (Y X) : ℝ) * Real.log (Y X : ℝ) ^ 4))) ≤
        (ε / 4) * (Y X : ℝ) := by
    have hconv := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hb).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Y6))
    have hC : 0 < (ε / 4) / (180 * Ch * Cl2) := by positivity
    filter_upwards [hconv.eventually_lt_const hC, tendsto_Y6.eventually_ge_atTop (2 ^ 12)] with X hlt hX
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hlog : Real.log (Y X : ℝ) ^ (4 : ℝ) / (Y X : ℝ) ^ b <
        (ε / 4) / (180 * Ch * Cl2) := hlt
    rw [show Real.log (Y X : ℝ) ^ (4 : ℝ) = Real.log (Y X : ℝ) ^ (4 : ℕ) by
      exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 4] at hlog
    have hlog2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hY0 _)).mp hlog
    calc (2 : ℝ) * (3 * (Ch * (Y X : ℝ) ^ a *
          (Cl2 * (radiusHeight (Y X) : ℝ) * Real.log (Y X : ℝ) ^ 4)))
        ≤ 2 * (3 * (Ch * (Y X : ℝ) ^ a *
          (Cl2 * (30 * (Y X : ℝ) ^ (7 / 8 : ℝ)) *
            (((ε / 4) / (180 * Ch * Cl2)) * (Y X : ℝ) ^ b)))) := by
          gcongr
          exact radiusHeight_upper (Y X) hX
      _ = (ε / 4) * ((Y X : ℝ) ^ a * (Y X : ℝ) ^ (7 / 8 : ℝ) * (Y X : ℝ) ^ b) := by
        field_simp [hCh.ne', hCl2.ne']
        ring
      _ = (ε / 4) * (Y X : ℝ) := by
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0,
          show a + 7 / 8 + b = 1 by unfold b; ring, Real.rpow_one]
  have hmdl_big : ∀ᶠ X : ℕ in atTop,
      6 * Ch * (Y X : ℝ) ^ ((1 - rate6) / 4) * (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((Y X : ℝ) + 1) ≤
        (ε / 4) * (Y X : ℝ) := by
    have hexp : (0 : ℝ) < 3 / 20 - (1 - rate6) / 4 := by norm_num [rate6]
    have htend : Tendsto (fun X : ℕ => (x X) ^ (3 / 20 - (1 - rate6) / 4)) atTop atTop :=
      (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop (96 * Ch * (2 : ℝ) ^ ((1 - rate6) / 4) * (2 : ℝ) ^ (3 / 2 : ℝ) / (ε / 4)),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
      eventually_ge_atTop 2] with X hbig hQ2 hX2
    have hx0 : (0 : ℝ) < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
    have hYeq : (Y X : ℝ) = 2 * x X := by unfold Y x; push_cast; ring
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by rw [hYeq]; positivity
    have hQlo : x X ^ (1 / 10 : ℝ) / 2 ≤ (Q1 X : ℝ) := by
      have h1 := Q1_gt_sub_one X
      have h2 : (2 : ℝ) ≤ x X ^ (1 / 10 : ℝ) := hQ2
      linarith
    have hQpos : (0 : ℝ) < (Q1 X : ℝ) := lt_of_lt_of_le (by positivity) hQlo
    have hQpow : x X ^ (3 / 20 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (Q1 X : ℝ) ^ (3 / 2 : ℝ) := by
      calc x X ^ (3 / 20 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)
          = (x X ^ (1 / 10 : ℝ) / 2) ^ (3 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le]
            norm_num
        _ ≤ (Q1 X : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hQlo (by norm_num)
    have hinv : 4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (2 : ℝ) ^ (3 / 2 : ℝ) / x X ^ (3 / 20 : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hQpos _) (Real.rpow_pos_of_pos hx0 _)]
      have h1 := mul_le_mul_of_nonneg_left hQpow (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (3 / 2 : ℝ))
      have h2 : 4 * (2 : ℝ) ^ (3 / 2 : ℝ) * (x X ^ (3 / 20 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) =
          4 * x X ^ (3 / 20 : ℝ) := by
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [this]
      linarith
    have hY1 : (Y X : ℝ) + 1 ≤ 2 * (Y X : ℝ) := by
      have : (1 : ℝ) ≤ (Y X : ℝ) := by rw [hYeq]; unfold x; exact_mod_cast (show 1 ≤ 2 * X by omega)
      linarith
    have hYpow : (Y X : ℝ) ^ ((1 - rate6) / 4) = (2 : ℝ) ^ ((1 - rate6) / 4) * x X ^ ((1 - rate6) / 4) := by
      rw [hYeq, Real.mul_rpow (by norm_num) hx0.le]
    have hratio : x X ^ ((1 - rate6) / 4) / x X ^ (3 / 20 : ℝ) =
        1 / x X ^ (3 / 20 - (1 - rate6) / 4) := by
      rw [one_div, ← Real.rpow_neg hx0.le, ← Real.rpow_sub hx0]
      congr 1; ring
    have hcoef_le : 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 4) * (2 : ℝ) ^ (3 / 2 : ℝ) /
        x X ^ (3 / 20 - (1 - rate6) / 4) ≤ ε / 4 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
      have hbig' := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 4)).1 hbig
      linarith [show 0 ≤ 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 4) * (2 : ℝ) ^ (3 / 2 : ℝ) by positivity]
    calc 6 * Ch * (Y X : ℝ) ^ ((1 - rate6) / 4) * (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((Y X : ℝ) + 1)
        ≤ 6 * Ch * ((2 : ℝ) ^ ((1 - rate6) / 4) * x X ^ ((1 - rate6) / 4)) *
            (4 * (2 : ℝ) ^ (3 / 2 : ℝ) / x X ^ (3 / 20 : ℝ)) * (2 * (Y X : ℝ)) := by
          rw [hYpow]
          gcongr
      _ = 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 4) * (2 : ℝ) ^ (3 / 2 : ℝ) *
            (x X ^ ((1 - rate6) / 4) / x X ^ (3 / 20 : ℝ)) * (Y X : ℝ) := by ring
      _ = (48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 4) * (2 : ℝ) ^ (3 / 2 : ℝ) /
            x X ^ (3 / 20 - (1 - rate6) / 4)) * (Y X : ℝ) := by rw [hratio]; ring
      _ ≤ (ε / 4) * (Y X : ℝ) := mul_le_mul_of_nonneg_right hcoef_le hY0.le
  have hmod_err : ∀ᶠ X : ℕ in atTop,
      6 * (Cm * weightBound (Q1 X) *
          ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ))) + 1) ^ 2 ≤
        (ε / 4) * (Y X : ℝ) := by
    have ho := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    have htend := ho.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)
    have hK : (0 : ℝ) < Real.sqrt ((ε / 4) / 6) / (60 * Cm + 1) := by positivity
    filter_upwards [htend.eventually_lt_const hK, tendsto_Y6.eventually_ge_atTop (2 ^ 12),
      eventually_ge_atTop 2] with X hlt hY16 hX2
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hY1 : (1 : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast (show 1 ≤ Y X by omega)
    have hlogY1 : 1 ≤ Real.log (Y X : ℝ) := by
      have : (Real.exp 1 : ℝ) ≤ (Y X : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (16 : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast (show 16 ≤ Y X by omega)
        linarith
      exact (Real.le_log_iff_exp_le hY0).2 this
    have hradiusDenominator : (radiusDenominator (Y X) : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) :=
      (radiusDenominator_upper (Y X) hY16).trans
        (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have hQ_le_R : (Q1 X : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := by
      have hx_le : x X ≤ (Y X : ℝ) := by unfold Y x; push_cast; linarith
      calc (Q1 X : ℝ) ≤ x X ^ (1 / 5 : ℝ) := Q1_le X
        _ ≤ (Y X : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hx_le (by norm_num)
        _ ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hW_le : weightBound (Q1 X) ≤ 12 * Real.log (Y X : ℝ) ^ 2 := by
      unfold weightBound
      have hQ1 : (1 : ℝ) ≤ (Q1 X : ℝ) := by exact_mod_cast Q1_pos (by omega)
      have hQ_Y : (Q1 X : ℝ) ≤ (Y X : ℝ) := by
        have : Q1 X ≤ X := Q1_le_X (by omega)
        unfold Y; exact_mod_cast (show Q1 X ≤ 2 * X by omega)
      have hlogQ : Real.log (Q1 X : ℝ) ≤ Real.log (Y X : ℝ) := Real.log_le_log (by linarith) hQ_Y
      have h1 : 1 + Real.log (Q1 X : ℝ) ≤ 2 * Real.log (Y X : ℝ) := by linarith
      have h2 : 0 ≤ 1 + Real.log (Q1 X : ℝ) := by linarith [Real.log_nonneg hQ1]
      nlinarith [pow_le_pow_left₀ h2 h1 2]
    have hlogR : 1 + Real.log (radiusDenominator (Y X) : ℝ) ≤ 2 * Real.log (Y X : ℝ) := by
      have hR1 : (1 : ℝ) ≤ (radiusDenominator (Y X) : ℝ) := by exact_mod_cast radiusDenominator_pos (Y X)
      have hRY : (radiusDenominator (Y X) : ℝ) ≤ (Y X : ℝ) := by
        exact_mod_cast radiusDenominator_le_N (Y X) hY16
      linarith [Real.log_le_log (by linarith) hRY]
    have hY4 : (1 : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have hinner : Cm * weightBound (Q1 X) *
        ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ))) + 1 ≤
        (60 * Cm + 1) * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) ^ 3 := by
      have h1 : (Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ)) ≤
          5 * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) := by
        have hsum : (Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ) ≤ 2 * (Y X : ℝ) ^ (1 / 4 : ℝ) := by linarith
        have hmul : ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ)) ≤
            (2 * (Y X : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.log (Y X : ℝ)) :=
          mul_le_mul hsum hlogR (by positivity) (by positivity)
        have hql : (Q1 X : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) := by
          nlinarith [hQ_le_R, hlogY1, hY4]
        linarith
      have hprod : Cm * weightBound (Q1 X) *
          ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ))) ≤
          Cm * (12 * Real.log (Y X : ℝ) ^ 2) * (5 * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ)) := by
        have hnn1 : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
        have hnn2 : 0 ≤ (Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ)) := by
          have : 0 ≤ Real.log (radiusDenominator (Y X) : ℝ) := Real.log_natCast_nonneg _
          positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hW_le hCm.le) h1 hnn2 (by positivity)
      have hone : (1 : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) ^ 3 := by
        have h3 : (1 : ℝ) ≤ Real.log (Y X : ℝ) ^ 3 := one_le_pow₀ hlogY1
        nlinarith
      linarith
    have hlt' : Real.log (Y X : ℝ) ^ 3 ≤
        (Real.sqrt ((ε / 4) / 6) / (60 * Cm + 1)) * (Y X : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : 0 < (Y X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hY0 _
      have h2 : Real.log (Y X : ℝ) ^ (3 : ℝ) / (Y X : ℝ) ^ (1 / 4 : ℝ) <
          Real.sqrt ((ε / 4) / 6) / (60 * Cm + 1) := hlt
      rw [show Real.log (Y X : ℝ) ^ (3 : ℝ) = Real.log (Y X : ℝ) ^ (3 : ℕ) by
        exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 3] at h2
      exact (div_lt_iff₀ hpos).1 h2 |>.le
    have hcomb : (60 * Cm + 1) * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) ^ 3 ≤
        Real.sqrt ((ε / 4) / 6) * (Y X : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow : (Y X : ℝ) ^ (1 / 4 : ℝ) * (Y X : ℝ) ^ (1 / 4 : ℝ) = (Y X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hY0]; norm_num
      calc (60 * Cm + 1) * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) ^ 3
          ≤ (60 * Cm + 1) * (Y X : ℝ) ^ (1 / 4 : ℝ) *
              ((Real.sqrt ((ε / 4) / 6) / (60 * Cm + 1)) * (Y X : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = Real.sqrt ((ε / 4) / 6) * ((Y X : ℝ) ^ (1 / 4 : ℝ) * (Y X : ℝ) ^ (1 / 4 : ℝ)) := by
            have hne : (60 * Cm + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne]
        _ = Real.sqrt ((ε / 4) / 6) * (Y X : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]
    have hnn_lhs : 0 ≤ Cm * weightBound (Q1 X) *
        ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator (Y X) : ℝ)) * (1 + Real.log (radiusDenominator (Y X) : ℝ))) + 1 := by
      have : 0 ≤ Real.log (radiusDenominator (Y X) : ℝ) := Real.log_natCast_nonneg _
      have : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
      positivity
    have hsq := pow_le_pow_left₀ hnn_lhs (hinner.trans hcomb) 2
    have hpow2 : ((Y X : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (Y X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    rw [mul_pow, Real.sq_sqrt (by positivity), hpow2] at hsq
    linarith
  have hpp_err : ∀ᶠ X : ℕ in atTop,
      2 * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2) ≤ (ε / 4) * (Y X : ℝ) := by
    have ho := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    have htend := ho.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)
    filter_upwards [htend.eventually_lt_const (show (0 : ℝ) < (ε / 4) / 4 by positivity),
      tendsto_Y6.eventually_ge_atTop 2] with X hlt hY2
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hlt' : Real.log (Y X : ℝ) ^ (2 : ℝ) / (Y X : ℝ) ^ (1 / 2 : ℝ) < (ε / 4) / 4 := hlt
    rw [show Real.log (Y X : ℝ) ^ (2 : ℝ) = Real.log (Y X : ℝ) ^ (2 : ℕ) by
      exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 2, ← Real.sqrt_eq_rpow] at hlt'
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 hY0)).1 hlt'
    have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt (Y X : ℝ))
    have hsq : Real.sqrt (Y X : ℝ) * Real.sqrt (Y X : ℝ) = (Y X : ℝ) := Real.mul_self_sqrt hY0.le
    nlinarith

  have h6Q_le_R : ∀ᶠ X : ℕ in atTop, 6 * Q1 X ≤ radiusDenominator (Y X) + 1 := by
    have htend : Tendsto (fun X : ℕ => x X ^ (1 / 40 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop 36, eventually_ge_atTop 1] with X h36 hX
    have hx0 : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
    have hXY : x X ≤ (Y X : ℝ) := by unfold Y x; push_cast; linarith
    have hpow := Real.rpow_le_rpow hx0.le hXY (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    have hQ := Q1_le_tight X
    have hmul := mul_le_mul_of_nonneg_right h36 (show 0 ≤ x X ^ (1 / 10 : ℝ) by positivity)
    rw [← Real.rpow_add hx0, show (1 / 40 + 1 / 10 : ℝ) = 1 / 8 by norm_num] at hmul
    have hR := radiusDenominator_lower (Y X)
    have hQR : 6 * (Q1 X : ℝ) ≤ (radiusDenominator (Y X) : ℝ) + 1 := by linarith
    exact_mod_cast hQR

  filter_upwards [hlog_l2, hmdl_big, hmod_err, hpp_err, h6Q_le_R,
    (quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop m₀,
    tendsto_Y6.eventually_ge_atTop (max Nl2 (2^12)), eventually_ge_atTop 2]
    with X hL2 hMB hME hPP hQR hm_ge hY_ge hX2
  set N := Y X
  set m := quarterLen N
  have hNl2 : Nl2 ≤ N := le_trans (le_max_left _ _) hY_ge
  have hN16 : 2 ^ 12 ≤ N := le_trans (le_max_right _ _) hY_ge
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hY0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hQ1_1 : 1 ≤ Q1 X := Q1_pos (by omega)
  have hcard : ((hitCells m).card : ℝ) ≤ Ch * (N : ℝ) ^ ((1 - rate6) / 4) := by
    have h1 := hhit m hm_ge
    have h2 : (2 : ℝ) ^ ((1 - rate6) * (m : ℝ)) ≤ (N : ℝ) ^ ((1 - rate6) / 4) := by
      have h2le : (2 : ℝ) ^ (m : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_natCast]
        nlinarith [pow_cutoff N hN16, show 0 ≤ (2 : ℝ) ^ quarterLen N by positivity]
      calc (2 : ℝ) ^ ((1 - rate6) * (m : ℝ))
          = ((2 : ℝ) ^ (m : ℝ)) ^ (1 - rate6) := by
            rw [← Real.rpow_mul two_pos.le, mul_comm]
        _ ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 - rate6) :=
            Real.rpow_le_rpow (by positivity) h2le (by norm_num [rate6])
        _ = (N : ℝ) ^ ((1 - rate6) / 4) := by
            rw [← Real.rpow_mul hY0.le]; congr 1; ring
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCh.le)
  -- Split F1 = (S - primeSum) + (primeSum - Sg1)
  have hF1_split : ∀ t : ℝ, ‖F1 X t‖ ^ 2 ≤
      2 * ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 +
        2 * ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 := by
    intro t
    have hF_eq : F1 X t = S X t - Sg1 X t := by
      unfold F1 S Sg1 f1 expSum
      simp_rw [sub_mul]
      rw [sum_sub_distrib]
    have hsub : F1 X t = (S X t - GoldbachFourthMoment.primeSum N t) +
        (GoldbachFourthMoment.primeSum N t - Sg1 X t) := by
      rw [hF_eq]; ring
    rw [hsub]
    have htri := norm_add_le (S X t - GoldbachFourthMoment.primeSum N t)
      (GoldbachFourthMoment.primeSum N t - Sg1 X t)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖S X t - GoldbachFourthMoment.primeSum N t‖ -
      ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖)]
  have hcont_pS : Continuous (fun t : ℝ => GoldbachFourthMoment.primeSum N t) := continuous_primeSum N
  have hcont_diff1 : Continuous (fun t : ℝ => ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2) :=
    ((continuous_S6 X).sub hcont_pS).norm.pow 2
  have hcont_diff2 : Continuous (fun t : ℝ => ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) :=
    (hcont_pS.sub (continuous_Sg1 X)).norm.pow 2
  have hpart1 : (∫ t in quarterBad N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    calc (∫ t in quarterBad N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar)
        ≤ ∫ t, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar :=
          setIntegral_le_integral (LinnikAssembly.integrable_haar_real hcont_diff1)
            (Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∫ t in (0 : ℝ)..1, ‖expSum vM N t - GoldbachFourthMoment.primeSum N t‖ ^ 2 := by
          rw [haar, circle, integral_Ico_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          rfl
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := primeSum_diff_S_l2 N hN2
  -- Cover quarterBad N by cells k in hitCells m
  have hcover : quarterBad N ⊆ ⋃ k ∈ hitCells m, cell m k := by
    intro α hα
    have hαc : α ∈ circle := hα.1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let k : ℕ := ⌊α * (2 : ℝ) ^ m⌋₊
    have hk_lt : k < 2 ^ m := by
      have h1 : α * (2 : ℝ) ^ m < (2 : ℝ) ^ m := by
        have := mul_lt_mul_of_pos_right hαc.2 hpow
        simpa using this
      have h2 : (k : ℝ) ≤ α * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg hαc.1 hpow.le)
      exact_mod_cast h2.trans_lt h1
    have hα_cell : α ∈ cell m k := by
      unfold cell
      rw [Set.mem_Icc]
      constructor
      · rw [div_le_iff₀ hpow]
        exact Nat.floor_le (mul_nonneg hαc.1 hpow.le)
      · rw [le_div_iff₀ hpow]
        exact (Nat.lt_floor_add_one (α * (2 : ℝ) ^ m)).le
    have hk_hit : k ∈ hitCells m :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨α, hα_cell, hα.2⟩⟩
    exact Set.mem_biUnion hk_hit hα_cell
  have hbiUnion_le : ∀ s : Finset ℕ,
      (∫ t in (⋃ k ∈ s, cell m k), ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
        ∑ k ∈ s, ∫ t in cell m k, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        set A := cell m a
        set B := ⋃ k ∈ s, cell m k
        have hA : MeasurableSet A := measurableSet_Icc
        have hB : MeasurableSet B := MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Icc)
        have hsplit : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
        rw [hsplit, setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
          (LinnikAssembly.integrable_haar_real hcont_diff2).integrableOn
          (LinnikAssembly.integrable_haar_real hcont_diff2).integrableOn]
        have hdiff_le : (∫ t in B \ A, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
            ∫ t in B, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar :=
          setIntegral_mono_set (LinnikAssembly.integrable_haar_real hcont_diff2).integrableOn
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall Set.sdiff_subset)
        linarith
  have hpart2_cover : (∫ t in quarterBad N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
      ∑ k ∈ hitCells m,
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 := by
    calc (∫ t in quarterBad N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar)
        ≤ ∫ t in (⋃ k ∈ hitCells m, cell m k),
            ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar :=
          setIntegral_mono_set (LinnikAssembly.integrable_haar_real hcont_diff2).integrableOn
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hcover)
      _ ≤ ∑ k ∈ hitCells m, ∫ t in cell m k,
            ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar := hbiUnion_le (hitCells m)
      _ ≤ ∑ k ∈ hitCells m,
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
              ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hk_le : ((k : ℝ) / (2 : ℝ) ^ m) ≤ (((k : ℝ) + 1) / (2 : ℝ) ^ m) :=
            div_le_div_of_nonneg_right (by linarith) hpow.le
          have hmeas_c : MeasurableSet (cell m k) := measurableSet_Icc
          rw [haar, Measure.restrict_restrict hmeas_c, intervalIntegral.integral_of_le hk_le,
            ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set hcont_diff2.integrableOn_Icc
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall Set.inter_subset_left)
  set M_err : ℝ := Cm * weightBound (Q1 X) *
      ((Q1 X : ℝ) + ((Q1 X : ℝ) + (radiusDenominator N : ℝ)) * (1 + Real.log (radiusDenominator N : ℝ))) + 1
  have hcell_bound : ∀ k ∈ hitCells m,
      (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
        3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) +
        3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
        3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m) := by
    intro k hk
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hxy : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by linarith) hpow.le
    exact quarter_cell_bound hCm hX2 hQR hk_lt
      (fun q a hq1 hqR hcop hcl => hl2 N hNl2 q a _ _ hq1 hqR hcop hxy hcl) hMod
  -- Sum over k ∈ hitCells m
  have hcard_le_2m : ((hitCells m).card : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : (hitCells m).card ≤ (Finset.range (2 ^ m)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  have hpart2 : (∫ t in quarterBad N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
      ((hitCells m).card : ℝ) * (3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4)) +
      ((hitCells m).card : ℝ) * (3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1))) +
      3 * M_err ^ 2 := by
    have hsum := sum_le_sum hcell_bound
    rw [sum_const, nsmul_eq_mul] at hsum
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlast : ((hitCells m).card : ℝ) * (3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m)) ≤ 3 * M_err ^ 2 := by
      have h1 : ((hitCells m).card : ℝ) * (1 / (2 : ℝ) ^ m) ≤ 1 := by
        rw [mul_one_div, div_le_one hpow]
        exact hcard_le_2m
      nlinarith [sq_nonneg M_err]
    have hsplit : ((hitCells m).card : ℝ) *
        (3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) +
          3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
          3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m)) =
        ((hitCells m).card : ℝ) * (3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4)) +
        ((hitCells m).card : ℝ) * (3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1))) +
        ((hitCells m).card : ℝ) * (3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m)) := by ring
    linarith [hpart2_cover.trans hsum]
  -- Combine all four pieces
  have hmass_split : mass (quarterBad N) (F1 X) ≤
      2 * (∫ t in quarterBad N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) +
      2 * (∫ t in quarterBad N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) := by
    unfold mass
    have hintF1 : IntegrableOn (fun t => ‖F1 X t‖ ^ 2) (quarterBad N) haar :=
      (LinnikAssembly.integrable_haar_real ((continuous_F1 X).norm.pow 2)).integrableOn
    have hint1 : IntegrableOn (fun t => 2 * ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2) (quarterBad N) haar :=
      ((LinnikAssembly.integrable_haar_real hcont_diff1).const_mul 2).integrableOn
    have hint2 : IntegrableOn (fun t => 2 * ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) (quarterBad N) haar :=
      ((LinnikAssembly.integrable_haar_real hcont_diff2).const_mul 2).integrableOn
    have hint12 : IntegrableOn (fun t =>
        2 * ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 +
        2 * ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) (quarterBad N) haar := hint1.add hint2
    have h1 := integral_mono hintF1 hint12 hF1_split
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at h1
    exact h1
  have hT1 : 2 * (∫ t in quarterBad N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) ≤ (ε / 4) * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hpart1 (by norm_num)).trans hPP
  have hT2 : 2 * (((hitCells m).card : ℝ) * (3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4))) ≤
      (ε / 4) * (N : ℝ) := by
    have hnn : 0 ≤ 3 * (Cl2 * (radiusHeight N : ℝ) * Real.log (N : ℝ) ^ 4) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcard hnn
    linarith
  have hT3 : 2 * (((hitCells m).card : ℝ) * (3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)))) ≤
      (ε / 4) * (N : ℝ) := by
    have hnn : 0 ≤ 3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcard hnn
    linarith
  have hT4 : 2 * (3 * M_err ^ 2) ≤ (ε / 4) * (N : ℝ) := by
    dsimp only [M_err]
    linarith
  linarith


lemma centered_cost6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered6 X| ≤ height6 * pairEnergy6 X + ε * (Y X : ℝ) := by
  intro ε hε
  filter_upwards [outside_mass_quarter (ε / (1 + coeff6)) (by norm_num [coeff6]; positivity)] with X hmass
  have hmeas := measurableSet_quarterBad (Y X)
  have hcF := continuous_F1 X
  have hcz := LinnikAssembly.continuous_zMean (quarterLen (Y X))
  have hcq : Continuous quartic := by unfold quartic; fun_prop
  have hint1 : Integrable (fun α => ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (quarterLen (Y X)) α)‖) haar :=
    LinnikAssembly.integrable_haar_real (((hcF.norm.pow 2).mul (hcz.norm.pow 2)).mul (hcq.comp hcz).norm)
  have hintP : Integrable (fun α => ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul (hcz.norm.pow 2))
  have hintF : Integrable (fun α => ‖F1 X α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α => height6 * (‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2) +
      (1 + coeff6) * (quarterBad (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) haar :=
    (hintP.const_mul height6).add ((hintF.indicator hmeas).const_mul (1 + coeff6))
  have step1 : |centered6 X| ≤ ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (quarterLen (Y X)) α)‖ ∂haar := by
    unfold centered6
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold centeredIntegral6
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun α => ?_)
    simp only [norm_mul, norm_pow, Exc.norm_e, mul_one]
  have hnorm_q : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖quartic z‖ ≤ 1 + coeff6 := by
    intro z hz
    unfold quartic
    have hz0 := norm_nonneg z
    have hc : ‖(coeff6 : ℂ)‖ = coeff6 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [coeff6])]
    have hz4 : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ hz0 hz
    have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ hz0 hz
    calc ‖z ^ 4 - (coeff6 : ℂ) * z ^ 3‖ ≤ ‖z ^ 4‖ + ‖(coeff6 : ℂ) * z ^ 3‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 4 + coeff6 * ‖z‖ ^ 3 := by rw [norm_pow, norm_mul, norm_pow, hc]
      _ ≤ 1 + coeff6 := by nlinarith [show (0 : ℝ) ≤ coeff6 by norm_num [coeff6]]
  have step2 : ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (quarterLen (Y X)) α)‖ ∂haar ≤
      ∫ α, (height6 * (‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2) +
        (1 + coeff6) * (quarterBad (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) ∂haar := by
    refine integral_mono_ae hint1 hint2 ?_
    have hae : ∀ᵐ α ∂haar, α ∈ circle := by unfold haar; exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hae] with α hα
    have hF0 : 0 ≤ ‖F1 X α‖ ^ 2 := sq_nonneg _
    have hz1 := LinnikAssembly.norm_zMean_le (quarterLen (Y X)) α
    have hz2 : ‖zMean (quarterLen (Y X)) α‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (zMean (quarterLen (Y X)) α)]
    have hind0 : 0 ≤ (quarterBad (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hc0 : (0 : ℝ) ≤ 1 + coeff6 := by norm_num [coeff6]
    by_cases hz : zMean (quarterLen (Y X)) α ∈ region γ6
    · have hq : ‖quartic (zMean (quarterLen (Y X)) α)‖ ≤ height6 :=
        Goldbach.Linnik6.height6_le hz
      have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 (sq_nonneg ‖zMean (quarterLen (Y X)) α‖))
      have h2 := mul_nonneg hc0 hind0
      linarith
    · have hbad : α ∈ quarterBad (Y X) := ⟨hα, hz⟩
      rw [Set.indicator_of_mem hbad]
      have hq := hnorm_q _ hz1
      have h1 : ‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2 * ‖quartic (zMean (quarterLen (Y X)) α)‖ ≤
          ‖F1 X α‖ ^ 2 * (1 + coeff6) := by
        have h' := mul_le_mul hz2 hq (norm_nonneg _) zero_le_one
        nlinarith [mul_le_mul_of_nonneg_left h' hF0]
      have h2 : 0 ≤ height6 * (‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2) := by
        unfold height6; positivity
      linarith
  have step3 : ∫ α, (height6 * (‖F1 X α‖ ^ 2 * ‖zMean (quarterLen (Y X)) α‖ ^ 2) +
      (1 + coeff6) * (quarterBad (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) ∂haar =
      height6 * pairEnergy6 X + (1 + coeff6) * mass (quarterBad (Y X)) (F1 X) := by
    rw [integral_add (hintP.const_mul height6) ((hintF.indicator hmeas).const_mul (1 + coeff6)),
      integral_const_mul, integral_const_mul, integral_indicator hmeas]
    rfl
  have hcost : (1 + coeff6) * mass (quarterBad (Y X)) (F1 X) ≤ ε * (Y X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmass (by norm_num [coeff6] : (0 : ℝ) ≤ 1 + coeff6)
    have hne : (1 + coeff6 : ℝ) ≠ 0 := by norm_num [coeff6]
    have h2 : (1 + coeff6) * (ε / (1 + coeff6) * (Y X : ℝ)) = ε * (Y X : ℝ) := by field_simp [hne]
    linarith
  linarith

end
end Goldbach.LinnikQuarter

open Finset

namespace Goldbach.LinnikQuarter

/-- Count ordered sums of `k` terms drawn from the first `o` positive binary powers. -/
def orbitCount (o k d r : ℕ) : ℕ :=
  (univ.filter (fun t : Fin k → Fin o => (∑ i, (2 : ℕ) ^ ((t i).val + 1)) % d = r)).card

def encode (b d : ℕ) (f : ℕ → ℕ) : ℕ := ∑ r ∈ range d, f r * b ^ r

private theorem encode_lt {b d : ℕ} {f : ℕ → ℕ} (hb : 0 < b)
    (hf : ∀ r < d, f r < b) : encode b d f < b ^ d := by
  induction d with
  | zero => simp [encode]
  | succ d ih =>
    have hprevious := ih (fun r hr => hf r (by omega))
    have hlast := hf d (by omega)
    have hp : 0 < b ^ d := pow_pos hb _
    unfold encode at hprevious ⊢
    rw [sum_range_succ, pow_succ']
    have hmul := Nat.mul_le_mul_right (b ^ d) (show f d + 1 ≤ b by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega

private theorem encode_lt_modulus {b d : ℕ} {f : ℕ → ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (hf : ∀ r < d, f r + 1 < b) : encode b d f < b ^ d - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hprev := encode_lt (show 0 < b by omega) (f := f) (d := d)
    (fun r hr => by have := hf r (by omega); omega)
  have hlast := hf d (by omega)
  have hp : 0 < b ^ d := pow_pos (by omega) _
  unfold encode at hprev ⊢
  rw [sum_range_succ, pow_succ']
  have hmul := Nat.mul_le_mul_right (b ^ d) (show f d + 2 ≤ b by omega)
  rw [Nat.add_mul, show 2 * b ^ d = b ^ d + b ^ d by ring] at hmul
  omega

private theorem digit_encode {b d r : ℕ} {f : ℕ → ℕ} (hb : 0 < b)
    (hf : ∀ r < d, f r < b) (hr : r < d) : encode b d f / b ^ r % b = f r := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : r = d
    · subst r
      have hprev := encode_lt hb (f := f) (d := d) (fun s hs => hf s (by omega))
      have hfd := hf d (by omega)
      unfold encode at hprev ⊢
      rw [sum_range_succ, Nat.add_mul_div_right _ _ (pow_pos hb _), Nat.div_eq_of_lt hprev, zero_add]
      exact Nat.mod_eq_of_lt hfd
    · have hr' : r < d := by omega
      have h := ih (fun s hs => hf s (by omega)) hr'
      have hd : d = r + (d - r) := by omega
      have hfactors : f d * b ^ d = (f d * b ^ (d - r)) * b ^ r := by
        rw [show b ^ d = b ^ (r + (d - r)) by rw [← hd], pow_add]
        ac_rfl
      have hdiv : b ∣ f d * b ^ (d - r) :=
        dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : d - r ≠ 0)) _
      unfold encode at h ⊢
      rw [sum_range_succ, hfactors, Nat.add_mul_div_right _ _ (pow_pos hb _)]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
      exact h

private theorem pow_modEq_pow_residue {b d : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    b ^ m ≡ b ^ (m % d) [MOD b ^ d - 1] := by
  have hbase : b ^ d ≡ 1 [MOD b ^ d - 1] := by
    have h := Nat.modEq_sub (a := b ^ d) (b := 1) (one_le_pow₀ hb)
    simpa only using h
  calc
    b ^ m = b ^ (m % d) * (b ^ d) ^ (m / d) := by
      conv_lhs => rw [← Nat.mod_add_div m d]
      rw [pow_add, pow_mul]
    _ ≡ b ^ (m % d) * 1 ^ (m / d) [MOD b ^ d - 1] :=
      (Nat.ModEq.refl _).mul (hbase.pow _)
    _ = b ^ (m % d) := by simp

/-- Kronecker substitution followed by a cyclic reduction. The capacity check in the
soundness theorem ensures that the exact coefficients fit in the base without carries. -/
def packedOrbit (b o k d : ℕ) : ℕ :=
  ((∑ i ∈ range o, b ^ ((2 : ℕ) ^ (i + 1) % d)) ^ k) % (b ^ d - 1)

private theorem orbitCount_le (o k d r : ℕ) : orbitCount o k d r ≤ o ^ k := by
  unfold orbitCount
  exact (card_filter_le _ _).trans_eq (by simp)

private theorem packedOrbit_eq_encode {b o k d : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (hcap : o ^ k + 1 < b) : packedOrbit b o k d = encode b d (orbitCount o k d) := by
  let T := Fin k → Fin o
  let f : T → ℕ := fun t => (∑ i, (2 : ℕ) ^ ((t i).val + 1)) % d
  let residues := range d
  have hExpansion : (∑ i ∈ range o, b ^ ((2 : ℕ) ^ (i + 1) % d)) ^ k =
      ∑ t : T, b ^ (∑ i, ((2 : ℕ) ^ ((t i).val + 1) % d)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rw [Fintype.sum_pow (fun j : Fin o => b ^ ((2 : ℕ) ^ (j.val + 1) % d)) k]
    apply sum_congr rfl
    intro t _
    rw [Finset.prod_pow_eq_pow_sum]
  have hcongr : ∀ t : T, b ^ (∑ i, ((2 : ℕ) ^ ((t i).val + 1) % d)) ≡ b ^ f t [MOD b ^ d - 1] := by
    intro t
    have hsum : ∑ i : Fin k, (2 : ℕ) ^ ((t i).val + 1) % d ≡
        ∑ i : Fin k, (2 : ℕ) ^ ((t i).val + 1) [MOD d] :=
      Nat.ModEq.sum fun i _ => Nat.mod_modEq _ _
    have hres : f t = (∑ i, (2 : ℕ) ^ ((t i).val + 1) % d) % d := hsum.symm
    rw [hres]
    exact pow_modEq_pow_residue (by omega) _
  have hMaps : ∀ t ∈ (univ : Finset T), f t ∈ residues :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
  have henc : ∑ t : T, b ^ f t = encode b d (orbitCount o k d) := by
    rw [← sum_fiberwise_of_maps_to hMaps (fun t => b ^ f t)]
    unfold encode
    apply sum_congr rfl
    intro r hr
    have hrewrite : ∀ t ∈ (univ : Finset T).filter (fun t => f t = r), b ^ f t = b ^ r := by
      intro t ht
      rw [(mem_filter.mp ht).2]
    rw [sum_congr rfl hrewrite, sum_const, nsmul_eq_mul]
    rfl
  have hsmall : encode b d (orbitCount o k d) < b ^ d - 1 :=
    encode_lt_modulus hb hd (fun r _ => (Nat.add_le_add_right (orbitCount_le o k d r) 1).trans_lt hcap)
  have hmod := Nat.ModEq.sum (s := (univ : Finset T)) (fun t _ => hcongr t)
  unfold Nat.ModEq at hmod
  unfold packedOrbit
  rw [hExpansion, hmod, henc, Nat.mod_eq_of_lt hsmall]

theorem packedOrbit_digit {b o k d r : ℕ} (hb : 2 ≤ b) (hd : r < d)
    (hcap : o ^ k + 1 < b) : packedOrbit b o k d / b ^ r % b = orbitCount o k d r := by
  rw [packedOrbit_eq_encode hb (by omega) hcap]
  exact digit_encode (by omega) (fun i _ => (orbitCount_le o k d i).trans_lt (by omega)) hd

end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter

structure GainRow where
  core : ℕ
  prime : ℕ
  order : ℕ
  gain : ℕ
  deriving DecidableEq

def coreWeightDen (d : ℕ) : ℕ :=
  match d with
  | 1 | 3 => 1
  | 5 | 15 => 3
  | 7 | 21 => 5
  | _ => 15

def GainRow.modulus (r : GainRow) : ℕ := r.core * r.prime

def GainRow.weightDen (r : GainRow) : ℕ := coreWeightDen r.core * (r.prime - 2)

def gainScale : ℕ := 10 ^ 9

def packedBase : ℕ := 2 ^ 64

def GainRow.validData (r : GainRow) : Prop :=
  r.core ∣ 105 ∧ r.core.Coprime r.prime ∧ r.prime.Prime ∧ 7 < r.prime ∧
  0 < r.order ∧ r.order ^ 6 + 1 < packedBase ∧
  2 ^ r.order % r.modulus = 1 ∧ ∀ i : Fin r.order, 0 < i.val → 2 ^ i.val % r.modulus ≠ 1

private instance (r : GainRow) : Decidable r.validData := by
  unfold GainRow.validData
  infer_instance

private def checkDigits (o w g : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, x, y =>
    decide (gainScale * (o * (x % packedBase)) + g * (2 * o ^ 6 * w) ≤
      gainScale * (2 * (y % packedBase) + o ^ 5)) &&
    checkDigits o w g k (x / packedBase) (y / packedBase)

private theorem checkDigits_sound {o w g k x y j : ℕ} (h : checkDigits o w g k x y = true)
    (hj : j < k) :
    gainScale * (o * (x / packedBase ^ j % packedBase)) + g * (2 * o ^ 6 * w) ≤
      gainScale * (2 * (y / packedBase ^ j % packedBase) + o ^ 5) := by
  induction k generalizing x y j with
  | zero => omega
  | succ k ih =>
    simp only [checkDigits, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa only [pow_zero, Nat.div_one] using h.1
    | succ j =>
      have hrec := ih h.2 (show j < k by omega)
      simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at hrec
      exact hrec

def GainRow.check (r : GainRow) : Bool :=
  decide r.validData && checkDigits r.order r.weightDen r.gain r.modulus
    (packedOrbit packedBase r.order 5 r.modulus) (packedOrbit packedBase r.order 6 r.modulus)

theorem verifiedRow {r : GainRow} (h : r.check = true) :
    r.validData ∧ ∀ j < r.modulus,
      gainScale * (r.order * orbitCount r.order 5 r.modulus j) + r.gain * (2 * r.order ^ 6 * r.weightDen) ≤
        gainScale * (2 * orbitCount r.order 6 r.modulus j + r.order ^ 5) := by
  simp only [GainRow.check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have ho := h.1.2.2.2.2.1
  have hcap6 := h.1.2.2.2.2.2.1
  have hcap5 : r.order ^ 5 + 1 < packedBase :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right ho (by norm_num)) 1).trans_lt hcap6
  have hvalue := checkDigits_sound h.2 hj
  rw [packedOrbit_digit (by norm_num [packedBase]) hj hcap5,
    packedOrbit_digit (by norm_num [packedBase]) hj hcap6] at hvalue
  exact hvalue

-- Each row is checked from the binary-power residues, using exact integer arithmetic.
def gainRows0 : List GainRow :=
  [⟨1, 11, 10, 10606000⟩,
   ⟨1, 13, 12, 7284365⟩,
   ⟨1, 17, 8, 6099192⟩,
   ⟨1, 19, 18, 3181973⟩,
   ⟨1, 23, 11, 3196750⟩,
   ⟨1, 29, 28, 1299945⟩,
   ⟨1, 31, 5, 3924965⟩,
   ⟨3, 11, 10, 7121333⟩,
   ⟨1, 37, 36, 782925⟩,
   ⟨3, 13, 12, 4876510⟩,
   ⟨1, 41, 20, 953348⟩,
   ⟨1, 43, 14, 1147280⟩,
   ⟨1, 47, 23, 719366⟩,
   ⟨3, 17, 8, 4736328⟩,
   ⟨1, 53, 52, 373516⟩,
   ⟨5, 11, 20, 1261766⟩]

def gainRows1 : List GainRow :=
  [⟨3, 19, 18, 2116398⟩,
   ⟨1, 59, 58, 299916⟩,
   ⟨1, 61, 60, 280170⟩,
   ⟨5, 13, 12, 1480583⟩,
   ⟨1, 67, 66, 231360⟩,
   ⟨3, 23, 22, 1404753⟩,
   ⟨1, 71, 35, 309077⟩,
   ⟨1, 73, 9, 871918⟩,
   ⟨7, 11, 30, 504771⟩,
   ⟨1, 79, 39, 248681⟩,
   ⟨1, 83, 82, 149650⟩,
   ⟨5, 17, 8, 1490614⟩,
   ⟨3, 29, 28, 860733⟩,
   ⟨1, 89, 11, 563860⟩,
   ⟨7, 13, 12, 847364⟩,
   ⟨3, 31, 10, 1871793⟩]

def gainRows2 : List GainRow :=
  [⟨5, 19, 36, 375342⟩,
   ⟨1, 97, 48, 163900⟩,
   ⟨1, 101, 100, 100510⟩,
   ⟨1, 103, 51, 145126⟩,
   ⟨1, 107, 106, 89427⟩,
   ⟨1, 109, 36, 172587⟩,
   ⟨3, 37, 36, 517407⟩,
   ⟨1, 113, 28, 200425⟩,
   ⟨5, 23, 44, 249090⟩,
   ⟨7, 17, 24, 329155⟩,
   ⟨3, 41, 20, 737019⟩,
   ⟨1, 127, 7, 571428⟩,
   ⟨3, 43, 14, 957316⟩,
   ⟨7, 19, 18, 365772⟩,
   ⟨3, 47, 46, 315378⟩,
   ⟨5, 29, 28, 262146⟩]

def gainRows3 : List GainRow :=
  [⟨5, 31, 20, 319082⟩,
   ⟨3, 53, 52, 246325⟩,
   ⟨7, 23, 33, 171764⟩,
   ⟨15, 11, 20, 1017189⟩,
   ⟨3, 59, 58, 197689⟩,
   ⟨3, 61, 60, 184647⟩,
   ⟨5, 37, 36, 157449⟩,
   ⟨15, 13, 12, 1323273⟩,
   ⟨3, 67, 66, 152420⟩,
   ⟨7, 29, 84, 61085⟩,
   ⟨5, 41, 20, 233559⟩,
   ⟨3, 71, 70, 135405⟩,
   ⟨5, 43, 28, 163389⟩,
   ⟨7, 31, 15, 242488⟩,
   ⟨3, 73, 18, 419076⟩,
   ⟨21, 11, 30, 411821⟩]

def gainRows4 : List GainRow :=
  [⟨5, 47, 92, 55986⟩,
   ⟨3, 79, 78, 108931⟩,
   ⟨3, 83, 82, 98516⟩,
   ⟨15, 17, 8, 1388888⟩,
   ⟨7, 37, 36, 89619⟩,
   ⟨5, 53, 52, 75096⟩,
   ⟨3, 89, 22, 273588⟩,
   ⟨21, 13, 12, 783880⟩,
   ⟨15, 19, 36, 300468⟩,
   ⟨3, 97, 48, 126563⟩,
   ⟨7, 43, 42, 65408⟩,
   ⟨3, 101, 100, 66130⟩,
   ⟨3, 103, 102, 63552⟩,
   ⟨3, 109, 36, 143087⟩,
   ⟨3, 113, 28, 172988⟩,
   ⟨15, 23, 44, 199181⟩]

def gainRows5 : List GainRow :=
  [⟨21, 17, 24, 292781⟩,
   ⟨5, 73, 36, 71159⟩,
   ⟨3, 127, 14, 285714⟩,
   ⟨35, 11, 60, 70663⟩,
   ⟨21, 19, 18, 337869⟩,
   ⟨15, 29, 28, 231953⟩,
   ⟨35, 13, 12, 256117⟩,
   ⟨15, 31, 20, 295794⟩,
   ⟨21, 23, 66, 80695⟩,
   ⟨7, 73, 9, 156494⟩,
   ⟨15, 37, 36, 139012⟩,
   ⟨35, 17, 24, 95232⟩,
   ⟨15, 41, 20, 218456⟩,
   ⟨15, 43, 28, 150134⟩,
   ⟨21, 31, 30, 118804⟩,
   ⟨105, 13, 12, 252525⟩]

def gainRows : List GainRow := gainRows0 ++ gainRows1 ++ gainRows2 ++ gainRows3 ++ gainRows4 ++ gainRows5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows0_checked : gainRows0.all GainRow.check = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows1_checked : gainRows1.all GainRow.check = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows2_checked : gainRows2.all GainRow.check = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows3_checked : gainRows3.all GainRow.check = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows4_checked : gainRows4.all GainRow.check = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gainRows5_checked : gainRows5.all GainRow.check = true := by decide +kernel

theorem gainRows_checked {r : GainRow} (hr : r ∈ gainRows) : r.check = true := by
  apply (List.all_eq_true.mp _ r hr)
  simp only [gainRows, List.all_append, gainRows0_checked, gainRows1_checked, gainRows2_checked,
    gainRows3_checked, gainRows4_checked, gainRows5_checked, Bool.and_self]

theorem gainRows_nodup : gainRows.Nodup := by decide +kernel

theorem gainModuli_nodup : (gainRows.map GainRow.modulus).Nodup := by decide +kernel

theorem gainRows_sum : (gainRows.map GainRow.gain).sum = 89151175 := by decide +kernel

theorem gainRow_sound_real {r : GainRow} (h : r.check = true) (hd : 0 < r.weightDen)
    {j : ℕ} (hj : j < r.modulus) :
    (r.gain : ℝ) / gainScale ≤ (1 / (r.weightDen : ℝ)) *
      ((orbitCount r.order 6 r.modulus j : ℝ) / (r.order : ℝ) ^ 6 -
        (1 / 2 : ℝ) * (orbitCount r.order 5 r.modulus j : ℝ) / (r.order : ℝ) ^ 5) +
      (1 / 2 : ℝ) * ((1 / (r.weightDen : ℝ)) / (r.order : ℝ)) := by
  have hv := verifiedRow h
  have ho : (0 : ℝ) < r.order := by exact_mod_cast hv.1.2.2.2.2.1
  have hw : (0 : ℝ) < r.weightDen := by exact_mod_cast hd
  let o : ℝ := r.order
  let w : ℝ := r.weightDen
  let c5 : ℝ := orbitCount r.order 5 r.modulus j
  let c6 : ℝ := orbitCount r.order 6 r.modulus j
  let margin : ℝ := r.gain
  let scale : ℝ := gainScale
  have hS : 0 < scale := by norm_num [scale, gainScale]
  have hcast : scale * (o * c5) + margin * (2 * o ^ 6 * w) ≤ scale * (2 * c6 + o ^ 5) := by
    dsimp only [scale, o, c5, c6, margin, w]
    exact_mod_cast hv.2 j hj
  change margin / scale ≤ (1 / w) * (c6 / o ^ 6 - (1 / 2) * c5 / o ^ 5) + (1 / 2) * (1 / w / o)
  have hDen : 0 < 2 * o ^ 6 * w := by positivity
  apply (mul_le_mul_iff_right₀ hDen).mp
  calc
    _ = margin * (2 * o ^ 6 * w) / scale := by ring
    _ ≤ 2 * c6 - o * c5 + o ^ 5 := (div_le_iff₀ hS).mpr (by linarith only [hcast])
    _ = _ := by
      have ho' : o ≠ 0 := ho.ne'
      have hw' : w ≠ 0 := hw.ne'
      field_simp

end Goldbach.LinnikQuarter

open Finset

namespace Goldbach.LinnikQuarter

open Goldbach Goldbach.Linnik

private theorem core_weight (d : ℕ) (hd : d ∣ 105) :
    hWeight d = 1 / (coreWeightDen d : ℝ) := by
  have hm : d ∈ Nat.divisors 105 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  rw [LkG.divisors_105] at hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [coreWeightDen, LkG.hWeight_1', LkG.hWeight_3, LkG.hWeight_5,
      LkG.hWeight_7, LkG.hWeight_15, LkG.hWeight_21, LkG.hWeight_35, LkG.hWeight_105]

private theorem core_den_pos (d : ℕ) : 0 < coreWeightDen d := by
  unfold coreWeightDen
  split <;> decide

private theorem row_weight_eligible {r : GainRow} (h : r.validData) :
    eligible r.modulus ∧ hWeight r.modulus = 1 / (r.weightDen : ℝ) ∧ 0 < r.weightDen := by
  obtain ⟨hc, hcp, hp, hp7, _, _, _, _⟩ := h
  have hpe : eligible r.prime := ⟨hp.odd_of_ne_two (by omega), hp.squarefree⟩
  have hd := core_den_pos r.core
  have hw : 0 < r.weightDen := Nat.mul_pos hd (by omega)
  refine ⟨(Lk5M.eligible_mul_iff hcp).mpr ⟨LkG.eligible_of_dvd_105 (Nat.mem_divisors.mpr ⟨hc, by decide⟩), hpe⟩, ?_, hw⟩
  unfold GainRow.modulus GainRow.weightDen
  rw [Lk5M.hWeight_mul hcp, Lk5M.hWeight_prime hp, if_neg (show r.prime ≠ 2 by omega), core_weight _ hc]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, one_div_mul_one_div]

private theorem row_modulus_large {r : GainRow} (h : r.validData) : 1 < r.modulus := by
  have hc : 0 < r.core := Nat.pos_of_dvd_of_pos h.1 (by decide : 0 < 105)
  have hp := h.2.2.2.1
  unfold GainRow.modulus
  exact (show 1 < r.prime by omega).trans_le (Nat.le_mul_of_pos_left _ hc)

private theorem row_order {r : GainRow} (hv : r.validData) : ord r.modulus = r.order := by
  have hmod := row_modulus_large hv
  obtain ⟨_, _, _, _, ho, _, hpow, hmin⟩ := hv
  apply LkG.ord_eq_of hmod.ne' ho
  · have hcongr : (2 : ℕ) ^ r.order ≡ 1 [MOD r.modulus] := by
      unfold Nat.ModEq
      rw [hpow, Nat.mod_eq_of_lt hmod]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (2 ^ r.order) 1 r.modulus).mpr hcongr
  · intro m hmo hm hcontra
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ m) 1 r.modulus).mp
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcontra)
    change 2 ^ m % r.modulus = 1 % r.modulus at h
    rw [Nat.mod_eq_of_lt hmod] at h
    exact hmin ⟨m, hmo⟩ hm h

private theorem orbitProb_eq_count {d o k n : ℕ} (ho : ord d = o) :
    orbitProb k d n = (orbitCount o k d (n % d) : ℝ) / (o : ℝ) ^ k := by
  unfold orbitProb
  rw [LkG.residueProb_eq, ho]
  unfold LkG.prob LkG.cnt orbitCount
  congr 3
  apply filter_congr
  intro t _
  rw [ZMod.natCast_eq_natCast_iff]
  rfl

private theorem row_contribution {r : GainRow} (hr : r ∈ gainRows) (n : ℕ) :
    (r.gain : ℝ) / gainScale ≤
      hWeight r.modulus * (orbitProb 6 r.modulus n - (1 / 2) * orbitProb 5 r.modulus n) +
        (1 / 2) * orderTerm r.modulus := by
  have hcheck := gainRows_checked hr
  have hv := (verifiedRow hcheck).1
  obtain ⟨_, hw, hwd⟩ := row_weight_eligible hv
  have ho := row_order hv
  have he := gainRow_sound_real hcheck hwd (Nat.mod_lt n (Nat.zero_lt_of_lt (row_modulus_large hv)))
  unfold orderTerm
  rw [ho, hw, orbitProb_eq_count ho, orbitProb_eq_count ho]
  convert he using 1 <;> ring

private def gainModuli : Finset ℕ := gainRows.toFinset.image GainRow.modulus

def quarterModuli : Finset ℕ := Nat.divisors 105 ∪ gainModuli

private theorem disjoint_gain_moduli : Disjoint (Nat.divisors 105) gainModuli := by
  rw [Finset.disjoint_left]
  intro d hd hdg
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hdg
  have h := (verifiedRow (gainRows_checked (List.mem_toFinset.mp hr))).1
  obtain ⟨_, _, hp, hp7, _, _, _, _⟩ := h
  have hpd : r.prime ∣ 105 := (dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors hd)
  rw [show 105 = 3 * (5 * 7) by decide] at hpd
  rcases hp.dvd_mul.mp hpd with h3 | h57
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · rcases hp.dvd_mul.mp h57 with h5 | h7
    · have := Nat.le_of_dvd (by decide : 0 < 5) h5
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) h7
      omega

theorem quarterModuli_eligible : ∀ d ∈ quarterModuli, eligible d := by
  intro d hd
  rcases mem_union.mp hd with h | h
  · exact LkG.eligible_of_dvd_105 h
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    exact (row_weight_eligible (verifiedRow (gainRows_checked (List.mem_toFinset.mp hr))).1).1

private theorem gain_sum : (∑ r ∈ gainRows.toFinset, r.gain) = 89151175 := by
  change (gainRows.toFinset.val.map GainRow.gain).sum = _
  have hV : gainRows.toFinset.val = (gainRows : Multiset GainRow) :=
    by rw [List.toFinset_val, List.dedup_eq_self.mpr gainRows_nodup]
  rw [hV]
  exact gainRows_sum

private theorem gain_moduli_reindex (f : ℕ → ℝ) :
    (∑ d ∈ gainModuli, f d) = ∑ r ∈ gainRows.toFinset, f r.modulus := by
  unfold gainModuli
  apply sum_image
  intro a ha b hb eq
  exact (List.nodup_map_iff_inj_on gainRows_nodup).mp gainModuli_nodup
    a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq

/-- Lower bound for the signed average over the certified finite set of moduli. -/
noncomputable def finiteQuarterFloor : ℝ :=
  Linnik6.jointMin6 + (89151175 : ℝ) / gainScale - (1 / 2) * ∑ d ∈ gainModuli, orderTerm d

theorem finiteQuarterFloor_le (n : ℕ) : finiteQuarterFloor ≤
    ∑ d ∈ quarterModuli, hWeight d * (orbitProb 6 d n - (1 / 2) * orbitProb 5 d n) := by
  have hsum : (89151175 : ℝ) / gainScale ≤
      (∑ d ∈ gainModuli, hWeight d * (orbitProb 6 d n - (1 / 2) * orbitProb 5 d n)) +
        (1 / 2) * ∑ d ∈ gainModuli, orderTerm d := by
    have hbound := sum_le_sum (s := gainRows.toFinset) (fun r hr => row_contribution (List.mem_toFinset.mp hr) n)
    rw [← sum_div, ← Nat.cast_sum, gain_sum, sum_add_distrib, ← mul_sum] at hbound
    rw [gain_moduli_reindex, gain_moduli_reindex]
    exact hbound
  have hMin := Linnik6.mod105_6 n
  unfold Linnik6.joint6 Linnik6.coeff6 at hMin
  unfold finiteQuarterFloor quarterModuli
  rw [sum_union disjoint_gain_moduli]
  linarith only [hMin, hsum]

theorem quarter_floor_margin :
    (719 / 1000 : ℝ) ≤ finiteQuarterFloor - (1 / 2) * (sigma - ∑ d ∈ quarterModuli, orderTerm d) := by
  have hsigma := lk_order_sum_of.2
  have hmod := lk_mod105_of.2.2
  unfold finiteQuarterFloor quarterModuli
  rw [sum_union disjoint_gain_moduli, hmod]
  norm_num [Linnik6.jointMin6, gainScale] at *
  linarith only [hsigma]

end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarterSeries

open Finset Filter
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable section

def meanSeriesAt (l N k : ℕ) : ℝ :=
  (∑ t : Fin k → Fin l, localMass (N - powSum t)) / (l : ℝ) ^ k

/-- The signed-series construction needs a truncation estimate for its scale of binary shifts.
    Adapted from `Goldbach.Linnik6.series_tail6` in the community-verified proof
    `Conjectures.Cuts.Task0a91116ada5cb3f110a24b13` (f1fccd09a). -/
theorem series_tail_at (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (D : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hshift : ∀ᶠ N : ℕ in atTop, k * 2 ^ m N < N)
    (hlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ 3 * (m N : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let rem := meanSeriesAt (m N) N k - ∑ d ∈ D, hWeight d * residueProb (m N) k d N
      0 ≤ rem ∧ rem ≤ sigma - (∑ d ∈ D, orderTerm d) + ε := by
  have ha := lk_arithmetic_of
  have hs := lk_order_sum_of
  obtain ⟨C, hC, hCb⟩ := ha.2.1
  obtain ⟨j, hj⟩ := exists_nat_gt (24 * C / ε)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < 24 * C / ε := by positivity
    exact_mod_cast this.trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  set K : ℝ := 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε by positivity]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hE1 : ∀ᶠ N : ℕ in atTop, 1 + 8 * C * (1 + Real.log K) / ε ≤ (m N : ℝ) := by
    filter_upwards [hm.eventually_ge_atTop ⌈1 + 8 * C * (1 + Real.log K) / ε⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  filter_upwards [hE1, hshift, hlog] with N h1 h2 h3
  dsimp only
  set l := m N with hl
  have hM0 : 0 ≤ 8 * C * (1 + Real.log K) / ε := by positivity
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hlR : (0 : ℝ) < l := by linarith
  have hl0 : 0 < l := by exact_mod_cast hlR
  have hN0 : 0 < N := by
    have : 0 < k * 2 ^ l := by positivity
    omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set B : ℝ := K * (N : ℝ) ^ ((j : ℝ)⁻¹)
  have hNj : 1 ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := Real.one_le_rpow hNR (by positivity)
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith
  have hB0 : 0 < B := by linarith
  set S : Finset ℕ := (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ D)
  have hpos : ∀ t : Fin k → Fin l, powSum t < N := fun t => (LinnikAssembly.powSum_le t).trans_lt h2
  have hn0 : ∀ t : Fin k → Fin l, N - powSum t ≠ 0 := fun t => by have := hpos t; omega
  let R : (Fin k → Fin l) → ℝ := fun t =>
    ∑ d ∈ (N - powSum t).divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), hWeight d
  have hR0 : ∀ t, 0 ≤ R t := fun t => sum_nonneg fun d _ => LkG.hW_nonneg d
  have hR1 : ∀ t, R t ≤ ε / 4 := by
    intro t
    calc R t ≤ ∑ d ∈ (N - powSum t).divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d := by
          refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => LkG.hW_nonneg d)
          simp only [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩
      _ ≤ 6 ^ (6 ^ j + 1) * (N : ℝ) ^ ((j : ℝ)⁻¹) / B :=
          LkG.rankin_tail (hn0 t) (Nat.sub_le _ _) hj0 hB0
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ hB0]
          have hKe : (6 : ℝ) ^ (6 ^ j + 1) ≤ ε / 4 * K := by
            have e : 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε * ε = 4 * (6 : ℝ) ^ (6 ^ j + 1) := by field_simp
            dsimp [K]; nlinarith
          dsimp [B]; nlinarith
  have hind : ∀ (t : Fin k → Fin l) (d : ℕ), (d ∣ N - powSum t) ↔ N ≡ powSum t [MOD d] := by
    intro t d; rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (hpos t).le]
  have hsplit : ∀ t : Fin k → Fin l, localMass (N - powSum t) =
      ∑ d ∈ D, hWeight d * (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) +
      ∑ d ∈ S, hWeight d * (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) + R t := by
    intro t
    rw [LkG.localMass_split (hn0 t) D hB0.le]
    simp only [hind t, mul_ite, mul_one, mul_zero, S, R]
  have hlk : (0 : ℝ) < (l : ℝ) ^ k := by positivity
  have hrp : ∀ d, residueProb l k d N * (l : ℝ) ^ k =
      ∑ t : Fin k → Fin l, (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) := by
    intro d; unfold residueProb; rw [div_mul_cancel₀ _ hlk.ne', sum_boole]
  have hmean : meanSeriesAt l N k * (l : ℝ) ^ k =
      (∑ d ∈ D, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      (∑ d ∈ S, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      ∑ t : Fin k → Fin l, R t := by
    unfold meanSeriesAt
    rw [div_mul_cancel₀ _ hlk.ne']
    rw [sum_congr rfl (fun t _ => hsplit t), sum_add_distrib, sum_add_distrib, sum_mul, sum_mul]
    congr 2
    · rw [sum_comm]; refine sum_congr rfl fun d _ => by rw [mul_assoc, hrp, mul_sum]
    · rw [sum_comm]; refine sum_congr rfl fun d _ => by rw [mul_assoc, hrp, mul_sum]
  have hrem : meanSeriesAt l N k - ∑ d ∈ D, hWeight d * residueProb l k d N =
      ∑ d ∈ S, hWeight d * residueProb l k d N + (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k := by
    have e : (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k =
        meanSeriesAt l N k - ∑ d ∈ D, hWeight d * residueProb l k d N -
          ∑ d ∈ S, hWeight d * residueProb l k d N := by
      rw [div_eq_iff hlk.ne']; linear_combination -hmean
    rw [e]; ring
  rw [hrem]
  have hA'0 : 0 ≤ ∑ d ∈ S, hWeight d * residueProb l k d N :=
    sum_nonneg fun d _ => mul_nonneg (LkG.hW_nonneg d) (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hRs : (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k ≤ ε / 4 := by
    rw [div_le_iff₀ hlk]
    calc ∑ t : Fin k → Fin l, R t ≤ ∑ _t : Fin k → Fin l, ε / 4 := sum_le_sum fun t _ => hR1 t
      _ = ε / 4 * (l : ℝ) ^ k := by
          rw [sum_const, nsmul_eq_mul, LinnikAssembly.card_tuples]; ring
  have hRs0 : 0 ≤ (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k :=
    div_nonneg (sum_nonneg fun t _ => hR0 t) hlk.le
  have hA'1 : ∑ d ∈ S, hWeight d * residueProb l k d N ≤
      ∑ d ∈ S, orderTerm d + (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    by_cases he : eligible d
    · have := LkG.residueProb_le_inv he hl0 hk N
      unfold orderTerm
      calc hWeight d * residueProb l k d N ≤ hWeight d * (1 / ord d + 1 / l) :=
            mul_le_mul_of_nonneg_left this (LkG.hW_nonneg d)
        _ = hWeight d / ord d + 1 / l * hWeight d := by ring
    · unfold orderTerm; rw [LkG.hW_of_not he]; simp
  have hord : ∑ d ∈ S, orderTerm d ≤ sigma - ∑ d ∈ D, orderTerm d := by
    have hdisj : Disjoint S D := by
      rw [disjoint_left]; intro d hd hdD; exact (mem_filter.mp hd).2 hdD
    have hsum : ∑ d ∈ S ∪ D, orderTerm d ≤ sigma :=
      hs.1.sum_le_tsum (S ∪ D) (fun d _ => LinnikPairs.orderTerm_nonneg d)
    rw [sum_union hdisj] at hsum
    exact (le_sub_iff_add_le).2 hsum
  have hfloor1 : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB1)
  have hhS : ∑ d ∈ S, hWeight d ≤ C * (1 + Real.log B) := by
    calc ∑ d ∈ S, hWeight d ≤ ∑ d ∈ Icc 1 ⌊B⌋₊, hWeight d :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => LkG.hW_nonneg d)
      _ ≤ C * (1 + Real.log ⌊B⌋₊) := hCb _ hfloor1
      _ ≤ C * (1 + Real.log B) := by
          have hf0 : (0 : ℝ) < ⌊B⌋₊ := by exact_mod_cast hfloor1
          gcongr; exact Nat.floor_le hB0.le
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogB : Real.log B = Real.log K + (j : ℝ)⁻¹ * Real.log N := by
    dsimp [B]; rw [Real.log_mul (by linarith) (by linarith), Real.log_rpow hNpos]
  have hfinal : (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d ≤ ε / 4 := by
    have hCj : 3 * (C / j) ≤ ε / 8 := by
      have := (div_lt_iff₀ hε).1 hj
      rw [show 3 * (C / (j : ℝ)) = 3 * C / (j : ℝ) by ring, div_le_iff₀ hjR]
      linarith
    have hLN : Real.log (N : ℝ) / l ≤ 3 := (div_le_iff₀ hlR).2 h3
    have hfirst : C * (1 + Real.log K) / l ≤ ε / 8 := by
      rw [div_le_iff₀ hlR]
      have : 8 * C * (1 + Real.log K) / ε ≤ l := by linarith
      rw [div_le_iff₀ hε] at this; linarith
    calc (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d ≤ (1 / (l : ℝ)) * (C * (1 + Real.log B)) := by gcongr
      _ = C * (1 + Real.log K) / l + (C / j) * (Real.log (N : ℝ) / l) := by
          rw [hlogB]; field_simp; ring
      _ ≤ ε / 8 + (C / j) * 3 := by gcongr
      _ ≤ ε / 8 + ε / 8 := by linarith
      _ = ε / 4 := by ring
  exact ⟨by linarith, by linarith⟩

/-- Convert a finite periodic signed-series floor to the same scale as the tuple count. -/
theorem signed_mean_at_lower (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hshift : ∀ᶠ N : ℕ in atTop, 6 * 2 ^ m N < N)
    (hlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ 3 * (m N : ℝ))
    (D : Finset ℕ) (hD : ∀ d ∈ D, eligible d) (F : ℝ)
    (hfloor : ∀ N : ℕ, Even N → F ≤ ∑ d ∈ D,
      hWeight d * (orbitProb 6 d N - (1 / 2 : ℝ) * orbitProb 5 d N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      F - (1 / 2 : ℝ) * (sigma - ∑ d ∈ D, orderTerm d) - ε ≤
        meanSeriesAt (m N) N 6 - (1 / 2 : ℝ) * meanSeriesAt (m N) N 5 := by
  have hc0 : 0 ≤ (1 / 2 : ℝ) := by norm_num
  set E : ℝ := ∑ d ∈ D, hWeight d * ((6 + 5 * (1 / 2 : ℝ)) * ord d)
  have hE0 : 0 ≤ E := sum_nonneg fun d _ => mul_nonneg (LkG.hW_nonneg d) (by positivity)
  have hell : ∀ᶠ N : ℕ in atTop, 2 * E / ε + 1 ≤ (m N : ℝ) := by
    filter_upwards [hm.eventually_ge_atTop ⌈2 * E / ε + 1⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hshift5 : ∀ᶠ N : ℕ in atTop, 5 * 2 ^ m N < N := by
    filter_upwards [hshift] with N hN
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 5 ≤ 6)) hN
  filter_upwards [series_tail_at m hm D 6 (by norm_num) hshift hlog (ε / 2) (by positivity),
    series_tail_at m hm D 5 (by norm_num) hshift5 hlog (ε / 2) (by positivity), hell] with N h6 h5 hl hEven
  dsimp only at h6 h5
  set l := m N
  have hlR : (0 : ℝ) < l := by linarith [show 0 ≤ 2 * E / ε by positivity]
  have hl0 : 0 < l := by exact_mod_cast hlR
  have hper : ∀ d ∈ D,
      hWeight d * (orbitProb 6 d N - (1 / 2 : ℝ) * orbitProb 5 d N) -
        hWeight d * ((6 + 5 * (1 / 2 : ℝ)) * ord d) / l ≤
      hWeight d * (residueProb l 6 d N - (1 / 2 : ℝ) * residueProb l 5 d N) := by
    intro d hd
    have e6 := abs_le.mp (lk_orbit_of l 6 d N hl0 (hD d hd))
    have e5 := abs_le.mp (lk_orbit_of l 5 d N hl0 (hD d hd))
    push_cast at e6 e5
    have key : orbitProb 6 d N - (1 / 2 : ℝ) * orbitProb 5 d N - (6 + 5 * (1 / 2 : ℝ)) * ord d / l ≤
        residueProb l 6 d N - (1 / 2 : ℝ) * residueProb l 5 d N := by
      have e : (6 + 5 * (1 / 2 : ℝ)) * (ord d : ℝ) / l = 6 * ord d / l + (1 / 2 : ℝ) * (5 * ord d / l) := by ring
      rw [e]
      have m5 := mul_le_mul_of_nonneg_left e5.2 hc0
      nlinarith
    calc hWeight d * (orbitProb 6 d N - (1 / 2 : ℝ) * orbitProb 5 d N) -
          hWeight d * ((6 + 5 * (1 / 2 : ℝ)) * ord d) / l =
          hWeight d * (orbitProb 6 d N - (1 / 2 : ℝ) * orbitProb 5 d N - (6 + 5 * (1 / 2 : ℝ)) * ord d / l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (LkG.hW_nonneg d)
  have hsumper := sum_le_sum hper
  rw [sum_sub_distrib, ← sum_div] at hsumper
  have hjoint := hfloor N hEven
  have hsplitR : ∑ d ∈ D, hWeight d * (residueProb l 6 d N - (1 / 2 : ℝ) * residueProb l 5 d N) =
      ∑ d ∈ D, hWeight d * residueProb l 6 d N -
      (1 / 2 : ℝ) * ∑ d ∈ D, hWeight d * residueProb l 5 d N := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hEl : E / l ≤ ε / 2 := by
    rw [div_le_iff₀ hlR]
    have : 2 * E / ε ≤ l := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  rw [hsplitR] at hsumper
  dsimp only [E] at hEl
  linarith only [hjoint, hsumper, hEl, h6.1, h5.2, hε]

end

end Goldbach.LinnikQuarterSeries

namespace Goldbach.LinnikQuarter

open Filter
open Goldbach.LinnikQuarterSeries

/-- The certified finite modular contribution controls the signed quarter-length average. -/
theorem quarter_signed_series : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    (718 / 1000 : ℝ) - ε ≤
      meanSeriesAt (quarterLen N) N 6 - (1 / 2 : ℝ) * meanSeriesAt (quarterLen N) N 5 := by
  intro ε hε
  have h := signed_mean_at_lower quarterLen quarterLen_tendsto eventually_six_pow_lt
    eventually_log_le_three quarterModuli quarterModuli_eligible finiteQuarterFloor
      (fun N _ => finiteQuarterFloor_le N) ε hε
  filter_upwards [h] with N hN hEven
  exact le_trans (by linarith only [quarter_floor_margin]) (hN hEven)

end Goldbach.LinnikQuarter

namespace Goldbach.LinnikQuarter

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable section

/-- The centered and singular-series estimates imply a positive weighted six-shift count. -/
lemma positivePrimeCount6 (floor : ℝ)
    (hfloor : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → floor - ε ≤ signedMean6 N)
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      |centered6 X| ≤ height6 * pairEnergy6 X + ε * (Y X : ℝ))
    (hmargin : 0 < 2 * C₂ * floor - height6 * pairConstant6) :
    ∀ᶠ N : ℕ in atTop, Even N → 0 < primeCount6 N 6 := by
  have H : DirichletLZerosOnLine := LFunction_eq_zero_re
  let margin := 2 * C₂ * floor - height6 * pairConstant6
  let ε := margin / 16
  have hε : 0 < ε := by dsimp [ε, margin]; linarith
  have hpowers := eventually_primePowerError_le ε hε
  apply LinnikAssembly.eventually_even_of_Y
  filter_upwards [model_main6 ε hε, mixed6 H ε hε, hcost ε hε, pair_energy6 H ε hε,
    tendsto_Y6.eventually (hfloor ε hε),
    (quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
    hpowers, tendsto_Y6.eventually_ge_atTop 1] with X hMM hMX hCC hPE hSS hl hsmall hY1
  obtain ⟨hT1, hT2⟩ := expansion6 X hl
  have hPP := prime_powers6 (Y X) hY1
  have heven : Even (Y X) := ⟨X, by unfold Y; omega⟩
  obtain ⟨-, hC2lo, hC2hi, -⟩ := lk_twin_of
  have hA := LinnikAssembly.assembly_arith
    (sc := scale6 (Y X)) (l4 := (quarterLen (Y X) : ℝ) ^ 6) (N := (Y X : ℝ))
    (C2 := C₂) (mf := floor) (pc := pairConstant6) (ht := height6)
    (SM := signedMean6 (Y X))
    (Sgg := signed6 (quarterLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)))
    (Sfg := signed6 (quarterLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X)))
    (cent := centered6 X) (pE := pairEnergy6 X)
    (T := signed6 (quarterLen (Y X)) (mangoldtCount6 (Y X)))
    (M4 := mangoldtCount6 (Y X) 6) (P4 := primeCount6 (Y X) 6)
    (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2)
    (ε₁ := ε) (ε₂ := ε) (ε₃ := ε) (ε₄ := ε) (ε₅ := ε) (ε₆ := ε)
    rfl (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith)
    (by norm_num [height6]) (by norm_num [height6])
    hPP hsmall hT1 hT2 hMM (hSS heven) hMX hCC hPE hε.le hε.le
  have hscale : 0 < scale6 (Y X) := by
    have hYpos : 0 < (Y X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlpos : 0 < (quarterLen (Y X) : ℝ) := Nat.cast_pos.mpr (by exact hl)
    unfold scale6
    positivity
  have hcoef : 0 < 2 * C₂ * floor - height6 * pairConstant6 -
      (ε + 2 * ε + 2 * ε + ε + ε + ε) := by
    dsimp [ε, margin]
    linarith
  exact (mul_pos hcoef hscale).trans_le hA

/-- The accepted bounds for the twin product and order sum give positive room at 0.718. -/
lemma quarterMargin : 0 < 2 * C₂ * (718 / 1000 : ℝ) - height6 * pairConstant6 := by
  obtain ⟨-, hC2lo, hC2hi, hlog2⟩ := lk_twin_of
  obtain ⟨-, hsigma⟩ := lk_order_sum_of
  have hsigma0 : 0 ≤ sigma := tsum_nonneg LinnikPairs.orderTerm_nonneg
  have hprod : C₂ * sigma ≤ (6602 / 10000 : ℝ) * (1952 / 1000 : ℝ) :=
    mul_le_mul hC2hi.le hsigma.le hsigma0 (by norm_num)
  unfold height6 pairConstant6 selbergCs selbergC₁
  nlinarith only [hC2lo, hlog2, hprod]

/-- Move a positive weighted count to the exact bounded tuple count. -/
lemma quarterTask_of_positive
    (hpos : ∀ᶠ N : ℕ in atTop, Even N → 0 < primeCount6 N 6) :
    ∀ (x1 : ℝ), ((0 : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ≤ x1 → x1 ≤ (1 / 2 : ℝ) →
      ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 →
        (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product
          (Fintype.piFinset fun (_ : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) |
          Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 +
            ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧
          (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card := by
  intro exponent hexponent _
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpos
  refine ⟨max T (2 ^ 12), fun N hN hEven => ?_⟩
  have hlarge : 2 ^ 12 ≤ N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpositive := hT N ((le_max_left _ _).trans hN) hEven
  unfold primeCount6 tuples6 at hpositive
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpositive.ne'
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨-, hpN⟩, hp, hq⟩ := hp
  have hshift : (powSum t : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ (pow_cutoff N hlarge)
    exact_mod_cast LinnikAssembly.powSum_le t
  have hpPos := hp.pos
  have hp' : p < N + 1 := by omega
  have hcompl : N - (p + powSum t) = N - powSum t - p := by omega
  let a : Fin 6 → ℕ := fun i => (t i).val
  have ha (i : Fin 6) : a i < N + 1 := by
    have hOne : 2 ^ (a i + 1) ≤ powSum t :=
      Finset.single_le_sum (f := fun j => 2 ^ (a j + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have htwo : a i + 1 < 2 ^ (a i + 1) := Nat.lt_two_pow_self
    have hsum : powSum t ≤ N := by omega
    omega
  refine card_pos.mpr ⟨(p, a), mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr hp', Fintype.mem_piFinset.mpr fun i => mem_range.mpr (ha i)⟩,
      hp, ?_, ?_⟩⟩
  · change Nat.Prime (N - (p + powSum t))
    rwa [hcompl]
  · change (powSum t : ℝ) ≤ (N : ℝ) ^ exponent
    exact hshift.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

end
end Goldbach.LinnikQuarter

open Goldbach.LinnikQuarter in
theorem Conjectures.Cuts.Taskddd4a2b5e002767afaa88b1a :
    ∀ (x1 : ℝ), ((0 : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ≤ x1 → x1 ≤ (1 / 2 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card := by
  exact quarterTask_of_positive
    (positivePrimeCount6 (718 / 1000) (by
      simpa only [signedMean6, meanSeries6, tuples6, coeff6,
        Goldbach.LinnikQuarterSeries.meanSeriesAt] using Goldbach.LinnikQuarter.quarter_signed_series)
      centered_cost6 quarterMargin)
