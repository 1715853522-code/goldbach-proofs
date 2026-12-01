import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

namespace Goldbach.Linnik6

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable section

/-! ### Section 1: Parameters, definitions, and growth bounds -/

def halfLen (N : ℕ) : ℕ := Nat.log 2 N / 2

def Q1 (X : ℕ) : ℕ := ⌊x X ^ (1 / 5 : ℝ)⌋₊

def g1 (X : ℕ) : ℕ → ℂ := model (Q1 X)

def f1 (X : ℕ) (n : ℕ) : ℂ := vM n - g1 X n

def Sg1 (X : ℕ) : ℝ → ℂ := expSum (g1 X) (Y X)

def F1 (X : ℕ) : ℝ → ℂ := expSum (f1 X) (Y X)

def γ6 : ℝ := 157 / 200

def γ6' : ℝ := 391 / 500

def rate6 : ℝ := 251 / 500

def coeff6 : ℝ := 1 / 2

def height6 : ℝ := 9 / 100

def quartic (z : ℂ) : ℂ := z ^ 4 - (coeff6 : ℂ) * z ^ 3

def bad6 (N : ℕ) : Set ℝ := {α ∈ circle | zMean (halfLen N) α ∉ region γ6}

def tuples6 (N j : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ t : Fin j → Fin (halfLen N), v (N - powSum t)

def mangoldtCount6 (N j : ℕ) : ℝ := tuples6 N j goldbachR

def primeCount6 (N j : ℕ) : ℝ := tuples6 N j primeWeight

def pieceCount6 (v w : ℕ → ℂ) (N k : ℕ) : ℝ :=
  tuples6 N k (fun n => (addCount v w N n).re)

def signed6 (l : ℕ) (v : ℕ → ℝ) : ℝ := v 6 - coeff6 * (l : ℝ) * v 5

def scale6 (N : ℕ) : ℝ := (N : ℝ) * (halfLen N : ℝ) ^ 6

def meanSeries6 (N k : ℕ) : ℝ := tuples6 N k localMass / (halfLen N : ℝ) ^ k

def signedMean6 (N : ℕ) : ℝ := meanSeries6 N 6 - coeff6 * meanSeries6 N 5

def joint6 (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors 105, hWeight d * (orbitProb 6 d n - coeff6 * orbitProb 5 d n)

def jointMin6 : ℝ := 1784677 / 2488320

def mainFloor6 : ℝ := jointMin6 - coeff6 * (sigma - 16 / 9)

def pairConstant6 : ℝ := 2 * Real.log 2 + (selbergCs - 1) * 2 * C₂ * sigma

def margin6 : ℝ := 2 * C₂ * mainFloor6 - height6 * pairConstant6

def pairEnergy6 (X : ℕ) : ℝ :=
  ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2 ∂haar

def centeredIntegral6 (X : ℕ) : ℂ :=
  ∫ α, F1 X α ^ 2 * zMean (halfLen (Y X)) α ^ 2 *
    quartic (zMean (halfLen (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar

def centered6 (X : ℕ) : ℝ := (centeredIntegral6 X).re

def R4 (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

def cell (m k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)

def hitCells (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun k => ∃ t ∈ cell m k, zMean m t ∉ region γ6)

lemma halfLen_pow_sq_le (N : ℕ) (hN : 1 ≤ N) : (2 ^ halfLen N) ^ 2 ≤ N := by
  have h1 : 2 * halfLen N ≤ Nat.log 2 N := Nat.mul_div_le (Nat.log 2 N) 2
  calc (2 ^ halfLen N) ^ 2 = 2 ^ (2 * halfLen N) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ N := Nat.pow_log_le_self 2 (by omega)

lemma two_pow_halfLen_le_sqrt (N : ℕ) (hN : 1 ≤ N) :
    ((2 : ℝ) ^ halfLen N) ≤ Real.sqrt (N : ℝ) := by
  have h : ((2 : ℝ) ^ halfLen N) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast halfLen_pow_sq_le N hN
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ halfLen N)]
  exact Real.sqrt_le_sqrt h

lemma four_pow_halfLen_le (N : ℕ) (hN : 1 ≤ N) : (4 : ℝ) ^ halfLen N ≤ (N : ℝ) := by
  have h : (2 ^ halfLen N) ^ 2 = 4 ^ halfLen N := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast h ▸ halfLen_pow_sq_le N hN

lemma lt_four_pow_halfLen_succ (N : ℕ) : N < 4 ^ (halfLen N + 1) := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : Nat.log 2 N + 1 ≤ 2 * (halfLen N + 1) := by
    unfold halfLen
    omega
  calc N < 2 ^ (Nat.log 2 N + 1) := h1
    _ ≤ 2 ^ (2 * (halfLen N + 1)) := Nat.pow_le_pow_right (by norm_num) h2
    _ = 4 ^ (halfLen N + 1) := by rw [pow_mul]; norm_num

lemma halfLen_bounds (N : ℕ) (hN : 2 ≤ N) :
    Real.log (N : ℝ) / (2 * Real.log 2) - 3 / 2 < (halfLen N : ℝ) ∧
    (halfLen N : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlo : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hhi : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_lo : Real.log (N : ℝ) < ((Nat.log 2 N : ℝ) + 1) * Real.log 2 := by
    have := Real.log_lt_log hN0 hlo
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have hlog_hi : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (by positivity) hhi
    rwa [Real.log_pow] at this
  have hdiv1 : 2 * halfLen N ≤ Nat.log 2 N := Nat.mul_div_le _ 2
  have hdiv2 : Nat.log 2 N ≤ 2 * halfLen N + 1 := by unfold halfLen; omega
  have hd1 : (2 : ℝ) * (halfLen N : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hdiv1
  have hd2 : (Nat.log 2 N : ℝ) ≤ 2 * (halfLen N : ℝ) + 1 := by exact_mod_cast hdiv2
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma halfLen_tendsto : Tendsto halfLen atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (2 * b), fun N hN => ?_⟩
  have h1 : 2 * b ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  unfold halfLen
  omega

lemma log_div_halfLen_tendsto :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (halfLen N : ℝ)) atTop (𝓝 (2 * Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (halfLen N : ℝ) / Real.log (N : ℝ)) atTop
      (𝓝 (1 / (2 * Real.log 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun N : ℕ => 1 / (2 * Real.log 2) - (3 / 2) / Real.log (N : ℝ)) atTop
          (𝓝 (1 / (2 * Real.log 2))) by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogN))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hb := (halfLen_bounds N hN).1
      have h1 : (Real.log (N : ℝ) / (2 * Real.log 2) - 3 / 2) / Real.log (N : ℝ) ≤
          (halfLen N : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hb.le hlp.le
      have h2 : (Real.log (N : ℝ) / (2 * Real.log 2) - 3 / 2) / Real.log (N : ℝ) =
          1 / (2 * Real.log 2) - (3 / 2) / Real.log (N : ℝ) := by
        field_simp [hlp.ne', hl2.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hb := (halfLen_bounds N hN).2
      rw [div_le_iff₀ hlp]
      calc (halfLen N : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log 2) := hb
        _ = 1 / (2 * Real.log 2) * Real.log (N : ℝ) := by ring
  have hne : (1 / (2 * Real.log 2) : ℝ) ≠ 0 := by positivity
  have hrecip := hinv.inv₀ hne
  have heq : (1 / (2 * Real.log 2))⁻¹ = 2 * Real.log 2 := by field_simp
  rw [heq] at hrecip
  refine hrecip.congr' ?_
  filter_upwards with N
  simp [inv_div]

lemma Q1_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ Q1 X := by
  unfold Q1
  apply Nat.le_floor
  have hx : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  exact_mod_cast Real.one_le_rpow hx (by norm_num)

lemma Q1_le (X : ℕ) : (Q1 X : ℝ) ≤ x X ^ (1 / 5 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma Q1_gt_sub_one (X : ℕ) : x X ^ (1 / 5 : ℝ) - 1 < (Q1 X : ℝ) := by
  have := Nat.lt_floor_add_one (x X ^ (1 / 5 : ℝ))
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

lemma measurableSet_bad6 (N : ℕ) : MeasurableSet (bad6 N) := by
  have h : bad6 N = circle ∩ (zMean (halfLen N)) ⁻¹' (region γ6)ᶜ := Set.ext fun _ => Iff.rfl
  rw [h]
  exact measurableSet_Ico.inter
    ((LinnikAssembly.isClosed_region γ6).preimage (LinnikAssembly.continuous_zMean _)).measurableSet.compl

/-! ### Section 2: Quartic height certificate on `region γ6` -/

lemma region_γ6_curve {z : ℂ} (hz : z ∈ region γ6) :
    (z.re ^ 2 + z.im ^ 2) * (2 + γ6 ^ 2 - 2 * z.re) ≤ γ6 ^ 2 := by
  have hγpos : 0 < γ6 := by norm_num [γ6]
  have hγlt : γ6 < 1 := by norm_num [γ6]
  have hnorm : ‖z‖ ≤ γ6 := Linnik.RegionA.region_norm_le hγpos.le hz
  have hx1 : z.re < 1 := lt_of_le_of_lt ((Complex.re_le_norm z).trans hnorm) hγlt
  have h := Linnik.RegionA.region_forall hz ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩
  have hp : projection ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := by
    simp only [projection]; ring
  have hm : moment ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) * (1 - (z.re ^ 2 + z.im ^ 2)) / 2 := by
    simp only [moment]; ring
  rw [hp, hm] at h
  have hv0 : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  rcases eq_or_lt_of_le hv0 with h0 | hpos
  · rw [← h0]; simp only [zero_mul]; positivity
  · have hq : 0 < (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := mul_pos hpos (by linarith)
    have h' : ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) ≤
        ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * ((γ6 ^ 2 / 2) * (1 - (z.re ^ 2 + z.im ^ 2))) := by
      nlinarith
    have := le_of_mul_le_mul_left h' hq
    nlinarith

lemma quartic_norm_sq (z : ℂ) :
    ‖quartic z‖ ^ 2 =
      (z.re ^ 2 + z.im ^ 2) ^ 3 * (z.re ^ 2 + z.im ^ 2 - z.re + 1 / 4) := by
  have hfac : quartic z = z ^ 3 * (z - (coeff6 : ℂ)) := by
    unfold quartic
    ring
  rw [hfac, norm_mul, norm_pow, mul_pow, ← pow_mul]
  have h1 : ‖z‖ ^ (3 * 2) = (z.re ^ 2 + z.im ^ 2) ^ 3 := by
    rw [mul_comm, pow_mul, Linnik.RegionA.norm_sq_eq]
  have h2 : ‖z - (coeff6 : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 - z.re + 1 / 4 := by
    rw [Linnik.RegionA.norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, coeff6]
    ring
  rw [h1, h2]

def heightPoly6 (x : ℝ) : ℝ :=
  height6 ^ 2 * (2 + γ6 ^ 2 - 2 * x) ^ 4 -
    γ6 ^ 6 * (γ6 ^ 2 + (1 / 4 - x) * (2 + γ6 ^ 2 - 2 * x))

lemma heightPoly6_nonneg_neg {x : ℝ} (h1 : -(157 / 200 : ℝ) ≤ x) (h2 : x ≤ 0) :
    0 ≤ heightPoly6 x := by
  have key : heightPoly6 x =
      34035349145301009430931 / 9721171216000000000000 * (0 - x) ^ 4 +
      35014224840487925219387 / 4860585608000000000000 * (x + 157 / 200) * (0 - x) ^ 3 +
      3264574861556018559421 / 607573201000000000000 * (x + 157 / 200) ^ 2 * (0 - x) ^ 2 +
      8542656850096364154437 / 4860585608000000000000 * (x + 157 / 200) ^ 3 * (0 - x) +
      2105080240564872365981 / 9721171216000000000000 * (x + 157 / 200) ^ 4 := by
    unfold heightPoly6 height6 γ6
    ring
  rw [key]
  exact Linnik5.HeightQ.quartic_comb_nonneg (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma heightPoly6_nonneg_mid {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1 / 2) :
    0 ≤ heightPoly6 x := by
  have key : heightPoly6 x =
      2105080240564872365981 / 1600000000000000000000 * (1 / 2 - x) ^ 4 +
      725304326881235607231 / 400000000000000000000 * (x - 0) * (1 / 2 - x) ^ 3 +
      796887508996696545443 / 800000000000000000000 * (x - 0) ^ 2 * (1 / 2 - x) ^ 2 +
      183554352917862089731 / 400000000000000000000 * (x - 0) ^ 3 * (1 / 2 - x) +
      143939460638125330981 / 1600000000000000000000 * (x - 0) ^ 4 := by
    unfold heightPoly6 height6 γ6
    ring
  rw [key]
  exact Linnik5.HeightQ.quartic_comb_nonneg (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma heightPoly6_nonneg_high {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 731 / 1000) :
    0 ≤ heightPoly6 x := by
  have key : heightPoly6 x =
      13085405512556848271 / 6626667801600000000 * (731 / 1000 - x) ^ 4 +
      22843160073615808807 / 3313333900800000000 * (x - 1 / 2) * (731 / 1000 - x) ^ 3 +
      1322705866929423217 / 138055579200000000 * (x - 1 / 2) ^ 2 * (731 / 1000 - x) ^ 2 +
      124978352866540897 / 27382924800000000 * (x - 1 / 2) ^ 3 * (731 / 1000 - x) +
      214610562852712001 / 6626667801600000000 * (x - 1 / 2) ^ 4 := by
    unfold heightPoly6 height6 γ6
    ring
  rw [key]
  exact Linnik5.HeightQ.quartic_comb_nonneg (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma heightPoly6_nonneg {x : ℝ} (h1 : -(157 / 200 : ℝ) ≤ x) (h2 : x ≤ 731 / 1000) :
    0 ≤ heightPoly6 x := by
  rcases le_or_gt x 0 with h | h
  · exact heightPoly6_nonneg_neg h1 h
  rcases le_or_gt x (1 / 2) with h' | h'
  · exact heightPoly6_nonneg_mid h.le h'
  · exact heightPoly6_nonneg_high h'.le h2

lemma curve_gap6 {x : ℝ} (h1 : 731 / 1000 ≤ x) (h2 : x ≤ 157 / 200) :
    1 / 10000 ≤ x ^ 2 * (2 + γ6 ^ 2 - 2 * x) - γ6 ^ 2 := by
  have key : x ^ 2 * (2 + γ6 ^ 2 - 2 * x) - γ6 ^ 2 - 1 / 10000 =
      5971003 / 2099520 * (157 / 200 - x) ^ 3 +
      154472191 / 699840 * (x - 731 / 1000) * (157 / 200 - x) ^ 2 +
      56007419 / 139968 * (x - 731 / 1000) ^ 2 * (157 / 200 - x) +
      75693335 / 419904 * (x - 731 / 1000) ^ 3 := by
    unfold γ6
    ring
  have h : 0 ≤ x ^ 2 * (2 + γ6 ^ 2 - 2 * x) - γ6 ^ 2 - 1 / 10000 := by
    rw [key]
    exact Linnik5.HeightQ.cubic_comb_nonneg (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem height6_le {z : ℂ} (hz : z ∈ region γ6) : ‖quartic z‖ ≤ height6 := by
  have hnorm : ‖z‖ ≤ γ6 := Linnik.RegionA.region_norm_le (by norm_num [γ6]) hz
  have hcurve := region_γ6_curve hz
  have hxabs : |z.re| ≤ γ6 := (Complex.abs_re_le_norm z).trans hnorm
  have hxl : z.re ≤ 157 / 200 := by
    have := (abs_le.1 hxabs).2
    unfold γ6 at this
    exact this
  have hxg : -(157 / 200 : ℝ) ≤ z.re := by
    have := (abs_le.1 hxabs).1
    unfold γ6 at this
    exact this
  set x := z.re
  set v := z.re ^ 2 + z.im ^ 2
  set u := 2 + γ6 ^ 2 - 2 * x
  have hu : 0 < u := by
    dsimp only [u]
    unfold γ6
    linarith
  have hxv : x ^ 2 ≤ v := by
    dsimp only [x, v]
    linarith [sq_nonneg z.im]
  have hcut : x < 731 / 1000 := by
    by_contra hge
    have h1 := curve_gap6 (not_lt.1 hge) hxl
    have h2 : x ^ 2 * u ≤ v * u := mul_le_mul_of_nonneg_right hxv hu.le
    dsimp only [u, v, x] at h2
    linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv_le : v ≤ γ6 ^ 2 / u := (le_div_iff₀ hu).2 hcurve
  have hfactor0 : 0 ≤ v - x + 1 / 4 := by
    have : v - x + 1 / 4 = (x - 1 / 2) ^ 2 + z.im ^ 2 := by dsimp only [v, x]; ring
    rw [this]
    positivity
  have hV_le : v - x + 1 / 4 ≤ γ6 ^ 2 / u - x + 1 / 4 := by linarith
  have hv3 : v ^ 3 ≤ (γ6 ^ 2 / u) ^ 3 := pow_le_pow_left₀ hv0 hv_le 3
  have hsq : ‖quartic z‖ ^ 2 ≤ height6 ^ 2 := by
    rw [quartic_norm_sq]
    change v ^ 3 * (v - x + 1 / 4) ≤ height6 ^ 2
    calc v ^ 3 * (v - x + 1 / 4)
        ≤ (γ6 ^ 2 / u) ^ 3 * (γ6 ^ 2 / u - x + 1 / 4) :=
          mul_le_mul hv3 hV_le hfactor0 (by positivity)
      _ ≤ height6 ^ 2 := by
          have hu4 : 0 < u ^ 4 := pow_pos hu 4
          have hP := heightPoly6_nonneg hxg hcut.le
          have hid : (γ6 ^ 2 / u) ^ 3 * (γ6 ^ 2 / u - x + 1 / 4) =
              γ6 ^ 6 * (γ6 ^ 2 + (1 / 4 - x) * u) / u ^ 4 := by
            field_simp [hu.ne']
            ring
          rw [hid, div_le_iff₀ hu4]
          unfold heightPoly6 at hP
          change 0 ≤ height6 ^ 2 * u ^ 4 - γ6 ^ 6 * (γ6 ^ 2 + (1 / 4 - x) * u) at hP
          linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [height6])).1 hsq

/-! ### Section 3: Entropy certificate and dyadic bad-cell count -/

lemma entropy6_cert : rate6 * Real.log 2 < entropy γ6' := by
  have hg0 : (0 : ℝ) ≤ γ6' := by norm_num [γ6']
  have hg1 : γ6' < 1 := by norm_num [γ6']
  have hS := sum_le_hasSum (range 5)
    (fun k _ => div_nonneg (pow_nonneg hg0 _) (by positivity))
    (Linnik.Deviation.entropy_hasSum hg0 hg1)
  have hl := Real.log_two_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hS
  norm_num [γ6'] at hS
  norm_num [rate6, γ6']
  linarith

lemma exists_level6 : ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ < γ6' ∧ rate6 * Real.log 2 < entropy γ₁ := by
  have hent := entropy6_cert
  have hcont := Linnik.Deviation.continuousAt_entropy (γ := γ6') (by norm_num [γ6']) (by norm_num [γ6'])
  have hev := hcont.eventually_const_lt hent
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hg : (0 : ℝ) < γ6' := by norm_num [γ6']
  refine ⟨γ6' - min ε γ6' / 2, ?_, ?_, ?_⟩
  · have := min_le_right ε γ6'
    linarith
  · have := lt_min hε hg
    linarith
  · apply hball
    rw [Real.dist_eq, abs_lt]
    have h1 := min_le_left ε γ6'
    have h2 := lt_min hε hg
    constructor <;> linarith

lemma cover6 : ∃ F : Finset Linnik.Deviation.Param, (∀ p ∈ F, p.valid) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ region γ6' → ∃ p ∈ F, rate6 * Real.log 2 < p.expo z := by
  classical
  obtain ⟨γ₁, h0, hlt, hent⟩ := exists_level6
  have hγ1 : γ6' < 1 := by norm_num [γ6']
  have hsub : region γ₁ ⊆ interior (region γ6') :=
    Linnik.Deviation.region_subset_interior h0 hlt hγ1
  set c := rate6 * Real.log 2
  set K : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ (interior (region γ6'))ᶜ
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right isOpen_interior.isClosed_compl
  let U : {p : Linnik.Deviation.Param // p.valid} → Set ℂ := fun q => {z | c < q.1.expo z}
  have hUo : ∀ q, IsOpen (U q) := fun q =>
    isOpen_lt continuous_const (Linnik.Deviation.continuous_expo q.1)
  have hKU : K ⊆ ⋃ q, U q := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz.1
    have hz2 : z ∉ region γ₁ := fun h => hz.2 (hsub h)
    obtain ⟨p, hp, hpz⟩ := Linnik.Deviation.witness h0 (hlt.trans hγ1) hent hz1 hz2
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpz⟩
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover U hUo hKU
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.2
  · intro z hz hzr
    have hzK : z ∈ K := ⟨by simpa using hz, fun h => hzr (interior_subset h)⟩
    obtain ⟨q, hq, hqz⟩ := Set.mem_iUnion₂.mp (hT hzK)
    exact ⟨q.1, mem_image_of_mem _ hq, hqz⟩

lemma bad6'_measure_le : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
    haar.real {α ∈ circle | zMean l α ∉ region γ6'} ≤ C * (2 : ℝ) ^ (-rate6 * (l : ℝ)) := by
  obtain ⟨F, hFv, hF⟩ := cover6
  set c := rate6 * Real.log 2 with hc
  have hC1 : 1 ≤ 1 + ∑ p ∈ F, Real.exp (2 * p.B) := by
    have : 0 ≤ ∑ p ∈ F, Real.exp (2 * p.B) := sum_nonneg (fun p _ => (Real.exp_pos _).le)
    linarith
  refine ⟨1 + ∑ p ∈ F, Real.exp (2 * p.B), by linarith, ?_⟩
  intro l
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    calc haar.real {α ∈ circle | zMean 0 α ∉ region γ6'}
        ≤ haar.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := Linnik.Deviation.haar_real_univ
      _ ≤ _ := hC1
  · have hm : 0 < l + 0 := by omega
    have hS : {α ∈ circle | zMean l α ∉ region γ6'} ⊆ ⋃ p ∈ F, {α : ℝ |
        Real.exp ((l : ℝ) * c - 2 * p.B) ≤ Linnik.Deviation.dprod p.w p.t l (2 * α)} := by
      intro α hα
      have hz : zMean l α ∉ region γ6' := hα.2
      rw [Linnik.Deviation.zMean_eq_blocks] at hz
      obtain ⟨p, hpF, hpz⟩ := hF _ (Linnik.Deviation.norm_blocks_le hm _) hz
      have h1 := Linnik.Deviation.exp_le_dprod₂ (hFv p hpF) hm (2 * α, 0) hpz.le
      simp only [Linnik.Deviation.dprod_zero, mul_one, add_zero] at h1
      exact Set.mem_biUnion hpF h1
    have hmk := Linnik.Deviation.markov_union haar F _
      (fun p α => Linnik.Deviation.dprod p.w p.t l (2 * α))
      (fun p => Real.exp ((l : ℝ) * c - 2 * p.B))
      (fun p _ => Linnik.Deviation.integrable_dprod_double _ _ _)
      (fun p _ α => (Linnik.Deviation.dprod_pos _ _ _ _).le)
      (fun p _ => Linnik.Deviation.dprod_haar_double _ _ _)
      (fun p _ => Real.exp_pos _) hS
    refine hmk.trans ?_
    have h2 : (2 : ℝ) ^ (-rate6 * (l : ℝ)) = Real.exp (-(c * (l : ℝ))) := by
      rw [Real.rpow_def_of_pos two_pos, hc]
      ring_nf
    rw [h2]
    have hterm : ∀ p ∈ F, (Real.exp ((l : ℝ) * c - 2 * p.B))⁻¹ =
        Real.exp (2 * p.B) * Real.exp (-(c * (l : ℝ))) := by
      intro p _
      rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf
    rw [sum_congr rfl hterm, ← sum_mul]
    have hpos : 0 < Real.exp (-(c * (l : ℝ))) := Real.exp_pos _
    nlinarith

lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : e x - e y = e y * (e (x - y) - 1) := by
    unfold e
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Exc.norm_e, one_mul]
  have h2 : ‖e (x - y) - 1‖ = 2 * |Real.sin (Real.pi * (x - y))| := by
    have h3 : e (x - y) - 1 = Complex.exp ((Real.pi * (x - y) : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * (x - y) : ℝ) * Complex.I) -
          Complex.exp (-((Real.pi * (x - y) : ℝ) * Complex.I))) := by
      unfold e
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2
      push_cast
      ring
    rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp ((Real.pi * (x - y) : ℝ) * Complex.I) -
        Complex.exp (-((Real.pi * (x - y) : ℝ) * Complex.I)) =
        2 * Complex.I * (Real.sin (Real.pi * (x - y)) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2]
  have hsin_le : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_le
  linarith

lemma norm_zMean_sub_le_of_cell {m k : ℕ} (hm : 0 < m) {t t' : ℝ}
    (ht : t ∈ cell m k) (ht' : t' ∈ cell m k) :
    ‖zMean m t - zMean m t'‖ ≤ 4 * Real.pi / (m : ℝ) := by
  have hdiff : |t - t'| ≤ 1 / (2 : ℝ) ^ m := by
    unfold cell at ht ht'
    rw [Set.mem_Icc] at ht ht'
    rw [abs_le]
    constructor <;> linarith [show ((k : ℝ) + 1) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m =
      1 / (2 : ℝ) ^ m by ring]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : zMean m t - zMean m t' = (G m t - G m t') / (m : ℂ) := by
    unfold zMean
    ring
  rw [hsub, norm_div, Complex.norm_natCast, div_le_div_iff_of_pos_right hm0]
  unfold G
  rw [← sum_sub_distrib]
  calc ‖∑ ν ∈ Icc 1 m, (e ((2 : ℝ) ^ ν * t) - e ((2 : ℝ) ^ ν * t'))‖
      ≤ ∑ ν ∈ Icc 1 m, ‖e ((2 : ℝ) ^ ν * t) - e ((2 : ℝ) ^ ν * t')‖ := norm_sum_le _ _
    _ ≤ ∑ ν ∈ Icc 1 m, 2 * Real.pi * ((2 : ℝ) ^ ν * |t - t'|) := by
        refine sum_le_sum fun ν _ => ?_
        have h := norm_e_sub_le ((2 : ℝ) ^ ν * t) ((2 : ℝ) ^ ν * t')
        have hfac : |(2 : ℝ) ^ ν * t - (2 : ℝ) ^ ν * t'| = (2 : ℝ) ^ ν * |t - t'| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        rw [hfac] at h
        exact h
    _ = 2 * Real.pi * |t - t'| * ∑ ν ∈ Icc 1 m, (2 : ℝ) ^ ν := by
        rw [mul_sum]
        refine sum_congr rfl fun ν _ => by ring
    _ ≤ 2 * Real.pi * (1 / (2 : ℝ) ^ m) * (2 * (2 : ℝ) ^ m) := by
        have hsum : ∑ ν ∈ Icc 1 m, (2 : ℝ) ^ ν ≤ 2 * (2 : ℝ) ^ m := by
          have hgeom : ∑ ν ∈ range m, (2 : ℝ) ^ ν = (2 : ℝ) ^ m - 1 := by
            have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m
            linarith
          have heq : ∀ n : ℕ, ∑ ν ∈ Icc 1 n, (2 : ℝ) ^ ν = 2 * ∑ ν ∈ range n, (2 : ℝ) ^ ν := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
                rw [sum_Icc_succ_top (by omega), sum_range_succ, ih, pow_succ]
                ring
          rw [heq m, hgeom]
          linarith
        have h1 : 2 * Real.pi * |t - t'| ≤ 2 * Real.pi * (1 / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
        have h2 : 0 ≤ ∑ ν ∈ Icc 1 m, (2 : ℝ) ^ ν := sum_nonneg fun _ _ => by positivity
        exact mul_le_mul h1 hsum h2 (by positivity)
    _ = 4 * Real.pi := by
        have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpow]
        ring

lemma hitCells_card_le : ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ((hitCells m).card : ℝ) ≤ C * (2 : ℝ) ^ ((1 - rate6) * (m : ℝ)) := by
  obtain ⟨C, hC, hmeas⟩ := bad6'_measure_le
  have hsep : 0 < Linnik.RegionA.sepRadius γ6' γ6 :=
    Linnik.RegionA.sepRadius_pos (by norm_num [γ6']) (by norm_num [γ6', γ6]) (by norm_num [γ6])
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * Real.pi / Linnik.RegionA.sepRadius γ6' γ6)
  refine ⟨C, hC, max m₀ 1, fun m hm => ?_⟩
  have hm1 : 0 < m := by omega
  have hm_lt : 4 * Real.pi / (m : ℝ) < Linnik.RegionA.sepRadius γ6' γ6 := by
    have hm_gt : 4 * Real.pi / Linnik.RegionA.sepRadius γ6' γ6 < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hm)
    rwa [div_lt_iff₀ hsep, ← div_lt_iff₀' (Nat.cast_pos.mpr hm1)] at hm_gt
  let S_open : ℕ → Set ℝ := fun k => Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)
  have hsub : (⋃ k ∈ hitCells m, S_open k) ⊆ {α ∈ circle | zMean m α ∉ region γ6'} := by
    intro α hα
    simp only [Set.mem_iUnion, exists_prop] at hα
    obtain ⟨k, hk, hαk⟩ := hα
    have hk_filt := Finset.mem_filter.mp hk
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk_filt.1
    obtain ⟨t, ht, htz⟩ := hk_filt.2
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hα_circle : α ∈ circle := by
      unfold circle
      have hkR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt
      refine ⟨le_trans (by positivity) hαk.1, lt_of_lt_of_le hαk.2 ?_⟩
      exact (div_le_one hpow).2 hkR
    refine ⟨hα_circle, fun hmem => htz ?_⟩
    have hα_cell : α ∈ cell m k := ⟨hαk.1, hαk.2.le⟩
    have hdist : dist (zMean m t) (zMean m α) < Linnik.RegionA.sepRadius γ6' γ6 := by
      rw [dist_eq_norm]
      exact (norm_zMean_sub_le_of_cell hm1 ht hα_cell).trans_lt hm_lt
    exact Linnik.RegionA.region_ball_subset (by norm_num [γ6']) (by norm_num [γ6', γ6])
      (by norm_num [γ6]) hmem hdist
  have hdisj : Set.PairwiseDisjoint (hitCells m : Set ℕ) S_open := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have h2 : ((i : ℝ) + 1) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right h1 hpow.le
      linarith [hxi.2, hxj.1]
    · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ m ≤ (i : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right h1 hpow.le
      linarith [hxj.2, hxi.1]
  have hmeas_union : haar.real (⋃ k ∈ hitCells m, S_open k) =
      ((hitCells m).card : ℝ) / (2 : ℝ) ^ m := by
    rw [measureReal_biUnion_finset hdisj (fun k _ => measurableSet_Ico)]
    have hterm : ∀ k ∈ hitCells m, haar.real (S_open k) = 1 / (2 : ℝ) ^ m := by
      intro k hk
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hkR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt
      have hsub_c : S_open k ⊆ circle := by
        intro x hx
        exact ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ((div_le_one hpow).2 hkR)⟩
      rw [haar, measureReal_def, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr hsub_c, Real.volume_Ico]
      have hlen : ((k : ℝ) + 1) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]
  have hle : ((hitCells m).card : ℝ) / (2 : ℝ) ^ m ≤ C * (2 : ℝ) ^ (-rate6 * (m : ℝ)) := by
    rw [← hmeas_union]
    exact (measureReal_mono hsub (measure_ne_top haar _)).trans (hmeas m)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow] at hle
  calc ((hitCells m).card : ℝ)
      ≤ C * (2 : ℝ) ^ (-rate6 * (m : ℝ)) * (2 : ℝ) ^ m := hle
    _ = C * ((2 : ℝ) ^ (-rate6 * (m : ℝ)) * (2 : ℝ) ^ (m : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = C * (2 : ℝ) ^ ((1 - rate6) * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        congr 2
        ring

/-! ### Section 4: Outside mass on `bad6 (Y X)` via GRH + sharp model arcs -/

lemma R4_pow_le (n : ℕ) : R4 n ^ 4 ≤ n := by
  unfold R4
  have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc Nat.sqrt (Nat.sqrt n) ^ 4
      = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
          (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    _ ≤ n := h2

lemma R4_lt_succ_pow (n : ℕ) : n < (R4 n + 1) ^ 4 := by
  unfold R4
  have h1 : Nat.sqrt (Nat.sqrt n) < Nat.sqrt (Nat.sqrt n) + 1 := Nat.lt_succ_self _
  have h2 := Nat.sqrt_lt.mp (Nat.sqrt_lt.mp h1)
  calc n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) *
        ((Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1)) := h2
    _ = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by ring

lemma R4_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ R4 n := by
  unfold R4
  rw [Nat.le_sqrt, Nat.le_sqrt]
  omega

lemma R4_sq_lt_pow (n : ℕ) : R4 n ^ 2 < 2 ^ (halfLen n + 1) := by
  have h1 := R4_pow_le n
  have h2 := lt_four_pow_halfLen_succ n
  have h3 : (R4 n ^ 2) ^ 2 < (2 ^ (halfLen n + 1)) ^ 2 := by
    calc (R4 n ^ 2) ^ 2 = R4 n ^ 4 := by ring
      _ ≤ n := h1
      _ < 4 ^ (halfLen n + 1) := h2
      _ = (2 ^ (halfLen n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h3

lemma dirichlet_rat (ξ : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
      |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ (show 0 < M from hM)
  have hden : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hcast] at hr1
  have hb : 1 / (((M : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / (2 * (r.den : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hden.le
  have habs := abs_le.mp (hr1.trans hb)
  have e1 : (r.num : ℝ) / (r.den : ℝ) * (r.den : ℝ) = (r.num : ℝ) := div_mul_cancel₀ _ hden.ne'
  have e2 : 1 / (2 * (r.den : ℝ)) * (r.den : ℝ) = 1 / 2 := by field_simp
  have hnum_lo : (-1 : ℝ) < (r.num : ℝ) := by
    have h3 : ξ - 1 / (2 * (r.den : ℝ)) ≤ (r.num : ℝ) / (r.den : ℝ) := by linarith [habs.2]
    have h4 := mul_le_mul_of_nonneg_right h3 hden.le
    rw [e1, sub_mul, e2] at h4
    have h5 : 0 < ξ * (r.den : ℝ) := mul_pos h0 hden
    linarith
  have hnum_hi : (r.num : ℝ) < (r.den : ℝ) + 1 := by
    have h3 : (r.num : ℝ) / (r.den : ℝ) ≤ ξ + 1 / (2 * (r.den : ℝ)) := by linarith [habs.1]
    have h4 := mul_le_mul_of_nonneg_right h3 hden.le
    rw [e1, add_mul, e2] at h4
    have h5 : ξ * (r.den : ℝ) < 1 * (r.den : ℝ) := mul_lt_mul_of_pos_right h1 hden
    linarith
  have hnum0 : 0 ≤ r.num := by
    have h3 : (-1 : ℤ) < r.num := by exact_mod_cast hnum_lo
    omega
  have hnumd : r.num ≤ (r.den : ℤ) := by
    have h3 : r.num < (r.den : ℤ) + 1 := by exact_mod_cast hnum_hi
    omega
  have hto : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  refine ⟨r.den, r.num.toNat, r.den_pos, hr2, ?_, ?_, ?_⟩
  · omega
  · have h := r.reduced
    have h3 : r.num.natAbs = r.num.toNat := by omega
    rw [h3] at h
    exact h
  · have hc : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have h3 : (((r.num.toNat : ℕ) : ℤ) : ℝ) = (r.num : ℝ) := by rw [hto]
      exact_mod_cast h3
    rw [hc]
    exact hr1

lemma centres6 {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2 ^ halfLen n) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ R4 n ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ cell (halfLen n) k, |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((R4 n : ℝ) + 1)) := by
  have hR1 : 1 ≤ R4 n := R4_pos hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ halfLen n := by positivity
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ halfLen n := by exact_mod_cast hk
  have hξ0 : 0 < ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n := by positivity
  have hξ1 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n < 1 := by
    rw [div_lt_one hpow]; linarith
  obtain ⟨q, a, hq1, hqR, haq, hcop, happ⟩ := dirichlet_rat _ hξ0 hξ1 (R4 n) hR1
  refine ⟨q, a, hq1, hqR, haq, hcop, fun t ht => ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hden : 0 < (q : ℝ) * ((R4 n : ℝ) + 1) := by positivity
  have hsc : (q : ℝ) * ((R4 n : ℝ) + 1) ≤ (2 : ℝ) ^ (halfLen n + 2) := by
    have h1 := R4_sq_lt_pow n
    have h2 : q * (R4 n + 1) ≤ 2 ^ (halfLen n + 2) := by
      have h3 : q * (R4 n + 1) ≤ R4 n * (R4 n + 1) := Nat.mul_le_mul_right _ hqR
      have h4 : R4 n * (R4 n + 1) = R4 n ^ 2 + R4 n := by ring
      have h5 : R4 n ≤ R4 n ^ 2 := by
        calc R4 n = R4 n * 1 := (Nat.mul_one _).symm
          _ ≤ R4 n * R4 n := Nat.mul_le_mul_left _ hR1
          _ = R4 n ^ 2 := by ring
      have h6 : 2 ^ (halfLen n + 2) = 2 * 2 ^ (halfLen n + 1) := by ring
      omega
    exact_mod_cast h2
  have e : 1 / (2 : ℝ) ^ (halfLen n + 1) = (1 / 2) / (2 : ℝ) ^ halfLen n := by
    rw [pow_succ]; field_simp
  have hhalf : |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n| ≤ 1 / (2 : ℝ) ^ (halfLen n + 1) := by
    rw [abs_le, e]
    unfold cell at ht
    rw [Set.mem_Icc] at ht
    constructor
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n - (1 / 2) / (2 : ℝ) ^ halfLen n =
          (k : ℝ) / (2 : ℝ) ^ halfLen n := by ring
      linarith [ht.1]
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n + (1 / 2) / (2 : ℝ) ^ halfLen n =
          ((k : ℝ) + 1) / (2 : ℝ) ^ halfLen n := by ring
      linarith [ht.2]
  have h2 : 1 / (2 : ℝ) ^ (halfLen n + 1) ≤ 2 / ((q : ℝ) * ((R4 n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    have h3 : (2 : ℝ) ^ (halfLen n + 2) = 2 * (2 : ℝ) ^ (halfLen n + 1) := by ring
    linarith
  have h3 : 1 / (((R4 n : ℝ) + 1) * (q : ℝ)) = 1 / ((q : ℝ) * ((R4 n : ℝ) + 1)) := by rw [mul_comm]
  have h4 : t - (a : ℝ) / (q : ℝ) = (t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n) +
      (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n - (a : ℝ) / (q : ℝ)) := by ring
  calc |t - (a : ℝ) / (q : ℝ)|
      = |(t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n) +
          (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n - (a : ℝ) / (q : ℝ))| := congrArg abs h4
    _ ≤ |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n| +
          |((k : ℝ) + 1 / 2) / (2 : ℝ) ^ halfLen n - (a : ℝ) / (q : ℝ)| := abs_add_le _ _
    _ ≤ 1 / (2 : ℝ) ^ (halfLen n + 1) + 1 / (((R4 n : ℝ) + 1) * (q : ℝ)) := add_le_add hhalf happ
    _ ≤ 2 / ((q : ℝ) * ((R4 n : ℝ) + 1)) + 1 / ((q : ℝ) * ((R4 n : ℝ) + 1)) := by
        rw [h3]; linarith
    _ = 3 / ((q : ℝ) * ((R4 n : ℝ) + 1)) := by ring

lemma il_radius_bounds (n q : ℕ) (hn : 347892350976 ≤ n) (hq1 : 1 ≤ q) (hqR : q ≤ R4 n) :
    0 < GoldbachGRHArcs.radius n (4 * (R4 n + 1) ^ 3) q ∧
    GoldbachGRHArcs.radius n (4 * (R4 n + 1) ^ 3) q ≤ 1 / 24 ∧
    1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n (4 * (R4 n + 1) ^ 3) q ∧
    4 / ((q : ℝ) * ((R4 n : ℝ) + 1)) ≤ GoldbachGRHArcs.radius n (4 * (R4 n + 1) ^ 3) q := by
  have hR : 768 ≤ R4 n := by
    unfold R4
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hρ : (768 : ℝ) ≤ (R4 n : ℝ) := by exact_mod_cast hR
  have hρ4 : (R4 n : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast R4_pow_le n
  have hν4 : (n : ℝ) ≤ ((R4 n : ℝ) + 1) ^ 4 := by exact_mod_cast (R4_lt_succ_pow n).le
  have hκ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hκρ : (q : ℝ) ≤ (R4 n : ℝ) := by exact_mod_cast hqR
  have hρ0 : (0 : ℝ) < (R4 n : ℝ) := by linarith
  have hρ1 : (0 : ℝ) < (R4 n : ℝ) + 1 := by linarith
  have hν0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (pow_pos hρ0 4) hρ4
  have hκ0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hκν : 0 < (q : ℝ) * (n : ℝ) := mul_pos hκ0 hν0
  have hH : ((4 * (R4 n + 1) ^ 3 : ℕ) : ℝ) = 4 * ((R4 n : ℝ) + 1) ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hrad_eq : GoldbachGRHArcs.radius n (4 * (R4 n + 1) ^ 3) q =
      4 * ((R4 n : ℝ) + 1) ^ 3 / ((q : ℝ) * (n : ℝ)) := by
    unfold GoldbachGRHArcs.radius
    rw [hH]
  have hcube : ((R4 n : ℝ) + 1) ^ 3 ≤ 8 * (R4 n : ℝ) ^ 3 := by
    have h1 : (R4 n : ℝ) + 1 ≤ 2 * (R4 n : ℝ) := by linarith
    calc ((R4 n : ℝ) + 1) ^ 3 ≤ (2 * (R4 n : ℝ)) ^ 3 := pow_le_pow_left₀ hρ1.le h1 3
      _ = 8 * (R4 n : ℝ) ^ 3 := by ring
  refine ⟨by rw [hrad_eq]; positivity, ?_, ?_, ?_⟩
  · rw [hrad_eq, div_le_div_iff₀ hκν (by norm_num)]
    have h1 : 768 * (R4 n : ℝ) ^ 3 ≤ (R4 n : ℝ) * (R4 n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
    have h2 : (R4 n : ℝ) * (R4 n : ℝ) ^ 3 = (R4 n : ℝ) ^ 4 := by ring
    have h3 : 1 * (n : ℝ) ≤ (q : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hκ1 hν0.le
    linarith
  · rw [hrad_eq, Nat.cast_add_one, ← mul_div_assoc, le_div_iff₀ hκν]
    have hqH : (q : ℝ) ≤ 4 * ((R4 n : ℝ) + 1) ^ 3 := by
      have h1 : (R4 n : ℝ) + 1 ≤ ((R4 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h3 : (q : ℝ) * (n : ℝ) ≤ (4 * ((R4 n : ℝ) + 1) ^ 3) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hqH hν0.le
    nlinarith [show (0 : ℝ) ≤ 4 * ((R4 n : ℝ) + 1) ^ 3 by positivity]
  · rw [hrad_eq, div_le_div_iff₀ (mul_pos hκ0 hρ1) hκν]
    have h3 : (q : ℝ) * (n : ℝ) ≤ (q : ℝ) * ((R4 n : ℝ) + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left hν4 hκ0.le
    have h4 : 4 * ((R4 n : ℝ) + 1) ^ 3 * ((q : ℝ) * ((R4 n : ℝ) + 1)) =
        4 * ((q : ℝ) * ((R4 n : ℝ) + 1) ^ 4) := by ring
    linarith

lemma il_pointwise_6 (n q a : ℕ) [NeZero q] (hcop : a.Coprime q) (t : ℝ) :
    ‖GoldbachFourthMoment.primeSum n t -
        muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 =
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q))
        (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
  have hunit : IsUnit ((a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hcop
  have ha' : (a : ℝ) / (q : ℝ) + (t - (a : ℝ) / (q : ℝ)) = t := by ring
  rw [GoldbachGRHAnalytic.shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hunit, ha']
  congr 2

set_option maxHeartbeats 400000 in
lemma il_core_6 (B : ℝ) (n q a H : ℕ) [NeZero q] (x y : ℝ) (hcop : a.Coprime q) (hxy : x ≤ y)
    (hx : -(GoldbachGRHArcs.radius n H q) ≤ x - (a : ℝ) / (q : ℝ))
    (hy : y - (a : ℝ) / (q : ℝ) ≤ GoldbachGRHArcs.radius n H q)
    (hsum : (∑ b : ZMod q,
        ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2) ≤ B) :
    (∫ t in x..y,
        ‖GoldbachFourthMoment.primeSum n t -
          muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤ B := by
  have hr : -(GoldbachGRHArcs.radius n H q) ≤ GoldbachGRHArcs.radius n H q := by linarith
  have hcont : Continuous (fun β : ℝ =>
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) := by
    have hph : ∀ k : ℕ, Continuous (fun β : ℝ => GoldbachFourthMoment.phase ((k : ℝ) * β)) := fun k => by
      unfold GoldbachFourthMoment.phase; fun_prop
    have hp : Continuous (fun β : ℝ =>
        GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β) := by
      unfold GoldbachWindow.poly
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (hph k)
    exact hp.norm.pow 2
  have h1 : (∫ t in x..y,
        ‖GoldbachFourthMoment.primeSum n t -
          muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) =
      ∫ t in x..y, ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) (t - (a : ℝ) / (q : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_congr (fun t _ => il_pointwise_6 n q a hcop t)
  have h2 : (∫ t in x..y, ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) (t - (a : ℝ) / (q : ℝ))‖ ^ 2) =
      ∫ β in (x - (a : ℝ) / (q : ℝ))..(y - (a : ℝ) / (q : ℝ)),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2 :=
    intervalIntegral.integral_comp_sub_right
      (fun β : ℝ => ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ((a : ℝ) / (q : ℝ))
  have h3 : (∫ β in (x - (a : ℝ) / (q : ℝ))..(y - (a : ℝ) / (q : ℝ)),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ≤
      ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hx (by linarith) hy
      (Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable _ _)
  have h4 : (∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ≤
      ∑ b : ZMod q, ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun b : ZMod q =>
        ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2)
      (fun b _ => intervalIntegral.integral_nonneg hr (fun _ _ => sq_nonneg _))
      (Finset.mem_univ ((a : ℕ) : ZMod q))
  linarith

lemma interval_l2_6 : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (q a : ℕ) (x y : ℝ),
    1 ≤ q → q ≤ R4 n → a.Coprime q → x ≤ y →
    (∀ t ∈ Set.Icc x y, |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((R4 n : ℝ) + 1))) →
    (∫ t in x..y,
        ‖GoldbachFourthMoment.primeSum n t -
          muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
      C * ((R4 n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hfreq⟩ := SqrtBandGRH.per_denominator_energy_l2
  refine ⟨4 * C, by positivity, 347892350976, fun n hn q a x y hq1 hqR hcop hxy hclose => ?_⟩
  have hne : NeZero q := ⟨by omega⟩
  obtain ⟨hr0, hr24, hrn, hrad_ge⟩ := il_radius_bounds n q hn hq1 hqR
  have hH : ((4 * (R4 n + 1) ^ 3 : ℕ) : ℝ) = 4 * ((R4 n : ℝ) + 1) ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hqn : q ≤ n := by
    have h1 := R4_pow_le n
    have h2 : R4 n ≤ R4 n ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hsum := hfreq n q (4 * (R4 n + 1) ^ 3) (by omega) hqn hr0 hr24 hrn
  have hxa := abs_le.mp ((hclose x ⟨le_refl x, hxy⟩).trans hrad_ge)
  have hya := abs_le.mp ((hclose y ⟨hxy, le_refl y⟩).trans hrad_ge)
  have hmain := il_core_6 _ n q a (4 * (R4 n + 1) ^ 3) x y hcop hxy hxa.1 hya.2 hsum
  calc (∫ t in x..y,
          ‖GoldbachFourthMoment.primeSum n t -
            muOverPhi q * GoldbachGRHKernel.kernel n (t - (a : ℝ) / (q : ℝ))‖ ^ 2)
      ≤ C * ((4 * (R4 n + 1) ^ 3 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 := hmain
    _ = 4 * C * ((R4 n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by rw [hH]; ring

lemma phase_eq_e (t : ℝ) : GoldbachFourthMoment.phase t = e t := by
  unfold GoldbachFourthMoment.phase e
  congr 1
  push_cast
  ring

lemma kernel_sub_expSum_one (n : ℕ) (β : ℝ) :
    GoldbachGRHKernel.kernel n β - expSum (fun _ => 1) n β = 1 := by
  rw [GoldbachGRHKernel.kernel_eq_sum]
  unfold expSum
  have hI : Ico 1 (n + 1) = Icc 1 n := by ext k; simp only [mem_Ico, mem_Icc]; omega
  have h1 : ∑ k ∈ range (n + 1), GoldbachFourthMoment.phase ((k : ℝ) * β) =
      1 + ∑ k ∈ Icc 1 n, e ((k : ℝ) * β) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have h0 : GoldbachFourthMoment.phase ((0 : ℕ) * β) = 1 := by
      simp [GoldbachFourthMoment.phase]
    rw [h0, hI]
    congr 1
    exact sum_congr rfl fun k _ => phase_eq_e _
  rw [h1]
  simp only [one_mul, add_sub_cancel_right]

lemma parseval_Icc (c : ℕ → ℂ) (N : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖expSum c N t‖ ^ 2) = ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  have hhaar : (∫ t in (0 : ℝ)..1, ‖expSum c N t‖ ^ 2) = ∫ t, ‖expSum c N t‖ ^ 2 ∂haar := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), haar, circle,
      integral_Ico_eq_integral_Ioc]
  rw [hhaar]
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ∀ t : ℝ, ((‖expSum c N t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, c m * (starRingEnd ℂ) (c n) *
        e ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [hnorm_sq, expSum, map_sum, Finset.sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, Fourier.conj_e]
    have hmul : e ((m : ℝ) * t) * e (-((n : ℝ) * t)) = e ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    calc c m * e ((m : ℝ) * t) * ((starRingEnd ℂ) (c n) * e (-((n : ℝ) * t)))
        = c m * (starRingEnd ℂ) (c n) * (e ((m : ℝ) * t) * e (-((n : ℝ) * t))) := by ring
      _ = c m * (starRingEnd ℂ) (c n) * e ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by rw [hmul]
  have hC : ((∫ t, ‖expSum c N t‖ ^ 2 ∂haar : ℝ) : ℂ) =
      ((∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hofR : ((∫ t, ‖expSum c N t‖ ^ 2 ∂haar : ℝ) : ℂ) =
        ∫ t, ((‖expSum c N t‖ ^ 2 : ℝ) : ℂ) ∂haar :=
      (Complex.ofRealCLM.integral_comp_comm
        (LinnikAssembly.integrable_haar_real ((LinnikAssembly.continuous_expSum c N).norm.pow 2))).symm
    rw [hofR]
    simp_rw [hre]
    rw [LinnikAssembly.integral_sum_sum_e (Icc 1 N) (Icc 1 N)
      (fun m n => c m * (starRingEnd ℂ) (c n)) (fun m n => (m : ℤ) - (n : ℤ))]
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun m hm => ?_
    have hterm : ∀ n ∈ Icc 1 N,
        (if (m : ℤ) - (n : ℤ) = 0 then c m * (starRingEnd ℂ) (c n) else 0) =
          if n = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro n _
      by_cases hnm : n = m
      · subst hnm
        simp [hnorm_sq]
      · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hne, hnm]
    rw [sum_congr rfl hterm, sum_ite_eq' (Icc 1 N) m]
    simp only [hm, ↓reduceIte]
  exact Complex.ofReal_injective hC

lemma kernel_l2 (n : ℕ) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖GoldbachGRHKernel.kernel n (t - c)‖ ^ 2) = (n : ℝ) + 1 := by
  have hshift : ∀ t : ℝ, ‖GoldbachGRHKernel.kernel n (t - c)‖ ^ 2 =
      ‖expSum (fun k => e (-(k : ℝ) * c)) (n + 1) t‖ ^ 2 := by
    intro t
    have hker : GoldbachGRHKernel.kernel n (t - c) =
        e (-(t - c)) * expSum (fun k => e (-(k : ℝ) * c)) (n + 1) t := by
      rw [GoldbachGRHKernel.kernel_eq_sum]
      unfold expSum
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _
        have hph : GoldbachFourthMoment.phase ((k : ℝ) * (t - c)) = e ((k : ℝ) * (t - c)) :=
          phase_eq_e _
        rw [hph]
        unfold e
        rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    rw [hker, norm_mul, Exc.norm_e, one_mul]
  simp_rw [hshift]
  rw [parseval_Icc]
  have h1 : ∀ k ∈ Icc 1 (n + 1), ‖e (-(k : ℝ) * c)‖ ^ 2 = (1 : ℝ) := fun k _ => by
    rw [Exc.norm_e, one_pow]
  rw [sum_congr rfl h1, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma primeSum_diff_S_l2 (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (0 : ℝ)..1, ‖expSum vM N t - GoldbachFourthMoment.primeSum N t‖ ^ 2) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  let d : ℕ → ℂ := fun k => vM k - ((GoldbachFourthMoment.primeWeight k : ℝ) : ℂ)
  have hI : Ico 1 (N + 1) = Icc 1 N := by ext k; simp only [mem_Ico, mem_Icc]; omega
  have heq : ∀ t : ℝ, expSum vM N t - GoldbachFourthMoment.primeSum N t = expSum d N t := by
    intro t
    unfold expSum GoldbachFourthMoment.primeSum d
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
    have h0 : GoldbachFourthMoment.primeWeight 0 = 0 := by
      unfold GoldbachFourthMoment.primeWeight; simp [Nat.not_prime_zero]
    rw [h0, Complex.ofReal_zero, zero_mul, zero_add]
    change ∑ m ∈ Icc 1 N, vM m * e ((m : ℝ) * t) -
        ∑ k ∈ Ico 1 (N + 1), ((GoldbachFourthMoment.primeWeight k : ℝ) : ℂ) *
          GoldbachFourthMoment.phase ((k : ℝ) * t) = _
    rw [hI, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [phase_eq_e, sub_mul]
  simp_rw [heq]
  rw [parseval_Icc]
  have hbound : ∑ k ∈ Icc 1 N, ‖d k‖ ^ 2 ≤
      Real.log (N : ℝ) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
    have hpsi : Chebyshev.psi (N : ℝ) = ∑ k ∈ Icc 1 N, ArithmeticFunction.vonMangoldt k := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
      rfl
    have htheta : Chebyshev.theta (N : ℝ) = ∑ k ∈ Icc 1 N, GoldbachFourthMoment.primeWeight k := by
      unfold Chebyshev.theta GoldbachFourthMoment.primeWeight
      rw [Nat.floor_natCast, Finset.sum_filter]
      rfl
    rw [hpsi, htheta, ← sum_sub_distrib, Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
    have hdk : d k = ((ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k : ℝ) : ℂ) := by
      simp [d, vM]
    rw [hdk, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k := by
      unfold GoldbachFourthMoment.primeWeight
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; linarith
      · linarith [ArithmeticFunction.vonMangoldt_nonneg (n := k)]
    have hle : ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k ≤ Real.log (N : ℝ) := by
      unfold GoldbachFourthMoment.primeWeight
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
        exact Real.log_natCast_nonneg N
      · rw [sub_zero]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hk1) (Nat.cast_le.mpr hkN))
    rw [abs_of_nonneg hnn, sq]
    exact mul_le_mul_of_nonneg_right hle hnn
  have hcheb := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  calc ∑ k ∈ Icc 1 N, ‖d k‖ ^ 2
      ≤ Real.log (N : ℝ) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := hbound
    _ ≤ Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlog
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring

lemma continuous_primeSum (N : ℕ) : Continuous (fun t : ℝ => GoldbachFourthMoment.primeSum N t) := by
  unfold GoldbachFourthMoment.primeSum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  unfold GoldbachFourthMoment.phase
  fun_prop

lemma continuous_kernel_sub (N : ℕ) (c : ℝ) :
    Continuous (fun t : ℝ => GoldbachGRHKernel.kernel N (t - c)) := by
  have h : (fun t : ℝ => GoldbachGRHKernel.kernel N (t - c)) =
      fun t : ℝ => ∑ j ∈ range (N + 1), GoldbachFourthMoment.phase ((j : ℝ) * (t - c)) := by
    funext t; exact GoldbachGRHKernel.kernel_eq_sum N _
  rw [h]
  refine continuous_finsetSum _ fun j _ => ?_
  unfold GoldbachFourthMoment.phase
  fun_prop

set_option maxHeartbeats 400000 in
lemma outside_cell_bound {X k : ℕ} {Cl2 Cm : ℝ} (hCm : 0 < Cm)
    (hX2 : 2 ≤ X) (hQR : 6 * Q1 X ≤ R4 (Y X) + 1) (hk_lt : k < 2 ^ halfLen (Y X))
    (hl2_at : ∀ q a : ℕ, 1 ≤ q → q ≤ R4 (Y X) → a.Coprime q →
      (∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ halfLen (Y X)) (((k : ℝ) + 1) / (2 : ℝ) ^ halfLen (Y X)),
        |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((R4 (Y X) : ℝ) + 1))) →
      (∫ t in ((k : ℝ) / (2 : ℝ) ^ halfLen (Y X))..(((k : ℝ) + 1) / (2 : ℝ) ^ halfLen (Y X)),
          ‖GoldbachFourthMoment.primeSum (Y X) t -
            muOverPhi q * GoldbachGRHKernel.kernel (Y X) (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
        Cl2 * ((R4 (Y X) : ℝ) + 1) ^ 3 * Real.log (Y X : ℝ) ^ 4)
    (hMod : ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
      (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        Cm * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q))) :
    let N := Y X
    let m := halfLen N
    let M_err : ℝ := Cm * weightBound (Q1 X) *
      ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 N : ℝ)) * (1 + Real.log (R4 N : ℝ))) + 1
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
      3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) +
      3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
      3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m) := by
  intro N m M_err
  have hN1 : 1 ≤ N := by dsimp [N, Y]; omega
  have hQ1_1 : 1 ≤ Q1 X := Q1_pos (by omega)
  have hM_err0 : 0 ≤ M_err := by
    have : 0 ≤ Real.log (R4 N : ℝ) := Real.log_natCast_nonneg _
    have : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
    dsimp only [M_err]; positivity
  obtain ⟨q, a, hq1, hqR, haq, hcop, hclose⟩ := centres6 hN1 hk_lt
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hxy : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ1_0 : (0 : ℝ) < (Q1 X : ℝ) := by exact_mod_cast hQ1_1
  have hclose4 : ∀ t ∈ cell m k, |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((R4 N : ℝ) + 1)) := by
    intro t ht
    exact (hclose t ht).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hl2_k := hl2_at q a hq1 hqR hcop hclose4
  have hβ_mod : ∀ t ∈ cell m k, |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q1 X : ℝ)) := by
    intro t ht
    refine (hclose t ht).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (6 : ℝ) * (Q1 X : ℝ) ≤ (R4 N : ℝ) + 1 := by exact_mod_cast hQR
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
    have hqRR : (q : ℝ) ≤ (R4 N : ℝ) := by exact_mod_cast hqR
    have hQdiv : (Q1 X : ℝ) / (q : ℝ) ≤ (Q1 X : ℝ) := div_le_self (by positivity) hq1R
    have hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (R4 N : ℝ) := by gcongr
    have hlog0 : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_natCast_nonneg q]
    have hinner_le : (Q1 X : ℝ) / (q : ℝ) + ((Q1 X : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
        (Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 N : ℝ)) * (1 + Real.log (R4 N : ℝ)) := by gcongr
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
        3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) :=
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
        3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hl2_k (by norm_num)
    have hE2_3 : 3 * (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), E2 t) ≤
        3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hE2_int (by norm_num)
    linarith

set_option maxHeartbeats 400000 in
theorem outside_mass6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    mass (bad6 (Y X)) (F1 X) ≤ ε * (Y X : ℝ) := by
  intro ε hε
  obtain ⟨Ch, hCh, m₀, hhit⟩ := hitCells_card_le
  obtain ⟨Cl2, hCl2, Nl2, hl2⟩ := interval_l2_6
  obtain ⟨Cm, hCm, hMod⟩ := modelMajorArcBoundSharp
  have hgap1 : (0 : ℝ) < (rate6 - 1 / 2) / 2 := by norm_num [rate6]
  have hlog_l2 : ∀ᶠ X : ℕ in atTop,
      (2 : ℝ) * (3 * (Ch * ((Y X : ℝ) ^ ((1 - rate6) / 2)) *
          (Cl2 * ((R4 (Y X) : ℝ) + 1) ^ 3 * Real.log (Y X : ℝ) ^ 4))) ≤ (ε / 4) * (Y X : ℝ) := by
    have ho := isLittleO_log_rpow_rpow_atTop (4 : ℝ) hgap1
    have htend := (ho.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Y6))
    have hcpos : 0 < (ε / 4) / (6 * Ch * Cl2 * 8) := by positivity
    filter_upwards [htend.eventually_lt_const hcpos, tendsto_Y6.eventually_ge_atTop 16] with X hlt hY16
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hR1 : 1 ≤ R4 (Y X) := R4_pos (by omega)
    have hR4 : (R4 (Y X) : ℝ) ^ 4 ≤ (Y X : ℝ) := by exact_mod_cast R4_pow_le (Y X)
    have hR_le : (R4 (Y X) : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow4 : ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (Y X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
      have h1 : (R4 (Y X) : ℝ) ^ 4 ≤ ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [hpow4]; exact hR4
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    have hRsucc : ((R4 (Y X) : ℝ) + 1) ^ 3 ≤ 8 * (Y X : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (R4 (Y X) : ℝ) + 1 ≤ 2 * (Y X : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 : (1 : ℝ) ≤ (R4 (Y X) : ℝ) := by exact_mod_cast hR1
        linarith
      calc ((R4 (Y X) : ℝ) + 1) ^ 3 ≤ (2 * (Y X : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = 8 * ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by ring
        _ = 8 * (Y X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hlog_bound : Real.log (Y X : ℝ) ^ 4 ≤
        ((ε / 4) / (6 * Ch * Cl2 * 8)) * (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2) := by
      have hpos : 0 < (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2) := Real.rpow_pos_of_pos hY0 _
      have hlt' : Real.log (Y X : ℝ) ^ (4 : ℝ) / (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2) <
          (ε / 4) / (6 * Ch * Cl2 * 8) := hlt
      rw [show Real.log (Y X : ℝ) ^ (4 : ℝ) = Real.log (Y X : ℝ) ^ (4 : ℕ) by
        exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 4] at hlt'
      exact (div_lt_iff₀ hpos).1 hlt' |>.le
    have hpow_comb : (Y X : ℝ) ^ ((1 - rate6) / 2) * (Y X : ℝ) ^ (3 / 4 : ℝ) *
        (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2) = (Y X : ℝ) := by
      rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
      have hexp : (1 - rate6) / 2 + 3 / 4 + (rate6 - 1 / 2) / 2 = 1 := by ring
      rw [hexp, Real.rpow_one]
    calc 2 * (3 * (Ch * (Y X : ℝ) ^ ((1 - rate6) / 2) *
            (Cl2 * ((R4 (Y X) : ℝ) + 1) ^ 3 * Real.log (Y X : ℝ) ^ 4)))
        ≤ 2 * (3 * (Ch * (Y X : ℝ) ^ ((1 - rate6) / 2) *
            (Cl2 * (8 * (Y X : ℝ) ^ (3 / 4 : ℝ)) *
              (((ε / 4) / (6 * Ch * Cl2 * 8)) * (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2))))) := by
          gcongr
      _ = (ε / 4) * ((Y X : ℝ) ^ ((1 - rate6) / 2) * (Y X : ℝ) ^ (3 / 4 : ℝ) *
            (Y X : ℝ) ^ ((rate6 - 1 / 2) / 2)) := by
          field_simp [hCh.ne', hCl2.ne']
          ring
      _ = (ε / 4) * (Y X : ℝ) := by rw [hpow_comb]
  have hmdl_big : ∀ᶠ X : ℕ in atTop,
      6 * Ch * (Y X : ℝ) ^ ((1 - rate6) / 2) * (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((Y X : ℝ) + 1) ≤
        (ε / 4) * (Y X : ℝ) := by
    have hexp : (0 : ℝ) < 3 / 10 - (1 - rate6) / 2 := by norm_num [rate6]
    have htend : Tendsto (fun X : ℕ => (x X) ^ (3 / 10 - (1 - rate6) / 2)) atTop atTop :=
      (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop (96 * Ch * (2 : ℝ) ^ ((1 - rate6) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) / (ε / 4)),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
      eventually_ge_atTop 2] with X hbig hQ2 hX2
    have hx0 : (0 : ℝ) < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
    have hYeq : (Y X : ℝ) = 2 * x X := by unfold Y x; push_cast; ring
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by rw [hYeq]; positivity
    have hQlo : x X ^ (1 / 5 : ℝ) / 2 ≤ (Q1 X : ℝ) := by
      have h1 := Q1_gt_sub_one X
      have h2 : (2 : ℝ) ≤ x X ^ (1 / 5 : ℝ) := hQ2
      linarith
    have hQpos : (0 : ℝ) < (Q1 X : ℝ) := lt_of_lt_of_le (by positivity) hQlo
    have hQpow : x X ^ (3 / 10 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (Q1 X : ℝ) ^ (3 / 2 : ℝ) := by
      calc x X ^ (3 / 10 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)
          = (x X ^ (1 / 5 : ℝ) / 2) ^ (3 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le]
            norm_num
        _ ≤ (Q1 X : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hQlo (by norm_num)
    have hinv : 4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (2 : ℝ) ^ (3 / 2 : ℝ) / x X ^ (3 / 10 : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hQpos _) (Real.rpow_pos_of_pos hx0 _)]
      have h1 := mul_le_mul_of_nonneg_left hQpow (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (3 / 2 : ℝ))
      have h2 : 4 * (2 : ℝ) ^ (3 / 2 : ℝ) * (x X ^ (3 / 10 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) =
          4 * x X ^ (3 / 10 : ℝ) := by
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [this]
      linarith
    have hY1 : (Y X : ℝ) + 1 ≤ 2 * (Y X : ℝ) := by
      have : (1 : ℝ) ≤ (Y X : ℝ) := by rw [hYeq]; unfold x; exact_mod_cast (show 1 ≤ 2 * X by omega)
      linarith
    have hYpow : (Y X : ℝ) ^ ((1 - rate6) / 2) = (2 : ℝ) ^ ((1 - rate6) / 2) * x X ^ ((1 - rate6) / 2) := by
      rw [hYeq, Real.mul_rpow (by norm_num) hx0.le]
    have hratio : x X ^ ((1 - rate6) / 2) / x X ^ (3 / 10 : ℝ) =
        1 / x X ^ (3 / 10 - (1 - rate6) / 2) := by
      rw [one_div, ← Real.rpow_neg hx0.le, ← Real.rpow_sub hx0]
      congr 1; ring
    have hcoef_le : 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) /
        x X ^ (3 / 10 - (1 - rate6) / 2) ≤ ε / 4 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
      have hbig' := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 4)).1 hbig
      linarith [show 0 ≤ 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) by positivity]
    calc 6 * Ch * (Y X : ℝ) ^ ((1 - rate6) / 2) * (4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((Y X : ℝ) + 1)
        ≤ 6 * Ch * ((2 : ℝ) ^ ((1 - rate6) / 2) * x X ^ ((1 - rate6) / 2)) *
            (4 * (2 : ℝ) ^ (3 / 2 : ℝ) / x X ^ (3 / 10 : ℝ)) * (2 * (Y X : ℝ)) := by
          rw [hYpow]
          gcongr
      _ = 48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) *
            (x X ^ ((1 - rate6) / 2) / x X ^ (3 / 10 : ℝ)) * (Y X : ℝ) := by ring
      _ = (48 * Ch * (2 : ℝ) ^ ((1 - rate6) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) /
            x X ^ (3 / 10 - (1 - rate6) / 2)) * (Y X : ℝ) := by rw [hratio]; ring
      _ ≤ (ε / 4) * (Y X : ℝ) := mul_le_mul_of_nonneg_right hcoef_le hY0.le
  have hmod_err : ∀ᶠ X : ℕ in atTop,
      6 * (Cm * weightBound (Q1 X) *
          ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ))) + 1) ^ 2 ≤
        (ε / 4) * (Y X : ℝ) := by
    have ho := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    have htend := ho.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)
    have hK : (0 : ℝ) < Real.sqrt ((ε / 4) / 6) / (60 * Cm + 1) := by positivity
    filter_upwards [htend.eventually_lt_const hK, tendsto_Y6.eventually_ge_atTop 16,
      eventually_ge_atTop 2] with X hlt hY16 hX2
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hY1 : (1 : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast (show 1 ≤ Y X by omega)
    have hlogY1 : 1 ≤ Real.log (Y X : ℝ) := by
      have : (Real.exp 1 : ℝ) ≤ (Y X : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (16 : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast hY16
        linarith
      exact (Real.le_log_iff_exp_le hY0).2 this
    have hR4 : (R4 (Y X) : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow4 : ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (Y X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
      have h1 : (R4 (Y X) : ℝ) ^ 4 ≤ ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [hpow4]; exact_mod_cast R4_pow_le (Y X)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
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
    have hlogR : 1 + Real.log (R4 (Y X) : ℝ) ≤ 2 * Real.log (Y X : ℝ) := by
      have hR1 : (1 : ℝ) ≤ (R4 (Y X) : ℝ) := by exact_mod_cast R4_pos (by omega)
      have hRY : (R4 (Y X) : ℝ) ≤ (Y X : ℝ) := by
        have h1 := R4_pow_le (Y X)
        have h2 : R4 (Y X) ≤ R4 (Y X) ^ 4 := Nat.le_self_pow (by norm_num) _
        exact_mod_cast h2.trans h1
      linarith [Real.log_le_log (by linarith) hRY]
    have hY4 : (1 : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have hinner : Cm * weightBound (Q1 X) *
        ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ))) + 1 ≤
        (60 * Cm + 1) * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) ^ 3 := by
      have h1 : (Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ)) ≤
          5 * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) := by
        have hsum : (Q1 X : ℝ) + (R4 (Y X) : ℝ) ≤ 2 * (Y X : ℝ) ^ (1 / 4 : ℝ) := by linarith
        have hmul : ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ)) ≤
            (2 * (Y X : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.log (Y X : ℝ)) :=
          mul_le_mul hsum hlogR (by positivity) (by positivity)
        have hql : (Q1 X : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ) := by
          nlinarith [hQ_le_R, hlogY1, hY4]
        linarith
      have hprod : Cm * weightBound (Q1 X) *
          ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ))) ≤
          Cm * (12 * Real.log (Y X : ℝ) ^ 2) * (5 * (Y X : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y X : ℝ)) := by
        have hnn1 : 0 ≤ weightBound (Q1 X) := by unfold weightBound; positivity
        have hnn2 : 0 ≤ (Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ)) := by
          have : 0 ≤ Real.log (R4 (Y X) : ℝ) := Real.log_natCast_nonneg _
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
        ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 (Y X) : ℝ)) * (1 + Real.log (R4 (Y X) : ℝ))) + 1 := by
      have : 0 ≤ Real.log (R4 (Y X) : ℝ) := Real.log_natCast_nonneg _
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
  have h6Q_le_R : ∀ᶠ X : ℕ in atTop, 6 * Q1 X ≤ R4 (Y X) + 1 := by
    have htend : Tendsto (fun X : ℕ => x X ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop 6, eventually_ge_atTop 1] with X h6 hX1
    have hx0 : (0 : ℝ) < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
    have h1 : 6 * (Q1 X : ℝ) ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := by
      have hYge : x X ≤ (Y X : ℝ) := by unfold Y x; push_cast; linarith
      calc 6 * (Q1 X : ℝ) ≤ 6 * x X ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left (Q1_le X) (by norm_num)
        _ ≤ x X ^ (1 / 20 : ℝ) * x X ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = x X ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ (Y X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx0.le hYge (by norm_num)
    have h2 : (Y X : ℝ) ^ (1 / 4 : ℝ) ≤ (R4 (Y X) : ℝ) + 1 := by
      have hpow4 : ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (Y X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hlt : ((Y X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < ((R4 (Y X) : ℝ) + 1) ^ 4 := by
        rw [hpow4]; exact_mod_cast R4_lt_succ_pow (Y X)
      exact (lt_of_pow_lt_pow_left₀ 4 (by positivity) hlt).le
    exact_mod_cast h1.trans h2
  filter_upwards [hlog_l2, hmdl_big, hmod_err, hpp_err, h6Q_le_R,
    (halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop m₀,
    tendsto_Y6.eventually_ge_atTop (max Nl2 16), eventually_ge_atTop 2]
    with X hL2 hMB hME hPP hQR hm_ge hY_ge hX2
  set N := Y X
  set m := halfLen N
  have hNl2 : Nl2 ≤ N := le_trans (le_max_left _ _) hY_ge
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hY_ge
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hY0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hQ1_1 : 1 ≤ Q1 X := Q1_pos (by omega)
  have hcard : ((hitCells m).card : ℝ) ≤ Ch * (N : ℝ) ^ ((1 - rate6) / 2) := by
    have h1 := hhit m hm_ge
    have h2 : (2 : ℝ) ^ ((1 - rate6) * (m : ℝ)) ≤ (N : ℝ) ^ ((1 - rate6) / 2) := by
      have h4 : (4 : ℝ) ^ m ≤ (N : ℝ) := four_pow_halfLen_le N hN1
      have h2m : ((2 : ℝ) ^ (m : ℝ)) ^ 2 ≤ (N : ℝ) := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
        norm_num
        exact h4
      have h2le : (2 : ℝ) ^ (m : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hpow2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
        have hsq : ((2 : ℝ) ^ (m : ℝ)) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [hpow2]; exact h2m
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      calc (2 : ℝ) ^ ((1 - rate6) * (m : ℝ))
          = ((2 : ℝ) ^ (m : ℝ)) ^ (1 - rate6) := by
            rw [← Real.rpow_mul two_pos.le, mul_comm]
        _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - rate6) :=
            Real.rpow_le_rpow (by positivity) h2le (by norm_num [rate6])
        _ = (N : ℝ) ^ ((1 - rate6) / 2) := by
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
  have hpart1 : (∫ t in bad6 N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    calc (∫ t in bad6 N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar)
        ≤ ∫ t, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar :=
          setIntegral_le_integral (LinnikAssembly.integrable_haar_real hcont_diff1)
            (Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∫ t in (0 : ℝ)..1, ‖expSum vM N t - GoldbachFourthMoment.primeSum N t‖ ^ 2 := by
          rw [haar, circle, integral_Ico_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          rfl
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := primeSum_diff_S_l2 N hN2
  -- Cover bad6 N by cells k in hitCells m
  have hcover : bad6 N ⊆ ⋃ k ∈ hitCells m, cell m k := by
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
  have hpart2_cover : (∫ t in bad6 N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
      ∑ k ∈ hitCells m,
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 := by
    calc (∫ t in bad6 N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar)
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
      ((Q1 X : ℝ) + ((Q1 X : ℝ) + (R4 N : ℝ)) * (1 + Real.log (R4 N : ℝ))) + 1
  have hcell_bound : ∀ k ∈ hitCells m,
      (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
          ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) ≤
        3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) +
        3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
        3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m) := by
    intro k hk
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hxy : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by linarith) hpow.le
    exact outside_cell_bound hCm hX2 hQR hk_lt
      (fun q a hq1 hqR hcop hcl => hl2 N hNl2 q a _ _ hq1 hqR hcop hxy hcl) hMod
  -- Sum over k ∈ hitCells m
  have hcard_le_2m : ((hitCells m).card : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : (hitCells m).card ≤ (Finset.range (2 ^ m)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  have hpart2 : (∫ t in bad6 N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) ≤
      ((hitCells m).card : ℝ) * (3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4)) +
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
        (3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) +
          3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1)) +
          3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m)) =
        ((hitCells m).card : ℝ) * (3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4)) +
        ((hitCells m).card : ℝ) * (3 * ((4 / (Q1 X : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) + 1))) +
        ((hitCells m).card : ℝ) * (3 * M_err ^ 2 * (1 / (2 : ℝ) ^ m)) := by ring
    linarith [hpart2_cover.trans hsum]
  -- Combine all four pieces
  have hmass_split : mass (bad6 N) (F1 X) ≤
      2 * (∫ t in bad6 N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) +
      2 * (∫ t in bad6 N, ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2 ∂haar) := by
    unfold mass
    have hintF1 : IntegrableOn (fun t => ‖F1 X t‖ ^ 2) (bad6 N) haar :=
      (LinnikAssembly.integrable_haar_real ((continuous_F1 X).norm.pow 2)).integrableOn
    have hint1 : IntegrableOn (fun t => 2 * ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2) (bad6 N) haar :=
      ((LinnikAssembly.integrable_haar_real hcont_diff1).const_mul 2).integrableOn
    have hint2 : IntegrableOn (fun t => 2 * ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) (bad6 N) haar :=
      ((LinnikAssembly.integrable_haar_real hcont_diff2).const_mul 2).integrableOn
    have hint12 : IntegrableOn (fun t =>
        2 * ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 +
        2 * ‖GoldbachFourthMoment.primeSum N t - Sg1 X t‖ ^ 2) (bad6 N) haar := hint1.add hint2
    have h1 := integral_mono hintF1 hint12 hF1_split
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at h1
    exact h1
  have hT1 : 2 * (∫ t in bad6 N, ‖S X t - GoldbachFourthMoment.primeSum N t‖ ^ 2 ∂haar) ≤ (ε / 4) * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hpart1 (by norm_num)).trans hPP
  have hT2 : 2 * (((hitCells m).card : ℝ) * (3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4))) ≤
      (ε / 4) * (N : ℝ) := by
    have hnn : 0 ≤ 3 * (Cl2 * ((R4 N : ℝ) + 1) ^ 3 * Real.log (N : ℝ) ^ 4) := by positivity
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

/-! ### Section 5: Model arithmetic, mixed term, and model main term for `Q1 X` -/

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
  have hexp : (0 : ℝ) < 1 / 20 - ξ fixedExponents := by rw [hξ_eq]; norm_num
  have htend : Tendsto (fun X : ℕ => x X ^ (1 / 20 - ξ fixedExponents)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have htend5 : Tendsto (fun X : ℕ => x X ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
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
  have hQlo : x X ^ (1 / 5 : ℝ) / 2 ≤ (Q1 X : ℝ) := by
    have h1 := Q1_gt_sub_one X
    have h2 : (2 : ℝ) ≤ x X ^ (1 / 5 : ℝ) := hQ2
    linarith
  have hQpos : (0 : ℝ) < (Q1 X : ℝ) := by exact_mod_cast hQ1
  have hQ4 : x X ^ (1 / 20 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (Q1 X : ℝ) ^ (1 / 4 : ℝ) := by
    calc x X ^ (1 / 20 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ)
        = (x X ^ (1 / 5 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (Q1 X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hQlo (by norm_num)
  have h1 := hsing n (Q1 X) hn heven hQ1
  have hden : 0 < (Q1 X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hQpos _
  refine h1.trans ?_
  rw [div_le_iff₀ hden]
  have hcomb : x X ^ ξ fixedExponents * x X ^ (1 / 20 - ξ fixedExponents) = x X ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hbig' : (K + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ε * x X ^ (1 / 20 - ξ fixedExponents) :=
    ((div_le_iff₀ hε).1 hbig).trans_eq (mul_comm _ _)
  have hK_le : K * (n.divisors.card : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤
      ε * x X ^ (1 / 20 : ℝ) := by
    calc K * (n.divisors.card : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)
        ≤ (K + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) * x X ^ ξ fixedExponents := by
          have h1 : K * (n.divisors.card : ℝ) ≤ (K + 1) * x X ^ ξ fixedExponents := by
            have hK1 : K ≤ K + 1 := by linarith
            exact mul_le_mul hK1 hd_le (Nat.cast_nonneg _) (by linarith)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
          linarith
      _ ≤ (ε * x X ^ (1 / 20 - ξ fixedExponents)) * x X ^ ξ fixedExponents :=
          mul_le_mul_of_nonneg_right hbig' (by positivity)
      _ = ε * (x X ^ ξ fixedExponents * x X ^ (1 / 20 - ξ fixedExponents)) := by ring
      _ = ε * x X ^ (1 / 20 : ℝ) := by rw [hcomb]
  have hQ4' : x X ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (Q1 X : ℝ) ^ (1 / 4 : ℝ) := by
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
    (h : ∀ k : ℕ, k ≤ 6 → ∀ t : Fin k → Fin (halfLen N), |v (N - powSum t)| ≤ B) :
    |signed6 (halfLen N) (fun k => tuples6 N k v)| ≤ (1 + coeff6) * ((halfLen N : ℝ) ^ 6 * B) := by
  have htu : ∀ k : ℕ, k ≤ 6 → |tuples6 N k v| ≤ (halfLen N : ℝ) ^ k * B := by
    intro k hk
    unfold tuples6
    calc |∑ t : Fin k → Fin (halfLen N), v (N - powSum t)|
        ≤ ∑ t : Fin k → Fin (halfLen N), |v (N - powSum t)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin k → Fin (halfLen N), B := sum_le_sum fun t _ => h k hk t
      _ = (halfLen N : ℝ) ^ k * B := by
          rw [sum_const, nsmul_eq_mul, LinnikAssembly.card_tuples]
  have h6 := htu 6 (by omega)
  have h5 := htu 5 (by omega)
  have hc0 : (0 : ℝ) ≤ coeff6 := by norm_num [coeff6]
  have hl0 : (0 : ℝ) ≤ (halfLen N : ℝ) := Nat.cast_nonneg _
  unfold signed6
  calc |tuples6 N 6 v - coeff6 * (halfLen N : ℝ) * tuples6 N 5 v|
      ≤ |tuples6 N 6 v| + |coeff6 * (halfLen N : ℝ) * tuples6 N 5 v| := abs_sub _ _
    _ = |tuples6 N 6 v| + coeff6 * (halfLen N : ℝ) * |tuples6 N 5 v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hl0]
    _ ≤ (halfLen N : ℝ) ^ 6 * B + coeff6 * (halfLen N : ℝ) * ((halfLen N : ℝ) ^ 5 * B) := by
        exact add_le_add h6 (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = (1 + coeff6) * ((halfLen N : ℝ) ^ 6 * B) := by ring

lemma mixed6 (H : DirichletLZerosOnLine) : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |signed6 (halfLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X))| ≤ ε * scale6 (Y X) := by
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
  have hpos : 0 ≤ (halfLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc |signed6 (halfLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X))|
      ≤ (1 + coeff6) * ((halfLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * ((halfLen (Y X) : ℝ) ^ 6 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num [coeff6]) hpos
    _ = ε * scale6 (Y X) := by unfold scale6; ring

lemma model_main6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |signed6 (halfLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)) -
      scale6 (Y X) * (2 * C₂ * signedMean6 (Y X))| ≤ ε * scale6 (Y X) := by
  intro ε hε
  obtain ⟨-, ⟨C, hC, hpartial⟩, -⟩ := lk_arithmetic_of
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨X₃, -, hX₃⟩ := ps_log_budget_of (27 / (2 * (ε / 2))) (3 / 5) 4 (by norm_num)
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (21 * (2 * |C₂| * C) / (ε / 2)) (1 / 2) 1 (by norm_num)
  filter_upwards [singularTrunc_Q1 ((ε / 2) / 3) (by positivity),
    eventually_ge_atTop (max (max X₃ X₄) 100),
    (halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1] with X hsing hX hl1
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
  have hpt : ∀ k : ℕ, k ≤ 6 → ∀ t : Fin k → Fin (halfLen (Y X)),
      |(addCount (g1 X) (g1 X) (Y X) (Y X - powSum t)).re -
        2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ (ε / 2) * (Y X : ℝ) := by
    intro k hk t
    have hps_le : (powSum t : ℝ) ≤ 6 * Real.sqrt (Y X : ℝ) := by
      have h1 : (powSum t : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ halfLen (Y X) := by
        exact_mod_cast LinnikAssembly.powSum_le t
      have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
      have h2 := two_pow_halfLen_le_sqrt (Y X) (by unfold Y; omega)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (halfLen (Y X))]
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
  have hl0 : (halfLen (Y X) : ℝ) ≠ 0 := by exact_mod_cast (show halfLen (Y X) ≠ 0 by omega)
  have hmean : scale6 (Y X) * (2 * C₂ * signedMean6 (Y X)) =
      2 * C₂ * (Y X : ℝ) * signed6 (halfLen (Y X)) (fun k => tuples6 (Y X) k localMass) := by
    simp only [scale6, signedMean6, meanSeries6, signed6]
    field_simp [hl0]
  have hid : signed6 (halfLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)) -
      scale6 (Y X) * (2 * C₂ * signedMean6 (Y X)) =
      signed6 (halfLen (Y X)) (fun k => tuples6 (Y X) k
        (fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)) := by
    rw [hmean]
    unfold signed6 pieceCount6 tuples6
    simp only [sum_sub_distrib, ← mul_sum]
    ring
  rw [hid]
  have hb := abs_signed6_tuples_le (N := Y X)
    (v := fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)
    (B := (ε / 2) * (Y X : ℝ)) hpt
  have hpos : 0 ≤ (halfLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ)) := by positivity
  calc |signed6 (halfLen (Y X)) (fun k => tuples6 (Y X) k
          (fun n => (addCount (g1 X) (g1 X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n))|
      ≤ (1 + coeff6) * ((halfLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ))) := hb
    _ ≤ 2 * ((halfLen (Y X) : ℝ) ^ 6 * ((ε / 2) * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num [coeff6]) hpos
    _ = ε * scale6 (Y X) := by unfold scale6; ring

/-! ### Section 6: Pair energy for `Q1 X` and `halfLen` -/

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
    ∀ h : ℕ, 0 < h → h ≤ 2 ^ halfLen (Y X) → Even h →
      |(subCount (f1 X) (f1 X) (Y X) h).re - (subCount vM vM (Y X) h).re +
        ((Y X : ℝ) - h) * series h| ≤ ε * Y X := by
  intro ε hε
  filter_upwards [centered_to_model_Q1 H (half_pos hε),
    singularTrunc_Q1 (ε / 2) (half_pos hε), tendsto_Y6.eventually_ge_atTop 4]
    with X hModel hSeries hY4
  intro h hh hcutoff he
  have h2le : (2 ^ halfLen (Y X) : ℕ) ≤ Y X := by
    have h1 := halfLen_pow_sq_le (Y X) (by omega)
    have h2 : 2 ^ halfLen (Y X) ≤ (2 ^ halfLen (Y X)) ^ 2 := Nat.le_self_pow (by norm_num) _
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
    (subCount (f1 X) (f1 X) (Y X) 0).re ≤ (2 * Real.log 2 + ε) * ((Y X : ℝ) * (halfLen (Y X) : ℝ)) := by
  intro ε hε hε1
  have htheta := (tendsto_natCast_atTop_atTop.comp tendsto_Y6).eventually
    (Semiprime.eventually_theta_error H (show 0 < ε / 8 by positivity))
  have hlog_sqrt : Tendsto (fun X : ℕ => 2 * Real.log (Y X : ℝ) / Real.sqrt (Y X : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h' := (h.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)).const_mul 2
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards with X
    simp only [Function.comp_apply, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hratio := log_div_halfLen_tendsto.comp tendsto_Y6
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_hl : Tendsto (fun X : ℕ => (1 : ℝ) / (halfLen (Y X) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (halfLen_tendsto.comp tendsto_Y6))
  filter_upwards [centered_to_model_Q1 H zero_lt_one, htheta,
    hlog_sqrt.eventually_lt_const (show (0 : ℝ) < ε / 8 by positivity),
    hratio.eventually_lt_const (show 2 * Real.log 2 < 2 * Real.log 2 + ε / 8 by linarith),
    hinv_hl.eventually_lt_const (show (0 : ℝ) < ε / 8 by positivity),
    tendsto_Y6.eventually_ge_atTop 4,
    (halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1]
    with X hcent hth hls hrat hinv hY4 hl1
  have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hl0 : (0 : ℝ) < (halfLen (Y X) : ℝ) := by exact_mod_cast hl1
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
  have hth_le : Chebyshev.theta (Y X : ℝ) ≤ (1 + ε / 8) * (Y X : ℝ) := by
    change |Chebyshev.theta (Y X : ℝ) - (Y X : ℝ)| ≤ (ε / 8) * (Y X : ℝ) at hth
    have := (abs_le.1 hth).2
    linarith
  have hsqrt_le : 2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ≤ (ε / 8) * (Y X : ℝ) := by
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 hY0)).1 hls
    have h2 := mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg (Y X : ℝ))
    have hsq := Real.mul_self_sqrt hY0.le
    nlinarith
  have hR_le : (subCount (f1 X) (f1 X) (Y X) 0).re ≤
      (1 + ε / 4) * (Y X : ℝ) * Real.log (Y X : ℝ) + (Y X : ℝ) := by
    have h1 := (abs_le.1 hc0).2
    have h2 : (subCount vM vM (Y X) 0).re ≤ (1 + ε / 4) * (Y X : ℝ) * Real.log (Y X : ℝ) := by
      calc (subCount vM vM (Y X) 0).re
          ≤ Real.log (Y X : ℝ) * ((1 + ε / 8) * (Y X : ℝ) + (ε / 8) * (Y X : ℝ)) :=
            hv_le.trans (mul_le_mul_of_nonneg_left (by linarith) hlogY.le)
        _ = (1 + ε / 4) * (Y X : ℝ) * Real.log (Y X : ℝ) := by ring
    nlinarith [mul_nonneg hY0.le hsel0]
  have hrat' : Real.log (Y X : ℝ) ≤ (2 * Real.log 2 + ε / 8) * (halfLen (Y X) : ℝ) :=
    (div_lt_iff₀ hl0).1 hrat |>.le
  have hinv' : (1 : ℝ) ≤ (ε / 8) * (halfLen (Y X) : ℝ) := by
    have := (div_lt_iff₀ hl0).1 hinv
    linarith
  have hlog2_lt : 2 * Real.log 2 < 2 := by
    have := Real.log_two_lt_d9; linarith
  have hfinal_coef : (1 + ε / 4) * (2 * Real.log 2 + ε / 8) + ε / 8 ≤ 2 * Real.log 2 + ε := by
    nlinarith
  calc (subCount (f1 X) (f1 X) (Y X) 0).re
      ≤ (1 + ε / 4) * (Y X : ℝ) * ((2 * Real.log 2 + ε / 8) * (halfLen (Y X) : ℝ)) +
          (Y X : ℝ) * ((ε / 8) * (halfLen (Y X) : ℝ)) := by
        have h1 : (1 + ε / 4) * (Y X : ℝ) * Real.log (Y X : ℝ) ≤
            (1 + ε / 4) * (Y X : ℝ) * ((2 * Real.log 2 + ε / 8) * (halfLen (Y X) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat' (by positivity)
        have h2 : (Y X : ℝ) ≤ (Y X : ℝ) * ((ε / 8) * (halfLen (Y X) : ℝ)) := by nlinarith
        linarith
    _ = ((1 + ε / 4) * (2 * Real.log 2 + ε / 8) + ε / 8) * ((Y X : ℝ) * (halfLen (Y X) : ℝ)) := by ring
    _ ≤ (2 * Real.log 2 + ε) * ((Y X : ℝ) * (halfLen (Y X) : ℝ)) :=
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
    let l := halfLen (Y X)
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
  have hsmall_shift : ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ 2 ^ halfLen (Y X) → (h : ℝ) ≤ δ * (Y X : ℝ) := by
    have htend : Tendsto (fun X : ℕ => Real.sqrt (Y X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)
    filter_upwards [htend.eventually_ge_atTop (1 / δ), tendsto_Y6.eventually_ge_atTop 1] with X hsq hY1
    intro h hh
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast hY1
    have h1 : (h : ℝ) ≤ Real.sqrt (Y X : ℝ) :=
      (Nat.cast_le.mpr hh).trans (by simpa using two_pow_halfLen_le_sqrt (Y X) hY1)
    have h2 : 1 ≤ δ * Real.sqrt (Y X : ℝ) := (div_le_iff₀ hδ).1 hsq |>.trans_eq (mul_comm _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Y X : ℝ))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hY0.le] at h3
    exact h1.trans h3
  have hpower : ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ (ε / 4) * (Y X : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    filter_upwards [(ho.comp (tendsto_natCast_atTop_atTop.comp tendsto_Y6)).eventually_lt_const
      (show (0 : ℝ) < (ε / 4) / 4 by positivity), tendsto_Y6.eventually_ge_atTop 2] with X hlt hY2
    have hY0 : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
    have hlt' : Real.log (Y X : ℝ) ^ (2 : ℝ) / (Y X : ℝ) ^ (1 / 2 : ℝ) < (ε / 4) / 4 := hlt
    rw [show Real.log (Y X : ℝ) ^ (2 : ℝ) = Real.log (Y X : ℝ) ^ (2 : ℕ) by
      exact_mod_cast Real.rpow_natCast (Real.log (Y X : ℝ)) 2, ← Real.sqrt_eq_rpow] at hlt'
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 hY0)).1 hlt'
    have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt (Y X : ℝ))
    have hsq := Real.mul_self_sqrt hY0.le
    nlinarith
  have hdiag_lim := diagonal_Q1_le H (min (ε / 4) (1 / 4)) (lt_min (by positivity) (by norm_num))
    ((min_le_right _ _).trans (by norm_num))
  filter_upwards [(halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
    tendsto_Y6.eventually_ge_atTop 1, hdiag_lim,
    centering_Q1 H (ε / 4) (by positivity),
    tendsto_Y6.eventually (Linnik5Pairs.weighted_overlap_of_pairBound harith Hpb hδ),
    hsmall_shift, hpower] with X hℓ hY hdiag hcent hweighted hshift hpow
  let l := halfLen (Y X)
  let S := Icc 1 l
  let R := fun h => (subCount (f1 X) (f1 X) (Y X) h).re
  have hl : 0 < l := hℓ
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hYR : 0 < (Y X : ℝ) := Nat.cast_pos.mpr hY
  have hdiag' : R 0 ≤ (2 * Real.log 2 + ε / 4) * ((Y X : ℝ) * (l : ℝ)) := by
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
  have hDiagSum : (∑ _ν ∈ S, R 0) ≤ (l : ℝ) ^ 2 * (2 * Real.log 2 + ε / 4) * (Y X : ℝ) := calc
    _ = (l : ℝ) * R 0 := by simp [S, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (l : ℝ) * ((2 * Real.log 2 + ε / 4) * ((Y X : ℝ) * l)) :=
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
  calc _ ≤ (l : ℝ) ^ 2 * (2 * Real.log 2 + ε / 4) * Y X + (l : ℝ) ^ 2 * (κ * K + ε / 2) * Y X := by
        exact add_le_add hDiagSum hOffSum
    _ = (l : ℝ) ^ 2 * (((2 * Real.log 2 + ε / 4) + (κ * K + ε / 2)) * (Y X : ℝ)) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ hYR.le) (sq_nonneg _)
        have hconst : pairConstant6 = 2 * Real.log 2 + (selbergCs - 1) * K := by
          unfold pairConstant6 K; ring
        rw [hconst]
        dsimp [κ]
        nlinarith only [hδK]

/-! ### Section 7: Mod-105 certificate and signed series lower bound -/

theorem jointW6_check : (List.range 105).all (fun r =>
    decide (6 * LkG.jointW 5 r + 32124186 ≤ LkG.jointW 6 r)) = true := by
  decide +kernel

lemma jointW6_le (r : ℕ) (hr : r < 105) :
    6 * LkG.jointW 5 r + 32124186 ≤ LkG.jointW 6 r := by
  have h := jointW6_check
  rw [List.all_eq_true] at h
  have := h r (List.mem_range.mpr hr)
  simpa using this

lemma joint6_eq (n : ℕ) : joint6 n =
    ((LkG.jointW 6 (Nat.mod n 105) : ℝ) - 6 * (LkG.jointW 5 (Nat.mod n 105) : ℝ)) / 44789760 := by
  unfold joint6
  rw [LkG.divisors_105]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have e1 := LkG.orbit_d_eq (d := 1) (o := 1) (by norm_num) (by norm_num) LkG.ord_1
  have e3 := LkG.orbit_d_eq (d := 3) (o := 2) (by norm_num) (by norm_num) LkG.ord_3
  have e5 := LkG.orbit_d_eq (d := 5) (o := 4) (by norm_num) (by norm_num) LkG.ord_5
  have e7 := LkG.orbit_d_eq (d := 7) (o := 3) (by norm_num) (by norm_num) LkG.ord_7
  have e15 := LkG.orbit_d_eq (d := 15) (o := 4) (by norm_num) (by norm_num) LkG.ord_15
  have e21 := LkG.orbit_d_eq (d := 21) (o := 6) (by norm_num) (by norm_num) LkG.ord_21
  have e35 := LkG.orbit_d_eq (d := 35) (o := 12) (by norm_num) (by norm_num) LkG.ord_35
  have e105 := LkG.orbit_d_eq (d := 105) (o := 12) (by norm_num) (by norm_num) LkG.ord_105
  simp only [e1, e3, e5, e7, e15, e21, e35, e105, LkG.hWeight_1', LkG.hWeight_3, LkG.hWeight_5,
    LkG.hWeight_7, LkG.hWeight_15, LkG.hWeight_21, LkG.hWeight_35, LkG.hWeight_105]
  unfold LkG.jointW coeff6
  have hmeq : ∀ a b : ℕ, HMod.hMod a b = Nat.mod a b := fun _ _ => rfl
  simp only [hmeq]
  push_cast
  ring

lemma mod105_6 (n : ℕ) : jointMin6 ≤ joint6 n := by
  rw [joint6_eq, jointMin6]
  have h := jointW6_le (Nat.mod n 105) (Nat.mod_lt _ (by norm_num))
  have h' : (6 * LkG.jointW 5 (Nat.mod n 105) + 32124186 : ℝ) ≤ LkG.jointW 6 (Nat.mod n 105) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

lemma series_tail6 (D : Finset ℕ) (_hD : ∀ d ∈ D, eligible d) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let rem := meanSeries6 N k - ∑ d ∈ D, hWeight d * residueProb (halfLen N) k d N
      0 ≤ rem ∧ rem ≤ sigma - (∑ d ∈ D, orderTerm d) + ε := by
  have ha := lk_arithmetic_of
  have hs := lk_order_sum_of
  obtain ⟨C, hC, hCb⟩ := ha.2.1
  obtain ⟨j, hj⟩ := exists_nat_gt (16 * C / ε)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < 16 * C / ε := by positivity
    exact_mod_cast this.trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  set K : ℝ := 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε by positivity]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hE1 : ∀ᶠ N : ℕ in atTop, 1 + 8 * C * (1 + Real.log K) / ε ≤ (halfLen N : ℝ) := by
    filter_upwards [halfLen_tendsto.eventually_ge_atTop ⌈1 + 8 * C * (1 + Real.log K) / ε⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hE2 : ∀ᶠ N : ℕ in atTop, k * 2 ^ halfLen N < N := by
    have htend : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_gt_atTop (k : ℝ), eventually_ge_atTop 1] with N hsq hN1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h1 := two_pow_halfLen_le_sqrt N hN1
    have h2 : (k : ℝ) * (2 : ℝ) ^ halfLen N < (N : ℝ) := by
      have h3 := mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.2 hN0)
      rw [Real.mul_self_sqrt hN0.le] at h3
      have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      linarith
    exact_mod_cast h2
  have hE3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ 2 * (halfLen N : ℝ) := by
    have hlt : 2 * Real.log 2 < 2 := by have := Real.log_two_lt_d9; linarith
    filter_upwards [log_div_halfLen_tendsto.eventually (gt_mem_nhds hlt),
      halfLen_tendsto.eventually_ge_atTop 1] with N h h1
    have hl0 : (0 : ℝ) < (halfLen N : ℝ) := by exact_mod_cast h1
    exact ((div_lt_iff₀ hl0).1 h).le
  filter_upwards [hE1, hE2, hE3] with N h1 h2 h3 _hEven
  dsimp only
  set l := halfLen N with hl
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
  have hmean : meanSeries6 N k * (l : ℝ) ^ k =
      (∑ d ∈ D, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      (∑ d ∈ S, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      ∑ t : Fin k → Fin l, R t := by
    unfold meanSeries6 tuples6
    rw [← hl, div_mul_cancel₀ _ hlk.ne']
    rw [sum_congr rfl (fun t _ => hsplit t), sum_add_distrib, sum_add_distrib, sum_mul, sum_mul]
    congr 2
    · rw [sum_comm]; refine sum_congr rfl fun d _ => by rw [mul_assoc, hrp, mul_sum]
    · rw [sum_comm]; refine sum_congr rfl fun d _ => by rw [mul_assoc, hrp, mul_sum]
  have hrem : meanSeries6 N k - ∑ d ∈ D, hWeight d * residueProb l k d N =
      ∑ d ∈ S, hWeight d * residueProb l k d N + (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k := by
    have e : (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k =
        meanSeries6 N k - ∑ d ∈ D, hWeight d * residueProb l k d N -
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
    have := hs.1.sum_le_tsum (S ∪ D) (fun d _ => LinnikPairs.orderTerm_nonneg d)
    rw [sum_union hdisj] at this
    unfold sigma; linarith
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
    have hCj : 2 * (C / j) ≤ ε / 8 := by
      have := (div_lt_iff₀ hε).1 hj
      rw [show 2 * (C / (j : ℝ)) = 2 * C / (j : ℝ) by ring, div_le_iff₀ hjR]
      linarith
    have hLN : Real.log (N : ℝ) / l ≤ 2 := (div_le_iff₀ hlR).2 h3
    have hfirst : C * (1 + Real.log K) / l ≤ ε / 8 := by
      rw [div_le_iff₀ hlR]
      have : 8 * C * (1 + Real.log K) / ε ≤ l := by linarith
      rw [div_le_iff₀ hε] at this; linarith
    calc (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d ≤ (1 / (l : ℝ)) * (C * (1 + Real.log B)) := by gcongr
      _ = C * (1 + Real.log K) / l + (C / j) * (Real.log (N : ℝ) / l) := by
          rw [hlogB]; field_simp; ring
      _ ≤ ε / 8 + (C / j) * 2 := by gcongr
      _ ≤ ε / 8 + ε / 8 := by linarith
      _ = ε / 4 := by ring
  exact ⟨by linarith, by linarith⟩

lemma signed_series6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    mainFloor6 - ε ≤ signedMean6 N := by
  intro ε hε
  have hD : ∀ d ∈ Nat.divisors 105, eligible d := fun d hd => LkG.eligible_of_dvd_105 hd
  have hsum : (∑ d ∈ Nat.divisors 105, orderTerm d) = 16 / 9 := lk_mod105_of.2.2
  have hc0 : (0 : ℝ) ≤ coeff6 := by norm_num [coeff6]
  have hc1 : coeff6 ≤ 1 := by norm_num [coeff6]
  set E : ℝ := ∑ d ∈ Nat.divisors 105, hWeight d * ((6 + 5 * coeff6) * ord d)
  have hE0 : 0 ≤ E := sum_nonneg fun d _ => mul_nonneg (LkG.hW_nonneg d) (by positivity)
  have hell : ∀ᶠ N : ℕ in atTop, 2 * E / ε + 1 ≤ (halfLen N : ℝ) := by
    filter_upwards [halfLen_tendsto.eventually_ge_atTop ⌈2 * E / ε + 1⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  filter_upwards [series_tail6 _ hD 6 (by norm_num) (ε / 2) (by positivity),
    series_tail6 _ hD 5 (by norm_num) (ε / 2) (by positivity), hell] with N h6 h5 hl hEven
  have h6 := h6 hEven
  have h5 := h5 hEven
  dsimp only at h6 h5
  rw [hsum] at h6 h5
  set l := halfLen N
  have hlR : (0 : ℝ) < l := by linarith [show 0 ≤ 2 * E / ε by positivity]
  have hl0 : 0 < l := by exact_mod_cast hlR
  have hper : ∀ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 6 d N - coeff6 * orbitProb 5 d N) -
        hWeight d * ((6 + 5 * coeff6) * ord d) / l ≤
      hWeight d * (residueProb l 6 d N - coeff6 * residueProb l 5 d N) := by
    intro d hd
    have e6 := abs_le.mp (lk_orbit_of l 6 d N hl0 (hD d hd))
    have e5 := abs_le.mp (lk_orbit_of l 5 d N hl0 (hD d hd))
    push_cast at e6 e5
    have key : orbitProb 6 d N - coeff6 * orbitProb 5 d N - (6 + 5 * coeff6) * ord d / l ≤
        residueProb l 6 d N - coeff6 * residueProb l 5 d N := by
      have e : (6 + 5 * coeff6) * (ord d : ℝ) / l = 6 * ord d / l + coeff6 * (5 * ord d / l) := by ring
      rw [e]
      have m5 := mul_le_mul_of_nonneg_left e5.2 hc0
      nlinarith
    calc hWeight d * (orbitProb 6 d N - coeff6 * orbitProb 5 d N) -
          hWeight d * ((6 + 5 * coeff6) * ord d) / l =
          hWeight d * (orbitProb 6 d N - coeff6 * orbitProb 5 d N - (6 + 5 * coeff6) * ord d / l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (LkG.hW_nonneg d)
  have hsumper := sum_le_sum hper
  rw [sum_sub_distrib, ← sum_div] at hsumper
  have hjoint : jointMin6 ≤ joint6 N := mod105_6 N
  have hjoint' : joint6 N = ∑ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 6 d N - coeff6 * orbitProb 5 d N) := rfl
  have hsplitR : ∑ d ∈ Nat.divisors 105, hWeight d * (residueProb l 6 d N - coeff6 * residueProb l 5 d N) =
      ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 6 d N -
      coeff6 * ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 5 d N := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hEl : E / l ≤ ε / 2 := by
    rw [div_le_iff₀ hlR]
    have : 2 * E / ε ≤ l := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hcε : coeff6 * (ε / 2) ≤ ε / 2 := mul_le_of_le_one_left (by positivity) hc1
  unfold signedMean6 mainFloor6
  have m5 := mul_le_mul_of_nonneg_left h5.2 hc0
  linarith

/-! ### Section 8: Expansion, centered cost, prime powers, and uniform half-power theorem -/

lemma expansion6 (X : ℕ) (hl : 0 < halfLen (Y X)) :
    let N := Y X
    let l := halfLen N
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

lemma centered_cost6 : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered6 X| ≤ height6 * pairEnergy6 X + ε * (Y X : ℝ) := by
  intro ε hε
  filter_upwards [outside_mass6 (ε / (1 + coeff6)) (by norm_num [coeff6]; positivity)] with X hmass
  have hmeas := measurableSet_bad6 (Y X)
  have hcF := continuous_F1 X
  have hcz := LinnikAssembly.continuous_zMean (halfLen (Y X))
  have hcq : Continuous quartic := by unfold quartic; fun_prop
  have hint1 : Integrable (fun α => ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (halfLen (Y X)) α)‖) haar :=
    LinnikAssembly.integrable_haar_real (((hcF.norm.pow 2).mul (hcz.norm.pow 2)).mul (hcq.comp hcz).norm)
  have hintP : Integrable (fun α => ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul (hcz.norm.pow 2))
  have hintF : Integrable (fun α => ‖F1 X α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α => height6 * (‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2) +
      (1 + coeff6) * (bad6 (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) haar :=
    (hintP.const_mul height6).add ((hintF.indicator hmeas).const_mul (1 + coeff6))
  have step1 : |centered6 X| ≤ ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (halfLen (Y X)) α)‖ ∂haar := by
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
  have step2 : ∫ α, ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2 *
      ‖quartic (zMean (halfLen (Y X)) α)‖ ∂haar ≤
      ∫ α, (height6 * (‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2) +
        (1 + coeff6) * (bad6 (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) ∂haar := by
    refine integral_mono_ae hint1 hint2 ?_
    have hae : ∀ᵐ α ∂haar, α ∈ circle := by unfold haar; exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hae] with α hα
    have hF0 : 0 ≤ ‖F1 X α‖ ^ 2 := sq_nonneg _
    have hz1 := LinnikAssembly.norm_zMean_le (halfLen (Y X)) α
    have hz2 : ‖zMean (halfLen (Y X)) α‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (zMean (halfLen (Y X)) α)]
    have hind0 : 0 ≤ (bad6 (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hc0 : (0 : ℝ) ≤ 1 + coeff6 := by norm_num [coeff6]
    by_cases hz : zMean (halfLen (Y X)) α ∈ region γ6
    · have hq := height6_le hz
      have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 (sq_nonneg ‖zMean (halfLen (Y X)) α‖))
      have h2 := mul_nonneg hc0 hind0
      linarith
    · have hbad : α ∈ bad6 (Y X) := ⟨hα, hz⟩
      rw [Set.indicator_of_mem hbad]
      have hq := hnorm_q _ hz1
      have h1 : ‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2 * ‖quartic (zMean (halfLen (Y X)) α)‖ ≤
          ‖F1 X α‖ ^ 2 * (1 + coeff6) := by
        have h' := mul_le_mul hz2 hq (norm_nonneg _) zero_le_one
        nlinarith [mul_le_mul_of_nonneg_left h' hF0]
      have h2 : 0 ≤ height6 * (‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2) := by
        unfold height6; positivity
      linarith
  have step3 : ∫ α, (height6 * (‖F1 X α‖ ^ 2 * ‖zMean (halfLen (Y X)) α‖ ^ 2) +
      (1 + coeff6) * (bad6 (Y X)).indicator (fun α => ‖F1 X α‖ ^ 2) α) ∂haar =
      height6 * pairEnergy6 X + (1 + coeff6) * mass (bad6 (Y X)) (F1 X) := by
    rw [integral_add (hintP.const_mul height6) ((hintF.indicator hmeas).const_mul (1 + coeff6)),
      integral_const_mul, integral_const_mul, integral_indicator hmeas]
    rfl
  have hcost : (1 + coeff6) * mass (bad6 (Y X)) (F1 X) ≤ ε * (Y X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmass (by norm_num [coeff6] : (0 : ℝ) ≤ 1 + coeff6)
    have hne : (1 + coeff6 : ℝ) ≠ 0 := by norm_num [coeff6]
    have h2 : (1 + coeff6) * (ε / (1 + coeff6) * (Y X : ℝ)) = ε * (Y X : ℝ) := by field_simp [hne]
    linarith
  linarith

lemma prime_powers6 (N : ℕ) (hN : 1 ≤ N) :
    mangoldtCount6 N 6 - primeCount6 N 6 ≤ (halfLen N : ℝ) ^ 6 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have key := fun t : Fin 6 → Fin (halfLen N) =>
    LinnikAssembly.goldbachR_sub_primeWeight (n := N - powSum t) hN (Nat.sub_le _ _)
  unfold mangoldtCount6 primeCount6 tuples6
  rw [← sum_sub_distrib]
  calc ∑ t : Fin 6 → Fin (halfLen N), (goldbachR (N - powSum t) - primeWeight (N - powSum t))
      ≤ ∑ _t : Fin 6 → Fin (halfLen N), 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
        sum_le_sum fun t _ => (key t).2
    _ = (halfLen N : ℝ) ^ 6 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul, LinnikAssembly.card_tuples]

lemma margin6_pos : 1 / 100 < margin6 := by
  obtain ⟨-, hC2lo, hC2hi, hlog2⟩ := lk_twin_of
  obtain ⟨-, hsig⟩ := lk_order_sum_of
  have hsig0 : 0 ≤ sigma := tsum_nonneg LinnikPairs.orderTerm_nonneg
  unfold margin6 mainFloor6 pairConstant6 jointMin6 coeff6 height6 selbergCs selbergC₁
  nlinarith

theorem uniform_six_half_power : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ t : Fin 6 → Fin (halfLen N), N = p + q + powSum t := by
  have H : DirichletLZerosOnLine := LFunction_eq_zero_re
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  have hquant : ∀ᶠ N : ℕ in atTop, Even N → (1 / 500 : ℝ) * scale6 N ≤ primeCount6 N 6 := by
    apply LinnikAssembly.eventually_even_of_Y
    obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / (1 / 1000)) (1 / 2) 2 (by norm_num)
    filter_upwards [model_main6 (1 / 1000) hε, mixed6 H (1 / 1000) hε,
      centered_cost6 (1 / 1000) hε, pair_energy6 H (1 / 1000) hε,
      tendsto_Y6.eventually (signed_series6 (1 / 1000) hε),
      (halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
      eventually_ge_atTop X₆, eventually_ge_atTop 1]
      with X hMM hMX hCC hPE hSS hl hX₆' hX1
    obtain ⟨hT1, hT2⟩ := expansion6 X hl
    have hY1 : 1 ≤ Y X := by unfold Y; omega
    have hPP := prime_powers6 (Y X) hY1
    have hSS' := hSS ⟨X, by unfold Y; omega⟩
    have hsmall : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ (1 / 1000) * (Y X : ℝ) := by
      have hb := hX₆ X hX₆'
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / (1 / 1000)), div_mul_eq_mul_div,
        div_le_iff₀ hε, ← Real.sqrt_eq_rpow] at hb
      have hx0 : 0 ≤ x X := by unfold x; positivity
      have hN := PowerSavingGap.cast_Y X
      have hsq := PowerSavingGap.sqrt_Y_le X
      have hlog0 : 0 ≤ Real.log (Y X : ℝ) := Real.log_natCast_nonneg _
      have hlogL : Real.log (Y X : ℝ) ≤ L X := by rw [hN]; unfold L; linarith
      have hlog2 : Real.log (Y X : ℝ) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
      have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0
      have hmul := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (x X))
      have h1 : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤
          8 * Real.sqrt (x X) * L X ^ 2 := by
        have := mul_le_mul hsq hlog2 (by positivity) (by positivity)
        nlinarith
      have h2 : 8 * Real.sqrt (x X) * L X ^ 2 ≤ (1 / 1000) * (Y X : ℝ) := by
        rw [hN]; nlinarith
      linarith
    obtain ⟨-, hC2lo, hC2hi, -⟩ := lk_twin_of
    have hA := LinnikAssembly.assembly_arith
      (sc := scale6 (Y X)) (l4 := (halfLen (Y X) : ℝ) ^ 6) (N := (Y X : ℝ))
      (C2 := C₂) (mf := mainFloor6) (pc := pairConstant6) (ht := height6)
      (SM := signedMean6 (Y X))
      (Sgg := signed6 (halfLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)))
      (Sfg := signed6 (halfLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X)))
      (cent := centered6 X) (pE := pairEnergy6 X)
      (T := signed6 (halfLen (Y X)) (mangoldtCount6 (Y X)))
      (M4 := mangoldtCount6 (Y X) 6) (P4 := primeCount6 (Y X) 6)
      (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2)
      (ε₁ := 1 / 1000) (ε₂ := 1 / 1000) (ε₃ := 1 / 1000)
      (ε₄ := 1 / 1000) (ε₅ := 1 / 1000) (ε₆ := 1 / 1000)
      rfl (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith)
      (by norm_num [height6]) (by norm_num [height6])
      hPP hsmall hT1 hT2 hMM hSS' hMX hCC hPE (by norm_num) (by norm_num)
    have hm6 := margin6_pos
    unfold margin6 at hm6
    have hsc0 : 0 ≤ scale6 (Y X) := by unfold scale6; positivity
    have hcoef : (1 / 500 : ℝ) ≤ 2 * C₂ * mainFloor6 - height6 * pairConstant6 -
        (1 / 1000 + 2 * (1 / 1000) + 2 * (1 / 1000) + 1 / 1000 + 1 / 1000 + 1 / 1000) := by linarith
    exact (mul_le_mul_of_nonneg_right hcoef hsc0).trans hA
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hquant
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (halfLen_tendsto.eventually_ge_atTop 1)
  refine ⟨max (max N₁ N₂) 4, fun N hN hev => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₁ N hN₁' hev
  have hl1 : 1 ≤ halfLen N := hN₂ N hN₂'
  have hscale : 0 < scale6 N := by
    unfold scale6
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have : (0 : ℝ) < (halfLen N : ℝ) := by exact_mod_cast hl1
    positivity
  have hpos : primeCount6 N 6 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) hscale) hbound).ne'
  unfold primeCount6 tuples6 at hpos
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpos
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpn⟩, hpp, hqp⟩ := hp
  refine ⟨p, N - powSum t - p, hpp, hqp, t, ?_⟩
  omega

end
end Goldbach.Linnik6

/-! ### Section 9: Main theorem -/

theorem Conjectures.Cuts.Task0a91116ada5cb3f110a24b13 : (∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1) := by
  intro x1 hx1 _ _
  obtain ⟨N₀, hrep⟩ := Goldbach.Linnik6.uniform_six_half_power
  have hδ : (0 : ℝ) < x1 - 1 / 2 := by linarith
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (x1 - 1 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (6 : ℝ))
  refine ⟨max (max N₀ N₁) 1, fun N hN heven => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨p, q, hp, hq, t, heq⟩ := hrep N hN0 heven
  refine ⟨p, q, hp, hq, fun i => (t i).val, heq, ?_⟩
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hsum_le : (Goldbach.Linnik.powSum t : ℝ) ≤ 6 * Real.sqrt (N : ℝ) := by
    have h1 : (Goldbach.Linnik.powSum t : ℝ) ≤ 6 * (2 : ℝ) ^ Goldbach.Linnik6.halfLen N := by
      exact_mod_cast Goldbach.LinnikAssembly.powSum_le t
    have h2 := Goldbach.Linnik6.two_pow_halfLen_le_sqrt N hNpos
    linarith
  have h6le : (6 : ℝ) ≤ (N : ℝ) ^ (x1 - 1 / 2) := hN₁ N hN1
  have hmul : 6 * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ x1 := by
    calc 6 * Real.sqrt (N : ℝ)
        = 6 * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ ≤ (N : ℝ) ^ (x1 - 1 / 2) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h6le (Real.rpow_nonneg hNR.le _)
      _ = (N : ℝ) ^ x1 := by
          rw [← Real.rpow_add hNR]
          congr 1; ring
  exact hsum_le.trans hmul


