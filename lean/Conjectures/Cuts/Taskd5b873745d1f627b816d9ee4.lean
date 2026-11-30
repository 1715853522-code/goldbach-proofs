import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/- The main-term and mean-square argument adapts sections of the published
GoldbachDensity proof, and the estimate on proper prime powers is extended here
to allow a nonzero prime-pair count. -/

open Finset ArithmeticFunction Filter
open scoped Topology

namespace SmallGoldbachRepresentations

noncomputable def pairSet (n : ℕ) : Finset ℕ :=
  (Icc 2 n).filter fun p => p.Prime ∧ (n - p).Prime

private noncomputable def properPowerWeight (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

private theorem properPowerWeight_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), properPowerWeight k = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hrange : range (n + 1) = insert 0 (Ioc 0 n) := by ext k; simp
  rw [hrange, sum_insert (by simp)]
  simp only [properPowerWeight, Nat.not_prime_zero, ite_false, ArithmeticFunction.map_zero,
    zero_add]
  apply sum_congr rfl
  intro k hk
  by_cases h : k.Prime <;> simp [h]

private theorem convolution_le_pairCount {n : ℕ} (hn : 1 ≤ n) :
    GoldbachDensityTransfer.mangoldtConvolution n ≤
      (pairSet n).card * Real.log n ^ 2 +
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := by
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa using hlog_nonneg
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₀)
      (by exact_mod_cast hk))
  have hw_nonneg (k : ℕ) : 0 ≤ properPowerWeight k := by
    unfold properPowerWeight
    split <;> simp [vonMangoldt_nonneg]
  let w (k : ℕ) := if k ∈ pairSet n then Real.log (n : ℝ) ^ 2 else 0
  have hpoint (k : ℕ) (hk : k ∈ range (n + 1)) :
      vonMangoldt k * vonMangoldt (n - k) ≤
        w k + (properPowerWeight k + properPowerWeight (n - k)) * Real.log n := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases hp : k.Prime
    · by_cases hq : (n - k).Prime
      · have hmem : k ∈ pairSet n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hkn⟩, hp, hq⟩
        simp only [w, ite_eq_left hmem, properPowerWeight, ite_eq_left hp, ite_eq_left hq,
          zero_mul, add_zero, pow_two]
        exact mul_le_mul (hlog k hkn) (hlog (n - k) (Nat.sub_le ..))
          vonMangoldt_nonneg hlog_nonneg
      · have hmem : k ∉ pairSet n := fun hm => hq (mem_filter.mp hm).2.2
        simp only [w, ite_eq_right hmem, properPowerWeight, ite_eq_left hp, ite_eq_right hq, zero_add]
        exact (mul_le_mul_of_nonneg_right (hlog k hkn) vonMangoldt_nonneg).trans_eq (mul_comm ..)
    · have hmem : k ∉ pairSet n := fun hm => hp (mem_filter.mp hm).2.1
      simp only [w, ite_eq_right hmem, zero_add]
      calc
        _ ≤ vonMangoldt k * Real.log n :=
          mul_le_mul_of_nonneg_left (hlog (n - k) (Nat.sub_le ..)) vonMangoldt_nonneg
        _ ≤ _ := by
          rw [properPowerWeight, ite_eq_right hp]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hw_nonneg _)) hlog_nonneg
  have href : (∑ k ∈ range (n + 1), properPowerWeight (n - k)) =
      ∑ k ∈ range (n + 1), properPowerWeight k := by
    simpa using sum_range_reflect properPowerWeight (n + 1)
  have hsub : pairSet n ⊆ range (n + 1) := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hk).1).2)
  have hweight : ∑ k ∈ range (n + 1), w k = (pairSet n).card * Real.log n ^ 2 := by
    simp only [w, ← Finset.sum_filter]
    have hfilter : (range (n + 1)).filter (fun k => k ∈ pairSet n) = pairSet n := by
      ext k
      exact ⟨fun hk => (mem_filter.mp hk).2, fun hk => mem_filter.mpr ⟨hsub hk, hk⟩⟩
    rw [hfilter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        (w k + (properPowerWeight k + properPowerWeight (n - k)) * Real.log n) :=
      sum_le_sum hpoint
    _ = _ := by
      rw [sum_add_distrib, hweight, ← sum_mul, sum_add_distrib, href, properPowerWeight_sum]
      ring

private theorem convolution_error_eventually (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n ≤ c * n := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
    (div_pos hc (mul_pos (by norm_num : (0 : ℝ) < 2) hA))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hL)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left 1 N) hn)
  have hn₀ := zero_le_one.trans hn'
  have hlog := hN n ((le_max_right _ _).trans hn)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
    ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hpow := (hK n).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  calc
    _ ≤ 2 * (A * Real.sqrt n) * (c / (2 * A) * Real.sqrt n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog
        (Real.log_nonneg hn') (by positivity)
    _ = c * n := by
      rw [show 2 * (A * Real.sqrt n) * (c / (2 * A) * Real.sqrt n) =
        c * (Real.sqrt n) ^ 2 by field_simp, Real.sq_sqrt hn₀]

open AddCircle GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
/-- The major-arc lower bound and the Bessel estimate used in the published
exceptional-set proof, retained for targets with few representations. -/
private theorem model_estimate
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c A : ℝ, ∃ N : ℕ, 0 < c ∧ 0 < A ∧
      ∀ X : ℕ, N ≤ X → ∃ V : ℕ → ℂ,
        (∀ n : ℕ, X / 2 < n → n ≤ X → n % 2 = 0 → c * X ≤ ‖V n‖) ∧
        ∑ n ∈ range (X + 1),
          ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ ^ 2 ≤
            A * (X : ℝ) ^ (2 + (1 / 2 + ε)) := by
  let hloc := rational_arc_error hGRH (show 0 < ε / 3 by positivity)
  let henergy := combined_arc_energy (show 0 < ε / 3 by positivity)
  obtain ⟨L,hL,Hloc⟩ := hloc
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := henergy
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
  refine ⟨c, A, N, hc, by dsimp [A]; positivity, fun X hX => ?_⟩
  obtain ⟨Q, hmain, hmean⟩ := H X hX
  exact ⟨m X Q, hmain, hmean⟩

private theorem count_from_energy {S : Finset ℕ} {Y : ℕ} {A c α : ℝ} {err : ℕ → ℝ}
    (hY : 0 < Y) (hc : 0 < c) (hS : S ⊆ range (Y + 1))
    (hgap : ∀ n ∈ S, c * Y ≤ err n)
    (hmean : ∑ n ∈ range (Y + 1), (err n) ^ 2 ≤ A * (Y : ℝ) ^ (2 + α)) :
    (S.card : ℝ) ≤ (A / c ^ 2) * (Y : ℝ) ^ α := by
  have hYr : 0 < (Y : ℝ) := by exact_mod_cast hY
  have htotal : (S.card : ℝ) * (c * Y) ^ 2 ≤ A * (Y : ℝ) ^ (2 + α) := calc
    _ = ∑ _n ∈ S, (c * Y) ^ 2 := by simp
    _ ≤ ∑ n ∈ S, (err n) ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hgap n hn) 2
    _ ≤ ∑ n ∈ range (Y + 1), (err n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS fun n _ _ => sq_nonneg _
    _ ≤ _ := hmean
  rw [Real.rpow_add hYr, Real.rpow_two] at htotal
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hYr)
  convert htotal using 1 <;> ring

private theorem small_pair_convolution {X n : ℕ} {d : ℝ} (hd : 0 < d)
    (hX2 : 2 ≤ X) (hleft : X / 2 ≤ n) (hright : n < 2 * X)
    (hpower_bound : 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n ≤ (d / 8) * n)
    (hcard : ((pairSet n).card : ℝ) ≤ (d / 16) * X / (Real.log X) ^ 2) :
    mangoldtConvolution n ≤ (d / 2) * X := by
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXr
  have hn₁ : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnlog : Real.log (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hXtwo : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    have hn2X : (n : ℝ) ≤ 2 * X := by exact_mod_cast hright.le
    have hle : (n : ℝ) ≤ (X : ℝ) ^ 2 :=
      hn2X.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hXtwo (by positivity))
    have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnr
    simpa using Real.log_le_log hnpos hle
  have hlogn₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnr
  have hpairs : (pairSet n).card * Real.log n ^ 2 ≤ (d / 4) * X := by
    calc
      _ ≤ ((d / 16) * X / (Real.log X) ^ 2) * (2 * Real.log X) ^ 2 :=
        mul_le_mul hcard (pow_le_pow_left₀ hlogn₀ hnlog 2) (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have hpower : (d / 8) * (n : ℝ) ≤ (d / 4) * X := by
    have hnx : (n : ℝ) ≤ 2 * X := by exact_mod_cast hright.le
    calc
      _ ≤ (d / 8) * (2 * X) := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (pairSet n).card * Real.log n ^ 2 +
        2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := convolution_le_pairCount hn₁
    _ ≤ (d / 4) * X + (d / 4) * X := add_le_add hpairs (hpower_bound.trans hpower)
    _ = _ := by ring

private theorem slab_count {S : Finset ℕ} {Y : ℕ} {d A α : ℝ} {V : ℕ → ℂ}
    (hY : 0 < Y) (hd : 0 < d)
    (hEven : ∀ n ∈ S, Even n)
    (hconv : ∀ n ∈ S, mangoldtConvolution n ≤ (d / 2) * Y)
    (hmain : ∀ n : ℕ, Y / 2 < n → n ≤ Y → n % 2 = 0 → d * Y ≤ ‖V n‖)
    (hmean : ∑ n ∈ range (Y + 1),
      ‖((Real.exp (-(n : ℝ) / Y) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ ^ 2 ≤
        A * (Y : ℝ) ^ (2 + α)) :
    (((S.filter fun n => Y / 2 < n ∧ n ≤ Y).card : ℕ) : ℝ) ≤
      (A / (d / 2) ^ 2) * (Y : ℝ) ^ α := by
  let z (n : ℕ) := ((Real.exp (-(n : ℝ) / Y) * mangoldtConvolution n : ℝ) : ℂ)
  apply count_from_energy (Y := Y) (A := A) (c := d / 2) (α := α)
    (err := fun n => ‖z n - V n‖) hY (by positivity) _ _ hmean
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2.2)
  · intro n hn
    obtain ⟨hs, hlo, hhi⟩ := mem_filter.mp hn
    have heven : n % 2 = 0 := Nat.even_iff.mp (hEven n hs)
    have hM := hmain n hlo hhi heven
    have hpos : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
      mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have hweight : Real.exp (-(n : ℝ) / Y) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) Y.cast_nonneg)
    have hz : ‖z n‖ ≤ (d / 2) * Y := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
      exact (mul_le_of_le_one_left hpos hweight).trans (hconv n hs)
    have hdiff := norm_sub_norm_le (V n) (z n)
    rw [norm_sub_rev] at hdiff
    linarith

private theorem dyadic_slabs_cover {S : Finset ℕ} {X : ℕ} (hS : S ⊆ Ico (X / 2) (2 * X)) :
    S.card ≤ (S.filter fun n => X / 2 < n ∧ n ≤ X).card +
      (S.filter fun n => (2 * X) / 2 < n ∧ n ≤ 2 * X).card + 1 := by
  let slab (Y : ℕ) := S.filter (fun n => Y / 2 < n ∧ n ≤ Y)
  have hsub : S ⊆ insert (X / 2) (slab X ∪ slab (2 * X)) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp (hS hn)
    rcases eq_or_lt_of_le hl with rfl | hlo
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      by_cases hi : n ≤ X
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, hlo, hi⟩)
      · have hnlow : 2 * X / 2 < n := by omega
        exact mem_union_right _ (mem_filter.mpr ⟨hn, hnlow, hu.le⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le ..) 1))

set_option maxHeartbeats 800000 in
theorem sparse_small_representations
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (c C₂ : ℝ), 0 < c ∧ 0 < C₂ ∧ ∃ T₂ : ℕ, ∀ X : ℕ, T₂ ≤ X → Even X →
      (((Ico (X / 2) (2 * X)).filter (fun m => Even m ∧ 0 < (pairSet m).card ∧
        ((pairSet m).card : ℝ) < c * X / (Real.log X) ^ 2)).card : ℝ) ≤
          C₂ * (X : ℝ) ^ (37 / 50 : ℝ) := by
  classical
  let α : ℝ := 37 / 50
  obtain ⟨d, A, N, hd, hA, hmodel⟩ := model_estimate hGRH (ε := 6 / 25) (by norm_num)
  have hα : (1 / 2 : ℝ) + 6 / 25 = α := by norm_num [α]
  simp only [hα] at hmodel
  obtain ⟨M, hM⟩ := convolution_error_eventually (d / 8) (by positivity)
  let B := A / (d / 2) ^ 2
  refine ⟨d / 16, B * (1 + (2 : ℝ) ^ α) + 1, by positivity, by positivity,
    max 2 (max N (2 * M)), ?_⟩
  intro X hX _heven
  have hX2 : 2 ≤ X := (le_max_left ..).trans hX
  have hXN : N ≤ X := (le_max_left ..).trans ((le_max_right ..).trans hX)
  have hXM : 2 * M ≤ X := (le_max_right ..).trans ((le_max_right ..).trans hX)
  have hXpos : 0 < X := by omega
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  let S := (Ico (X / 2) (2 * X)).filter (fun m => Even m ∧ 0 < (pairSet m).card ∧
    ((pairSet m).card : ℝ) < (d / 16) * X / (Real.log X) ^ 2)
  have hS {n : ℕ} (hn : n ∈ S) := mem_filter.mp hn
  have hconv (n : ℕ) (hn : n ∈ S) : mangoldtConvolution n ≤ (d / 2) * X := by
    obtain ⟨hleft, hright⟩ := mem_Ico.mp (hS hn).1
    exact small_pair_convolution hd hX2 hleft hright (hM n (by omega)) (hS hn).2.2.2.le
  let slab (Y : ℕ) := S.filter (fun n => Y / 2 < n ∧ n ≤ Y)
  have hslab (Y : ℕ) (hYX : X ≤ Y) :
      ((slab Y).card : ℝ) ≤ B * (Y : ℝ) ^ α := by
    have hYXr : (X : ℝ) ≤ Y := by exact_mod_cast hYX
    obtain ⟨V, hmain, hmean⟩ := hmodel Y (hXN.trans hYX)
    exact slab_count (hXpos.trans_le hYX) hd (fun n hn => (hS hn).2.1)
      (fun n hn => (hconv n hn).trans (mul_le_mul_of_nonneg_left hYXr (by positivity))) hmain hmean
  have hcardNat : S.card ≤ (slab X).card + (slab (2 * X)).card + 1 :=
    dyadic_slabs_cover (fun n hn => (hS hn).1)
  have hcard : (S.card : ℝ) ≤ ((slab X).card : ℝ) + ((slab (2 * X)).card : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le.mpr hcardNat :
      (S.card : ℝ) ≤ (↑((slab X).card + (slab (2 * X)).card + 1) : ℝ))
  have h1 : 1 ≤ (X : ℝ) ^ α := Real.one_le_rpow hXr.le (by norm_num [α])
  have htwopow : ((2 * X : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * (X : ℝ) ^ α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
  have hlow := hslab X le_rfl
  have hhigh := hslab (2 * X) (by omega)
  rw [htwopow] at hhigh
  have hsum := add_le_add_left (add_le_add hlow hhigh) (1 : ℝ)
  have hfinish : B * (X : ℝ) ^ α + B * ((2 : ℝ) ^ α * (X : ℝ) ^ α) + 1 ≤
      (B * (1 + (2 : ℝ) ^ α) + 1) * (X : ℝ) ^ α := by
    rw [show (B * (1 + (2 : ℝ) ^ α) + 1) * (X : ℝ) ^ α =
      B * (X : ℝ) ^ α + B * ((2 : ℝ) ^ α * (X : ℝ) ^ α) + (X : ℝ) ^ α by ring]
    exact add_le_add_right h1 _
  exact hcard.trans (hsum.trans hfinish)

end SmallGoldbachRepresentations

theorem Conjectures.Cuts.Taskd5b873745d1f627b816d9ee4 :
  ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ↑{x7 ∈ Finset.Ico (x4 / (2 : ℕ)) ((2 : ℕ) * x4) | Even x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ∧ ↑{x8 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card < x1 * ↑x4 / Real.log ↑x4 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ (37 / 50 : ℝ) :=
  SmallGoldbachRepresentations.sparse_small_representations LFunction_eq_zero_re
