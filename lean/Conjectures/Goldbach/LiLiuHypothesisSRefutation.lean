import Mathlib
import Main

/- This proof adapts Leiming Fu's prescribed-width spectral refutation and the
catalogue verification to the pinned toolchain. The original Hardy-space
and singular-series developments are due to subfish-zhou and contributors.

https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/tree/56090686f4dcc16147ea74548d52184b2cfa89cb
https://github.com/subfish-zhou/conditional-goldbach-lean/tree/c55db645f3b4aed00374fe4aa1fcee2428c88c4b
https://github.com/subfish-zhou/goldbach-lean/tree/24490c2ab7787238f816d771c9176411dcbda503
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9f6ccbb52/research/checkpoint/LiLiuHypothesisSRefutation.lean
-/

/- Use the complex field's domain structure for the finite character sums. -/
local instance liLiuSComplexDomain : IsDomain ℂ :=
  @IsDomain.of_isSimpleRing ℂ _ (DivisionRing.isSimpleRing ℂ)

noncomputable section LiLiuSource0
namespace AnalyticNumberTheory.Sieve

open Nat Real Finset

noncomputable def localFactor (p N : ℕ) : ℝ :=
  if p = 2 then
    if 2 ∣ N then 2 else 1
  else
    if p ∣ N then
      (p : ℝ) / (p - 1)
    else
      (p : ℝ) * (p - 2) / ((p - 1) ^ 2)

noncomputable def singularSeriesTruncated (N z : ℕ) : ℝ :=
  ((range (z + 1)).filter Nat.Prime).prod (fun p => localFactor p N)

end AnalyticNumberTheory.Sieve
end LiLiuSource0

noncomputable section LiLiuSource1
namespace MathlibNt.SieveTheory.SingularSeries

open Nat Real Finset

noncomputable def localFactor (p N : ℕ) : ℝ :=
  if p = 2 then
    if 2 ∣ N then 2 else 1
  else
    if p ∣ N then
      (p : ℝ) / (p - 1)
    else
      (p : ℝ) * (p - 2) / ((p - 1) ^ 2)

theorem localFactor_two {N : ℕ} (hN : Even N) : localFactor 2 N = 2 := by
  simp [localFactor, even_iff_two_dvd.mp hN]

theorem localFactor_of_dvd {p N : ℕ} (_hp : p.Prime) (hp2 : 2 < p) (hpdvd : p ∣ N) :
    localFactor p N = (p : ℝ) / (p - 1) := by
  simp [localFactor, ne_of_gt hp2, hpdvd]

theorem localFactor_of_not_dvd {p N : ℕ} (_hp : p.Prime) (hp2 : 2 < p) (hpn : ¬ p ∣ N) :
    localFactor p N = (p : ℝ) * (p - 2) / ((p - 1) ^ 2) := by
  simp [localFactor, ne_of_gt hp2, hpn]

theorem localFactor_pos {p N : ℕ} (hp : p.Prime) : 0 < localFactor p N := by
  by_cases h2 : p = 2
  · simp [localFactor, h2]; split_ifs <;> linarith
  · have hp2 : 2 < p := by
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · have : 2 ≤ p := hp.two_le; omega
    by_cases hpdvd : p ∣ N
    · rw [localFactor_of_dvd hp hp2 hpdvd]
      have hp2le : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      exact div_pos (by exact_mod_cast hp.pos) (by linarith)
    · rw [localFactor_of_not_dvd hp hp2 hpdvd]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp2_pos : (0 : ℝ) < p - 2 := by
        have : (2 : ℝ) < p := by exact_mod_cast hp2
        linarith
      have hp1_pos : (0 : ℝ) < p - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      exact div_pos (mul_pos hp_pos hp2_pos) (sq_pos_of_pos hp1_pos)

noncomputable def singularSeriesTruncated (N z : ℕ) : ℝ :=
  ((range (z + 1)).filter Nat.Prime).prod (fun p => localFactor p N)

theorem singularSeriesTruncated_pos (N z : ℕ) (_hz : 1 ≤ z) :
    0 < singularSeriesTruncated N z := by
  unfold singularSeriesTruncated
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := by simp_all
  exact localFactor_pos hp_prime

noncomputable def singularSeries (N : ℕ) : ℝ :=
  singularSeriesTruncated N N

theorem localFactor_not_dvd_lt_one {p N : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpn : ¬ p ∣ N) :
    localFactor p N < 1 := by
  rw [localFactor_of_not_dvd hp hp2 hpn]
  have hp1_pos : (0 : ℝ) < p - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  apply (div_lt_one₀ (sq_pos_of_pos hp1_pos)).2
  nlinarith

end MathlibNt.SieveTheory.SingularSeries
end LiLiuSource1

noncomputable section LiLiuSource2
namespace MathlibNt.SieveTheory.SingularSeries

open Nat Real Finset

noncomputable def liuLocalFactor (p N : ℕ) : ℝ :=
  if p ∣ N then
    (p : ℝ) / (p - 1)
  else
    (p : ℝ) * (p - 2) / ((p - 1) ^ 2)

theorem liuLocalFactor_of_dvd {p N : ℕ} (hp2 : 2 < p) (hpdvd : p ∣ N) :
    liuLocalFactor p N =
      ((p : ℝ) - 1) / ((p : ℝ) - 2) *
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [liuLocalFactor, ite_eq_left hpdvd]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hp1' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    linarith
  have hp2' : (p : ℝ) - 2 ≠ 0 := by
    have hp2'' : (2 : ℝ) < p := by exact_mod_cast hp2
    linarith
  field_simp [hp1, hp2']
  ring

theorem liuLocalFactor_of_not_dvd {p N : ℕ} (hp2 : 2 < p) (hpn : ¬p ∣ N) :
    liuLocalFactor p N = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [liuLocalFactor, ite_eq_right hpn]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hp1' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    linarith
  field_simp [hp1]
  ring

theorem liuLocalFactor_eq_localFactor {p N : ℕ} (hp2 : 2 < p) :
    liuLocalFactor p N = localFactor p N := by
  by_cases hpdvd : p ∣ N
  · simp [liuLocalFactor, localFactor, hpdvd, ne_of_gt hp2]
  · simp [liuLocalFactor, localFactor, hpdvd, ne_of_gt hp2]

noncomputable def liuSingularSeriesTruncated (N z : ℕ) : ℝ :=
  ((range (z + 1)).filter (fun p => p.Prime ∧ 2 < p)).prod
    (fun p => liuLocalFactor p N)

theorem liuSingularSeriesTruncated_pos (N z : ℕ) :
    0 < liuSingularSeriesTruncated N z := by
  unfold liuSingularSeriesTruncated
  apply Finset.prod_pos
  intro p hp
  rw [mem_filter] at hp
  rw [liuLocalFactor_eq_localFactor hp.2.2]
  exact localFactor_pos hp.2.1

theorem singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated
    (N z : ℕ) (hN : Even N) (hz : 2 ≤ z) :
    singularSeriesTruncated N z = 2 * liuSingularSeriesTruncated N z := by
  classical
  unfold singularSeriesTruncated liuSingularSeriesTruncated
  let P := (range (z + 1)).filter Nat.Prime
  have h2P : 2 ∈ P := by
    simp [P, hz, Nat.prime_two]
  rw [show (range (z + 1)).filter Nat.Prime = P by rfl]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2P, localFactor_two hN]
  congr 1
  have hfilter :
      P \ {2} = (range (z + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    constructor
    · intro hp
      rw [mem_sdiff, mem_filter] at hp
      rw [mem_filter]
      refine ⟨hp.1.1, hp.1.2, ?_⟩
      rcases hp.1.2.eq_two_or_odd' with h | h
      · exact (hp.2 (by simp [h])).elim
      · obtain ⟨k, hk⟩ := h
        have hpge := hp.1.2.two_le
        omega
    · intro hp
      rw [mem_filter] at hp
      rw [mem_sdiff, mem_filter]
      exact ⟨⟨hp.1, hp.2.1⟩, by simp [ne_of_gt hp.2.2]⟩
  rw [hfilter]
  apply Finset.prod_congr rfl
  intro p hp
  rw [mem_filter] at hp
  exact (liuLocalFactor_eq_localFactor hp.2.2).symm

theorem singularSeries_eq_two_mul_liuSingularSeriesTruncatedAtN
    (N : ℕ) (hN : Even N) (hN2 : 2 ≤ N) :
    singularSeries N = 2 * liuSingularSeriesTruncated N N := by
  exact singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated N N hN hN2

noncomputable def liuBaseDeviation (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then -1 / ((p : ℝ) - 1) ^ 2 else 0

theorem summable_liuBaseDeviation_bound :
    Summable (fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) := by
  apply (summable_nat_add_iff 2).mp
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hs
  have heq : (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) - 1) ^ 2) =
      (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    funext n
    congr 2
    push_cast
    ring
  rw [heq]
  exact hs1

theorem summable_norm_liuBaseDeviation :
    Summable (fun p : ℕ => ‖liuBaseDeviation p‖) := by
  apply Summable.of_nonneg_of_le
    (fun p => norm_nonneg (liuBaseDeviation p)) _ summable_liuBaseDeviation_bound
  intro p
  unfold liuBaseDeviation
  split_ifs
  · rw [norm_div, norm_neg, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
  · simp
    positivity

theorem one_add_liuBaseDeviation_pos (p : ℕ) :
    0 < 1 + liuBaseDeviation p := by
  rw [liuBaseDeviation]
  split_ifs with h
  · have hp2 : (2 : ℝ) < p := by exact_mod_cast h.2
    have hpden : 1 < ((p : ℝ) - 1) ^ 2 := by
      nlinarith [sq_nonneg ((p : ℝ) - 1)]
    rw [neg_div, ← sub_eq_add_neg, sub_pos]
    exact (div_lt_one (by positivity)).mpr hpden
  · norm_num

theorem one_add_liuBaseDeviation_le_one (p : ℕ) :
    1 + liuBaseDeviation p ≤ 1 := by
  rw [liuBaseDeviation]
  split_ifs
  · apply add_le_of_nonpos_right
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  · simp

theorem multipliable_one_add_liuBaseDeviation :
    Multipliable (fun p : ℕ => 1 + liuBaseDeviation p) :=
  multipliable_one_add_of_summable summable_norm_liuBaseDeviation

noncomputable def liuUniversalProduct : ℝ :=
  ∏' p : ℕ, (1 + liuBaseDeviation p)

theorem liuUniversalProduct_ne_zero : liuUniversalProduct ≠ 0 := by
  exact tprod_one_add_ne_zero_of_summable
    (fun p => ne_of_gt (one_add_liuBaseDeviation_pos p))
    summable_norm_liuBaseDeviation

theorem liuUniversalProduct_nonneg : 0 ≤ liuUniversalProduct := by
  unfold liuUniversalProduct
  apply ge_of_tendsto multipliable_one_add_liuBaseDeviation.tendsto_prod_tprod_nat
  filter_upwards [] with n
  exact Finset.prod_nonneg (fun p _ => (one_add_liuBaseDeviation_pos p).le)

theorem liuUniversalProduct_pos : 0 < liuUniversalProduct :=
  lt_of_le_of_ne liuUniversalProduct_nonneg liuUniversalProduct_ne_zero.symm

noncomputable def liuUniversalProductTruncated (z : ℕ) : ℝ :=
  ∏ p ∈ range (z + 1), (1 + liuBaseDeviation p)

theorem liuUniversalProductTruncated_pos (z : ℕ) :
    0 < liuUniversalProductTruncated z := by
  unfold liuUniversalProductTruncated
  exact Finset.prod_pos fun p _ => one_add_liuBaseDeviation_pos p

theorem tendsto_liuUniversalProductTruncated :
    Filter.Tendsto liuUniversalProductTruncated Filter.atTop
      (nhds liuUniversalProduct) := by
  exact multipliable_one_add_liuBaseDeviation.tendsto_prod_tprod_nat.comp
    (Filter.tendsto_add_atTop_nat 1)

theorem liuUniversalProduct_le_truncated (z : ℕ) :
    liuUniversalProduct ≤ liuUniversalProductTruncated z := by
  have hmono : Antitone liuUniversalProductTruncated := by
    intro m n hmn
    unfold liuUniversalProductTruncated
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      simp only [mem_range] at hp ⊢
      omega
    · intro p hp
      exact (one_add_liuBaseDeviation_pos p).le
    · intro p hp hpm
      exact one_add_liuBaseDeviation_le_one p
  apply le_of_tendsto tendsto_liuUniversalProductTruncated
  filter_upwards [Filter.eventually_ge_atTop z] with n hn
  exact hmono hn

noncomputable def liuCorrectionFactor (p : ℕ) : ℝ :=
  ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem liuCorrectionFactor_pos {p : ℕ} (hp2 : 2 < p) :
    0 < liuCorrectionFactor p := by
  unfold liuCorrectionFactor
  have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
  exact div_pos (by linarith) (by linarith)

theorem one_le_liuCorrectionFactor {p : ℕ} (hp2 : 2 < p) :
    1 ≤ liuCorrectionFactor p := by
  unfold liuCorrectionFactor
  have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
  rw [one_le_div₀ (by linarith)]
  linarith

noncomputable def liuCorrection (N : ℕ) : ℝ :=
  (N.primeFactors.filter (fun p => 2 < p)).prod liuCorrectionFactor

theorem liuCorrection_pos (N : ℕ) : 0 < liuCorrection N := by
  unfold liuCorrection
  apply Finset.prod_pos
  intro p hp
  rw [mem_filter] at hp
  exact liuCorrectionFactor_pos hp.2

theorem one_le_liuCorrection (N : ℕ) : 1 ≤ liuCorrection N := by
  unfold liuCorrection
  exact Finset.one_le_prod₀ fun p hp => one_le_liuCorrectionFactor (mem_filter.mp hp).2

noncomputable def liuCorrectionTruncated (N z : ℕ) : ℝ :=
  ((range (z + 1)).filter (fun p => p.Prime ∧ 2 < p)).prod
    (fun p => if p ∣ N then liuCorrectionFactor p else 1)

theorem liuCorrectionTruncated_pos (N z : ℕ) :
    0 < liuCorrectionTruncated N z := by
  unfold liuCorrectionTruncated
  apply Finset.prod_pos
  intro p hp
  rw [mem_filter] at hp
  split_ifs
  · exact liuCorrectionFactor_pos hp.2.2
  · norm_num

theorem one_add_liuBaseDeviation_eq_baseFactor {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    1 + liuBaseDeviation p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  simp only [liuBaseDeviation, hp, hp2, and_self, ite_true]
  rw [neg_div]
  ring

theorem liuLocalFactor_eq_correction_mul_base {p N : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    liuLocalFactor p N =
      (if p ∣ N then liuCorrectionFactor p else 1) *
        (1 + liuBaseDeviation p) := by
  by_cases hpdvd : p ∣ N
  · rw [ite_eq_left hpdvd, liuLocalFactor_of_dvd hp2 hpdvd,
      one_add_liuBaseDeviation_eq_baseFactor hp hp2]
    rfl
  · rw [ite_eq_right hpdvd, one_mul, liuLocalFactor_of_not_dvd hp2 hpdvd,
      one_add_liuBaseDeviation_eq_baseFactor hp hp2]

theorem liuUniversalProductTruncated_eq_oddPrimeProd (z : ℕ) :
    liuUniversalProductTruncated z =
      ((range (z + 1)).filter (fun p => p.Prime ∧ 2 < p)).prod
        (fun p => 1 + liuBaseDeviation p) := by
  classical
  unfold liuUniversalProductTruncated
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p.Prime ∧ 2 < p
  · simp [h]
  · simp [h, liuBaseDeviation]

theorem liuSingularSeriesTruncated_factorization (N z : ℕ) :
    liuSingularSeriesTruncated N z =
      liuCorrectionTruncated N z * liuUniversalProductTruncated z := by
  classical
  rw [liuUniversalProductTruncated_eq_oddPrimeProd]
  unfold liuSingularSeriesTruncated liuCorrectionTruncated
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [mem_filter] at hp
  exact liuLocalFactor_eq_correction_mul_base hp.2.1 hp.2.2

theorem liuCorrectionTruncated_eq_liuCorrection
    {N z : ℕ} (hN : 0 < N) (hz : N ≤ z) :
    liuCorrectionTruncated N z = liuCorrection N := by
  classical
  unfold liuCorrectionTruncated liuCorrection
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpz, hp, hp2⟩, hpdvd⟩
    exact ⟨⟨hp, hpdvd, hN.ne'⟩, hp2⟩
  · rintro ⟨⟨hp, hpdvd, _⟩, hp2⟩
    have hpN : p ≤ N := Nat.le_of_dvd hN hpdvd
    exact ⟨⟨by omega, hp, hp2⟩, hpdvd⟩

theorem liuCorrectionTruncated_le_liuCorrection
    (N z : ℕ) (hN : 0 < N) :
    liuCorrectionTruncated N z ≤ liuCorrection N := by
  classical
  unfold liuCorrectionTruncated liuCorrection
  rw [← Finset.prod_filter]
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpbase, hpdvd⟩
    rcases Finset.mem_filter.mp hpbase with ⟨_, hpprime, hp2⟩
    exact Finset.mem_filter.mpr
     ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hN.ne'⟩, hp2⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpbase, _⟩
    exact (liuCorrectionFactor_pos (Finset.mem_filter.mp hpbase).2.2).le
  · intro p hp _
    exact one_le_liuCorrectionFactor (Finset.mem_filter.mp hp).2

noncomputable def liuSingularSeries (N : ℕ) : ℝ :=
  liuCorrection N * liuUniversalProduct

theorem liuSingularSeries_pos (N : ℕ) : 0 < liuSingularSeries N := by
  exact mul_pos (liuCorrection_pos N) liuUniversalProduct_pos

theorem liuUniversalProduct_le_liuSingularSeries (N : ℕ) :
    liuUniversalProduct ≤ liuSingularSeries N := by
  rw [liuSingularSeries]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_le_liuCorrection N) liuUniversalProduct_nonneg

theorem tendsto_liuSingularSeriesTruncated (N : ℕ) (hN : 0 < N) :
    Filter.Tendsto (liuSingularSeriesTruncated N) Filter.atTop
      (nhds (liuSingularSeries N)) := by
  rw [liuSingularSeries]
  apply Filter.Tendsto.congr' ?_
    (show Filter.Tendsto
      (fun z => liuCorrection N * liuUniversalProductTruncated z)
      Filter.atTop (nhds (liuCorrection N * liuUniversalProduct)) from
        tendsto_const_nhds.mul tendsto_liuUniversalProductTruncated)
  filter_upwards [Filter.eventually_ge_atTop N] with z hz
  symm
  rw [liuSingularSeriesTruncated_factorization,
    liuCorrectionTruncated_eq_liuCorrection hN hz]

theorem eventually_liuUniversalProductTruncated_le
   (η : ℝ) (hη : 0 < η) :
   ∀ᶠ z : ℕ in Filter.atTop,
     liuUniversalProductTruncated z ≤ (1 + η) * liuUniversalProduct := by
  have hU : 0 < liuUniversalProduct := liuUniversalProduct_pos
  have h := tendsto_liuUniversalProductTruncated.eventually
   (Metric.ball_mem_nhds liuUniversalProduct (mul_pos hη hU))
  filter_upwards [h] with z hz
  rw [Real.dist_eq] at hz
  have hz' := (abs_lt.mp hz).2
  nlinarith

theorem eventually_liuSingularSeriesTruncated_le
   (η : ℝ) (hη : 0 < η) :
   ∀ᶠ z : ℕ in Filter.atTop, ∀ N : ℕ, 0 < N →
     liuSingularSeriesTruncated N z ≤
       (1 + η) * liuSingularSeries N := by
  filter_upwards [eventually_liuUniversalProductTruncated_le η hη] with z hz N hN
  rw [liuSingularSeriesTruncated_factorization, liuSingularSeries]
  calc
   liuCorrectionTruncated N z * liuUniversalProductTruncated z ≤
       liuCorrection N * liuUniversalProductTruncated z :=
     mul_le_mul_of_nonneg_right
       (liuCorrectionTruncated_le_liuCorrection N z hN)
       (liuUniversalProductTruncated_pos z).le
   _ ≤ liuCorrection N * ((1 + η) * liuUniversalProduct) :=
     mul_le_mul_of_nonneg_left hz (liuCorrection_pos N).le
   _ = (1 + η) * (liuCorrection N * liuUniversalProduct) := by ring

noncomputable def liuSingularSeriesTail (z : ℕ) : ℝ :=
  liuUniversalProduct / liuUniversalProductTruncated z

theorem liuSingularSeriesTail_pos (z : ℕ) :
    0 < liuSingularSeriesTail z := by
  exact div_pos liuUniversalProduct_pos (liuUniversalProductTruncated_pos z)

theorem liuSingularSeriesTail_le_one (z : ℕ) :
    liuSingularSeriesTail z ≤ 1 := by
  rw [liuSingularSeriesTail]
  exact (div_le_one (liuUniversalProductTruncated_pos z)).2
    (liuUniversalProduct_le_truncated z)

theorem liuSingularSeriesTruncatedAtN_eq_div_tail
    (N : ℕ) (hN : 0 < N) :
    liuSingularSeriesTruncated N N =
      liuSingularSeries N / liuSingularSeriesTail N := by
  rw [liuSingularSeriesTruncated_factorization,
    liuCorrectionTruncated_eq_liuCorrection hN le_rfl]
  unfold liuSingularSeries liuSingularSeriesTail
  field_simp [liuUniversalProduct_ne_zero,
    ne_of_gt (liuUniversalProductTruncated_pos N)]

theorem singularSeries_eq_two_mul_liuSingularSeries_div_tail
    (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    singularSeries N =
      2 * (liuSingularSeries N / liuSingularSeriesTail N) := by
  rw [singularSeries_eq_two_mul_liuSingularSeriesTruncatedAtN N hNeven hN,
    liuSingularSeriesTruncatedAtN_eq_div_tail N (by omega)]

theorem two_mul_liuSingularSeries_le_singularSeries
    (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    2 * liuSingularSeries N ≤ singularSeries N := by
  rw [singularSeries_eq_two_mul_liuSingularSeries_div_tail N hNeven hN]
  gcongr
  rw [le_div_iff₀ (liuSingularSeriesTail_pos N)]
  exact mul_le_of_le_one_right (liuSingularSeries_pos N).le
    (liuSingularSeriesTail_le_one N)

end MathlibNt.SieveTheory.SingularSeries
end LiLiuSource2

noncomputable section LiLiuSource3
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

abbrev mangoldt := ArithmeticFunction.vonMangoldt

def singularSeries (N : ℕ) : ℝ :=
  2 * MathlibNt.SieveTheory.SingularSeries.liuSingularSeries N

end ConditionalGoldbach
end
end LiLiuSource3

noncomputable section LiLiuSource4
noncomputable section
open Set Complex
namespace ConditionalGoldbach
open scoped Classical

def analyticDomain : Set (ℂ × ℂ) :=
  {p | 0 < p.1.re ∧ p.1.re < 3 / 2 ∧ 0 < p.2.re ∧ p.2.re < 3 / 2}

def betaDomain : Set (ℂ × ℂ) :=
  {p | p.1.re < 1 / 2 ∧ p.2.re < 1 / 2 ∧ 0 < (p.1 + p.2).re}

def alpha (N : ℕ) (c : ℝ := 1) : ℝ := c / Real.log N

def beta : ℝ := 1 / 8

def sigmaStar : ℝ := 1 / 9

def strip (a b : ℝ) : Set ℂ := {s | a < s.re ∧ s.re < b}

def line (x t : ℝ) : ℂ := (x : ℂ) + t * I

end ConditionalGoldbach
end
end LiLiuSource4

noncomputable section LiLiuSource5
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open scoped ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def IsWeight (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Icc (1 / 3) (2 / 3) ∧
  (∀ u, 0 ≤ φ u ∧ φ u ≤ 1) ∧ (∀ u, φ u = φ (1 - u)) ∧ φ ≠ 0

def companion (φ : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt u * φ u

def derivativeWeight (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  companion φ u - u * deriv (companion φ) u

def mellinWeight (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  mellin (fun u => (companion φ u : ℂ)) s

def verticalMellin (σ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f (line σ t)

def differenceConvolution (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), φ u * φ (u + y)

def sumConvolution (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), φ u * φ (y - u)

def signedConvolution (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * differenceConvolution φ y - sumConvolution φ y

def normFunctional (N : ℕ) (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in Ioi (0 : ℝ),
    Real.rpow (N * u) (2 * a) * derivativeWeight φ u ^ 2 /
      (1 + Real.rpow (N * u) (-2 * (beta - a))) / u

end ConditionalGoldbach
end
end LiLiuSource5

noncomputable section LiLiuSource6
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

end ConditionalGoldbach
end
end LiLiuSource6

noncomputable section LiLiuSource7
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff FourierTransform SchwartzMap
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

end ConditionalGoldbach
end
end LiLiuSource7

noncomputable section LiLiuSource8
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

def mellinD (f : ℝ → ℝ) (u : ℝ) : ℝ := f u - u * deriv f u

end ConditionalGoldbach
end
end LiLiuSource8

noncomputable section LiLiuSource10
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma verticalMellin_eq_of_horizontal_tendsto (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun t : ℝ => f (line a t)))
    (hb : Integrable (fun t : ℝ => f (line b t)))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f (line x (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f (line x T)) atTop (𝓝 0)) :
    verticalMellin a f = verticalMellin b f := by
  have hrect (T : ℝ) :
      (∫ x in a..b, f (line x (-T))) - (∫ x in a..b, f (line x T)) +
        I * (∫ y in -T..T, f (line b y)) - I * (∫ y in -T..T, f (line a y)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      f (line a (-T)) (line b T) (by
        intro z hz
        apply (hd z ?_).differentiableWithinAt
        simpa only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_self, add_zero, uIcc_of_le hab, mem_preimage] using hz.1)
    simpa only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_self, add_zero, add_im, mul_im, mul_one, zero_add,
      smul_eq_mul] using h
  have hla := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hh := ((hbot.sub htop).add (hlb.const_mul I)).sub (hla.const_mul I)
  have heq : (0 : ℂ) - 0 + I * (∫ y : ℝ, f (line b y)) -
      I * (∫ y : ℝ, f (line a y)) = 0 := by
    apply tendsto_nhds_unique hh
    simpa only [id_eq, hrect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  have hi : (∫ y : ℝ, f (line b y)) = ∫ y : ℝ, f (line a y) := by
    apply (mul_left_cancel₀ I_ne_zero)
    simpa only [sub_self, zero_add, sub_eq_zero] using heq
  unfold verticalMellin
  rw [hi]

lemma horizontal_tendsto_of_uniform_decay (f : ℂ → ℂ) (a b C : ℝ) (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    Tendsto (fun T : ℝ => ∫ x in a..b, f (line x T)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => ∫ x in a..b, f (line x (-T))) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun T : ℝ => C * (1 + T)⁻¹ ^ 2 * |b - a|) atTop (𝓝 0) := by
    have hzero : Tendsto (fun T : ℝ => (1 + T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using ((hzero.pow 2).const_mul C).mul_const |b - a|
  constructor
  · apply squeeze_zero_norm' _ hmajor
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [abs_of_nonneg hT] using hbound x ⟨hx.1.le, hx.2⟩ T
  · apply squeeze_zero_norm' _ hmajor
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [abs_neg, abs_of_nonneg hT] using hbound x ⟨hx.1.le, hx.2⟩ (-T)

lemma verticalMellin_eq_of_uniform_decay (f : ℂ → ℂ) (a b C : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun t : ℝ => f (line a t)))
    (hb : Integrable (fun t : ℝ => f (line b t)))
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    verticalMellin a f = verticalMellin b f := by
  obtain ⟨htop, hbot⟩ := horizontal_tendsto_of_uniform_decay f a b C hab hbound
  exact verticalMellin_eq_of_horizontal_tendsto f a b hab hd ha hb hbot htop

lemma integrable_of_uniform_vertical_decay (f : ℂ → ℂ) (σ C : ℝ)
    (hc : Continuous (fun t : ℝ => f (line σ t)))
    (hbound : ∀ t : ℝ, ‖f (line σ t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    Integrable (fun t : ℝ => f (line σ t)) := by
  have hint : Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    convert h using 1
    ext t
    rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  exact (hint.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall hbound)

end ConditionalGoldbach
end
end LiLiuSource10

noncomputable section LiLiuSource11
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma compact_mellin_regular (f : ℝ → ℝ) (hf : Continuous f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fun y => (f y : ℂ)) s ∧
    DifferentiableAt ℂ (mellin (fun y => (f y : ℂ))) s := by
  have hc : Continuous (fun y => (f y : ℂ)) := Complex.continuous_ofReal.comp hf
  have htop : (fun y => (f y : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop B] with y hy
    have hz : f y = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hsupp hn).2) hy
    simp [hz]
  have hbot : (fun y => (f y : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun y : ℝ => y ^ (-(0 : ℝ))) := by
    simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hloc := (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ioi (0 : ℝ))
  exact ⟨mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs,
    mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs⟩

lemma mellinD_support_Icc {f : ℝ → ℝ} {A B : ℝ}
    (hs : Function.support f ⊆ Icc A B) : Function.support (mellinD f) ⊆ Icc A B := by
  have ht : tsupport f ⊆ Icc A B := closure_minimal hs isClosed_Icc
  intro x hx
  by_contra hout
  have hz : f x = 0 := by by_contra hn; exact hout (hs hn)
  have hdz : deriv f x = 0 := by by_contra hn; exact hout (ht (support_deriv_subset hn))
  exact hx (by simp [mellinD, hz, hdz])

lemma compact_mellin_uniform_bound (f : ℝ → ℝ) (hf : Continuous f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Icc lo hi →
      ‖mellin (fun u => (f u : ℂ)) s‖ ≤ C := by
  let L : ℝ → ℝ := fun u => ‖(u : ℂ) ^ ((lo : ℂ) - 1) * (f u : ℂ)‖
  let H : ℝ → ℝ := fun u => ‖(u : ℂ) ^ ((hi : ℂ) - 1) * (f u : ℂ)‖
  have hL : IntegrableOn L (Ioi 0) := (compact_mellin_regular f hf A B hsupp lo hlo).1.norm
  have hH : IntegrableOn H (Ioi 0) := (compact_mellin_regular f hf A B hsupp hi (hlo.trans_le hlohi)).1.norm
  let C := ∫ u in Ioi (0 : ℝ), L u + H u
  have hC : 0 ≤ C := integral_nonneg (fun u => add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨C + 1, by positivity, fun s hs => ?_⟩
  apply le_trans _ (by linarith : C ≤ C + 1)
  unfold mellin
  simp only [smul_eq_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (compact_mellin_regular f hf A B hsupp s (hlo.trans_le hs.1)).1.norm (hL.add hH)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  dsimp [L, H]
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, ofReal_re, one_re]
  by_cases hu1 : u ≤ 1
  · have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hu hu1 (sub_le_sub_right hs.1 1)) (norm_nonneg (f u : ℂ))
    exact hp.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)))
  · have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) (sub_le_sub_right hs.2 1)) (norm_nonneg (f u : ℂ))
    exact hp.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)))

end ConditionalGoldbach
end
end LiLiuSource11

noncomputable section LiLiuSource12
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma mellinD_contDiff_finite (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (n+1) f) :
    ContDiff ℝ n (mellinD f) := by
  have hg : ContDiff ℝ n (deriv f) := hf.deriv'
  exact (hf.of_le (by exact_mod_cast (Nat.le_succ n))).sub (contDiff_id.mul hg)

lemma mellinD_iterate_regular_finite (n k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (n+k) f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B) :
    ContDiff ℝ n (mellinD^[k] f) ∧ Function.support (mellinD^[k] f) ⊆ Icc A B := by
  induction k generalizing f with
  | zero => simpa using And.intro hf hsupp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · apply mellinD_contDiff_finite (n+k)
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hf
    · exact mellinD_support_Icc hsupp

lemma mellinD_transform_finite (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    mellin (fun u => (mellinD f u : ℂ)) s = (1 + s) * mellin (fun u => (f u : ℂ)) s := by
  let F : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * (f u : ℂ)
  let G : ℝ → ℂ := fun u => (u : ℂ) ^ s * ((deriv f u : ℝ) : ℂ)
  have hdf : ContDiff ℝ 0 (deriv f) := hf.deriv'
  have hdfs : Function.support (deriv f) ⊆ Icc A B :=
    support_deriv_subset.trans (closure_minimal hsupp isClosed_Icc)
  have hF : IntegrableOn F (Ioi 0) := (compact_mellin_regular f hf.continuous A B hsupp s hs).1
  have hG : IntegrableOn G (Ioi 0) := by
    have h := (compact_mellin_regular (deriv f) hdf.continuous A B hdfs (s + 1) (by simpa using hs.trans (lt_add_one s.re))).1
    simpa only [MellinConvergent, add_sub_cancel_right, smul_eq_mul, G] using h
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hFTC : (∫ u in Ioi (0 : ℝ), s * F u + G u) = 0 := by
    have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) (s * F u + G u) u := by
      have hcp := hasDerivAt_ofReal_cpow_const (ne_of_gt hu) hs0
      convert hcp.mul ((hf.differentiable (by norm_num) u).hasDerivAt.ofReal_comp) using 1
      dsimp [F, G]
      ring
    have hc : ContinuousWithinAt (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) (Ici 0) 0 :=
      ((Complex.continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).mul
        (Complex.continuous_ofReal.continuousAt.comp hf.continuous.continuousAt)).continuousWithinAt
    have htop : Tendsto (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop B] with u hu
      have hz : f u = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hsupp hn).2) hu
      simp [hz]
    have heq := integral_Ioi_of_hasDerivAt_of_tendsto hc hd ((hF.const_mul s).add hG) htop
    simpa only [ofReal_zero, zero_cpow hs0, zero_mul, sub_self] using heq
  rw [integral_add (hF.const_mul s) hG, integral_const_mul] at hFTC
  have heq : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (mellinD f u : ℂ)) =
      ∫ u in Ioi (0 : ℝ), F u - G u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hp : (u : ℂ) ^ (s - 1) * u = (u : ℂ) ^ s := by
      calc
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
        _ = (u : ℂ) ^ ((s - 1) + 1) := (cpow_add _ _ hu0).symm
        _ = _ := by rw [sub_add_cancel]
    dsimp [F, G, mellinD]
    push_cast
    rw [mul_sub, ← mul_assoc, hp]
  unfold mellin
  simp only [smul_eq_mul]
  rw [heq, integral_sub hF hG]
  change (∫ u in Ioi (0 : ℝ), F u) - (∫ u in Ioi (0 : ℝ), G u) =
    (1 + s) * ∫ u in Ioi (0 : ℝ), F u
  linear_combination -hFTC

lemma mellinD_iterate_transform_finite (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    mellin (fun u => (mellinD^[k] f u : ℂ)) s = (1+s)^k*mellin (fun u => (f u : ℂ)) s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := mellinD_iterate_regular_finite 1 k f (by simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hf) A B hsupp
    rw [Function.iterate_succ_apply',mellinD_transform_finite _ hk.1 A B hk.2 s hs,
      ih (hf.of_le (by exact_mod_cast Nat.le_succ k)),pow_succ]
    ring

lemma compact_mellin_finite_decay (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B)
    (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Icc lo hi →
      ‖mellin (fun u => (f u : ℂ)) s‖ ≤ C * (1 + |s.im|)⁻¹ ^ k := by
  obtain ⟨C₀, hC₀, hzero⟩ := compact_mellin_uniform_bound f hf.continuous A B hsupp lo hi hlo hlohi
  obtain ⟨Ck, hCk, hk⟩ := compact_mellin_uniform_bound (mellinD^[k] f)
    (mellinD_iterate_regular_finite 0 k f (by simpa using hf) A B hsupp).1.continuous A B
    (mellinD_iterate_regular_finite 0 k f (by simpa using hf) A B hsupp).2 lo hi hlo hlohi
  refine ⟨2 ^ k * (C₀ + Ck), by positivity, fun s hsl => ?_⟩
  have hnorm := hk s hsl
  rw [mellinD_iterate_transform_finite k f hf A B hsupp s (hlo.trans_le hsl.1), norm_mul, norm_pow] at hnorm
  have him : |s.im| ≤ ‖1 + s‖ := by simpa only [add_im, one_im, zero_add] using Complex.abs_im_le_norm (1 + s)
  have hpower : |s.im| ^ k * ‖mellin (fun u => (f u : ℂ)) s‖ ≤ Ck :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) him k) (norm_nonneg _)).trans hnorm
  have hden : 0 < (1 + |s.im|) ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hden]
  by_cases hsmall : |s.im| ≤ 1
  · have hpow : (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ C₀ * (2 : ℝ) ^ k := mul_le_mul (hzero s hsl) hpow (by positivity) hC₀.le
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ k by positivity) hCk.le]
  · have hlarge : 1 < |s.im| := lt_of_not_ge hsmall
    have hpow : (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ ‖mellin (fun u => (f u : ℂ)) s‖ * (2 * |s.im|) ^ k :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (|s.im| ^ k * ‖mellin (fun u => (f u : ℂ)) s‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * Ck := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma compact_mellin_finite_verticalIntegrable (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) :
    VerticalIntegrable (mellin (fun u => (f u : ℂ))) σ := by
  obtain ⟨C, _, hC⟩ := compact_mellin_finite_decay 2 f hf A B hsupp σ σ hσ le_rfl
  apply integrable_of_uniform_vertical_decay _ σ C
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply (compact_mellin_regular f hf.continuous A B hsupp (line σ t)
      (by simpa [line] using hσ)).2.continuousAt.comp
    unfold line
    fun_prop
  · intro t
    simpa [line] using hC (line σ t) (by simp [line])

lemma compact_mellin_finite_inversion (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) (u : ℝ) (hu : 0 < u) :
    (f u : ℂ) = verticalMellin σ (fun s => mellin (fun y => (f y : ℂ)) s * (u : ℂ) ^ (-s)) := by
  have h := mellinInv_mellin_eq σ (fun u => (f u : ℂ)) hu
    (compact_mellin_regular f hf.continuous A B hsupp σ hσ).1
    (compact_mellin_finite_verticalIntegrable f hf A B hsupp σ hσ)
    (Complex.continuous_ofReal.continuousAt.comp hf.continuous.continuousAt)
  rw [← h]
  unfold mellinInv verticalMellin
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div, Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => mul_comm _ _)

lemma compact_mellin_finite_inversion_integrable (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) (u : ℝ) (hu : 0 < u) :
    Integrable (fun t : ℝ => mellin (fun y => (f y : ℂ)) (line σ t) * (u : ℂ) ^ (-line σ t)) := by
  have hpow : Continuous (fun t : ℝ => (u : ℂ) ^ (-line σ t)) := by
    apply Continuous.const_cpow
    · unfold line
      fun_prop
    · exact Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')
  have hb : ∀ᵐ t : ℝ, ‖(u : ℂ) ^ (-line σ t)‖ ≤ Real.rpow u (-σ) := by
    filter_upwards [] with t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [line]
  simpa only [line, mul_comm] using
    (compact_mellin_finite_verticalIntegrable f hf A B hsupp σ hσ).bdd_mul hpow.aestronglyMeasurable hb

end ConditionalGoldbach
end
end LiLiuSource12

noncomputable section LiLiuSource13
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

abbrev Character (N : ℕ) := DirichletCharacter ℂ N

local instance conductorNeZero {N : ℕ} [NeZero N] (χ : Character N) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

def oddCharacters (N : ℕ) [NeZero N] : Finset (Character N) :=
  Finset.univ.filter (fun χ => χ (-1) = -1)

def characterPolynomial {N : ℕ} (χ : Character N) (φ : ℝ → ℝ) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
    (mangoldt n : ℂ) * χ n * (φ (n / N) : ℂ)

def characterMoment (N : ℕ) [NeZero N] (φ : ℝ → ℝ) : ℝ :=
  2 / N.totient * ∑ χ ∈ oddCharacters N, ‖characterPolynomial χ φ‖ ^ 2

def GRH (N : ℕ) : Prop :=
  ∀ d : ℕ, ∀ (_ : NeZero d), d ∣ N → ∀ χ : Character d, χ.IsPrimitive →
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2

def logDerivative {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ) : ℂ :=
  deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)

def characterKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  2 / N.totient * ∑ χ ∈ oddCharacters N,
    logDerivative χ s * conj (logDerivative χ (conj z))

end ConditionalGoldbach
end
end LiLiuSource13

noncomputable section LiLiuSource14
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorCharacters {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma character_conj_unit {N : ℕ} [NeZero N] (χ : Character N)
    {b : ZMod N} (hb : IsUnit b) : conj (χ b) = χ b⁻¹ := by
  change star (χ b) = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]

lemma full_character_orthogonality {N : ℕ} [NeZero N]
    (a b : ZMod N) (hb : IsUnit b) :
    ∑ χ : Character N, χ a * conj (χ b) =
      if a = b then (N.totient : ℂ) else 0 := by
  simp_rw [character_conj_unit _ hb]
  calc
    (∑ χ : Character N, χ a * χ b⁻¹) = ∑ χ : Character N, χ b⁻¹ * χ a := by
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by simpa only [eq_comm] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a

lemma odd_character_selector {N : ℕ} [NeZero N] (a b : ZMod N) :
    (2 : ℂ) * ∑ χ ∈ oddCharacters N, χ a * conj (χ b) =
      (∑ χ : Character N, χ a * conj (χ b)) -
      ∑ χ : Character N, χ (-a) * conj (χ b) := by
  rw [oddCharacters, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  rcases χ.even_or_odd with hχ | hχ
  · have hnot : χ (-1) ≠ -1 := hχ.not_odd
    rw [ite_eq_right hnot, hχ.eval_neg]
    ring
  · have hodd : χ (-1) = -1 := hχ
    rw [ite_eq_left hodd, hχ.eval_neg]
    ring

theorem lemma_3_1_odd_orthogonality (N : ℕ) [NeZero N]
    (_hN : Even N) (_hN4 : 4 ≤ N) (n m : ℕ) :
    (2 / (N.totient : ℂ)) * ∑ χ ∈ oddCharacters N, χ n * conj (χ m) =
      if Nat.Coprime (n * m) N then
        (if (n : ZMod N) = m then (1 : ℂ) else 0) -
          (if (n : ZMod N) = -(m : ZMod N) then 1 else 0)
      else 0 := by
  have hφ : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N.totient)
  by_cases hnm : Nat.Coprime (n * m) N
  · rcases Nat.coprime_mul_iff_left.mp hnm with ⟨hn, hm⟩
    rw [ite_eq_left hnm]
    have hm' : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).2 hm
    have h := odd_character_selector (n : ZMod N) (m : ZMod N)
    rw [full_character_orthogonality _ _ hm', full_character_orthogonality _ _ hm'] at h
    have hneg : (-(n : ZMod N) = (m : ZMod N)) ↔ (n : ZMod N) = -(m : ZMod N) := neg_eq_iff_eq_neg
    simp only [hneg] at h
    calc
      (2 / (N.totient : ℂ)) * ∑ χ ∈ oddCharacters N, χ n * conj (χ m) =
          ((2 : ℂ) * ∑ χ ∈ oddCharacters N, χ n * conj (χ m)) / N.totient := by ring
      _ = _ := by rw [h]; split_ifs <;> simp [hφ]
  · rw [ite_eq_right hnm]
    suffices (∑ χ ∈ oddCharacters N, χ n * conj (χ m)) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro χ _
    have hc : ¬Nat.Coprime n N ∨ ¬Nat.Coprime m N := by
      simpa only [Nat.coprime_mul_iff_left, not_and_or] using hnm
    rcases hc with hn | hm
    · have hz : χ (n : ZMod N) = 0 := MulChar.map_nonunit χ (by simpa [ZMod.isUnit_iff_coprime] using hn)
      simp [hz]
    · have hz : χ (m : ZMod N) = 0 := MulChar.map_nonunit χ (by simpa [ZMod.isUnit_iff_coprime] using hm)
      simp [hz]

end ConditionalGoldbach
end
end LiLiuSource14

noncomputable section LiLiuSource15
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorLFunctionDomain {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma odd_character_ne_one {N : ℕ} [NeZero N] (χ : Character N)
    (hχ : χ (-1) = -1) : χ ≠ 1 := by
  intro heq
  have ht : (1 : ℂ) = -1 := by
    simpa [heq, MulChar.one_apply isUnit_neg_one] using hχ
  norm_num at ht

lemma primitiveCharacter_ne_one_of_ne_one {N : ℕ} [NeZero N] (χ : Character N)
    (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro hprim
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, hprim, DirichletCharacter.changeLevel_one]

lemma primitive_LFunction_ne_zero_in_strip_of_GRH {N d : ℕ} [NeZero d]
    (hGRH : GRH N) (hd : d ∣ N) (χ : Character d) (hχ : χ.IsPrimitive)
    {u : ℂ} (hu : 1 / 2 < u.re) (hu1 : u.re < 1) : χ.LFunction u ≠ 0 := by
  intro hzero
  have hzero_re := hGRH d inferInstance hd χ hχ u (by linarith) hu1 hzero
  linarith

lemma primitive_LFunction_ne_zero_of_GRH {N d : ℕ} [NeZero d]
    (hGRH : GRH N) (hd : d ∣ N) (χ : Character d) (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {u : ℂ} (hu : 1 / 2 < u.re) : χ.LFunction u ≠ 0 := by
  by_cases hu1 : 1 ≤ u.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ1) hu1
  · exact primitive_LFunction_ne_zero_in_strip_of_GRH hGRH hd χ hχ hu (lt_of_not_ge hu1)

lemma eulerFactor_ne_zero {N : ℕ} [NeZero N] (χ : Character N)
    {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    1 - χ p * (p : ℂ) ^ (-u) ≠ 0 := by
  have hnorm : ‖χ p * (p : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_mul]
    calc
      ‖χ p‖ * ‖(p : ℂ) ^ (-u)‖ ≤ 1 * ‖(p : ℂ) ^ (-u)‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one p) (norm_nonneg _)
      _ = (p : ℝ) ^ (-u.re) := by
        rw [one_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  intro hzero
  have hone : χ p * (p : ℂ) ^ (-u) = 1 := (sub_eq_zero.mp hzero).symm
  rw [hone, norm_one] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm

lemma LFunction_ne_zero_of_GRH {N : ℕ} [NeZero N]
    (hGRH : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {u : ℂ} (hu : 1 / 2 < u.re) : χ.LFunction u ≠ 0 := by
  have hprim : χ.primitiveCharacter ≠ 1 := primitiveCharacter_ne_one_of_ne_one χ hχ
  have hLprim := primitive_LFunction_ne_zero_of_GRH hGRH χ.conductor_dvd_level
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim hu
  have hprod : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-u)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact eulerFactor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp)
      (by linarith)
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
      (Or.inl hprim)]
  exact mul_ne_zero hLprim hprod

lemma logDerivative_analyticAt_of_ne_zero {N : ℕ} [NeZero N]
    (χ : Character N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : χ.LFunction (1 / 2 + s) ≠ 0) : AnalyticAt ℂ (logDerivative χ) s := by
  have hshift : AnalyticAt ℂ (fun z : ℂ => 1 / 2 + z) s :=
    analyticAt_const.add analyticAt_id
  have hL := DirichletCharacter.differentiable_LFunction hχ
  exact ((hL.deriv.analyticAt _).comp hshift).div ((hL.analyticAt _).comp hshift) hs

lemma logDerivative_analyticAt_of_GRH {N : ℕ} [NeZero N]
    (hGRH : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (logDerivative χ) s := by
  apply logDerivative_analyticAt_of_ne_zero χ hχ
  apply LFunction_ne_zero_of_GRH hGRH χ hχ
  norm_num
  linarith

lemma odd_logDerivative_analyticAt_of_GRH {N : ℕ} [NeZero N]
    (hGRH : GRH N) (χ : Character N) (hχ : χ ∈ oddCharacters N)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (logDerivative χ) s := by
  exact logDerivative_analyticAt_of_GRH hGRH χ
    (odd_character_ne_one χ (Finset.mem_filter.mp hχ).2) hs

lemma characterKernel_differentiableOn_of_GRH {N : ℕ} [NeZero N]
    (hGRH : GRH N) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => characterKernel N p.1 p.2)
      {p | 0 < p.1.re ∧ 0 < p.2.re} := by
  intro p hp
  apply DifferentiableAt.differentiableWithinAt
  unfold characterKernel
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro χ hχ
  have hfirst := (odd_logDerivative_analyticAt_of_GRH hGRH χ hχ hp.1).differentiableAt
  have hconj := (odd_logDerivative_analyticAt_of_GRH hGRH χ hχ
    (show 0 < (conj p.2).re by simpa using hp.2)).differentiableAt.conj_conj
  have hsecond : DifferentiableAt ℂ (fun z => conj (logDerivative χ (conj z))) p.2 := by
    simpa only [Function.comp_def, Complex.conj_conj] using hconj
  exact (hfirst.comp p differentiableAt_fst).mul (hsecond.comp p differentiableAt_snd)

end ConditionalGoldbach
end
end LiLiuSource15

noncomputable section LiLiuSource16
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorCharacterSeries {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma logDerivative_eq_neg_tsum {N : ℕ} [NeZero N] (χ : Character N)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    logDerivative χ s = -∑' n : ℕ,
      (mangoldt n : ℂ) * χ n / (n : ℂ) ^ (1 / 2 + s) := by
  have hs' : 1 < (1 / 2 + s).re := by norm_num; linarith
  rw [logDerivative, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs',
    DirichletCharacter.LFunction_eq_LSeries χ hs']
  have heq := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs'
  rw [neg_div] at heq
  calc
    _ = -LSeries ((fun n : ℕ => χ n) * fun n => (mangoldt n : ℂ)) (1 / 2 + s) := by rw [heq]; ring
    _ = _ := by
      congr 1
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst n
        simp [LSeries.term, mangoldt]
      · simp only [LSeries.term, hn, ite_false, Pi.mul_apply]
        congr 1
        ring

lemma summable_logDerivative_terms {N : ℕ} [NeZero N] (χ : Character N)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ => (mangoldt n : ℂ) * χ n / (n : ℂ) ^ (1 / 2 + s)) := by
  have hs' : 1 < (1 / 2 + s).re := by norm_num; linarith
  apply (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs').congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term, mangoldt]
  · simp only [LSeries.term, hn, ite_false, Pi.mul_apply]
    congr 1
    ring

lemma conj_natCast_cpow (n : ℕ) (z : ℂ) :
    conj ((n : ℂ) ^ z) = (n : ℂ) ^ conj z := by
  simpa using (Complex.conj_cpow (n : ℂ) (conj z)
    (by rw [Complex.natCast_arg]; exact ne_of_lt Real.pi_pos)).symm

end ConditionalGoldbach
end
end LiLiuSource16

noncomputable section LiLiuSource17
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff FourierTransform
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma mellin_dirichlet_rescale (n N : ℕ) (hn : 0 < n) (hN : 0 < N) (s a : ℂ) :
    a / (n : ℂ) ^ (1 / 2 : ℂ) * (((n : ℝ) / N : ℝ) : ℂ) ^ (-s) =
      (N : ℂ) ^ s * (a / (n : ℂ) ^ (1 / 2 + s)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hncp (z : ℂ) : (n : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  rw [Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (a := (n : ℝ)) (b := (N : ℝ)) (by positivity) (by positivity),
    Complex.ofReal_natCast, Complex.ofReal_natCast, cpow_neg, cpow_neg, div_inv_eq_mul, cpow_add _ _ hn0]
  field_simp

end ConditionalGoldbach
end
end LiLiuSource17

noncomputable section LiLiuSource18
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

theorem finite_mellin_inversion_hasSum {ι : Type*} [Countable ι]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (l r : ℝ) (hsupp : Function.support f ⊆ Icc l r) (σ : ℝ) (hσ : 0 < σ) (u : ι → ℝ) (b : ι → ℂ)
    (hu : ∀ i, 0 < u i)
    (hb : Summable (fun i => ‖b i‖ * Real.rpow (u i) (-σ))) :
    HasSum (fun i => b i * (f (u i) : ℂ))
      (verticalMellin σ (fun s => ∑' i, b i * mellin (fun u => (f u:ℂ)) s * (u i : ℂ) ^ (-s))) := by
  let F : ι → ℝ → ℂ := fun i t =>
    b i * mellin (fun u => (f u:ℂ)) (line σ t) * (u i : ℂ) ^ (-line σ t)
  let B : ι → ℝ → ℝ := fun i t =>
    (‖b i‖ * Real.rpow (u i) (-σ)) * ‖mellin (fun u => (f u:ℂ)) (line σ t)‖
  have hint (i : ι) : Integrable (F i) := by
    simpa only [F, mul_assoc] using
      (compact_mellin_finite_inversion_integrable f hf l r hsupp σ hσ (u i) (hu i)).const_mul (b i)
  have heq (i : ι) (t : ℝ) : ‖F i t‖ = B i t := by
    simp only [F, B, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hu i)]
    simp only [line, neg_re, add_re, ofReal_re, mul_re, ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_self, add_zero]
    rw [Real.rpow_eq_pow]
    ring
  have hBi : Integrable (fun t => ∑' i, B i t) := by
    simp only [B, tsum_mul_right]
    exact (compact_mellin_finite_verticalIntegrable f hf l r hsupp σ hσ).norm.const_mul _
  have h := hasSum_integral_of_dominated_convergence B
    (fun i => (hint i).aestronglyMeasurable)
    (fun i => Eventually.of_forall (fun t => (heq i t).le))
    (Eventually.of_forall (fun t => hb.mul_right _)) hBi
    (Eventually.of_forall (fun t =>
      (Summable.of_norm (by simpa only [heq] using hb.mul_right ‖mellin (fun u => (f u:ℂ)) (line σ t)‖)).hasSum))
  have hscaled := h.mul_left ((2 * (Real.pi : ℂ))⁻¹)
  convert hscaled using 1
  · ext i
    rw [compact_mellin_finite_inversion f hf l r hsupp σ hσ (u i) (hu i)]
    simp only [verticalMellin, F, mul_assoc, integral_const_mul]
    ring
  · rfl

end ConditionalGoldbach
end
end LiLiuSource18

noncomputable section LiLiuSource19
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex Metric
namespace ConditionalGoldbach

lemma zero_free_disk_log (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : ∀ z ∈ ball 0 R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧
      (∀ z ∈ ball 0 R, HasDerivAt g (deriv f z / f z) z) ∧
      (∀ z ∈ ball 0 R, Complex.exp (g z) = f z / f 0) := by
  have hld : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 R) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hn
  obtain ⟨g,hg0,hg⟩ := hld.isExactOn_ball.with_val_at 0 0
  have hzero (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      HasDerivAt (fun z => Complex.exp (-g z) * f z) 0 z := by
    convert ((hg z hz).neg.cexp).mul ((hf z hz).differentiableAt.hasDerivAt) using 1
    field_simp [hn z hz]
    ring
  have heq (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      Complex.exp (-g z) * f z = f 0 := by
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun z hz => (hzero z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hzero z hz).deriv) hz (mem_ball_self hR)
    simpa only [hg0, neg_zero, Complex.exp_zero, one_mul] using h
  refine ⟨g,hg0,hg,fun z hz => ?_⟩
  have hc := hn 0 (mem_ball_self hR)
  have hh := heq z hz
  rw [Complex.exp_neg] at hh
  apply (eq_div_iff hc).mpr
  field_simp [Complex.exp_ne_zero] at hh
  linear_combination -hh

lemma logarithm_re_le_of_bounds (f g : ℂ → ℂ) (U l : ℝ) (hl : 0 < l)
    (hlf : l ≤ ‖f 0‖) (z : ℂ) (hn : f z ≠ 0) (hb : ‖f z‖ ≤ U)
    (hg : Complex.exp (g z) = f z / f 0) : (g z).re ≤ Real.log (U/l) := by
  have hf0 : 0 < ‖f 0‖ := hl.trans_le hlf
  have hp : 0 < ‖f z‖ / ‖f 0‖ := div_pos (norm_pos_iff.mpr hn) hf0
  have he := congrArg (fun w : ℂ => Real.log ‖w‖) hg
  rw [Complex.norm_exp, Real.log_exp, norm_div] at he
  rw [he]
  apply Real.log_le_log hp
  calc
    _ ≤ U / ‖f 0‖ := div_le_div_of_nonneg_right hb hf0.le
    _ ≤ U / l := div_le_div_of_nonneg_left ((norm_nonneg _).trans hb) hl hlf

lemma logDerivative_disk_bound (f : ℂ → ℂ) (R r U l : ℝ)
    (hR : 0 < R) (_hr : 0 ≤ r) (hrR : r < R) (hl : 0 < l) (hlU : l < U)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : ∀ z ∈ ball 0 R, f z ≠ 0)
    (hlf : l ≤ ‖f 0‖) (hbound : ∀ z ∈ ball 0 R, ‖f z‖ ≤ U)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖deriv f z / f z‖ ≤ 8 * R / (R-r)^2 * Real.log (U/l) := by
  obtain ⟨g,hg0,hg,hge⟩ := zero_free_disk_log f R hR hf hn
  let M : ℝ := Real.log (U/l)
  let ρ : ℝ := (R-r)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hM : 0 < M := Real.log_pos ((one_lt_div hl).mpr hlU)
  have hgd : DifferentiableOn ℂ g (ball 0 R) :=
    fun v hv => (hg v hv).differentiableAt.differentiableWithinAt
  have hgB (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) :
      ‖g v‖ ≤ 2*M*‖v‖/(R-‖v‖) :=
    Complex.borelCaratheodory_zero hM hgd
      (fun v hv => logarithm_re_le_of_bounds f g U l hl hlf v (hn v hv) (hbound v hv) (hge v hv)) hR hv hg0
  have hsub : closedBall z ρ ⊆ ball (0 : ℂ) R := by
    intro v hv
    have hdist : ‖v-z‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hv
    have hvn := norm_add_le (v-z) z
    rw [sub_add_cancel] at hvn
    apply mem_ball_zero_iff.mpr
    dsimp [ρ] at hdist
    linarith
  have hnorm : ∀ v ∈ sphere z ρ, ‖g v‖ ≤ 4*M*R/(R-r) := by
    intro v hv
    have hclose : v ∈ closedBall z ρ := sphere_subset_closedBall hv
    have hvball := hsub hclose
    have hdist : ‖v-z‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hclose
    have hvn := norm_add_le (v-z) z
    rw [sub_add_cancel] at hvn
    have hvmax : ‖v‖ ≤ (R+r)/2 := by dsimp [ρ] at hdist; linarith
    have hden : 0 < R-‖v‖ := by have := mem_ball_zero_iff.mp hvball; linarith
    apply (hgB v hvball).trans
    apply (div_le_div_iff₀ hden (sub_pos.mpr hrR)).mpr
    nlinarith [norm_nonneg v, mul_nonneg hM.le (sub_nonneg.mpr hrR.le),
      mul_nonneg hM.le (sub_nonneg.mpr hvmax)]
  have hc : DiffContOnCl ℂ g (ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ.ne']
    exact hgd.mono hsub
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hc hnorm
  rw [(hg z (mem_ball_zero_iff.mpr (hz.trans_lt hrR))).deriv] at hd
  convert hd using 1
  dsimp [ρ,M]
  field_simp
  ring

end ConditionalGoldbach
end
end LiLiuSource19

noncomputable section LiLiuSource29
open Complex Finset

namespace DirichletLWeakStripDerivative

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma character_norm_le_one (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖χ n‖ ≤ 1 := by
  exact DirichletCharacter.norm_le_one χ (n : ZMod q)

lemma sum_one_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ n ∈ range q, χ n = 0 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        ∑ i : Fin (q + 1), χ (i : ℕ) =
            ∑ i : Fin (q + 1), χ ((ZMod.finEquiv (q + 1)) i) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          apply ZMod.val_injective
          rw [ZMod.val_natCast_of_lt i.isLt]
          rfl
        _ = ∑ a : ZMod (q + 1), χ a :=
          Equiv.sum_comp (ZMod.finEquiv (q + 1)).toEquiv χ
        _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_aligned_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (k : ℕ) :
    ∑ i ∈ range q, χ (k * q + i) = 0 := by
  have hterm (i : ℕ) : χ (k * q + i) = χ i := by
    simp only [ZMod.natCast_self, mul_zero, zero_add]
  simpa only [hterm] using sum_one_period_eq_zero χ hχ

lemma sum_mul_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∀ k : ℕ, ∑ i ∈ range (k * q), χ i = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      simpa only [Nat.cast_add, Nat.cast_mul, add_comm] using sum_aligned_period_eq_zero χ hχ k

lemma norm_sum_range_character_le_modulus (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ n‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have hN : N = (N / q) * q + N % q := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  rw [hN, sum_range_add, sum_mul_period_eq_zero χ hχ, zero_add]
  have hshift (i : ℕ) : χ (((N / q) * q + i : ℕ)) = χ i := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  simp_rw [hshift]
  calc
    ‖∑ i ∈ range (N % q), χ i‖ ≤ ∑ i ∈ range (N % q), ‖χ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (N % q), (1 : ℝ) := sum_le_sum fun i _ => character_norm_le_one χ i
    _ = ((N % q : ℕ) : ℝ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.le_of_lt (Nat.mod_lt N hq))

omit [NeZero q] in

lemma abel_Ico (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Ico m n, f i * χ i =
      f (n - 1) * (∑ i ∈ range n, χ i) - f m * (∑ i ∈ range m, χ i) -
        ∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) * (∑ j ∈ range (i + 1), χ j) := by
  simpa only [smul_eq_mul] using Finset.sum_Ico_by_parts f (fun i : ℕ => χ i) hmn

omit [NeZero q] in

lemma dirichlet_cpow_abel_Ico (χ : DirichletCharacter ℂ q) (s : ℂ) {m n : ℕ}
    (hmn : m < n) :
    ∑ k ∈ Ico m n, (k : ℂ) ^ (-s) * χ k =
      (n - 1 : ℕ) ^ (-s) * (∑ k ∈ range n, χ k) -
        (m : ℂ) ^ (-s) * (∑ k ∈ range m, χ k) -
        ∑ k ∈ Ico m (n - 1),
          (((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) *
            (∑ j ∈ range (k + 1), χ j) := by
  exact abel_Ico χ (fun k : ℕ => (k : ℂ) ^ (-s)) hmn

end DirichletLWeakStripDerivative
end LiLiuSource29

noncomputable section LiLiuSource30
open Complex Finset Set MeasureTheory

namespace DirichletLAbelWeightVariation

noncomputable def cpowWeight (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)

noncomputable def cpowWeightDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * (x : ℂ) ^ (-s - 1)

lemma hasDerivAt_cpowWeight (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cpowWeight s) (cpowWeightDeriv s x) x := by
  have h := (@HasDerivAt.cpow_const _ _ _ (-s) (hasDerivAt_id (x : ℂ))
    (Or.inl (by simpa [Complex.slitPlane] using hx))).comp_ofReal
  convert! h using 1; simp [cpowWeightDeriv]

lemma norm_cpowWeightDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖cpowWeightDeriv s x‖ = ‖s‖ * x ^ (-s.re - 1) := by
  rw [cpowWeightDeriv, norm_mul, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_cpowWeight_succ_sub_le_integral (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hpos : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hkle] at hx
    exact hk0.trans_le hx.1
  have hder : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (cpowWeight s) (cpowWeightDeriv s x) x :=
    fun x hx => hasDerivAt_cpowWeight s (hpos x hx)
  have heq : cpowWeightDeriv s = fun x => (-s) * cpowWeight (s + 1) x := by
    funext x
    unfold cpowWeightDeriv cpowWeight
    rw [show -(s + 1) = -s - 1 by ring]
  have hcont : ContinuousOn (cpowWeightDeriv s) (uIcc (k : ℝ) (k + 1 : ℝ)) := by
    intro x hx
    rw [heq]
    exact (continuousAt_const.mul
      (hasDerivAt_cpowWeight (s + 1) (hpos x hx)).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (cpowWeightDeriv s) volume (k : ℝ) (k + 1 : ℝ) :=
    hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  calc
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ =
        ‖∫ x in (k : ℝ)..(k + 1 : ℝ), cpowWeightDeriv s x‖ := by rw [hFTC]
    _ ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖cpowWeightDeriv s x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hkle
    _ = ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖cpowWeightDeriv s x‖ = ‖s‖ * x ^ (-s.re - 1)
      exact norm_cpowWeightDeriv s (hpos x hx)

lemma norm_cpowWeight_succ_sub_le (s : ℂ) (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  calc
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
        ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) :=
      norm_cpowWeight_succ_sub_le_integral s hk
    _ = ‖s‖ * (((k + 1 : ℝ) ^ (-s.re) - (k : ℝ) ^ (-s.re)) / (-s.re)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow]
      · congr 1
        ring
      · right
        constructor
        · linarith
        · rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
          exact fun h0 => (not_le_of_gt hk0) h0.1
    _ = (‖s‖ / s.re) * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
      field_simp
      ring

lemma sum_norm_cpowWeight_sub_le_sub (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * ((m : ℝ) ^ (-s.re) - (n : ℝ) ^ (-s.re)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      calc
        _ ≤ (‖s‖ / s.re) * ((m : ℝ) ^ (-s.re) - (n : ℝ) ^ (-s.re)) +
            (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - (n + 1 : ℝ) ^ (-s.re)) := add_le_add ih (norm_cpowWeight_succ_sub_le s hs (hm.trans hmn))
        _ = _ := by
          norm_num [Nat.cast_add, Nat.cast_one, add_comm]
          ring

lemma sum_norm_cpowWeight_sub_le (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * (m : ℝ) ^ (-s.re) := by
  refine (sum_norm_cpowWeight_sub_le_sub s hs hm hmn).trans ?_
  have hc : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have hn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
  nlinarith

noncomputable def logCpowWeight (s : ℂ) (x : ℝ) : ℂ :=
  -(Real.log x : ℂ) * cpowWeight s x

noncomputable def logCpowWeightDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (s * (Real.log x : ℂ) - 1) * (x : ℂ) ^ (-s - 1)

lemma hasDerivAt_logCpowWeight (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logCpowWeight s) (logCpowWeightDeriv s x) x := by
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x : ℂ)⁻¹) x := by
    simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hpow := hasDerivAt_cpowWeight s hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hmul : (x⁻¹ : ℂ) * cpowWeight s x = (x : ℂ) ^ (-s - 1) := by
    rw [← Complex.cpow_neg_one]
    unfold cpowWeight
    rw [← Complex.cpow_add _ _ hxC]
    congr 1
    ring
  have hderiv :
      -((x : ℂ)⁻¹) * cpowWeight s x +
          (-(Real.log x : ℂ)) * cpowWeightDeriv s x =
        logCpowWeightDeriv s x := by
    change -((x : ℂ)⁻¹) * cpowWeight s x +
        (-(Real.log x : ℂ)) * ((-s) * (x : ℂ) ^ (-s - 1)) =
      (s * (Real.log x : ℂ) - 1) * (x : ℂ) ^ (-s - 1)
    rw [show -((x : ℂ)⁻¹) * cpowWeight s x =
      -(((x : ℂ)⁻¹) * cpowWeight s x) by ring, hmul]
    ring
  change HasDerivAt
    (fun y : ℝ => -(Real.log y : ℂ) * cpowWeight s y)
    (logCpowWeightDeriv s x) x
  rw [← hderiv]
  exact hlog.neg.mul hpow

lemma norm_logCpowWeightDeriv_le (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCpowWeightDeriv s x‖ ≤
      (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [logCpowWeightDeriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [neg_re, sub_re, one_re]
  have hc : ‖s * (Real.log x : ℂ) - 1‖ ≤ ‖s‖ * Real.log x + 1 := by
    calc
      _ ≤ ‖s * (Real.log x : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ * Real.log x + 1 := by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, norm_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

noncomputable def logVariationBudget (s : ℂ) (x : ℝ) : ℝ :=
  x ^ (-s.re) *
    (1 / s.re + ‖s‖ * (Real.log x / s.re + 1 / s.re ^ 2))

lemma hasDerivAt_logVariationBudget (s : ℂ) (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logVariationBudget s)
      (-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x := by
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := -s.re) (Or.inl hx.ne')
  have hl := Real.hasDerivAt_log hx.ne'
  have ha : HasDerivAt
      (fun y : ℝ => 1 / s.re + ‖s‖ * (Real.log y / s.re + 1 / s.re ^ 2))
      (‖s‖ * (x⁻¹ / s.re)) x := by
    convert ((hl.div_const s.re).add_const (1 / s.re ^ 2)).const_mul ‖s‖ |>.const_add
      (1 / s.re) using 1
  have hxp : x * x ^ (-s.re - 1) = x ^ (-s.re) := by
    calc
      x * x ^ (-s.re - 1) = x ^ (-s.re - 1) * x := mul_comm _ _
      _ = x ^ (-s.re - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((-s.re - 1) + 1) := (Real.rpow_add hx _ _).symm
      _ = x ^ (-s.re) := by ring_nf
  have hderiv :
      -s.re * x ^ (-s.re - 1) *
          (1 / s.re + ‖s‖ * (Real.log x / s.re + 1 / s.re ^ 2)) +
        x ^ (-s.re) * (‖s‖ * (x⁻¹ / s.re)) =
      -(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
    rw [← hxp]
    field_simp [hs.ne', hx.ne']
    ring
  change HasDerivAt
    (fun y : ℝ => y ^ (-s.re) *
      (1 / s.re + ‖s‖ * (Real.log y / s.re + 1 / s.re ^ 2)))
    (-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x
  rw [← hderiv]
  exact hp.mul ha

lemma norm_logCpowWeight_succ_sub_le (s : ℂ) (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s k - logVariationBudget s (k + 1) := by
  have hkle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hone : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 1 ≤ x := by
    intro x hx
    rw [Set.uIcc_of_le hkle] at hx
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact hk1.trans hx.1
  have hpos : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 0 < x :=
    fun x hx => zero_lt_one.trans_le (hone x hx)
  have hder : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (logCpowWeight s) (logCpowWeightDeriv s x) x :=
    fun x hx => hasDerivAt_logCpowWeight s (hpos x hx)
  have hint : IntervalIntegrable (logCpowWeightDeriv s) volume (k : ℝ) (k + 1 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hlog := ((Real.hasDerivAt_log (hpos x hx).ne').ofReal_comp).continuousAt
    have hpow := (hasDerivAt_cpowWeight (s + 1) (hpos x hx)).continuousAt
    have heq : logCpowWeightDeriv s =
        fun y : ℝ => (s * (Real.log y : ℂ) - 1) * cpowWeight (s + 1) y := by
      funext y
      unfold logCpowWeightDeriv cpowWeight
      congr 1
      ring
    rw [heq]
    exact (((continuousAt_const.mul hlog).sub continuousAt_const).mul hpow).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hi : IntervalIntegrable
      (fun x : ℝ => (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1))
      volume (k : ℝ) (k + 1 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.hasDerivAt_log (hpos x hx).ne').continuousAt)).mul
      (Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')).continuousAt).continuousWithinAt
  have hmajor :
      ‖∫ x in (k : ℝ)..(k + 1 : ℝ), logCpowWeightDeriv s x‖ ≤
        ∫ x in (k : ℝ)..(k + 1 : ℝ),
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hkle).trans ?_
    apply intervalIntegral.integral_mono_on hkle
    · exact hint.norm
    · exact hi
    · intro x hx
      apply norm_logCpowWeightDeriv_le s
      apply hone x
      rwa [Set.uIcc_of_le hkle]
  have hprim :
      (∫ x in (k : ℝ)..(k + 1 : ℝ),
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) =
        logVariationBudget s k - logVariationBudget s (k + 1) := by
    have hd : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
        HasDerivAt (fun y => -logVariationBudget s y)
          ((1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x := by
      intro x hx
      have hneg := (hasDerivAt_logVariationBudget s hs (hpos x hx)).neg
      have hderiv :
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) =
            -(-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) := by ring
      rw [hderiv]
      change HasDerivAt (-logVariationBudget s)
        (-(-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1))) x
      exact hneg
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi using 1; ring
  rw [← hFTC]
  exact hmajor.trans_eq hprim

lemma sum_norm_logCpowWeight_sub_le_sub (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s m - logVariationBudget s n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      calc
        _ ≤ (logVariationBudget s m - logVariationBudget s n) +
            (logVariationBudget s n - logVariationBudget s (n + 1)) := add_le_add ih (norm_logCpowWeight_succ_sub_le s hs (hm.trans hmn))
        _ = _ := by
          norm_num [Nat.cast_add]

lemma sum_norm_logCpowWeight_sub_le (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s m := by
  refine (sum_norm_logCpowWeight_sub_le_sub s hs hm hmn).trans ?_
  have hn : 0 ≤ logVariationBudget s n := by
    unfold logVariationBudget
    positivity
  linarith

end DirichletLAbelWeightVariation
end LiLiuSource30

noncomputable section LiLiuSource31
open Complex Finset Filter Set
open scoped Topology

namespace DirichletLConditionalValueSeries

open DirichletLWeakStripDerivative DirichletLAbelWeightVariation

variable {q : ℕ} [NeZero q]

lemma character_nat_zero_of_ne_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ (0 : ℕ) = 0 := by
  have hq1 : q ≠ 1 := by
    intro h
    subst q
    exact hχ (Subsingleton.elim _ _)
  have hq0 : q ≠ 0 := NeZero.ne q
  let : Fact (1 < q) :=
    ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩⟩
  simpa only [Nat.cast_zero] using
    (MulChar.map_nonunit χ (a := (0 : ZMod q)) not_isUnit_zero)

lemma cpowWeight_nat_eq (s : ℂ) (k : ℕ) :
    cpowWeight s k = (k : ℂ) ^ (-s) := by
  unfold cpowWeight
  norm_num

lemma norm_sum_Ico_cpowWeight_character_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ k ∈ Ico m n, cpowWeight s k * χ k‖ ≤
      q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
  have hab := dirichlet_cpow_abel_Ico χ s hmn
  simp_rw [← cpowWeight_nat_eq] at hab
  rw [hab]
  calc
    _ ≤ ‖cpowWeight s (n - 1 : ℕ) * (∑ k ∈ range n, χ k)‖ +
          ‖cpowWeight s m * (∑ k ∈ range m, χ k)‖ +
          ‖∑ k ∈ Ico m (n - 1),
            (cpowWeight s (k + 1 : ℕ) - cpowWeight s k) *
              (∑ j ∈ range (k + 1), χ j)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖cpowWeight s (n - 1 : ℕ)‖ * q + ‖cpowWeight s m‖ * q +
          ∑ k ∈ Ico m (n - 1),
            (‖cpowWeight s (k + 1 : ℕ) - cpowWeight s k‖ * q) := by
      gcongr
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ n
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ m
      · refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ (k + 1)
    _ = q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          ∑ k ∈ Ico m (n - 1),
            ‖cpowWeight s (k + 1 : ℕ) - cpowWeight s k‖) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
      gcongr
      simpa only [Nat.pred_eq_sub_one, Nat.cast_add, Nat.cast_one] using
        sum_norm_cpowWeight_sub_le s hs hm (Nat.le_pred_of_lt hmn)

lemma tendsto_norm_cpowWeight_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖cpowWeight s n‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hs
  have hn := hp.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ => ‖cpowWeight s n‖) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  exact (tendsto_congr' heq).2 hn

lemma tendsto_cpowVariationBudget_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (‖s‖ / s.re) * (n : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
  simpa using (((tendsto_rpow_neg_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (‖s‖ / s.re))

lemma cauchySeq_sum_range_cpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    CauchySeq (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let δ : ℝ := ε / (3 * q)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hq)
  have he := (tendsto_norm_cpowWeight_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  have hb := (tendsto_cpowVariationBudget_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  rw [eventually_atTop] at he hb
  rcases he with ⟨Ne, hNe⟩
  rcases hb with ⟨Nb, hNb⟩

  have hdist (m n : ℕ) (hm : max 1 (max Ne Nb) ≤ m) (hmn : m < n) :
      dist (∑ k ∈ range m, cpowWeight s k * χ k)
        (∑ k ∈ range n, cpowWeight s k * χ k) < ε := by
    have hm1 : 1 ≤ m := (le_max_left 1 (max Ne Nb)).trans hm
    have hmE : Ne ≤ m := (le_max_of_le_right (le_max_left Ne Nb)).trans hm
    have hmB : Nb ≤ m := (le_max_of_le_right (le_max_right Ne Nb)).trans hm
    have hgm : ‖cpowWeight s m‖ < δ := by
      simpa [Real.dist_eq] using hNe m hmE
    have hbm : (‖s‖ / s.re) * (m : ℝ) ^ (-s.re) < δ := by
      have := hNb m hmB
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hpredE : Ne ≤ n - 1 := hmE.trans (Nat.le_pred_of_lt hmn)
    have hgpred : ‖cpowWeight s (n - 1 : ℕ)‖ < δ := by
      simpa [Real.dist_eq] using hNe (n - 1) hpredE
    rw [dist_eq, ← norm_neg, neg_sub, ← Finset.sum_Ico_eq_sub _ hmn.le]
    calc
      _ ≤ q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) :=
        norm_sum_Ico_cpowWeight_character_le χ hχ s hs hm1 hmn
      _ < q * (δ + δ + δ) :=
        mul_lt_mul_of_pos_left (by linarith only [hgpred, hgm, hbm]) hq
      _ = ε := by dsimp [δ]; field_simp; ring
  refine ⟨max 1 (max Ne Nb), ?_⟩
  intro m hm n hn
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact hdist m n hm hmn
  · simp [hε]
  · simpa only [dist_comm] using hdist n m hn hnm

lemma exists_tendsto_sum_range_cpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ∃ L : ℂ, Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k)
      atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_sum_range_cpowWeight_character χ hχ s hs)

noncomputable def orderedValueSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) : ℂ :=
  Classical.choose (exists_tendsto_sum_range_cpowWeight_character χ hχ s hs)

lemma tendsto_sum_range_orderedValueSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) atTop
      (𝓝 (orderedValueSeries χ hχ s hs)) :=
  Classical.choose_spec (exists_tendsto_sum_range_cpowWeight_character χ hχ s hs)

lemma norm_orderedValueSeries_sub_sum_range_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖orderedValueSeries χ hχ s hs - ∑ k ∈ range m, cpowWeight s k * χ k‖ ≤
      q * ((m : ℝ) ^ (-s.re) + (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
  let P : ℕ → ℂ := fun n => ∑ k ∈ range n, cpowWeight s k * χ k
  have hP : Tendsto P atTop (𝓝 (orderedValueSeries χ hχ s hs)) := by
    simpa only [P] using tendsto_sum_range_orderedValueSeries χ hχ s hs
  have hleft : Tendsto (fun n => ‖P (n + 1) - P m‖) atTop
      (𝓝 ‖orderedValueSeries χ hχ s hs - P m‖) :=
    ((hP.comp (tendsto_add_atTop_nat 1)).sub_const (P m)).norm
  have hright : Tendsto
      (fun n : ℕ => q * (‖cpowWeight s n‖ + ‖cpowWeight s m‖ +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re))) atTop
      (𝓝 (q * ((m : ℝ) ^ (-s.re) +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)))) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hwm : ‖cpowWeight s m‖ = (m : ℝ) ^ (-s.re) := by
      rw [cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
      simp
    simpa only [zero_add, hwm, add_assoc] using
      ((tendsto_norm_cpowWeight_nat_atTop s hs).add_const
        (‖cpowWeight s m‖ + (‖s‖ / s.re) * (m : ℝ) ^ (-s.re))).const_mul (q : ℝ)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : m < n + 1 := Nat.lt_succ_of_le hn
  have htail := norm_sum_Ico_cpowWeight_character_le χ hχ s hs hm hmn
  rw [Finset.sum_Ico_eq_sub _ hmn.le] at htail
  simpa only [P, Nat.add_sub_cancel] using htail

def rightHalfPlane : Set ℂ := {s | 0 < s.re}

noncomputable def valuePartialSum (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ range N, cpowWeight s n * χ n

noncomputable def orderedValueFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) : ℂ :=
  if hs : 0 < s.re then orderedValueSeries χ hχ s hs else 0

lemma orderedValueFunction_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    orderedValueFunction χ hχ s = orderedValueSeries χ hχ s hs := by
  simp only [orderedValueFunction, dite_eq_left hs]

noncomputable def compactValueTailMajorant (q : ℕ) (δ M : ℝ) (m : ℕ) : ℝ :=
  q * (m : ℝ) ^ (-δ) * (1 + M / δ)

private lemma tendsto_compactValueTailMajorant (q : ℕ) {δ M : ℝ} (hδ : 0 < δ) :
    Tendsto (compactValueTailMajorant q δ M) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold compactValueTailMajorant
  simpa [mul_assoc] using (hp.const_mul (q : ℝ)).mul_const (1 + M / δ)

private lemma compact_uniform_value_tail
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ rightHalfPlane) :
    TendstoUniformlyOn (valuePartialSum χ) (orderedValueFunction χ hχ) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨smin, hsmin, hmin⟩ := hK.exists_isMinOn hKne continuous_re.continuousOn
  let δ : ℝ := smin.re
  have hδ : 0 < δ := hKU hsmin
  have hδK : ∀ s ∈ K, δ ≤ s.re := hmin
  obtain ⟨smax, hsmax, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let M : ℝ := ‖smax‖
  have hM : 0 ≤ M := norm_nonneg smax
  have hMK : ∀ s ∈ K, ‖s‖ ≤ M := hmax
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hmaj := (tendsto_compactValueTailMajorant q hδ (M := M)).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hε)
  rw [eventually_atTop] at hmaj
  obtain ⟨N, hN⟩ := hmaj
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro s hsK
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have htail := norm_orderedValueSeries_sub_sum_range_le χ hχ s (hKU hsK) hn1
  rw [orderedValueFunction_eq χ hχ s (hKU hsK), dist_eq]
  change ‖orderedValueSeries χ hχ s (hKU hsK) - valuePartialSum χ n s‖ < ε
  refine htail.trans_lt ?_
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (hδK s hsK))
  have hdiv : ‖s‖ / s.re ≤ M / δ :=
    div_le_div₀ hM (hMK s hsK) hδ (hδK s hsK)
  have hbound : q * ((n : ℝ) ^ (-s.re) +
      (‖s‖ / s.re) * (n : ℝ) ^ (-s.re)) ≤ compactValueTailMajorant q δ M n := by
    unfold compactValueTailMajorant
    have hp0 : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
    have hpδ0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    have hd0 : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) (hKU hsK).le
    calc
      _ ≤ q * ((n : ℝ) ^ (-δ) + (M / δ) * (n : ℝ) ^ (-δ)) := by gcongr
      _ = _ := by ring
  have hnon : 0 ≤ compactValueTailMajorant q δ M n := by
    unfold compactValueTailMajorant
    positivity
  exact hbound.trans_lt (by
    have := hN n hnN
    simpa [Real.dist_eq, abs_of_nonneg hnon] using this)

theorem tendstoLocallyUniformlyOn_valuePartialSum
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    TendstoLocallyUniformlyOn (valuePartialSum χ) (orderedValueFunction χ hχ)
      atTop rightHalfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact]
  · intro K hKU hK
    exact compact_uniform_value_tail χ hχ hK hKU
  · exact continuous_re.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi

private lemma differentiable_valuePartialSum
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    Differentiable ℂ (valuePartialSum χ N) := by
  unfold valuePartialSum
  apply Differentiable.fun_sum
  intro n hn
  rcases n with _ | n
  · rw [character_nat_zero_of_ne_one χ hχ]
    simp
  · apply Differentiable.mul
    · unfold cpowWeight
      exact Differentiable.const_cpow (by fun_prop)
        (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
    · fun_prop

theorem differentiableOn_orderedValueFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (orderedValueFunction χ hχ) rightHalfPlane := by
  exact (tendstoLocallyUniformlyOn_valuePartialSum χ hχ).differentiableOn
    (Eventually.of_forall fun N =>
      (differentiable_valuePartialSum χ hχ N).differentiableOn)
    (continuous_re.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi)

lemma orderedValueSeries_eq_LFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    orderedValueSeries χ hχ s (by linarith) = χ.LFunction s := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    refine (LSeries.abscissaOfAbsConv_le_of_le_const ?_).trans_lt ?_
    · exact ⟨1, fun n _ => χ.norm_le_one n⟩
    · exact_mod_cast hs
  have hsum := (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs).LSeriesHasSum
  have hterm (n : ℕ) : LSeries.term (fun k : ℕ => χ k) s n = cpowWeight s n * χ n := by
    rcases n with _ | n
    · rw [LSeries.term_zero, character_nat_zero_of_ne_one χ hχ]
      simp
    · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpowWeight_nat_eq, cpow_neg]
      ring
  have hseries : Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) atTop
      (𝓝 (χ.LFunction s)) := by
    rw [χ.LFunction_eq_LSeries hs]
    exact (hsum.congr_fun fun n => (hterm n).symm).tendsto_sum_nat
  exact tendsto_nhds_unique
    (tendsto_sum_range_orderedValueSeries χ hχ s (by linarith)) hseries

theorem orderedValueSeries_eq_LFunction_of_re_pos
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    orderedValueSeries χ hχ s hs = χ.LFunction s := by
  let U : Set ℂ := rightHalfPlane
  have hUopen : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi
  have hF : AnalyticOnNhd ℂ (orderedValueFunction χ hχ) U :=
    (differentiableOn_orderedValueFunction χ hχ).analyticOnNhd hUopen
  have hL : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ U)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U, rightHalfPlane]
  have hevent : orderedValueFunction χ hχ =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    filter_upwards [eventually_of_mem
      ((continuous_re.isOpen_preimage (Set.Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)) (fun z hz => hz)] with z hz
    rw [orderedValueFunction_eq χ hχ z (lt_trans zero_lt_one hz)]
    exact orderedValueSeries_eq_LFunction χ hχ z hz
  have hall := hF.eqOn_of_preconnected_of_eventuallyEq hL hpre htwo hevent
  exact (orderedValueFunction_eq χ hχ s hs).symm.trans (hall hs)

end DirichletLConditionalValueSeries
end LiLiuSource31

noncomputable section LiLiuSource32
open Complex MeasureTheory Set

namespace AnalyticNumberTheory.LargeSieve

theorem tsum_nat_add_one_rpow_neg_le (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith : -σ < -1)
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-σ)) 1).mpr hbase)
  rw [hsumm.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici (1 : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -σ ≤ 0)).mono
      (Ici_subset_Ioi.2 zero_lt_one)
  have hanti' : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici ((1 : ℕ) : ℝ)) := by
    norm_num
    exact hanti
  have hone : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-σ))
    (1 : ℕ) hanti'
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hone)
    (fun t ht => Real.rpow_nonneg (by
      have ht' := mem_Ioi.mp ht
      norm_num at ht' ⊢
      linarith) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hone] at htail
  norm_num at htail
  have hid : -1 / (-σ + 1) = 1 / (σ - 1) := by
    rw [show -σ + 1 = -(σ - 1) by ring, div_neg]
    ring
  rw [hid] at htail
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left htail 1

theorem tsum_nat_rpow_neg_le (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith : -σ < -1)
  rw [hbase.tsum_eq_zero_add]
  norm_num [Real.zero_rpow (by linarith : -σ ≠ 0)]
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    tsum_nat_add_one_rpow_neg_le σ hσ

theorem norm_dirichletLSeries_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (hσ : 1 < σ) :
    ‖LSeries (fun n : ℕ => χ n) (σ + Complex.I * t)‖ ≤ 1 + 1 / (σ - 1) := by
  have hs : 1 < (σ + Complex.I * t : ℂ).re := by simpa using hσ
  have hsum : Summable (LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t)) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hre : (σ + Complex.I * t : ℂ).re = σ := by simp
  have hterm (n : ℕ) :
      ‖LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t) n‖ ≤ (n : ℝ) ^ (-σ) := by
    by_cases hn : n = 0
    · simp [LSeries.term, hn, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · rw [LSeries.term, ite_eq_right hn, norm_div,
        norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; linarith), hre,
        Real.rpow_neg (Nat.cast_nonneg n)]
      simpa only [one_div] using
        div_le_div_of_nonneg_right (χ.norm_le_one n)
          (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  calc
    ‖LSeries (fun n : ℕ => χ n) (σ + Complex.I * t)‖
        ≤ ∑' n, ‖LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t) n‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) :=
      hsum.norm.tsum_le_tsum hterm
        (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
    _ ≤ 1 + 1 / (σ - 1) := tsum_nat_rpow_neg_le σ hσ

theorem norm_dirichletLFunction_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 < σ) :
    ‖χ.LFunction (σ + Complex.I * t)‖ ≤ 1 + 1 / (σ - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ)]
  exact norm_dirichletLSeries_le χ σ t hσ

end AnalyticNumberTheory.LargeSieve
end LiLiuSource32

noncomputable section LiLiuSource33
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma LFunction_polynomial_bound {q : ℕ} [NeZero q] (χ : Character q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) : ‖χ.LFunction s‖ ≤ q * (1+‖s‖/s.re) := by
  have h := DirichletLConditionalValueSeries.norm_orderedValueSeries_sub_sum_range_le χ hχ s hs
    (m := 1) (by norm_num)
  rw [DirichletLConditionalValueSeries.orderedValueSeries_eq_LFunction_of_re_pos χ hχ s hs] at h
  have hz : χ (0 : ZMod q) = 0 := by
    simpa using DirichletLConditionalValueSeries.character_nat_zero_of_ne_one χ hχ
  simpa [hz] using h

lemma LFunction_sub_one_norm_bound {q : ℕ} [NeZero q] (χ : Character q)
    (s : ℂ) (hs : 1 < s.re) : ‖χ.LFunction s - 1‖ ≤ 1/(s.re-1) := by
  have hsumm := χ.LSeriesSummable_of_one_lt_re hs
  have htail : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) s (n+2)) :=
    (summable_nat_add_iff (f := LSeries.term (fun n : ℕ => χ n) s) 2).mpr hsumm
  have hseries : χ.LFunction s - 1 = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s (n+2) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have he := hsumm.sum_add_tsum_nat_add 2
    have hp : (∑ k ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ n) s k) = 1 := by
      norm_num [Finset.sum_range_succ, LSeries.term]
    rw [hp] at he
    change (∑' n, LSeries.term (fun n : ℕ => χ n) s n) - 1 = _
    rw [← he]
    ring
  have hreal : Summable (fun n : ℕ => (n : ℝ)^(-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have htailreal : Summable (fun n : ℕ => ((n+2 : ℕ) : ℝ)^(-s.re)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s.re)) 2).mpr hreal
  have hsumtail : (∑' n : ℕ, ((n+2 : ℕ) : ℝ)^(-s.re)) ≤ 1/(s.re-1) := by
    have he := hreal.sum_add_tsum_nat_add 2
    have hp : (∑ k ∈ Finset.range 2, (k : ℝ)^(-s.re)) = 1 := by
      norm_num [Finset.sum_range_succ, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    rw [hp] at he
    have hb := AnalyticNumberTheory.LargeSieve.tsum_nat_rpow_neg_le s.re hs
    rw [← he] at hb
    linarith
  rw [hseries]
  apply (norm_tsum_le_tsum_norm htail.norm).trans
  apply (htail.norm.tsum_le_tsum _ htailreal).trans hsumtail
  intro n
  have hn : 0 < n+2 := by omega
  have hnR : 0 < ((n+2 : ℕ) : ℝ) := by exact_mod_cast hn
  simp only [LSeries.term, ne_of_gt hn, ite_false, norm_mul, norm_inv,
    Complex.norm_natCast_cpow_of_pos hn, Real.rpow_neg hnR.le, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hnR.le _)) (χ.norm_le_one _)

lemma LFunction_right_lower_bound {q : ℕ} [NeZero q] (χ : Character q)
    (s : ℂ) (hs : 3 ≤ s.re) : (1/2 : ℝ) ≤ ‖χ.LFunction s‖ := by
  have hb := LFunction_sub_one_norm_bound χ s (by linarith)
  have hi : 1/(s.re-1) ≤ (1/2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have htriangle : 1 ≤ ‖χ.LFunction s-1‖ + ‖χ.LFunction s‖ := by
    have h := norm_sub_le (χ.LFunction s) (χ.LFunction s-1)
    simpa only [sub_sub_cancel, norm_one, norm_sub_rev, add_comm] using h
  linarith

end ConditionalGoldbach
end
end LiLiuSource33

noncomputable section LiLiuSource34
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex Metric
namespace ConditionalGoldbach

lemma logDerivative_uniform_bound (δ M : ℝ) (hδ : 0 < δ) (hM : δ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ (_ : NeZero N), 4 ≤ N → GRH N →
      ∀ χ : Character N, χ ≠ 1 → ∀ σ ∈ Icc δ M, ∀ t : ℝ,
        ‖logDerivative χ (line σ t)‖ ≤ C * Real.log (N*(|t|+2))^2 := by
  let R : ℝ := M+5/2-δ/2
  let r : ℝ := M+5/2-δ
  let A : ℝ := 4*M+13
  let K : ℝ := 8*R/(R-r)^2
  have hMpos : 0 < M := hδ.trans_le hM
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r,R]; linarith
  have hR : 0 < R := hr.trans_lt hrR
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*(2*A+1), by positivity, fun N _ hN hGRH χ hχ σ hσ t => ?_⟩
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  let X : ℝ := (N : ℝ)*(|t|+2)
  have hX : 8 ≤ X := by
    dsimp only [X]
    nlinarith only [hNr, mul_nonneg hNpos.le (abs_nonneg t)]
  have hXpos : 0 < X := by linarith
  let c : ℂ := ((M+3 : ℝ) : ℂ)+(t : ℂ)*I
  let f : ℂ → ℂ := fun u => χ.LFunction (c+u)
  let z : ℂ := 1/2+line σ t-c
  have hcre : c.re = M+3 := by simp [c]
  have hcnorm : ‖c‖ ≤ M+3+|t| := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    rw [abs_of_pos (by linarith : 0 < M+3)]
  have hF : AnalyticOnNhd ℂ f (ball 0 R) := by
    intro u _
    exact ((χ.differentiable_LFunction hχ).analyticAt _).comp
      (analyticAt_const.add analyticAt_id)
  have hright (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) : 1/2 < (c+u).re := by
    have hn := mem_ball_zero_iff.mp hu
    have hre : -‖u‖ ≤ u.re := by
      have hh := (neg_le_abs u.re).trans (Complex.abs_re_le_norm u)
      linarith
    rw [add_re,hcre]
    dsimp [R] at hn
    linarith
  have hnon (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) : f u ≠ 0 :=
    LFunction_ne_zero_of_GRH hGRH χ hχ (hright u hu)
  have hflower : (1/2 : ℝ) ≤ ‖f 0‖ := by
    simpa only [f,add_zero] using LFunction_right_lower_bound χ c (by rw [hcre]; linarith)
  have hupper (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) : ‖f u‖ ≤ A*X := by
    have hp := hright u hu
    have hpoly := LFunction_polynomial_bound χ hχ (c+u) (by linarith)
    have hinv : ‖c+u‖/(c+u).re ≤ 2*‖c+u‖ := by
      have h := div_le_div_of_nonneg_left (norm_nonneg (c+u)) (by norm_num : (0 : ℝ) < 1/2) hp.le
      convert h using 1; ring
    have hnorm := norm_add_le c u
    have hunorm := mem_ball_zero_iff.mp hu
    have hscl : 1+2*‖c+u‖ ≤ A*(|t|+2) := by
      dsimp only [A]
      dsimp only [R] at hunorm
      nlinarith only [hnorm, hcnorm, hunorm, hδ, hMpos, abs_nonneg t,
        mul_nonneg hMpos.le (abs_nonneg t)]
    calc
      ‖f u‖ ≤ (N : ℝ)*(1+‖c+u‖/(c+u).re) := hpoly
      _ ≤ (N : ℝ)*(A*(|t|+2)) := mul_le_mul_of_nonneg_left (by linarith) hNpos.le
      _ = A*X := by dsimp [X]; ring
  have hz : ‖z‖ ≤ r := by
    have he : z = ((σ-M-5/2 : ℝ) : ℂ) := by dsimp [z,c,line]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hσ.2])]
    dsimp [r]
    linarith [hσ.1]
  have hU : (1/2 : ℝ) < A*X := by
    dsimp only [A]
    nlinarith only [hX, mul_nonneg hMpos.le hXpos.le]
  have hb := logDerivative_disk_bound f R r (A*X) (1/2) hR hr hrR (by norm_num) hU
    hF hnon hflower hupper z hz
  have hdf : deriv f z = deriv χ.LFunction (1/2+line σ t) := by
    have hh := ((χ.differentiable_LFunction hχ (c+z)).hasDerivAt).comp z
      ((hasDerivAt_id z).const_add c)
    have he : c+z = 1/2+line σ t := by dsimp [z]; ring
    simpa only [f,Function.comp_def,he,mul_one] using hh.deriv
  have hfz : f z = χ.LFunction (1/2+line σ t) := by dsimp [f,z]; congr 1; ring
  rw [hdf,hfz] at hb
  change ‖logDerivative χ (line σ t)‖ ≤ K*Real.log (A*X/(1/2)) at hb
  have hlog : 1 ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le hXpos).mpr
    exact (Real.exp_one_lt_three.le).trans (by linarith)
  have hlogbound : Real.log (A*X/(1/2)) ≤ (2*A+1)*Real.log X^2 := by
    rw [show A*X/(1/2) = (2*A)*X by ring,
      Real.log_mul (by positivity : 2*A ≠ 0) hXpos.ne']
    have hlogA : Real.log (2*A) ≤ 2*A := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*A)
      linarith
    have hlogA' : Real.log (2*A) ≤ (2*A)*Real.log X :=
      hlogA.trans (le_mul_of_one_le_right (by positivity) hlog)
    have hlogpow : Real.log X ≤ Real.log X^2 := by nlinarith only [hlog]
    calc
      _ ≤ (2*A+1)*Real.log X := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogpow (by positivity)
  exact hb.trans (by convert mul_le_mul_of_nonneg_left hlogbound hK.le using 1; dsimp [X]; ring)

end ConditionalGoldbach
end
end LiLiuSource34

noncomputable section LiLiuSource35
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def EvenEventually (P : ℕ → Prop) : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → P N

def EvenTendstoInfinity (h : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, EvenEventually (fun N => B ≤ h N)

def HermitianKernel (K : ℂ → ℂ → ℂ) : Prop := ∀ s z, K s z = conj (K z s)

def BoundaryKernelSquareIntegral (a b : ℝ) (K : ℂ → ℂ → ℂ) : ℝ :=
  ∑ x ∈ ({a, b} : Finset ℝ), ∑ y ∈ ({a, b} : Finset ℝ),
    ∫ t : ℝ, ∫ u : ℝ, ‖K (line x t) (line y u)‖ ^ 2

end ConditionalGoldbach
end
end LiLiuSource35

noncomputable section LiLiuSource36
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorKernelAlgebra {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma characterKernel_gram (N : ℕ) [NeZero N] (s z : ℂ) :
    characterKernel N s (conj z) =
      (2 / (N.totient : ℂ)) * ∑ χ ∈ oddCharacters N,
        logDerivative χ s * conj (logDerivative χ z) := by
  simp [characterKernel]

set_option maxHeartbeats 800000 in
lemma characterKernel_hermitian (N : ℕ) [NeZero N] :
    HermitianKernel (fun s z => characterKernel N s (conj z)) := by
  intro s z
  simp only [characterKernel_gram, map_mul, map_sum, starRingEnd_self_apply]
  have htwo : conj (2 : ℂ) = (2 : ℂ) := by
    exact Complex.conj_ofReal 2
  have hscale : conj (2 / (N.totient : ℂ)) = 2 / N.totient := by
    simp only [map_div₀, htwo, map_natCast]
  rw [hscale]
  apply congrArg (fun v : ℂ => (2 / (N.totient : ℂ)) * v)
  apply Finset.sum_congr rfl
  intro χ _
  ring

end ConditionalGoldbach
end
end LiLiuSource36

noncomputable section LiLiuSource37
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorCharacterAnalytic {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma star_character_ne_one {N : ℕ} (χ : Character N) (hχ : χ ≠ 1) : star χ ≠ 1 := by
  intro h
  apply hχ
  simpa using congrArg star h

lemma LFunction_star_eq_conj {N : ℕ} [NeZero N] (χ : Character N) (hχ : χ ≠ 1) :
    (star χ).LFunction = fun s => conj (χ.LFunction (conj s)) := by
  have hL : Differentiable ℂ (star χ).LFunction :=
    DirichletCharacter.differentiable_LFunction (star_character_ne_one χ hχ)
  have hC : Differentiable ℂ (fun s => conj (χ.LFunction (conj s))) := by
    intro s
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiable_LFunction hχ (conj s)).conj_conj
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ => hL.analyticAt z) (fun z _ => hC.analyticAt z) (z₀ := 2)
  have hu : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hu] with s hs
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs,
    DirichletCharacter.LFunction_eq_LSeries _ (by simpa using hs)]
  unfold LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp [LSeries.term, hn, MulChar.star_apply, RCLike.star_def, conj_natCast_cpow]

lemma logDerivative_star_eq_conj {N : ℕ} [NeZero N] (χ : Character N) (hχ : χ ≠ 1) (s : ℂ) :
    logDerivative (star χ) s = conj (logDerivative χ (conj s)) := by
  have hf : (star χ).LFunction = conj ∘ χ.LFunction ∘ conj := LFunction_star_eq_conj χ hχ
  unfold logDerivative
  rw [hf, deriv_conj_conj]
  simp [Function.comp_def, map_div₀, show conj (2 : ℂ) = 2 from Complex.conj_ofReal 2]

lemma star_mem_oddCharacters {N : ℕ} [NeZero N] (χ : Character N) :
    star χ ∈ oddCharacters N ↔ χ ∈ oddCharacters N := by
  simp only [oddCharacters, Finset.mem_filter, Finset.mem_univ, true_and, MulChar.star_apply]
  constructor
  · intro h
    have h' := congrArg star h
    simpa using h'
  · intro h
    simp [h]

set_option maxHeartbeats 800000 in
lemma characterKernel_eq_star_sum (N : ℕ) [NeZero N] (s z : ℂ) :
    characterKernel N s z = (2 / (N.totient : ℂ)) *
      ∑ χ ∈ oddCharacters N, logDerivative χ s * logDerivative (star χ) z := by
  unfold characterKernel
  apply congrArg (fun v : ℂ => (2 / (N.totient : ℂ)) * v)
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [logDerivative_star_eq_conj χ (odd_character_ne_one χ (Finset.mem_filter.mp hχ).2)]

set_option maxHeartbeats 800000 in
lemma characterKernel_symmetric (N : ℕ) [NeZero N] (s z : ℂ) :
    characterKernel N s z = characterKernel N z s := by
  rw [characterKernel_eq_star_sum, characterKernel_eq_star_sum]
  apply congrArg (fun v : ℂ => (2 / (N.totient : ℂ)) * v)
  apply Finset.sum_bij (fun χ _ => star χ)
  · intro χ hχ
    exact (star_mem_oddCharacters χ).2 hχ
  · intro a ha b hb hab
    simpa using congrArg star hab
  · intro χ hχ
    exact ⟨star χ, (star_mem_oddCharacters χ).2 hχ, by simp⟩
  · intro χ hχ
    simp [mul_comm]

lemma characterKernel_conjugation (N : ℕ) [NeZero N] (s z : ℂ) :
    conj (characterKernel N s z) = characterKernel N (conj s) (conj z) := by
  calc
    conj (characterKernel N s z) = characterKernel N (conj z) (conj s) := by
      simpa using congrArg conj (characterKernel_hermitian N s (conj z))
    _ = _ := characterKernel_symmetric N _ _

end ConditionalGoldbach
end
end LiLiuSource37

noncomputable section LiLiuSource39
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

lemma verticalMellin_const_mul (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalMellin σ (fun z => c * f z) = c * verticalMellin σ f := by
  simp only [verticalMellin, integral_const_mul]
  ring

lemma verticalMellin_mul_const (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalMellin σ (fun z => f z * c) = verticalMellin σ f * c := by
  simp only [verticalMellin, integral_mul_const]
  ring

lemma verticalMellin_finset_sum {ι : Type*} (S : Finset ι) (σ : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Integrable (fun t : ℝ => f i (line σ t))) :
    verticalMellin σ (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, verticalMellin σ (f i) := by
  simp only [verticalMellin, integral_finsetSum S hf, Finset.mul_sum]

set_option maxHeartbeats 1600000 in
lemma double_verticalMellin_finset_prod {ι : Type*} (S : Finset ι)
    (σ : ℝ) (c : ℂ) (f g : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Integrable (fun t : ℝ => f i (line σ t)))
    (hg : ∀ i ∈ S, Integrable (fun t : ℝ => g i (line σ t))) :
    verticalMellin σ (fun s => verticalMellin σ (fun z =>
      c * ∑ i ∈ S, f i s * g i z)) =
      c * ∑ i ∈ S, verticalMellin σ (f i) * verticalMellin σ (g i) := by
  have hi (s : ℂ) : verticalMellin σ (fun z => c * ∑ i ∈ S, f i s * g i z) =
      c * ∑ i ∈ S, f i s * verticalMellin σ (g i) := by
    rw [verticalMellin_const_mul, verticalMellin_finset_sum S σ (fun i z => f i s * g i z)
      (fun i hi => Integrable.const_mul (f := fun t : ℝ => g i (line σ t)) (hg i hi) (f i s))]
    simp_rw [verticalMellin_const_mul]
  simp_rw [hi]
  rw [verticalMellin_const_mul, verticalMellin_finset_sum S σ (fun i s => f i s * verticalMellin σ (g i))
    (fun i hi => Integrable.mul_const (f := fun t : ℝ => f i (line σ t)) (hf i hi) (verticalMellin σ (g i)))]
  simp_rw [verticalMellin_mul_const]

end ConditionalGoldbach
end
end LiLiuSource39

noncomputable section LiLiuSource40
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma log_square_polynomial_bound (N : ℕ) (hN : 4 ≤ N) (t : ℝ) :
    Real.log (N * (|t| + 2)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 * (1 + |t|) ^ 2 := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) * (|t| + 2) := by positivity
  have hone : 1 ≤ (N : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hl0 := Real.log_nonneg hone
  have hl := Real.log_le_sub_one_of_pos hpos
  have hbound : Real.log (N * (|t| + 2)) ≤ 2 * (N : ℝ) * (1 + |t|) := by
    nlinarith [abs_nonneg t]
  have hsq := sq_le_sq₀ hl0 (by positivity : 0 ≤ 2 * (N : ℝ) * (1 + |t|)) |>.mpr hbound
  nlinarith

end ConditionalGoldbach
end
end LiLiuSource40

noncomputable section LiLiuSource41
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma finite_mellin_character_uniform_bound (N : ℕ) (hN : 4 ≤ N) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (l r : ℝ) (hsupp : Function.support f ⊆ Icc l r)
    (lo A : ℝ) (hlo : 0 < lo) (hlo1 : lo ≤ 1) (hA : 0 ≤ A) (g : ℂ → ℂ)
    (hg : ∀ x ∈ Icc lo 1, ∀ t : ℝ,
      ‖g (line x t)‖ ≤ A * Real.log (N * (|t| + 2)) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc lo 1, ∀ t : ℝ,
      ‖(N : ℂ) ^ (line x t) * mellin (fun u => (f u:ℂ)) (line x t) * g (line x t)‖ ≤
        C * (1 + |t|)⁻¹ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := compact_mellin_finite_decay 4 f hf l r hsupp lo 1 hlo hlo1
  refine ⟨(N : ℝ) * B * (4 * A * (N : ℝ) ^ 2), by positivity, ?_⟩
  intro x hx t
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNpow : ‖(N : ℂ) ^ (line x t)‖ ≤ N := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hline : (line x t).re = x := by simp [line]
    rw [hline]
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 hx.2
  have hm : ‖mellin (fun u => (f u:ℂ)) (line x t)‖ ≤ B * (1 + |t|)⁻¹ ^ 4 := by
    simpa only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re,
      I_im, mul_zero, zero_mul, sub_self, add_zero, add_im, mul_im, mul_one,
      zero_add] using hb (line x t) (by simpa [line] using hx)
  have hg' : ‖g (line x t)‖ ≤ (4 * A * (N : ℝ) ^ 2) * (1 + |t|) ^ 2 := by
    have h := (hg x hx t).trans (mul_le_mul_of_nonneg_left (log_square_polynomial_bound N hN t) hA)
    convert h using 1; ring
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ((N : ℝ) * (B * (1 + |t|)⁻¹ ^ 4)) *
        ((4 * A * (N : ℝ) ^ 2) * (1 + |t|) ^ 2) :=
      mul_le_mul (mul_le_mul hNpow hm (norm_nonneg _) hNpos.le) hg'
        (norm_nonneg _) (by positivity)
    _ = _ := by
      have ht : (1 + |t|) ≠ 0 := by positivity
      field_simp

end ConditionalGoldbach
end
end LiLiuSource41

noncomputable section LiLiuSource42
open MeasureTheory Set Complex
open scoped Topology
namespace GoldbachSpectral435
open ConditionalGoldbach

private def coeff {q : ℕ} (χ : Character q) (i : ℕ) : ℂ :=
  (mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ)

private theorem summable_scaled {q : ℕ} [NeZero q] (χ : Character q)
    (M : ℕ) (hM : 0 < M) (σ : ℝ) (hs : 1/2 < σ) :
    Summable (fun i => ‖coeff χ i‖ * Real.rpow ((i+1:ℕ)/(M:ℝ)) (-σ)) := by
  have su := (summable_logDerivative_terms χ (s := (σ:ℂ)) (by simpa using hs)).norm
  apply (((summable_nat_add_iff 1).2 su).mul_left ‖(M:ℂ)^(σ:ℂ)‖).congr
  intro i
  have id := congrArg norm (mellin_dirichlet_rescale (i+1) M (by omega) hM (σ:ℂ)
    ((mangoldt (i+1):ℂ)*χ (i+1)))
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),norm_mul] at id
  simpa only [coeff,neg_re,ofReal_re,Real.rpow_eq_pow,Nat.cast_add,Nat.cast_one] using id.symm

private theorem expanded {q : ℕ} [NeZero q] (χ : Character q)
    (M : ℕ) (hM : 0 < M) (f : ℝ → ℝ) (s : ℂ) (hs : 1/2 < s.re) :
    (∑' i, coeff χ i * mellin (fun u => (f u:ℂ)) s *
      (((i+1:ℕ)/(M:ℝ):ℝ):ℂ)^(-s)) =
        -((M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*logDerivative χ s) := by
  rw [logDerivative_eq_neg_tsum χ hs,mul_neg,neg_neg,(summable_logDerivative_terms χ hs).tsum_eq_zero_add]
  simp only [mangoldt,ArithmeticFunction.map_zero,ofReal_zero,zero_mul,zero_div,zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold coeff
  calc
    _ = mellin (fun u => (f u:ℂ)) s * (((mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ)) *
        (((i+1:ℕ)/(M:ℝ):ℝ):ℂ)^(-s)) := by ring
    _ = _ := by
      rw [mellin_dirichlet_rescale (i+1) M (by omega) hM]
      push_cast
      ring

theorem smooth_character_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) {a b : ℝ}
    (sf : Function.support f ⊆ Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q → GRH q →
      ∀ χ : Character q, χ ≠ 1 → ∀ M : ℕ, 0 < M →
      ‖∑' i : ℕ, ((mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ)) *
        (f ((i+1:ℕ)/(M:ℝ)):ℂ)‖ ≤ C*(M:ℝ)^(1/4:ℝ)*q^2 := by
  obtain ⟨A,hA,growth⟩ := logDerivative_uniform_bound (1/4) 1 (by norm_num) (by norm_num)
  obtain ⟨B,hB,dec⟩ := compact_mellin_finite_decay 4 f hf a b sf (1/4) 1 (by norm_num) (by norm_num)
  let W : ℝ → ℝ := fun t => (1+|t|)⁻¹^2
  have wi : Integrable W := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    convert h using 1
    ext t
    simp [W,Real.norm_eq_abs,Real.rpow_neg (by positivity : 0 ≤ 1+|t|)]
  have wp : 0 ≤ ∫ t, W t := integral_nonneg (fun t => sq_nonneg _)
  let K := 4*A*B
  have kp : 0 < K := by dsimp [K]; positivity
  let c := ‖((2*(Real.pi:ℂ))⁻¹)‖
  refine ⟨1+c*K*(∫ t,W t),by have := norm_nonneg ((2*(Real.pi:ℂ))⁻¹); dsimp [c]; positivity,?_⟩
  intro q inst hq grh χ hχ M hM
  let F : ℂ → ℂ := fun s => (M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*logDerivative χ s
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have fd (s : ℂ) (hs : s.re ∈ Icc (1/4:ℝ) 1) : DifferentiableAt ℂ F s := by
    have pos : 0 < s.re := by linarith [hs.1]
    have hpow : Differentiable ℂ (fun s : ℂ => (M:ℂ)^s) :=
      differentiable_id.const_cpow (Or.inl (by exact_mod_cast hM.ne'))
    exact (hpow.differentiableAt.mul (compact_mellin_regular f hf.continuous a b sf s pos).2).mul
      (logDerivative_analyticAt_of_GRH grh χ hχ pos).differentiableAt
  have bound (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) 1) (t : ℝ) :
      ‖F (line x t)‖ ≤ (M:ℝ)^x*q^2*K*W t := by
    have hg := (growth q inst hq grh χ hχ x hx t).trans
      (mul_le_mul_of_nonneg_left (log_square_polynomial_bound q hq t) hA.le)
    have hb := dec (line x t) (by simpa [line] using hx)
    have ht : (line x t).im = t := by simp [line]
    rw [ht] at hb
    unfold F
    rw [norm_mul,norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos mp]
    have xr : (line x t).re = x := by simp [line]
    rw [xr]
    calc
      _ ≤ ((M:ℝ)^x*(B*(1+|t|)⁻¹^4))*(A*(4*(q:ℝ)^2*(1+|t|)^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg mp.le _)) hg (norm_nonneg _)
          (by positivity)
      _ = _ := by dsimp [K,W]; field_simp
  have full (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) 1) (t : ℝ) :
      ‖F (line x t)‖ ≤ ((M:ℝ)*q^2*K)*W t := by
    have le : (M:ℝ)^x ≤ M := by simpa using Real.rpow_le_rpow_of_exponent_le m1 hx.2
    exact (bound x hx t).trans (by gcongr)
  have cont (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) 1) : Continuous (fun t : ℝ => F (line x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (fd (line x t) (by simpa [line] using hx)).continuousAt.comp (by unfold line; fun_prop)
  have int (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) 1) : Integrable (fun t : ℝ => F (line x t)) :=
    integrable_of_uniform_vertical_decay _ _ _ (cont x hx) (full x hx)
  have lo : (1/4:ℝ) ∈ Icc (1/4:ℝ) 1 := by constructor <;> norm_num
  have hi : (1:ℝ) ∈ Icc (1/4:ℝ) 1 := by constructor <;> norm_num
  have sh := verticalMellin_eq_of_uniform_decay F (1/4) 1 _ (by norm_num) fd (int _ lo) (int _ hi) full
  have raw := finite_mellin_inversion_hasSum f (hf.of_le (by norm_num)) a b sf 1 (by norm_num)
    (fun i : ℕ => (i+1:ℕ)/(M:ℝ)) (coeff χ) (fun i => by positivity)
    (summable_scaled χ M hM 1 (by norm_num))
  have eqn : (∑' i : ℕ, coeff χ i*(f ((i+1:ℕ)/(M:ℝ)):ℂ)) = -verticalMellin (1/4) F := by
    rw [sh,raw.tsum_eq]
    unfold verticalMellin
    simp_rw [expanded χ M hM f _ (by simp [line]; norm_num : (1/2:ℝ) < (line 1 _).re)]
    rw [integral_neg,mul_neg]
  change ‖∑' i : ℕ, coeff χ i*(f ((i+1:ℕ)/(M:ℝ)):ℂ)‖ ≤ _
  rw [eqn,norm_neg]
  unfold verticalMellin
  rw [norm_mul]
  have iB := integral_mono (int _ lo).norm (wi.const_mul ((M:ℝ)^(1/4:ℝ)*q^2*K)) (bound _ lo)
  rw [integral_const_mul] at iB
  calc
    _ ≤ c*(((M:ℝ)^(1/4:ℝ)*q^2*K)*(∫ t,W t)) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans iB) (norm_nonneg _)
    _ ≤ _ := by have hp := Real.rpow_nonneg mp.le (1/4:ℝ); nlinarith [mul_nonneg hp (sq_nonneg (q:ℝ))]

set_option maxHeartbeats 1600000 in
theorem nonprincipal_sampling {q : ℕ} [NeZero q] (hq : 4 ≤ q) (grh : GRH q)
    (χ : Character q) (nonpr : χ≠1) (M : ℕ) (hm : q ≤ M)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) {a b : ℝ} (support : Function.support f ⊆ Icc a b)
    (σ : ℝ) (hs : 0 < σ) (hu : σ ≤ 1) :
    let F := fun s : ℂ => (M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*logDerivative χ s
    Integrable (fun t : ℝ => F (line σ t)) ∧ verticalMellin σ F =
      -(∑' i : ℕ, ((mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ))*(f ((i+1:ℕ)/(M:ℝ)):ℂ)) := by
  intro F
  have mp : 0 < M := by omega
  obtain ⟨A,hA,B⟩ := logDerivative_uniform_bound σ 1 hs hu
  have grow (x : ℝ) (hx : x ∈ Icc σ 1) (t : ℝ) :
      ‖logDerivative χ (line x t)‖ ≤ A*Real.log (M*(|t|+2))^2 := by
    apply (B q inferInstance hq grh χ nonpr x hx t).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have tp : (1:ℝ) ≤ |t|+2 := by linarith [abs_nonneg t]
    have base : 1 ≤ (q:ℝ)*(|t|+2) := one_le_mul_of_one_le_of_one_le q1 tp
    apply pow_le_pow_left₀ (Real.log_nonneg base)
    apply Real.log_le_log (zero_lt_one.trans_le base)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  obtain ⟨C,_,bound⟩ := finite_mellin_character_uniform_bound M (by omega) f hf a b support σ A hs hu hA.le _ grow
  have hd (s : ℂ) (hx : s.re ∈ Icc σ 1) : DifferentiableAt ℂ F s := by
    have sp := hs.trans_le hx.1
    exact ((differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast mp.ne' : (M:ℂ)≠0))).mul
      (compact_mellin_regular f hf.continuous a b support s sp).2).mul
        (logDerivative_analyticAt_of_GRH grh χ nonpr sp).differentiableAt
  have integr (x : ℝ) (hx : x ∈ Icc σ 1) : Integrable (fun t : ℝ => F (line x t)) := by
    refine integrable_of_uniform_vertical_decay F x C ?_ (bound x hx)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hd _ (by simpa [line] using hx)).continuousAt.comp (by unfold line; fun_prop)
  have lo := integr σ ⟨le_rfl,hu⟩
  refine ⟨lo,?_⟩
  rw [verticalMellin_eq_of_uniform_decay F σ 1 C hu hd lo (integr 1 ⟨hu,le_rfl⟩) bound]
  have raw := finite_mellin_inversion_hasSum f (hf.of_le (by norm_num)) a b support 1 (by norm_num)
    (fun i : ℕ => (i+1:ℕ)/(M:ℝ)) (coeff χ) (fun i => by positivity) (summable_scaled χ M mp 1 (by norm_num))
  change verticalMellin 1 F = -(∑' i : ℕ, coeff χ i*(f ((i+1:ℕ)/(M:ℝ)):ℂ))
  rw [raw.tsum_eq]
  unfold verticalMellin
  simp_rw [expanded χ M mp f _ (by norm_num [line] : (1/2:ℝ) < (line 1 _).re)]
  rw [integral_neg,mul_neg,neg_neg]

theorem character_sampling {q : ℕ} [NeZero q] (hq : 4 ≤ q) (grh : GRH q)
    (χ : Character q) (hc : χ ∈ oddCharacters q) (M : ℕ) (hm : q ≤ M)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) {a b : ℝ} (support : Function.support f ⊆ Icc a b)
    (σ : ℝ) (hs : 0 < σ) (hu : σ ≤ 1) :
    let F := fun s : ℂ => (M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*logDerivative χ s
    Integrable (fun t : ℝ => F (line σ t)) ∧ verticalMellin σ F =
      -(∑' i : ℕ, ((mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ))*(f ((i+1:ℕ)/(M:ℝ)):ℂ)) := by
  exact nonprincipal_sampling hq grh χ (odd_character_ne_one χ (Finset.mem_filter.mp hc).2) M hm f hf support σ hs hu

def characterSample {q : ℕ} (χ : Character q) (M : ℕ) (f : ℝ → ℝ) : ℂ :=
  ∑' i : ℕ, ((mangoldt (i+1):ℂ)*χ (i+1)/(i+1:ℕ)^(1/2:ℂ))*(f ((i+1:ℕ)/(M:ℝ)):ℂ)

set_option maxHeartbeats 1600000 in
theorem character_gram {q : ℕ} [NeZero q] (hq : 4 ≤ q) (grh : GRH q)
    (M : ℕ) (hm : q ≤ M) (f g : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    {a b c d : ℝ} (sf : Function.support f ⊆ Icc a b) (sg : Function.support g ⊆ Icc c d)
    (σ : ℝ) (hs : 0 < σ) (hu : σ ≤ 1) :
    Integrable (fun p : ℝ × ℝ => (M:ℂ)^(line σ p.1+line σ p.2)*
      mellin (fun u => (f u:ℂ)) (line σ p.1)*mellin (fun u => (g u:ℂ)) (line σ p.2)*characterKernel q (line σ p.1) (line σ p.2)) ∧
    verticalMellin σ (fun s => verticalMellin σ (fun z => (M:ℂ)^(s+z)*
      mellin (fun u => (f u:ℂ)) s*mellin (fun u => (g u:ℂ)) z*characterKernel q s z)) =
      (2/(q.totient:ℂ))*∑ χ ∈ oddCharacters q, characterSample χ M f * characterSample (star χ) M g := by
  let L := fun (v : ℝ → ℝ) (χ : Character q) (s : ℂ) => (M:ℂ)^s*mellin (fun u => (v u:ℂ)) s*logDerivative χ s
  have fct (s z : ℂ) : (M:ℂ)^(s+z)*mellin (fun u => (f u:ℂ)) s*mellin (fun u => (g u:ℂ)) z*
      characterKernel q s z = (2/(q.totient:ℂ))*∑ χ ∈ oddCharacters q, L f χ s * L g (star χ) z := by
    have hp : (M:ℂ) ≠ 0 := by exact_mod_cast (show M≠0 by omega)
    rw [cpow_add _ _ hp,characterKernel_eq_star_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp [L]; ring
  let P := fun (s z : ℂ) => (M:ℂ)^(s+z)*mellin (fun u => (f u:ℂ)) s*mellin (fun u => (g u:ℂ)) z*characterKernel q s z
  let c₀ : ℂ := 2 / (q.totient : ℂ)
  let G := fun (s z : ℂ) => c₀ * ∑ χ ∈ oddCharacters q, L f χ s * L g (star χ) z
  have heq : P = G := funext fun s => funext fun z => fct s z
  have hfSample (χ : Character q) (hχ : χ ∈ oddCharacters q) :
      Integrable (fun t : ℝ => L f χ (line σ t)) ∧
        verticalMellin σ (L f χ) = -characterSample χ M f :=
    character_sampling hq grh χ hχ M hm f hf sf σ hs hu
  have hgSample (χ : Character q) (hχ : χ ∈ oddCharacters q) :
      Integrable (fun t : ℝ => L g (star χ) (line σ t)) ∧
        verticalMellin σ (L g (star χ)) = -characterSample (star χ) M g :=
    character_sampling hq grh (star χ) ((star_mem_oddCharacters χ).mpr hχ) M hm g hg sg σ hs hu
  change Integrable (fun p : ℝ × ℝ => P (line σ p.1) (line σ p.2)) ∧
    verticalMellin σ (fun s => verticalMellin σ (P s)) =
      c₀ * ∑ χ ∈ oddCharacters q, characterSample χ M f * characterSample (star χ) M g
  rw [heq]
  constructor
  · exact (integrable_finsetSum (oddCharacters q)
      (fun χ hχ => (hfSample χ hχ).1.mul_prod (hgSample χ hχ).1)).const_mul c₀
  · have e := double_verticalMellin_finset_prod (oddCharacters q) σ c₀
        (fun χ => L f χ) (fun χ => L g (star χ))
        (fun χ hχ => (hfSample χ hχ).1) (fun χ hχ => (hgSample χ hχ).1)
    refine e.trans (congrArg (fun z : ℂ => c₀ * z) (Finset.sum_congr rfl ?_))
    intro χ hχ
    exact (congrArg₂ (fun a b : ℂ => a * b) (hfSample χ hχ).2 (hgSample χ hχ).2).trans (neg_mul_neg ..)

end GoldbachSpectral435
end LiLiuSource42

noncomputable section LiLiuSource43
open ConditionalGoldbach Complex Set
open scoped ComplexConjugate
namespace GoldbachSpectral435

theorem class_deviation_on {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (n : ℕ → ℕ) (S : Finset ℕ) (w : ℕ → ℂ) (E : ℝ) (ep : 0 ≤ E)
    (bound : ∀ χ : Character q, χ ≠ 1 → ‖∑ i ∈ S, w i * χ (n i)‖ ≤ E) :
    ‖(∑ i ∈ S, if ((n i):ZMod q)=a then w i else 0) -
      (∑ i ∈ S, w i * (1:Character q) (n i))/(q.totient:ℂ)‖ ≤ E := by
  classical
  let φ := (q.totient:ℂ)
  have ph : φ ≠ 0 := by dsimp [φ]; exact_mod_cast (NeZero.ne q.totient)
  let T := fun χ : Character q => conj (χ a)*(∑ i ∈ S, w i * χ (n i))
  let R := ∑ i ∈ S, if ((n i):ZMod q)=a then w i else 0
  have inv : ∑ χ : Character q, T χ = φ*R := by
    simp only [T,R,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have eqn := full_character_orthogonality ((n i):ZMod q) a ha
    calc
      _ = w i*(∑ χ : Character q, χ (n i)*conj (χ a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by rw [eqn]; split_ifs <;> ring
  have unit : (1:Character q) a = 1 := by
    rw [← ha.unit_spec]
    exact MulChar.one_apply_coe _
  have one : T 1 = ∑ i ∈ S, w i*(1:Character q) (n i) := by simp [T,unit]
  let Sχ := Finset.univ.erase (1:Character q)
  have remove : ∑ χ ∈ Sχ, T χ = φ*R-T 1 := by
    rw [← inv,eq_sub_iff_add_eq]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have card : Sχ.card ≤ q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    exact (Finset.card_le_card (Finset.erase_subset ..)).trans (by simpa using h.le)
  have major : ‖∑ χ ∈ Sχ, T χ‖ ≤ (q.totient:ℝ)*E := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Sχ, E := by
        apply Finset.sum_le_sum
        intro χ hχ
        have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
        dsimp only [T]
        rw [norm_mul,Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans (bound χ hne)
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr
  change ‖R-_/φ‖ ≤ E
  rw [← one,show R-T 1/φ=(φ*R-T 1)/φ by field_simp,← remove,norm_div]
  have fnorm : ‖φ‖ = (q.totient:ℝ) := by simp [φ]
  rw [fnorm]
  exact (div_le_iff₀ (by exact_mod_cast (NeZero.pos q.totient))).mpr (by simpa [mul_comm] using major)

end GoldbachSpectral435
end LiLiuSource43

noncomputable section LiLiuSource44
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

set_option maxHeartbeats 1600000 in
lemma finite_double_mellin_inversion_series {ι : Type*} [Countable ι]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (l r : ℝ)
    (hsupp : Function.support f ⊆ Icc l r) (σ : ℝ) (hσ : 0 < σ) (u : ι → ℝ) (b : ι → ℂ)
    (hu : ∀ i, 0 < u i)
    (hb : Summable (fun i => ‖b i‖ * Real.rpow (u i) (-σ) ^ 2)) :
    Integrable (fun p : ℝ × ℝ => ∑' i,
      b i * (mellin (fun u => (f u:ℂ)) (line σ p.1) * (u i : ℂ) ^ (-line σ p.1)) *
        (mellin (fun u => (f u:ℂ)) (line σ p.2) * (u i : ℂ) ^ (-line σ p.2))) ∧
    HasSum (fun i => b i * (f (u i) : ℂ) ^ 2)
      (verticalMellin σ (fun s => verticalMellin σ (fun z => ∑' i,
        b i * (mellin (fun u => (f u:ℂ)) s * (u i : ℂ) ^ (-s)) *
          (mellin (fun u => (f u:ℂ)) z * (u i : ℂ) ^ (-z))))) := by
  let F : ι → ℝ × ℝ → ℂ := fun i p =>
    b i * (mellin (fun u => (f u:ℂ)) (line σ p.1) * (u i : ℂ) ^ (-line σ p.1)) *
      (mellin (fun u => (f u:ℂ)) (line σ p.2) * (u i : ℂ) ^ (-line σ p.2))
  let B : ι → ℝ × ℝ → ℝ := fun i p =>
    (‖b i‖ * Real.rpow (u i) (-σ) ^ 2) *
      (‖mellin (fun u => (f u:ℂ)) (line σ p.1)‖ * ‖mellin (fun u => (f u:ℂ)) (line σ p.2)‖)
  have hi (i : ι) : Integrable (F i) :=
    ((compact_mellin_finite_inversion_integrable f hf l r hsupp σ hσ (u i) (hu i)).const_mul (b i)).mul_prod
      (compact_mellin_finite_inversion_integrable f hf l r hsupp σ hσ (u i) (hu i))
  have heq (i : ι) (p : ℝ × ℝ) : ‖F i p‖ = B i p := by
    simp only [F, B, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hu i)]
    simp only [line, neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_self, add_zero, Real.rpow_eq_pow]
    ring
  have hBi : Integrable (fun p : ℝ × ℝ => ∑' i, B i p) := by
    simp only [B, tsum_mul_right]
    exact ((compact_mellin_finite_verticalIntegrable f hf l r hsupp σ hσ).norm.mul_prod
      (compact_mellin_finite_verticalIntegrable f hf l r hsupp σ hσ).norm).const_mul _
  have hsum : ∀ p : ℝ × ℝ, Summable (fun i => F i p) := by
    intro p
    apply Summable.of_norm
    simpa only [heq, B] using hb.mul_right
      (‖mellin (fun u => (f u:ℂ)) (line σ p.1)‖ * ‖mellin (fun u => (f u:ℂ)) (line σ p.2)‖)
  have hInt : Integrable (fun p : ℝ × ℝ => ∑' i, F i p) := by
    apply hBi.mono' (AEStronglyMeasurable.tsum (fun i => (hi i).aestronglyMeasurable))
    filter_upwards [] with p
    simpa only [heq] using norm_tsum_le_tsum_norm (hsum p).norm
  refine ⟨hInt, ?_⟩
  have h := hasSum_integral_of_dominated_convergence B
    (fun i => (hi i).aestronglyMeasurable)
    (fun i => Eventually.of_forall (fun p => (heq i p).le))
    (Eventually.of_forall (fun p => hb.mul_right _)) hBi
    (Eventually.of_forall (fun p => (hsum p).hasSum))
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹
  have hscaled := h.mul_left (c * c)
  convert hscaled using 1
  · ext i
    dsimp [F]
    rw [Measure.volume_eq_prod, integral_prod_mul
      (fun x : ℝ => b i * (mellin (fun u => (f u:ℂ)) (line σ x) * (u i : ℂ) ^ (-line σ x)))
      (fun y : ℝ => mellin (fun u => (f u:ℂ)) (line σ y) * (u i : ℂ) ^ (-line σ y)), integral_const_mul]
    rw [compact_mellin_finite_inversion f hf l r hsupp σ hσ (u i) (hu i)]
    unfold verticalMellin
    dsimp [c]
    ring
  · rw [Measure.volume_eq_prod, integral_prod _ hInt]
    simp only [verticalMellin, integral_const_mul]
    dsimp [c, F]
    ring

end ConditionalGoldbach
end
end LiLiuSource44

noncomputable section LiLiuSource46
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def diagonalSeries (N : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, if 0 < n ∧ Nat.Coprime n N then
    (mangoldt n : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0

def densitySeries (N : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, if 0 < k then (singularSeries (k * N) : ℂ) / (k : ℂ) ^ w else 0

def densityEulerProduct (N : ℕ) (w : ℂ) : ℂ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p ∧ ¬p ∣ N then
    1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1

def continuedDensity (N : ℕ) (w : ℂ) : ℂ :=
  singularSeries N * riemannZeta w * densityEulerProduct N w

def betaKernel (s z : ℂ) : ℂ :=
  betaIntegral (1 / 2 - s) (s + z) + betaIntegral (1 / 2 - z) (s + z) -
    betaIntegral (1 / 2 - s) (1 / 2 - z)

def gammaQuotient (s : ℂ) : ℂ :=
  Gamma ((3 / 2 - s) / 2) / Gamma ((3 / 2 + s) / 2)

def betaModel (N : ℕ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * continuedDensity N (s + z) * betaKernel s z

def continuedModel (N : ℕ) (s z : ℂ) : ℂ :=
  singularSeries N * ((Real.pi : ℂ) / N) ^ (s + z) *
    densityEulerProduct N (s + z) * riemannZeta (1 - s - z) *
    gammaQuotient s * gammaQuotient z

def residual (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  characterKernel N s z - diagonalSeries N (s + z) - continuedModel N s z

end ConditionalGoldbach
end
end LiLiuSource46

noncomputable section LiLiuSource47
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma LSeriesSummable_mangoldt_sq (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => if Nat.Coprime n N then (mangoldt n : ℂ)^2 else 0) s := by
  have hf := LSeriesSummable_logMul_of_lt_re (f := LSeries.logMul 1)
    (s := s) (by rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  rw [LSeriesSummable, ← summable_norm_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le (n := n) s ?_)
  change ‖(if Nat.Coprime n N then (mangoldt n : ℂ)^2 else 0)‖ ≤
    ‖Complex.log n * (Complex.log n * 1)‖
  by_cases hn : Nat.Coprime n N
  · rw [ite_eq_left hn]
    simp only [norm_pow, mul_one, norm_mul]
    have hΛ : ‖(mangoldt n : ℂ)‖ ≤ ‖Complex.log n‖ := by
      simpa [mangoldt, abs_of_nonneg, ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.natCast_log, Real.log_natCast_nonneg]
        using (ArithmeticFunction.vonMangoldt_le_log (n := n))
    nlinarith [norm_nonneg (mangoldt n : ℂ), norm_nonneg (Complex.log n)]
  · simp only [hn, ite_false, norm_zero]
    positivity

lemma diagonalSeries_eq_LSeries (N : ℕ) (w : ℂ) :
    diagonalSeries N w =
      LSeries (fun n : ℕ => if Nat.Coprime n N then (mangoldt n : ℂ)^2 else 0) (1 + w) := by
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  · simp only [LSeries.term, ite_false, Nat.pos_iff_ne_zero, hn]
    split_ifs <;> simp_all

lemma diagonalSeries_summable (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ => if 0 < n ∧ Nat.Coprime n N then
      ‖(mangoldt n : ℂ)^2 / (n : ℂ) ^ (1 + w)‖ else 0) := by
  have h := (LSeriesSummable_mangoldt_sq N (s := 1 + w) (by simpa using hw)).norm
  apply h.congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  · simp only [LSeries.term, ite_false, Nat.pos_iff_ne_zero, hn]
    split_ifs <;> simp_all

lemma diagonalSeries_differentiableAt (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (diagonalSeries N) w := by
  have hab : LSeries.abscissaOfAbsConv
      (fun n : ℕ => if Nat.Coprime n N then (mangoldt n : ℂ)^2 else 0) ≤ (1 : ℝ) := by
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => LSeriesSummable_mangoldt_sq N hs)
  have ht : (1 : EReal) < ((1 + w).re : ℝ) := by
    exact_mod_cast (show (1 : ℝ) < (1 + w).re by simpa using hw)
  have hd := (LSeries_hasDerivAt (lt_of_le_of_lt hab ht)).differentiableAt
  simpa only [Function.comp_def, ← diagonalSeries_eq_LSeries] using
    hd.comp w ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)

end ConditionalGoldbach
end
end LiLiuSource47

noncomputable section LiLiuSource48
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

lemma mellin_diagonal_rescale (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (s z a : ℂ) :
    a / (n : ℂ) * (((n : ℝ) / N : ℝ) : ℂ) ^ (-s) *
        (((n : ℝ) / N : ℝ) : ℂ) ^ (-z) =
      (N : ℂ) ^ (s + z) * (a / (n : ℂ) ^ (1 + (s + z))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hncp (w : ℂ) : (n : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  have hNcp (w : ℂ) : (N : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN0)
  rw [Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (a := (n : ℝ)) (b := (N : ℝ)) (by positivity) (by positivity),
    Complex.div_cpow_ofReal_nonneg (a := (n : ℝ)) (b := (N : ℝ)) (by positivity) (by positivity),
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp only [cpow_neg, cpow_add _ _ hn0, cpow_add _ _ hN0, cpow_one]
  field_simp

end ConditionalGoldbach
end
end LiLiuSource48

noncomputable section LiLiuSource49
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def hardyWeight (a b τ : ℝ) : ℝ := Real.exp (2 * a * τ) + Real.exp (2 * b * τ)

def hardyMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ))

abbrev HardySpace (a b : ℝ) := Lp ℂ 2 (hardyMeasure a b)

def fourierLaplace {a b : ℝ} (ψ : HardySpace a b) (s : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, ψ τ * Complex.exp (s * τ)

def IsRawHardy (a b : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (strip a b) ∧
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 →
      Integrable (fun t : ℝ => ‖f (line (a + ε) t)‖ ^ 2 +
        ‖f (line (b - ε) t)‖ ^ 2) ∧
      (∫ t : ℝ, ‖f (line (a + ε) t)‖ ^ 2 + ‖f (line (b - ε) t)‖ ^ 2) ≤ C

end ConditionalGoldbach
end
end LiLiuSource49

noncomputable section LiLiuSource50
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def paperInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : ℂ := inner ℂ v u

def IsHilbertSchmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ b : HilbertBasis ℕ ℂ H, Summable (fun j => ‖T (b j)‖ ^ 2)

def hsNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ℝ :=
  if h : ∃ b : HilbertBasis ℕ ℂ H, Summable (fun j => ‖T (b j)‖ ^ 2)
  then Real.sqrt (∑' j, ‖T ((Classical.choose h) j)‖ ^ 2) else 0

structure SpectralData {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) where
  basis : HilbertBasis ℕ ℂ H
  values : ℕ → ℝ
  diagonal : ∀ j, T (basis j) = (values j : ℂ) • basis j
  squareSummable : Summable (fun j => values j ^ 2)

def eigenvalues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ℕ → ℝ :=
  if h : Nonempty (SpectralData T) then (Classical.choice h).values else 0

end ConditionalGoldbach
end
end LiLiuSource50

noncomputable section LiLiuSource54
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

structure FiniteModelWeight (φ : ℝ → ℝ) where
  smooth : ContDiff ℝ 6 φ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_lt_one : upper < 1
  lower_le_upper : lower ≤ upper
  support_subset : Function.support φ ⊆ Icc lower upper

namespace FiniteModelWeight
lemma continuous {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) : Continuous φ := hφ.smooth.continuous
lemma hasCompactSupport {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ.support_subset
lemma mem_support_interval {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) {u : ℝ}
    (hu : φ u ≠ 0) : u ∈ Icc hφ.lower hφ.upper := hφ.support_subset hu
lemma mem_support_unit {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) {u : ℝ}
    (hu : φ u ≠ 0) : u ∈ Ioo (0 : ℝ) 1 :=
  ⟨hφ.lower_pos.trans_le (hφ.mem_support_interval hu).1,
    (hφ.mem_support_interval hu).2.trans_lt hφ.upper_lt_one⟩
lemma eq_zero_of_nonpos {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) {u : ℝ}
    (hu : u ≤ 0) : φ u = 0 := by
  by_contra hn
  exact (not_lt_of_ge hu) (hφ.mem_support_unit hn).1
lemma norm_bounded {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) :
    ∃ B : ℝ, ∀ u : ℝ, ‖(φ u : ℂ)‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := hφ.lower) (b := hφ.upper)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  refine ⟨|B|+1,fun u => ?_⟩
  by_cases hu : φ u = 0
  · simp [hu]; positivity
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (hB u (hφ.mem_support_interval hu)).trans (by linarith [le_abs_self B])
end FiniteModelWeight

namespace FiniteModel

def modelMass (φ : ℝ → ℝ) : ℝ := ∫ u in (0 : ℝ)..1, φ u * φ (1-u)

lemma companion_contDiff {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) :
    ContDiff ℝ 6 (companion φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ≠ 0
  · exact (Real.contDiffAt_sqrt hx).mul hφ.smooth.contDiffAt
  · have hx0 : x = 0 := by simpa using hx
    subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hφ.lower_pos] with u hu
    have hz : φ u = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hφ.mem_support_interval hn).1) hu
    simp [companion,hz]

lemma companion_support_subset {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) :
    Function.support (companion φ) ⊆ Icc hφ.lower hφ.upper := by
  intro x hx
  exact hφ.mem_support_interval (mul_ne_zero_iff.mp hx).2

theorem mellinWeight_convergent {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) (s : ℂ) :
    MellinConvergent (fun u => (companion φ u : ℂ)) s := by
  have hsupp : Function.support (fun u : ℝ => (u : ℂ) ^ (s - 1) *
      (companion φ u : ℂ)) ⊆ Icc hφ.lower hφ.upper := by
    intro u hu
    apply companion_support_subset hφ
    intro hzero
    exact hu (by simp [hzero])
  change IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (companion φ u : ℂ)) (Ioi 0)
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  apply ContinuousOn.integrableOn_Icc
  intro u hu
  have hu0 : u ≠ 0 := by linarith [hu.1, hφ.lower_pos]
  exact ((Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu0)).mul
    (Complex.continuous_ofReal.continuousAt.comp (companion_contDiff hφ).continuous.continuousAt)).continuousWithinAt

lemma mellinWeight_verticalIntegrable {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) : VerticalIntegrable (mellinWeight φ) σ :=
  compact_mellin_finite_verticalIntegrable (companion φ)
    ((companion_contDiff hφ).of_le (by norm_num)) _ _ (companion_support_subset hφ) σ hσ

lemma mellinWeight_inversion {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (u : ℝ) (hu : 0 < u) :
    (companion φ u : ℂ) = verticalMellin σ (fun s => mellinWeight φ s * (u : ℂ)^(-s)) :=
  compact_mellin_finite_inversion (companion φ)
    ((companion_contDiff hφ).of_le (by norm_num)) _ _ (companion_support_subset hφ) σ hσ u hu

lemma mellinWeight_uniform_decay (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc lo hi, ∀ t : ℝ,
      ‖mellinWeight φ (line x t)‖ ≤ C*(1+|t|)⁻¹^6 := by
  obtain ⟨C,hC,hbound⟩ := compact_mellin_finite_decay 6 (companion φ)
    (companion_contDiff hφ) _ _ (companion_support_subset hφ) lo hi hlo hlh
  refine ⟨C,hC,fun x hx t => ?_⟩
  simpa [mellinWeight,line] using hbound (line x t) (by simpa [line] using hx)

theorem mellinWeight_differentiable {φ : ℝ → ℝ} (hφ : FiniteModelWeight φ) :
    Differentiable ℂ (mellinWeight φ) := by
  have hc : Continuous (fun u : ℝ => (companion φ u : ℂ)) :=
    Complex.continuous_ofReal.comp (companion_contDiff hφ).continuous
  have htop : (fun u : ℝ => (companion φ u : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop hφ.upper] with u hu
    have hz : companion φ u = 0 := by
      by_contra hn
      exact (not_lt_of_ge (companion_support_subset hφ hn).2) hu
    simp [hz]
  have hbot : (fun u : ℝ => (companion φ u : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < hφ.lower from hφ.lower_pos))] with u hu
    have hz : companion φ u = 0 := by
      by_contra hn
      exact (not_lt_of_ge (companion_support_subset hφ hn).1) hu
    simp [hz]
  intro s
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.locallyIntegrable.locallyIntegrableOn _)
  · exact htop.trans_isBigO (Asymptotics.isBigO_zero _ _)
  · linarith
  · exact hbot.trans_isBigO (Asymptotics.isBigO_zero _ _)
  · linarith

end FiniteModel
end ConditionalGoldbach
end
end LiLiuSource54

noncomputable section LiLiuSource55
open MeasureTheory ConditionalGoldbach Complex
namespace GoldbachSpectral435

def diagCoeff (N i : ℕ) : ℂ := if (i+1).Coprime N then (mangoldt (i+1):ℂ)^2/(i+1:ℕ) else 0

theorem diagonal_test (N M : ℕ) (hm : 0 < M) (φ : ℝ → ℝ) (smooth : FiniteModelWeight φ)
    (σ : ℝ) (hs : 0 < σ) :
    let D := fun s z : ℂ => (M:ℂ)^(s+z)*mellinWeight φ s*mellinWeight φ z*diagonalSeries N (s+z)
    Integrable (fun p : ℝ × ℝ => D (line σ p.1) (line σ p.2)) ∧
      verticalMellin σ (fun s => verticalMellin σ (D s)) =
        ∑' i : ℕ, diagCoeff N i*(companion φ ((i+1:ℕ)/(M:ℝ)):ℂ)^2 := by
  intro D
  let u := fun i : ℕ => (i+1:ℕ)/(M:ℝ)
  have up (i : ℕ) : 0 < u i := by dsimp [u]; positivity
  have su : Summable (fun i : ℕ => ‖diagCoeff N i‖ * Real.rpow (u i) (-σ)^2) := by
    have h := diagonalSeries_summable N (w := (σ:ℂ)+σ) (by simpa using hs)
    apply (((summable_nat_add_iff 1).2 h).mul_left ‖(M:ℂ)^((σ:ℂ)+σ)‖).congr
    intro i
    have ident := congrArg norm (mellin_diagonal_rescale M (i+1) hm (by omega) (σ:ℂ) (σ:ℂ) ((mangoldt (i+1):ℂ)^2))
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < (i+1:ℕ)/(M:ℝ)),neg_re,ofReal_re,
      ← Real.rpow_eq_pow] at ident
    simp only [diagCoeff,Nat.succ_pos,true_and]
    split_ifs
    · simpa only [u,pow_two,mul_assoc] using ident.symm
    · simp
  let F := fun (i : ℕ) (s z : ℂ) => diagCoeff N i *
    (mellinWeight φ s*(u i:ℂ)^(-s))*(mellinWeight φ z*(u i:ℂ)^(-z))
  have iden (s z : ℂ) (h : 0 < (s+z).re) : ∑' i : ℕ, F i s z = D s z := by
    have summ : Summable (fun n : ℕ => if 0 < n ∧ n.Coprime N then
        (mangoldt n:ℂ)^2/(n:ℂ)^(1+(s+z)) else 0) := by
      apply Summable.of_norm
      simpa only [apply_ite norm,norm_zero] using diagonalSeries_summable N h
    dsimp only [D]
    unfold diagonalSeries
    rw [summ.tsum_eq_zero_add]
    simp only [Nat.not_lt_zero,false_and,ite_false,zero_add,Nat.succ_pos,true_and]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [F,diagCoeff]
    split_ifs
    · have r := mellin_diagonal_rescale M (i+1) hm (by omega) s z ((mangoldt (i+1):ℂ)^2)
      calc
        _ = ((mangoldt (i+1):ℂ)^2/(i+1:ℕ)*(u i:ℂ)^(-s)*(u i:ℂ)^(-z))*(mellinWeight φ s*mellinWeight φ z) := by ring
        _ = _ := by dsimp only [u]; rw [r]; ring
    · ring
  have spec := finite_double_mellin_inversion_series (companion φ)
    ((FiniteModel.companion_contDiff smooth).of_le (by norm_num)) _ _ (FiniteModel.companion_support_subset smooth)
    σ hs u (diagCoeff N) up su
  have hline (t v : ℝ) : 0 < (line σ t+line σ v).re := by simp [line]; linarith
  constructor
  · exact spec.1.congr (Filter.Eventually.of_forall (fun p => iden _ _ (hline p.1 p.2)))
  · rw [spec.2.tsum_eq]
    unfold verticalMellin
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    exact (iden _ _ (hline t v)).symm

end GoldbachSpectral435
end LiLiuSource55

noncomputable section LiLiuSource56
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma beta_substitution_image (h : ℝ) (hh : 0 < h) :
    (fun u : ℝ => h * u / (1 - u)) '' Ioo 0 1 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact div_pos (mul_pos hh hu.1) (sub_pos.mpr hu.2)
  · intro hx
    change 0 < x at hx
    refine ⟨x / (h + x), ?_, ?_⟩
    · constructor
      · exact div_pos hx (by linarith)
      · exact (div_lt_one (by linarith)).2 (by linarith)
    · have hd : h + x ≠ 0 := ne_of_gt (by linarith)
      have hx' : 1 - x / (h + x) ≠ 0 := by
        apply ne_of_gt
        exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
      field_simp [hh.ne'];
      ring

lemma beta_substitution_injective (h : ℝ) (hh : 0 < h) :
    Set.InjOn (fun u : ℝ => h * u / (1 - u)) (Ioo 0 1) := by
  intro u hu v hv heq
  have hu0 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
  have hv0 : 1 - v ≠ 0 := ne_of_gt (sub_pos.mpr hv.2)
  have he := (div_eq_div_iff hu0 hv0).mp heq
  nlinarith

lemma beta_substitution_deriv (h u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => h * u / (1 - u)) (h / (1 - u) ^ 2) u := by
  convert ((hasDerivAt_id u).const_mul h).fun_div ((hasDerivAt_const u 1).sub (hasDerivAt_id u))
    (ne_of_gt (sub_pos.mpr hu.2)) using 1 <;> simp only [Pi.sub_apply, id_eq]; ring

lemma beta_substitution_integrand (h : ℝ) (hh : 0 < h) (s z : ℂ)
    (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (h / (1 - u) ^ 2 : ℝ) •
      (((h * u / (1 - u) : ℝ) : ℂ) ^ (-1 / 2 - s) *
        ((h * u / (1 - u) + h : ℝ) : ℂ) ^ (-1 / 2 - z)) =
    (h : ℂ) ^ (-(s + z)) *
      ((u : ℂ) ^ ((1 / 2 - s) - 1) * (1 - (u : ℂ)) ^ ((s + z) - 1)) := by
  have hv : 0 < 1 - u := sub_pos.mpr hu.2
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hvC : (1 - (u : ℂ)) ≠ 0 := by exact_mod_cast hv.ne'
  have hsum : h * u / (1 - u) + h = h / (1 - u) := by field_simp; ring
  rw [hsum]
  simp only [Complex.real_smul, Complex.ofReal_div]
  rw [Complex.div_cpow_ofReal_nonneg (mul_pos hh hu.1).le hv.le,
    Complex.div_cpow_ofReal_nonneg hh.le hv.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hh.le hu.1.le]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have he1 : -1 / 2 - s = (1 / 2 - s) - 1 := by ring
  rw [he1]
  have hpH : (h : ℂ) * ((h : ℂ) ^ ((1 / 2 - s) - 1) * (h : ℂ) ^ (-1 / 2 - z)) =
      (h : ℂ) ^ (-(s + z)) := by
    calc
      _ = (h : ℂ) ^ (1 : ℂ) * ((h : ℂ) ^ ((1 / 2 - s) - 1) *
          (h : ℂ) ^ (-1 / 2 - z)) := by rw [Complex.cpow_one]
      _ = _ := by
        rw [← Complex.cpow_add _ _ hc, ← Complex.cpow_add _ _ hc]
        congr 1
        ring
  have hpV : (1 - (u : ℂ)) ^ (2 : ℕ) *
      ((1 - (u : ℂ)) ^ ((1 / 2 - s) - 1) * (1 - (u : ℂ)) ^ (-1 / 2 - z)) =
      (1 - (u : ℂ)) ^ (1 - (s + z)) := by
    rw [← Complex.cpow_add _ _ hvC, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hvC]
    congr 1
    ring
  calc
    _ = (h : ℂ) * ((h : ℂ) ^ ((1 / 2 - s) - 1) * (h : ℂ) ^ (-1 / 2 - z)) *
        (u : ℂ) ^ ((1 / 2 - s) - 1) /
      ((1 - (u : ℂ)) ^ (2 : ℕ) *
        ((1 - (u : ℂ)) ^ ((1 / 2 - s) - 1) * (1 - (u : ℂ)) ^ (-1 / 2 - z))) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by
      have hvInv : ((1 - (u : ℂ)) ^ (1 - (s + z)))⁻¹ =
          (1 - (u : ℂ)) ^ ((s + z) - 1) := by
        rw [← Complex.cpow_neg]
        congr 1
        ring
      rw [hpH, hpV, div_eq_mul_inv, hvInv]
      ring

lemma beta_difference_integral (h : ℝ) (hh : 0 < h) (s z : ℂ) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-1 / 2 - s) * (x + h : ℂ) ^ (-1 / 2 - z)) =
      (h : ℂ) ^ (-(s + z)) * betaIntegral (1 / 2 - s) (s + z) := by
  rw [← beta_substitution_image h hh]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (beta_substitution_deriv h u hu).hasDerivWithinAt)
    (beta_substitution_injective h hh)]
  calc
    _ = ∫ u in Ioo (0 : ℝ) 1, (h : ℂ) ^ (-(s + z)) *
        ((u : ℂ) ^ ((1 / 2 - s) - 1) * (1 - (u : ℂ)) ^ ((s + z) - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [abs_of_pos (div_pos hh (sq_pos_of_pos (sub_pos.mpr hu.2)))]
      simpa only [Complex.ofReal_add] using beta_substitution_integrand h hh s z u hu
    _ = _ := by
      rw [integral_const_mul, betaIntegral,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

lemma beta_sum_integral (h : ℝ) (hh : 0 < h) (s z : ℂ) :
    (∫ x in Ioo (0 : ℝ) h, (x : ℂ) ^ (-1 / 2 - s) * (h - x : ℂ) ^ (-1 / 2 - z)) =
      (h : ℂ) ^ (-(s + z)) * betaIntegral (1 / 2 - s) (1 / 2 - z) := by
  have he1 : (1 / 2 - s : ℂ) - 1 = -1 / 2 - s := by ring
  have he2 : (1 / 2 - z : ℂ) - 1 = -1 / 2 - z := by ring
  have he3 : (1 / 2 - s : ℂ) + (1 / 2 - z) - 1 = -(s + z) := by ring
  simpa only [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo,
    he1, he2, he3, Complex.ofReal_sub] using Complex.betaIntegral_scaled (1 / 2 - s) (1 / 2 - z) hh

lemma beta_difference_integrable (h : ℝ) (hh : 0 < h) (s z : ℂ)
    (hd : (s, z) ∈ betaDomain) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-1 / 2 - s) *
      (x + h : ℂ) ^ (-1 / 2 - z)) (Ioi 0) := by
  have hs : 0 < (1 / 2 - s).re := by simp only [sub_re]; norm_num; linarith [hd.1]
  have hz : 0 < (s + z).re := hd.2.2
  have hi := Complex.betaIntegral_convergent hs hz
  rw [← beta_substitution_image h hh,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu => (beta_substitution_deriv h u hu).hasDerivWithinAt)
      (beta_substitution_injective h hh)]
  apply IntegrableOn.congr_fun ((hi.1.mono_set Ioo_subset_Ioc_self).const_mul ((h : ℂ) ^ (-(s + z))))
  · intro u hu
    dsimp only
    rw [abs_of_pos (div_pos hh (sq_pos_of_pos (sub_pos.mpr hu.2)))]
    simpa only [Complex.ofReal_add] using (beta_substitution_integrand h hh s z u hu).symm
  · exact measurableSet_Ioo

lemma beta_sum_integrable (h : ℝ) (hh : 0 < h) (s z : ℂ)
    (hd : (s, z) ∈ betaDomain) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-1 / 2 - s) *
      (h - x : ℂ) ^ (-1 / 2 - z)) (Ioo 0 h) := by
  have hs : 0 < (1 / 2 - s).re := by simp only [sub_re]; norm_num; linarith [hd.1]
  have hz : 0 < (1 / 2 - z).re := by simp only [sub_re]; norm_num; linarith [hd.2.1]
  have hi := Complex.betaIntegral_convergent hs hz
  have hi' := hi.comp_mul_right (c := h⁻¹)
  simp only [zero_div, one_div, inv_inv, ← div_eq_mul_inv] at hi'
  have he1 : (1 / 2 - s : ℂ) - 1 = -1 / 2 - s := by ring
  have he2 : (1 / 2 - z : ℂ) - 1 = -1 / 2 - z := by ring
  apply IntegrableOn.congr_fun ((hi'.1.mono_set Ioo_subset_Ioc_self).const_mul
    ((h : ℂ) ^ ((-1 / 2 - s) + (-1 / 2 - z))))
  · intro x hx
    dsimp only
    have hxh : 0 ≤ x / h := (div_pos hx.1 hh).le
    have hrest : 0 ≤ 1 - x / h := sub_nonneg.mpr ((div_le_one hh).2 hx.2.le)
    have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    calc
      _ = ((h : ℂ) ^ (-1 / 2 - s) * ((x / h : ℝ) : ℂ) ^ (-1 / 2 - s)) *
          ((h : ℂ) ^ (-1 / 2 - z) * ((1 - x / h : ℝ) : ℂ) ^ (-1 / 2 - z)) := by
        rw [Complex.cpow_add _ _ hc]
        simp only [Complex.ofReal_sub, Complex.ofReal_one]
        ring_nf
      _ = (h * (x / h) : ℝ) ^ (-1 / 2 - s) * (h * (1 - x / h) : ℝ) ^ (-1 / 2 - z) := by
        simp only [Complex.ofReal_mul]
        rw [Complex.mul_cpow_ofReal_nonneg hh.le hxh,
          Complex.mul_cpow_ofReal_nonneg hh.le hrest]
      _ = _ := by
        congr 2
        · field_simp
        · push_cast
          field_simp
  · exact measurableSet_Ioo

end ConditionalGoldbach
end
end LiLiuSource56

noncomputable section LiLiuSource57
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma measurable_complex_cpow {α : Type*} [MeasurableSpace α] (f g : α → ℂ)
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x ^ g x) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

end ConditionalGoldbach
end
end LiLiuSource57

noncomputable section LiLiuSource58
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
namespace FiniteModel

lemma measurable_complex_cpow {α : Type*} [MeasurableSpace α] (f g : α → ℂ)
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x ^ g x) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

lemma mellinWeight_pairing_integrable (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (g : ℝ → ℂ) (hg : Measurable g)
    (hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-(σ : ℂ)) * g u) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ => mellinWeight φ (line σ p.1) *
      (p.2 : ℂ) ^ (-line σ p.1) * g p.2) (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun p : ℝ × ℝ => mellinWeight φ (line σ p.1) *
      (p.2 : ℂ) ^ (-line σ p.1) * g p.2) := by
    apply Measurable.mul
    · apply Measurable.mul
      · exact (mellinWeight_differentiable hφ).continuous.measurable.comp (by unfold line; fun_prop)
      · exact measurable_complex_cpow _ _ (by fun_prop) (by unfold line; fun_prop)
    · exact hg.comp measurable_snd
  apply ((mellinWeight_verticalIntegrable hφ σ hσ).norm.mul_prod hi.norm).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)] with p hu
  rcases p with ⟨t, u⟩
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, neg_re, ofReal_re]
  simp only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_self, add_zero]
  exact (mul_assoc _ _ _).le

lemma mellinWeight_pairing (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (g : ℝ → ℂ) (hg : Measurable g)
    (hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-(σ : ℂ)) * g u) (Ioi 0)) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-line σ t) * g u) ∧
    (∫ u in Ioi (0 : ℝ), (companion φ u : ℂ) * g u) =
      verticalMellin σ (fun s => mellinWeight φ s *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-s) * g u) := by
  have hF := mellinWeight_pairing_integrable φ hφ σ hσ g hg hi
  constructor
  · simpa only [mul_assoc, integral_const_mul] using hF.integral_prod_left
  · have hs := integral_integral_swap (f := fun t u : ℝ =>
      mellinWeight φ (line σ t) * (u : ℂ) ^ (-line σ t) * g u) hF
    simp only [integral_mul_const] at hs
    unfold verticalMellin
    simp only [mul_assoc, integral_const_mul] at hs
    rw [hs]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [mellinWeight_inversion hφ σ hσ u hu]
    simp only [verticalMellin, mul_assoc]

lemma companion_mul_neg_half (φ : ℝ → ℝ) (u : ℝ) (hu : 0 < u) :
    (companion φ u : ℂ) * (u : ℂ)^(-1/2 : ℂ) = (φ u : ℂ) := by
  have hh : (u : ℂ)^(1/2 : ℂ) = (Real.sqrt u : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le]
    congr 1
    norm_num
  have he : (-1/2 : ℂ) = -(1/2) := by ring
  rw [he, cpow_neg, hh, companion, ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne']

lemma mellin_phi_kernel_pairing (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (g : ℝ → ℂ) (hg : Measurable g)
    (hi : IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0)) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-line σ t) * g u) ∧
    (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
      verticalMellin σ (fun s => mellinWeight φ s *
        ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u) := by
  have hp (s : ℂ) (u : ℝ) (hu : 0 < u) :
      (u : ℂ)^(-s) * ((u : ℂ)^(-1/2 : ℂ) * g u) =
        (u : ℂ)^(-1/2-s) * g u := by
    rw [← mul_assoc, ← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
    congr 2
    ring
  have hg' : Measurable (fun u : ℝ => (u : ℂ)^(-1/2 : ℂ) * g u) :=
    (measurable_complex_cpow _ _ (by fun_prop) measurable_const).mul hg
  have hi' : IntegrableOn (fun u : ℝ => (u : ℂ)^(-(σ : ℂ)) *
      ((u : ℂ)^(-1/2 : ℂ) * g u)) (Ioi 0) := by
    apply hi.congr_fun _ measurableSet_Ioi
    intro u hu
    exact (hp σ u hu).symm
  have h := mellinWeight_pairing φ hφ σ hσ _ hg' hi'
  have he (s : ℂ) : (∫ u in Ioi (0 : ℝ), (u : ℂ)^(-s) *
      ((u : ℂ)^(-1/2 : ℂ) * g u)) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact hp s u hu
  simp only [he] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [← mul_assoc, companion_mul_neg_half φ u hu]

end FiniteModel
end ConditionalGoldbach
end
end LiLiuSource58

noncomputable section LiLiuSource59
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma gamma_reflection_inverse {a : ℂ} (ha : 0 < a.re) (ha1 : a.re < 1) :
    (Gamma (1 - a))⁻¹ = Gamma a * Complex.sin (Real.pi * a) / Real.pi := by
  have hga := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb := Complex.Gamma_ne_zero_of_re_pos (s := 1 - a) (by simp; linarith)
  have hR := Complex.Gamma_mul_Gamma_one_sub a
  have hs : Complex.sin (Real.pi * a) ≠ 0 := by
    intro hs
    rw [hs, div_zero] at hR
    exact (mul_ne_zero hga hgb) hR
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply (eq_div_iff hπ).2
  calc
    _ = (Gamma (1 - a))⁻¹ * ((Gamma a * Gamma (1 - a)) * Complex.sin (Real.pi * a)) := by
      congr 1
      exact ((eq_div_iff hs).mp hR).symm
    _ = _ := by field_simp

lemma gamma_half_ratio {a : ℂ} (ha : 0 < a.re) (ha1 : a.re < 1) :
    Gamma ((a + 1) / 2) / Gamma (1 - a / 2) =
      (2 : ℂ) ^ (1 - a) / Real.sqrt Real.pi * Gamma a * Complex.sin (Real.pi * a / 2) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hr : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [div_eq_mul_inv, gamma_reflection_inverse (a := a / 2)
    (by simp; linarith) (by simp; linarith)]
  have hdup := Complex.Gamma_mul_Gamma_add_half (a / 2)
  have he1 : a / 2 + 1 / 2 = (a + 1) / 2 := by ring
  have he2 : 2 * (a / 2) = a := by ring
  rw [he1, he2] at hdup
  calc
    _ = (Gamma (a / 2) * Gamma ((a + 1) / 2)) * Complex.sin (Real.pi * a / 2) / Real.pi := by
      rw [show (Real.pi : ℂ) * (a / 2) = Real.pi * a / 2 by ring]
      ring
    _ = _ := by
      rw [hdup, ← hsq]
      field_simp

lemma beta_sine_identity (x y : ℂ) :
    Complex.sin x + Complex.sin y - Complex.sin (x + y) =
      4 * Complex.sin (x / 2) * Complex.sin (y / 2) * Complex.sin ((x + y) / 2) := by
  have hd : Complex.sin (x + y) = 2 * Complex.sin ((x + y) / 2) * Complex.cos ((x + y) / 2) := by
    convert Complex.sin_two_mul ((x + y) / 2) using 1
    congr 1
    ring
  rw [Complex.sin_add_sin, hd]
  calc
    _ = 2 * Complex.sin ((x + y) / 2) *
        (Complex.cos ((x - y) / 2) - Complex.cos ((x + y) / 2)) := by ring
    _ = _ := by
      rw [Complex.cos_sub_cos,
        show ((x - y) / 2 + (x + y) / 2) / 2 = x / 2 by ring,
        show ((x - y) / 2 - (x + y) / 2) / 2 = -(y / 2) by ring,
        Complex.sin_neg]
      ring

lemma beta_triangle_gamma {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (habc : a + b + c = 1) :
    betaIntegral a b + betaIntegral c b - betaIntegral a c =
      Gamma a * Gamma b * Gamma c / Real.pi *
        (Complex.sin (Real.pi * a) + Complex.sin (Real.pi * c) - Complex.sin (Real.pi * b)) := by
  have hr := congrArg Complex.re habc
  simp only [add_re, one_re] at hr
  have ha1 : a.re < 1 := by linarith
  have hb1 : b.re < 1 := by linarith
  have hc1 : c.re < 1 := by linarith
  have hab : a + b = 1 - c := by linear_combination habc
  have hcb : c + b = 1 - a := by linear_combination habc
  have hac : a + c = 1 - b := by linear_combination habc
  rw [Complex.betaIntegral_eq_Gamma_mul_div a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div c b hc hb,
    Complex.betaIntegral_eq_Gamma_mul_div a c ha hc, hab, hcb, hac]
  simp only [div_eq_mul_inv]
  rw [gamma_reflection_inverse hc hc1, gamma_reflection_inverse ha ha1,
    gamma_reflection_inverse hb hb1]
  ring

lemma beta_triangle_sine {a b c : ℂ} (habc : a + b + c = 1) :
    Complex.sin (Real.pi * a) + Complex.sin (Real.pi * c) - Complex.sin (Real.pi * b) =
      4 * Complex.sin (Real.pi * a / 2) * Complex.sin (Real.pi * c / 2) *
        Complex.cos (Real.pi * b / 2) := by
  have hsb : Complex.sin (Real.pi * b) = Complex.sin (Real.pi * a + Real.pi * c) := by
    rw [← Complex.sin_pi_sub (Real.pi * a + Real.pi * c)]
    congr 1
    linear_combination (Real.pi : ℂ) * habc
  have hsc : Complex.sin ((Real.pi * a + Real.pi * c) / 2) = Complex.cos (Real.pi * b / 2) := by
    rw [← Complex.sin_pi_div_two_sub (Real.pi * b / 2)]
    congr 1
    linear_combination (Real.pi / 2 : ℂ) * habc
  rw [hsb, beta_sine_identity, hsc]

lemma gammaQuotient_half_ratio (s : ℂ) :
    gammaQuotient s = Gamma (((1 / 2 - s) + 1) / 2) / Gamma (1 - (1 / 2 - s) / 2) := by
  unfold gammaQuotient
  congr 2 <;> ring

lemma betaKernel_gamma_identity (s z : ℂ) (hd : (s, z) ∈ betaDomain) :
    betaKernel s z = (2 : ℂ) ^ (1 - (s + z)) * Gamma (s + z) *
      Complex.cos (Real.pi * (s + z) / 2) * gammaQuotient s * gammaQuotient z := by
  let a : ℂ := 1 / 2 - s
  let b : ℂ := s + z
  let c : ℂ := 1 / 2 - z
  have ha : 0 < a.re := by dsimp [a]; simp; linarith [hd.1]
  have hb : 0 < b.re := hd.2.2
  have hc : 0 < c.re := by dsimp [c]; simp; linarith [hd.2.1]
  have habc : a + b + c = 1 := by dsimp [a, b, c]; ring
  have hr := congrArg Complex.re habc
  simp only [add_re, one_re] at hr
  have ha1 : a.re < 1 := by linarith
  have hc1 : c.re < 1 := by linarith
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hrt : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow : (2 : ℂ) ^ (1 - b) * (2 : ℂ) ^ (1 - a) * (2 : ℂ) ^ (1 - c) = 4 := by
    rw [← Complex.cpow_add _ _ (by norm_num), ← Complex.cpow_add _ _ (by norm_num)]
    have he : (1 - b) + (1 - a) + (1 - c) = (2 : ℂ) := by linear_combination -habc
    rw [he]
    norm_num
  have hβ := beta_triangle_gamma ha hb hc habc
  rw [beta_triangle_sine habc] at hβ
  change betaIntegral a b + betaIntegral c b - betaIntegral a c = _
  rw [hβ, gammaQuotient_half_ratio s, gammaQuotient_half_ratio z,
    gamma_half_ratio ha ha1, gamma_half_ratio hc hc1]
  change Gamma a * Gamma b * Gamma c / Real.pi *
      (4 * Complex.sin (Real.pi * a / 2) * Complex.sin (Real.pi * c / 2) * Complex.cos (Real.pi * b / 2)) =
    (2 : ℂ) ^ (1 - b) * Gamma b * Complex.cos (Real.pi * b / 2) *
      ((2 : ℂ) ^ (1 - a) / Real.sqrt Real.pi * Gamma a * Complex.sin (Real.pi * a / 2)) *
      ((2 : ℂ) ^ (1 - c) / Real.sqrt Real.pi * Gamma c * Complex.sin (Real.pi * c / 2))
  rw [← hsq]
  field_simp
  rw [hsq]
  linear_combination -(Gamma a * Gamma b * Gamma c * Complex.sin (Real.pi * a / 2) *
    Complex.sin (Real.pi * c / 2) * Complex.cos (Real.pi * b / 2)) * hpow

lemma betaIntegral_real (a b : ℝ) :
    betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in Ioo (0 : ℝ) 1, Real.rpow u (a - 1) * Real.rpow (1 - u) (b - 1) : ℝ) : ℂ) := by
  rw [betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [Complex.ofReal_mul]
  change (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1) =
    ((u ^ (a - 1) : ℝ) : ℂ) * (((1 - u) ^ (b - 1) : ℝ) : ℂ)
  rw [Complex.ofReal_cpow hu.1.le, Complex.ofReal_cpow (sub_pos.mpr hu.2).le]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]

lemma betaIntegral_real_nonneg (a b : ℝ) : 0 ≤ (betaIntegral (a : ℂ) (b : ℂ)).re := by
  rw [betaIntegral_real, Complex.ofReal_re]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

lemma norm_betaIntegral_le_real (s z : ℂ) :
    ‖betaIntegral s z‖ ≤ (betaIntegral (s.re : ℂ) (z.re : ℂ)).re := by
  rw [betaIntegral_real, Complex.ofReal_re]
  unfold betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (z - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
      rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hu.2)]
      simp

lemma betaKernel_vertical_bound (s z : ℂ) (σ : ℝ) (hs : s.re = σ) (hz : z.re = σ) :
    ‖betaKernel s z‖ ≤ ‖2 * betaIntegral (1 / 2 - σ) (2 * σ) +
      betaIntegral (1 / 2 - σ) (1 / 2 - σ)‖ := by
  have h1 := norm_betaIntegral_le_real (1 / 2 - s) (s + z)
  have h2 := norm_betaIntegral_le_real (1 / 2 - z) (s + z)
  have h3 := norm_betaIntegral_le_real (1 / 2 - s) (1 / 2 - z)
  have hre1 : (1 / 2 - s).re = 1 / 2 - σ := by norm_num [hs]
  have hre2 : (1 / 2 - z).re = 1 / 2 - σ := by norm_num [hz]
  have hsum : (s + z).re = 2 * σ := by simp only [add_re, hs, hz]; ring
  rw [hre1, hsum] at h1
  rw [hre2, hsum] at h2
  rw [hre1, hre2] at h3
  have hnorm :
      ‖2 * betaIntegral ((1 / 2 - σ : ℝ) : ℂ) ((2 * σ : ℝ) : ℂ) +
        betaIntegral ((1 / 2 - σ : ℝ) : ℂ) ((1 / 2 - σ : ℝ) : ℂ)‖ =
      2 * (betaIntegral ((1 / 2 - σ : ℝ) : ℂ) ((2 * σ : ℝ) : ℂ)).re +
        (betaIntegral ((1 / 2 - σ : ℝ) : ℂ) ((1 / 2 - σ : ℝ) : ℂ)).re := by
    have hn1 := betaIntegral_real_nonneg (1 / 2 - σ) (2 * σ)
    have hn2 := betaIntegral_real_nonneg (1 / 2 - σ) (1 / 2 - σ)
    simp only [betaIntegral_real, Complex.ofReal_re] at hn1 hn2 ⊢
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have heq : ((1 / 2 - σ : ℝ) : ℂ) = 1 / 2 - σ := by push_cast; rfl
  have heq2 : ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by push_cast; rfl
  rw [heq, heq2] at hnorm
  rw [hnorm]
  unfold betaKernel
  calc
    _ ≤ ‖betaIntegral (1 / 2 - s) (s + z) + betaIntegral (1 / 2 - z) (s + z)‖ +
        ‖betaIntegral (1 / 2 - s) (1 / 2 - z)‖ := norm_sub_le _ _
    _ ≤ (‖betaIntegral (1 / 2 - s) (s + z)‖ + ‖betaIntegral (1 / 2 - z) (s + z)‖) +
        ‖betaIntegral (1 / 2 - s) (1 / 2 - z)‖ := by
          linarith [norm_add_le (betaIntegral (1 / 2 - s) (s + z))
            (betaIntegral (1 / 2 - z) (s + z))]
    _ ≤ _ := by simp only [heq, heq2] at h1 h2 h3; linarith

end ConditionalGoldbach
end
end LiLiuSource59

noncomputable section LiLiuSource60
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma convolution_betaDomain (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9)
    (s w : ℂ) (hs : s.re = σ) (hw : w.re = 2*σ) :
    (s, 1/2-w) ∈ betaDomain := by
  change s.re < 1/2 ∧ (1/2-w).re < 1/2 ∧ 0 < (s+(1/2-w)).re
  norm_num [hs, hw]
  constructor
  · linarith
  constructor <;> linarith

lemma convolution_inner_beta_sum (r : ℝ) (hr : 0 < r) (s w : ℂ) :
    (∫ u in Ioo (0 : ℝ) r, (u : ℂ)^(-1/2-s) * (r-u : ℂ)^(w-1)) =
      (r : ℂ)^(w-1/2-s) * betaIntegral (1/2-s) w := by
  have he : -1/2-(1/2-w) = w-1 := by ring
  have he' : -(s+(1/2-w)) = w-1/2-s := by ring
  have he'' : (1/2 : ℂ)-(1/2-w) = w := by ring
  simpa only [he, he', he''] using beta_sum_integral r hr s (1/2-w)

lemma convolution_inner_beta_difference (r : ℝ) (hr : 0 < r) (s w : ℂ) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * (u+r : ℂ)^(w-1)) =
      (r : ℂ)^(w-1/2-s) * betaIntegral (1/2-s) (1/2+s-w) := by
  have he : -1/2-(1/2-w) = w-1 := by ring
  have he' : -(s+(1/2-w)) = w-1/2-s := by ring
  have he'' : s+(1/2-w) = 1/2+s-w := by ring
  have h := beta_difference_integral r hr s (1/2-w)
  rw [he, he'] at h
  simpa only [he''] using h

end ConditionalGoldbach
end
end LiLiuSource60

noncomputable section LiLiuSource61
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma mellinWeight_eq_phi_integral (φ : ℝ → ℝ) (s : ℂ) :
    mellinWeight φ s = ∫ u in Ioi (0 : ℝ), (u : ℂ)^(s-1/2) * (φ u : ℂ) := by
  unfold mellinWeight mellin
  simp only [smul_eq_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hh : (Real.sqrt u : ℂ) = (u : ℂ)^(1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le]
    congr 1
    norm_num
  rw [companion, ofReal_mul, hh, ← mul_assoc,
    ← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  congr 2
  ring

lemma measurable_betaIntegral {α : Type*} [MeasurableSpace α] (f g : α → ℂ)
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => betaIntegral (f x) (g x)) := by
  simp only [betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h : StronglyMeasurable (Function.uncurry (fun x (u : ℝ) =>
      (u : ℂ)^(f x-1) * (1-(u : ℂ))^(g x-1))) := by
    apply Measurable.stronglyMeasurable
    exact (measurable_complex_cpow _ _ (by fun_prop) ((hf.comp measurable_fst).sub measurable_const)).mul
      (measurable_complex_cpow _ _ (by fun_prop) ((hg.comp measurable_fst).sub measurable_const))
  exact h.integral_prod_right.measurable

namespace MellinConvolution

lemma difference_slice_mellin (φ : ℝ → ℝ) (σ : ℝ)
    (hpair : ∀ (g : ℝ → ℂ), Measurable g →
      IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) →
      Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-line σ t) * g u) ∧
      (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
        verticalMellin σ (fun s => mellinWeight φ s *
          ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u))
    (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ)
    (r : ℝ) (hr : 0 < r) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      (r : ℂ)^(w-1/2-line σ t) * betaIntegral (1/2-line σ t) w) ∧
    (∫ u in Ioo (0 : ℝ) r, (φ u : ℂ) * (r-u : ℂ)^(w-1)) =
      verticalMellin σ (fun s => mellinWeight φ s *
        (r : ℂ)^(w-1/2-s) * betaIntegral (1/2-s) w) := by
  let g : ℝ → ℂ := (Iio r).indicator (fun u : ℝ => (r-u : ℂ)^(w-1))
  have hg : Measurable g :=
    (measurable_complex_cpow _ _ (by fun_prop) measurable_const).indicator measurableSet_Iio
  have he (s : ℂ) : (∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u) =
      (r : ℂ)^(w-1/2-s) * betaIntegral (1/2-s) w := by
    have hfun : (fun u : ℝ => (u : ℂ)^(-1/2-s) * g u) =
        (Iio r).indicator (fun u : ℝ => (u : ℂ)^(-1/2-s) * (r-u : ℂ)^(w-1)) := by
      ext u
      by_cases hu : u < r <;> simp [g, Set.indicator, hu]
    rw [hfun, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    exact convolution_inner_beta_sum r hr s w
  have hd := convolution_betaDomain σ hσ hσupper (σ : ℂ) w (by simp) hw
  have hew : -1/2-(1/2-w) = w-1 := by ring
  have hi : IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) := by
    have h := (beta_sum_integrable r hr (σ : ℂ) (1/2-w) hd).integrable_indicator measurableSet_Ioo
    rw [hew] at h
    apply h.integrableOn.congr_fun _ measurableSet_Ioi
    intro u hu
    change 0 < u at hu
    by_cases hur : u < r <;> simp [g, Set.indicator, hu, hur]
  have h := hpair g hg hi
  have hleft : (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
      ∫ u in Ioo (0 : ℝ) r, (φ u : ℂ) * (r-u : ℂ)^(w-1) := by
    have hfun : (fun u : ℝ => (φ u : ℂ) * g u) =
        (Iio r).indicator (fun u : ℝ => (φ u : ℂ) * (r-u : ℂ)^(w-1)) := by
      ext u
      by_cases hu : u < r <;> simp [g, Set.indicator, hu]
    rw [hfun, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  simpa only [he, hleft, mul_assoc, verticalMellin] using h

lemma sum_slice_mellin (φ : ℝ → ℝ) (σ : ℝ)
    (hpair : ∀ (g : ℝ → ℂ), Measurable g →
      IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) →
      Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-line σ t) * g u) ∧
      (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
        verticalMellin σ (fun s => mellinWeight φ s *
          ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u))
    (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ)
    (r : ℝ) (hr : 0 < r) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      (r : ℂ)^(w-1/2-line σ t) * betaIntegral (1/2-line σ t) (1/2+line σ t-w)) ∧
    (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * (u+r : ℂ)^(w-1)) =
      verticalMellin σ (fun s => mellinWeight φ s *
        (r : ℂ)^(w-1/2-s) * betaIntegral (1/2-s) (1/2+s-w)) := by
  let g : ℝ → ℂ := fun u => (u+r : ℂ)^(w-1)
  have hg : Measurable g := measurable_complex_cpow _ _ (by fun_prop) measurable_const
  have hd := convolution_betaDomain σ hσ hσupper (σ : ℂ) w (by simp) hw
  have hew : -1/2-(1/2-w) = w-1 := by ring
  have hi : IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) := by
    simpa only [g, hew] using beta_difference_integrable r hr (σ : ℂ) (1/2-w) hd
  have h := hpair g hg hi
  simpa only [g, convolution_inner_beta_difference r hr, mul_assoc, verticalMellin] using h

lemma mellin_phi_integrable (φ : ℝ → ℝ) (s : ℂ)
    (hc : MellinConvergent (fun u => (companion φ u : ℂ)) s) :
    IntegrableOn (fun u : ℝ => (u : ℂ)^(s-1/2) * (φ u : ℂ)) (Ioi 0) := by
  apply hc.congr_fun _ measurableSet_Ioi
  intro u hu
  change (u : ℂ)^(s-1) * (companion φ u : ℂ) = _
  have hh : (Real.sqrt u : ℂ) = (u : ℂ)^(1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le]
    congr 1
    norm_num
  rw [companion, ofReal_mul, hh, ← mul_assoc,
    ← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  congr 2
  ring

lemma mellin_beta_outer_integrable (φ : ℝ → ℝ) (σ : ℝ) (w : ℂ)
    (hφm : Measurable φ) (hMm : Measurable (mellinWeight φ))
    (hMv : Integrable (fun t : ℝ => mellinWeight φ (line σ t)))
    (hc : MellinConvergent (fun u => (companion φ u : ℂ)) (w-(σ : ℂ)))
    (B : ℂ → ℂ) (hBm : Measurable (fun t : ℝ => B (line σ t)))
    (C : ℝ) (hB : ∀ t : ℝ, ‖B (line σ t)‖ ≤ C) :
    Integrable (fun p : ℝ × ℝ => mellinWeight φ (line σ p.1) *
      (p.2 : ℂ)^(w-1/2-line σ p.1) * B (line σ p.1) * (φ p.2 : ℂ))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun p : ℝ × ℝ => mellinWeight φ (line σ p.1) *
      (p.2 : ℂ)^(w-1/2-line σ p.1) * B (line σ p.1) * (φ p.2 : ℂ)) := by
    apply Measurable.mul
    · apply Measurable.mul
      · apply Measurable.mul
        · exact hMm.comp (by unfold line; fun_prop)
        · exact measurable_complex_cpow _ _ (by fun_prop) (by unfold line; fun_prop)
      · exact hBm.comp measurable_fst
    · exact Complex.continuous_ofReal.measurable.comp (hφm.comp measurable_snd)
  apply ((hMv.norm.mul_const C).mul_prod
    (mellin_phi_integrable φ (w-(σ : ℂ)) hc).norm).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
  rcases p with ⟨t,r⟩
  have he : (w-1/2-line σ t).re = (w-(σ : ℂ)-1/2).re := by simp [line]; ring
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, he]
  calc
    _ ≤ ‖mellinWeight φ (line σ t)‖ * r^((w-(σ : ℂ)-1/2).re) * C * ‖(φ r : ℂ)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB t) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le _)))
        (norm_nonneg _)
    _ = _ := by dsimp only [line]; ring

lemma mellin_beta_outer_pairing (φ : ℝ → ℝ) (σ : ℝ) (w : ℂ)
    (hφm : Measurable φ) (hMm : Measurable (mellinWeight φ))
    (hMv : Integrable (fun t : ℝ => mellinWeight φ (line σ t)))
    (hc : MellinConvergent (fun u => (companion φ u : ℂ)) (w-(σ : ℂ)))
    (B : ℂ → ℂ) (hBm : Measurable (fun t : ℝ => B (line σ t)))
    (C : ℝ) (hB : ∀ t : ℝ, ‖B (line σ t)‖ ≤ C) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * B (line σ t)) ∧
    (∫ r in Ioi (0 : ℝ),
      verticalMellin σ (fun s => mellinWeight φ s * (r : ℂ)^(w-1/2-s) * B s) * (φ r : ℂ)) =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * B s) := by
  have hi := mellin_beta_outer_integrable φ σ w hφm hMm hMv hc B hBm C hB
  have he (s : ℂ) : (∫ r in Ioi (0 : ℝ), mellinWeight φ s *
      (r : ℂ)^(w-1/2-s) * B s * (φ r : ℂ)) = mellinWeight φ s * mellinWeight φ (w-s) * B s := by
    rw [mellinWeight_eq_phi_integral φ (w-s)]
    have hp : w-s-1/2 = w-1/2-s := by ring
    rw [hp, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with r
    ring
  constructor
  · simpa only [he] using hi.integral_prod_left
  · have hs := integral_integral_swap (f := fun t r : ℝ => mellinWeight φ (line σ t) *
      (r : ℂ)^(w-1/2-line σ t) * B (line σ t) * (φ r : ℂ)) hi
    simp only [he, integral_mul_const] at hs
    unfold verticalMellin
    rw [hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with r
    ring

lemma difference_convolution_slices_mellin (φ : ℝ → ℝ) (σ : ℝ)
    (hpair : ∀ (g : ℝ → ℂ), Measurable g →
      IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) →
      Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-line σ t) * g u) ∧
      (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
        verticalMellin σ (fun s => mellinWeight φ s *
          ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u))
    (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ)
    (hφm : Measurable φ) (hMm : Measurable (mellinWeight φ))
    (hMv : Integrable (fun t : ℝ => mellinWeight φ (line σ t)))
    (hc : MellinConvergent (fun u => (companion φ u : ℂ)) (w-(σ : ℂ))) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) w) ∧
    (∫ r in Ioi (0 : ℝ), (∫ u in Ioo (0 : ℝ) r, (φ u : ℂ) * (r-u : ℂ)^(w-1)) * (φ r : ℂ)) =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) w) := by
  have h := mellin_beta_outer_pairing φ σ w hφm hMm hMv hc (fun s => betaIntegral (1/2-s) w)
    (measurable_betaIntegral _ _ (by unfold line; fun_prop) measurable_const)
    (betaIntegral ((1/2-σ : ℝ) : ℂ) ((2*σ : ℝ) : ℂ)).re (fun t => by
      simpa [line, hw] using norm_betaIntegral_le_real (1/2-line σ t) w)
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [(difference_slice_mellin φ σ hpair hσ hσupper w hw r hr).2]

lemma sum_convolution_slices_mellin (φ : ℝ → ℝ) (σ : ℝ)
    (hpair : ∀ (g : ℝ → ℂ), Measurable g →
      IntegrableOn (fun u : ℝ => (u : ℂ)^(-1/2-(σ : ℂ)) * g u) (Ioi 0) →
      Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-line σ t) * g u) ∧
      (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * g u) =
        verticalMellin σ (fun s => mellinWeight φ s *
          ∫ u in Ioi (0 : ℝ), (u : ℂ)^(-1/2-s) * g u))
    (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ)
    (hφm : Measurable φ) (hMm : Measurable (mellinWeight φ))
    (hMv : Integrable (fun t : ℝ => mellinWeight φ (line σ t)))
    (hc : MellinConvergent (fun u => (companion φ u : ℂ)) (w-(σ : ℂ))) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) (1/2+line σ t-w)) ∧
    (∫ r in Ioi (0 : ℝ), (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * (u+r : ℂ)^(w-1)) * (φ r : ℂ)) =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) (1/2+s-w)) := by
  have h := mellin_beta_outer_pairing φ σ w hφm hMm hMv hc (fun s => betaIntegral (1/2-s) (1/2+s-w))
    (measurable_betaIntegral _ _ (by unfold line; fun_prop) (by unfold line; fun_prop))
    (betaIntegral ((1/2-σ : ℝ) : ℂ) ((1/2-σ : ℝ) : ℂ)).re (fun t => by
      have he : (1/2+line σ t-w).re = 1/2-σ := by simp [line, hw]; ring
      have hb := norm_betaIntegral_le_real (1/2-line σ t) (1/2+line σ t-w)
      rw [he] at hb
      simpa [line] using hb)
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [(sum_slice_mellin φ σ hpair hσ hσupper w hw r hr).2]

end MellinConvolution
end ConditionalGoldbach
end
end LiLiuSource61

noncomputable section LiLiuSource62
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
namespace FiniteModel

lemma difference_convolution_slices_mellin (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) w) ∧
    (∫ r in Ioi (0 : ℝ), (∫ u in Ioo (0 : ℝ) r, (φ u : ℂ) * (r-u : ℂ)^(w-1)) * (φ r : ℂ)) =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) w) :=
  MellinConvolution.difference_convolution_slices_mellin φ σ
    (mellin_phi_kernel_pairing φ hφ σ hσ) hσ hσupper w hw
    hφ.continuous.measurable (mellinWeight_differentiable hφ).continuous.measurable
    (mellinWeight_verticalIntegrable hφ σ hσ) (mellinWeight_convergent hφ _)

lemma sum_convolution_slices_mellin (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) (1/2+line σ t-w)) ∧
    (∫ r in Ioi (0 : ℝ), (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * (u+r : ℂ)^(w-1)) * (φ r : ℂ)) =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) (1/2+s-w)) :=
  MellinConvolution.sum_convolution_slices_mellin φ σ
    (mellin_phi_kernel_pairing φ hφ σ hσ) hσ hσupper w hw
    hφ.continuous.measurable (mellinWeight_differentiable hφ).continuous.measurable
    (mellinWeight_verticalIntegrable hφ σ hσ) (mellinWeight_convergent hφ _)

end FiniteModel
end ConditionalGoldbach
end
end LiLiuSource62

noncomputable section LiLiuSource63
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff Convolution
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach.FiniteModel

theorem lemma_7_2_convolutions (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    (∀ y : ℝ,
      IntegrableOn (fun u : ℝ => φ u * φ (u + y)) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => φ u * φ (y - u)) (Ioi 0) ∧
      sumConvolution φ y = ∫ u in (0 : ℝ)..y, φ u * φ (y - u)) ∧
    sumConvolution φ 1 = modelMass φ ∧ IntegrableOn φ (Ioi 0) := by
  have hlo := hφ.lower_pos
  have hcompact (g : ℝ → ℝ) : HasCompactSupport (fun u => φ u * g u) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro u hu
    apply hφ.mem_support_interval
    exact (mul_ne_zero_iff.mp hu).1
  have hsum (y : ℝ) :
      sumConvolution φ y = ∫ u in (0 : ℝ)..y, φ u * φ (y - u) := by
    have hs : Function.support (fun u => φ u * φ (y - u)) ⊆ Ioc 0 y := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := mul_ne_zero_iff.mp hu
      have hs1 := hφ.mem_support_interval hu1
      have hs2 := hφ.mem_support_interval hu2
      constructor <;> linarith [hs1.1, hs2.1]
    unfold sumConvolution
    rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp only [mem_Ioi, not_lt] at hu
    rw [hφ.eq_zero_of_nonpos hu, zero_mul]
  refine ⟨?_, ?_, hφ.continuous.integrable_of_hasCompactSupport
    hφ.hasCompactSupport |>.integrableOn⟩
  · intro y
    refine ⟨?_, ?_, hsum y⟩
    · apply Integrable.integrableOn
      exact (hφ.continuous.mul (hφ.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport (hcompact _)
    · apply Integrable.integrableOn
      exact (hφ.continuous.mul (hφ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (hcompact _)
  · rw [hsum]
    rfl

lemma differenceConvolution_support (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    Function.support (differenceConvolution φ) ⊆ Icc (hφ.lower-hφ.upper) (hφ.upper-hφ.lower) := by
  intro y hy
  by_contra h
  apply hy
  unfold differenceConvolution
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hn
  obtain ⟨hu, huy⟩ := mul_ne_zero_iff.mp hn
  have h₁ := hφ.mem_support_interval hu
  have h₂ := hφ.mem_support_interval huy
  apply h
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

lemma sumConvolution_support (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    Function.support (sumConvolution φ) ⊆ Icc (2*hφ.lower) (2*hφ.upper) := by
  intro y hy
  by_contra h
  apply hy
  unfold sumConvolution
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hn
  obtain ⟨hu, huy⟩ := mul_ne_zero_iff.mp hn
  have h₁ := hφ.mem_support_interval hu
  have h₂ := hφ.mem_support_interval huy
  apply h
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

lemma differenceConvolution_eq_real_integral (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (y : ℝ) :
    differenceConvolution φ y = ∫ u : ℝ, φ u * φ (u + y) := by
  unfold differenceConvolution
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [hφ.eq_zero_of_nonpos (by simpa only [mem_Ioi, not_lt] using hu), zero_mul]

lemma sumConvolution_eq_convolution (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    sumConvolution φ = φ ⋆ φ := by
  funext y
  unfold sumConvolution convolution
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [hφ.eq_zero_of_nonpos (by simpa only [mem_Ioi, not_lt] using hu), zero_mul]

lemma differenceConvolution_eq_convolution (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (y : ℝ) :
    differenceConvolution φ y = (φ ⋆ (fun u => φ (-u))) (-y) := by
  rw [differenceConvolution_eq_real_integral φ hφ]
  unfold convolution
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 2
  ring

lemma sumConvolution_contDiff (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    ContDiff ℝ 6 (sumConvolution φ) := by
  rw [sumConvolution_eq_convolution φ hφ]
  exact hφ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hφ.continuous.locallyIntegrable hφ.smooth

lemma differenceConvolution_contDiff (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    ContDiff ℝ 6 (differenceConvolution φ) := by
  have heq : differenceConvolution φ = fun y => (φ ⋆ (fun u => φ (-u))) (-y) :=
    funext (differenceConvolution_eq_convolution φ hφ)
  rw [heq]
  have hc : HasCompactSupport (fun u : ℝ => φ (-u)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -hφ.upper) (b := -hφ.lower))
    intro u hu
    have hs := hφ.mem_support_interval hu
    constructor <;> linarith [hs.1, hs.2]
  exact (hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hφ.continuous.locallyIntegrable (hφ.smooth.comp contDiff_neg)).comp contDiff_neg

lemma differenceConvolution_even (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (y : ℝ) :
    differenceConvolution φ (-y) = differenceConvolution φ y := by
  rw [differenceConvolution_eq_real_integral φ hφ, differenceConvolution_eq_real_integral φ hφ]
  rw [← integral_add_right_eq_self (fun u : ℝ => φ u * φ (u + -y)) y]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [add_neg_cancel_right]
  ring

lemma differenceConvolution_integral (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    (∫ y in Ioi (0 : ℝ), differenceConvolution φ y) =
      (∫ u in Ioi (0 : ℝ), φ u) ^ 2 / 2 := by
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport
  have hφint : (∫ u in Ioi (0 : ℝ), φ u) = ∫ u : ℝ, φ u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    exact hφ.eq_zero_of_nonpos (by simpa only [mem_Ioi, not_lt] using hu)
  have hCabs : (fun y : ℝ => differenceConvolution φ |y|) = differenceConvolution φ := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy), differenceConvolution_even φ hφ]
  have htotal : (∫ y : ℝ, differenceConvolution φ y) = (∫ u : ℝ, φ u) ^ 2 := by
    simp_rw [differenceConvolution_eq_convolution φ hφ]
    rw [integral_neg_eq_self, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi hi.comp_neg,
      integral_neg_eq_self]
    simp [pow_two]
  have habs := integral_comp_abs (f := differenceConvolution φ)
  rw [hCabs, htotal] at habs
  rw [hφint]
  linarith

lemma sumConvolution_integral (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    (∫ y in Ioi (0 : ℝ), sumConvolution φ y) = (∫ u in Ioi (0 : ℝ), φ u) ^ 2 := by
  have hi := (lemma_7_2_convolutions φ hφ).2.2
  simp_rw [fun y => ((lemma_7_2_convolutions φ hφ).1 y).2.2]
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, pow_two] using
    integral_posConvolution hi hi (ContinuousLinearMap.lsmul ℝ ℝ)

lemma signedConvolution_contDiff (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    ContDiff ℝ 6 (signedConvolution φ) := by
  unfold signedConvolution
  exact (contDiff_const.mul (differenceConvolution_contDiff φ hφ)).sub (sumConvolution_contDiff φ hφ)

lemma signedConvolution_support (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    Function.support (signedConvolution φ) ⊆ Icc (hφ.lower-hφ.upper) (2*hφ.upper) := by
  have hlo := hφ.lower_pos
  have hlu := hφ.lower_le_upper
  intro y hy
  by_cases hc : differenceConvolution φ y = 0
  · have hj : sumConvolution φ y ≠ 0 := by
      intro hj
      apply hy
      simp [signedConvolution, hc, hj]
    have hs := sumConvolution_support φ hφ hj
    constructor <;> linarith [hs.1, hs.2]
  · have hs := differenceConvolution_support φ hφ hc
    constructor <;> linarith [hs.1, hs.2]

lemma signedConvolution_integral_zero (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    (∫ y in Ioi (0 : ℝ), signedConvolution φ y) = 0 := by
  have hC : Integrable (differenceConvolution φ) :=
    (differenceConvolution_contDiff φ hφ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (differenceConvolution_support φ hφ))
  have hJ : Integrable (sumConvolution φ) :=
    (sumConvolution_contDiff φ hφ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (sumConvolution_support φ hφ))
  unfold signedConvolution
  rw [integral_sub ((hC.const_mul 2).integrableOn) hJ.integrableOn, integral_const_mul,
    differenceConvolution_integral φ hφ, sumConvolution_integral φ hφ]
  ring

lemma signedConvolution_mellin_one (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    mellin (fun y => (signedConvolution φ y : ℂ)) 1 = 0 := by
  unfold mellin
  simp only [sub_self, cpow_zero, one_smul]
  have h := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := signedConvolution φ)
  rw [signedConvolution_integral_zero φ hφ] at h
  simpa using h

lemma signedConvolution_mellin_regular (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fun y => (signedConvolution φ y : ℂ)) s ∧
    DifferentiableAt ℂ (mellin (fun y => (signedConvolution φ y : ℂ))) s := by
  have hc : Continuous (fun y => (signedConvolution φ y : ℂ)) :=
    Complex.continuous_ofReal.comp (signedConvolution_contDiff φ hφ).continuous
  have htop : (fun y => (signedConvolution φ y : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2*hφ.upper)] with y hy
    have hz : signedConvolution φ y = 0 := by
      by_contra hn
      exact (not_lt_of_ge (signedConvolution_support φ hφ hn).2) hy
    simp [hz]
  have hbot : (fun y => (signedConvolution φ y : ℂ)) =O[𝓝[>] (0 : ℝ)]
      (fun y : ℝ => y ^ (-(0 : ℝ))) := by
    simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hloc := (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ioi (0 : ℝ))
  exact ⟨mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs,
    mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs⟩

end ConditionalGoldbach.FiniteModel
end
end LiLiuSource63

noncomputable section LiLiuSource64
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff Convolution
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
namespace FiniteModel

lemma weight_complex_integrable (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    Integrable (fun u => (φ u : ℂ)) :=
  Complex.ofRealCLM.integrable_comp (hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport)

lemma difference_convolution_integral_pairing (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (h : ℝ → ℂ) (hi : Integrable h) :
    (∫ y : ℝ, h y * (differenceConvolution φ y : ℂ)) =
      ∫ r : ℝ, (∫ u : ℝ, (φ u : ℂ) * h (r-u)) * (φ r : ℂ) := by
  obtain ⟨B,hB⟩ := hφ.norm_bounded
  have hF : Integrable (fun p : ℝ × ℝ => h p.1 * (φ p.2 : ℂ) * (φ (p.2+p.1) : ℂ))
      (volume.prod volume) :=
    (hi.mul_prod (weight_complex_integrable φ hφ)).mul_bdd
      (by apply Continuous.aestronglyMeasurable; exact Complex.continuous_ofReal.comp (hφ.continuous.comp (by fun_prop)))
      (Eventually.of_forall (fun p => hB (p.2+p.1)))
  have hG : Integrable (fun p : ℝ × ℝ => h (p.1-p.2) * (φ p.2 : ℂ) * (φ p.1 : ℂ))
      (volume.prod volume) := by
    convert (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable hF using 1
    ext p
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel]
  have hsF := integral_integral_swap (f := fun y u : ℝ => h y * (φ u : ℂ) * (φ (u+y) : ℂ)) hF
  have hsG := integral_integral_swap (f := fun r u : ℝ => h (r-u) * (φ u : ℂ) * (φ r : ℂ)) hG
  calc
    _ = ∫ y : ℝ, ∫ u : ℝ, h y * (φ u : ℂ) * (φ (u+y) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [differenceConvolution_eq_real_integral φ hφ]
      rw [← integral_complex_ofReal]
      simp only [ofReal_mul, mul_assoc, integral_const_mul]
    _ = ∫ u : ℝ, ∫ y : ℝ, h y * (φ u : ℂ) * (φ (u+y) : ℂ) := hsF
    _ = ∫ u : ℝ, ∫ r : ℝ, h (r-u) * (φ u : ℂ) * (φ r : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with u
      have ht := integral_add_right_eq_self (μ := volume) (fun r : ℝ => h (r-u) * (φ u : ℂ) * (φ r : ℂ)) u
      simpa only [add_sub_cancel_right, add_comm, add_sub_cancel_left] using ht
    _ = ∫ r : ℝ, ∫ u : ℝ, h (r-u) * (φ u : ℂ) * (φ r : ℂ) := hsG.symm
    _ = _ := by
      simp only [integral_mul_const]
      congr 1
      ext r
      congr 1
      apply integral_congr_ae
      filter_upwards [] with u
      ring

lemma sum_convolution_integral_pairing (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (h : ℝ → ℂ) (hi : Integrable h) :
    (∫ y : ℝ, h y * (sumConvolution φ y : ℂ)) =
      ∫ r : ℝ, (∫ u : ℝ, (φ u : ℂ) * h (u+r)) * (φ r : ℂ) := by
  obtain ⟨B,hB⟩ := hφ.norm_bounded
  have hF : Integrable (fun p : ℝ × ℝ => h p.1 * (φ p.2 : ℂ) * (φ (p.1-p.2) : ℂ))
      (volume.prod volume) :=
    (hi.mul_prod (weight_complex_integrable φ hφ)).mul_bdd
      (by apply Continuous.aestronglyMeasurable; exact Complex.continuous_ofReal.comp (hφ.continuous.comp (by fun_prop)))
      (Eventually.of_forall (fun p => hB (p.1-p.2)))
  have hG : Integrable (fun p : ℝ × ℝ => h (p.1+p.2) * (φ p.2 : ℂ) * (φ p.1 : ℂ))
      (volume.prod volume) := by
    convert (measurePreserving_add_prod volume volume).integrable_comp_of_integrable hF using 1
    ext p
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel_right]
  have hsF := integral_integral_swap (f := fun y u : ℝ => h y * (φ u : ℂ) * (φ (y-u) : ℂ)) hF
  have hsG := integral_integral_swap (f := fun r u : ℝ => h (r+u) * (φ u : ℂ) * (φ r : ℂ)) hG
  calc
    _ = ∫ y : ℝ, ∫ u : ℝ, h y * (φ u : ℂ) * (φ (y-u) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [sumConvolution_eq_convolution φ hφ]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_complex_ofReal]
      simp only [ofReal_mul, mul_assoc, integral_const_mul]
    _ = ∫ u : ℝ, ∫ y : ℝ, h y * (φ u : ℂ) * (φ (y-u) : ℂ) := hsF
    _ = ∫ u : ℝ, ∫ r : ℝ, h (r+u) * (φ u : ℂ) * (φ r : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with u
      have ht := integral_sub_right_eq_self (μ := volume) (fun r : ℝ => h (r+u) * (φ u : ℂ) * (φ r : ℂ)) u
      simpa only [sub_add_cancel] using ht
    _ = ∫ r : ℝ, ∫ u : ℝ, h (r+u) * (φ u : ℂ) * (φ r : ℂ) := hsG.symm
    _ = _ := by
      simp only [integral_mul_const]
      congr 1
      ext r
      congr 1
      apply integral_congr_ae
      filter_upwards [] with u
      rw [add_comm r u, mul_comm (h (u+r)) (φ u : ℂ)]

def truncatedPositiveMellinKernel (w : ℂ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 2).indicator (fun y : ℝ => (y : ℂ)^(w-1))

lemma truncatedPositiveMellinKernel_integrable (w : ℂ) (hw : 0 < w.re) :
    Integrable (truncatedPositiveMellinKernel w) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  exact (intervalIntegral.integrableOn_Ioo_cpow_iff (by norm_num : (0 : ℝ) < 2)).2
    (by simp only [sub_re, one_re]; linarith)

lemma mellin_eq_truncated_kernel (f : ℝ → ℝ) (A B : ℝ) (hB : B < 2)
    (hf : Function.support f ⊆ Icc A B) (w : ℂ) :
    mellin (fun y => (f y : ℂ)) w =
      ∫ y : ℝ, truncatedPositiveMellinKernel w y * (f y : ℂ) := by
  unfold mellin
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hz : f y = 0
  · simp [hz, smul_eq_mul]
  · have hs := hf hz
    have hy2 : y < 2 := hs.2.trans_lt hB
    by_cases hy : 0 < y <;> simp [truncatedPositiveMellinKernel, Set.indicator, hy, hy2, smul_eq_mul]

lemma differenceConvolution_mellin_physical (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (w : ℂ) (hw : 0 < w.re) :
    mellin (fun y => (differenceConvolution φ y : ℂ)) w =
      ∫ r in Ioi (0 : ℝ), (∫ u in Ioo (0 : ℝ) r, (φ u : ℂ) * (r-u : ℂ)^(w-1)) * (φ r : ℂ) := by
  rw [mellin_eq_truncated_kernel _ _ _ (by linarith [hφ.lower_pos,hφ.upper_lt_one] : hφ.upper-hφ.lower < 2)
    (differenceConvolution_support φ hφ),
    difference_convolution_integral_pairing φ hφ _ (truncatedPositiveMellinKernel_integrable w hw)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun r hr => by
    rw [hφ.eq_zero_of_nonpos (by simpa only [mem_Ioi, not_lt] using hr), ofReal_zero, mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  by_cases hzr : φ r = 0
  · simp [hzr]
  · congr 1
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hzu : φ u = 0
    · simp [hzu, Set.indicator]
    · have hrs := hφ.mem_support_unit hzr
      have hus := hφ.mem_support_unit hzu
      have hu : 0 < u := by linarith [hus.1]
      have hru : r-u < 2 := by linarith [hrs.2, hus.1]
      by_cases hur : u < r
      · have hpos : 0 < r-u := sub_pos.mpr hur
        simp [truncatedPositiveMellinKernel, Set.indicator, hu, hur, hpos, hru, ofReal_sub]
      · have hnon : ¬0 < r-u := by linarith
        simp [truncatedPositiveMellinKernel, Set.indicator, hu, hur, hnon]

lemma sumConvolution_mellin_physical (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (w : ℂ) (hw : 0 < w.re) :
    mellin (fun y => (sumConvolution φ y : ℂ)) w =
      ∫ r in Ioi (0 : ℝ), (∫ u in Ioi (0 : ℝ), (φ u : ℂ) * (u+r : ℂ)^(w-1)) * (φ r : ℂ) := by
  rw [mellin_eq_truncated_kernel _ _ _ (by linarith [hφ.upper_lt_one] : 2*hφ.upper < 2)
    (sumConvolution_support φ hφ),
    sum_convolution_integral_pairing φ hφ _ (truncatedPositiveMellinKernel_integrable w hw)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun r hr => by
    rw [hφ.eq_zero_of_nonpos (by simpa only [mem_Ioi, not_lt] using hr), ofReal_zero, mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  by_cases hzr : φ r = 0
  · simp [hzr]
  · congr 1
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hzu : φ u = 0
    · simp [hzu, Set.indicator]
    · have hrs := hφ.mem_support_unit hzr
      have hus := hφ.mem_support_unit hzu
      have hu : 0 < u := by linarith [hus.1]
      have hsum : 0 < u+r ∧ u+r < 2 := by constructor <;> linarith [hrs.1, hrs.2, hus.1, hus.2]
      simp [truncatedPositiveMellinKernel, Set.indicator, hu, hsum.1, hsum.2, ofReal_add]

lemma differenceConvolution_mellin_beta (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) w) ∧
    mellin (fun y => (differenceConvolution φ y : ℂ)) w =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) w) := by
  rw [differenceConvolution_mellin_physical φ hφ w (by linarith)]
  exact difference_convolution_slices_mellin φ hφ σ hσ hσupper w hw

lemma sumConvolution_mellin_beta (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaIntegral (1/2-line σ t) (1/2+line σ t-w)) ∧
    mellin (fun y => (sumConvolution φ y : ℂ)) w =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) (1/2+s-w)) := by
  rw [sumConvolution_mellin_physical φ hφ w (by linarith)]
  exact sum_convolution_slices_mellin φ hφ σ hσ hσupper w hw

end FiniteModel
end ConditionalGoldbach
end
end LiLiuSource64

noncomputable section LiLiuSource65
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
namespace FiniteModel

lemma line_sub_line_reflection (σ : ℝ) (w : ℂ) (hw : w.re = 2*σ) (t : ℝ) :
    w-line σ t = line σ (w.im-t) := by
  apply Complex.ext <;> simp [line, hw]; ring

lemma verticalMellin_reflection (f : ℂ → ℂ) (σ : ℝ) (w : ℂ) (hw : w.re = 2*σ) :
    verticalMellin σ (fun s => f (w-s)) = verticalMellin σ f := by
  unfold verticalMellin
  simp_rw [line_sub_line_reflection σ w hw]
  rw [integral_sub_left_eq_self (fun t : ℝ => f (line σ t)) volume w.im]

lemma mellin_signedConvolution_eq (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (w : ℂ) (hw : 0 < w.re) :
    mellin (fun y => (signedConvolution φ y : ℂ)) w =
      2 * mellin (fun y => (differenceConvolution φ y : ℂ)) w -
        mellin (fun y => (sumConvolution φ y : ℂ)) w := by
  have hC := (compact_mellin_regular (differenceConvolution φ)
    (differenceConvolution_contDiff φ hφ).continuous _ _ (differenceConvolution_support φ hφ) w hw).1
  have hJ := (compact_mellin_regular (sumConvolution φ)
    (sumConvolution_contDiff φ hφ).continuous _ _ (sumConvolution_support φ hφ) w hw).1
  simp only [MellinConvergent, smul_eq_mul] at hC hJ
  unfold mellin
  simp only [smul_eq_mul, signedConvolution, ofReal_sub, ofReal_mul, ofReal_ofNat, mul_sub]
  simp_rw [show ∀ a b : ℂ, a * (2*b) = 2*(a*b) by intros; ring]
  rw [integral_sub (hC.const_mul 2) hJ, integral_const_mul]

lemma signedConvolution_mellin_beta (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) (w : ℂ) (hw : w.re = 2*σ) :
    Integrable (fun t : ℝ => mellinWeight φ (line σ t) *
      mellinWeight φ (w-line σ t) * betaKernel (line σ t) (w-line σ t)) ∧
    mellin (fun y => (signedConvolution φ y : ℂ)) w =
      verticalMellin σ (fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaKernel s (w-s)) := by
  obtain ⟨hCi,hC⟩ := differenceConvolution_mellin_beta φ hφ σ hσ hσupper w hw
  obtain ⟨hJi,hJ⟩ := sumConvolution_mellin_beta φ hφ σ hσ hσupper w hw
  let C₁ : ℂ → ℂ := fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) w
  let C₂ : ℂ → ℂ := fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-(w-s)) w
  let J : ℂ → ℂ := fun s => mellinWeight φ s * mellinWeight φ (w-s) * betaIntegral (1/2-s) (1/2+s-w)
  change Integrable (fun t : ℝ => C₁ (line σ t)) at hCi
  change Integrable (fun t : ℝ => J (line σ t)) at hJi
  have hflip (s : ℂ) : C₂ s = C₁ (w-s) := by
    dsimp [C₁,C₂]
    rw [sub_sub_cancel]
    ring
  have hC₂i : Integrable (fun t : ℝ => C₂ (line σ t)) := by
    apply (hCi.comp_sub_left w.im).congr
    filter_upwards [] with t
    change C₁ (line σ (w.im-t)) = C₂ (line σ t)
    rw [hflip, line_sub_line_reflection σ w hw]
  have hC₂ : verticalMellin σ C₂ = mellin (fun y => (differenceConvolution φ y : ℂ)) w := by
    have hefun : C₂ = fun s => C₁ (w-s) := funext hflip
    rw [hefun, verticalMellin_reflection C₁ σ w hw]
    exact hC.symm
  have hk (s : ℂ) : mellinWeight φ s * mellinWeight φ (w-s) * betaKernel s (w-s) =
      C₁ s + C₂ s - J s := by
    dsimp [betaKernel, C₁,C₂,J]
    rw [add_sub_cancel]
    have he : (1/2 : ℂ)-(w-s) = 1/2+s-w := by ring
    rw [he]
    ring
  constructor
  · simp_rw [hk]
    exact (hCi.add hC₂i).sub hJi
  · rw [mellin_signedConvolution_eq φ hφ w (by linarith)]
    simp_rw [hk]
    unfold verticalMellin
    dsimp only
    rw [integral_sub (f := fun t : ℝ => C₁ (line σ t) + C₂ (line σ t))
      (g := fun t : ℝ => J (line σ t)) (hCi.add hC₂i) hJi,
      integral_add (f := fun t : ℝ => C₁ (line σ t)) (g := fun t : ℝ => C₂ (line σ t)) hCi hC₂i]
    have he : (2*(Real.pi : ℂ))⁻¹ *
        ((∫ t : ℝ, C₁ (line σ t)) + (∫ t : ℝ, C₂ (line σ t)) - (∫ t : ℝ, J (line σ t))) =
        verticalMellin σ C₁ + verticalMellin σ C₂ - verticalMellin σ J := by
      unfold verticalMellin
      ring
    rw [he, ← hC, hC₂, ← hJ]
    ring

end FiniteModel
end ConditionalGoldbach
end
end LiLiuSource65

noncomputable section LiLiuSource66
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def densityEulerTerm (N p : ℕ) (w : ℂ) : ℂ :=
  if p.Prime ∧ 2 < p ∧ ¬p ∣ N then (p : ℂ)^(-w) / ((p : ℂ)-2) else 0

lemma densityEulerTerm_bound (N p : ℕ) (δ : ℝ) (w : ℂ) (hw : δ ≤ w.re) :
    ‖densityEulerTerm N p w‖ ≤ 3 * ‖LSeries.term 1 (1 + (δ : ℂ)) p‖ := by
  unfold densityEulerTerm
  split_ifs with hp
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hp2 : (2 : ℝ) < p := by exact_mod_cast hp.2.1
    have hpden : (p : ℂ) - 2 ≠ 0 := by
      intro he
      have he' := congrArg Complex.re he
      simp at he'
      linarith
    have heq : (p : ℂ)^(-w) / ((p : ℂ)-2) =
        ((p : ℂ) / ((p : ℂ)-2)) * LSeries.term 1 (1+w) p := by
      rw [LSeries.term_of_ne_zero (show p ≠ 0 by omega)]
      simp only [Pi.one_apply, Complex.cpow_add _ _ hp0, Complex.cpow_one,
        Complex.cpow_neg, div_eq_mul_inv]
      field_simp
    rw [heq, norm_mul]
    have hr : ‖(p : ℂ) / ((p : ℂ)-2)‖ ≤ 3 := by
      rw [norm_div, Complex.norm_natCast]
      have he : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
        rw [show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [he, div_le_iff₀ (by linarith)]
      have : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      linarith
    exact mul_le_mul hr (LSeries.norm_term_le_of_re_le_re 1 (by simpa using hw) p)
      (norm_nonneg _) (by norm_num)
  · simp

lemma densityEulerTerm_continuous (N p : ℕ) : Continuous (densityEulerTerm N p) := by
  unfold densityEulerTerm
  split_ifs with hp
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    exact (continuous_neg.const_cpow (Or.inl hp0)).div_const _
  · fun_prop

lemma densityEulerTerm_differentiable (N p : ℕ) : Differentiable ℂ (densityEulerTerm N p) := by
  unfold densityEulerTerm
  split_ifs with hp
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    intro w
    exact ((differentiableAt_id.neg.const_cpow (Or.inl hp0))).div_const _
  · fun_prop

lemma densityEuler_compact_majorant (N : ℕ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ {w | 0 < w.re}) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ p w, w ∈ K → ‖densityEulerTerm N p w‖ ≤ b p := by
  by_cases hne : K.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    refine ⟨fun p => 3 * ‖LSeries.term 1 (1 + (w₀.re : ℂ)) p‖,
      ?_, fun p w hw => densityEulerTerm_bound N p w₀.re w (hmin hw)⟩
    apply Summable.mul_left
    exact (LSeriesSummable_one_iff.mpr (by simpa using hKU hw₀)).norm
  · refine ⟨0, summable_zero, ?_⟩
    intro p w hw
    exact (hne ⟨w, hw⟩).elim

lemma densityEulerProduct_eq_tprod (N : ℕ) (w : ℂ) :
    densityEulerProduct N w = ∏' p : ℕ, (1 + densityEulerTerm N p w) := by
  apply tprod_congr
  intro p
  unfold densityEulerTerm
  split_ifs <;> simp

lemma densityEulerTerm_summable_norm (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun p => ‖densityEulerTerm N p w‖) := by
  have hb : Summable (fun p => 3 * ‖LSeries.term 1 (1 + (w.re : ℂ)) p‖) :=
    ((LSeriesSummable_one_iff.mpr (by simpa using hw)).norm).mul_left 3
  exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => densityEulerTerm_bound N p w.re w le_rfl)

lemma densityEulerProduct_hasProdUniformlyOn (N : ℕ) (K : Set ℂ)
    (hK : IsCompact K) (hKU : K ⊆ {w | 0 < w.re}) :
    HasProdUniformlyOn (fun p w => 1 + densityEulerTerm N p w) (densityEulerProduct N) K := by
  obtain ⟨b, hb, hbound⟩ := densityEuler_compact_majorant N K hK hKU
  have hu := hb.hasProdUniformlyOn_nat_one_add hK
    (Filter.Eventually.of_forall hbound)
    (fun p => (densityEulerTerm_continuous N p).continuousOn)
  simpa only [← densityEulerProduct_eq_tprod] using hu

lemma densityEulerProduct_differentiableOn (N : ℕ) :
    DifferentiableOn ℂ (densityEulerProduct N) {w | 0 < w.re} := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hu : TendstoLocallyUniformlyOn
      (fun k w => ∏ p ∈ Finset.range k, (1 + densityEulerTerm N p w))
      (densityEulerProduct N) atTop {w | 0 < w.re} := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2
    intro K hKU hK
    exact (densityEulerProduct_hasProdUniformlyOn N K hK hKU).tendstoUniformlyOn_finsetRange
  apply hu.differentiableOn _ ho
  filter_upwards with k
  apply Differentiable.differentiableOn
  apply Differentiable.fun_finsetProd
  intro p hp
  exact (differentiable_const (1 : ℂ)).add (densityEulerTerm_differentiable N p)

end ConditionalGoldbach
end
end LiLiuSource66

noncomputable section LiLiuSource68
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorElementary {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  exact mul_pos (by norm_num) (MathlibNt.SieveTheory.SingularSeries.liuSingularSeries_pos N)

theorem EvenEventually.and {P Q : ℕ → Prop} (hP : EvenEventually P)
    (hQ : EvenEventually Q) : EvenEventually (fun N => P N ∧ Q N) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨max p q, fun N hN he =>
    ⟨hp N (le_trans (le_max_left _ _) hN) he,
      hq N (le_trans (le_max_right _ _) hN) he⟩⟩

theorem evenEventually_large : EvenEventually (fun N => Real.exp 10 < (N : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp 10)
  exact ⟨n, fun N hN _ => lt_of_lt_of_le hn (by exact_mod_cast hN)⟩

theorem large_parameters {N : ℕ} (hlarge : Real.exp 10 < (N : ℝ)) :
    4 ≤ N ∧ 0 < Real.log (N : ℝ) ∧ alpha N < beta := by
  have hten : (10 : ℝ) < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 10) hlarge
    simpa using h
  have hexp : (11 : ℝ) ≤ Real.exp 10 := by simpa only [show (10 : ℝ) + 1 = 11 by norm_num] using Real.add_one_le_exp (10 : ℝ)
  have hN4 : 4 ≤ N := by exact_mod_cast (show (4 : ℝ) ≤ N by linarith)
  refine ⟨hN4, by linarith, ?_⟩
  dsimp [alpha, beta]
  exact (div_lt_div_iff₀ (by linarith : (0 : ℝ) < Real.log N) (by norm_num : (0 : ℝ) < 8)).2 (by linarith)

end ConditionalGoldbach
end
end LiLiuSource68

noncomputable section LiLiuSource69
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries hiding singularSeries

lemma totient_ratio_prod (N : ℕ) (hN : 0 < N) :
    (N : ℝ) / N.totient = ∏ p ∈ N.primeFactors, (p : ℝ) / (p - 1) := by
  have hφ : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
  have hp : ∀ p ∈ N.primeFactors, (p : ℝ) - 1 ≠ 0 := by
    intro p hp
    have hge : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors N)
  push_cast at he
  have he' : (N.totient : ℝ) * (∏ p ∈ N.primeFactors, (p : ℝ)) =
      N * ∏ p ∈ N.primeFactors, ((p : ℝ)-1) := by
    convert he using 2
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt), Nat.cast_one]
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff hφ (Finset.prod_ne_zero_iff.mpr hp)).2
  linear_combination -he'

lemma oddPrimeFactors_eq_erase_two (N : ℕ) :
    N.primeFactors.filter (fun p => 2 < p) = N.primeFactors.erase 2 := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hp, hgt⟩
    exact ⟨ne_of_gt hgt, hp⟩
  · rintro ⟨hne, hp⟩
    exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hne.symm⟩

lemma totient_ratio_odd_prod (N : ℕ) (hN : Even N) (hpos : 0 < N) :
    (N : ℝ) / N.totient =
      2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (p : ℝ)/(p-1) := by
  have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hN.two_dvd, hpos.ne'⟩
  rw [totient_ratio_prod N hpos, oddPrimeFactors_eq_erase_two,
    ← Finset.mul_prod_erase _ _ h2]
  norm_num

lemma liuUniversalProduct_le_primeFactors (N : ℕ) :
    liuUniversalProduct ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      (1 + liuBaseDeviation p) := by
  apply le_of_tendsto multipliable_one_add_liuBaseDeviation.hasProd
  filter_upwards [eventually_ge_atTop (N.primeFactors.filter (fun p => 2 < p))] with s hs
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
    (fun p hp => (one_add_liuBaseDeviation_pos p).le)
    (fun p hp hnot => one_add_liuBaseDeviation_le_one p)

lemma singularSeries_upper_totient (N : ℕ) (hN : Even N) (hpos : 0 < N) :
    singularSeries N ≤ (N : ℝ)/N.totient := by
  have hbound := mul_le_mul_of_nonneg_left (liuUniversalProduct_le_primeFactors N)
    (liuCorrection_pos N).le
  have he : liuCorrection N *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 + liuBaseDeviation p)) =
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (p : ℝ)/(p-1) := by
    unfold liuCorrection
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [one_add_liuBaseDeviation_eq_baseFactor hprime hp2, liuCorrectionFactor,
      ← liuLocalFactor_of_dvd hp2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
    simp [liuLocalFactor, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1]
  rw [he] at hbound
  rw [totient_ratio_odd_prod N hN hpos]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end ConditionalGoldbach
end
end LiLiuSource69

noncomputable section LiLiuSource70
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries hiding singularSeries
open scoped Classical

lemma continuedDensity_differentiableOn (N : ℕ) :
    DifferentiableOn ℂ (continuedDensity N) {w | 0 < w.re ∧ w ≠ 1} := by
  intro w hw
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableAt ℂ (densityEulerProduct N) w :=
    (densityEulerProduct_differentiableOn N).differentiableAt (ho.mem_nhds hw.1)
  exact (((differentiableAt_riemannZeta hw.2).const_mul (singularSeries N : ℂ)).mul hD).differentiableWithinAt

end ConditionalGoldbach
end
end LiLiuSource70

noncomputable section LiLiuSource72
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma totient_ratio_le_divisorCount (n : ℕ) (hn : 0 < n) :
    (n : ℝ)/n.totient ≤ n.divisors.card := by
  rw [totient_ratio_prod n hn, Nat.card_divisors hn.ne', Nat.cast_prod]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by positivity) (by linarith)
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hf : 0 < n.factorization p := hprime.factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hleft : (p : ℝ)/(p-1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact hleft.trans (by exact_mod_cast (show 2 ≤ n.factorization p+1 by omega))

lemma singularSeries_mul_le_divisorCount (N : ℕ) (hN : Even N) (hpos : 0 < N)
    (k : ℕ) (hk : 0 < k) :
    singularSeries (k*N) ≤ ((N : ℝ)/N.totient) * k.divisors.card := by
  have hφk : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have hφN : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hφ : (k.totient : ℝ) * N.totient ≤ (k*N).totient := by
    exact_mod_cast Nat.totient_super_multiplicative k N
  calc
    _ ≤ ((k*N : ℕ) : ℝ)/(k*N).totient :=
      singularSeries_upper_totient (k*N) (hN.mul_left k) (Nat.mul_pos hk hpos)
    _ ≤ ((k*N : ℕ) : ℝ)/(k.totient*N.totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hφk hφN) hφ
    _ = ((N : ℝ)/N.totient) * ((k : ℝ)/k.totient) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (totient_ratio_le_divisorCount k hk) (by positivity)

lemma LSeriesSummable_divisorCount {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun n : ℕ => (n.divisors.card : ℂ)) w := by
  have h := (LSeriesSummable_one_iff.mpr hw).convolution (LSeriesSummable_one_iff.mpr hw)
  have he : LSeries.convolution (1 : ℕ → ℂ) 1 = fun n : ℕ => (n.divisors.card : ℂ) := by
    funext n
    rw [LSeries.convolution_def]
    simp only [Pi.one_apply, one_mul]
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℂ))]
    simp
  rwa [he] at h

lemma densitySeries_summable_norm (N : ℕ) (hN : Even N) (hpos : 0 < N)
    {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ => if 0 < k then ‖(singularSeries (k*N) : ℂ)/(k : ℂ)^w‖ else 0) := by
  have hmajor := (LSeriesSummable_divisorCount hw).norm.mul_left ((N : ℝ)/N.totient)
  apply hmajor.of_nonneg_of_le
  · intro k
    split_ifs <;> positivity
  · intro k
    by_cases hk : 0 < k
    · rw [ite_eq_left hk, LSeries.norm_term_eq, ite_eq_right hk.ne']
      simp only [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (singularSeries_pos (k*N)), Complex.norm_natCast_cpow_of_pos hk]
      have hb := singularSeries_mul_le_divisorCount N hN hpos k hk
      calc
        _ ≤ (((N : ℝ)/N.totient) * k.divisors.card)/(k : ℝ)^w.re :=
          div_le_div_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = _ := by ring
    · have hk0 : k = 0 := by omega
      subst k
      simp [LSeries.term]

end ConditionalGoldbach
end
end LiLiuSource72

noncomputable section LiLiuSource73
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma density_sampling_coeff_summable (N : ℕ) (hN : Even N) (hNpos : 0 < N)
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun k : ℕ => ‖(singularSeries ((k + 1) * N) : ℂ)‖ *
      Real.rpow (k + 1 : ℕ) (-σ)) := by
  have hs := (summable_nat_add_iff 1).2 (densitySeries_summable_norm N hN hNpos (w := (σ : ℂ)) hσ)
  apply hs.congr
  intro k
  simp only [Nat.succ_pos, ite_true, norm_div, Complex.norm_natCast_cpow_of_pos (by omega : 0 < k + 1), ofReal_re]
  rw [Real.rpow_eq_pow, Real.rpow_neg (by positivity)]
  rfl

lemma densitySeries_shifted (N : ℕ) (hN : Even N) (hNpos : 0 < N) (s : ℂ) (hs : 1 < s.re) :
    densitySeries N s = ∑' k : ℕ, (singularSeries ((k + 1) * N) : ℂ) / (k + 1 : ℕ) ^ s := by
  have hsum : Summable (fun k : ℕ => if 0 < k then (singularSeries (k * N) : ℂ) / (k : ℂ) ^ s else 0) := by
    apply Summable.of_norm
    simpa only [apply_ite norm, norm_zero] using densitySeries_summable_norm N hN hNpos hs
  unfold densitySeries
  rw [hsum.tsum_eq_zero_add]
  simp

lemma density_mellin_integrand_series (N : ℕ) (hN : Even N) (hNpos : 0 < N)
    (f : ℝ → ℝ) (s : ℂ) (hs : 1 < s.re) :
    (∑' k : ℕ, (singularSeries ((k + 1) * N) : ℂ) * mellin (fun y => (f y : ℂ)) s *
      (k + 1 : ℕ) ^ (-s)) = densitySeries N s * mellin (fun y => (f y : ℂ)) s := by
  rw [densitySeries_shifted N hN hNpos s hs, ← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [cpow_neg]
  ring

end ConditionalGoldbach
end
end LiLiuSource73

noncomputable section LiLiuSource74
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries hiding singularSeries

def densityMultiplier (N k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors.filter (fun p => 2 < p ∧ ¬p ∣ N), liuCorrectionFactor p

lemma densityMultiplier_one (N : ℕ) : densityMultiplier N 1 = 1 := by
  simp [densityMultiplier]

lemma oddPrimeFactors_mul_disjoint (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    (k*N).primeFactors.filter (fun p => 2 < p) =
      N.primeFactors.filter (fun p => 2 < p) ∪
        k.primeFactors.filter (fun p => 2 < p ∧ ¬p ∣ N) := by
  have hN0 := hN.ne'
  have hk0 := hk.ne'
  have hkN0 := (Nat.mul_pos hk hN).ne'
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · rw [hp.dvd_mul]
    tauto
  · simp [hp]

lemma oddPrimeFactors_mul_disjointness (N k : ℕ) :
    Disjoint (N.primeFactors.filter (fun p => 2 < p))
      (k.primeFactors.filter (fun p => 2 < p ∧ ¬p ∣ N)) := by
  apply Finset.disjoint_left.mpr
  intro p hpN hpk
  exact (Finset.mem_filter.mp hpk).2.2
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpN).1)

lemma singularSeries_mul_factorization (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    singularSeries (k*N) = singularSeries N * densityMultiplier N k := by
  unfold singularSeries liuSingularSeries liuCorrection densityMultiplier
  rw [oddPrimeFactors_mul_disjoint N k hN hk,
    Finset.prod_union (oddPrimeFactors_mul_disjointness N k)]
  ring

lemma densityMultiplier_mul {k l : ℕ} (N : ℕ) (hkl : Nat.Coprime k l)
    (hk : 0 < k) (hl : 0 < l) :
    densityMultiplier N (k*l) = densityMultiplier N k * densityMultiplier N l := by
  unfold densityMultiplier
  rw [Nat.primeFactors_mul hk.ne' hl.ne', Finset.filter_union]
  apply Finset.prod_union
  exact hkl.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma densityMultiplier_prime_pow (N p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    densityMultiplier N (p^e) = if 2 < p ∧ ¬p ∣ N then liuCorrectionFactor p else 1 := by
  unfold densityMultiplier
  rw [Nat.primeFactors_prime_pow he.ne' hp]
  rw [Finset.filter_singleton]
  by_cases hh : 2 < p ∧ ¬p ∣ N <;> simp [hh]

def densityMultiplicativeTerm (N : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else (densityMultiplier N k : ℂ) / (k : ℂ)^w

lemma densityMultiplicativeTerm_zero (N : ℕ) (w : ℂ) : densityMultiplicativeTerm N w 0 = 0 := by
  simp [densityMultiplicativeTerm]

lemma densityMultiplicativeTerm_one (N : ℕ) (w : ℂ) : densityMultiplicativeTerm N w 1 = 1 := by
  simp [densityMultiplicativeTerm, densityMultiplier_one]

lemma densityMultiplicativeTerm_mul {k l : ℕ} (N : ℕ) (w : ℂ) (hkl : Nat.Coprime k l) :
    densityMultiplicativeTerm N w (k*l) =
      densityMultiplicativeTerm N w k * densityMultiplicativeTerm N w l := by
  by_cases hk : k = 0
  · simp [hk, densityMultiplicativeTerm_zero]
  by_cases hl : l = 0
  · simp [hl, densityMultiplicativeTerm_zero]
  simp only [densityMultiplicativeTerm, hk, hl, Nat.mul_eq_zero, or_self, ite_false,
    densityMultiplier_mul N hkl (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl),
    Complex.ofReal_mul, Nat.cast_mul]
  rw [show ((k : ℂ)*(l : ℂ))^w = (k : ℂ)^w*(l : ℂ)^w by
    exact_mod_cast Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg l) w]
  ring

lemma densitySeries_term_factorization (N : ℕ) (hN : 0 < N) (w : ℂ) (k : ℕ) :
    (if 0 < k then (singularSeries (k*N) : ℂ)/(k : ℂ)^w else 0) =
      (singularSeries N : ℂ) * densityMultiplicativeTerm N w k := by
  by_cases hk : k = 0
  · simp [hk, densityMultiplicativeTerm_zero]
  · rw [ite_eq_left (Nat.pos_of_ne_zero hk), singularSeries_mul_factorization N k hN (Nat.pos_of_ne_zero hk)]
    simp [densityMultiplicativeTerm, hk, mul_div_assoc]

lemma densityMultiplicativeTerm_summable_norm (N : ℕ) (hN : Even N) (hpos : 0 < N)
    {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k => ‖densityMultiplicativeTerm N w k‖) := by
  have hn : ‖(singularSeries N : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (Complex.ofReal_ne_zero.mpr (singularSeries_pos N).ne')
  have hf := (densitySeries_summable_norm N hN hpos hw).mul_right (‖(singularSeries N : ℂ)‖⁻¹)
  apply hf.congr
  intro k
  have he := congrArg norm (densitySeries_term_factorization N hpos w k)
  simp only [norm_mul] at he
  by_cases hk : 0 < k
  · rw [ite_eq_left hk] at he ⊢
    rw [he]
    field_simp
  · have hk0 : k = 0 := by omega
    subst k
    simp [densityMultiplicativeTerm_zero]

lemma densitySeries_eq_multiplier_tsum (N : ℕ) (hN : 0 < N) (w : ℂ) :
    densitySeries N w = (singularSeries N : ℂ) * ∑' k, densityMultiplicativeTerm N w k := by
  unfold densitySeries
  simp_rw [densitySeries_term_factorization N hN w]
  exact tsum_mul_left

end ConditionalGoldbach
end
end LiLiuSource74

noncomputable section LiLiuSource75
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries hiding singularSeries
open scoped Classical

lemma density_prime_power_term (N p e : ℕ) (hp : p.Prime) (w : ℂ) (hw : w ≠ 0) :
    densityMultiplicativeTerm N w (p^(e+1)) =
      ((if 2 < p ∧ ¬p ∣ N then liuCorrectionFactor p else 1 : ℝ) : ℂ) *
        ((p : ℂ)^(-w))^(e+1) := by
  have hp0 : p^(e+1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [densityMultiplicativeTerm, ite_eq_right hp0,
    densityMultiplier_prime_pow N p (e+1) hp (by omega), div_eq_mul_inv, ← Complex.cpow_neg]
  congr 1
  exact (riemannZetaSummandHom hw).map_pow p (e+1)

lemma density_prime_power_sum (N p : ℕ) (hp : p.Prime) {w : ℂ} (hw : 1 < w.re) :
    (∑' e : ℕ, densityMultiplicativeTerm N w (p^e)) =
      (1-(p : ℂ)^(-w))⁻¹ * (1+densityEulerTerm N p w) := by
  let q := (p : ℂ)^(-w)
  let c : ℂ := ((if 2 < p ∧ ¬p ∣ N then liuCorrectionFactor p else 1 : ℝ) : ℂ)
  have hw0 : w ≠ 0 := by intro he; norm_num [he] at hw
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hshift : HasSum (fun e : ℕ => densityMultiplicativeTerm N w (p^(e+1)))
      (c*q*(1-q)⁻¹) := by
    convert (hasSum_geometric_of_norm_lt_one hq).mul_left (c*q) using 1
    ext e
    rw [density_prime_power_term N p e hp w hw0, pow_succ]
    dsimp [c, q]
    ring
  have hf : Summable (fun e : ℕ => densityMultiplicativeTerm N w (p^e)) :=
    (summable_nat_add_iff 1).mp hshift.summable
  rw [hf.tsum_eq_zero_add, pow_zero, densityMultiplicativeTerm_one, hshift.tsum_eq]
  have hqn : 1-q ≠ 0 := by
    intro he
    have : q = 1 := by linear_combination -he
    simp [this] at hq
  by_cases hactive : 2 < p ∧ ¬p ∣ N
  · have hp2 : (2 : ℝ) < p := by exact_mod_cast hactive.1
    have hden : (p : ℂ)-2 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp at hr
      linarith
    change 1+c*q*(1-q)⁻¹ = (1-q)⁻¹*(1+densityEulerTerm N p w)
    simp only [densityEulerTerm, hp, hactive.1, hactive.2, not_false_eq_true, and_self, ite_true,
      c, liuCorrectionFactor, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    change 1+((p : ℂ)-1)/((p : ℂ)-2)*q*(1-q)⁻¹ = (1-q)⁻¹*(1+q/((p : ℂ)-2))
    field_simp
    ring
  · have he : densityEulerTerm N p w = 0 := by simp [densityEulerTerm, hp, hactive]
    rw [he]
    change 1+c*q*(1-q)⁻¹ = (1-q)⁻¹*(1+0)
    simp only [c, ite_eq_right hactive, Complex.ofReal_one, one_mul, add_zero]
    field_simp
    ring

lemma densityMultiplier_eulerProduct (N : ℕ) (hN : Even N) (hpos : 0 < N)
    {w : ℂ} (hw : 1 < w.re) :
    (∑' k, densityMultiplicativeTerm N w k) = riemannZeta w * densityEulerProduct N w := by
  have hf := EulerProduct.eulerProduct_hasProd_mulIndicator
    (densityMultiplicativeTerm_one N w) (fun {k l} hkl => densityMultiplicativeTerm_mul N w hkl)
    (densityMultiplicativeTerm_summable_norm N hN hpos hw) (densityMultiplicativeTerm_zero N w)
  have hz : HasProd (fun p : ℕ => if p.Prime then (1-(p : ℂ)^(-w))⁻¹ else 1) (riemannZeta w) := by
    convert
      ((hasProd_subtype_iff_mulIndicator
        (f := fun p : ℕ => (1-(p : ℂ)^(-w))⁻¹) (s := {p : ℕ | p.Prime})).mp
          (riemannZeta_eulerProduct_hasProd hw)) using 1
    ext p
    by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp]
  have he : HasProd (fun p => 1+densityEulerTerm N p w) (densityEulerProduct N w) := by
    rw [densityEulerProduct_eq_tprod]
    exact (multipliable_one_add_of_summable (densityEulerTerm_summable_norm N (by linarith))).hasProd
  apply hf.unique
  convert hz.mul he using 1
  ext p
  by_cases hp : p.Prime
  · simp only [Set.mulIndicator, Set.mem_ofPred_eq, hp, ite_true,
      density_prime_power_sum N p hp hw]
  · simp [Set.mulIndicator, hp, densityEulerTerm]

lemma densitySeries_eq_continuedDensity (N : ℕ) (hN : Even N) (hpos : 0 < N)
    {w : ℂ} (hw : 1 < w.re) : densitySeries N w = continuedDensity N w := by
  rw [densitySeries_eq_multiplier_tsum N hpos w,
    densityMultiplier_eulerProduct N hN hpos hw]
  unfold continuedDensity
  ring

end ConditionalGoldbach
end
end LiLiuSource75

noncomputable section LiLiuSource76
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

def regularizedModelMellin (N : ℕ) (φ : ℝ → ℝ) (w : ℂ) : ℂ :=
  (singularSeries N : ℂ) * riemannZeta₁ w * densityEulerProduct N w *
    dslope (mellin (fun y => (signedConvolution φ y : ℂ))) 1 w

end ConditionalGoldbach
end
end LiLiuSource76

noncomputable section LiLiuSource77
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma uniform_vertical_decay_of_far_bound (f : ℂ → ℂ) (a b : ℝ)
    (hd : ∀ w : ℂ, w.re ∈ Icc a b → DifferentiableAt ℂ f w)
    (D : ℝ) (hD : 0 ≤ D)
    (hfar : ∀ x ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖f (line x t)‖ ≤ D * (1 + |t|)⁻¹ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖f (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2 := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => f (line p.1 p.2)) K := by
    intro p hp
    exact ((hd _ (by simpa [line] using hp.1)).continuousAt.comp
      (show ContinuousAt (fun p : ℝ × ℝ => line p.1 p.2) p by unfold line; fun_prop)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨4 * (|B| + 1) + D, by positivity, fun x hx t => ?_⟩
  by_cases ht : 1 ≤ |t|
  · exact (hfar x hx t ht).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (sq_nonneg _))
  · have ht' : |t| ≤ 1 := (lt_of_not_ge ht).le
    have hb : ‖f (line x t)‖ ≤ |B| + 1 :=
      (hB (x, t) ⟨hx, (abs_le.mp ht')⟩).trans (by linarith [le_abs_self B])
    have hi : (1 / 2 : ℝ) ≤ (1 + |t|)⁻¹ := by
      simpa only [one_div] using
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + |t|)
          (by linarith : 1 + |t| ≤ 2))
    have hi2 : (1 / 4 : ℝ) ≤ (1 + |t|)⁻¹ ^ 2 := by nlinarith
    have hnon : 0 ≤ |B| + 1 := by positivity
    nlinarith [mul_nonneg hD (sq_nonneg (1 + |t|)⁻¹), mul_le_mul_of_nonneg_left hi2 hnon]

lemma regularized_mellin_product_decay (regularized density transform : ℂ → ℂ)
    (a b : ℝ)
    (hd : ∀ w : ℂ, w.re ∈ Icc a b → DifferentiableAt ℂ regularized w)
    (heq : ∀ w : ℂ, w ≠ 1 → regularized w = density w * transform w)
    (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hgrowth : ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
      ‖density w‖ ≤ D * (1 + |w.im|))
    (hdecay : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖transform (line x t)‖ ≤ B * (1 + |t|)⁻¹ ^ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖regularized (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2 := by
  apply uniform_vertical_decay_of_far_bound regularized a b hd (D * B) (mul_nonneg hD hB)
  intro x hx t ht
  have hre : (line x t).re ∈ Icc a b := by simpa [line] using hx
  have him : (line x t).im = t := by simp [line]
  have hne : line x t ≠ 1 := by
    intro h
    rw [show t = 0 from him.symm.trans (congrArg Complex.im h)] at ht
    norm_num at ht
  rw [heq _ hne, norm_mul]
  have hprod := mul_le_mul (hgrowth _ hre (by simpa only [him] using ht))
    (hdecay x hx t) (norm_nonneg _) (by positivity)
  rw [him] at hprod
  apply hprod.trans
  have hi : 0 ≤ (1 + |t|)⁻¹ := by positivity
  have hi1 : (1 + |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  have he : (D * (1 + |t|)) * (B * (1 + |t|)⁻¹ ^ 6) =
      (D * B) * (1 + |t|)⁻¹ ^ 5 := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hi hi1 (by norm_num)) (mul_nonneg hD hB)

lemma verticalMellin_shift_of_ae_eq (regularized original : ℂ → ℂ) (a b C : ℝ)
    (hab : a ≤ b)
    (hd : ∀ w : ℂ, w.re ∈ Icc a b → DifferentiableAt ℂ regularized w)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖regularized (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2)
    (hae : (fun t : ℝ => regularized (line a t)) =ᵐ[volume] fun t => original (line a t)) :
    Integrable (fun t : ℝ => original (line a t)) ∧
      verticalMellin a original = verticalMellin b regularized := by
  have hint (x : ℝ) (hx : x ∈ Icc a b) :
      Integrable (fun t : ℝ => regularized (line x t)) := by
    apply integrable_of_uniform_vertical_decay _ x C
    · apply continuous_iff_continuousAt.mpr
      intro t
      exact (hd _ (by simpa [line] using hx)).continuousAt.comp (by unfold line; fun_prop)
    · exact hbound x hx
  refine ⟨(hint a ⟨le_rfl, hab⟩).congr hae, ?_⟩
  calc
    verticalMellin a original = verticalMellin a regularized := by
      unfold verticalMellin
      rw [integral_congr_ae hae.symm]
    _ = verticalMellin b regularized :=
      verticalMellin_eq_of_uniform_decay regularized a b C hab hd
        (hint a ⟨le_rfl, hab⟩) (hint b ⟨hab, le_rfl⟩) hbound

end ConditionalGoldbach
end
end LiLiuSource77

noncomputable section LiLiuSource78
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex Asymptotics
namespace ConditionalGoldbach
open scoped Classical

def zetaFractionKernel (t : ℝ) : ℂ := if 1 < t then ((Int.fract t : ℝ) : ℂ) else 0

def zetaFractionIntegral (s : ℂ) : ℂ := mellin zetaFractionKernel (-s)

lemma zetaFractionKernel_measurable : Measurable zetaFractionKernel := by
  exact (Complex.continuous_ofReal.measurable.comp measurable_fract).ite
    (measurableSet_Ioi) measurable_const

lemma zetaFractionKernel_norm (t : ℝ) : ‖zetaFractionKernel t‖ ≤ 1 := by
  unfold zetaFractionKernel
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)] using
      (Int.fract_lt_one t).le
  · simp

lemma zetaFractionKernel_local : LocallyIntegrableOn zetaFractionKernel (Ioi 0) := by
  exact ((locallyIntegrable_const (c := (1 : ℂ))).mono
    zetaFractionKernel_measurable.aestronglyMeasurable
    (ae_of_all _ (fun t => by simpa using zetaFractionKernel_norm t))).locallyIntegrableOn _

lemma zetaFractionKernel_top : zetaFractionKernel =O[atTop] (fun t : ℝ => t^(-(0 : ℝ))) := by
  apply IsBigO.of_bound 1
  filter_upwards [] with t
  simpa using zetaFractionKernel_norm t

lemma zetaFractionKernel_bottom (b : ℝ) :
    zetaFractionKernel =O[𝓝[>] 0] (fun t : ℝ => t^(-b)) := by
  apply (isBigO_zero _ _).congr' _ (Filter.EventuallyEq.refl _ _)
  filter_upwards [(gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht
  simp [zetaFractionKernel, not_lt.mpr ht.le]

lemma zetaFractionIntegral_regular {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent zetaFractionKernel (-s) ∧ DifferentiableAt ℂ zetaFractionIntegral s := by
  have hbot : -s.re-1 < (-s).re := by simp
  have htop : (-s).re < 0 := by simpa using hs
  refine ⟨mellinConvergent_of_isBigO_rpow zetaFractionKernel_local zetaFractionKernel_top htop
    (zetaFractionKernel_bottom (-s.re-1)) hbot, ?_⟩
  exact DifferentiableAt.comp (g := mellin zetaFractionKernel) (f := fun z : ℂ => -z) s
    (mellin_differentiableAt_of_isBigO_rpow zetaFractionKernel_local zetaFractionKernel_top htop
      (zetaFractionKernel_bottom (-s.re-1)) hbot) (by fun_prop)

lemma zetaFractionIntegral_eq (s : ℂ) : zetaFractionIntegral s =
    ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ)^(-(s+1)) := by
  unfold zetaFractionIntegral mellin
  simp only [smul_eq_mul]
  have he : (fun t : ℝ => (t : ℂ)^(-s-1) * zetaFractionKernel t) =
      (Ioi (1 : ℝ)).indicator (fun t => ((Int.fract t : ℝ) : ℂ) * (t : ℂ)^(-(s+1))) := by
    funext t
    have he : -(s+1) = -s-1 := by ring
    by_cases ht : 1 < t <;> simp [zetaFractionKernel, Set.indicator, ht, he, mul_comm]
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

lemma zetaFractionIntegral_norm {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFractionIntegral s‖ ≤ 1/s.re := by
  rw [zetaFractionIntegral_eq]
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (1 : ℝ), t^(-s.re-1) := by
      apply integral_mono_ae
      · have hi : IntegrableOn (fun t : ℝ => (t : ℂ)^(-s-1)*zetaFractionKernel t) (Ioi (1 : ℝ)) :=
          (zetaFractionIntegral_regular hs).1.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
        apply hi.norm.congr
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        change 1 < t at ht
        simp only [zetaFractionKernel]
        rw [ite_eq_left ht]
        congr 1
        rw [show -(s+1) = -s-1 by ring, mul_comm]
      · exact integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0 : ℝ) < 1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        change 1 < t at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
          Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < t by linarith)]
        simp only [neg_re, add_re, one_re]
        calc
          _ ≤ 1 * t^(-(s.re+1)) := mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (Real.rpow_nonneg (by linarith) _)
          _ = _ := by rw [one_mul]; congr 1; ring
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0 : ℝ) < 1)]
      simp

lemma zetaFractionIntegral_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ)^(-(s+1))) (Ioi 1) := by
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ)^(-s-1)*zetaFractionKernel t) (Ioi (1 : ℝ)) :=
    (zetaFractionIntegral_regular hs).1.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  apply hi.congr_fun _ measurableSet_Ioi
  intro t ht
  change 1 < t at ht
  simp only [zetaFractionKernel]
  rw [ite_eq_left ht, show -(s+1) = -s-1 by ring, mul_comm]

lemma riemannZeta_fraction_formula_initial {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s/(s-1) - s*zetaFractionIntegral s := by
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (1 : ℂ)) = n := by simp
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    simp [hsum]
  have he := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at he
  simp only [Pi.one_apply, hsum] at he
  have hp : IntegrableOn (fun t : ℝ => (t : ℂ)^(-s)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)
  have hf := zetaFractionIntegral_integrable (s := s) (by linarith)
  have hsplit : (∫ t in Ioi (1 : ℝ), (Nat.floor t : ℂ) * (t : ℂ)^(-(s+1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ)^(-s)) - zetaFractionIntegral s := by
    rw [zetaFractionIntegral_eq, ← integral_sub hp hf]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    change 1 < t at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hfloor : (Nat.floor t : ℝ) + Int.fract t = t := by
      rw [natCast_floor_eq_intCast_floor (by linarith)]
      exact Int.floor_add_fract t
    have hc := congrArg Complex.ofReal hfloor
    push_cast at hc
    have hpow : (t : ℂ) * (t : ℂ)^(-(s+1)) = (t : ℂ)^(-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    rw [← hpow]
    linear_combination (t : ℂ)^(-(s+1))*hc
  rw [hsplit, integral_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1)
    (by norm_num : (0 : ℝ) < 1)] at he
  simp only [Complex.ofReal_one, Complex.one_cpow] at he
  rw [show -s+1 = -(s-1) by ring, div_neg, neg_div, neg_neg] at he
  rw [he]
  ring

lemma riemannZeta_fraction_formula {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s/(s-1) - s*zetaFractionIntegral s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ riemannZeta₁ U := fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hP : DifferentiableOn ℂ zetaFractionIntegral U :=
    fun z hz => (zetaFractionIntegral_regular hz).2.differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => z-z*(z-1)*zetaFractionIntegral z) U := by
    intro z hz
    have hPa := hP.analyticAt (ho.mem_nhds hz)
    exact analyticAt_id.sub ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hPa)
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (2 : ℂ)) (by norm_num [U]) (by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      have hz1 : z ≠ 1 := by intro he; norm_num [he] at hz
      have hf := riemannZeta_fraction_formula_initial hz
      rw [riemannZeta_eq_inv_sub_mul hz1] at hf
      have hn : z-1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp at hf
      linear_combination hf)
  have hf := heq hs
  rw [riemannZeta_eq_inv_sub_mul hs1, hf]
  field_simp

lemma riemannZeta_vertical_growth {lo M : ℝ} (hlo : 0 < lo) {s : ℂ}
    (hRe : lo ≤ s.re) (hhi : s.re ≤ M) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (M+1)*(1+1/lo)*(1+|s.im|) := by
  have hs : 0 < s.re := lt_of_lt_of_le hlo hRe
  have hs1 : s ≠ 1 := by
    intro he
    norm_num [he] at ht
  have hn : 1 ≤ ‖s-1‖ := by
    have h := Complex.abs_im_le_norm (s-1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    exact ht.trans h
  have hnorm : ‖s‖ ≤ M+|s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs] at h
    linarith
  have hp : ‖zetaFractionIntegral s‖ ≤ 1/lo :=
    (zetaFractionIntegral_norm hs).trans (one_div_le_one_div_of_le hlo hRe)
  rw [riemannZeta_fraction_formula hs hs1]
  calc
    ‖s/(s-1)-s*zetaFractionIntegral s‖ ≤
        ‖s/(s-1)‖ + ‖s*zetaFractionIntegral s‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + ‖s‖*(1/lo) := by
      rw [norm_div, norm_mul]
      exact add_le_add (div_le_self (norm_nonneg _) hn)
        (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    _ = ‖s‖*(1+1/lo) := by ring
    _ ≤ (M+|s.im|)*(1+1/lo) :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ ≤ (M+1)*(1+1/lo)*(1+|s.im|) := by
      have hM : 0 ≤ M := (le_of_lt hs).trans hhi
      have habs := abs_nonneg s.im
      nlinarith [mul_nonneg hM habs, one_div_pos.mpr hlo]

lemma densityEulerProduct_uniform_bound {lo : ℝ} (hlo : 0 < lo) (N : ℕ)
    {w : ℂ} (hw : lo ≤ w.re) :
    ‖densityEulerProduct N w‖ ≤
      Real.exp (∑' p : ℕ, 3*‖LSeries.term 1 (1+(lo : ℂ)) p‖) := by
  let b : ℕ → ℝ := fun p => 3*‖LSeries.term 1 (1+(lo : ℂ)) p‖
  have hb : Summable b := ((LSeriesSummable_one_iff.mpr (by simpa using hlo)).norm).mul_left 3
  have hm := multipliable_one_add_of_summable
    (densityEulerTerm_summable_norm N (lt_of_lt_of_le hlo hw))
  rw [densityEulerProduct_eq_tprod]
  apply le_of_tendsto hm.hasProd.norm
  filter_upwards [] with S
  calc
    (∏ p ∈ S, ‖1+densityEulerTerm N p w‖) ≤ ∏ p ∈ S, (1+b p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      calc
        ‖1+densityEulerTerm N p w‖ ≤ 1+‖densityEulerTerm N p w‖ := by
          simpa using norm_add_le (1 : ℂ) (densityEulerTerm N p w)
        _ ≤ 1+b p := add_le_add_right (densityEulerTerm_bound N p lo w hw) 1
    _ ≤ Real.exp (∑ p ∈ S, b p) := Real.prod_one_add_le_exp_sum _ (by intro p; dsimp [b]; positivity)
    _ ≤ Real.exp (∑' p, b p) := Real.exp_le_exp.mpr
      (hb.sum_le_tsum S (by intro p hp; dsimp [b]; positivity))

lemma continuedDensity_vertical_growth (N : ℕ) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo < hi) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, w.re ∈ Icc lo hi → 1 ≤ |w.im| →
      ‖continuedDensity N w‖ ≤ D*(1+|w.im|) := by
  let A : ℝ := (hi+1)*(1+1/lo)
  let E : ℝ := Real.exp (∑' p : ℕ, 3*‖LSeries.term 1 (1+(lo : ℂ)) p‖)
  have hA : 0 ≤ A := by dsimp [A]; have : 0 < hi := hlo.trans hhi; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hS : 0 ≤ singularSeries N := (singularSeries_pos N).le
  refine ⟨singularSeries N*A*E, by positivity, ?_⟩
  intro w hw ht
  have hζ := riemannZeta_vertical_growth hlo hw.1 hw.2 ht
  have hP := densityEulerProduct_uniform_bound hlo N hw.1
  change ‖(singularSeries N : ℂ)*riemannZeta w*densityEulerProduct N w‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
  calc
    singularSeries N*‖riemannZeta w‖*‖densityEulerProduct N w‖ ≤
        singularSeries N*(A*(1+|w.im|))*E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hζ hS) hP (norm_nonneg _) (by positivity)
    _ = singularSeries N*A*E*(1+|w.im|) := by ring

end ConditionalGoldbach
end
end LiLiuSource78

noncomputable section LiLiuSource79
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma exists_mellin_comparison_line (N : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ b D : ℝ, a ≤ b ∧ 1 < b ∧ 0 ≤ D ∧
      ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
        ‖continuedDensity N w‖ ≤ D * (1 + |w.im|) := by
  obtain ⟨D, hD, hgrowth⟩ :=
    continuedDensity_vertical_growth N ha (show a < a + 2 by linarith)
  exact ⟨a + 2, D, by linarith, by linarith, hD, hgrowth⟩

end ConditionalGoldbach
end
end LiLiuSource79

noncomputable section LiLiuSource81
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma continuedDensity_line_continuous (N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    Continuous (fun t : ℝ => continuedDensity N (line a t)) := by
  have ho : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter (show IsOpen {z : ℂ | z ≠ 1} from isOpen_ne)
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : line a t ∈ {w : ℂ | 0 < w.re ∧ w ≠ 1} := by
    constructor
    · simpa [line] using ha
    · intro he
      have hh := congrArg Complex.re he
      exact ha1 (by simpa [line] using hh)
  exact ((continuedDensity_differentiableOn N).differentiableAt (ho.mem_nhds hm)).continuousAt.comp
    (by unfold line; fun_prop)

lemma continuedDensity_line_growth (N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖continuedDensity N (line a t)‖ ≤ C * (1 + |t|) := by
  obtain ⟨D,hD,hfar⟩ := continuedDensity_vertical_growth N ha (show a < a+1 by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuedDensity_line_continuous N a ha ha1).continuousOn
  refine ⟨|B|+D+1, by positivity, fun t => ?_⟩
  by_cases ht : 1 ≤ |t|
  · have hh := hfar (line a t) (by simp [line]) (by simpa [line] using ht)
    simp only [line, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
      mul_zero, add_zero, zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (by positivity))
  · have hb := hB t (abs_le.mp (lt_of_not_ge ht).le)
    have h0 : 0 ≤ |B|+D+1 := by positivity
    have h1 : 1 ≤ 1+|t| := by linarith [abs_nonneg t]
    have hh := mul_le_mul_of_nonneg_left h1 h0
    linarith [le_abs_self B]

end ConditionalGoldbach
end
end LiLiuSource81

noncomputable section LiLiuSource82
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach.FiniteModel

lemma mellinWeight_first_moment_integrable (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun t : ℝ => (1+|t|) * ‖mellinWeight φ (line σ t)‖) := by
  obtain ⟨C,hC,hdec⟩ := mellinWeight_uniform_decay φ hφ σ σ hσ (le_refl σ)
  have hi : Integrable (fun t : ℝ => (1+|t|)⁻¹ ^ 2) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    convert h using 1
    ext t
    rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  have hcont : Continuous (fun t : ℝ => mellinWeight φ (line σ t)) :=
    (mellinWeight_differentiable hφ).continuous.comp (by unfold line; fun_prop)
  apply (hi.const_mul C).mono' ((show Continuous (fun t : ℝ => 1+|t|) by fun_prop).mul hcont.norm).aestronglyMeasurable
  filter_upwards [] with t
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have hp : 0 < 1+|t| := by positivity
  have ht := hdec σ ⟨le_rfl,le_rfl⟩ t
  have hm := mul_le_mul_of_nonneg_left ht hp.le
  have hinv : 0 ≤ (1+|t|)⁻¹ := inv_nonneg.mpr hp.le
  have hinv1 : (1+|t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  have hpow := pow_le_pow_of_le_one hinv hinv1 (show 2 ≤ 5 by norm_num)
  have he : (1+|t|) * (C*(1+|t|)⁻¹ ^ 6) = C*(1+|t|)⁻¹ ^ 5 := by field_simp
  rw [he] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hpow hC.le)

lemma model_double_integrable (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (σ : ℝ) (hσ : 0 < σ) (hσupper : σ ≤ 1/9) :
    Integrable (fun p : ℝ × ℝ =>
      mellinWeight φ (line σ p.1) * mellinWeight φ (line σ p.2) *
        continuedDensity N (line σ p.1 + line σ p.2) * betaKernel (line σ p.1) (line σ p.2)) := by
  obtain ⟨D,hD,hDb⟩ := continuedDensity_line_growth N (2*σ) (by linarith) (by linarith)
  let B : ℝ := ‖2 * betaIntegral (1/2-(σ : ℂ)) (2*σ) + betaIntegral (1/2-(σ : ℂ)) (1/2-(σ : ℂ))‖
  have hM : Continuous (fun t : ℝ => mellinWeight φ (line σ t)) :=
    (mellinWeight_differentiable hφ).continuous.comp (by unfold line; fun_prop)
  have hDcont := continuedDensity_line_continuous N (2*σ) (by linarith) (by linarith)
  have hline (v y : ℝ) : line σ v + line σ y = line (2*σ) (v+y) := by
    unfold line
    push_cast
    ring
  have hbm : Measurable (fun p : ℝ × ℝ => betaKernel (line σ p.1) (line σ p.2)) := by
    unfold betaKernel
    exact ((measurable_betaIntegral _ _ (by unfold line; fun_prop) (by unfold line; fun_prop)).add
      (measurable_betaIntegral _ _ (by unfold line; fun_prop) (by unfold line; fun_prop))).sub
        (measurable_betaIntegral _ _ (by unfold line; fun_prop) (by unfold line; fun_prop))
  have hm : Measurable (fun p : ℝ × ℝ => mellinWeight φ (line σ p.1) * mellinWeight φ (line σ p.2) *
      continuedDensity N (line σ p.1 + line σ p.2) * betaKernel (line σ p.1) (line σ p.2)) := by
    simp_rw [hline]
    exact (((hM.measurable.comp measurable_fst).mul (hM.measurable.comp measurable_snd)).mul
      (hDcont.measurable.comp (by fun_prop))).mul hbm
  rw [Measure.volume_eq_prod]
  apply (((mellinWeight_first_moment_integrable φ hφ σ hσ).mul_prod
    (mellinWeight_first_moment_integrable φ hφ σ hσ)).const_mul (D*B)).mono' hm.aestronglyMeasurable
  filter_upwards [] with p
  rcases p with ⟨v,y⟩
  simp only [norm_mul]
  have hb : ‖betaKernel (line σ v) (line σ y)‖ ≤ B :=
    betaKernel_vertical_bound _ _ σ (by simp [line]) (by simp [line])
  have hd : ‖continuedDensity N (line σ v + line σ y)‖ ≤ D*(1+|v+y|) := by rw [hline]; exact hDb _
  have hadd : 1+|v+y| ≤ (1+|v|)*(1+|y|) := by
    nlinarith [abs_add_le v y, mul_nonneg (abs_nonneg v) (abs_nonneg y)]
  calc
    _ ≤ (‖mellinWeight φ (line σ v)‖ * ‖mellinWeight φ (line σ y)‖) * (D*(1+|v+y|)) * B := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb
        (norm_nonneg _) (by positivity)
    _ ≤ (‖mellinWeight φ (line σ v)‖ * ‖mellinWeight φ (line σ y)‖) *
        (D*((1+|v|)*(1+|y|))) * B := by gcongr
    _ = _ := by ring

end ConditionalGoldbach.FiniteModel
end
end LiLiuSource82

noncomputable section LiLiuSource83
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach.FiniteModel

lemma signedConvolution_mellin_decay (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖mellin (fun u => (signedConvolution φ u : ℂ)) (line x t)‖ ≤ C*(1+|t|)⁻¹^6 := by
  obtain ⟨C,hC,hbound⟩ := compact_mellin_finite_decay 6 (signedConvolution φ)
    (signedConvolution_contDiff φ hφ) _ _ (signedConvolution_support φ hφ) a b ha hab
  refine ⟨C,hC,fun x hx t => ?_⟩
  simpa [line] using hbound (line x t) (by simpa [line] using hx)

end ConditionalGoldbach.FiniteModel
end
end LiLiuSource83

noncomputable section LiLiuSource84
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach.FiniteModel

lemma regularizedModelMellin_eq (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    {w : ℂ} (hw : w ≠ 1) :
    regularizedModelMellin N φ w =
      continuedDensity N w * mellin (fun y => (signedConvolution φ y : ℂ)) w := by
  rw [regularizedModelMellin, dslope_of_ne _ hw, slope,
    signedConvolution_mellin_one φ hφ, vsub_eq_sub, sub_zero, smul_eq_mul,
    continuedDensity, riemannZeta_eq_inv_sub_mul hw]
  ring

lemma regularizedModelMellin_differentiableOn (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) :
    DifferentiableOn ℂ (regularizedModelMellin N φ) {w : ℂ | 0 < w.re} := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh : DifferentiableOn ℂ (mellin (fun y => (signedConvolution φ y : ℂ)))
      {w : ℂ | 0 < w.re} :=
    fun w hw => (signedConvolution_mellin_regular φ hφ w hw).2.differentiableWithinAt
  have hs := (Complex.differentiableOn_dslope (ho.mem_nhds (by norm_num : (1 : ℂ) ∈
      {w : ℂ | 0 < w.re}))).mpr hh
  exact (((differentiable_riemannZeta₁.differentiableOn).const_mul _).mul
    (densityEulerProduct_differentiableOn N)).mul hs

lemma regularizedModelMellin_differentiableAt (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (regularizedModelMellin N φ) w := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (regularizedModelMellin_differentiableOn N φ hφ).differentiableAt (ho.mem_nhds hw)

lemma regularizedModelMellin_line_ae (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ) (σ : ℝ) :
    (fun t : ℝ => regularizedModelMellin N φ (line σ t)) =ᵐ[volume]
      (fun t : ℝ => continuedDensity N (line σ t) *
        mellin (fun y => (signedConvolution φ y : ℂ)) (line σ t)) := by
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht
  apply regularizedModelMellin_eq N φ hφ
  intro he
  have hi := congrArg Complex.im he
  simp only [line, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
    mul_one, mul_zero, add_zero, zero_add, one_im] at hi
  exact ht hi

end ConditionalGoldbach.FiniteModel
end
end LiLiuSource84

noncomputable section LiLiuSource85
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach.FiniteModel

lemma regularizedModelMellin_uniform_decay (N : ℕ) (φ : ℝ → ℝ) (hφ : FiniteModelWeight φ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (D : ℝ) (hD : 0 ≤ D)
    (hgrowth : ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
      ‖continuedDensity N w‖ ≤ D * (1 + |w.im|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖regularizedModelMellin N φ (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2 := by
  obtain ⟨B, hB, hdec⟩ := signedConvolution_mellin_decay φ hφ a b ha hab
  exact regularized_mellin_product_decay (regularizedModelMellin N φ) (continuedDensity N)
    (mellin fun y => (signedConvolution φ y : ℂ)) a b
    (fun w hw => regularizedModelMellin_differentiableAt N φ hφ (ha.trans_le hw.1))
    (fun w hw => regularizedModelMellin_eq N φ hφ hw) D B hD hB.le hgrowth hdec

end ConditionalGoldbach.FiniteModel
end
end LiLiuSource85

noncomputable section LiLiuSource87
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma double_verticalMellin_diagonal (F : ℂ → ℂ → ℂ) (σ : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => F (line σ p.1) (line σ p.2))) :
    verticalMellin σ (fun s => verticalMellin σ (fun z => F s z)) =
      verticalMellin (2*σ) (fun w => verticalMellin σ (fun s => F s (w-s))) := by
  have hline (v t : ℝ) : line (2*σ) t-line σ v = line σ (t-v) := by
    unfold line
    push_cast
    ring
  rw [Measure.volume_eq_prod] at hi
  have hg : Integrable (fun p : ℝ × ℝ => F (line σ p.1) (line σ (p.2-p.1)))
      (volume.prod volume) := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hi
  have he : (∫ v : ℝ, ∫ y : ℝ, F (line σ v) (line σ y)) =
      ∫ t : ℝ, ∫ v : ℝ, F (line σ v) (line (2*σ) t-line σ v) := by
    calc
      _ = ∫ v : ℝ, ∫ t : ℝ, F (line σ v) (line σ (t-v)) := by
        apply integral_congr_ae
        filter_upwards [] with v
        exact (integral_sub_right_eq_self (μ := volume) (fun y : ℝ => F (line σ v) (line σ y)) v).symm
      _ = ∫ t : ℝ, ∫ v : ℝ, F (line σ v) (line σ (t-v)) :=
        integral_integral_swap (f := fun v t : ℝ => F (line σ v) (line σ (t-v))) hg
      _ = _ := by simp_rw [hline]
  simp only [verticalMellin, integral_const_mul, he]

end ConditionalGoldbach
end
end LiLiuSource87

noncomputable section LiLiuSource89
open MeasureTheory Filter Set Complex
namespace GoldbachSpectral435
open ConditionalGoldbach

theorem dilated_sampling (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (he : Even N) (hn : 0 < N)
    (φ : ℝ → ℝ) (smooth : FiniteModelWeight φ) (a : ℝ) (ha : 0 < a) :
    verticalMellin a (fun w => (r:ℂ)^w*continuedDensity N w*
      mellin (fun y => (signedConvolution φ y:ℂ)) w) =
      ∑' j : ℕ, (singularSeries ((j+1)*N):ℂ) * (signedConvolution φ (((j+1:ℕ):ℝ)/r):ℂ) := by
  have rp : 0 < r := zero_lt_one.trans_le hr
  have rc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  let J := signedConvolution φ
  let R := regularizedModelMellin N φ
  obtain ⟨b,D,hab,hb,hD,hgrowth⟩ := exists_mellin_comparison_line N a ha
  obtain ⟨C,hC,dec⟩ := FiniteModel.regularizedModelMellin_uniform_decay N φ smooth a b ha hab D hD hgrowth
  let V := fun w : ℂ => (r:ℂ)^w*R w
  have deriv (w : ℂ) (hw : w.re ∈ Icc a b) : DifferentiableAt ℂ V w :=
    (differentiableAt_id.const_cpow (Or.inl rc)).mul
      (FiniteModel.regularizedModelMellin_differentiableAt N φ smooth (ha.trans_le hw.1))
  have bound (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) :
      ‖V (line x t)‖ ≤ (r^b*C)*(1+|t|)⁻¹^2 := by
    have pow : ‖(r:ℂ)^(line x t)‖ = r^x := by
      simpa [line] using Complex.norm_cpow_eq_rpow_re_of_pos (x := r) (y := line x t) rp
    dsimp only [V,R]
    rw [norm_mul,pow]
    exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr hx.2) (dec x hx t)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hae := FiniteModel.regularizedModelMellin_line_ae N φ smooth a
  have sh := verticalMellin_shift_of_ae_eq V
    (fun w => (r:ℂ)^w*continuedDensity N w*mellin (fun y => (J y:ℂ)) w) a b _
    hab deriv bound (by filter_upwards [hae] with t ht; dsimp [V,R,J]; rw [ht,mul_assoc])
  have su := (density_sampling_coeff_summable N he hn b hb).mul_right (r^b)
  have scaled : Summable (fun j : ℕ => ‖(singularSeries ((j+1)*N):ℂ)‖ *
      Real.rpow (((j+1:ℕ):ℝ)/r) (-b)) := by
    apply su.congr
    intro j
    simp only [Real.rpow_eq_pow]
    rw [Real.div_rpow (by positivity : (0:ℝ) ≤ (j+1:ℕ)) rp.le,
      Real.rpow_neg rp.le b,div_inv_eq_mul]
    ring
  have raw := finite_mellin_inversion_hasSum J
    ((FiniteModel.signedConvolution_contDiff φ smooth).of_le (by norm_num)) _ _
    (FiniteModel.signedConvolution_support φ smooth) b (by linarith)
    (fun j : ℕ => ((j+1:ℕ):ℝ)/r) (fun j => (singularSeries ((j+1)*N):ℂ)) (fun j => by positivity) scaled
  change verticalMellin a (fun w => (r:ℂ)^w*continuedDensity N w*
    mellin (fun y => (J y:ℂ)) w) = _
  rw [sh.2,raw.tsum_eq]
  unfold verticalMellin
  apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with t
  let w := line b t
  have hw : 1 < w.re := by simpa [w,line] using hb
  have not1 : w ≠ 1 := by intro h; rw [h,one_re] at hw; linarith
  change (r:ℂ)^w*regularizedModelMellin N φ w = _
  rw [FiniteModel.regularizedModelMellin_eq N φ smooth not1,
    ← densitySeries_eq_continuedDensity N he hn hw,
    ← density_mellin_integrand_series N he hn J w hw, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have pos : (0:ℝ) < (j+1:ℕ) := by positivity
  change (r:ℂ)^w * (_ * _ * (j+1:ℕ)^(-w)) = _ * _ * ((((j+1:ℕ):ℝ)/r:ℝ):ℂ)^(-w)
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg pos.le rp.le,
    Complex.ofReal_natCast, cpow_neg (r:ℂ),div_inv_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
theorem dilated_double_sampling (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (he : Even N) (hn : 0 < N)
    (φ : ℝ → ℝ) (smooth : FiniteModelWeight φ) (σ : ℝ) (hs : 0 < σ) (hu : σ ≤ 1/9) :
    Integrable (fun p : ℝ × ℝ => (r:ℂ)^(line σ p.1+line σ p.2)*
      (mellinWeight φ (line σ p.1)*mellinWeight φ (line σ p.2)*continuedDensity N (line σ p.1+line σ p.2)*betaKernel (line σ p.1) (line σ p.2))) ∧
    verticalMellin σ (fun s => verticalMellin σ (fun z => (r:ℂ)^(s+z) *
      (mellinWeight φ s * mellinWeight φ z * continuedDensity N (s+z) * betaKernel s z))) =
      ∑' j : ℕ, (singularSeries ((j+1)*N):ℂ) * (signedConvolution φ (((j+1:ℕ):ℝ)/r):ℂ) := by
  have rp : 0 < r := zero_lt_one.trans_le hr
  have rc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  let F := fun s z : ℂ => mellinWeight φ s * mellinWeight φ z * continuedDensity N (s+z) * betaKernel s z
  let G := fun s z : ℂ => (r:ℂ)^(s+z) * F s z
  have hi := FiniteModel.model_double_integrable N φ smooth σ hs hu
  have hc : Continuous (fun p : ℝ × ℝ => (r:ℂ)^(line σ p.1+line σ p.2)) :=
    Continuous.const_cpow (by unfold line; fun_prop) (Or.inl rc)
  have hb : ∀ᵐ p : ℝ × ℝ, ‖(r:ℂ)^(line σ p.1+line σ p.2)‖ ≤ r^(2*σ) := by
    filter_upwards [] with p
    have eqn := Complex.norm_cpow_eq_rpow_re_of_pos (x := r) (y := line σ p.1+line σ p.2) rp
    simpa [line,two_mul] using eqn.le
  have joint : Integrable (fun p : ℝ × ℝ => G (line σ p.1) (line σ p.2)) :=
    hi.bdd_mul hc.aestronglyMeasurable hb
  refine ⟨joint,?_⟩
  change verticalMellin σ (fun s => verticalMellin σ (fun z => G s z)) = _
  rw [double_verticalMellin_diagonal G σ joint, ← dilated_sampling r hr N he hn φ smooth (2*σ) (by linarith)]
  unfold verticalMellin
  apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with t
  let w := line (2*σ) t
  have hw : w.re = 2*σ := by simp [w,line]
  have inner := (FiniteModel.signedConvolution_mellin_beta φ smooth σ hs hu w hw).2
  have point (s : ℂ) : G s (w-s) = ((r:ℂ)^w*continuedDensity N w) *
      (mellinWeight φ s*mellinWeight φ (w-s)*betaKernel s (w-s)) := by
    dsimp [G,F]
    rw [add_sub_cancel]
    ring
  change (2*(Real.pi:ℂ))⁻¹ * (∫ u : ℝ, G (line σ u) (w-line σ u)) = _
  simp_rw [point]
  rw [integral_const_mul]
  change _ = ((r:ℂ)^w*continuedDensity N w)*mellin (fun y => (signedConvolution φ y:ℂ)) w
  rw [inner]
  unfold verticalMellin
  ring

end GoldbachSpectral435
end LiLiuSource89

noncomputable section LiLiuSource91
open MeasureTheory Set ConditionalGoldbach
namespace GoldbachSpectral435

private theorem unrestricted (f : ℝ → ℝ) (hf : FiniteModelWeight f) (v : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), f u*v u) = ∫ u, f u*v u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [hf.eq_zero_of_nonpos (by simpa using hu),zero_mul]

private theorem cross_integrable (f : ℝ → ℝ) (hf : FiniteModelWeight f)
    {v : ℝ → ℝ} (cv : Continuous v) : Integrable (fun u => f u*v u) :=
  (hf.continuous.mul cv).integrable_of_hasCompactSupport (hf.hasCompactSupport.mul_right)

theorem half_cross_vanish (f g : ℝ → ℝ) (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hfg : FiniteModelWeight (f+g)) (sf : Function.support f ⊆ Ioo (0:ℝ) (1/8))
    (sg : Function.support g ⊆ Ioo (3/8:ℝ) (5/8)) (refl : ∀ u, g (1-u)=g u) (j : ℕ) :
    signedConvolution (f+g) (((j+1:ℕ):ℝ)/2) =
      signedConvolution f (((j+1:ℕ):ℝ)/2) + signedConvolution g (((j+1:ℕ):ℝ)/2) := by
  let y := ((j+1:ℕ):ℝ)/2
  change signedConvolution (f+g) y = _
  have low : 1/2 ≤ y := by dsimp [y]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have upoint (u : ℝ) : g u * f (u+y) = 0 := by
    by_contra hz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hz
    linarith [(sg a).1,(sf b).2]
  have balance (u : ℝ) : f u * g (u+y) = f u*g (y-u) := by
    by_cases a : f u = 0
    · simp [a]
    · have h := sf a
      by_cases z : j=0
      · have e : y=1/2 := by simp [y,z]
        rw [e,← refl (u+1/2),show 1-(u+1/2)=1/2-u by ring]
      · have jp : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have big : 1 ≤ y := by dsimp [y]; push_cast; linarith
        have e₁ : g (u+y)=0 := by by_contra nz; linarith [(sg nz).2,h.1]
        have e₂ : g (y-u)=0 := by by_contra nz; linarith [(sg nz).2,h.2]
        rw [e₁,e₂]
  let U := fun (F G : ℝ → ℝ) => ∫ u, F u*G (u+y)
  let V := fun (F G : ℝ → ℝ) => ∫ u, F u*G (y-u)
  have transform (F : ℝ → ℝ) (s : FiniteModelWeight F) :
      signedConvolution F y = 2*U F F - V F F := by
    unfold signedConvolution differenceConvolution sumConvolution U V
    rw [unrestricted F s,unrestricted F s]
  have addInt (v : ℝ → ℝ) (cv : Continuous v) :
      (∫ u, (f u+g u)*(f (v u)+g (v u))) =
        ((∫ u, f u*f (v u))+(∫ u, f u*g (v u)))+
        ((∫ u, g u*f (v u))+(∫ u, g u*g (v u))) := by
    have ff := cross_integrable f hf (hf.continuous.comp cv)
    have fg := cross_integrable f hf (hg.continuous.comp cv)
    have gf := cross_integrable g hg (hf.continuous.comp cv)
    have gg := cross_integrable g hg (hg.continuous.comp cv)
    simp only [add_mul,mul_add]
    exact (integral_add (ff.add gf) (fg.add gg)).trans ((congrArg₂ (· + ·) (integral_add ff gf) (integral_add fg gg)).trans (by simp only [Function.comp_apply]; ring))
  have au : U (f+g) (f+g) = (U f f+U f g)+(U g f+U g g) := addInt _ (continuous_id.add_const _)
  have av : V (f+g) (f+g) = (V f f+V f g)+(V g f+V g g) := addInt _ (continuous_const.sub continuous_id)
  have sym : V g f = V f g := by
    change (∫ u, g u*f (y-u)) = ∫ u, f u*g (y-u)
    rw [← integral_sub_left_eq_self (μ := volume) (fun u => g u*f (y-u)) y]
    simp only [sub_sub_cancel]
    simp_rw [mul_comm (g _) (f _)]
  have gu : U g f = 0 := by simp [U,upoint]
  have fu : U f g = V f g := integral_congr_ae (Filter.Eventually.of_forall balance)
  change signedConvolution (f+g) y = signedConvolution f y + signedConvolution g y
  rw [transform _ hfg,transform f hf,transform g hg,au,av,sym,gu,fu]
  ring

end GoldbachSpectral435
end LiLiuSource91

noncomputable section LiLiuSource92
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform SchwartzMap
open scoped ContDiff Topology
namespace ConditionalGoldbach.Analysis

lemma classical_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2) from continuous_inner) hf)

lemma classical_fourier_integral_test {f : ℝ → ℂ} (hf : Integrable f)
    (g : 𝓢(ℝ, ℂ)) :
    (∫ t : ℝ, g t * 𝓕 f t) = ∫ t : ℝ, 𝓕 g t * f t := by
  simpa only [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul, innerₗ_apply_apply,
    LinearMap.flip_apply, real_inner_comm, mul_comm] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf (g.integrable (μ := volume)))

lemma classical_fourier_eq_L2_ae {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (hf2.toLp f) : Lp ℂ 2) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (classical_fourier_continuous hf).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G : 𝓢(ℝ, ℂ) := hc'.toSchwartzMap hg'
  have h := congrArg (fun D : 𝓢'(ℝ, ℂ) => D G)
    (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f))
  have heq : (∫ t : ℝ, 𝓕 G t * f t) =
      ∫ t : ℝ, 𝓕 G t * (hf2.toLp f) t := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  calc
    _ = ∫ t : ℝ, G t * 𝓕 f t := by simp [G, Complex.real_smul]
    _ = ∫ t : ℝ, 𝓕 G t * f t := classical_fourier_integral_test hf G
    _ = ∫ t : ℝ, 𝓕 G t * (hf2.toLp f) t := heq
    _ = _ := by simpa [Lp.toTemperedDistribution_apply, smul_eq_mul,
      TemperedDistribution.fourier_apply, G, Complex.real_smul] using h

lemma classical_fourier_memLp {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  MemLp.ae_eq (classical_fourier_eq_L2_ae hf hf2).symm (Lp.memLp _)

lemma memLp_comp_real_mul {f : ℝ → ℂ} (hf : MemLp f 2) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun t : ℝ => f (c * t)) 2 := by
  have hm : MemLp f 2 (Measure.map (fun t : ℝ => c * t) volume) := by
    rw [Real.map_volume_mul_left hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (by fun_prop)

def realScaleMeasure (c : ℝ) : Measure ℝ := ENNReal.ofReal |c⁻¹| • volume

lemma realScale_measurePreserving {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (fun t : ℝ => c * t) volume (realScaleMeasure c) :=
  ⟨by fun_prop, Real.map_volume_mul_left hc⟩

def rescaleL2 (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun t : ℝ => c * t) (realScale_measurePreserving hc)
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (show realScaleMeasure c ≤ ENNReal.ofReal |c⁻¹| • volume from le_rfl) f)

lemma rescaleL2_continuous (c : ℝ) (hc : c ≠ 0) : Continuous (rescaleL2 c hc) :=
  (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2)
    (realScale_measurePreserving hc)).continuous.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (show realScaleMeasure c ≤ ENNReal.ofReal |c⁻¹| • volume from le_rfl)).continuous

lemma rescaleL2_coe (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    rescaleL2 c hc f =ᵐ[volume] (fun t => f (c * t)) := by
  refine (Lp.coeFn_compMeasurePreserving _ (realScale_measurePreserving hc)).trans ?_
  exact (realScale_measurePreserving hc).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (show realScaleMeasure c ≤ ENNReal.ofReal |c⁻¹| • volume from le_rfl) f)

def physicalFourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ •
    rescaleL2 (-(2 * Real.pi)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))) (𝓕 f)

lemma physicalFourierL2_continuous : Continuous physicalFourierL2 := by
  unfold physicalFourierL2
  exact ((rescaleL2_continuous (-(2 * Real.pi)⁻¹) _).comp
    (continuous_fourier : Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) => 𝓕 f))).const_smul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)

lemma L2_norm_sq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma toLp_norm_eq_sqrt_integral {f : ℝ → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ = Real.sqrt (∫ t : ℝ, ‖f t‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), L2_norm_sq_integral]
  congr 1
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z : ℂ => ‖z‖ ^ 2))

set_option maxHeartbeats 1600000 in
lemma physicalFourierL2_coe_classical {f : ℝ → ℂ}
    (hf : Integrable f) (hf2 : MemLp f 2) :
    physicalFourierL2 (hf2.toLp f) =ᵐ[volume] (fun t : ℝ =>
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * 𝓕 f (-t / (2 * Real.pi))) := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hq : QuasiMeasurePreserving (fun t : ℝ => c * t) volume volume :=
    (realScale_measurePreserving hc).quasiMeasurePreserving.mono_right Measure.smul_absolutelyContinuous
  have he := hq.ae_eq_comp (classical_fourier_eq_L2_ae hf hf2)
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
    (rescaleL2 c hc (𝓕 (hf2.toLp f))), rescaleL2_coe c hc (𝓕 (hf2.toLp f)), he] with t ht hr he
  change (_ • rescaleL2 c hc (𝓕 (hf2.toLp f))) t = _
  rw [ht]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hr he ⊢
  rw [hr, ← he]
  have heq : c * t = -t / (2 * Real.pi) := by dsimp [c]; ring
  rw [heq]

lemma rescaleL2_norm_sq (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖rescaleL2 c hc f‖ ^ 2 = |c⁻¹| * ‖f‖ ^ 2 := by
  rw [L2_norm_sq_integral]
  calc
    _ = ∫ t : ℝ, ‖f (c * t)‖ ^ 2 :=
      integral_congr_ae ((rescaleL2_coe c hc f).fun_comp (fun z : ℂ => ‖z‖ ^ 2))
    _ = |c⁻¹| * ∫ t : ℝ, ‖f t‖ ^ 2 := by
      simpa only [smul_eq_mul] using (Measure.integral_comp_mul_left (fun t : ℝ => ‖f t‖ ^ 2) c)
    _ = _ := by rw [← L2_norm_sq_integral]

lemma physicalFourierL2_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖physicalFourierL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
  unfold physicalFourierL2
  rw [norm_smul, mul_pow, rescaleL2_norm_sq, Lp.norm_fourier_eq]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), inv_neg, inv_inv,
    abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  field_simp

end ConditionalGoldbach.Analysis
end
end LiLiuSource92

noncomputable section LiLiuSource93
noncomputable section
open MeasureTheory FourierTransform SchwartzMap
namespace ConditionalGoldbach

lemma classical_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  Analysis.classical_fourier_continuous hf

lemma classical_fourier_eq_L2_ae {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (hf2.toLp f) : Lp ℂ 2) :=
  Analysis.classical_fourier_eq_L2_ae hf hf2

lemma classical_fourier_memLp {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  Analysis.classical_fourier_memLp hf hf2

lemma memLp_comp_real_mul {f : ℝ → ℂ} (hf : MemLp f 2) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun t : ℝ => f (c * t)) 2 :=
  Analysis.memLp_comp_real_mul hf hc

end ConditionalGoldbach
end
end LiLiuSource93

noncomputable section LiLiuSource94
noncomputable section
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma hardyWeight_pos (a b τ : ℝ) : 0 < hardyWeight a b τ := by
  unfold hardyWeight
  positivity

lemma hardyWeight_continuous (a b : ℝ) : Continuous (hardyWeight a b) := by
  unfold hardyWeight
  fun_prop

lemma volume_absolutelyContinuous_hardyMeasure (a b : ℝ) :
    (volume : Measure ℝ) ≪ hardyMeasure a b := by
  apply withDensity_absolutelyContinuous'
  · exact (hardyWeight_continuous a b).measurable.ennreal_ofReal.aemeasurable
  · exact Eventually.of_forall (fun τ => (ENNReal.ofReal_pos.mpr (hardyWeight_pos a b τ)).ne')

lemma hardySpace_aestronglyMeasurable {a b : ℝ} (ψ : HardySpace a b) :
    AEStronglyMeasurable ψ (volume : Measure ℝ) :=
  (Lp.aestronglyMeasurable ψ).mono_ac (volume_absolutelyContinuous_hardyMeasure a b)

lemma hardySpace_integrable_weighted_sq {a b : ℝ} (ψ : HardySpace a b) :
    Integrable (fun τ : ℝ => ‖ψ τ‖ ^ 2 * hardyWeight a b τ) := by
  have h : Integrable (fun τ : ℝ => ‖ψ τ‖ ^ 2) (hardyMeasure a b) :=
    (Lp.memLp ψ).norm.integrable_sq
  have hw := (hardyWeight_continuous a b).measurable.ennreal_ofReal
  have ht : ∀ᵐ τ : ℝ ∂volume, ENNReal.ofReal (hardyWeight a b τ) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  simpa [hardyMeasure, ENNReal.toReal_ofReal (hardyWeight_pos a b _).le] using
    (integrable_withDensity_iff hw ht).mp h

lemma hardy_exp_sq_le_weight {a b x : ℝ} (hx : x ∈ Icc a b) (τ : ℝ) :
    Real.exp (x * τ) ^ 2 ≤ hardyWeight a b τ := by
  rw [← Real.exp_nat_mul]
  change Real.exp (2 * (x * τ)) ≤ Real.exp (2 * a * τ) + Real.exp (2 * b * τ)
  by_cases ht : 0 ≤ τ
  · calc
      _ ≤ Real.exp (2 * b * τ) := Real.exp_le_exp.mpr (by nlinarith [hx.2])
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
  · calc
      _ ≤ Real.exp (2 * a * τ) := Real.exp_le_exp.mpr (by nlinarith [hx.1])
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le

lemma hardy_weighted_line_memLp {a b x : ℝ} (hx : x ∈ Icc a b) (ψ : HardySpace a b) :
    MemLp (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) 2 := by
  have hm : AEStronglyMeasurable (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) volume :=
    (by fun_prop : Continuous (fun τ : ℝ => (Real.exp (x * τ) : ℂ))).aestronglyMeasurable.mul
      (hardySpace_aestronglyMeasurable ψ)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (hardySpace_integrable_weighted_sq ψ).mono' (hm.norm.pow 2)
  filter_upwards [] with τ
  change ‖‖(Real.exp (x * τ) : ℂ) * ψ τ‖ ^ 2‖ ≤ _
  simp only [Real.norm_eq_abs,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  simp only [abs_of_nonneg (sq_nonneg (Real.exp (x * τ))), abs_of_nonneg (sq_nonneg (‖ψ τ‖))]
  calc
    Real.exp (x * τ) ^ 2 * ‖ψ τ‖ ^ 2 ≤ hardyWeight a b τ * ‖ψ τ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hardy_exp_sq_le_weight hx τ) (sq_nonneg _)
    _ = _ := mul_comm _ _

lemma hardy_exp_memLp_Iic {c : ℝ} (hc : 0 < c) :
    MemLp (fun τ : ℝ => (Real.exp (c * τ) : ℂ)) 2 (volume.restrict (Iic 0)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous (fun τ : ℝ => (Real.exp (c * τ) : ℂ))).aestronglyMeasurable).mpr
  have h := integrableOn_exp_mul_Iic (show 0 < 2 * c by positivity) 0
  simpa only [IntegrableOn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc] using h

lemma hardy_exp_memLp_Ioi {c : ℝ} (hc : c < 0) :
    MemLp (fun τ : ℝ => (Real.exp (c * τ) : ℂ)) 2 (volume.restrict (Ioi 0)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous (fun τ : ℝ => (Real.exp (c * τ) : ℂ))).aestronglyMeasurable).mpr
  have h := integrableOn_exp_mul_Ioi (show 2 * c < 0 by linarith) 0
  simpa only [IntegrableOn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc] using h

lemma hardy_exp_mul_factor (a x τ : ℝ) (z : ℂ) :
    ((Real.exp (a * τ) : ℂ) * z) * (Real.exp ((x - a) * τ) : ℂ) =
      (Real.exp (x * τ) : ℂ) * z := by
  rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

lemma hardy_weighted_line_integrable {a b x : ℝ} (hx : x ∈ Ioo a b)
    (ψ : HardySpace a b) :
    Integrable (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) := by
  have hab : a ≤ b := le_trans hx.1.le hx.2.le
  have hl := ((hardy_weighted_line_memLp (x := a) ⟨le_rfl, hab⟩ ψ).restrict (Iic 0)).integrable_mul
    (hardy_exp_memLp_Iic (show 0 < x - a by linarith [hx.1]))
  have hr := ((hardy_weighted_line_memLp (x := b) ⟨hab, le_rfl⟩ ψ).restrict (Ioi 0)).integrable_mul
    (hardy_exp_memLp_Ioi (show x - b < 0 by linarith [hx.2]))
  change Integrable (fun τ : ℝ => ((Real.exp (a * τ) : ℂ) * ψ τ) *
    (Real.exp ((x - a) * τ) : ℂ)) (volume.restrict (Iic 0)) at hl
  change Integrable (fun τ : ℝ => ((Real.exp (b * τ) : ℂ) * ψ τ) *
    (Real.exp ((x - b) * τ) : ℂ)) (volume.restrict (Ioi 0)) at hr
  simp only [hardy_exp_mul_factor] at hl hr
  have h := IntegrableOn.union hl hr
  simpa only [Iic_union_Ioi, IntegrableOn, Measure.restrict_univ] using h

lemma hardySpace_norm_sq_integral {a b : ℝ} (ψ : HardySpace a b) :
    ‖ψ‖ ^ 2 = ∫ τ : ℝ, ‖ψ τ‖ ^ 2 * hardyWeight a b τ := by
  have h : ‖ψ‖ ^ 2 = ∫ τ : ℝ, ‖ψ τ‖ ^ 2 ∂hardyMeasure a b := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [h]
  change (∫ τ : ℝ, ‖ψ τ‖ ^ 2 ∂(volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le, smul_eq_mul, mul_comm]

end ConditionalGoldbach
end
end LiLiuSource94

noncomputable section LiLiuSource95
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
namespace ConditionalGoldbach

lemma fourierLaplace_line_eq_classical_fourier {a b : ℝ} (ψ : HardySpace a b) (x t : ℝ) :
    fourierLaplace ψ (line x t) = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      𝓕 (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) (-t / (2 * Real.pi)) := by
  unfold fourierLaplace
  congr 1
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with τ
  have phase : -2 * Real.pi * inner ℝ τ (-t / (2 * Real.pi)) = τ * t := by
    simp only [Real.inner_apply]
    field_simp
  rw [phase, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  rw [mul_comm (ψ τ)]
  congr 1
  congr 1
  simp only [line, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 1600000 in
lemma hardy_interiorLine_memLp {a b x : ℝ} (_hab : a < b)
    (hx : x ∈ Ioo a b) (ψ : HardySpace a b) :
    MemLp (fun t : ℝ => fourierLaplace ψ (line x t)) 2 volume := by
  have hf := classical_fourier_memLp (hardy_weighted_line_integrable hx ψ)
    (hardy_weighted_line_memLp ⟨hx.1.le, hx.2.le⟩ ψ)
  have hs := memLp_comp_real_mul hf (c := -(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  have hm := hs.const_mul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
  refine MemLp.ae_eq ?_ hm
  filter_upwards [] with t
  rw [fourierLaplace_line_eq_classical_fourier]
  have hfreq : -(2 * Real.pi)⁻¹ * t = -t / (2 * Real.pi) := by ring
  rw [hfreq]

end ConditionalGoldbach
end
end LiLiuSource95

noncomputable section LiLiuSource96
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
open scoped Topology
namespace ConditionalGoldbach
open Analysis

private def hardyLineDensity {a b : ℝ} (ψ : HardySpace a b) (x : Icc a b) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (hardy_weighted_line_memLp x.property ψ).toLp _

private lemma hardyLineDensity_diff_bound {a b : ℝ} (ψ : HardySpace a b)
    (x y : Icc a b) (τ : ℝ) :
    ‖(Real.exp (x.val * τ) : ℂ) * ψ τ - (Real.exp (y.val * τ) : ℂ) * ψ τ‖ ^ 2 ≤
      4 * (‖ψ τ‖ ^ 2 * hardyWeight a b τ) := by
  have hx := mul_le_mul_of_nonneg_right (hardy_exp_sq_le_weight x.property τ) (sq_nonneg ‖ψ τ‖)
  have hy := mul_le_mul_of_nonneg_right (hardy_exp_sq_le_weight y.property τ) (sq_nonneg ‖ψ τ‖)
  have hn := norm_sub_le ((Real.exp (x.val * τ) : ℂ) * ψ τ)
    ((Real.exp (y.val * τ) : ℂ) * ψ τ)
  have hn0 := norm_nonneg ((Real.exp (x.val * τ) : ℂ) * ψ τ - (Real.exp (y.val * τ) : ℂ) * ψ τ)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hn
  have hp : 0 ≤ (Real.exp (x.val * τ) + Real.exp (y.val * τ)) * ‖ψ τ‖ := by positivity
  have hs := (sq_le_sq₀ hn0 hp).mpr (by nlinarith [hn])
  nlinarith [sq_nonneg ((Real.exp (x.val * τ) - Real.exp (y.val * τ)) * ‖ψ τ‖)]

private lemma hardyLineDensity_continuous {a b : ℝ} (ψ : HardySpace a b) :
    Continuous (hardyLineDensity ψ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdct : Tendsto (fun x : Icc a b => ∫ τ : ℝ,
      ‖(Real.exp (x.val * τ) : ℂ) * ψ τ - (Real.exp (y.val * τ) : ℂ) * ψ τ‖ ^ 2)
      (𝓝 y) (𝓝 0) := by
    convert tendsto_integral_filter_of_dominated_convergence (l := 𝓝 y)
      (fun τ : ℝ => 4 * (‖ψ τ‖ ^ 2 * hardyWeight a b τ))
      (F := fun x : Icc a b => fun τ : ℝ =>
        ‖(Real.exp (x.val * τ) : ℂ) * ψ τ - (Real.exp (y.val * τ) : ℂ) * ψ τ‖ ^ 2)
      (f := fun _ : ℝ => (0 : ℝ)) ?_ ?_
      ((hardySpace_integrable_weighted_sq ψ).const_mul 4) ?_ using 1 <;> try simp only [integral_zero]
    · exact Eventually.of_forall (fun x : Icc a b =>
        ((hardy_weighted_line_memLp x.property ψ).sub
          (hardy_weighted_line_memLp y.property ψ)).aestronglyMeasurable.norm.pow 2)
    · exact Eventually.of_forall (fun x => Eventually.of_forall (fun τ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hardyLineDensity_diff_bound ψ x y τ))
    · apply Eventually.of_forall
      intro τ
      have h : Continuous (fun x : Icc a b =>
        ‖(Real.exp (x.val * τ) : ℂ) * ψ τ - (Real.exp (y.val * τ) : ℂ) * ψ τ‖ ^ 2) := by fun_prop
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h.tendsto y
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hdct
  simp only [Real.sqrt_zero] at hs
  convert hs using 1
  funext x
  have hfx := hardy_weighted_line_memLp x.property ψ
  have hfy := hardy_weighted_line_memLp y.property ψ
  change ‖hfx.toLp _ - hfy.toLp _‖ = _
  rw [← MemLp.toLp_sub]
  exact toLp_norm_eq_sqrt_integral (hfx.sub hfy)

private def hardyCompletedLine {a b : ℝ} (ψ : HardySpace a b) (x : Icc a b) :
    Lp ℂ 2 (volume : Measure ℝ) := physicalFourierL2 (hardyLineDensity ψ x)

private lemma hardyCompletedLine_continuous {a b : ℝ} (ψ : HardySpace a b) :
    Continuous (hardyCompletedLine ψ) :=
  physicalFourierL2_continuous.comp (hardyLineDensity_continuous ψ)

private lemma hardyCompletedLine_interior {a b : ℝ} (hab : a < b) (ψ : HardySpace a b)
    (x : Ioo a b) :
    hardyCompletedLine ψ ⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ =
      (hardy_interiorLine_memLp hab x.property ψ).toLp _ := by
  apply Lp.ext
  have h := physicalFourierL2_coe_classical (hardy_weighted_line_integrable x.property ψ)
    (hardy_weighted_line_memLp ⟨x.property.1.le, x.property.2.le⟩ ψ)
  filter_upwards [h, (hardy_interiorLine_memLp hab x.property ψ).coeFn_toLp] with t ht ht'
  change physicalFourierL2 _ t = _
  dsimp only [hardyLineDensity]
  rw [ht, ht', fourierLaplace_line_eq_classical_fourier]

theorem hardy_boundaryTraces_exist {a b : ℝ} (hab : a < b) (ψ : HardySpace a b) :
    ∃ p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ),
      Tendsto (fun x : Ioo a b => (hardy_interiorLine_memLp hab x.property ψ).toLp
        (fun t : ℝ => fourierLaplace ψ (line x t)))
        (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 p.1) ∧
      Tendsto (fun x : Ioo a b => (hardy_interiorLine_memLp hab x.property ψ).toLp
        (fun t : ℝ => fourierLaplace ψ (line x t)))
        (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 p.2) := by
  refine ⟨(hardyCompletedLine ψ ⟨a, ⟨le_rfl, hab.le⟩⟩,
    hardyCompletedLine ψ ⟨b, ⟨hab.le, le_rfl⟩⟩), ?_, ?_⟩
  · have he : Tendsto (fun x : Ioo a b =>
        (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
        (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 ⟨a, ⟨le_rfl, hab.le⟩⟩) := by
      rw [tendsto_subtype_rng]
      exact (tendsto_comap.mono_right nhdsWithin_le_nhds)
    have h := ((hardyCompletedLine_continuous ψ).tendsto ⟨a, ⟨le_rfl, hab.le⟩⟩).comp he
    simpa only [Function.comp_def, hardyCompletedLine_interior hab ψ] using h
  · have he : Tendsto (fun x : Ioo a b =>
        (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
        (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 ⟨b, ⟨hab.le, le_rfl⟩⟩) := by
      rw [tendsto_subtype_rng]
      exact (tendsto_comap.mono_right nhdsWithin_le_nhds)
    have h := ((hardyCompletedLine_continuous ψ).tendsto ⟨b, ⟨hab.le, le_rfl⟩⟩).comp he
    simpa only [Function.comp_def, hardyCompletedLine_interior hab ψ] using h

private lemma hardyCompletedLine_norm_sq {a b : ℝ} (ψ : HardySpace a b) (x : Icc a b) :
    ‖hardyCompletedLine ψ x‖ ^ 2 = ∫ τ : ℝ, ‖ψ τ‖ ^ 2 * Real.exp (2 * x.val * τ) := by
  rw [hardyCompletedLine, physicalFourierL2_norm_sq, L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [(hardy_weighted_line_memLp x.property ψ).coeFn_toLp] with τ ht
  dsimp only [hardyLineDensity]
  rw [ht]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [show 2 * (x.val * τ) = 2 * x.val * τ by ring]
  exact mul_comm _ _

theorem hardy_boundary_norm_of_traces {a b : ℝ} (hab : a < b) (ψ : HardySpace a b)
    (left right : Lp ℂ 2 (volume : Measure ℝ))
    (hl : Tendsto (fun x : Ioo a b => (hardy_interiorLine_memLp hab x.property ψ).toLp
      (fun t : ℝ => fourierLaplace ψ (line x t)))
      (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 left))
    (hr : Tendsto (fun x : Ioo a b => (hardy_interiorLine_memLp hab x.property ψ).toLp
      (fun t : ℝ => fourierLaplace ψ (line x t)))
      (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 right)) :
    ‖ψ‖ ^ 2 = ‖left‖ ^ 2 + ‖right‖ ^ 2 := by
  have ha : NeBot (comap (Subtype.val : Ioo a b → ℝ) (nhdsWithin a (Ioo a b))) :=
    (left_nhdsWithin_Ioo_neBot hab).comap_of_range_mem (by simpa only [Subtype.range_coe] using (self_mem_nhdsWithin : Ioo a b ∈ nhdsWithin a (Ioo a b)))
  have hb : NeBot (comap (Subtype.val : Ioo a b → ℝ) (nhdsWithin b (Ioo a b))) :=
    (right_nhdsWithin_Ioo_neBot hab).comap_of_range_mem (by simpa only [Subtype.range_coe] using (self_mem_nhdsWithin : Ioo a b ∈ nhdsWithin b (Ioo a b)))
  let := ha
  let := hb
  have hleft : Tendsto (fun x : Ioo a b =>
      (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
      (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 ⟨a, ⟨le_rfl, hab.le⟩⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_comap.mono_right nhdsWithin_le_nhds
  have hright : Tendsto (fun x : Ioo a b =>
      (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
      (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 ⟨b, ⟨hab.le, le_rfl⟩⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_comap.mono_right nhdsWithin_le_nhds
  have hl' := ((hardyCompletedLine_continuous ψ).tendsto ⟨a, ⟨le_rfl, hab.le⟩⟩).comp hleft
  have hr' := ((hardyCompletedLine_continuous ψ).tendsto ⟨b, ⟨hab.le, le_rfl⟩⟩).comp hright
  simp only [Function.comp_def, hardyCompletedLine_interior hab ψ] at hl' hr'
  rw [tendsto_nhds_unique hl hl', tendsto_nhds_unique hr hr',
    hardyCompletedLine_norm_sq, hardyCompletedLine_norm_sq, hardySpace_norm_sq_integral]
  have hia := (hardy_weighted_line_memLp (x := a) ⟨le_rfl, hab.le⟩ ψ).norm.integrable_sq
  have hib := (hardy_weighted_line_memLp (x := b) ⟨hab.le, le_rfl⟩ ψ).norm.integrable_sq
  have ha' : Integrable (fun τ : ℝ => ‖ψ τ‖ ^ 2 * Real.exp (2 * a * τ)) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hia
  have hb' : Integrable (fun τ : ℝ => ‖ψ τ‖ ^ 2 * Real.exp (2 * b * τ)) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hib
  rw [← integral_add ha' hb']
  apply integral_congr_ae
  exact Eventually.of_forall (fun τ => by simp only [hardyWeight, mul_add])

end ConditionalGoldbach
end
end LiLiuSource96

noncomputable section LiLiuSource97
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

theorem interiorLine_memLp {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Ioo a b) (ψ : HardySpace a b) :
    MemLp (fun t : ℝ => fourierLaplace ψ (line x t)) 2 volume := by
  exact hardy_interiorLine_memLp hab hx ψ

def interiorLine {a b : ℝ} (hab : a < b) (ψ : HardySpace a b)
    (x : ℝ) (hx : x ∈ Ioo a b) : Lp ℂ 2 (volume : Measure ℝ) :=
  (interiorLine_memLp hab hx ψ).toLp _

def IsBoundaryTrace {a b : ℝ} (hab : a < b) (ψ : HardySpace a b)
    (left right : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  Tendsto (fun x : Ioo a b => interiorLine hab ψ x x.property)
    (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 left) ∧
  Tendsto (fun x : Ioo a b => interiorLine hab ψ x x.property)
    (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 right)

theorem boundaryTraces_exist {a b : ℝ} (hab : a < b) (ψ : HardySpace a b) :
    ∃ p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ),
      IsBoundaryTrace hab ψ p.1 p.2 := by
  simpa only [IsBoundaryTrace, interiorLine] using hardy_boundaryTraces_exist hab ψ

def boundaryTraces {a b : ℝ} (hab : a < b) (ψ : HardySpace a b) :=
  Classical.choose (boundaryTraces_exist hab ψ)

end ConditionalGoldbach
end
end LiLiuSource97

noncomputable section LiLiuSource98
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def weightedKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  residual N s (conj z) / ((1 + s) * (1 + conj z))

def kernelAction {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (h : HardySpace a beta) (s : ℂ) : ℂ :=
  (∫ t : ℝ, K s (line a t) * (boundaryTraces ha h).1 t) +
  ∫ t : ℝ, K s (line beta t) * (boundaryTraces ha h).2 t

def RepresentsKernel {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (T : HardySpace a beta →L[ℂ] HardySpace a beta) : Prop :=
  ∀ h s, s ∈ strip a beta → fourierLaplace (T h) s = kernelAction ha N K h s

def kernelOperator {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) : HardySpace a beta →L[ℂ] HardySpace a beta :=
  if h : ∃ T, RepresentsKernel ha N K T then Classical.choose h else 0

def residualOperator {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N] :=
  kernelOperator ha N (weightedKernel N)

def evaluationVector {a b : ℝ} (s : ℂ) : HardySpace a b :=
  if h : ∃ v : HardySpace a b, ∀ f, fourierLaplace f s = paperInner f v
  then Classical.choose h else 0

end ConditionalGoldbach
end
end LiLiuSource98

noncomputable section LiLiuSource100
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma mellin_exponential_kernel (N : ℕ) (hN : 0 < N) (τ : ℝ) (s : ℂ) :
    (((Real.exp (-τ) / N : ℝ) : ℂ)) ^ (-s) = (N : ℂ) ^ s * Complex.exp (s * τ) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < Real.exp (-τ) / N := div_pos (Real.exp_pos _) hNreal
  rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hN.ne'), ← Complex.exp_add,
    ← Complex.ofReal_natCast N, ← Complex.ofReal_log hNreal.le,
    ← Complex.ofReal_log hpos.le, Real.log_div (Real.exp_ne_zero _) hNreal.ne', Real.log_exp]
  push_cast
  congr 1
  ring

end ConditionalGoldbach
end
end LiLiuSource100

noncomputable section LiLiuSource101
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma weighted_test_memLp (a b : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) :
    MemLp (fun τ : ℝ => ((g τ / hardyWeight a b τ : ℝ) : ℂ)) 2 (hardyMeasure a b) := by
  let f : ℝ → ℂ := fun τ => ((g τ / hardyWeight a b τ : ℝ) : ℂ)
  have hc : Continuous f := Complex.continuous_ofReal.comp
    (hg.div (hardyWeight_continuous a b) (fun τ => (hardyWeight_pos a b τ).ne'))
  have hcont : Continuous (fun τ => ‖f τ‖ ^ 2 * hardyWeight a b τ) :=
    (hc.norm.pow 2).mul (hardyWeight_continuous a b)
  have hs : HasCompactSupport (fun τ => ‖f τ‖ ^ 2 * hardyWeight a b τ) := by
    apply HasCompactSupport.of_support_subset_isCompact hgs.isCompact
    intro τ hτ
    apply subset_tsupport
    intro hgzero
    exact hτ (by simp [f, hgzero])
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  change Integrable (fun τ => ‖f τ‖ ^ 2)
    (volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))
  rw [integrable_withDensity_iff (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le, smul_eq_mul, mul_comm] using
    hcont.integrable_of_hasCompactSupport hs

def weightedTestVector (a b : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) :
    HardySpace a b := (weighted_test_memLp a b g hg hgs).toLp _

lemma weightedTestVector_pairing (a b : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hgs : HasCompactSupport g) (ψ : HardySpace a b) :
    paperInner ψ (weightedTestVector a b g hg hgs) = ∫ τ : ℝ, ψ τ * (g τ : ℂ) := by
  have hcoe := (weighted_test_memLp a b g hg hgs).coeFn_toLp
  unfold paperInner
  rw [L2.inner_def]
  calc
    (∫ τ : ℝ, inner ℂ ((weightedTestVector a b g hg hgs) τ) (ψ τ) ∂hardyMeasure a b)
        = ∫ τ : ℝ, ψ τ * ((g τ / hardyWeight a b τ : ℝ) : ℂ) ∂hardyMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hcoe] with τ hτ
      simp only [weightedTestVector, hτ, RCLike.inner_apply, Complex.conj_ofReal]
    _ = _ := by
      change (∫ τ : ℝ, ψ τ * ((g τ / hardyWeight a b τ : ℝ) : ℂ)
        ∂(volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (hardyWeight_continuous a b).measurable.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [] with τ
      simp only [ENNReal.toReal_ofReal (hardyWeight_pos a b τ).le, Complex.real_smul,
        Complex.ofReal_div]
      have hw : (hardyWeight a b τ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hardyWeight_pos a b τ).ne'
      field_simp

lemma weightedTestVector_norm_sq (a b : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    ‖weightedTestVector a b g hg hgs‖ ^ 2 = ∫ τ : ℝ, g τ ^ 2 / hardyWeight a b τ := by
  rw [hardySpace_norm_sq_integral]
  have hcoe := ((weighted_test_memLp a b g hg hgs).coeFn_toLp).filter_mono
    (volume_absolutelyContinuous_hardyMeasure a b).ae_le
  apply integral_congr_ae
  filter_upwards [hcoe] with τ hτ
  simp only [weightedTestVector, hτ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hw := (hardyWeight_pos a b τ).ne'
  field_simp

end ConditionalGoldbach
end
end LiLiuSource101

noncomputable section LiLiuSource102
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

def finiteFunctionalValue {a b : ℝ} (N : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (ψ : HardySpace a b) : ℂ := verticalMellin σ (fun s =>
      (N : ℂ)^s * mellin (fun u => (f u : ℂ)) s * (1+s) * fourierLaplace ψ s)

lemma finite_functional_mellin_coefficient_integrable (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (A B : ℝ)
    (hsupp : Function.support φ ⊆ Icc A B) (σ : ℝ) (hσ0 : 0 < σ) :
    Integrable (fun t : ℝ => (N : ℂ) ^ (line σ t) * mellin (fun u => (φ u : ℂ)) (line σ t) * (1 + line σ t)) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : Continuous (fun t : ℝ => (N : ℂ) ^ (line σ t)) := by
    apply Continuous.const_cpow
    · unfold line
      fun_prop
    · exact Or.inl hNc
  have hbound : ∀ᵐ t : ℝ, ‖(N : ℂ) ^ (line σ t)‖ ≤ Real.rpow N σ := by
    filter_upwards [] with t
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNr]
    simp [line, Real.rpow_eq_pow]
  have hi := (compact_mellin_finite_verticalIntegrable (mellinD φ)
    (mellinD_contDiff_finite 2 hφ) A B (mellinD_support_Icc hsupp) σ hσ0).bdd_mul hc.aestronglyMeasurable hbound
  convert hi using 1
  ext t
  rw [mellinD_transform_finite φ (hφ.of_le (by norm_num)) A B hsupp _ (by simpa [line] using hσ0)]
  dsimp [line]
  ring

lemma finite_functional_double_integrable {a b : ℝ} (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (A B : ℝ)
    (hsupp : Function.support φ ⊆ Icc A B) (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ∈ Ioo a b)
    (ψ : HardySpace a b) :
    Integrable (fun p : ℝ × ℝ =>
      ((N : ℂ) ^ (line σ p.1) * mellin (fun u => (φ u : ℂ)) (line σ p.1) * (1 + line σ p.1)) *
        ψ p.2 * Complex.exp (line σ p.1 * p.2)) := by
  let M : ℝ → ℂ := fun t => (N : ℂ) ^ (line σ t) * mellin (fun u => (φ u : ℂ)) (line σ t) * (1 + line σ t)
  have hA : Integrable M := finite_functional_mellin_coefficient_integrable N hN φ hφ A B hsupp σ hσ0
  have hψ := hardy_weighted_line_integrable hσ ψ
  have he : Continuous (fun p : ℝ × ℝ => Complex.exp (line σ p.1 * p.2)) := by
    unfold line
    fun_prop
  have hm := (hA.aestronglyMeasurable.comp_fst.mul
    (hardySpace_aestronglyMeasurable ψ).comp_snd).mul he.aestronglyMeasurable
  apply (hA.norm.mul_prod hψ.norm).mono' hm
  filter_upwards [] with p
  apply le_of_eq
  simp only [Pi.mul_apply, norm_mul, Complex.norm_exp, line, mul_re, add_re, ofReal_re,
    ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, sub_self, add_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  ring

lemma finiteFunctionalValue_integrable {a : ℝ} (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (A B : ℝ)
    (hsupp : Function.support φ ⊆ Icc A B) (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ∈ Ioo a beta)
    (ψ : HardySpace a beta) :
    Integrable (fun t : ℝ => (N : ℂ) ^ (line σ t) * mellin (fun u => (φ u : ℂ)) (line σ t) *
      (1 + line σ t) * fourierLaplace ψ (line σ t)) := by
  have hF := finite_functional_double_integrable N hN φ hφ A B hsupp σ hσ0 hσ ψ
  have h := hF.integral_prod_left.const_mul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
  convert h using 1
  ext t
  unfold fourierLaplace
  simp only [mul_assoc, integral_const_mul]
  ring

theorem finiteFunctionalValue_density {a : ℝ} (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (A B : ℝ)
    (hsupp : Function.support φ ⊆ Icc A B) (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ∈ Ioo a beta)
    (ψ : HardySpace a beta) :
    finiteFunctionalValue N φ σ ψ = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      ∫ τ : ℝ, ψ τ * (mellinD φ (Real.exp (-τ) / N) : ℂ) := by
  let M : ℝ → ℂ := fun t => (N : ℂ) ^ (line σ t) * mellin (fun u => (φ u : ℂ)) (line σ t) * (1 + line σ t)
  let F : ℝ → ℝ → ℂ := fun t τ => M t * ψ τ * Complex.exp (line σ t * τ)
  let K : ℂ := (2 * (Real.pi : ℂ))⁻¹
  let L : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  have hF : Integrable (Function.uncurry F) := finite_functional_double_integrable N hN φ hφ A B hsupp σ hσ0 hσ ψ
  have hi (τ : ℝ) : K * (∫ t : ℝ, F t τ) =
      ψ τ * (mellinD φ (Real.exp (-τ) / N) : ℂ) := by
    have hNu : 0 < Real.exp (-τ) / N := by positivity
    rw [compact_mellin_finite_inversion (mellinD φ) (mellinD_contDiff_finite 2 hφ)
      A B (mellinD_support_Icc hsupp) σ hσ0 _ hNu]
    unfold verticalMellin
    simp_rw [mellinD_transform_finite φ (hφ.of_le (by norm_num)) A B hsupp
      (line σ _) (by simpa [line] using hσ0)]
    simp_rw [mellin_exponential_kernel N hN τ]
    dsimp [F, M, K]
    simp_rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  calc
    finiteFunctionalValue N φ σ ψ = K * L * ∫ t : ℝ, ∫ τ : ℝ, F t τ := by
      have hinner (t : ℝ) : (∫ τ : ℝ, F t τ) =
          M t * ∫ τ : ℝ, ψ τ * Complex.exp (line σ t * τ) := by
        simp only [F, mul_assoc, integral_const_mul]
      change K * (∫ t : ℝ, M t * (L * ∫ τ : ℝ, ψ τ * Complex.exp (line σ t * τ))) = _
      simp_rw [hinner]
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      ring_nf
    _ = K * L * ∫ τ : ℝ, ∫ t : ℝ, F t τ := by rw [integral_integral_swap hF]
    _ = L * ∫ τ : ℝ, K * (∫ t : ℝ, F t τ) := by rw [integral_const_mul]; ring
    _ = _ := by simp_rw [hi]; rfl

lemma finite_derivativeDensity_hasCompactSupport (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (A B : ℝ) (hA : 0 < A) (hsupp : Function.support φ ⊆ Icc A B) :
    HasCompactSupport (fun τ : ℝ => mellinD φ (Real.exp (-τ)/N)) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -Real.log (B*N)) (b := -Real.log (A*N)))
  intro τ hτ
  have hs := mellinD_support_Icc hsupp hτ
  have hlo := (le_div_iff₀ hNr).1 hs.1
  have hhi := (div_le_iff₀ hNr).1 hs.2
  have hl := Real.log_le_log (mul_pos hA hNr) hlo
  have hr := Real.log_le_log (Real.exp_pos (-τ)) hhi
  rw [Real.log_exp] at hl hr
  constructor <;> linarith

lemma finite_functional_riesz_exists {a : ℝ} (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (A B : ℝ)
    (hA : 0 < A) (hsupp : Function.support φ ⊆ Icc A B) :
    ∃ v : HardySpace a beta, ∀ σ : ℝ, 0 < σ → σ ∈ Ioo a beta → ∀ ψ,
      finiteFunctionalValue N φ σ ψ = paperInner ψ v := by
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  let g : ℝ → ℝ := fun τ => c*mellinD φ (Real.exp (-τ)/N)
  have hg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 hφ).continuous.comp
    fun_prop
  have hgs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport N hN φ A B hA hsupp).mul_left
  refine ⟨weightedTestVector a beta g hg hgs, ?_⟩
  intro σ hσ0 hσ ψ
  rw [weightedTestVector_pairing,finiteFunctionalValue_density N hN φ hφ A B hsupp σ hσ0 hσ]
  dsimp [g,c]
  push_cast
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with τ
  ring

end ConditionalGoldbach
end
end LiLiuSource102

noncomputable section LiLiuSource122
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma gammaQuotient_differentiableAt {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 3 / 2) :
    DifferentiableAt ℂ gammaQuotient s := by
  have ha : 0 < ((3 / 2 - s) / 2).re := by simp; linarith
  have hb : 0 < ((3 / 2 + s) / 2).re := by simp; linarith
  unfold gammaQuotient
  apply DifferentiableAt.div
  · exact (Complex.hasDerivAt_Gamma_of_re_pos ha).differentiableAt.comp s (by fun_prop)
  · exact (Complex.hasDerivAt_Gamma_of_re_pos hb).differentiableAt.comp s (by fun_prop)
  · exact Complex.Gamma_ne_zero_of_re_pos hb

lemma continuedModel_differentiableAt (N : ℕ) (hN : 0 < N) (p : ℂ × ℂ)
    (hp : p ∈ analyticDomain) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => continuedModel N q.1 q.2) p := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs : 0 < (p.1 + p.2).re := by simpa only [add_re] using add_pos hp.1 hp.2.2.1
  have hdD : DifferentiableAt ℂ (densityEulerProduct N) (p.1 + p.2) :=
    (densityEulerProduct_differentiableOn N).differentiableAt (ho.mem_nhds hs)
  have hD : DifferentiableAt ℂ (fun q : ℂ × ℂ => densityEulerProduct N (q.1 + q.2)) p :=
    DifferentiableAt.comp (g := densityEulerProduct N)
      (f := fun q : ℂ × ℂ => q.1 + q.2) p hdD (by fun_prop)
  have hz : 1 - p.1 - p.2 ≠ (1 : ℂ) := by
    intro he
    have hr := congrArg Complex.re he
    simp only [sub_re, one_re] at hr
    simp only [add_re] at hs
    linarith
  have hZ : DifferentiableAt ℂ (fun q : ℂ × ℂ => riemannZeta (1-q.1-q.2)) p :=
    (differentiableAt_riemannZeta hz).comp p (by fun_prop)
  have hG1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => gammaQuotient q.1) p :=
    (gammaQuotient_differentiableAt hp.1 hp.2.1).comp p (by fun_prop)
  have hG2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => gammaQuotient q.2) p :=
    (gammaQuotient_differentiableAt hp.2.2.1 hp.2.2.2).comp p (by fun_prop)
  have hb : (Real.pi : ℂ) / N ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by exact_mod_cast hN.ne')
  have hP : DifferentiableAt ℂ (fun q : ℂ × ℂ => ((Real.pi : ℂ) / N) ^ (q.1 + q.2)) p :=
    (show DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1 + q.2) p from by fun_prop).const_cpow (Or.inl hb)
  unfold continuedModel
  exact ((((hP.const_mul (singularSeries N : ℂ)).mul hD).mul hZ).mul hG1).mul hG2

lemma continuedModel_differentiableOn (N : ℕ) (hN : 0 < N) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => continuedModel N p.1 p.2) analyticDomain :=
  fun p hp => (continuedModel_differentiableAt N hN p hp).differentiableWithinAt

lemma betaModel_eq_continuedModel (N : ℕ) (hN : 0 < N) (s z : ℂ)
    (hd : (s,z) ∈ betaDomain) : betaModel N s z = continuedModel N s z := by
  have hw0 : 0 < (s+z).re := hd.2.2
  have hw1 : (s+z).re < 1 := by simp only [add_re]; linarith [hd.1, hd.2.1]
  have hneg : ∀ n : ℕ, s+z ≠ -(n : ℂ) := by
    intro n he
    have hr := congrArg Complex.re he
    simp at hr
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [add_re] at hw0
    linarith
  have hne : s+z ≠ (1 : ℂ) := by intro he; simp [he] at hw1
  have hzeta := riemannZeta_one_sub hneg hne
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hpow2 : (2 * Real.pi : ℂ)^(-(s+z)) =
      (2 : ℂ)^(-(s+z)) * (Real.pi : ℂ)^(-(s+z)) := by
    simpa using Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-(s+z))
  have hpow : ((Real.pi : ℂ) / N) ^ (s+z) * (2 * Real.pi : ℂ) ^ (-(s+z)) * 2 =
      (N : ℂ)^(-(s+z)) * (2 : ℂ) ^ (1-(s+z)) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
      Complex.div_cpow_ofReal_nonneg Real.pi_pos.le (Nat.cast_nonneg N),
      hpow2,
      Complex.cpow_sub _ _ htwo, Complex.cpow_one]
    simp only [Complex.cpow_neg]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)]
  unfold betaModel continuedDensity continuedModel
  rw [betaKernel_gamma_identity s z hd,
    show 1-s-z = 1-(s+z) by ring, hzeta]
  linear_combination
    -(singularSeries N : ℂ) * densityEulerProduct N (s+z) * riemannZeta (s+z) *
      Gamma (s+z) * Complex.cos (Real.pi*(s+z)/2) * gammaQuotient s * gammaQuotient z * hpow

end ConditionalGoldbach
end
end LiLiuSource122

noncomputable section LiLiuSource123
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma betaIntegral_norm_bound_lower_re {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (u v : ℂ) (hu : p ≤ u.re) (hv : q ≤ v.re) :
    ‖betaIntegral u v‖ ≤
      ∫ t : ℝ in 0..1, ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖ := by
  calc
    ‖betaIntegral u v‖ ≤
        ∫ t : ℝ in 0..1, ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        (Complex.betaIntegral_convergent (hp.trans_le hu) (hq.trans_le hv)).norm
        (Complex.betaIntegral_convergent (by simpa using hp) (by simpa using hq)).norm
      intro t ht
      rw [norm_mul, norm_mul]
      have h1 : 0 < 1 - t := sub_pos.mpr ht.2
      have he : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        Complex.norm_cpow_eq_rpow_re_of_pos h1,
        Complex.norm_cpow_eq_rpow_re_of_pos h1]
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge h1 (by linarith [ht.1]) (by linarith))
        (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg ht.1.le _)

lemma gammaQuotient_norm_beta (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 3 / 2) :
    ‖gammaQuotient s‖ =
      ‖betaIntegral ((3 / 2 - conj s) / 2) (s.re : ℂ)‖ * ‖(Gamma (s.re : ℂ))⁻¹‖ := by
  have hu : 0 < ((3 / 2 - conj s) / 2).re := by simp; linarith
  have hv : 0 < (s.re : ℂ).re := hs
  have he : (3 / 2 - conj s) / 2 + (s.re : ℂ) = (3 / 2 + s) / 2 := by
    apply Complex.ext <;> simp; ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv, he, ← norm_mul]
  have hΓ : Gamma (s.re : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  rw [show Gamma ((3 / 2 - conj s) / 2) * Gamma (s.re : ℂ) /
      Gamma ((3 / 2 + s) / 2) * (Gamma (s.re : ℂ))⁻¹ =
      Gamma ((3 / 2 - conj s) / 2) / Gamma ((3 / 2 + s) / 2) by field_simp]
  rw [gammaQuotient, norm_div, norm_div]
  congr 1
  have hc : (3 / 2 - conj s) / 2 = conj ((3 / 2 - s) / 2) := by simp only [map_div₀, map_sub, map_ofNat]
  rw [hc, Complex.Gamma_conj, Complex.norm_conj]

lemma gammaQuotient_uniform_bound {a b : ℝ} (ha : 0 < a) (hb : b < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖gammaQuotient s‖ ≤ C := by
  let p : ℝ := (3 / 2 - b) / 2
  have hp : 0 < p := by dsimp [p]; linarith
  let A : ℝ := ∫ t : ℝ in 0..1,
    ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((a : ℂ) - 1)‖
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hc : Continuous (fun x : ℝ => (Gamma (x : ℂ))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A * max D 0, mul_nonneg hA (le_max_right _ _), ?_⟩
  intro s hs
  rw [gammaQuotient_norm_beta s (ha.trans_le hs.1) (hs.2.trans_lt hb)]
  apply mul_le_mul
  · apply betaIntegral_norm_bound_lower_re hp ha
    · dsimp [p]
      simp
      linarith [hs.2]
    · exact hs.1
  · exact (hD s.re hs).trans (le_max_left _ _)
  · exact norm_nonneg _
  · exact hA

end ConditionalGoldbach
end
end LiLiuSource123

noncomputable section LiLiuSource124
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate BigOperators
namespace ConditionalGoldbach

lemma logarithm_square_le_quarter_power {n : ℝ} (hn : 1 ≤ n) (t : ℝ) :
    Real.log (n * (|t| + 2)) ^ 2 ≤
      (64 * (2 * n) ^ (1 / 4 : ℝ)) * (1 + |t|) ^ (1 / 4 : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hx : 1 ≤ n * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ n * (|t| + 2))
    (by norm_num : (0 : ℝ) < 1 / 8)
  have hs := (sq_le_sq₀ (Real.log_nonneg hx) (by positivity)).mpr hlog
  have hp : (n * (|t| + 2)) ^ (1 / 4 : ℝ) ≤
      ((2 * n) * (1 + |t|)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t]) (by norm_num)
  have he : ((n * (|t| + 2)) ^ (1 / 8 : ℝ) / (1 / 8)) ^ 2 =
      64 * (n * (|t| + 2)) ^ (1 / 4 : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  rw [he] at hs
  calc
    _ ≤ 64 * (n * (|t| + 2)) ^ (1 / 4 : ℝ) := hs
    _ ≤ 64 * (((2 * n) * (1 + |t|)) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

lemma diagonalSeries_uniform_bound (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, a ≤ w.re → ‖diagonalSeries N w‖ ≤ D := by
  let d : ℕ → ℝ := fun n => if 0 < n ∧ Nat.Coprime n N then
    ‖(mangoldt n : ℂ)^2 / (n : ℂ)^(1+(a : ℂ))‖ else 0
  have hd : Summable d := diagonalSeries_summable N (by simpa using ha)
  refine ⟨∑' n, d n, tsum_nonneg (fun n => by dsimp [d]; split_ifs <;> positivity), ?_⟩
  intro w hw
  have hw0 : 0 < w.re := ha.trans_le hw
  have hs : Summable (fun n : ℕ => if 0 < n ∧ Nat.Coprime n N then
      (mangoldt n : ℂ)^2 / (n : ℂ)^(1+w) else 0) := by
    apply summable_norm_iff.mp
    simpa only [apply_ite norm, norm_zero] using diagonalSeries_summable N hw0
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply Summable.tsum_le_tsum _ hs.norm hd
  intro n
  by_cases hn : 0 < n ∧ Nat.Coprime n N
  · simp only [d, ite_eq_left hn, norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _)
      (Complex.norm_natCast_cpow_pos_of_pos hn.1 _)
    rw [Complex.norm_natCast_cpow_of_pos hn.1, Complex.norm_natCast_cpow_of_pos hn.1]
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hn.1
    · simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith
  · simp [hn, d]

lemma characterKernel_power_bound {a b : ℝ} (N : ℕ) [NeZero N] (L : ℝ) (hL : 0 ≤ L)
    (hlog : ∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖logDerivative χ s‖ ≤ L * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖characterKernel N s (conj z)‖ ≤
        C * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
  let A : ℝ := ‖(2 : ℂ) / N.totient‖
  refine ⟨A * (oddCharacters N).card * L ^ 2, by dsimp [A]; positivity, ?_⟩
  intro s z hs hz
  simp only [characterKernel, Complex.conj_conj, norm_mul]
  calc
    A * ‖∑ χ ∈ oddCharacters N, logDerivative χ s * conj (logDerivative χ z)‖ ≤
        A * ∑ χ ∈ oddCharacters N, ‖logDerivative χ s * conj (logDerivative χ z)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ A * ∑ _χ ∈ oddCharacters N,
        (L * (1 + |s.im|) ^ (1 / 4 : ℝ)) * (L * (1 + |z.im|) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro χ hχ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hlog χ hχ s hs) (hlog χ hχ z hz) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const]; simp only [nsmul_eq_mul]; ring

lemma one_add_line_norm_lower {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (1 + |t|) / 2 ≤ ‖1 + line x t‖ := by
  have hr := Complex.abs_re_le_norm (1 + line x t)
  have hi := Complex.abs_im_le_norm (1 + line x t)
  simp only [line, Complex.add_re, Complex.one_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, add_zero, Complex.add_im, Complex.one_im,
    Complex.mul_im, mul_one, zero_add] at hr hi
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + x)] at hr
  unfold line
  linarith

lemma weightedKernel_power_bound_of_residual {a b : ℝ} (ha : 0 ≤ a)
    (N : ℕ) [NeZero N] (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖residual N s (conj z)‖ ≤
        C * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v t : ℝ,
      ‖weightedKernel N (line x v) (line y t)‖ ^ 2 ≤
        (16 * C ^ 2) * (1 + |v|) ^ (- (3 / 2 : ℝ)) *
          (1 + |t|) ^ (- (3 / 2 : ℝ)) := by
  intro x hx y hy v t
  have hv0 : 0 < 1 + |v| := by positivity
  have ht0 : 0 < 1 + |t| := by positivity
  have hvl := one_add_line_norm_lower (ha.trans hx.1) v
  have htl := one_add_line_norm_lower (ha.trans hy.1) t
  have hR' : ‖residual N (line x v) (conj (line y t))‖ ≤
      C * (1 + |v|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) := by
    simpa [line] using hR (line x v) (line y t) (by simpa [line] using hx) (by simpa [line] using hy)
  have hnorm : ‖weightedKernel N (line x v) (line y t)‖ ≤
      (4 * C) * (1 + |v|) ^ (- (3 / 4 : ℝ)) * (1 + |t|) ^ (- (3 / 4 : ℝ)) := by
    rw [weightedKernel, norm_div, norm_mul]
    have hc : ‖1 + conj (line y t)‖ = ‖1 + line y t‖ := by
      simpa only [map_add, map_one] using Complex.norm_conj (1 + line y t)
    rw [hc]
    calc
      _ ≤ (C * (1 + |v|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)) /
          (((1 + |v|) / 2) * ((1 + |t|) / 2)) :=
        div_le_div₀ (by positivity) hR' (by positivity)
          (mul_le_mul hvl htl (by positivity) (norm_nonneg _))
      _ = _ := by
        have hv : (1 + |v|) ^ (- (3 / 4 : ℝ)) =
            (1 + |v|) ^ (1 / 4 : ℝ) / (1 + |v|) := by
          rw [show - (3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hv0, Real.rpow_one]
        have ht : (1 + |t|) ^ (- (3 / 4 : ℝ)) =
            (1 + |t|) ^ (1 / 4 : ℝ) / (1 + |t|) := by
          rw [show - (3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub ht0, Real.rpow_one]
        rw [hv, ht]
        field_simp; ring
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hp (u : ℝ) (hu : 0 < 1 + |u|) :
      ((1 + |u|) ^ (- (3 / 4 : ℝ))) ^ 2 = (1 + |u|) ^ (- (3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  simpa only [mul_pow, hp v hv0, hp t ht0, show (4 : ℝ)^2 = 16 by norm_num] using hsq

lemma continuedModel_power_bound {a : ℝ} (ha : 0 < a) (_hab : a < beta)
    (N : ℕ) (hN : 4 ≤ N) (Z : ℝ) (hZ : 0 ≤ Z)
    (hζ : ∀ w : ℂ, w.re ∈ Icc (3 / 4) (1 - 2 * a) →
      ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s z : ℂ, s.re ∈ Icc a beta → z.re ∈ Icc a beta →
      ‖continuedModel N s (conj z)‖ ≤
        C * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
  obtain ⟨G, hG, hGamma⟩ := gammaQuotient_uniform_bound ha (by norm_num [beta] : beta < 3 / 2)
  let E : ℝ := Real.exp (∑' p : ℕ, 3 * ‖LSeries.term 1 (1 + ((2 * a : ℝ) : ℂ)) p‖)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hS : 0 ≤ singularSeries N := (singularSeries_pos N).le
  refine ⟨singularSeries N * E * Z * G ^ 2, by positivity, ?_⟩
  intro s z hs hz
  have hw : 2 * a ≤ (s + conj z).re := by simp; linarith [hs.1, hz.1]
  have hEuler : ‖densityEulerProduct N (s + conj z)‖ ≤ E :=
    densityEulerProduct_uniform_bound (by positivity) N hw
  have hpow : ‖((Real.pi : ℂ) / N) ^ (s + conj z)‖ ≤ 1 := by
    have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [show (Real.pi : ℂ) / N = ((Real.pi / (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hn)]
    apply Real.rpow_le_one (by positivity)
    · apply (div_le_one hn).mpr
      have hn4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.pi_lt_four]
    · exact (by positivity : (0 : ℝ) ≤ 2 * a).trans hw
  have hzet : ‖riemannZeta (1 - s - conj z)‖ ≤
      Z * ((1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)) := by
    have hw' : (1 - s - conj z).re ∈ Icc (3 / 4) (1 - 2 * a) := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      constructor <;> dsimp [beta] at hs hz <;> linarith [hs.1, hs.2, hz.1, hz.2]
    apply (hζ _ hw').trans
    apply mul_le_mul_of_nonneg_left _ hZ
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have he : (1 - s - conj z).im = -(s.im - z.im) := by simp; ring
    rw [he, abs_neg]
    have hh := abs_sub s.im z.im
    nlinarith [mul_nonneg (abs_nonneg s.im) (abs_nonneg z.im)]
  have hGammaS := hGamma s hs
  have hGammaZ := hGamma (conj z) (by simpa using hz)
  simp only [continuedModel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
  calc
    singularSeries N * ‖((Real.pi : ℂ) / N) ^ (s + conj z)‖ *
        ‖densityEulerProduct N (s + conj z)‖ * ‖riemannZeta (1 - s - conj z)‖ *
        ‖gammaQuotient s‖ * ‖gammaQuotient (conj z)‖ ≤
      singularSeries N * 1 * E *
        (Z * ((1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ))) * G * G := by
      gcongr
    _ = _ := by ring

lemma residual_power_bound_of_components {a b : ℝ} (ha : 0 < a)
    (N : ℕ) [NeZero N] (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hchar : ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖characterKernel N s (conj z)‖ ≤
        P * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ))
    (hmodel : ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖continuedModel N s (conj z)‖ ≤
        Q * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖residual N s (conj z)‖ ≤
        C * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
  obtain ⟨D, hD, hdiag⟩ := diagonalSeries_uniform_bound N (by positivity : 0 < 2 * a)
  refine ⟨P + D + Q, by positivity, ?_⟩
  intro s z hs hz
  have hS : 1 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  have hT : 1 ≤ (1 + |z.im|) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by norm_num)
  have hd : ‖diagonalSeries N (s + conj z)‖ ≤
      D * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
    apply (hdiag _ (by simp; linarith [hs.1, hz.1])).trans
    calc
      D = D * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ ‖characterKernel N s (conj z)‖ + ‖diagonalSeries N (s + conj z)‖ +
        ‖continuedModel N s (conj z)‖ := by
      unfold residual
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ P * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) +
        D * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) +
        Q * (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := add_le_add (add_le_add (hchar s z hs hz) hd) (hmodel s z hs hz)
    _ = _ := by ring

end ConditionalGoldbach
end
end LiLiuSource124

noncomputable section LiLiuSource125
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def spectralScale (N : ℕ) : ℝ :=
  Real.sqrt (singularSeries N / N) * Real.rpow (Real.log N) (3 / 2)

def spectralComplex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (T : H →L[ℂ] H) (q : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q))

def spectralPartialQuaternion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (T : H →L[ℂ] H) (q : Quaternion ℝ) (k : ℕ) : Quaternion ℝ :=
  (List.range k).foldl (fun z j =>
    z * (1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) • (q * (1 - q)))) 1

def spectralQuaternion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (T : H →L[ℂ] H) (q : Quaternion ℝ) : Quaternion ℝ :=
  if h : ∃ y, Tendsto (spectralPartialQuaternion N T q) atTop (𝓝 y)
  then Classical.choose h else 0

def spectralWidthFromBound (N : ℕ) (M : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - spectralScale N ^ 2 / M ^ 2)) / 2

end ConditionalGoldbach
end
end LiLiuSource125

noncomputable section LiLiuSource126
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorResidualAnalytic {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma conj_nonnegReal_cpow (x : ℝ) (hx : 0 ≤ x) (s : ℂ) :
    conj ((x : ℂ)^s) = (x : ℂ)^(conj s) := by
  simpa using (Complex.conj_cpow (x : ℂ) (conj s)
    (by rw [Complex.arg_ofReal_of_nonneg hx]; exact ne_of_lt Real.pi_pos)).symm

lemma conj_tprod_complex {ι : Type*} (f : ι → ℂ) :
    conj (∏' i, f i) = ∏' i, conj (f i) := by
  exact Function.LeftInverse.map_tprod (g := starRingEnd ℂ) f
    continuous_star continuous_star (fun z => star_star z)

lemma densityEulerProduct_conj (N : ℕ) (w : ℂ) :
    conj (densityEulerProduct N w) = densityEulerProduct N (conj w) := by
  unfold densityEulerProduct
  rw [conj_tprod_complex]
  apply tprod_congr
  intro p
  split_ifs <;> simp [map_add, map_div₀, map_sub, conj_natCast_cpow, map_ofNat]

lemma gammaQuotient_conj (s : ℂ) : conj (gammaQuotient s) = gammaQuotient (conj s) := by
  unfold gammaQuotient
  rw [map_div₀, ← Complex.Gamma_conj, ← Complex.Gamma_conj]
  congr 1 <;> congr 1 <;> simp [map_ofNat]

lemma continuedModel_symmetric (N : ℕ) (s z : ℂ) :
    continuedModel N s z = continuedModel N z s := by
  unfold continuedModel
  rw [add_comm z s, show (1 : ℂ)-z-s = 1-s-z by ring]
  ring

lemma continuedModel_conj (N : ℕ) (s z : ℂ) :
    conj (continuedModel N s z) = continuedModel N (conj s) (conj z) := by
  unfold continuedModel
  simp only [map_mul, densityEulerProduct_conj, gammaQuotient_conj,
    ← riemannZeta_conj, map_sub, map_add, map_one, Complex.conj_ofReal]
  have hc : conj (((Real.pi : ℂ) / N)^(s+z)) =
      ((Real.pi : ℂ)/N)^(conj s+conj z) := by
    simpa using conj_nonnegReal_cpow (Real.pi / N) (by positivity) (s+z)
  rw [hc]

lemma diagonalSeries_conj (N : ℕ) (w : ℂ) :
    conj (diagonalSeries N w) = diagonalSeries N (conj w) := by
  unfold diagonalSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  split_ifs <;> simp [map_div₀, map_pow, conj_natCast_cpow]

lemma residual_symmetric (N : ℕ) [NeZero N] (s z : ℂ) : residual N s z = residual N z s := by
  unfold residual
  rw [characterKernel_symmetric, continuedModel_symmetric, add_comm s z]

lemma residual_conj (N : ℕ) [NeZero N] (s z : ℂ) :
    conj (residual N s z) = residual N (conj s) (conj z) := by
  simp only [residual, map_sub, characterKernel_conjugation, diagonalSeries_conj,
    continuedModel_conj, map_add]

lemma residual_differentiableOn (N : ℕ) [NeZero N] (hN : 0 < N) (hGRH : GRH N) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => residual N p.1 p.2) analyticDomain := by
  have hK := (characterKernel_differentiableOn_of_GRH hGRH).mono
    (show analyticDomain ⊆ {p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re} from
      fun p hp => ⟨hp.1, hp.2.2.1⟩)
  have hD : DifferentiableOn ℂ (fun p : ℂ × ℂ => diagonalSeries N (p.1+p.2)) analyticDomain := by
    intro p hp
    have hs : 0 < (p.1+p.2).re := by simpa only [add_re] using add_pos hp.1 hp.2.2.1
    exact (DifferentiableAt.comp (g := diagonalSeries N)
      (f := fun q : ℂ × ℂ => q.1+q.2) p (diagonalSeries_differentiableAt N hs) (by fun_prop)).differentiableWithinAt
  exact (hK.sub hD).sub (continuedModel_differentiableOn N hN)

end ConditionalGoldbach
end
end LiLiuSource126

noncomputable section LiLiuSource127
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorKernelRegularity {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

lemma analyticDomain_isOpen : IsOpen analyticDomain := by
  unfold analyticDomain
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_fst) (continuous_const (y := (3 / 2 : ℝ)))).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) (Complex.continuous_re.comp continuous_snd)).inter
        (isOpen_lt (Complex.continuous_re.comp continuous_snd) (continuous_const (y := (3 / 2 : ℝ))))))

lemma weightedKernel_hermitian (N : ℕ) [NeZero N] : HermitianKernel (weightedKernel N) := by
  intro s z
  unfold weightedKernel
  rw [map_div₀, map_mul, map_add, map_add, map_one, residual_conj, Complex.conj_conj,
    residual_symmetric]
  congr 1
  ring

lemma weightedKernel_conj_differentiableOn (N : ℕ) [NeZero N] (hN : 0 < N) (hGRH : GRH N) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => weightedKernel N p.1 (conj p.2)) analyticDomain := by
  have hr := residual_differentiableOn N hN hGRH
  intro p hp
  have hs : (1 : ℂ)+p.1 ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at he'
    linarith [hp.1]
  have hz : (1 : ℂ)+p.2 ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at he'
    linarith [hp.2.2.1]
  simp only [weightedKernel, Complex.conj_conj]
  have hd : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ => (1+q.1)*(1+q.2)) analyticDomain p := by fun_prop
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using! (hr p hp).mul (hd.inv (mul_ne_zero hs hz))

lemma large_alpha_pos {N : ℕ} (hlarge : Real.exp 10 < (N : ℝ)) : 0 < alpha N :=
  one_div_pos.mpr (large_parameters hlarge).2.1

lemma large_closed_strip_subset {N : ℕ} (hlarge : Real.exp 10 < (N : ℝ)) :
    {p : ℂ × ℂ | alpha N ≤ p.1.re ∧ p.1.re ≤ beta ∧
      alpha N ≤ p.2.re ∧ p.2.re ≤ beta} ⊆ analyticDomain := by
  intro p hp
  have ha := large_alpha_pos hlarge
  exact ⟨lt_of_lt_of_le ha hp.1, lt_of_le_of_lt hp.2.1 (by norm_num [beta]),
    lt_of_lt_of_le ha hp.2.2.1, lt_of_le_of_lt hp.2.2.2 (by norm_num [beta])⟩

lemma weightedKernel_column_differentiableAt (N : ℕ) [NeZero N] (hN : 0 < N) (hGRH : GRH N)
    (s z : ℂ) (hsz : (s,conj z) ∈ analyticDomain) :
    DifferentiableAt ℂ (fun w => weightedKernel N w z) s := by
  have hj : DifferentiableAt ℂ (fun p : ℂ × ℂ => weightedKernel N p.1 (conj p.2)) (s,conj z) :=
    (weightedKernel_conj_differentiableOn N hN hGRH).differentiableAt
      (analyticDomain_isOpen.mem_nhds hsz)
  simpa only [Function.comp_def, Complex.conj_conj] using
    (DifferentiableAt.comp (g := fun p : ℂ × ℂ => weightedKernel N p.1 (conj p.2))
      (f := fun w : ℂ => (w,conj z)) s hj (by fun_prop))

lemma weightedKernel_closed_column_regular (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (z : ℂ)
    (hz : alpha N ≤ z.re ∧ z.re ≤ beta) :
    DifferentiableOn ℂ (fun s => weightedKernel N s z) (strip (alpha N) beta) ∧
    ContinuousOn (fun s => weightedKernel N s z) {s | alpha N ≤ s.re ∧ s.re ≤ beta} := by
  have hpos : 0 < N := by have := (large_parameters hlarge).1; omega
  have hd (s : ℂ) (hs : alpha N ≤ s.re ∧ s.re ≤ beta) :
      DifferentiableAt ℂ (fun w => weightedKernel N w z) s :=
    weightedKernel_column_differentiableAt N hpos hGRH s z
      (large_closed_strip_subset hlarge ⟨hs.1, hs.2, hz.1, hz.2⟩)
  refine ⟨fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt,
    fun s hs => (hd s hs).continuousAt.continuousWithinAt⟩

end ConditionalGoldbach
end
end LiLiuSource127

noncomputable section LiLiuSource128
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma fourierLaplace_integrable {a b : ℝ} (ψ : HardySpace a b) {s : ℂ}
    (hs : s ∈ strip a b) : Integrable (fun τ : ℝ => ψ τ * Complex.exp (s * τ)) := by
  have hm : AEStronglyMeasurable (fun τ : ℝ => ψ τ * Complex.exp (s * τ)) volume :=
    (hardySpace_aestronglyMeasurable ψ).mul (by fun_prop :
      Continuous (fun τ : ℝ => Complex.exp (s * τ))).aestronglyMeasurable
  apply (hardy_weighted_line_integrable hs ψ).norm.mono' hm
  filter_upwards [] with τ
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (mul_comm _ _)

lemma fourierLaplace_add {a b : ℝ} (ψ χ : HardySpace a b) {s : ℂ}
    (hs : s ∈ strip a b) :
    fourierLaplace (ψ + χ) s = fourierLaplace ψ s + fourierLaplace χ s := by
  unfold fourierLaplace
  rw [← mul_add, ← integral_add (fourierLaplace_integrable ψ hs) (fourierLaplace_integrable χ hs)]
  congr 1
  apply integral_congr_ae
  filter_upwards [(volume_absolutelyContinuous_hardyMeasure a b).ae_eq (Lp.coeFn_add ψ χ)] with τ ht
  simp only [ht, Pi.add_apply, add_mul]

lemma fourierLaplace_smul {a b : ℝ} (c : ℂ) (ψ : HardySpace a b) {s : ℂ}
    (_hs : s ∈ strip a b) : fourierLaplace (c • ψ) s = c * fourierLaplace ψ s := by
  unfold fourierLaplace
  calc
    _ = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, c * (ψ τ * Complex.exp (s * τ)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [(volume_absolutelyContinuous_hardyMeasure a b).ae_eq (Lp.coeFn_smul c ψ)] with τ ht
      simp only [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by rw [integral_const_mul]; ring

lemma boundaryTraces_spec {a b : ℝ} (hab : a < b) (ψ : HardySpace a b) :
    IsBoundaryTrace hab ψ (boundaryTraces hab ψ).1 (boundaryTraces hab ψ).2 :=
  Classical.choose_spec (boundaryTraces_exist hab ψ)

lemma boundaryTraces_norm_sq {a b : ℝ} (hab : a < b) (ψ : HardySpace a b) :
    ‖ψ‖ ^ 2 = ‖(boundaryTraces hab ψ).1‖ ^ 2 + ‖(boundaryTraces hab ψ).2‖ ^ 2 := by
  have h := boundaryTraces_spec hab ψ
  exact hardy_boundary_norm_of_traces hab ψ _ _ h.1 h.2

lemma interiorLine_add {a b : ℝ} (hab : a < b) (ψ χ : HardySpace a b)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    interiorLine hab (ψ + χ) x hx = interiorLine hab ψ x hx + interiorLine hab χ x hx := by
  apply Lp.ext
  filter_upwards [(interiorLine_memLp hab hx (ψ + χ)).coeFn_toLp,
    (interiorLine_memLp hab hx ψ).coeFn_toLp, (interiorLine_memLp hab hx χ).coeFn_toLp,
    Lp.coeFn_add (interiorLine hab ψ x hx) (interiorLine hab χ x hx)] with t ht htψ htχ htadd
  change ((interiorLine_memLp hab hx (ψ + χ)).toLp _) t = _
  rw [ht, htadd]
  change fourierLaplace (ψ + χ) (line x t) =
    ((interiorLine_memLp hab hx ψ).toLp _) t + ((interiorLine_memLp hab hx χ).toLp _) t
  rw [htψ, htχ]
  exact fourierLaplace_add ψ χ (by simpa only [strip, Set.mem_ofPred_eq, Set.mem_Ioo, line, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hx)

lemma interiorLine_smul {a b : ℝ} (hab : a < b) (c : ℂ) (ψ : HardySpace a b)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    interiorLine hab (c • ψ) x hx = c • interiorLine hab ψ x hx := by
  apply Lp.ext
  filter_upwards [(interiorLine_memLp hab hx (c • ψ)).coeFn_toLp,
    (interiorLine_memLp hab hx ψ).coeFn_toLp, Lp.coeFn_smul c (interiorLine hab ψ x hx)] with t ht htψ htadd
  change ((interiorLine_memLp hab hx (c • ψ)).toLp _) t = _
  rw [ht, htadd]
  change fourierLaplace (c • ψ) (line x t) = c * ((interiorLine_memLp hab hx ψ).toLp _) t
  rw [htψ]
  exact fourierLaplace_smul c ψ (by simpa only [strip, Set.mem_ofPred_eq, Set.mem_Ioo, line, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hx)

lemma boundaryTraces_unique {a b : ℝ} (hab : a < b) (ψ : HardySpace a b)
    (p q : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))
    (hp : IsBoundaryTrace hab ψ p.1 p.2) (hq : IsBoundaryTrace hab ψ q.1 q.2) : p = q := by
  have : NeBot (comap (Subtype.val : Ioo a b → ℝ) (nhdsWithin a (Ioo a b))) :=
    (left_nhdsWithin_Ioo_neBot hab).comap_of_range_mem
      (by simpa only [Subtype.range_coe] using (self_mem_nhdsWithin : Ioo a b ∈ nhdsWithin a (Ioo a b)))
  have : NeBot (comap (Subtype.val : Ioo a b → ℝ) (nhdsWithin b (Ioo a b))) :=
    (right_nhdsWithin_Ioo_neBot hab).comap_of_range_mem
      (by simpa only [Subtype.range_coe] using (self_mem_nhdsWithin : Ioo a b ∈ nhdsWithin b (Ioo a b)))
  exact Prod.ext (tendsto_nhds_unique hp.1 hq.1) (tendsto_nhds_unique hp.2 hq.2)

lemma boundaryTraces_add {a b : ℝ} (hab : a < b) (ψ χ : HardySpace a b) :
    boundaryTraces hab (ψ + χ) = boundaryTraces hab ψ + boundaryTraces hab χ := by
  apply boundaryTraces_unique hab (ψ + χ) _ _ (boundaryTraces_spec hab (ψ + χ))
  constructor
  · simpa only [← interiorLine_add, Prod.fst_add] using
      (boundaryTraces_spec hab ψ).1.add (boundaryTraces_spec hab χ).1
  · simpa only [← interiorLine_add, Prod.snd_add] using
      (boundaryTraces_spec hab ψ).2.add (boundaryTraces_spec hab χ).2

lemma boundaryTraces_smul {a b : ℝ} (hab : a < b) (c : ℂ) (ψ : HardySpace a b) :
    boundaryTraces hab (c • ψ) = c • boundaryTraces hab ψ := by
  apply boundaryTraces_unique hab (c • ψ) _ _ (boundaryTraces_spec hab (c • ψ))
  constructor
  · simpa only [← interiorLine_smul, Prod.smul_fst] using
      (boundaryTraces_spec hab ψ).1.const_smul c
  · simpa only [← interiorLine_smul, Prod.smul_snd] using
      (boundaryTraces_spec hab ψ).2.const_smul c

def hardyTraceIsometry {a b : ℝ} (hab : a < b) :
    HardySpace a b →ₗᵢ[ℂ] WithLp 2
      (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) where
  toFun ψ := WithLp.toLp 2 (boundaryTraces hab ψ)
  map_add' ψ χ := by simp only [boundaryTraces_add, WithLp.toLp_add]
  map_smul' c ψ := by simp only [boundaryTraces_smul, WithLp.toLp_smul, RingHom.id_apply]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (boundaryTraces_norm_sq hab ψ).symm

theorem lemma_5_2_boundary_inner (a b : ℝ) (hab : a < b) (h g : HardySpace a b) :
    paperInner h g =
      (∫ t : ℝ, (boundaryTraces hab h).1 t * conj ((boundaryTraces hab g).1 t)) +
      ∫ t : ℝ, (boundaryTraces hab h).2 t * conj ((boundaryTraces hab g).2 t) := by
  have hi := (hardyTraceIsometry hab).inner_map_map g h
  change inner ℂ (WithLp.toLp 2 (boundaryTraces hab g))
    (WithLp.toLp 2 (boundaryTraces hab h)) = inner ℂ g h at hi
  simp only [WithLp.prod_inner_apply] at hi
  rw [paperInner, ← hi, L2.inner_def, L2.inner_def]
  congr 1

lemma fourierLaplace_injective_strip {a b : ℝ} (hab : a < b) (ψ χ : HardySpace a b)
    (h : ∀ s ∈ strip a b, fourierLaplace ψ s = fourierLaplace χ s) : ψ = χ := by
  have hi : (fun x : Ioo a b => interiorLine hab ψ x x.property) =
      (fun x : Ioo a b => interiorLine hab χ x x.property) := by
    funext x
    apply Lp.ext
    filter_upwards [(interiorLine_memLp hab x.property ψ).coeFn_toLp,
      (interiorLine_memLp hab x.property χ).coeFn_toLp] with t ht ht'
    change ((interiorLine_memLp hab x.property ψ).toLp _) t =
      ((interiorLine_memLp hab x.property χ).toLp _) t
    rw [ht, ht']
    apply h
    simpa only [strip, Set.mem_ofPred_eq, Set.mem_Ioo, line, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using x.property
  have hc := boundaryTraces_spec hab χ
  change Tendsto _ _ _ ∧ Tendsto _ _ _ at hc
  rw [← hi] at hc
  have hb := boundaryTraces_unique hab ψ _ _ (boundaryTraces_spec hab ψ) hc
  apply (hardyTraceIsometry hab).injective
  change WithLp.toLp 2 (boundaryTraces hab ψ) = WithLp.toLp 2 (boundaryTraces hab χ)
  rw [hb]

end ConditionalGoldbach
end
end LiLiuSource128

noncomputable section LiLiuSource130
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
open scoped Topology
namespace ConditionalGoldbach

lemma l2_norm_sq_integral {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma classical_fourier_norm_sq_integral {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  calc
    _ = ∫ t : ℝ, ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) t‖ ^ 2 :=
      integral_congr_ae ((classical_fourier_eq_L2_ae hf hf2).fun_comp (fun z : ℂ => ‖z‖ ^ 2))
    _ = ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := (l2_norm_sq_integral _).symm
    _ = ‖hf2.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ t : ℝ, ‖(hf2.toLp f) t‖ ^ 2 := l2_norm_sq_integral _
    _ = _ := integral_congr_ae (hf2.coeFn_toLp.fun_comp (fun z : ℂ => ‖z‖ ^ 2))

end ConditionalGoldbach
end
end LiLiuSource130

noncomputable section LiLiuSource131
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma hardy_evaluation_quotient_le (a b x c τ : ℝ) (hc : c = a ∨ c = b) :
    Real.exp (2 * x * τ) / hardyWeight a b τ ≤ Real.exp (2 * (x - c) * τ) := by
  apply (div_le_iff₀ (hardyWeight_pos a b τ)).mpr
  have he : Real.exp (2 * x * τ) =
      Real.exp (2 * (x - c) * τ) * Real.exp (2 * c * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases hc with rfl | rfl
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma hardy_evaluation_quotient_integrable {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Integrable (fun τ : ℝ => Real.exp (2 * x * τ) / hardyWeight a b τ) := by
  have hm : Continuous (fun τ : ℝ => Real.exp (2 * x * τ) / hardyWeight a b τ) :=
    (by fun_prop : Continuous (fun τ : ℝ => Real.exp (2 * x * τ))).div (hardyWeight_continuous a b) (fun τ => (hardyWeight_pos a b τ).ne')
  have hl : IntegrableOn (fun τ : ℝ => Real.exp (2 * x * τ) / hardyWeight a b τ) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (show 0 < 2 * (x - a) by linarith [hx.1]) 0).mono'
      hm.aestronglyMeasurable
    filter_upwards [] with τ
    simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hardyWeight_pos a b τ))]
      using hardy_evaluation_quotient_le a b x a τ (Or.inl rfl)
  have hr : IntegrableOn (fun τ : ℝ => Real.exp (2 * x * τ) / hardyWeight a b τ) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (show 2 * (x - b) < 0 by linarith [hx.2]) 0).mono'
      hm.aestronglyMeasurable
    filter_upwards [] with τ
    simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hardyWeight_pos a b τ))]
      using hardy_evaluation_quotient_le a b x b τ (Or.inr rfl)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr

def hardyEvaluationDensity (a b : ℝ) (s : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (conj s * τ) / (hardyWeight a b τ : ℂ)

lemma hardyEvaluationDensity_continuous (a b : ℝ) (s : ℂ) :
    Continuous (hardyEvaluationDensity a b s) := by
  unfold hardyEvaluationDensity
  apply (by fun_prop : Continuous (fun τ : ℝ => Complex.exp (conj s * τ))).div
    (Complex.continuous_ofReal.comp (hardyWeight_continuous a b))
  intro τ
  exact Complex.ofReal_ne_zero.mpr (hardyWeight_pos a b τ).ne'

lemma hardyEvaluationDensity_weighted_norm_sq (a b : ℝ) (s : ℂ) (τ : ℝ) :
    ‖hardyEvaluationDensity a b s τ‖ ^ 2 * hardyWeight a b τ =
      Real.exp (2 * s.re * τ) / hardyWeight a b τ := by
  simp only [hardyEvaluationDensity, norm_div, Complex.norm_exp, Complex.mul_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hardyWeight_pos a b τ), div_pow]
  rw [← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * (s.re * τ) = 2 * s.re * τ by ring]
  field_simp

lemma hardyEvaluationDensity_memLp {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b) :
    MemLp (hardyEvaluationDensity a b s) 2 (hardyMeasure a b) := by
  apply (memLp_two_iff_integrable_sq_norm (hardyEvaluationDensity_continuous a b s).aestronglyMeasurable).mpr
  change Integrable _ (volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))
  rw [integrable_withDensity_iff (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le, smul_eq_mul,
    mul_comm (hardyWeight a b _) _, hardyEvaluationDensity_weighted_norm_sq] using
    hardy_evaluation_quotient_integrable hs

lemma hardyEvaluationDensity_pairing {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b)
    (ψ : HardySpace a b) :
    paperInner ψ ((hardyEvaluationDensity_memLp hs).toLp _) =
      ∫ τ : ℝ, ψ τ * Complex.exp (s * τ) := by
  unfold paperInner
  rw [L2.inner_def]
  calc
    (∫ τ : ℝ, inner ℂ (((hardyEvaluationDensity_memLp hs).toLp _) τ) (ψ τ)
      ∂hardyMeasure a b) =
        ∫ τ : ℝ, ψ τ * (Complex.exp (s * τ) / (hardyWeight a b τ : ℂ)) ∂hardyMeasure a b := by
      apply integral_congr_ae
      filter_upwards [(hardyEvaluationDensity_memLp hs).coeFn_toLp] with τ hτ
      rw [hτ]
      simp only [RCLike.inner_apply, hardyEvaluationDensity, map_div₀, ← Complex.exp_conj,
        map_mul, Complex.conj_conj, Complex.conj_ofReal]
    _ = _ := by
      change (∫ τ : ℝ, ψ τ * (Complex.exp (s * τ) / (hardyWeight a b τ : ℂ))
        ∂(volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (hardyWeight_continuous a b).measurable.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [] with τ
      simp only [ENNReal.toReal_ofReal (hardyWeight_pos a b τ).le, Complex.real_smul]
      have hw : (hardyWeight a b τ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hardyWeight_pos a b τ).ne'
      field_simp

lemma evaluationVector_exists {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b) :
    ∃ v : HardySpace a b, ∀ ψ, fourierLaplace ψ s = paperInner ψ v := by
  refine ⟨(Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (hardyEvaluationDensity_memLp hs).toLp _, ?_⟩
  intro ψ
  rw [paperInner, inner_smul_left]
  change _ = _ * paperInner ψ ((hardyEvaluationDensity_memLp hs).toLp _)
  rw [hardyEvaluationDensity_pairing hs]
  simp only [map_inv₀, Complex.conj_ofReal, fourierLaplace]

lemma evaluationVector_spec {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b)
    (ψ : HardySpace a b) : fourierLaplace ψ s = paperInner ψ (evaluationVector s) := by
  have h := evaluationVector_exists hs
  unfold evaluationVector
  rw [dite_eq_left h]
  exact Classical.choose_spec h ψ

end ConditionalGoldbach
end
end LiLiuSource131

noncomputable section LiLiuSource133
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma rawHardy_line_continuous {a b : ℝ} {f : ℂ → ℂ} (hf : IsRawHardy a b f)
    {x : ℝ} (hx : x ∈ Ioo a b) : Continuous (fun t : ℝ => f (line x t)) := by
  apply hf.1.continuousOn.comp_continuous (by unfold line; fun_prop)
  intro t
  simpa only [strip, Set.mem_ofPred_eq, line, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero, Set.mem_Ioo] using hx

lemma rawHardy_line_integral_bound_of_ne_midpoint {a b C : ℝ} (_hab : a < b)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip a b))
    (hC : ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 →
      Integrable (fun t : ℝ => ‖f (line (a + ε) t)‖ ^ 2 + ‖f (line (b - ε) t)‖ ^ 2) ∧
      (∫ t : ℝ, ‖f (line (a + ε) t)‖ ^ 2 + ‖f (line (b - ε) t)‖ ^ 2) ≤ C)
    {x : ℝ} (hx : x ∈ Ioo a b) (hxm : x ≠ (a + b) / 2) :
    Integrable (fun t : ℝ => ‖f (line x t)‖ ^ 2) ∧
      (∫ t : ℝ, ‖f (line x t)‖ ^ 2) ≤ C := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ‖f (line x t)‖ ^ 2) volume :=
    ((rawHardy_line_continuous ⟨hf, ⟨C, hC⟩⟩ hx).norm.pow 2).aestronglyMeasurable
  by_cases hleft : x < (a + b) / 2
  · obtain ⟨hi, hb⟩ := hC (x - a) (sub_pos.mpr hx.1) (by linarith)
    have hxa : a + (x - a) = x := by ring
    rw [hxa] at hi hb
    have hil : Integrable (fun t : ℝ => ‖f (line x t)‖ ^ 2) := by
      apply hi.mono' hmeas
      filter_upwards [] with t
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖f (line x t)‖))] using
        (le_add_of_nonneg_right (sq_nonneg (‖f (line (b - (x - a)) t)‖)))
    exact ⟨hil, (integral_mono hil hi (fun t => le_add_of_nonneg_right (sq_nonneg _))).trans hb⟩
  · obtain ⟨hi, hb⟩ := hC (b - x) (sub_pos.mpr hx.2) (by
      have : (a + b) / 2 < x := lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hxm)
      linarith)
    have hxb : b - (b - x) = x := by ring
    rw [hxb] at hi hb
    have hil : Integrable (fun t : ℝ => ‖f (line x t)‖ ^ 2) := by
      apply hi.mono' hmeas
      filter_upwards [] with t
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖f (line x t)‖))] using
        (le_add_of_nonneg_left (sq_nonneg (‖f (line (a + (b - x)) t)‖)))
    exact ⟨hil, (integral_mono hil hi (fun t => le_add_of_nonneg_left (sq_nonneg _))).trans hb⟩

lemma nonnegative_integral_bound_of_tendsto {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ n, Integrable (F n)) (hFpos : ∀ n t, 0 ≤ F n t)
    (hbound : ∀ n, ∫ t, F n t ≤ C) (hg : AEStronglyMeasurable g volume)
    (hgpos : ∀ t, 0 ≤ g t) (hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (g t))) :
    Integrable g ∧ (∫ t, g t) ≤ C := by
  have hFnorm : ∀ n, eLpNorm (F n) 1 volume ≤ ENNReal.ofReal C := by
    intro n
    rw [(memLp_one_iff_integrable.mpr (hF n)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simpa only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (hFpos n _)] using ENNReal.ofReal_le_ofReal (hbound n)
  have hnorm := Lp.eLpNorm_le_of_ae_tendsto (p := 1) (Eventually.of_forall hFnorm)
    (fun n => (hF n).aestronglyMeasurable) hg (Eventually.of_forall hlim)
  have hgi : Integrable g := memLp_one_iff_integrable.mp
    (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top)
  refine ⟨hgi, ?_⟩
  rw [(memLp_one_iff_integrable.mpr hgi).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hnorm
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (hgpos _)] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hnorm

lemma rawHardy_uniform_line_bound {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo a b,
      Integrable (fun t : ℝ => ‖f (line x t)‖ ^ 2) ∧
        (∫ t : ℝ, ‖f (line x t)‖ ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  have hCpos : 0 ≤ C := by
    have h := (hC ((b - a) / 4) (by linarith) (by linarith)).2
    exact (integral_nonneg (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans h
  refine ⟨C, hCpos, ?_⟩
  intro x hx
  by_cases hxm : x = (a + b) / 2
  · subst x
    let xseq : ℕ → ℝ := fun n => (a + b) / 2 - (b - a) / (n + 4)
    have hseq : ∀ n, xseq n ∈ Ioo a b ∧ xseq n ≠ (a + b) / 2 := by
      intro n
      have hn : (4 : ℝ) ≤ n + 4 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hnpos : (0 : ℝ) < n + 4 := by positivity
      have hepos : 0 < (b - a) / (n + 4) := div_pos (sub_pos.mpr hab) hnpos
      have hele : (b - a) / (n + 4) ≤ (b - a) / 4 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) hn
      dsimp [xseq]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hseqLim : Tendsto xseq atTop (𝓝 ((a + b) / 2)) := by
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
        tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub (hn.const_div_atTop (b - a))
    have hfi := fun n => rawHardy_line_integral_bound_of_ne_midpoint hab f hf.1 hC
      (hseq n).1 (hseq n).2
    apply nonnegative_integral_bound_of_tendsto (F := fun n t => ‖f (line (xseq n) t)‖ ^ 2)
      hCpos (fun n => (hfi n).1) (fun n t => sq_nonneg _) (fun n => (hfi n).2)
      ((rawHardy_line_continuous hf hx).norm.pow 2).aestronglyMeasurable (fun t => sq_nonneg _)
    intro t
    have hs : line ((a + b) / 2) t ∈ strip a b := by
      simpa only [strip, Set.mem_ofPred_eq, line, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Set.mem_Ioo] using hx
    have hopen : IsOpen (strip a b) := isOpen_Ioo.preimage Complex.continuous_re
    have hc : ContinuousAt f (line ((a + b) / 2) t) :=
      hf.1.continuousOn.continuousAt (hopen.mem_nhds hs)
    have hline : Tendsto (fun n => line (xseq n) t) atTop (𝓝 (line ((a + b) / 2) t)) := by
      exact (show Continuous (fun x : ℝ => line x t) by unfold line; fun_prop).continuousAt.tendsto.comp hseqLim
    exact ((hc.tendsto.comp hline).norm).pow 2
  · exact rawHardy_line_integral_bound_of_ne_midpoint hab f hf.1 hC hx hxm

lemma rawHardy_line_memLp {a b : ℝ} (hab : a < b) {f : ℂ → ℂ} (hf : IsRawHardy a b f)
    {x : ℝ} (hx : x ∈ Ioo a b) : MemLp (fun t : ℝ => f (line x t)) 2 volume := by
  obtain ⟨C, hC, hbound⟩ := rawHardy_uniform_line_bound hab hf
  exact (memLp_two_iff_integrable_sq_norm (rawHardy_line_continuous hf hx).aestronglyMeasurable).mpr
    (hbound x hx).1

end ConditionalGoldbach
end
end LiLiuSource133

noncomputable section LiLiuSource134
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma integrable_exists_sequence_norm_zero {g : ℝ → ℂ} (hg : Integrable g) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => ‖g (t n)‖) atTop (𝓝 0) := by
  have he : ∀ n : ℕ, ∃ t : ℝ, n < t ∧ ‖g t‖ < 1 / (n + 1) := by
    intro n
    by_contra hn
    push Not at hn
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hs : Ioi (n : ℝ) ⊆ {t | 1 / (n + 1 : ℝ) ≤ ‖g t‖} := fun t ht => hn t ht
    have hlt := lt_of_le_of_lt (measure_mono hs) (hg.measure_norm_ge_lt_top hpos)
    simp only [Real.volume_Ioi, lt_self_iff_false] at hlt
  choose t ht hnorm using he
  refine ⟨t, tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop, ?_⟩
  have hlim : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hnorm n).le) hlim

lemma integrable_exists_sequence_both_ends_zero {g : ℝ → ℂ} (hg : Integrable g) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => g (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => g (-t n)) atTop (𝓝 0) := by
  have hneg : Integrable (fun t : ℝ => g (-t)) := by
    simpa only [neg_one_mul] using
      (integrable_comp_mul_left_iff g (by norm_num : (-1 : ℝ) ≠ 0)).mpr hg
  let G : ℝ → ℂ := fun t => ((‖g t‖ + ‖g (-t)‖ : ℝ) : ℂ)
  have hG : Integrable G := (hg.norm.add hneg.norm).ofReal
  obtain ⟨t, ht, hGt⟩ := integrable_exists_sequence_norm_zero hG
  have hGnorm : ∀ u, ‖G u‖ = ‖g u‖ + ‖g (-u)‖ := by
    intro u
    simp only [G, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [hGnorm] at hGt
  refine ⟨t, ht, ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_add_of_nonneg_right (norm_nonneg _)) hGt
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_add_of_nonneg_left (norm_nonneg _)) hGt

lemma holomorphic_vertical_integral_eq {a b x y : ℝ} (hxy : x ≤ y)
    (hx : a < x) (hy : y < b) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (strip a b))
    (hIx : Integrable (fun t : ℝ => F (line x t)))
    (hIy : Integrable (fun t : ℝ => F (line y t)))
    (hH : Integrable (fun t : ℝ => ∫ u in x..y, F (line u t))) :
    (∫ t : ℝ, F (line x t)) = ∫ t : ℝ, F (line y t) := by
  obtain ⟨t, ht, htop, hbot⟩ := integrable_exists_sequence_both_ends_zero hH
  have hrect : ∀ n, (∫ u in x..y, F (line u (-t n))) -
      (∫ u in x..y, F (line u (t n))) +
      Complex.I * (∫ v in -t n..t n, F (line y v)) -
      Complex.I * (∫ v in -t n..t n, F (line x v)) = 0 := by
    intro n
    have hd : DifferentiableOn ℂ F
        (uIcc (line x (-t n)).re (line y (t n)).re ×ℂ
          uIcc (line x (-t n)).im (line y (t n)).im) := by
      apply hF.mono
      intro z hz
      have hre : z.re ∈ Icc x y := by
        simpa only [line, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, uIcc_of_le hxy, Set.mem_preimage]
          using hz.1
      exact ⟨hx.trans_le hre.1, hre.2.trans_lt hy⟩
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (line x (-t n)) (line y (t n)) hd
    simpa only [line, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add, smul_eq_mul] using h
  have hneg : Tendsto (fun n => -t n) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hL := ((hbot.sub htop).add
    ((intervalIntegral_tendsto_integral hIy hneg ht).const_mul Complex.I)).sub
      ((intervalIntegral_tendsto_integral hIx hneg ht).const_mul Complex.I)
  have he : Complex.I * (∫ v : ℝ, F (line y v)) -
      Complex.I * (∫ v : ℝ, F (line x v)) = 0 := by
    have hzero : Tendsto (fun n => (∫ u in x..y, F (line u (-t n))) -
        (∫ u in x..y, F (line u (t n))) +
        Complex.I * (∫ v in -t n..t n, F (line y v)) -
        Complex.I * (∫ v in -t n..t n, F (line x v))) atTop (𝓝 0) := by
      simpa only [hrect] using tendsto_const_nhds (x := (0 : ℂ)) (f := atTop)
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hL hzero
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp he)).symm

end ConditionalGoldbach
end
end LiLiuSource134

noncomputable section LiLiuSource135
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma rawHardy_slab_continuousOn {a b x y : ℝ} {f : ℂ → ℂ} (hf : IsRawHardy a b f)
    (hx : a < x) (hy : y < b) :
    ContinuousOn (fun p : ℝ × ℝ => f (line p.1 p.2)) (Icc x y ×ˢ univ) := by
  apply hf.1.continuousOn.comp (by unfold line; fun_prop)
  intro p hp
  change a < (line p.1 p.2).re ∧ (line p.1 p.2).re < b
  simp only [line, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨hx.trans_le hp.1.1, hp.1.2.trans_lt hy⟩

lemma rawHardy_slab_memLp {a b x y : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : a < x) (hy : y < b) :
    MemLp (fun p : ℝ × ℝ => f (line p.1 p.2)) 2
      ((volume.restrict (Icc x y)).prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => f (line p.1 p.2))
      ((volume.restrict (Icc x y)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (rawHardy_slab_continuousOn hf hx hy).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  obtain ⟨C, hC, hbound⟩ := rawHardy_uniform_line_bound hab hf
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (hbound u ⟨hx.trans_le hu.1, hu.2.trans_lt hy⟩).1
  · apply Integrable.of_bound (hm.norm.pow 2).norm.integral_prod_right' C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hnonneg : 0 ≤ ∫ t : ℝ, ‖f (line u t)‖ ^ 2 := integral_nonneg (fun t => sq_nonneg _)
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_sq, abs_of_nonneg hnonneg] using
      (hbound u ⟨hx.trans_le hu.1, hu.2.trans_lt hy⟩).2

lemma gaussian_real_memLp {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun t : ℝ => Real.exp (-ε * t ^ 2)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop :
    Continuous (fun t : ℝ => Real.exp (-ε * t ^ 2))).aestronglyMeasurable).mpr
  have h := integrable_exp_neg_mul_sq (show 0 < 2 * ε by positivity)
  convert h using 1
  funext t
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1
  ring

def hardyGaussian (f : ℂ → ℂ) (ε τ : ℝ) (s : ℂ) : ℂ :=
  f s * Complex.exp ((ε : ℂ) * s ^ 2 - (τ : ℂ) * s)

lemma hardyGaussian_line_norm (f : ℂ → ℂ) (ε τ x t : ℝ) :
    ‖hardyGaussian f ε τ (line x t)‖ =
      Real.exp (ε * x ^ 2 - τ * x) * (‖f (line x t)‖ * Real.exp (-ε * t ^ 2)) := by
  simp only [hardyGaussian, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : (line x t ^ 2).re = x ^ 2 - t ^ 2 := by
    simp only [pow_two, Complex.mul_re, line, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rw [hre]
  simp only [line, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma hardyGaussian_line_integrable {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) (τ : ℝ) :
    Integrable (fun t : ℝ => hardyGaussian f ε τ (line x t)) := by
  have hi := ((rawHardy_line_memLp hab hf hx).norm.integrable_mul (gaussian_real_memLp hε)).const_mul
    (Real.exp (ε * x ^ 2 - τ * x))
  apply hi.mono' ((rawHardy_line_continuous hf hx).mul
    (by unfold line; fun_prop : Continuous (fun t : ℝ => Complex.exp
      ((ε : ℂ) * line x t ^ 2 - (τ : ℂ) * line x t)))).aestronglyMeasurable
  filter_upwards [] with t
  exact le_of_eq (hardyGaussian_line_norm f ε τ x t)

set_option maxHeartbeats 1600000 in
lemma hardyGaussian_slab_integrable {a b x y ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : a < x) (hy : y < b) (hε : 0 < ε) (τ : ℝ) :
    Integrable (fun p : ℝ × ℝ => hardyGaussian f ε τ (line p.1 p.2))
      ((volume.restrict (Icc x y)).prod volume) := by
  have hl : Continuous (fun p : ℝ × ℝ => line p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hfactor : Continuous (fun p : ℝ × ℝ =>
      Complex.exp ((ε : ℂ) * (line p.1 p.2) ^ 2 - (τ : ℂ) * line p.1 p.2)) :=
    Complex.continuous_exp.comp (((continuous_const (y := (ε : ℂ))).mul (hl.pow 2)).sub
      ((continuous_const (y := (τ : ℂ))).mul hl))
  have hcont : ContinuousOn (fun p : ℝ × ℝ => hardyGaussian f ε τ (line p.1 p.2))
      (Icc x y ×ˢ univ) := (rawHardy_slab_continuousOn hf hx hy).mul hfactor.continuousOn
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => hardyGaussian f ε τ (line p.1 p.2))
      ((volume.restrict (Icc x y)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hcont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u : ℝ => Real.exp (ε * u ^ 2 - τ * u)) (Icc x y) by fun_prop)
  have hi := ((rawHardy_slab_memLp hab hf hx hy).norm.integrable_mul
    ((gaussian_real_memLp hε).comp_snd (volume.restrict (Icc x y)))).const_mul B
  apply hi.mono' hm
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc x y)).prod volume), p.1 ∈ Icc x y := by
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact hp.1
  filter_upwards [hae] with p hp
  rw [hardyGaussian_line_norm]
  exact mul_le_mul_of_nonneg_right (hB ⟨p.1, hp, rfl⟩)
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

lemma hardyGaussian_horizontal_integrable {a b x y ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hxy : x ≤ y) (hx : a < x) (hy : y < b)
    (hε : 0 < ε) (τ : ℝ) :
    Integrable (fun t : ℝ => ∫ u in x..y, hardyGaussian f ε τ (line u t)) := by
  have h := (hardyGaussian_slab_integrable hab hf hx hy hε τ).integral_prod_right
  simpa only [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc] using h

lemma hardyGaussian_differentiableOn {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (strip a b)) (ε τ : ℝ) :
    DifferentiableOn ℂ (hardyGaussian f ε τ) (strip a b) := by
  have hfactor : Differentiable ℂ (fun s : ℂ =>
      Complex.exp ((ε : ℂ) * s ^ 2 - (τ : ℂ) * s)) :=
    ((differentiable_id.pow 2).const_mul (ε : ℂ) |>.sub
      (differentiable_id.const_mul (τ : ℂ))).cexp
  exact hf.mul hfactor.differentiableOn

lemma hardyGaussian_vertical_integral_eq {a b x y ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hε : 0 < ε) (τ : ℝ) :
    (∫ t : ℝ, hardyGaussian f ε τ (line x t)) =
      ∫ t : ℝ, hardyGaussian f ε τ (line y t) := by
  have hIx := hardyGaussian_line_integrable hab hf hx hε τ
  have hIy := hardyGaussian_line_integrable hab hf hy hε τ
  rcases le_total x y with hxy | hyx
  · exact holomorphic_vertical_integral_eq hxy hx.1 hy.2 _
      (hardyGaussian_differentiableOn hf.1 ε τ) hIx hIy
      (hardyGaussian_horizontal_integrable hab hf hxy hx.1 hy.2 hε τ)
  · exact (holomorphic_vertical_integral_eq hyx hy.1 hx.2 _
      (hardyGaussian_differentiableOn hf.1 ε τ) hIy hIx
      (hardyGaussian_horizontal_integrable hab hf hyx hy.1 hx.2 hε τ)).symm

end ConditionalGoldbach
end
end LiLiuSource135

noncomputable section LiLiuSource136
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma hardyGaussian_norm_sq_le (f : ℂ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (x t : ℝ) :
    ‖hardyGaussian f ε 0 (line x t)‖ ^ 2 ≤
      Real.exp (2 * ε * x ^ 2) * ‖f (line x t)‖ ^ 2 := by
  rw [hardyGaussian_line_norm]
  simp only [zero_mul, sub_zero, mul_pow]
  have hdecay : Real.exp (-ε * t ^ 2) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg t)
  have he : Real.exp (ε * x ^ 2) ^ 2 = Real.exp (2 * ε * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  have hn := mul_le_mul_of_nonneg_left hdecay (sq_nonneg (‖f (line x t)‖))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

lemma hardyGaussian_line_memLp {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 ≤ ε) :
    MemLp (fun t : ℝ => hardyGaussian f ε 0 (line x t)) 2 volume := by
  have hc : Continuous (fun t : ℝ => hardyGaussian f ε 0 (line x t)) :=
    (rawHardy_line_continuous hf hx).mul (by unfold line; fun_prop)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := ((rawHardy_line_memLp hab hf hx).norm.integrable_sq).const_mul
    (Real.exp (2 * ε * x ^ 2))
  apply hi.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards [] with t
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_sq] using hardyGaussian_norm_sq_le f hε x t

def hardyGaussianDensity (a b : ℝ) (f : ℂ → ℂ) (ε τ : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ t : ℝ, hardyGaussian f ε τ (line ((a + b) / 2) t)

lemma hardyGaussian_frequency_factor (f : ℂ → ℂ) (ε τ x t : ℝ) :
    hardyGaussian f ε τ (line x t) =
      (Real.exp (-x * τ) : ℂ) *
        (Complex.exp ((-t * τ : ℝ) * Complex.I) * hardyGaussian f ε 0 (line x t)) := by
  simp only [hardyGaussian, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_exp]
  have he : (ε : ℂ) * line x t ^ 2 - (τ : ℂ) * line x t =
      (-x * τ : ℝ) + ((-t * τ : ℝ) * Complex.I + (ε : ℂ) * line x t ^ 2) := by
    simp only [line, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [he, Complex.exp_add, Complex.exp_add]
  ring

lemma hardyGaussianDensity_eq_fourier {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) (τ : ℝ) :
    hardyGaussianDensity a b f ε τ =
      (Real.exp (-x * τ) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        𝓕 (fun t : ℝ => hardyGaussian f ε 0 (line x t)) (τ / (2 * Real.pi)) := by
  have hfourier : 𝓕 (fun t : ℝ => hardyGaussian f ε 0 (line x t)) (τ / (2 * Real.pi)) =
      ∫ t : ℝ, Complex.exp ((-t * τ : ℝ) * Complex.I) * hardyGaussian f ε 0 (line x t) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [] with t
    have hphase : -2 * Real.pi * inner ℝ t (τ / (2 * Real.pi)) = -t * τ := by
      simp only [Real.inner_apply]
      field_simp
    rw [hphase, smul_eq_mul]
  rw [hfourier]
  unfold hardyGaussianDensity
  rw [hardyGaussian_vertical_integral_eq hab hf (show (a + b) / 2 ∈ Ioo a b by constructor <;> linarith)
    hx hε τ]
  calc
    _ = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, (Real.exp (-x * τ) : ℂ) *
        (Complex.exp ((-t * τ : ℝ) * Complex.I) * hardyGaussian f ε 0 (line x t)) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (hardyGaussian_frequency_factor f ε τ x)
    _ = _ := by rw [integral_const_mul]; ring

lemma hardyGaussianDensity_continuous {a b ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hε : 0 < ε) : Continuous (hardyGaussianDensity a b f ε) := by
  have hc : (a + b) / 2 ∈ Ioo a b := by constructor <;> linarith
  have he : hardyGaussianDensity a b f ε = fun τ =>
      (Real.exp (-((a + b) / 2) * τ) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        𝓕 (fun t : ℝ => hardyGaussian f ε 0 (line ((a + b) / 2) t)) (τ / (2 * Real.pi)) :=
    funext (hardyGaussianDensity_eq_fourier hab hf hc hε)
  rw [he]
  exact ((by fun_prop : Continuous (fun τ : ℝ => (Real.exp (-((a + b) / 2) * τ) : ℂ))).mul_const _).mul
    ((classical_fourier_continuous (hardyGaussian_line_integrable hab hf hc hε 0)).comp (by fun_prop))

lemma hardyGaussianDensity_weighted_line {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) (τ : ℝ) :
    (Real.exp (x * τ) : ℂ) * hardyGaussianDensity a b f ε τ =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        𝓕 (fun t : ℝ => hardyGaussian f ε 0 (line x t)) (τ / (2 * Real.pi)) := by
  rw [hardyGaussianDensity_eq_fourier hab hf hx hε]
  have he : (Real.exp (x * τ) : ℂ) * (Real.exp (-x * τ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [← mul_assoc, ← mul_assoc, he, one_mul]

set_option maxHeartbeats 1600000 in
lemma hardyGaussianDensity_weighted_memLp {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) :
    MemLp (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * hardyGaussianDensity a b f ε τ) 2 volume := by
  have hF := classical_fourier_memLp (hardyGaussian_line_integrable hab hf hx hε 0)
    (hardyGaussian_line_memLp hab hf hx hε.le)
  have hs := memLp_comp_real_mul hF (c := (2 * Real.pi)⁻¹) (by positivity)
  have hm := hs.const_mul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
  refine MemLp.ae_eq ?_ hm
  filter_upwards [] with τ
  rw [hardyGaussianDensity_weighted_line hab hf hx hε]
  have hfreq : (2 * Real.pi)⁻¹ * τ = τ / (2 * Real.pi) := by ring
  rw [hfreq]

lemma hardyGaussianDensity_line_integral {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) :
    (∫ τ : ℝ, ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * Real.exp (2 * x * τ)) =
      ∫ t : ℝ, ‖hardyGaussian f ε 0 (line x t)‖ ^ 2 := by
  let g : ℝ → ℂ := fun t => hardyGaussian f ε 0 (line x t)
  let c : ℝ := (2 * Real.pi)⁻¹
  let k : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  calc
    _ = ∫ τ : ℝ, ‖(Real.exp (x * τ) : ℂ) * hardyGaussianDensity a b f ε τ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with τ
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm, mul_assoc, mul_left_comm]
    _ = ‖k‖ ^ 2 * ∫ τ : ℝ, ‖𝓕 g (c * τ)‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with τ
      rw [hardyGaussianDensity_weighted_line hab hf hx hε, norm_mul, mul_pow]
      rw [show τ / (2 * Real.pi) = c * τ by dsimp [c]; ring]
    _ = ‖k‖ ^ 2 * (|c⁻¹| * ∫ τ : ℝ, ‖𝓕 g τ‖ ^ 2) := by
      congr 1
      simpa only [smul_eq_mul] using
        (Measure.integral_comp_mul_left (fun τ : ℝ => ‖𝓕 g τ‖ ^ 2) c)
    _ = _ := by
      rw [classical_fourier_norm_sq_integral (hardyGaussian_line_integrable hab hf hx hε 0)
        (hardyGaussian_line_memLp hab hf hx hε.le)]
      dsimp [k, c, g]
      simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), inv_inv,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      field_simp

end ConditionalGoldbach
end
end LiLiuSource136

noncomputable section LiLiuSource137
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma hardyGaussian_uniform_line_bound {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ x ∈ Ioo a b, (∫ t : ℝ, ‖hardyGaussian f ε 0 (line x t)‖ ^ 2) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := rawHardy_uniform_line_bound hab hf
  let B : ℝ := Real.exp (2 * (|a| + |b|) ^ 2)
  refine ⟨B * C, mul_nonneg (Real.exp_pos _).le hC, ?_⟩
  intro ε hε hε' x hx
  have hxa : |x| ≤ |a| + |b| := by
    apply abs_le.mpr
    constructor
    · have h := neg_abs_le a
      have hb := abs_nonneg b
      linarith [hx.1]
    · have h := le_abs_self b
      have ha := abs_nonneg a
      linarith [hx.2]
  have hsq : x ^ 2 ≤ (|a| + |b|) ^ 2 := by
    nlinarith [sq_abs x, abs_nonneg x, abs_nonneg a, abs_nonneg b]
  have hexp : Real.exp (2 * ε * x ^ 2) ≤ B := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hε' (sq_nonneg x)
    nlinarith
  calc
    _ ≤ ∫ t : ℝ, B * ‖f (line x t)‖ ^ 2 := by
      apply integral_mono ((hardyGaussian_line_memLp hab hf hx hε.le).norm.integrable_sq)
        ((hbound x hx).1.const_mul B)
      intro t
      exact (hardyGaussian_norm_sq_le f hε.le x t).trans
        (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
    _ = B * ∫ t : ℝ, ‖f (line x t)‖ ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound x hx).2 (Real.exp_pos _).le

lemma hardyGaussianDensity_line_integrable {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) :
    Integrable (fun τ : ℝ => ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * Real.exp (2 * x * τ)) := by
  have h := (hardyGaussianDensity_weighted_memLp hab hf hx hε).norm.integrable_sq
  convert h using 1
  funext τ
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm, mul_assoc, mul_left_comm]

lemma hardyGaussianDensity_uniform_weighted_bound {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun τ : ℝ => ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * hardyWeight a b τ) ∧
      (∫ τ : ℝ, ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * hardyWeight a b τ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hardyGaussian_uniform_line_bound hab hf
  refine ⟨2 * C, by positivity, ?_⟩
  intro ε hε hε'
  let δ : ℕ → ℝ := fun n => (b - a) / (n + 3)
  have hδ : ∀ n, 0 < δ n ∧ δ n < (b - a) / 2 := by
    intro n
    have hn : (0 : ℝ) < n + 3 := by positivity
    have hn' : (2 : ℝ) < n + 3 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    refine ⟨div_pos (sub_pos.mpr hab) hn, ?_⟩
    exact div_lt_div_of_pos_left (sub_pos.mpr hab) (by norm_num) hn'
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop).const_div_atTop (b - a)
  have hleft : ∀ n, a + δ n ∈ Ioo a b := fun n => ⟨by linarith [(hδ n).1], by linarith [(hδ n).2]⟩
  have hright : ∀ n, b - δ n ∈ Ioo a b := fun n => ⟨by linarith [(hδ n).2], by linarith [(hδ n).1]⟩
  let F : ℕ → ℝ → ℝ := fun n τ => ‖hardyGaussianDensity a b f ε τ‖ ^ 2 *
    (Real.exp (2 * (a + δ n) * τ) + Real.exp (2 * (b - δ n) * τ))
  have hfun : ∀ n, F n = fun τ : ℝ =>
      ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * Real.exp (2 * (a + δ n) * τ) +
      ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * Real.exp (2 * (b - δ n) * τ) := by
    intro n
    funext τ
    exact mul_add _ _ _
  have hi : ∀ n, Integrable (F n) := by
    intro n
    rw [hfun]
    exact (hardyGaussianDensity_line_integrable hab hf (hleft n) hε).add
      (hardyGaussianDensity_line_integrable hab hf (hright n) hε)
  have hb : ∀ n, (∫ τ : ℝ, F n τ) ≤ 2 * C := by
    intro n
    rw [hfun, integral_add (hardyGaussianDensity_line_integrable hab hf (hleft n) hε)
      (hardyGaussianDensity_line_integrable hab hf (hright n) hε),
      hardyGaussianDensity_line_integral hab hf (hleft n) hε,
      hardyGaussianDensity_line_integral hab hf (hright n) hε]
    linarith [hbound ε hε hε' (a + δ n) (hleft n), hbound ε hε hε' (b - δ n) (hright n)]
  apply nonnegative_integral_bound_of_tendsto (F := F) (by positivity) hi
    (fun n τ => by dsimp [F]; positivity) hb
    (((hardyGaussianDensity_continuous hab hf hε).norm.pow 2).mul
      (hardyWeight_continuous a b)).aestronglyMeasurable
    (fun τ => mul_nonneg (sq_nonneg _) (hardyWeight_pos a b τ).le)
  intro τ
  have hc : Continuous (fun d : ℝ => ‖hardyGaussianDensity a b f ε τ‖ ^ 2 *
      (Real.exp (2 * (a + d) * τ) + Real.exp (2 * (b - d) * τ))) := by fun_prop
  simpa only [Function.comp_def, Pi.pow_apply, Pi.mul_apply, F, hardyWeight, add_zero, sub_zero] using hc.continuousAt.tendsto.comp hδlim

lemma hardyGaussianDensity_memLp {a b ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hε : 0 < ε) (hε' : ε ≤ 1) :
    MemLp (hardyGaussianDensity a b f ε) 2 (hardyMeasure a b) := by
  apply (memLp_two_iff_integrable_sq_norm (hardyGaussianDensity_continuous hab hf hε).aestronglyMeasurable).mpr
  obtain ⟨C, hC, hb⟩ := hardyGaussianDensity_uniform_weighted_bound hab hf
  change Integrable _ (volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))
  rw [integrable_withDensity_iff (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le, smul_eq_mul, mul_comm] using
    (hb ε hε hε').1

def hardyGaussianVector {a b ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hε : 0 < ε) (hε' : ε ≤ 1) : HardySpace a b :=
  (hardyGaussianDensity_memLp hab hf hε hε').toLp _

lemma hardyGaussianVector_uniform_norm_bound {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) : ∃ C : ℝ, ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hε' : ε ≤ 1,
      ‖hardyGaussianVector hab hf hε hε'‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := hardyGaussianDensity_uniform_weighted_bound hab hf
  refine ⟨Real.sqrt C, ?_⟩
  intro ε hε hε'
  have he : ‖hardyGaussianVector hab hf hε hε'‖ ^ 2 =
      ∫ τ : ℝ, ‖hardyGaussianDensity a b f ε τ‖ ^ 2 * hardyWeight a b τ := by
    rw [hardySpace_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [(volume_absolutelyContinuous_hardyMeasure a b).ae_eq
      (hardyGaussianDensity_memLp hab hf hε hε').coeFn_toLp] with τ hτ
    rw [hardyGaussianVector, hτ]
  have h := (hb ε hε hε').2
  rw [← he] at h
  exact (Real.le_sqrt (norm_nonneg _) hC).mpr h

end ConditionalGoldbach
end
end LiLiuSource137

noncomputable section LiLiuSource138
noncomputable section
open MeasureTheory Filter Set Complex FourierTransform
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma classical_fourier_real_rescale (g : ℝ → ℂ) {c : ℝ} (hc : c ≠ 0) (w : ℝ) :
    𝓕 (fun t : ℝ => g (c * t)) w = |c⁻¹| • 𝓕 g (w / c) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  rw [← Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp ((-2 * Real.pi * inner ℝ t (w / c) : ℝ) * Complex.I) • g t) c]
  apply integral_congr_ae
  filter_upwards [] with t
  have he : inner ℝ (c * t) (w / c) = inner ℝ t w := by
    simp only [Real.inner_apply]
    field_simp
  rw [he]

lemma classical_fourier_const_mul (g : ℝ → ℂ) (k : ℂ) (w : ℝ) :
    𝓕 (fun t : ℝ => k * g t) w = k * 𝓕 g w := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
lemma fourierLaplace_of_classical_fourier_density {a b x : ℝ} (hx : x ∈ Ioo a b)
    (ψ : HardySpace a b) (g : ℝ → ℂ) (hg : Integrable g) (hgc : Continuous g)
    (hcoef : (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) =ᵐ[volume]
      fun τ => (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * 𝓕 g (τ / (2 * Real.pi))) (t : ℝ) :
    fourierLaplace ψ (line x t) = g t := by
  let k : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  let c : ℝ := (2 * Real.pi)⁻¹
  have hk : k ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hscaled : Integrable (fun τ : ℝ => 𝓕 g (τ / (2 * Real.pi))) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk) _).mp
    exact (hardy_weighted_line_integrable hx ψ).congr hcoef
  have hFT : Integrable (𝓕 g) := by
    apply (integrable_comp_mul_left_iff (𝓕 g) hc).mp
    have hscale : (fun τ : ℝ => 𝓕 g (c * τ)) = (fun τ : ℝ => 𝓕 g (τ / (2 * Real.pi))) := by
      funext τ
      have he : c * τ = τ / (2 * Real.pi) := by dsimp [c]; ring
      rw [he]
    rw [hscale]
    exact hscaled
  have hf : 𝓕 (fun τ : ℝ => (Real.exp (x * τ) : ℂ) * ψ τ) (-t / (2 * Real.pi)) =
      k * ((|c⁻¹| : ℝ) : ℂ) * 𝓕 (𝓕 g) (-t) := by
    rw [Real.fourier_congr_ae hcoef]
    have hfun : (fun τ : ℝ => (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * 𝓕 g (τ / (2 * Real.pi))) =
        (fun τ : ℝ => k * 𝓕 g (c * τ)) := by
      funext τ
      have he : τ / (2 * Real.pi) = c * τ := by dsimp [c]; ring
      rw [he]
    rw [hfun, classical_fourier_const_mul]
    rw [classical_fourier_real_rescale (𝓕 g) hc]
    have he : (-t / (2 * Real.pi)) / c = -t := by dsimp [c]; field_simp
    rw [he, Complex.real_smul, mul_assoc]
  rw [fourierLaplace_line_eq_classical_fourier, hf,
    ← Real.fourierInv_eq_fourier_neg, hg.fourierInv_fourier_eq hFT hgc.continuousAt]
  have hnorm : k * k * ((|c⁻¹| : ℝ) : ℂ) = 1 := by
    dsimp [k, c]
    rw [inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      ← pow_two, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  change k * (k * ((|c⁻¹| : ℝ) : ℂ) * g t) = g t
  rw [← mul_assoc, ← mul_assoc, hnorm, one_mul]

lemma hardyGaussianVector_representation_line {a b x ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hx : x ∈ Ioo a b) (hε : 0 < ε) (hε' : ε ≤ 1) (t : ℝ) :
    fourierLaplace (hardyGaussianVector hab hf hε hε') (line x t) =
      hardyGaussian f ε 0 (line x t) := by
  apply fourierLaplace_of_classical_fourier_density hx _ _
    (hardyGaussian_line_integrable hab hf hx hε 0)
    ((rawHardy_line_continuous hf hx).mul (by unfold line; fun_prop))
  filter_upwards [(volume_absolutelyContinuous_hardyMeasure a b).ae_eq
    (hardyGaussianDensity_memLp hab hf hε hε').coeFn_toLp] with τ hτ
  rw [hardyGaussianVector, hτ]
  exact hardyGaussianDensity_weighted_line hab hf hx hε τ

lemma hardyGaussianVector_representation {a b ε : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) (hε : 0 < ε) (hε' : ε ≤ 1) {s : ℂ} (hs : s ∈ strip a b) :
    fourierLaplace (hardyGaussianVector hab hf hε hε') s = f s * Complex.exp ((ε : ℂ) * s ^ 2) := by
  have hline : line s.re s.im = s := Complex.re_add_im s
  have h := hardyGaussianVector_representation_line hab hf hs hε hε' s.im
  simpa only [hline, hardyGaussian, Complex.ofReal_zero, zero_mul, sub_zero] using h

end ConditionalGoldbach
end
end LiLiuSource138

noncomputable section LiLiuSource139
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma hardy_bounded_pointwise_limit {a b C : ℝ} (ψ : ℕ → HardySpace a b)
    (hbound : ∀ n, ‖ψ n‖ ≤ C) (f : ℂ → ℂ)
    (hlim : ∀ s ∈ strip a b, Tendsto (fun n => fourierLaplace (ψ n) s) atTop (𝓝 (f s))) :
    ∃ χ : HardySpace a b, ‖χ‖ ≤ C ∧ ∀ s ∈ strip a b, fourierLaplace χ s = f s := by
  let u : ℕ → WeakDual ℂ (HardySpace a b) := fun n =>
    (InnerProductSpace.toDual ℂ (HardySpace a b) (ψ n)).toWeakDual
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℂ (HardySpace a b)) C
  have hu : Filter.map u atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n : ℕ in atTop, (u n).toStrongDual ∈ Metric.closedBall 0 C
    filter_upwards [] with n
    simpa only [u, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map] using hbound n
  obtain ⟨v, hv, hcluster⟩ := hc.exists_mapClusterPt hu
  let χ : HardySpace a b := (InnerProductSpace.toDual ℂ (HardySpace a b)).symm v.toStrongDual
  refine ⟨χ, ?_, ?_⟩
  · change ‖(InnerProductSpace.toDual ℂ (HardySpace a b)).symm v.toStrongDual‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    change v.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ (HardySpace a b)) C at hv
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  · intro s hs
    let E : WeakDual ℂ (HardySpace a b) → ℂ := fun w => conj (w (evaluationVector s))
    have hE : Continuous E := Complex.continuous_conj.comp (WeakDual.eval_continuous _)
    have hEψ : ∀ n, E (u n) = fourierLaplace (ψ n) s := by
      intro n
      change conj (inner ℂ (ψ n) (evaluationVector s)) = _
      rw [inner_conj_symm]
      exact (evaluationVector_spec hs (ψ n)).symm
    have hEχ : E v = fourierLaplace χ s := by
      rw [evaluationVector_spec hs]
      change conj (v.toStrongDual (evaluationVector s)) = inner ℂ (evaluationVector s) χ
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
        (x := evaluationVector s) (y := v.toStrongDual)]
      exact inner_conj_symm _ _
    have hEf : Tendsto E (Filter.map u atTop) (𝓝 (f s)) := by
      rw [tendsto_map'_iff]
      have he : E ∘ u = (fun n => fourierLaplace (ψ n) s) := funext hEψ
      rw [he]
      exact hlim s hs
    have : NeBot (𝓝 v ⊓ Filter.map u atTop) := hcluster
    have heq : E v = f s := tendsto_nhds_unique
      (hE.continuousAt.tendsto.mono_left inf_le_left) (hEf.mono_left inf_le_right)
    exact hEχ.symm.trans heq

end ConditionalGoldbach
end
end LiLiuSource139

noncomputable section LiLiuSource140
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma rawHardy_fourierLaplace_exists {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsRawHardy a b f) :
    ∃ ψ : HardySpace a b, ∀ s ∈ strip a b, fourierLaplace ψ s = f s := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have hε : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε' : ∀ n, ε n ≤ 1 := by
    intro n
    dsimp [ε]
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
  let ψ : ℕ → HardySpace a b := fun n => hardyGaussianVector hab hf (hε n) (hε' n)
  obtain ⟨C, hC⟩ := hardyGaussianVector_uniform_norm_bound hab hf
  have hb : ∀ n, ‖ψ n‖ ≤ C := fun n => hC (ε n) (hε n) (hε' n)
  have hlim : ∀ s ∈ strip a b, Tendsto (fun n => fourierLaplace (ψ n) s) atTop (𝓝 (f s)) := by
    intro s hs
    have h := ((hεlim.ofReal.mul_const (s ^ 2)).cexp).const_mul (f s)
    have he : (fun n => fourierLaplace (ψ n) s) =
        fun n => f s * Complex.exp ((ε n : ℂ) * s ^ 2) := by
      funext n
      exact hardyGaussianVector_representation hab hf (hε n) (hε' n) hs
    rw [he]
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using h
  obtain ⟨χ, hχ, hχspec⟩ := hardy_bounded_pointwise_limit ψ hb f hlim
  exact ⟨χ, hχspec⟩

end ConditionalGoldbach
end
end LiLiuSource140

noncomputable section LiLiuSource141
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma continuous_closedStrip_line {a b : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (x : Icc a b) :
    Continuous (fun t : ℝ => f (line x t)) := by
  apply hf.comp_continuous (by unfold line; fun_prop)
  intro t
  simpa only [Set.mem_ofPred_eq, line, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero] using x.property

lemma closedStrip_line_memLp_of_majorant {a b : ℝ} {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hf : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ^ 2 ≤ M t) (x : Icc a b) :
    MemLp (fun t : ℝ => f (line x t)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_closedStrip_line hf x).aestronglyMeasurable).mpr
  apply hM.mono' ((continuous_closedStrip_line hf x).norm.pow 2).aestronglyMeasurable
  filter_upwards [] with t
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_sq] using hbound x x.property t

lemma closedStrip_toLp_continuous {a b : ℝ} {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hf : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ^ 2 ≤ M t) :
    Continuous (fun x : Icc a b => (closedStrip_line_memLp_of_majorant hf hM hbound x).toLp _) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdct : Tendsto (fun x : Icc a b => ∫ t : ℝ, ‖f (line x t) - f (line y t)‖ ^ 2)
      (𝓝 y) (𝓝 0) := by
    convert tendsto_integral_filter_of_dominated_convergence (l := 𝓝 y) (fun t : ℝ => 4 * M t)
      (F := fun x : Icc a b => fun t : ℝ => ‖f (line x t) - f (line y t)‖ ^ 2)
      (f := fun _ : ℝ => (0 : ℝ)) ?_ ?_ (hM.const_mul 4) ?_ using 1 <;> try simp only [integral_zero]
    · exact Eventually.of_forall (fun x =>
        ((continuous_closedStrip_line hf x).sub (continuous_closedStrip_line hf y)).norm.pow 2 |>.aestronglyMeasurable)
    · apply Eventually.of_forall
      intro x
      filter_upwards [] with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hn := norm_sub_le (f (line x t)) (f (line y t))
      have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
      nlinarith [hbound x x.property t, hbound y y.property t,
        sq_nonneg (‖f (line x t)‖ - ‖f (line y t)‖)]
    · apply Eventually.of_forall
      intro t
      have hc : Continuous (fun x : Icc a b => f (line x t)) := by
        apply hf.comp_continuous (by unfold line; fun_prop)
        intro x
        simpa only [Set.mem_ofPred_eq, line, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          zero_mul, sub_zero, add_zero] using x.property
      have hct : Continuous (fun x : Icc a b => ‖f (line x t) - f (line y t)‖ ^ 2) :=
        (hc.sub continuous_const).norm.pow 2
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hct.tendsto y
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hdct
  simp only [Real.sqrt_zero] at hs
  convert hs using 1
  funext x
  let fx := (closedStrip_line_memLp_of_majorant hf hM hbound x).toLp (fun t : ℝ => f (line x t))
  let fy := (closedStrip_line_memLp_of_majorant hf hM hbound y).toLp (fun t : ℝ => f (line y t))
  have he : ‖fx - fy‖ ^ 2 = ∫ t : ℝ, ‖f (line x t) - f (line y t)‖ ^ 2 := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub fx fy,
      (closedStrip_line_memLp_of_majorant hf hM hbound x).coeFn_toLp,
      (closedStrip_line_memLp_of_majorant hf hM hbound y).coeFn_toLp] with t ht hx hy
    simp only [ht, Pi.sub_apply, fx, fy, hx, hy]
  change ‖fx - fy‖ = Real.sqrt (∫ t : ℝ, ‖f (line x t) - f (line y t)‖ ^ 2)
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

lemma rawHardy_of_closedStrip_majorant {a b : ℝ} (_hab : a < b) {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hhol : DifferentiableOn ℂ f (strip a b))
    (hc : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ^ 2 ≤ M t) : IsRawHardy a b f := by
  refine ⟨hhol, ⟨2 * ∫ t : ℝ, M t, ?_⟩⟩
  intro ε hε hε'
  have hl : a + ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hr : b - ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hil := (closedStrip_line_memLp_of_majorant hc hM hbound ⟨a + ε, hl⟩).norm.integrable_sq
  have hir := (closedStrip_line_memLp_of_majorant hc hM hbound ⟨b - ε, hr⟩).norm.integrable_sq
  refine ⟨hil.add hir, ?_⟩
  rw [integral_add hil hir]
  have hleft := integral_mono hil hM (hbound (a + ε) hl)
  have hright := integral_mono hir hM (hbound (b - ε) hr)
  linarith

lemma hardy_representation_exact_boundary {a b : ℝ} (hab : a < b) {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hc : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ^ 2 ≤ M t)
    (ψ : HardySpace a b) (hψ : ∀ s ∈ strip a b, fourierLaplace ψ s = f s) :
    ((boundaryTraces hab ψ).1 =ᵐ[volume] fun t => f (line a t)) ∧
    ((boundaryTraces hab ψ).2 =ᵐ[volume] fun t => f (line b t)) := by
  let F := fun x : Icc a b => (closedStrip_line_memLp_of_majorant hc hM hbound x).toLp _
  have hF : Continuous F := closedStrip_toLp_continuous hc hM hbound
  have hi : ∀ x : Ioo a b, interiorLine hab ψ x x.property =
      F ⟨x, ⟨x.property.1.le, x.property.2.le⟩⟩ := by
    intro x
    apply Lp.ext
    filter_upwards [(interiorLine_memLp hab x.property ψ).coeFn_toLp,
      (closedStrip_line_memLp_of_majorant hc hM hbound ⟨x, ⟨x.property.1.le, x.property.2.le⟩⟩).coeFn_toLp]
      with t ht ht'
    change ((interiorLine_memLp hab x.property ψ).toLp _) t = _
    rw [ht]
    change fourierLaplace ψ (line x t) =
      ((closedStrip_line_memLp_of_majorant hc hM hbound ⟨x, ⟨x.property.1.le, x.property.2.le⟩⟩).toLp _) t
    rw [ht']
    apply hψ
    simpa only [strip, Set.mem_ofPred_eq, line, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, add_zero, Set.mem_Ioo] using x.property
  have he : boundaryTraces hab ψ = (F ⟨a, ⟨le_rfl, hab.le⟩⟩, F ⟨b, ⟨hab.le, le_rfl⟩⟩) := by
    apply boundaryTraces_unique hab ψ _ _ (boundaryTraces_spec hab ψ)
    constructor
    · have ht : Tendsto (fun x : Ioo a b => (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
          (comap Subtype.val (nhdsWithin a (Ioo a b))) (𝓝 ⟨a, ⟨le_rfl, hab.le⟩⟩) := by
        rw [tendsto_subtype_rng]
        exact tendsto_comap.mono_right nhdsWithin_le_nhds
      simpa only [Function.comp_def, ← hi] using (hF.tendsto ⟨a, ⟨le_rfl, hab.le⟩⟩).comp ht
    · have ht : Tendsto (fun x : Ioo a b => (⟨x.val, ⟨x.property.1.le, x.property.2.le⟩⟩ : Icc a b))
          (comap Subtype.val (nhdsWithin b (Ioo a b))) (𝓝 ⟨b, ⟨hab.le, le_rfl⟩⟩) := by
        rw [tendsto_subtype_rng]
        exact tendsto_comap.mono_right nhdsWithin_le_nhds
      simpa only [Function.comp_def, ← hi] using (hF.tendsto ⟨b, ⟨hab.le, le_rfl⟩⟩).comp ht
  rw [he]
  exact ⟨(closedStrip_line_memLp_of_majorant hc hM hbound ⟨a, ⟨le_rfl, hab.le⟩⟩).coeFn_toLp,
    (closedStrip_line_memLp_of_majorant hc hM hbound ⟨b, ⟨hab.le, le_rfl⟩⟩).coeFn_toLp⟩

lemma hardy_column_of_closedStrip_majorant {a b : ℝ} (hab : a < b) {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hhol : DifferentiableOn ℂ f (strip a b))
    (hc : ContinuousOn f {s : ℂ | s.re ∈ Icc a b}) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ^ 2 ≤ M t) :
    ∃ ψ : HardySpace a b, (∀ s ∈ strip a b, fourierLaplace ψ s = f s) ∧
      ((boundaryTraces hab ψ).1 =ᵐ[volume] fun t => f (line a t)) ∧
      ((boundaryTraces hab ψ).2 =ᵐ[volume] fun t => f (line b t)) := by
  obtain ⟨ψ, hψ⟩ := rawHardy_fourierLaplace_exists hab
    (rawHardy_of_closedStrip_majorant hab hhol hc hM hbound)
  exact ⟨ψ, hψ, hardy_representation_exact_boundary hab hc hM hbound ψ hψ⟩

end ConditionalGoldbach
end
end LiLiuSource141

noncomputable section LiLiuSource142
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma RepresentsKernel.unique {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    {K : ℂ → ℂ → ℂ} {S T : HardySpace a beta →L[ℂ] HardySpace a beta}
    (hS : RepresentsKernel ha N K S) (hT : RepresentsKernel ha N K T) : S = T := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply fourierLaplace_injective_strip ha
  intro s hs
  exact (hS ψ s hs).trans (hT ψ s hs).symm

lemma kernelOperator_eq_of_represents {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    {K : ℂ → ℂ → ℂ} {T : HardySpace a beta →L[ℂ] HardySpace a beta}
    (hT : RepresentsKernel ha N K T) : kernelOperator ha N K = T := by
  have h : ∃ S, RepresentsKernel ha N K S := ⟨T, hT⟩
  rw [kernelOperator, dite_eq_left h]
  exact RepresentsKernel.unique ha N (Classical.choose_spec h) hT

lemma kernelOperator_represents_of_exists {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    {K : ℂ → ℂ → ℂ} (h : ∃ T, RepresentsKernel ha N K T) :
    RepresentsKernel ha N K (kernelOperator ha N K) := by
  rw [kernelOperator, dite_eq_left h]
  exact Classical.choose_spec h

abbrev HardyBoundarySpace :=
  WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))

def hardyBoundaryCompression {a b : ℝ} (hab : a < b)
    (B : HardyBoundarySpace →L[ℂ] HardyBoundarySpace) : HardySpace a b →L[ℂ] HardySpace a b :=
  (hardyTraceIsometry hab).toContinuousLinearMap.adjoint ∘L B ∘L
    (hardyTraceIsometry hab).toContinuousLinearMap

lemma hardyBoundaryCompression_inner {a b : ℝ} (hab : a < b)
    (B : HardyBoundarySpace →L[ℂ] HardyBoundarySpace) (ψ χ : HardySpace a b) :
    inner ℂ ψ (hardyBoundaryCompression hab B χ) =
      inner ℂ (hardyTraceIsometry hab ψ) (B (hardyTraceIsometry hab χ)) := by
  change inner ℂ ψ ((hardyTraceIsometry hab).toContinuousLinearMap.adjoint
    (B (hardyTraceIsometry hab χ))) = _
  exact (hardyTraceIsometry hab).toContinuousLinearMap.adjoint_inner_right ψ
    (B (hardyTraceIsometry hab χ))

lemma hardyBoundaryCompression_selfAdjoint {a b : ℝ} (hab : a < b)
    {B : HardyBoundarySpace →L[ℂ] HardyBoundarySpace} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (hardyBoundaryCompression hab B) :=
  hB.adjoint_conj (hardyTraceIsometry hab).toContinuousLinearMap

end ConditionalGoldbach
end
end LiLiuSource142

noncomputable section LiLiuSource143
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

set_option maxHeartbeats 1600000 in
lemma represented_kernel_pairing_of_columns {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hK : HermitianKernel K)
    (T : HardySpace a beta →L[ℂ] HardySpace a beta) (hT : RepresentsKernel ha N K T)
    (hcol : ∀ s ∈ strip a beta, ∃ g : HardySpace a beta,
      (∀ z ∈ strip a beta, fourierLaplace g z = K z s) ∧
      ((boundaryTraces ha g).1 =ᵐ[volume] fun t => K (line a t) s) ∧
      ((boundaryTraces ha g).2 =ᵐ[volume] fun t => K (line beta t) s))
    (s z : ℂ) (hs : s ∈ strip a beta) (hz : z ∈ strip a beta) :
    K s z = paperInner (T (evaluationVector z)) (evaluationVector s) := by
  obtain ⟨g, hg, hga, hgb⟩ := hcol s hs
  rw [← evaluationVector_spec hs, hT _ s hs]
  have hi := lemma_5_2_boundary_inner a beta ha (evaluationVector z) g
  have hk : kernelAction ha N K (evaluationVector z) s =
      paperInner (evaluationVector z) g := by
    rw [hi]
    unfold kernelAction
    refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
    · apply integral_congr_ae
      filter_upwards [hga] with t ht
      rw [ht, hK s (line a t), mul_comm]
    · apply integral_congr_ae
      filter_upwards [hgb] with t ht
      rw [ht, hK s (line beta t), mul_comm]
  rw [hk]
  calc
    K s z = conj (K z s) := hK s z
    _ = conj (paperInner g (evaluationVector z)) := by rw [← evaluationVector_spec hz, hg z hz]
    _ = paperInner (evaluationVector z) g := by
      exact inner_conj_symm _ _

lemma kernelOperator_pairing_of_columns {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hK : HermitianKernel K)
    (hex : ∃ T, RepresentsKernel ha N K T)
    (hcol : ∀ s ∈ strip a beta, ∃ g : HardySpace a beta,
      (∀ z ∈ strip a beta, fourierLaplace g z = K z s) ∧
      ((boundaryTraces ha g).1 =ᵐ[volume] fun t => K (line a t) s) ∧
      ((boundaryTraces ha g).2 =ᵐ[volume] fun t => K (line beta t) s))
    (s z : ℂ) (hs : s ∈ strip a beta) (hz : z ∈ strip a beta) :
    K s z = paperInner (kernelOperator ha N K (evaluationVector z)) (evaluationVector s) :=
  represented_kernel_pairing_of_columns ha N K hK _
    (kernelOperator_represents_of_exists ha N hex) hcol s z hs hz

end ConditionalGoldbach
end
end LiLiuSource143

noncomputable section LiLiuSource144
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex
namespace ConditionalGoldbach
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem eigenvalues_square_summable (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) :
    Summable (fun j => eigenvalues T j ^ 2) := by
  simp only [eigenvalues, dite_eq_left hT]
  exact (Classical.choice hT).squareSummable

theorem SpectralData.abs_value_le_norm {T : H →L[ℂ] H} (d : SpectralData T) (j : ℕ) :
    |d.values j| ≤ ‖T‖ := by
  have hb : ‖d.basis j‖ = 1 := d.basis.orthonormal.norm_eq_one j
  have h := T.le_opNorm (d.basis j)
  rw [d.diagonal j, norm_smul, Complex.norm_real, Real.norm_eq_abs, hb, mul_one, mul_one] at h
  exact h

theorem abs_eigenvalues_le_norm (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) (j : ℕ) :
    |eigenvalues T j| ≤ ‖T‖ := by
  simp only [eigenvalues, dite_eq_left hT]
  exact (Classical.choice hT).abs_value_le_norm j

theorem SpectralData.repr_apply {T : H →L[ℂ] H} (d : SpectralData T) (x : H) (j : ℕ) :
    d.basis.repr (T x) j = (d.values j : ℂ) * d.basis.repr x j := by
  have h := (d.basis.hasSum_repr x).mapL ((innerSL ℂ (d.basis j)).comp T)
  have hb := orthonormal_iff_ite.mp d.basis.orthonormal
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
    d.diagonal, hb] at h
  have hh := h.tsum_eq
  simp only [smul_eq_mul, mul_ite, mul_zero, tsum_ite_eq', mul_one] at hh
  rw [d.basis.repr_apply_apply, ← hh]
  ring

theorem SpectralData.norm_le {T : H →L[ℂ] H} (d : SpectralData T) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ j, |d.values j| ≤ M) : ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have h : ‖d.basis.repr (T x)‖ ≤ ‖(M : ℂ) • d.basis.repr x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro j
    rw [SpectralData.repr_apply d x j]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, lp.coeFn_smul, Pi.smul_apply,
      norm_smul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hM] using h

theorem SpectralData.norm_eq_ciSup_abs_values {T : H →L[ℂ] H} (d : SpectralData T) : ‖T‖ = ⨆ j, |d.values j| := by
  have hb : BddAbove (Set.range fun j => |d.values j|) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact d.abs_value_le_norm j
  have hnonneg : 0 ≤ ⨆ j, |d.values j| :=
    le_trans (abs_nonneg (d.values 0)) (le_ciSup hb 0)
  apply le_antisymm
  · exact SpectralData.norm_le d _ hnonneg (fun j => le_ciSup hb j)
  · exact ciSup_le (fun j => d.abs_value_le_norm j)

theorem finite_large_eigenvalues (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T))
    (δ : ℝ) (hδ : 0 < δ) : Set.Finite {j | δ < |eigenvalues T j|} := by
  have hevent : ∀ᶠ j in cofinite, eigenvalues T j ^ 2 < δ ^ 2 :=
    (eigenvalues_square_summable T hT).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (sq_pos_of_pos hδ))
  have hfinite : Set.Finite {j | δ ^ 2 ≤ eigenvalues T j ^ 2} := by
    simpa only [Filter.eventually_cofinite, not_lt] using hevent
  apply hfinite.subset
  intro j hj
  change δ < |eigenvalues T j| at hj
  change δ ^ 2 ≤ eigenvalues T j ^ 2
  nlinarith [sq_abs (eigenvalues T j)]

theorem SpectralData.norm_le_iff {T : H →L[ℂ] H} (d : SpectralData T)
    (M : ℝ) (hM : 0 ≤ M) : ‖T‖ ≤ M ↔ ∀ j, |d.values j| ≤ M := by
  constructor
  · intro h j
    exact (d.abs_value_le_norm j).trans h
  · exact d.norm_le M hM

theorem norm_eq_ciSup_abs_eigenvalues (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) :
    ‖T‖ = ⨆ j, |eigenvalues T j| := by
  simp only [eigenvalues, dite_eq_left hT]
  exact (Classical.choice hT).norm_eq_ciSup_abs_values

end ConditionalGoldbach
end
end LiLiuSource144

noncomputable section LiLiuSource145
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem hilbertBasis_hasSum_sq_inner (b : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun j => ‖inner ℂ (b j) x‖ ^ 2) (‖x‖ ^ 2) := by
  have hh := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  convert hh using 1
  · funext j
    rw [← inner_conj_symm (𝕜 := ℂ) x (b j), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

theorem symmetric_hs_basis_independent (T : H →L[ℂ] H) (hT : T.IsSymmetric)
    (b c : HilbertBasis ℕ ℂ H) (hb : Summable (fun j => ‖T (b j)‖ ^ 2)) :
    Summable (fun j => ‖T (c j)‖ ^ 2) ∧
      (∑' j, ‖T (b j)‖ ^ 2) = ∑' j, ‖T (c j)‖ ^ 2 := by
  let f : ℕ → ℕ → ℝ := fun i j => ‖inner ℂ (c j) (T (b i))‖ ^ 2
  have hrow (i : ℕ) : HasSum (f i) (‖T (b i)‖ ^ 2) :=
    hilbertBasis_hasSum_sq_inner c (T (b i))
  have hflip (i j : ℕ) : f i j = ‖inner ℂ (b i) (T (c j))‖ ^ 2 := by
    dsimp [f]
    rw [← hT.apply_clm (c j) (b i), norm_inner_symm]
  have hcol (j : ℕ) : HasSum (fun i => f i j) (‖T (c j)‖ ^ 2) := by
    simpa only [hflip] using hilbertBasis_hasSum_sq_inner b (T (c j))
  have hp : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).2
    refine ⟨fun i => (hrow i).summable, ?_⟩
    exact hb.congr (fun i => (hrow i).tsum_eq.symm)

  have hp' : Summable (fun p : ℕ × ℕ => f p.2 p.1) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := Function.uncurry f)).2 hp
  refine ⟨?_, ?_⟩
  · exact hp'.prod.congr (fun j => (hcol j).tsum_eq)
  · calc
      (∑' j, ‖T (b j)‖ ^ 2) = ∑' i, ∑' j, f i j := by simp only [(hrow _).tsum_eq]
      _ = ∑' j, ∑' i, f i j := hp.tsum_comm.symm
      _ = ∑' j, ‖T (c j)‖ ^ 2 := by simp only [(hcol _).tsum_eq]

theorem SpectralData.isSymmetric {T : H →L[ℂ] H} (d : SpectralData T) : T.IsSymmetric := by
  intro x y
  change inner ℂ (T x) y = inner ℂ x (T y)
  rw [← d.basis.repr.inner_map_map (T x) y, ← d.basis.repr.inner_map_map x (T y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [SpectralData.repr_apply d x j, SpectralData.repr_apply d y j]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem SpectralData.isHilbertSchmidt {T : H →L[ℂ] H} (d : SpectralData T) : IsHilbertSchmidt T := by
  refine ⟨d.basis, ?_⟩
  have hn (j : ℕ) : ‖T (d.basis j)‖ ^ 2 = d.values j ^ 2 := by
    rw [d.diagonal, norm_smul, d.basis.orthonormal.norm_eq_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hn] using d.squareSummable

theorem SpectralData.hsNorm_sq {T : H →L[ℂ] H} (d : SpectralData T) :
    hsNorm T ^ 2 = ∑' j, d.values j ^ 2 := by
  have hHS := d.isHilbertSchmidt
  unfold IsHilbertSchmidt at hHS
  unfold hsNorm
  rw [dite_eq_left hHS, Real.sq_sqrt (tsum_nonneg fun j => sq_nonneg _)]
  rw [(symmetric_hs_basis_independent T d.isSymmetric (Classical.choose hHS)
    d.basis (Classical.choose_spec hHS)).2]
  apply tsum_congr
  intro j
  rw [d.diagonal, norm_smul, d.basis.orthonormal.norm_eq_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end ConditionalGoldbach
end
end LiLiuSource145

noncomputable section LiLiuSource146
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hs_adjoint_basis_relation (T : H →L[ℂ] H)
    (b c : HilbertBasis ℕ ℂ H) (hb : Summable (fun j => ‖T (b j)‖ ^ 2)) :
    Summable (fun j => ‖(ContinuousLinearMap.adjoint T) (c j)‖ ^ 2) ∧
      (∑' j, ‖T (b j)‖ ^ 2) = ∑' j, ‖(ContinuousLinearMap.adjoint T) (c j)‖ ^ 2 := by
  let f : ℕ → ℕ → ℝ := fun i j => ‖inner ℂ (c j) (T (b i))‖ ^ 2
  have hrow (i : ℕ) : HasSum (f i) (‖T (b i)‖ ^ 2) :=
    hilbertBasis_hasSum_sq_inner c (T (b i))
  have hflip (i j : ℕ) : f i j = ‖inner ℂ (b i) ((ContinuousLinearMap.adjoint T) (c j))‖ ^ 2 := by
    dsimp [f]
    rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  have hcol (j : ℕ) : HasSum (fun i => f i j) (‖(ContinuousLinearMap.adjoint T) (c j)‖ ^ 2) := by
    simpa only [hflip] using hilbertBasis_hasSum_sq_inner b ((ContinuousLinearMap.adjoint T) (c j))
  have hp : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).2
    refine ⟨fun i => (hrow i).summable, ?_⟩
    exact hb.congr (fun i => (hrow i).tsum_eq.symm)

  have hp' : Summable (fun p : ℕ × ℕ => f p.2 p.1) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := Function.uncurry f)).2 hp
  refine ⟨?_, ?_⟩
  · exact hp'.prod.congr (fun j => (hcol j).tsum_eq)
  · calc
      (∑' j, ‖T (b j)‖ ^ 2) = ∑' i, ∑' j, f i j := by simp only [(hrow _).tsum_eq]
      _ = ∑' j, ∑' i, f i j := hp.tsum_comm.symm
      _ = ∑' j, ‖(ContinuousLinearMap.adjoint T) (c j)‖ ^ 2 := by simp only [(hcol _).tsum_eq]

theorem hs_basis_independent (T : H →L[ℂ] H) (b c : HilbertBasis ℕ ℂ H)
    (hb : Summable (fun j => ‖T (b j)‖ ^ 2)) :
    Summable (fun j => ‖T (c j)‖ ^ 2) ∧
      (∑' j, ‖T (b j)‖ ^ 2) = ∑' j, ‖T (c j)‖ ^ 2 := by
  obtain ⟨h₁, he₁⟩ := hs_adjoint_basis_relation T b b hb
  obtain ⟨h₂, he₂⟩ := hs_adjoint_basis_relation (ContinuousLinearMap.adjoint T) b c h₁
  simp only [ContinuousLinearMap.adjoint_adjoint] at h₂ he₂
  exact ⟨h₂, he₁.trans he₂⟩

theorem proposition_5_3_hs_basis_independent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : IsHilbertSchmidt T) (b : HilbertBasis ℕ ℂ H) :
    Summable (fun j => ‖T (b j)‖ ^ 2) ∧
    hsNorm T ^ 2 = ∑' j, ‖T (b j)‖ ^ 2 := by
  unfold IsHilbertSchmidt at hT
  have hb := hs_basis_independent T (Classical.choose hT) b (Classical.choose_spec hT)
  refine ⟨hb.1, ?_⟩
  unfold hsNorm
  rw [dite_eq_left hT, Real.sq_sqrt (tsum_nonneg fun j => sq_nonneg _)]
  exact hb.2

end ConditionalGoldbach
end
end LiLiuSource146

noncomputable section LiLiuSource147
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in

theorem rankOne_isCompactOperator (x y : H) : IsCompactOperator (rankOne ℂ x y) := by
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)

end ConditionalGoldbach
end
end LiLiuSource147

noncomputable section LiLiuSource148
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_symmetric_exists_eigenbasis (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ),
      ∀ j, T (b j) = (μ j : ℂ) • b j := by
  let E : ℂ → Submodule ℂ H := fun z => Module.End.eigenspace T.toLinearMap z
  have he (z : ℂ) : CompleteSpace (E z) := inferInstance
  choose w b hb using fun z : ℂ => exists_hilbertBasis ℂ (E z)
  let ι := (Σ z : ℂ, w z)
  let v : ι → H := fun j => (b j.1 j.2 : H)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun z => (b z).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hx' : x ∈ (⨆ z, E z)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro z
      rw [Submodule.mem_orthogonal']
      intro y hy
      have hz (j : w z) : inner ℂ x (b z j : H) = 0 := by
        exact (Submodule.mem_orthogonal' _ _).mp hx (v ⟨z, j⟩)
          (Submodule.subset_span (Set.mem_range_self (⟨z, j⟩ : ι)))
      have hsum := (innerSL ℂ x).hasSum ((E z).subtypeL.hasSum ((b z).hasSum_repr ⟨y, hy⟩))
      have hzero : HasSum (fun _ : w z => (0 : ℂ)) (inner ℂ x y) := by
        simpa only [map_smul, innerSL_apply_apply, Submodule.subtypeL_apply, hz, smul_zero] using hsum
      exact hzero.unique hasSum_zero
    simpa only [E, ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] using hx'
  let B : HilbertBasis ι ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  have hB (j : ι) : B j = v j := by
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hspan) j
  refine ⟨ι, B, fun j => j.1.re, ?_⟩
  intro j
  have heig : T (v j) = j.1 • v j := (Module.End.mem_eigenspace_iff).mp (b j.1 j.2).property
  have hn : v j ≠ 0 := hv.ne_zero j
  have hr : conj j.1 = j.1 := hs.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨(b j.1 j.2).property, hn⟩)
  rw [hB, heig, ← Complex.conj_eq_iff_re.mp hr]

omit [CompleteSpace H] in

theorem hilbertBasis_countable_index {ι : Type*} (b : HilbertBasis ℕ ℂ H)
    (c : HilbertBasis ι ℂ H) : Countable ι := by
  let f : ℕ → ι → ℂ := fun j i => inner ℂ (b j) (c i) * inner ℂ (c i) (b j)
  have hf (j : ℕ) : (Function.support (f j)).Countable :=
    (c.summable_inner_mul_inner (b j) (b j)).countable_support
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hf).mono
  intro i hi
  simp only [Set.mem_iUnion, Function.mem_support]
  by_contra! hn
  have hz : c i = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext j
    simp only [HilbertBasis.repr_apply_apply, inner_zero_right]
    rcases mul_eq_zero.mp (hn j) with h | h
    · exact h
    · exact inner_eq_zero_symm.mp h
  exact c.orthonormal.ne_zero i hz

omit [CompleteSpace H] in

theorem hilbertBasis_infinite_index {ι : Type*} (b : HilbertBasis ℕ ℂ H)
    (c : HilbertBasis ι ℂ H) : Infinite ι := by
  by_contra h
  have : Finite ι := not_infinite_iff_finite.mp h
  let : Fintype ι := Fintype.ofFinite ι
  have : Module.Finite ℂ H := Module.Finite.of_basis c.toOrthonormalBasis.toBasis
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

theorem compact_symmetric_hilbertSchmidt_spectralData (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hHS : IsHilbertSchmidt T) :
    Nonempty (SpectralData T) := by
  obtain ⟨b₀, hb₀⟩ := hHS
  obtain ⟨ι, b, μ, hd⟩ := compact_symmetric_exists_eigenbasis T hc hs
  have : Countable ι := hilbertBasis_countable_index b₀ b
  have : Infinite ι := hilbertBasis_infinite_index b₀ b
  let e : ℕ ≃ ι := Classical.choice inferInstance
  have hr : Set.range (b ∘ e) = Set.range b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, congrArg b (e.apply_symm_apply i)⟩
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e))).topologicalClosure := by
    rw [hr, b.dense_span]
  let B : HilbertBasis ℕ ℂ H := HilbertBasis.mk (b.orthonormal.comp e e.injective) hdense
  have hB (j : ℕ) : B j = b (e j) := by
    exact congrFun (HilbertBasis.coe_mk _ hdense) j
  refine ⟨⟨B, μ ∘ e, ?_, ?_⟩⟩
  · intro j
    simpa only [hB, Function.comp_apply] using hd (e j)
  · have hsum := (hs_basis_independent T b₀ B hb₀).1
    have hn (j : ℕ) : ‖T (B j)‖ ^ 2 = (μ (e j)) ^ 2 := by
      rw [hB, hd, norm_smul, b.orthonormal.norm_eq_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [hn, Function.comp_apply] using hsum

end ConditionalGoldbach
end
end LiLiuSource148

noncomputable section LiLiuSource149
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hilbertSchmidt_norm_le (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hb : Summable (fun j => ‖T (b j)‖ ^ 2)) :
    ‖T‖ ≤ Real.sqrt (∑' j, ‖T (b j)‖ ^ 2) := by
  obtain ⟨hb', heq⟩ := hs_adjoint_basis_relation T b b hb
  have hn : 0 ≤ ∑' j, ‖T (b j)‖ ^ 2 := tsum_nonneg (fun j => sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hsx := hilbertBasis_hasSum_sq_inner b (T x)
  have hsq : ‖T x‖ ^ 2 ≤ (∑' j, ‖T (b j)‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [← hsx.tsum_eq, heq, ← tsum_mul_right]
    apply Summable.tsum_le_tsum ?_ hsx.summable (hb'.mul_right (‖x‖ ^ 2))
    intro j
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) ((ContinuousLinearMap.adjoint T) (b j)) x) 2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow, Real.sq_sqrt hn] using hsq

theorem hilbertSchmidt_tendsto_finiteRank (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hb : Summable (fun j => ‖T (b j)‖ ^ 2)) :
    Tendsto (fun s : Finset ℕ => ∑ j ∈ s, rankOne ℂ (T (b j)) (b j)) atTop (𝓝 T) := by
  let F : Finset ℕ → H →L[ℂ] H := fun s => ∑ j ∈ s, rankOne ℂ (T (b j)) (b j)
  have hF (s : Finset ℕ) (k : ℕ) : F s (b k) = if k ∈ s then T (b k) else 0 := by
    dsimp [F]
    simp only [sum_apply, rankOne_apply,
      orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
    exact Finset.sum_ite_eq' s k (fun j => T (b j))
  have herr (s : Finset ℕ) (k : ℕ) :
      ‖(T - F s) (b k)‖ ^ 2 = if k ∈ s then 0 else ‖T (b k)‖ ^ 2 := by
    rw [sub_apply, hF]
    split_ifs <;> simp
  have hsum (s : Finset ℕ) : Summable (fun j => ‖(T - F s) (b j)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) ?_ hb
    intro j
    rw [herr]
    split_ifs
    · positivity
    · exact le_rfl
  have htsum (s : Finset ℕ) : (∑' j, ‖(T - F s) (b j)‖ ^ 2) =
      ∑' j : {k // k ∉ s}, ‖T (b j)‖ ^ 2 := by
    calc
      (∑' j, ‖(T - F s) (b j)‖ ^ 2) =
          ∑' j, ({k : ℕ | k ∉ s} : Set ℕ).indicator (fun j => ‖T (b j)‖ ^ 2) j := by
        apply tsum_congr
        intro j
        rw [herr]
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> simp_all
      _ = _ := (tsum_subtype ({k : ℕ | k ∉ s} : Set ℕ) (fun j => ‖T (b j)‖ ^ 2)).symm
  have htail : Tendsto (fun s : Finset ℕ => Real.sqrt (∑' j, ‖(T - F s) (b j)‖ ^ 2))
      atTop (𝓝 0) := by
    simp only [htsum]
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_tsum_compl_atTop_zero (fun j => ‖T (b j)‖ ^ 2))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun s => norm_nonneg _) ?_ htail
  apply Filter.Eventually.of_forall
  intro s
  rw [norm_sub_rev]
  exact hilbertSchmidt_norm_le (T - F s) b (hsum s)

theorem IsHilbertSchmidt.isCompactOperator {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) :
    IsCompactOperator T := by
  obtain ⟨b, hb⟩ := hT
  apply isCompactOperator_of_tendsto (hilbertSchmidt_tendsto_finiteRank T b hb)
  apply Filter.Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, FunLike.coe_zero] using
      (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj, FunLike.coe_add] using
      (rankOne_isCompactOperator (T (b j)) (b j)).add ih

theorem IsHilbertSchmidt.spectralData {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T)
    (hs : T.IsSymmetric) : Nonempty (SpectralData T) :=
  compact_symmetric_hilbertSchmidt_spectralData T hT.isCompactOperator hs hT

end ConditionalGoldbach
end
end LiLiuSource149

noncomputable section LiLiuSource150
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

theorem l2Kernel_norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem l2Kernel_row_bound {k : β → ℂ} (hk : MemLp k 2 ν) (f : Lp ℂ 2 ν) :
    Integrable (fun y => k y * f y) ν ∧
      ‖∫ y, k y * f y ∂ν‖ ^ 2 ≤ (∫ y, ‖k y‖ ^ 2 ∂ν) * ‖f‖ ^ 2 := by
  have hi : Integrable (fun y => k y * f y) ν :=
    memLp_one_iff_integrable.mp (hk.fun_mul (Lp.memLp f))
  let g : Lp ℂ 2 ν := hk.star.toLp (star k)
  have heq : (∫ y, k y * f y ∂ν) = inner ℂ g f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.star.coeFn_toLp] with y hy
    change k y * f y = inner ℂ ((hk.star.toLp (star k)) y) (f y)
    rw [hy]
    change k y * f y = f y * star (star (k y))
    simp only [star_star, mul_comm]
  have hg : ‖g‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂ν := by
    rw [l2Kernel_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hk.star.coeFn_toLp] with y hy
    change ‖(hk.star.toLp (star k)) y‖ ^ 2 = _
    rw [hy]
    simp only [Pi.star_apply, norm_star]
  refine ⟨hi, ?_⟩
  rw [heq, ← hg]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) g f) 2

variable [SFinite μ] [SFinite ν]

theorem l2Kernel_rows_memLp {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 ν := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK.norm.integrable_sq.prod_right_ae] with x hx hi
  exact (memLp_two_iff_integrable_sq_norm hx).mpr hi

theorem l2Kernel_apply_memLp {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) : MemLp (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ∫ y, K (x, y) * f y ∂ν) μ :=
    (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply Integrable.mono' (hK.norm.integrable_sq.integral_prod_left.mul_const (‖f‖ ^ 2))
    (hm.norm.pow 2)
  filter_upwards [l2Kernel_rows_memLp hK] with x hx
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using (l2Kernel_row_bound hx f).2

def l2KernelApply {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (l2Kernel_apply_memLp hK f).toLp (fun x => ∫ y, K (x, y) * f y ∂ν)

theorem l2KernelApply_coeFn {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) :
    (l2KernelApply hK f : α → ℂ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν :=
  (l2Kernel_apply_memLp hK f).coeFn_toLp

theorem l2KernelApply_norm_sq_le {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) :
    ‖l2KernelApply hK f‖ ^ 2 ≤ (∫ p, ‖K p‖ ^ 2 ∂(μ.prod ν)) * ‖f‖ ^ 2 := by
  rw [l2Kernel_norm_sq_integral]
  calc
    (∫ x, ‖l2KernelApply hK f x‖ ^ 2 ∂μ) =
        ∫ x, ‖∫ y, K (x, y) * f y ∂ν‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [l2KernelApply_coeFn hK f] with x hx
      rw [hx]
    _ ≤ ∫ x, (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) * ‖f‖ ^ 2 ∂μ := by
      apply integral_mono_ae (l2Kernel_apply_memLp hK f).norm.integrable_sq
        (hK.norm.integrable_sq.integral_prod_left.mul_const (‖f‖ ^ 2))
      filter_upwards [l2Kernel_rows_memLp hK] with x hx
      exact (l2Kernel_row_bound hx f).2
    _ = _ := by rw [integral_mul_const, ← integral_prod _ hK.norm.integrable_sq]

def l2KernelLinearMap {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := l2KernelApply hK
  map_add' f g := by
    apply Lp.ext
    filter_upwards [l2KernelApply_coeFn hK (f + g), l2KernelApply_coeFn hK f,
      l2KernelApply_coeFn hK g, Lp.coeFn_add (l2KernelApply hK f) (l2KernelApply hK g),
      l2Kernel_rows_memLp hK] with x hfg hf hg hout hx
    rw [hfg, hout]
    change (∫ y, K (x, y) * (f + g) y ∂ν) = l2KernelApply hK f x + l2KernelApply hK g x
    rw [hf, hg, ← integral_add (l2Kernel_row_bound hx f).1 (l2Kernel_row_bound hx g).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy]
    exact mul_add _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [l2KernelApply_coeFn hK (c • f), l2KernelApply_coeFn hK f,
      Lp.coeFn_smul c (l2KernelApply hK f)] with x hcf hf hout
    simp only [RingHom.id_apply]
    rw [hcf, hout]
    change (∫ y, K (x, y) * (c • f) y ∂ν) = c * l2KernelApply hK f x
    rw [hf, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy]
    change K (x, y) * (c * f y) = c * (K (x, y) * f y)
    ring

def l2KernelOperator {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  (l2KernelLinearMap hK).mkContinuous (Real.sqrt (∫ p, ‖K p‖ ^ 2 ∂(μ.prod ν))) (by
    intro f
    have hn : 0 ≤ ∫ p, ‖K p‖ ^ 2 ∂(μ.prod ν) := integral_nonneg (fun _ => sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [l2KernelLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mul_pow, Real.sq_sqrt hn] using l2KernelApply_norm_sq_le hK f)

theorem l2KernelOperator_coeFn {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) :
    (l2KernelOperator hK f : α → ℂ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν :=
  l2KernelApply_coeFn hK f

end ConditionalGoldbach
end
end LiLiuSource150

noncomputable section LiLiuSource151
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

theorem l2Kernel_row_parseval {k : β → ℂ} (hk : MemLp k 2 ν)
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) :
    HasSum (fun j => ‖∫ y, k y * b j y ∂ν‖ ^ 2) (∫ y, ‖k y‖ ^ 2 ∂ν) := by
  let g : Lp ℂ 2 ν := hk.star.toLp (star k)
  have heq (j : ℕ) : (∫ y, k y * b j y ∂ν) = inner ℂ g (b j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.star.coeFn_toLp] with y hy
    change k y * b j y = inner ℂ ((hk.star.toLp (star k)) y) (b j y)
    rw [hy]
    change k y * b j y = b j y * star (star (k y))
    simp only [star_star, mul_comm]
  have hg : ‖g‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂ν := by
    rw [l2Kernel_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hk.star.coeFn_toLp] with y hy
    change ‖(hk.star.toLp (star k)) y‖ ^ 2 = _
    rw [hy]
    simp only [Pi.star_apply, norm_star]
  simpa only [heq, norm_inner_symm, hg] using hilbertBasis_hasSum_sq_inner b g

variable [SFinite μ] [SFinite ν]

theorem l2KernelOperator_hasSum_norm_sq {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) :
    HasSum (fun j => ‖l2KernelOperator hK (b j)‖ ^ 2)
      (∫ p, ‖K p‖ ^ 2 ∂(μ.prod ν)) := by
  let F : ℕ → α → ℝ := fun j x => ‖l2KernelOperator hK (b j) x‖ ^ 2
  let E : α → ℝ := fun x => ∫ y, ‖K (x, y)‖ ^ 2 ∂ν
  have hcoe : ∀ᵐ x ∂μ, ∀ j, l2KernelOperator hK (b j) x = ∫ y, K (x, y) * b j y ∂ν :=
    ae_all_iff.mpr fun j => l2KernelOperator_coeFn hK (b j)
  have hp : ∀ᵐ x ∂μ, HasSum (fun j => F j x) (E x) := by
    filter_upwards [hcoe, l2Kernel_rows_memLp hK] with x hx hk
    simpa only [F, E, hx] using l2Kernel_row_parseval hk b
  have hm (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    (Lp.aestronglyMeasurable (l2KernelOperator hK (b j))).norm.pow 2
  have hi : Integrable (fun x => ∑' j, F j x) μ := by
    apply hK.norm.integrable_sq.integral_prod_left.congr
    filter_upwards [hp] with x hx
    exact hx.tsum_eq.symm
  have hsum := hasSum_integral_of_dominated_convergence F hm
    (fun j => Filter.Eventually.of_forall fun x => by
      simp only [F, Real.norm_eq_abs, abs_pow, abs_norm, le_refl])
    (hp.mono fun x hx => hx.summable) hi hp
  convert hsum using 1
  · funext j
    exact l2Kernel_norm_sq_integral _
  · exact integral_prod _ hK.norm.integrable_sq

end ConditionalGoldbach
end
end LiLiuSource151

noncomputable section LiLiuSource152
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

theorem l2Kernel_product_memLp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : α × β => conj (f p.1) * g p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × β => conj (f p.1) * g p.2) (μ.prod ν) :=
    ((Lp.aestronglyMeasurable f).comp_fst.star).mul (Lp.aestronglyMeasurable g).comp_snd
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_mul, Complex.norm_conj, mul_pow] using
    (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq

theorem l2Kernel_pairing_integrable [SFinite μ] [SFinite ν]
    {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    Integrable (fun p : α × β => conj (f p.1) * K p * g p.2) (μ.prod ν) := by
  have hi := memLp_one_iff_integrable.mp (hK.fun_mul (l2Kernel_product_memLp f g))
  convert hi using 1
  funext p
  ring

variable [SFinite μ] [SFinite ν]

theorem l2KernelOperator_pairing {K : α × β → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    inner ℂ f (l2KernelOperator hK g) =
      ∫ p : α × β, conj (f p.1) * K p * g p.2 ∂(μ.prod ν) := by
  rw [L2.inner_def, integral_prod _ (l2Kernel_pairing_integrable hK f g)]
  apply integral_congr_ae
  filter_upwards [l2KernelOperator_coeFn hK g] with x hx
  rw [hx]
  change (∫ y, K (x, y) * g y ∂ν) * conj (f x) = _
  rw [mul_comm, ← integral_const_mul]
  congr 1
  funext y
  ring

end ConditionalGoldbach
end
end LiLiuSource152

noncomputable section LiLiuSource153
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def hilbertBasisReindex {ι κ : Type*} (b : HilbertBasis ι ℂ E) (e : κ ≃ ι) :
    HilbertBasis κ ℂ E :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    have hr : Set.range (b ∘ e) = Set.range b := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, congrArg b (e.apply_symm_apply i)⟩
    rw [hr, b.dense_span])

@[simp] theorem hilbertBasisReindex_apply {ι κ : Type*} (b : HilbertBasis ι ℂ E)
    (e : κ ≃ ι) (j : κ) : hilbertBasisReindex b e j = b (e j) :=
  congrFun (HilbertBasis.coe_mk _ _) j

def hilbertBasisProd (b : HilbertBasis ℕ ℂ E) (c : HilbertBasis ℕ ℂ F) :
    HilbertBasis (ℕ ⊕ ℕ) ℂ (WithLp 2 (E × F)) := by
  let v : ℕ ⊕ ℕ → WithLp 2 (E × F) := Sum.elim
    (fun j => WithLp.toLp 2 (b j, 0)) (fun j => WithLp.toLp 2 (0, c j))
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i <;> cases j <;>
      simp [v, WithLp.prod_inner_apply, orthonormal_iff_ite.mp b.orthonormal,
        orthonormal_iff_ite.mp c.orthonormal]
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hx₁ : x.fst = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext j
      simp only [HilbertBasis.repr_apply_apply, inner_zero_right]
      have hh := hx (v (Sum.inl j)) (Submodule.subset_span (Set.mem_range_self (Sum.inl j)))
      simpa only [v, Sum.elim_inl, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_fst, WithLp.ofLp_snd,
        inner_zero_left, add_zero] using hh
    have hx₂ : x.snd = 0 := by
      apply c.repr.injective
      apply lp.ext
      funext j
      simp only [HilbertBasis.repr_apply_apply, inner_zero_right]
      have hh := hx (v (Sum.inr j)) (Submodule.subset_span (Set.mem_range_self (Sum.inr j)))
      simpa only [v, Sum.elim_inr, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_fst, WithLp.ofLp_snd,
        inner_zero_left, zero_add] using hh
    change x = 0
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext hx₁ hx₂
  exact HilbertBasis.mkOfOrthogonalEqBot hv hspan

@[simp] theorem hilbertBasisProd_inl (b : HilbertBasis ℕ ℂ E) (c : HilbertBasis ℕ ℂ F) (j : ℕ) :
    hilbertBasisProd b c (Sum.inl j) = WithLp.toLp 2 (b j, 0) := by
  unfold hilbertBasisProd
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

@[simp] theorem hilbertBasisProd_inr (b : HilbertBasis ℕ ℂ E) (c : HilbertBasis ℕ ℂ F) (j : ℕ) :
    hilbertBasisProd b c (Sum.inr j) = WithLp.toLp 2 (0, c j) := by
  unfold hilbertBasisProd
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

def sumNatEnumeration : ℕ ≃ ℕ ⊕ ℕ := Classical.choice inferInstance

def hilbertBasisProdNat (b : HilbertBasis ℕ ℂ E) (c : HilbertBasis ℕ ℂ F) :
    HilbertBasis ℕ ℂ (WithLp 2 (E × F)) :=
  hilbertBasisReindex (hilbertBasisProd b c) sumNatEnumeration

end ConditionalGoldbach
end
end LiLiuSource153

noncomputable section LiLiuSource154
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical

abbrev BoundaryL2 := Lp ℂ 2 (volume : Measure ℝ)
abbrev BoundaryL2Pair := WithLp 2 (BoundaryL2 × BoundaryL2)

def boundaryBlockOperator (A B C D : BoundaryL2 →L[ℂ] BoundaryL2) :
    BoundaryL2Pair →L[ℂ] BoundaryL2Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ BoundaryL2 BoundaryL2).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 ℂ BoundaryL2 BoundaryL2 +
      B ∘L WithLp.sndL 2 ℂ BoundaryL2 BoundaryL2).prod
     (C ∘L WithLp.fstL 2 ℂ BoundaryL2 BoundaryL2 +
      D ∘L WithLp.sndL 2 ℂ BoundaryL2 BoundaryL2))

@[simp] theorem boundaryBlockOperator_fst (A B C D : BoundaryL2 →L[ℂ] BoundaryL2)
    (f : BoundaryL2Pair) : (boundaryBlockOperator A B C D f).fst = A f.fst + B f.snd := rfl

@[simp] theorem boundaryBlockOperator_snd (A B C D : BoundaryL2 →L[ℂ] BoundaryL2)
    (f : BoundaryL2Pair) : (boundaryBlockOperator A B C D f).snd = C f.fst + D f.snd := rfl

def boundaryKernelOperator (a b : ℝ) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume) :
    BoundaryL2Pair →L[ℂ] BoundaryL2Pair :=
  boundaryBlockOperator
    (l2KernelOperator (hK a (by simp) a (by simp)))
    (l2KernelOperator (hK a (by simp) b (by simp)))
    (l2KernelOperator (hK b (by simp) a (by simp)))
    (l2KernelOperator (hK b (by simp) b (by simp)))

theorem boundaryKernelOperator_coeFn (a b : ℝ) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (f : BoundaryL2Pair) :
    ((boundaryKernelOperator a b K hK f).fst : ℝ → ℂ) =ᵐ[volume]
      (fun t => (∫ u, K (line a t) (line a u) * f.fst u) +
        ∫ u, K (line a t) (line b u) * f.snd u) ∧
    ((boundaryKernelOperator a b K hK f).snd : ℝ → ℂ) =ᵐ[volume]
      (fun t => (∫ u, K (line b t) (line a u) * f.fst u) +
        ∫ u, K (line b t) (line b u) * f.snd u) := by
  constructor
  · filter_upwards [Lp.coeFn_add (l2KernelOperator (hK a (by simp) a (by simp)) f.fst)
        (l2KernelOperator (hK a (by simp) b (by simp)) f.snd),
      l2KernelOperator_coeFn (hK a (by simp) a (by simp)) f.fst,
      l2KernelOperator_coeFn (hK a (by simp) b (by simp)) f.snd] with t hadd h₁ h₂
    exact hadd.trans (congrArg₂ (· + ·) h₁ h₂)
  · filter_upwards [Lp.coeFn_add (l2KernelOperator (hK b (by simp) a (by simp)) f.fst)
        (l2KernelOperator (hK b (by simp) b (by simp)) f.snd),
      l2KernelOperator_coeFn (hK b (by simp) a (by simp)) f.fst,
      l2KernelOperator_coeFn (hK b (by simp) b (by simp)) f.snd] with t hadd h₁ h₂
    exact hadd.trans (congrArg₂ (· + ·) h₁ h₂)

theorem boundaryKernelOperator_hasSum_norm_sq (a b : ℝ) (hab : a ≠ b) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (c : HilbertBasis ℕ ℂ BoundaryL2) :
    HasSum (fun j => ‖boundaryKernelOperator a b K hK (hilbertBasisProdNat c c j)‖ ^ 2)
      (BoundaryKernelSquareIntegral a b K) := by
  let A := boundaryKernelOperator a b K hK
  have hleft : HasSum (fun j => ‖A (hilbertBasisProd c c (Sum.inl j))‖ ^ 2)
      ((∫ p : ℝ × ℝ, ‖K (line a p.1) (line a p.2)‖ ^ 2) +
       ∫ p : ℝ × ℝ, ‖K (line b p.1) (line a p.2)‖ ^ 2) := by
    have hh := (l2KernelOperator_hasSum_norm_sq (hK a (by simp) a (by simp)) c).add
      (l2KernelOperator_hasSum_norm_sq (hK b (by simp) a (by simp)) c)
    simpa only [hilbertBasisProd_inl, WithLp.prod_norm_sq_eq_of_L2, A, boundaryKernelOperator,
      boundaryBlockOperator_fst, boundaryBlockOperator_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      map_zero, add_zero, MeasureTheory.Measure.volume_eq_prod] using hh
  have hright : HasSum (fun j => ‖A (hilbertBasisProd c c (Sum.inr j))‖ ^ 2)
      ((∫ p : ℝ × ℝ, ‖K (line a p.1) (line b p.2)‖ ^ 2) +
       ∫ p : ℝ × ℝ, ‖K (line b p.1) (line b p.2)‖ ^ 2) := by
    have hh := (l2KernelOperator_hasSum_norm_sq (hK a (by simp) b (by simp)) c).add
      (l2KernelOperator_hasSum_norm_sq (hK b (by simp) b (by simp)) c)
    simpa only [hilbertBasisProd_inr, WithLp.prod_norm_sq_eq_of_L2, A, boundaryKernelOperator,
      boundaryBlockOperator_fst, boundaryBlockOperator_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      map_zero, zero_add, MeasureTheory.Measure.volume_eq_prod] using hh
  have hs : HasSum (fun j : ℕ ⊕ ℕ => ‖A (hilbertBasisProd c c j)‖ ^ 2)
      (BoundaryKernelSquareIntegral a b K) := by
    convert HasSum.sum (f := fun j : ℕ ⊕ ℕ => ‖A (hilbertBasisProd c c j)‖ ^ 2) hleft hright using 1
    unfold BoundaryKernelSquareIntegral
    simp only [Finset.sum_pair hab]
    simp only [MeasureTheory.Measure.volume_eq_prod]
    rw [integral_prod _ (hK a (by simp) a (by simp)).norm.integrable_sq,
      integral_prod _ (hK a (by simp) b (by simp)).norm.integrable_sq,
      integral_prod _ (hK b (by simp) a (by simp)).norm.integrable_sq,
      integral_prod _ (hK b (by simp) b (by simp)).norm.integrable_sq]
    ring
  simpa only [hilbertBasisProdNat, hilbertBasisReindex_apply, Function.comp_def, A] using
    sumNatEnumeration.hasSum_iff.mpr hs

theorem boundaryKernelOperator_hilbertSchmidt (a b : ℝ) (hab : a ≠ b) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (c : HilbertBasis ℕ ℂ BoundaryL2) :
    IsHilbertSchmidt (boundaryKernelOperator a b K hK) ∧
      hsNorm (boundaryKernelOperator a b K hK) ^ 2 = BoundaryKernelSquareIntegral a b K := by
  have hs := boundaryKernelOperator_hasSum_norm_sq a b hab K hK c
  have hHS : IsHilbertSchmidt (boundaryKernelOperator a b K hK) :=
    ⟨hilbertBasisProdNat c c, hs.summable⟩
  exact ⟨hHS, (proposition_5_3_hs_basis_independent _ hHS _).2.trans hs.tsum_eq⟩

theorem l2Kernel_cross_adjoint {K L : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 volume) (hL : MemLp L 2 volume)
    (hherm : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), L p.swap = conj (K p))
    (f g : BoundaryL2) :
    inner ℂ (l2KernelOperator hK f) g = inner ℂ f (l2KernelOperator hL g) := by
  rw [← inner_conj_symm (𝕜 := ℂ) (l2KernelOperator hK f) g,
    l2KernelOperator_pairing hK g f, l2KernelOperator_pairing hL f g, ← integral_conj]
  rw [← integral_prod_swap (fun p : ℝ × ℝ => conj (f p.1) * L p * g p.2)]
  apply integral_congr_ae
  filter_upwards [hherm] with p hp
  simp only [map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]
  rw [hp]
  ring

theorem boundaryKernelOperator_isSelfAdjoint (a b : ℝ) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hherm : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ), ∀ t u : ℝ,
      K (line y u) (line x t) = conj (K (line x t) (line y u))) :
    IsSelfAdjoint (boundaryKernelOperator a b K hK) := by
  have hp (x : ℝ) (hx : x ∈ ({a, b} : Finset ℝ)) (y : ℝ) (hy : y ∈ ({a, b} : Finset ℝ))
      (f g : BoundaryL2) :
      inner ℂ (l2KernelOperator (hK x hx y hy) f) g =
        inner ℂ f (l2KernelOperator (hK y hy x hx) g) := by
    apply l2Kernel_cross_adjoint
    exact Filter.Eventually.of_forall fun p => hherm x hx y hy p.1 p.2
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (boundaryKernelOperator a b K hK f) g =
    inner ℂ f (boundaryKernelOperator a b K hK g)
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    boundaryKernelOperator, boundaryBlockOperator_fst, boundaryBlockOperator_snd,
    inner_add_left, inner_add_right,
    hp a (by simp) a (by simp), hp a (by simp) b (by simp),
    hp b (by simp) a (by simp), hp b (by simp) b (by simp)]
  ring

end ConditionalGoldbach
end
end LiLiuSource154

noncomputable section LiLiuSource155
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def isometricCompression (J : E →ₗᵢ[ℂ] H) (B : H →L[ℂ] H) : E →L[ℂ] E :=
  J.toContinuousLinearMap.adjoint ∘L B ∘L J.toContinuousLinearMap

theorem isometricCompression_image (J : E →ₗᵢ[ℂ] H) (B : H →L[ℂ] H)
    (hR : ∀ x, B x ∈ Set.range J) (x : H) :
    J (J.toContinuousLinearMap.adjoint (B x)) = B x := by
  obtain ⟨y, hy⟩ := hR x
  have h := congrArg (fun T : E →L[ℂ] E => T y) J.adjoint_comp_self
  rw [← hy]
  change J (J.toContinuousLinearMap.adjoint (J y)) = J y
  exact congrArg J h

theorem isometricCompression_hilbertSchmidt (J : E →ₗᵢ[ℂ] H) (B : H →L[ℂ] H)
    (hB : B.IsSymmetric) (hR : ∀ x, B x ∈ Set.range J) (hHS : IsHilbertSchmidt B)
    (b : HilbertBasis ℕ ℂ E) :
    IsHilbertSchmidt (isometricCompression J B) ∧
      hsNorm (isometricCompression J B) ^ 2 = hsNorm B ^ 2 := by
  obtain ⟨c, hc⟩ := hHS
  let A := isometricCompression J B
  have himage := isometricCompression_image J B hR
  have hnorm (x : H) : ‖J.toContinuousLinearMap.adjoint (B x)‖ = ‖B x‖ := by
    rw [← J.norm_map, himage]
  have hnormA (x : E) : ‖A x‖ = ‖B (J x)‖ := hnorm (J x)
  let f : ℕ → ℕ → ℝ := fun i j => ‖inner ℂ (c j) (B (J (b i)))‖ ^ 2
  have hrow (i : ℕ) : HasSum (f i) (‖A (b i)‖ ^ 2) := by
    rw [hnormA]
    exact hilbertBasis_hasSum_sq_inner c (B (J (b i)))
  have hflip (i j : ℕ) : f i j = ‖inner ℂ (b i) (J.toContinuousLinearMap.adjoint (B (c j)))‖ ^ 2 := by
    dsimp [f]
    rw [← hB.apply_clm (c j) (J (b i))]
    nth_rw 1 [← himage (c j)]
    rw [J.inner_map_map, norm_inner_symm]
  have hcol (j : ℕ) : HasSum (fun i => f i j) (‖B (c j)‖ ^ 2) := by
    have hh := hilbertBasis_hasSum_sq_inner b (J.toContinuousLinearMap.adjoint (B (c j)))
    simpa only [← hflip, hnorm] using hh
  have hp' : Summable (fun p : ℕ × ℕ => f p.2 p.1) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    refine ⟨fun j => (hcol j).summable, ?_⟩
    convert hc using 1
    funext j
    exact (hcol j).tsum_eq
  have hp : Summable (Function.uncurry f) := ((Equiv.prodComm ℕ ℕ).summable_iff (f := Function.uncurry f)).mp hp'
  have hA : Summable (fun i => ‖A (b i)‖ ^ 2) := by
    convert hp.prod using 1
    funext i
    exact (hrow i).tsum_eq.symm
  refine ⟨⟨b, hA⟩, ?_⟩
  rw [(proposition_5_3_hs_basis_independent _ ⟨b, hA⟩ b).2,
    (proposition_5_3_hs_basis_independent B ⟨c, hc⟩ c).2]
  calc
    (∑' i, ‖A (b i)‖ ^ 2) = ∑' i, ∑' j, f i j := by simp only [(hrow _).tsum_eq]
    _ = ∑' j, ∑' i, f i j := hp.tsum_comm.symm
    _ = ∑' j, ‖B (c j)‖ ^ 2 := by simp only [(hcol _).tsum_eq]

end ConditionalGoldbach
end
end LiLiuSource155

noncomputable section LiLiuSource156
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem spectral_norm_attained (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T))
    (hne : T ≠ 0) : ∃ j, |eigenvalues T j| = ‖T‖ := by
  have normBound (M : ℝ) (hM : 0 ≤ M) :
      ‖T‖ ≤ M ↔ ∀ j, |eigenvalues T j| ≤ M := by
    simpa only [eigenvalues, dite_eq_left hT] using (Classical.choice hT).norm_le_iff M hM
  have hp : 0 < ‖T‖ := norm_pos_iff.mpr hne
  have hs := finite_large_eigenvalues T hT (‖T‖ / 2) (half_pos hp)
  have hex : ∃ j, ‖T‖ / 2 < |eigenvalues T j| := by
    by_contra! h
    have hn := (normBound _ (by positivity)).mpr h
    linarith
  have hnefin : hs.toFinset.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hs.mem_toFinset.mpr hj⟩
  obtain ⟨j, hj, hmax⟩ := hs.toFinset.exists_max_image (fun j => |eigenvalues T j|) hnefin
  refine ⟨j, le_antisymm (abs_eigenvalues_le_norm T hT j) ?_⟩
  apply (normBound _ (abs_nonneg _)).mpr
  intro k
  by_cases hk : k ∈ hs.toFinset
  · exact hmax k hk
  · have hk' : |eigenvalues T k| ≤ ‖T‖ / 2 := by
      simpa only [hs.mem_toFinset, Set.mem_ofPred_eq, not_lt] using hk
    exact hk'.trans (le_of_lt (hs.mem_toFinset.mp hj))

theorem spectral_norm_spec (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) :
    ‖T‖ = sSup (Set.range (fun j => |eigenvalues T j|)) ∧
      (T ≠ 0 → ∃ j, |eigenvalues T j| = ‖T‖) :=
  ⟨norm_eq_ciSup_abs_eigenvalues T hT, spectral_norm_attained T hT⟩

end ConditionalGoldbach
end
end LiLiuSource156

noncomputable section LiLiuSource157
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical

theorem hardyBoundaryCompression_hilbertSchmidt {a b : ℝ} (hab : a < b)
    (B : HardyBoundarySpace →L[ℂ] HardyBoundarySpace) (hB : B.IsSymmetric)
    (hR : ∀ f, B f ∈ Set.range (hardyTraceIsometry hab)) (hHS : IsHilbertSchmidt B)
    (c : HilbertBasis ℕ ℂ (HardySpace a b)) :
    IsHilbertSchmidt (hardyBoundaryCompression hab B) ∧
      hsNorm (hardyBoundaryCompression hab B) ^ 2 = hsNorm B ^ 2 :=
  isometricCompression_hilbertSchmidt (hardyTraceIsometry hab) B hB hR hHS c

theorem hardyBoundaryKernel_spectral_spec {a : ℝ} (ha : a < beta) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hherm : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ), ∀ t u : ℝ,
      K (line y u) (line x t) = conj (K (line x t) (line y u)))
    (hR : ∀ f, boundaryKernelOperator a beta K hK f ∈ Set.range (hardyTraceIsometry ha))
    (b : HilbertBasis ℕ ℂ BoundaryL2) (c : HilbertBasis ℕ ℂ (HardySpace a beta)) :
    let T := hardyBoundaryCompression ha (boundaryKernelOperator a beta K hK)
    IsCompactOperator T ∧ IsSelfAdjoint T ∧ IsHilbertSchmidt T ∧ Nonempty (SpectralData T) ∧
      (∑' j, eigenvalues T j ^ 2) = hsNorm T ^ 2 ∧
      hsNorm T ^ 2 = BoundaryKernelSquareIntegral a beta K ∧
      ‖T‖ = sSup (Set.range (fun j => |eigenvalues T j|)) ∧
      (T ≠ 0 → ∃ j, |eigenvalues T j| = ‖T‖) := by
  let B := boundaryKernelOperator a beta K hK
  have hB : IsSelfAdjoint B := boundaryKernelOperator_isSelfAdjoint a beta K hK hherm
  have hBS := boundaryKernelOperator_hilbertSchmidt a beta ha.ne K hK b
  have hT := hardyBoundaryCompression_hilbertSchmidt ha B hB.isSymmetric hR hBS.1 c
  have hself := hardyBoundaryCompression_selfAdjoint ha hB
  have hspec := hT.1.spectralData hself.isSymmetric
  refine ⟨hT.1.isCompactOperator, hself, hT.1, hspec, ?_, hT.2.trans hBS.2,
    (spectral_norm_spec _ hspec).1, (spectral_norm_spec _ hspec).2⟩
  change (∑' j, eigenvalues (hardyBoundaryCompression ha B) j ^ 2) = _
  simpa only [eigenvalues, dite_eq_left hspec] using (Classical.choice hspec).hsNorm_sq.symm

end ConditionalGoldbach
end
end LiLiuSource157

noncomputable section LiLiuSource158
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex InnerProductSpace
namespace ConditionalGoldbach
open scoped Classical

theorem exists_nat_hilbertBasis_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (v : ℕ → H) (hv : LinearIndependent ℂ v) : Nonempty (HilbertBasis ℕ ℂ H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have : DiscreteTopology w := DiscreteTopology.of_forall_le_dist (r := 1) zero_lt_one (by
    intro x y hxy
    have hn := norm_sub_sq (𝕜 := ℂ) (b x) (b y)
    rw [b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero hxy] at hn
    have hd : dist x y = ‖b x - b y‖ := by rw [hb, Subtype.dist_eq, dist_eq_norm]
    rw [hd]
    simp only [map_zero, mul_zero, sub_zero, one_pow] at hn
    nlinarith [norm_nonneg (b x - b y)])
  have : Countable w := countable_of_Lindelof_of_discrete
  have : Infinite w := by
    by_contra h
    have : Finite w := not_infinite_iff_finite.mp h
    let : Fintype w := Fintype.ofFinite w
    have : Module.Finite ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have : Finite ℕ := hv.finite
    exact not_finite ℕ
  exact ⟨hilbertBasisReindex b (Classical.choice inferInstance : ℕ ≃ w)⟩

theorem real_l2_exists_nat_hilbertBasis (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hμ : (volume : Measure ℝ) ≪ μ) : Nonempty (HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let v : ℕ → Lp ℂ 2 μ := fun n => indicatorConstLp 2
    (s := Ioc (n : ℝ) (n + 1)) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)
  have hv0 (n : ℕ) : v n ≠ 0 := by
    have hm : μ (Ioc (n : ℝ) (n + 1)) ≠ 0 := by
      intro hz
      have hz' := hμ hz
      rw [Real.volume_Ioc] at hz'
      norm_num at hz'
    have hp : 0 < ‖v n‖ := by
      dsimp only [v]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos
        (ENNReal.toReal_pos hm measure_Ioc_lt_top.ne) _)
    exact norm_ne_zero_iff.mp hp.ne'
  have horth : Pairwise (fun i j => inner ℂ (v i) (v j) = 0) := by
    intro i j hij
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℂ)) (μ := μ)
        (s := Ioc (i : ℝ) (i + 1)),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℂ)) (μ := μ)
        (s := Ioc (j : ℝ) (j + 1))] with t hi hj
    change inner ℂ (v i t) (v j t) = 0
    change (indicatorConstLp 2 measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)) t = _ at hi
    change (indicatorConstLp 2 measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)) t = _ at hj
    dsimp only [v]
    rw [hi, hj]
    change inner ℂ ((Ioc (i : ℝ) (i + 1)).indicator (fun _ => (1 : ℂ)) t)
      ((Ioc (j : ℝ) (j + 1)).indicator (fun _ => (1 : ℂ)) t) = 0
    · by_cases hti : t ∈ Ioc (i : ℝ) (i + 1)
      · have htj : t ∉ Ioc (j : ℝ) (j + 1) := by
          intro htj
          rcases lt_or_gt_of_ne hij with hij | hji
          · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
            linarith [hti.2, htj.1]
          · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
            linarith [htj.2, hti.1]
        simp [Set.indicator_of_notMem htj]
      · simp [Set.indicator_of_notMem hti]
  exact exists_nat_hilbertBasis_of_linearIndependent v
    (linearIndependent_of_ne_zero_of_inner_eq_zero hv0 horth)

theorem boundaryL2_exists_nat_hilbertBasis : Nonempty (HilbertBasis ℕ ℂ BoundaryL2) :=
  real_l2_exists_nat_hilbertBasis volume Measure.AbsolutelyContinuous.rfl

theorem hardySpace_exists_nat_hilbertBasis (a b : ℝ) :
    Nonempty (HilbertBasis ℕ ℂ (HardySpace a b)) := by
  have : IsLocallyFiniteMeasure (hardyMeasure a b) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (hardyWeight_continuous a b)
  exact real_l2_exists_nat_hilbertBasis _ (volume_absolutelyContinuous_hardyMeasure a b)

theorem hardyBoundaryKernel_spectral_spec_no_basis {a : ℝ} (ha : a < beta) (K : ℂ → ℂ → ℂ)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hherm : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ), ∀ t u : ℝ,
      K (line y u) (line x t) = conj (K (line x t) (line y u)))
    (hR : ∀ f, boundaryKernelOperator a beta K hK f ∈ Set.range (hardyTraceIsometry ha)) :
    let T := hardyBoundaryCompression ha (boundaryKernelOperator a beta K hK)
    IsCompactOperator T ∧ IsSelfAdjoint T ∧ IsHilbertSchmidt T ∧ Nonempty (SpectralData T) ∧
      (∑' j, eigenvalues T j ^ 2) = hsNorm T ^ 2 ∧
      hsNorm T ^ 2 = BoundaryKernelSquareIntegral a beta K ∧
      ‖T‖ = sSup (Set.range (fun j => |eigenvalues T j|)) ∧
      (T ≠ 0 → ∃ j, |eigenvalues T j| = ‖T‖) :=
  hardyBoundaryKernel_spectral_spec ha K hK hherm hR
    (Classical.choice boundaryL2_exists_nat_hilbertBasis)
    (Classical.choice (hardySpace_exists_nat_hilbertBasis a beta))

end ConditionalGoldbach
end
end LiLiuSource158

noncomputable section LiLiuSource159
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

def HasHardyKernelColumns {a b : ℝ} (hab : a < b) (K : ℂ → ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re ∈ Icc a b → ∃ g : HardySpace a b,
    (∀ z ∈ strip a b, fourierLaplace g z = K z s) ∧
    ((boundaryTraces hab g).1 =ᵐ[volume] fun t => K (line a t) s) ∧
    ((boundaryTraces hab g).2 =ᵐ[volume] fun t => K (line b t) s)

lemma hardyKernelColumns_of_majorant {a b : ℝ} (hab : a < b) (K : ℂ → ℂ → ℂ)
    (hhol : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableOn ℂ (fun z => K z s) (strip a b))
    (hc : ∀ s : ℂ, s.re ∈ Icc a b → ContinuousOn (fun z => K z s) {z : ℂ | z.re ∈ Icc a b})
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ∃ M : ℝ → ℝ,
      Integrable M ∧ ∀ x ∈ Icc a b, ∀ t : ℝ, ‖K (line x t) s‖ ^ 2 ≤ M t) :
    HasHardyKernelColumns hab K := by
  intro s hs
  obtain ⟨M, hM, hbound⟩ := hbound s hs
  exact hardy_column_of_closedStrip_majorant hab (hhol s hs) (hc s hs) hM hbound

lemma hardyBoundary_inner_column {a b : ℝ} (hab : a < b) (K : ℂ → ℂ → ℂ)
    (hK : HermitianKernel K) (g : HardySpace a b) (s : ℂ)
    (hga : (boundaryTraces hab g).1 =ᵐ[volume] fun t => K (line a t) s)
    (hgb : (boundaryTraces hab g).2 =ᵐ[volume] fun t => K (line b t) s)
    (f : HardyBoundarySpace) :
    inner ℂ (hardyTraceIsometry hab g) f =
      (∫ t : ℝ, K s (line a t) * f.fst t) + ∫ t : ℝ, K s (line b t) * f.snd t := by
  change inner ℂ (WithLp.toLp 2 (boundaryTraces hab g)) f = _
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hga] with t ht
    simp only [RCLike.inner_apply]
    rw [ht, ← hK s (line a t), mul_comm]
    rfl
  · apply integral_congr_ae
    filter_upwards [hgb] with t ht
    simp only [RCLike.inner_apply]
    rw [ht, ← hK s (line b t), mul_comm]
    rfl

lemma boundaryKernelOperator_kills_trace_orthogonal {a b : ℝ} (hab : a < b)
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns hab K)
    (f : HardyBoundarySpace)
    (hf : f ∈ (hardyTraceIsometry hab).toLinearMap.rangeᗮ) :
    boundaryKernelOperator a b K hK f = 0 := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) :
      (∫ u : ℝ, K (line x t) (line a u) * f.fst u) +
        ∫ u : ℝ, K (line x t) (line b u) * f.snd u = 0 := by
    have hs : (line x t).re ∈ Icc a b := by simpa [line] using hx
    obtain ⟨g, _, hga, hgb⟩ := hcol (line x t) hs
    rw [← hardyBoundary_inner_column hab K hherm g (line x t) hga hgb f]
    exact (Submodule.mem_orthogonal _ _).mp hf _ ⟨g, rfl⟩
  obtain ⟨ha, hb⟩ := boundaryKernelOperator_coeFn a b K hK f
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [ha, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht hz
    change (boundaryKernelOperator a b K hK f).fst t = _
    rw [ht, hp a ⟨le_rfl, hab.le⟩ t]
    exact hz.symm
  · apply Lp.ext
    filter_upwards [hb, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht hz
    change (boundaryKernelOperator a b K hK f).snd t = _
    rw [ht, hp b ⟨hab.le, le_rfl⟩ t]
    exact hz.symm

lemma boundaryKernelOperator_range_hardy {a b : ℝ} (hab : a < b)
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns hab K) (f : HardyBoundarySpace) :
    boundaryKernelOperator a b K hK f ∈ Set.range (hardyTraceIsometry hab) := by
  let S := (hardyTraceIsometry hab).toLinearMap.range
  have hclosed : IsClosed (S : Set HardyBoundarySpace) := (hardyTraceIsometry hab).isometry.isClosedEmbedding.isClosed_range
  have he : Sᗮᗮ = S := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hclosed.submodule_topologicalClosure_eq]
  change boundaryKernelOperator a b K hK f ∈ S
  rw [← he, Submodule.mem_orthogonal]
  intro g hg
  have hs := (boundaryKernelOperator_isSelfAdjoint a b K hK
    (fun x _ y _ t u => hherm (line y u) (line x t))).isSymmetric
  calc
    inner ℂ g (boundaryKernelOperator a b K hK f) =
        inner ℂ (boundaryKernelOperator a b K hK g) f := (hs g f).symm
    _ = 0 := by rw [boundaryKernelOperator_kills_trace_orthogonal hab K hherm hK hcol g hg,
      inner_zero_left]

lemma boundaryKernelOperator_trace_evaluation {a b : ℝ} (hab : a < b)
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns hab K) (s : ℂ) (hs : s ∈ strip a b)
    (g : HardySpace a b)
    (hga : (boundaryTraces hab g).1 =ᵐ[volume] fun t => K (line a t) s)
    (hgb : (boundaryTraces hab g).2 =ᵐ[volume] fun t => K (line b t) s) :
    boundaryKernelOperator a b K hK (hardyTraceIsometry hab (evaluationVector s)) =
      hardyTraceIsometry hab g := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) :
      (∫ u : ℝ, K (line x t) (line a u) * (boundaryTraces hab (evaluationVector s)).1 u) +
        ∫ u : ℝ, K (line x t) (line b u) * (boundaryTraces hab (evaluationVector s)).2 u =
          K (line x t) s := by
    have hz : (line x t).re ∈ Icc a b := by simpa [line] using hx
    obtain ⟨gz, hgz, hgza, hgzb⟩ := hcol (line x t) hz
    change (∫ u : ℝ, K (line x t) (line a u) *
        (hardyTraceIsometry hab (evaluationVector s)).fst u) +
      ∫ u : ℝ, K (line x t) (line b u) *
        (hardyTraceIsometry hab (evaluationVector s)).snd u = _
    rw [← hardyBoundary_inner_column hab K hherm gz (line x t) hgza hgzb,
      (hardyTraceIsometry hab).inner_map_map]
    calc
      inner ℂ gz (evaluationVector s) = conj (inner ℂ (evaluationVector s) gz) :=
        (inner_conj_symm _ _).symm
      _ = conj (fourierLaplace gz s) := by rw [evaluationVector_spec hs]; rfl
      _ = K (line x t) s := by rw [hgz s hs, ← hherm (line x t) s]
  obtain ⟨ha, hb⟩ := boundaryKernelOperator_coeFn a b K hK
    (hardyTraceIsometry hab (evaluationVector s))
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [ha, hga] with t ht hg
    change (boundaryKernelOperator a b K hK (hardyTraceIsometry hab (evaluationVector s))).fst t = _
    rw [ht]
    exact (hp a ⟨le_rfl, hab.le⟩ t).trans hg.symm
  · apply Lp.ext
    filter_upwards [hb, hgb] with t ht hg
    change (boundaryKernelOperator a b K hK (hardyTraceIsometry hab (evaluationVector s))).snd t = _
    rw [ht]
    exact (hp b ⟨hab.le, le_rfl⟩ t).trans hg.symm

lemma hardyBoundaryCompression_represents {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns ha K) :
    RepresentsKernel ha N K (hardyBoundaryCompression ha (boundaryKernelOperator a beta K hK)) := by
  intro f s hs
  obtain ⟨g, hg, hga, hgb⟩ := hcol s ⟨hs.1.le, hs.2.le⟩
  rw [evaluationVector_spec hs]
  change inner ℂ (evaluationVector s)
    (hardyBoundaryCompression ha (boundaryKernelOperator a beta K hK) f) = _
  rw [hardyBoundaryCompression_inner]
  have hself := (boundaryKernelOperator_isSelfAdjoint a beta K hK
    (fun x _ y _ t u => hherm (line y u) (line x t))).isSymmetric
  calc
    inner ℂ (hardyTraceIsometry ha (evaluationVector s))
        (boundaryKernelOperator a beta K hK (hardyTraceIsometry ha f)) =
      inner ℂ (boundaryKernelOperator a beta K hK (hardyTraceIsometry ha (evaluationVector s)))
        (hardyTraceIsometry ha f) := (hself _ _).symm
    _ = inner ℂ (hardyTraceIsometry ha g) (hardyTraceIsometry ha f) := by
      rw [boundaryKernelOperator_trace_evaluation ha K hherm hK hcol s hs g hga hgb]
    _ = kernelAction ha N K f s := hardyBoundary_inner_column ha K hherm g s hga hgb _

lemma kernelOperator_eq_boundaryCompression {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns ha K) :
    kernelOperator ha N K = hardyBoundaryCompression ha (boundaryKernelOperator a beta K hK) :=
  kernelOperator_eq_of_represents ha N (hardyBoundaryCompression_represents ha N K hherm hK hcol)

lemma kernelOperator_pairing_of_hardyColumns {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns ha K) (s z : ℂ)
    (hs : s ∈ strip a beta) (hz : z ∈ strip a beta) :
    K s z = paperInner (kernelOperator ha N K (evaluationVector z)) (evaluationVector s) := by
  apply kernelOperator_pairing_of_columns ha N K hherm
    ⟨_, hardyBoundaryCompression_represents ha N K hherm hK hcol⟩
    (fun w hw => hcol w ⟨hw.1.le, hw.2.le⟩) s z hs hz

lemma kernelOperator_spec_of_hardyColumns {a : ℝ} (ha : a < beta) (N : ℕ) [NeZero N]
    (K : ℂ → ℂ → ℂ) (hherm : HermitianKernel K)
    (hK : ∀ x ∈ ({a, beta} : Finset ℝ), ∀ y ∈ ({a, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume)
    (hcol : HasHardyKernelColumns ha K) :
    let T := kernelOperator ha N K
    RepresentsKernel ha N K T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      IsHilbertSchmidt T ∧ Nonempty (SpectralData T) ∧
      (∑' j, eigenvalues T j ^ 2) = hsNorm T ^ 2 ∧
      hsNorm T ^ 2 = BoundaryKernelSquareIntegral a beta K ∧
      ‖T‖ = sSup (Set.range (fun j => |eigenvalues T j|)) ∧
      (T ≠ 0 → ∃ j, |eigenvalues T j| = ‖T‖) := by
  dsimp only
  rw [kernelOperator_eq_boundaryCompression ha N K hherm hK hcol]
  exact ⟨hardyBoundaryCompression_represents ha N K hherm hK hcol,
    hardyBoundaryKernel_spectral_spec_no_basis ha K hK
      (fun x _ y _ t u => hherm (line y u) (line x t))
      (boundaryKernelOperator_range_hardy ha K hherm hK hcol)⟩

end ConditionalGoldbach
end
end LiLiuSource159

noncomputable section LiLiuSource160
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace ConditionalGoldbach

lemma hardyKernel_inputs_of_majorant {a b : ℝ} (hab : a < b) (K : ℂ → ℂ → ℂ)
    (hc : ContinuousOn (Function.uncurry K)
      {p : ℂ × ℂ | p.1.re ∈ Icc a b ∧ p.2.re ∈ Icc a b})
    (hhol : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableOn ℂ (fun z => K z s) (strip a b))
    (M : ℝ → ℝ) (hM : Integrable M)
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v t : ℝ,
      ‖K (line x v) (line y t)‖ ^ 2 ≤ M v * M t) :
    (∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume) ∧
      HasHardyKernelColumns hab K := by
  constructor
  · intro x hx y hy
    have hxi : x ∈ Icc a b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hyi : y ∈ Icc a b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hcont : Continuous (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) := by
      apply hc.comp_continuous (show Continuous (fun p : ℝ × ℝ => (line x p.1, line y p.2)) by
        unfold line; fun_prop)
      intro p
      simpa [line] using And.intro hxi hyi
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    have hi : Integrable (fun p : ℝ × ℝ => M p.1 * M p.2) volume := by
      simpa only [smul_eq_mul, Measure.volume_eq_prod] using hM.smul_prod hM
    apply hi.mono' (hcont.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with p
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_sq] using hbound x hxi y hyi p.1 p.2
  · apply hardyKernelColumns_of_majorant hab K hhol
    · intro s hs
      exact hc.comp (f := fun z : ℂ => (z, s)) (by fun_prop)
        (by intro z hz; exact ⟨hz, hs⟩)
    · intro s hs
      refine ⟨fun t => M t * M s.im, hM.mul_const _, ?_⟩
      intro x hx t
      have he : line s.re s.im = s := by apply Complex.ext <;> simp [line]
      simpa only [he] using hbound x hx s.re hs t s.im

lemma hardy_decay_integrable : Integrable (fun t : ℝ => (1 + |t|) ^ (- (3 / 2 : ℝ))) := by
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (μ := (volume : Measure ℝ)) (by norm_num :
      (Module.finrank ℝ ℝ : ℝ) < (3 / 2 : ℝ)))

lemma hardyKernel_inputs_of_power_bound {a b : ℝ} (hab : a < b) (K : ℂ → ℂ → ℂ)
    (hc : ContinuousOn (Function.uncurry K)
      {p : ℂ × ℂ | p.1.re ∈ Icc a b ∧ p.2.re ∈ Icc a b})
    (hhol : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableOn ℂ (fun z => K z s) (strip a b))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v t : ℝ,
      ‖K (line x v) (line y t)‖ ^ 2 ≤
        C * (1 + |v|) ^ (- (3 / 2 : ℝ)) * (1 + |t|) ^ (- (3 / 2 : ℝ))) :
    (∀ x ∈ ({a, b} : Finset ℝ), ∀ y ∈ ({a, b} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => K (line x p.1) (line y p.2)) 2 volume) ∧
      HasHardyKernelColumns hab K := by
  apply hardyKernel_inputs_of_majorant hab K hc hhol
    (fun t => Real.sqrt C * (1 + |t|) ^ (- (3 / 2 : ℝ)))
    (hardy_decay_integrable.const_mul _)
  intro x hx y hy v t
  convert hbound x hx y hy v t using 1
  rw [show Real.sqrt C * (1 + |v|) ^ (- (3 / 2 : ℝ)) *
      (Real.sqrt C * (1 + |t|) ^ (- (3 / 2 : ℝ))) =
      (Real.sqrt C)^2 * (1 + |v|) ^ (- (3 / 2 : ℝ)) * (1 + |t|) ^ (- (3 / 2 : ℝ)) by ring,
    Real.sq_sqrt hC]

end ConditionalGoldbach
end
end LiLiuSource160

noncomputable section LiLiuSource161
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate BigOperators
namespace ConditionalGoldbach

lemma weightedKernel_closed_joint_continuous (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) :
    ContinuousOn (Function.uncurry (weightedKernel N))
      {p : ℂ × ℂ | p.1.re ∈ Icc (alpha N) beta ∧ p.2.re ∈ Icc (alpha N) beta} := by
  have hN : 0 < N := by have := (large_parameters hlarge).1; omega
  have hc := (weightedKernel_conj_differentiableOn N hN hGRH).continuousOn
  have hj : ContinuousOn (fun p : ℂ × ℂ => weightedKernel N p.1 (conj (conj p.2)))
      {p : ℂ × ℂ | p.1.re ∈ Icc (alpha N) beta ∧ p.2.re ∈ Icc (alpha N) beta} := by
    apply hc.comp (f := fun p : ℂ × ℂ => (p.1, conj p.2)) (by fun_prop)
    intro p hp
    exact large_closed_strip_subset hlarge ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  change ContinuousOn (fun p : ℂ × ℂ => weightedKernel N p.1 p.2) _
  simpa only [Complex.conj_conj] using hj

lemma weightedKernel_inputs_of_growth (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta)
    (L Z : ℝ) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hlog : ∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖logDerivative χ s‖ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2)
    (hζ : ∀ w : ℂ, w.re ∈ Icc (3 / 4) (1 - 2 * alpha N) →
      ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ)) :
    (∀ x ∈ ({alpha N, beta} : Finset ℝ), ∀ y ∈ ({alpha N, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => weightedKernel N (line x p.1) (line y p.2)) 2 volume) ∧
      HasHardyKernelColumns ha (weightedKernel N) := by
  have hN4 := (large_parameters hlarge).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog' : ∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖logDerivative χ s‖ ≤ (L * (64 * (2 * N) ^ (1 / 4 : ℝ))) *
        (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    intro χ hχ s hs
    calc
      _ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2 := hlog χ hχ s hs
      _ ≤ L * ((64 * (2 * N) ^ (1 / 4 : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (logarithm_square_le_quarter_power hN1 s.im) hL
      _ = _ := by ring
  obtain ⟨P, hP, hchar⟩ := characterKernel_power_bound N _ (by positivity) hlog'
  obtain ⟨Q, hQ, hmodel⟩ := continuedModel_power_bound (large_alpha_pos hlarge) ha N hN4 Z hZ hζ
  obtain ⟨C, hC, hR⟩ := residual_power_bound_of_components (large_alpha_pos hlarge) N P Q hP hQ hchar hmodel
  apply hardyKernel_inputs_of_power_bound ha (weightedKernel N)
    (weightedKernel_closed_joint_continuous N hlarge hGRH)
    (fun z hz => (weightedKernel_closed_column_regular N hlarge hGRH z hz).1)
    (16 * C ^ 2) (by positivity)
  exact weightedKernel_power_bound_of_residual (large_alpha_pos hlarge).le N C hC hR

lemma residualOperator_spec_of_growth (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta)
    (L Z : ℝ) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hlog : ∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖logDerivative χ s‖ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2)
    (hζ : ∀ w : ℂ, w.re ∈ Icc (3 / 4) (1 - 2 * alpha N) →
      ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ)) :
    (∀ x ∈ ({alpha N, beta} : Finset ℝ), ∀ y ∈ ({alpha N, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => weightedKernel N (line x p.1) (line y p.2)) 2 volume) ∧
    RepresentsKernel ha N (weightedKernel N) (residualOperator ha N) ∧
    IsCompactOperator (residualOperator ha N) ∧ IsSelfAdjoint (residualOperator ha N) ∧
    IsHilbertSchmidt (residualOperator ha N) ∧ Nonempty (SpectralData (residualOperator ha N)) ∧
    (∑' j, eigenvalues (residualOperator ha N) j ^ 2) = hsNorm (residualOperator ha N) ^ 2 ∧
    hsNorm (residualOperator ha N) ^ 2 = BoundaryKernelSquareIntegral (alpha N) beta (weightedKernel N) ∧
    ‖residualOperator ha N‖ = sSup (Set.range (fun j => |eigenvalues (residualOperator ha N) j|)) ∧
    (residualOperator ha N ≠ 0 → ∃ j, |eigenvalues (residualOperator ha N) j| = ‖residualOperator ha N‖) := by
  obtain ⟨hK, hcol⟩ := weightedKernel_inputs_of_growth N hlarge hGRH ha L Z hL hZ hlog hζ
  exact ⟨hK, kernelOperator_spec_of_hardyColumns ha N (weightedKernel N) (weightedKernel_hermitian N) hK hcol⟩

lemma residualOperator_pairing_of_growth (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta)
    (L Z : ℝ) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hlog : ∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖logDerivative χ s‖ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2)
    (hζ : ∀ w : ℂ, w.re ∈ Icc (3 / 4) (1 - 2 * alpha N) →
      ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ))
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    weightedKernel N s z = paperInner (residualOperator ha N (evaluationVector z)) (evaluationVector s) := by
  obtain ⟨hK, hcol⟩ := weightedKernel_inputs_of_growth N hlarge hGRH ha L Z hL hZ hlog hζ
  exact kernelOperator_pairing_of_hardyColumns ha N (weightedKernel N) (weightedKernel_hermitian N) hK hcol s z hs hz

end ConditionalGoldbach
end
end LiLiuSource161

noncomputable section LiLiuSource163
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def zetaFractionTail (s : ℂ) (X : ℝ) : ℂ :=
  ∫ t in Ioi X, ((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))

lemma zetaFractionTail_integrable {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))) (Ioi X) :=
  (zetaFractionIntegral_integrable hs).mono_set (Ioi_subset_Ioi hX)

lemma zetaFractionTail_norm {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖zetaFractionTail s X‖ ≤ X^(-s.re)/s.re := by
  have hX0 : 0 < X := by linarith
  unfold zetaFractionTail
  calc
    _ ≤ ∫ t in Ioi X, ‖((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi X, t^(-s.re-1) := by
      apply integral_mono_ae (zetaFractionTail_integrable hs hX).norm
        (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hX0)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hX0.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      calc
        _ ≤ 1*t^(-(s.re+1)) := mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (by positivity)
        _ = _ := by rw [one_mul]; congr 1; ring
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hX0]
      simp only [sub_add_cancel, neg_div_neg_eq]

lemma zetaFractionTail_split {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    zetaFractionIntegral s =
      (∫ t in (1 : ℝ)..X, ((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))) + zetaFractionTail s X := by
  rw [zetaFractionIntegral_eq, zetaFractionTail]
  exact (intervalIntegral.integral_interval_add_Ioi (zetaFractionIntegral_integrable hs)
    (zetaFractionTail_integrable hs hX)).symm

lemma zeta_partial_abel (m : ℕ) (hm : 1 ≤ m) (s : ℂ) (hs : s ≠ 0) :
    (∑ n ∈ Finset.Icc 1 m, (n : ℂ)^(-s)) = (m : ℂ)^(1-s) +
      s * ∫ t in (1 : ℝ)..(m : ℝ), (Nat.floor t : ℂ)*(t : ℂ)^(-(s+1)) := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else 1
  have hc (n : ℕ) : c n = 1-(if n=0 then 1 else 0) := by by_cases h : n=0 <;> simp [c,h]
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 0 n, c k) = n := by
    simp_rw [hc, Finset.sum_sub_distrib]
    simp
  have hd (t : ℝ) (ht : t ∈ Icc (1 : ℝ) m) :
      deriv (fun x : ℝ => (x : ℂ)^(-s)) t = (-s)*(t : ℂ)^(-s-1) :=
    Complex.deriv_ofReal_cpow_const (-s) (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hdif (t : ℝ) (ht : t ∈ Icc (1 : ℝ) m) :
      DifferentiableAt ℝ (fun x : ℝ => (x : ℂ)^(-s)) t :=
    (hasDerivAt_ofReal_cpow_const (by linarith [ht.1]) (neg_ne_zero.mpr hs)).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t : ℂ)^(-s-1)) (Icc (1 : ℝ) m) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (-s-1)
      (Or.inr (by linarith [ht.1])))).continuousWithinAt
  have hint : IntegrableOn (deriv (fun x : ℝ => (x : ℂ)^(-s))) (Icc (1 : ℝ) m) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have he := sum_mul_eq_sub_integral_mul₀' c (by simp [c]) m hdif hint
  push_cast at he
  rw [hsum] at he
  have hleft : (∑ k ∈ Finset.Icc 0 m, (k : ℂ)^(-s)*c k) =
      ∑ k ∈ Finset.Icc 1 m, (k : ℂ)^(-s) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m)]
    rw [Finset.sum_insert (by simp)]
    simp only [c, ite_eq_left rfl, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ite_eq_right (by have := (Finset.mem_Icc.mp hk).1; omega), mul_one]
  rw [hleft] at he
  have hpow : (m : ℂ)^(-s)*(m : ℂ) = (m : ℂ)^(1-s) := by
    nth_rw 2 [← Complex.cpow_one (m : ℂ)]
    rw [← Complex.cpow_add _ _ (by exact_mod_cast (show m ≠ 0 by omega))]
    congr 1
    ring
  rw [hpow] at he
  have heint : (∫ t in Ioc (1 : ℝ) (m : ℝ),
      deriv (fun x : ℝ => (x : ℂ)^(-s)) t * ∑ k ∈ Finset.Icc 0 (Nat.floor t), c k) =
      -s * ∫ t in (1 : ℝ)..(m : ℝ), (Nat.floor t : ℂ)*(t : ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hm), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t ⟨ht.1.le,ht.2⟩, hsum]
    rw [show -(s+1)=-s-1 by ring]
    ring
  rw [heint] at he
  rw [he]
  ring

lemma zeta_truncated_formula (m : ℕ) (hm : 1 ≤ m) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 m, (n : ℂ)^(-s)) +
      (m : ℂ)^(1-s)/(s-1) - s*zetaFractionTail s m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hzero : (0 : ℝ) ∉ uIcc (1 : ℝ) m := by
    rw [uIcc_of_le hmR]
    simp
  have hiP : IntervalIntegrable (fun t : ℝ => (t : ℂ)^(-s)) volume 1 m :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hzero)
  have hiF : IntervalIntegrable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))) volume 1 m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hmR).mpr
      ((zetaFractionIntegral_integrable hs).mono_set Ioc_subset_Ioi_self)
  have heq : (∫ t in (1 : ℝ)..(m : ℝ), (Nat.floor t : ℂ)*(t : ℂ)^(-(s+1))) =
      (∫ t in (1 : ℝ)..(m : ℝ), (t : ℂ)^(-s)) -
      (∫ t in (1 : ℝ)..(m : ℝ), ((Int.fract t : ℝ) : ℂ)*(t : ℂ)^(-(s+1))) := by
    rw [← intervalIntegral.integral_sub hiP hiF]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hmR] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
    have hfloor : (Nat.floor t : ℝ)+Int.fract t = t := by
      rw [natCast_floor_eq_intCast_floor (by linarith [ht.1])]
      exact Int.floor_add_fract t
    have hc := congrArg Complex.ofReal hfloor
    push_cast at hc
    have hpow : (t : ℂ)*(t : ℂ)^(-(s+1)) = (t : ℂ)^(-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp only
    rw [← hpow]
    linear_combination (t : ℂ)^(-(s+1))*hc
  have hP : (∫ t in (1 : ℝ)..(m : ℝ), (t : ℂ)^(-s)) =
      ((m : ℂ)^(1-s)-1)/(1-s) := by
    rw [integral_cpow (Or.inr ⟨by intro he; apply hs1; linear_combination -he,hzero⟩)]
    simp only [show -s+1=1-s by ring, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_natCast]
  have hab := zeta_partial_abel m hm s (Complex.ne_zero_of_re_pos hs)
  rw [heq, hP] at hab
  rw [riemannZeta_fraction_formula hs hs1, zetaFractionTail_split hs hmR, hab]
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [show 1-s = -(s-1) by ring, div_neg]
  field_simp; ring

lemma zeta_partial_three_quarter_bound (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, (n : ℝ)^(-(3/4 : ℝ))) ≤ 4*(m : ℝ)^(1/4 : ℝ) := by
  have ha : AntitoneOn (fun t : ℝ => t^(-(3/4 : ℝ))) (Icc (1 : ℝ) m) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have hi := AntitoneOn.sum_le_integral_Ico (f := fun t : ℝ => t^(-(3/4 : ℝ))) hm (by simpa using ha)
  have hshift : (∑ n ∈ Finset.Ico 1 m, ((n+1 : ℕ) : ℝ)^(-(3/4 : ℝ))) =
      ∑ n ∈ Finset.Icc 2 m, (n : ℝ)^(-(3/4 : ℝ)) := by
    rw [Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ)^(-(3/4 : ℝ))) 1 m 1]
    congr 1
  rw [hshift, integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(3/4 : ℝ)))] at hi
  norm_num at hi
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hm, Finset.sum_insert (by simp)]
  norm_num
  linarith

lemma zeta_partial_norm_bound (m : ℕ) (hm : 1 ≤ m) (s : ℂ) (hs : 3/4 ≤ s.re) :
    ‖∑ n ∈ Finset.Icc 1 m, (n : ℂ)^(-s)‖ ≤ 4*(m : ℝ)^(1/4 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 m, ‖(n : ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ)^(-(3/4 : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < n := by linarith
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ ≤ _ := zeta_partial_three_quarter_bound m hm

lemma riemannZeta_three_quarter_growth {hi : ℝ} {s : ℂ}
    (hlo : 3/4 ≤ s.re) (hhi : s.re ≤ hi) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (5+(4/3)*(hi+1))*(1+|s.im|)^(1/4 : ℝ) := by
  let T : ℝ := |s.im|
  let m : ℕ := Nat.ceil T
  have hT : 1 ≤ T := ht
  have hT0 : 0 < T := by linarith
  have hTm : T ≤ (m : ℝ) := Nat.le_ceil T
  have hmR : (1 : ℝ) ≤ m := hT.trans hTm
  have hm : 1 ≤ m := by exact_mod_cast hmR
  have hmT : (m : ℝ) ≤ 1+T := by have := Nat.ceil_lt_add_one hT0.le; dsimp [m]; linarith
  have hsr : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at ht
  have hden : 1 ≤ ‖s-1‖ := by
    have := Complex.abs_im_le_norm (s-1)
    simp only [sub_im, one_im, sub_zero] at this
    exact ht.trans this
  have hhi0 : 0 ≤ hi := by linarith
  have hn : ‖s‖ ≤ hi+T := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hsr] at this
    linarith
  have hQ : (m : ℝ)^(1/4 : ℝ) ≤ (1+T)^(1/4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hmT (by norm_num)
  have hpow : ‖(m : ℂ)^(1-s)‖ ≤ (m : ℝ)^(1/4 : ℝ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < m)]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by simp; linarith)
  have hp : (m : ℝ)^(-s.re) ≤ T^(-(3/4 : ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le hmR (by linarith : -s.re ≤ -(3/4 : ℝ))).trans
      (Real.rpow_le_rpow_of_nonpos hT0 hTm (by norm_num))
  have htail : ‖zetaFractionTail s m‖ ≤ (4/3)*T^(-(3/4 : ℝ)) := by
    calc
      _ ≤ (m : ℝ)^(-s.re)/s.re := zetaFractionTail_norm hsr hmR
      _ ≤ T^(-(3/4 : ℝ))/(3/4) := div_le_div₀ (by positivity) hp (by norm_num) hlo
      _ = _ := by ring
  have hTpow : T*T^(-(3/4 : ℝ)) = T^(1/4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    norm_num
  have htail' : ‖s*zetaFractionTail s m‖ ≤ (4/3)*(hi+1)*(1+T)^(1/4 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ (hi+T)*((4/3)*T^(-(3/4 : ℝ))) := mul_le_mul hn htail (norm_nonneg _) (by positivity)
      _ ≤ ((hi+1)*T)*((4/3)*T^(-(3/4 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (4/3)*(hi+1)*(T*T^(-(3/4 : ℝ))) := by ring
      _ = (4/3)*(hi+1)*T^(1/4 : ℝ) := by rw [hTpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT0.le (by linarith : T ≤ 1+T) (by norm_num)) (by positivity)
  rw [zeta_truncated_formula m hm hsr hs1]
  calc
    _ ≤ ‖∑ n ∈ Finset.Icc 1 m, (n : ℂ)^(-s)‖ + ‖(m : ℂ)^(1-s)/(s-1)‖ +
        ‖s*zetaFractionTail s m‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4*(m : ℝ)^(1/4 : ℝ)+(m : ℝ)^(1/4 : ℝ)+(4/3)*(hi+1)*(1+T)^(1/4 : ℝ) := by
      apply add_le_add _ htail'
      apply add_le_add (zeta_partial_norm_bound m hm s hlo)
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) hden).trans hpow
    _ ≤ _ := by nlinarith

lemma riemannZeta_three_quarter_uniform {hi : ℝ} (hhi : hi < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Icc (3/4) hi →
      ‖riemannZeta w‖ ≤ C*(1+|w.im|)^(1/4 : ℝ) := by
  let K : Set ℂ := (Icc (3/4 : ℝ) hi) ×ℂ (Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn riemannZeta K := by
    intro w hw
    apply (differentiableAt_riemannZeta _).continuousAt.continuousWithinAt
    intro he
    have hh : w.re ≤ hi := hw.1.2
    norm_num [he] at hh
    linarith
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let D : ℝ := 5+(4/3)*(|hi|+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨|B|+D+1, by positivity, fun w hw => ?_⟩
  have hp : 0 ≤ (1+|w.im|)^(1/4 : ℝ) := by positivity
  by_cases ht : 1 ≤ |w.im|
  · have he := riemannZeta_three_quarter_growth hw.1 hw.2 ht
    exact he.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [le_abs_self hi,abs_nonneg B]) hp)
  · have hm : w ∈ K := ⟨hw,abs_le.mp (lt_of_not_ge ht).le⟩
    have hb := hB w hm
    have hp1 : 1 ≤ (1+|w.im|)^(1/4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ |B|+D+1 by positivity)
    linarith [le_abs_self B]

end ConditionalGoldbach
end
end LiLiuSource163

noncomputable section LiLiuSource164
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate BigOperators
namespace ConditionalGoldbach

lemma arithmeticKernel_growth_inputs (N : ℕ) [NeZero N]
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta) :
    ∃ L Z : ℝ, 0 ≤ L ∧ 0 ≤ Z ∧
      (∀ χ ∈ oddCharacters N, ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
        ‖logDerivative χ s‖ ≤ L * Real.log (N * (|s.im| + 2)) ^ 2) ∧
      (∀ w : ℂ, w.re ∈ Icc (3 / 4) (1 - 2 * alpha N) →
        ‖riemannZeta w‖ ≤ Z * (1 + |w.im|) ^ (1 / 4 : ℝ)) := by
  obtain ⟨L, hL, hlog⟩ := logDerivative_uniform_bound (alpha N) beta (large_alpha_pos hlarge) ha.le
  obtain ⟨Z, hZ, hζ⟩ := riemannZeta_three_quarter_uniform
    (by linarith [large_alpha_pos hlarge] : 1 - 2 * alpha N < 1)
  refine ⟨L, Z, hL.le, hZ, ?_, hζ⟩
  intro χ hχ s hs
  have hh := hlog N inferInstance (large_parameters hlarge).1 hGRH χ
    (odd_character_ne_one χ (Finset.mem_filter.mp hχ).2) s.re hs s.im
  have he : line s.re s.im = s := by apply Complex.ext <;> simp [line]
  simpa only [he] using hh

theorem proposition_5_3 (N : ℕ) [NeZero N] (_hN : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta) :
    (∀ x ∈ ({alpha N, beta} : Finset ℝ), ∀ y ∈ ({alpha N, beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => weightedKernel N (line x p.1) (line y p.2)) 2 volume) ∧
    RepresentsKernel ha N (weightedKernel N) (residualOperator ha N) ∧
    IsCompactOperator (residualOperator ha N) ∧ IsSelfAdjoint (residualOperator ha N) ∧
    IsHilbertSchmidt (residualOperator ha N) ∧ Nonempty (SpectralData (residualOperator ha N)) ∧
    (∑' j, eigenvalues (residualOperator ha N) j ^ 2) = hsNorm (residualOperator ha N) ^ 2 ∧
    hsNorm (residualOperator ha N) ^ 2 = BoundaryKernelSquareIntegral (alpha N) beta (weightedKernel N) ∧
    ‖residualOperator ha N‖ = sSup (Set.range (fun j => |eigenvalues (residualOperator ha N) j|)) ∧
    (residualOperator ha N ≠ 0 → ∃ j, |eigenvalues (residualOperator ha N) j| = ‖residualOperator ha N‖) := by
  obtain ⟨L, Z, hL, hZ, hlog, hζ⟩ := arithmeticKernel_growth_inputs N hlarge hGRH ha
  exact residualOperator_spec_of_growth N hlarge hGRH ha L Z hL hZ hlog hζ

theorem residualOperator_has_spectral_data (N : ℕ) [NeZero N] (hN : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta) :
    Nonempty (SpectralData (residualOperator ha N)) := by
  obtain ⟨_, _, _, _, _, hspectral, _⟩ := proposition_5_3 N hN hlarge hGRH ha
  exact hspectral

theorem proposition_5_4_kernel_pairing (N : ℕ) [NeZero N] (_hN : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hGRH : GRH N) (ha : alpha N < beta)
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    weightedKernel N s z =
      paperInner (residualOperator ha N (evaluationVector z)) (evaluationVector s) := by
  obtain ⟨L, Z, hL, hZ, hlog, hζ⟩ := arithmeticKernel_growth_inputs N hlarge hGRH ha
  exact residualOperator_pairing_of_growth N hlarge hGRH ha L Z hL hZ hlog hζ s z hs hz

end ConditionalGoldbach
end
end LiLiuSource164

noncomputable section LiLiuSource170
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma double_verticalMellin_sub (σ : ℝ) (f g : ℂ → ℂ → ℂ)
    (hf : Integrable (fun p : ℝ × ℝ => f (line σ p.1) (line σ p.2)))
    (hg : Integrable (fun p : ℝ × ℝ => g (line σ p.1) (line σ p.2))) :
    verticalMellin σ (fun s => verticalMellin σ (fun z => f s z - g s z)) =
      verticalMellin σ (fun s => verticalMellin σ (f s)) -
        verticalMellin σ (fun s => verticalMellin σ (g s)) := by
  simp only [verticalMellin, integral_const_mul]
  rw [integral_integral_sub hf hg]
  ring

lemma weighted_continuedModel_cancel (N : ℕ) (hN : 0 < N) (φ : ℝ → ℝ)
    (s z : ℂ) (hd : (s, z) ∈ betaDomain) :
    (N : ℂ) ^ (s + z) * mellinWeight φ s * mellinWeight φ z * continuedModel N s z =
      mellinWeight φ s * mellinWeight φ z * continuedDensity N (s + z) * betaKernel s z := by
  rw [← betaModel_eq_continuedModel N hN s z hd, betaModel, cpow_neg]
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (N : ℂ) ^ (s + z) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hNz)
  field_simp

lemma mellin_betaDomain_line (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 9) (x y : ℝ) :
    (line σ x, line σ y) ∈ betaDomain := by
  simp only [betaDomain, Set.mem_ofPred_eq, line, add_re, ofReal_re, mul_re, ofReal_im,
    I_re, I_im, mul_zero, zero_mul, sub_self, add_zero]
  constructor
  · linarith
  constructor <;> linarith

end ConditionalGoldbach
end
end LiLiuSource170

noncomputable section LiLiuSource172
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma hardyWeight_inverse_exp (a b τ : ℝ) :
    (hardyWeight a b τ)⁻¹ =
      Real.rpow (Real.exp (-τ)) (2 * a) /
        (1 + Real.rpow (Real.exp (-τ)) (-2 * (b - a))) := by
  have h₁ : Real.rpow (Real.exp (-τ)) (2 * a) = (Real.exp (2 * a * τ))⁻¹ := by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_neg]
    congr 1
    ring
  have h₂ : Real.rpow (Real.exp (-τ)) (-2 * (b - a)) =
      Real.exp (2 * b * τ) / Real.exp (2 * a * τ) := by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_sub]
    congr 1
    ring
  rw [h₁, h₂]
  unfold hardyWeight
  have ha := Real.exp_ne_zero (2 * a * τ)
  have hab : Real.exp (2 * a * τ) + Real.exp (2 * b * τ) ≠ 0 := by positivity
  field_simp

lemma normFunctional_density_integral (N : ℕ) (hN : 0 < N) (φ : ℝ → ℝ) (a : ℝ) :
    normFunctional N φ a = (2 * Real.pi)⁻¹ * ∫ τ : ℝ,
      derivativeWeight φ (Real.exp (-τ) / N) ^ 2 / hardyWeight a beta τ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let g : ℝ → ℝ := fun τ => Real.exp (-τ) / N
  have himage : g '' univ = Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨τ, _, rfl⟩
      exact div_pos (Real.exp_pos _) hNr
    · intro hu
      refine ⟨-Real.log (N * u), mem_univ _, ?_⟩
      dsimp [g]
      rw [neg_neg, Real.exp_log (mul_pos hNr hu)]
      field_simp
  have hinj : InjOn g univ := by
    intro τ₁ _ τ₂ _ h
    dsimp [g] at h
    have := Real.exp_injective ((div_left_inj' hNr.ne').1 h)
    linarith
  have hderiv : ∀ τ ∈ univ, HasDerivWithinAt g (-Real.exp (-τ) / N) univ τ := by
    intro τ _
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-τ)) τ := by
      simpa only [mul_neg_one, Function.comp_def] using
        (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
    exact (hexp.div_const (N : ℝ)).hasDerivWithinAt
  unfold normFunctional
  congr 1
  rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj]
  simp only [Measure.restrict_univ, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [] with τ
  have hu : 0 < g τ := div_pos (Real.exp_pos _) hNr
  have hNu : (N : ℝ) * g τ = Real.exp (-τ) := by dsimp [g]; field_simp
  have habs : |-Real.exp (-τ) / (N : ℝ)| = g τ := by
    rw [neg_div, abs_neg, abs_of_pos hu]
  rw [habs, hNu, div_eq_mul_inv (derivativeWeight φ (g τ) ^ 2), hardyWeight_inverse_exp]
  dsimp [g]
  field_simp

end ConditionalGoldbach
end
end LiLiuSource172

noncomputable section LiLiuSource176
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma ofReal_cpow_conj (u : ℝ) (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ conj s = conj ((u : ℂ) ^ s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← exp_conj, map_mul,
    ← ofReal_log hu.le, conj_ofReal]

lemma line_conj (σ t : ℝ) : conj (line σ t) = line σ (-t) := by
  simp [line]

lemma verticalMellin_conj (σ : ℝ) (f : ℂ → ℂ) :
    conj (verticalMellin σ f) = verticalMellin σ (fun s => conj (f (conj s))) := by
  unfold verticalMellin
  simp only [map_mul, map_inv₀, map_ofNat, conj_ofReal, ← integral_conj, line_conj]
  congr 1
  exact (integral_neg_eq_self (fun t : ℝ => conj (f (line σ t))) volume).symm

end ConditionalGoldbach
end
end LiLiuSource176

noncomputable section LiLiuSource177
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach

lemma real_mellin_conj (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun u => (f u : ℂ)) (conj s) = conj (mellin (fun u => (f u : ℂ)) s) := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [smul_eq_mul,map_mul,conj_ofReal]
  rw [← ofReal_cpow_conj u hu,map_sub,map_one]

lemma finite_mellin_coefficient_conj (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (s : ℂ) :
    (N : ℂ)^conj s * mellin (fun u => (f u : ℂ)) (conj s) * (1+conj s) =
      conj ((N : ℂ)^s*mellin (fun u => (f u : ℂ)) s*(1+s)) := by
  rw [← ofReal_natCast,ofReal_cpow_conj (N : ℝ) (by exact_mod_cast hN),real_mellin_conj]
  simp only [map_mul,map_add,map_one]

set_option maxHeartbeats 1600000 in
lemma finite_functional_kernel_recovery {a : ℝ} (N : ℕ) (hN : 0 < N)
    (f : ℝ → ℝ) (σ : ℝ) (hσ : σ ∈ Ioo a beta)
    (v : HardySpace a beta)
    (hv : ∀ ψ, finiteFunctionalValue N f σ ψ = paperInner ψ v)
    (T : HardySpace a beta →L[ℂ] HardySpace a beta) (K : ℂ → ℂ → ℂ)
    (hK : ∀ s z : ℂ, s ∈ strip a beta → z ∈ strip a beta →
      K s z = paperInner (T (evaluationVector z)) (evaluationVector s))
    (s : ℂ) (hs : s ∈ strip a beta) :
    fourierLaplace (T v) s = verticalMellin σ (fun z =>
      (N : ℂ)^z*mellin (fun u => (f u : ℂ)) z*(1+z)*K s (conj z)) := by
  have hstart : fourierLaplace (T v) s =
      conj (finiteFunctionalValue N f σ (T.adjoint (evaluationVector s))) := by
    rw [hv,evaluationVector_spec hs]
    unfold paperInner
    rw [inner_conj_symm]
    exact (T.adjoint_inner_left v (evaluationVector s)).symm
  rw [hstart,finiteFunctionalValue,verticalMellin_conj]
  unfold verticalMellin
  apply congrArg (fun z : ℂ => (2*(Real.pi : ℂ))⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with t
  let z := line σ t
  have hz : conj z ∈ strip a beta := by simpa [z,strip,line] using hσ
  change conj ((N : ℂ)^conj z*mellin (fun u => (f u : ℂ)) (conj z)*(1+conj z)*
    fourierLaplace (T.adjoint (evaluationVector s)) (conj z)) = _
  rw [map_mul,finite_mellin_coefficient_conj N hN f z,conj_conj,
    evaluationVector_spec hz,hK s (conj z) hs hz]
  apply congrArg (fun v : ℂ => ((N : ℂ)^z * mellin (fun u => (f u : ℂ)) z * (1+z)) * v)
  unfold paperInner
  rw [inner_conj_symm]
  exact T.adjoint_inner_left (evaluationVector (conj z)) (evaluationVector s)

end ConditionalGoldbach
end
end LiLiuSource177

noncomputable section LiLiuSource178
open MeasureTheory Set Complex
open scoped ComplexConjugate
namespace GoldbachSpectral435
open ConditionalGoldbach

set_option maxHeartbeats 1600000 in
theorem mixed_kernel (N M : ℕ) [NeZero N] (hM : 0 < M) (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (grh : GRH N) (ha : alpha N < beta)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    {A B C D : ℝ} (hA : 0 < A) (hC : 0 < C)
    (sf : Function.support f ⊆ Icc A B) (sg : Function.support g ⊆ Icc C D) :
    ∃ x y : HardySpace (alpha N) beta, ∀ σ : ℝ, 0 < σ → σ ∈ Ioo (alpha N) beta →
      (∀ ψ, finiteFunctionalValue M f σ ψ = paperInner ψ x) ∧
      (∀ ψ, finiteFunctionalValue M g σ ψ = paperInner ψ y) ∧
      paperInner (residualOperator ha N y) x = verticalMellin σ (fun s => verticalMellin σ (fun z =>
        (M:ℂ)^(s+z)*mellin (fun u => (f u:ℂ)) s*mellin (fun u => (g u:ℂ)) z*
          residual N s z)) := by
  obtain ⟨x,hx⟩ := finite_functional_riesz_exists (a := alpha N) M hM f hf A B hA sf
  obtain ⟨y,hy⟩ := finite_functional_riesz_exists (a := alpha N) M hM g hg C D hC sg
  refine ⟨x,y,fun σ hσ hs => ⟨hx σ hσ hs,hy σ hσ hs,?_⟩⟩
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← hx σ hσ hs]
  unfold finiteFunctionalValue verticalMellin
  apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with t
  let s := line σ t
  have hst : s ∈ strip (alpha N) beta := by simpa [s,strip,line] using hs
  change (M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*(1+s)*fourierLaplace (residualOperator ha N y) s = _
  rw [finite_functional_kernel_recovery M hM g σ hs y (hy σ hσ hs) (residualOperator ha N)
    (weightedKernel N) (proposition_5_4_kernel_pairing N he hlarge grh ha) s hst]
  unfold verticalMellin
  rw [mul_left_comm _ ((2*(Real.pi:ℂ))⁻¹),← integral_const_mul]
  apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with t'
  let z := line σ t'
  have nz (r : ℝ) : 1+line σ r ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp [line] at h
    linarith
  change (M:ℂ)^s*mellin (fun u => (f u:ℂ)) s*(1+s)*
    ((M:ℂ)^z*mellin (fun u => (g u:ℂ)) z*(1+z)*weightedKernel N s (conj z)) = _
  simp only [weightedKernel,conj_conj]
  rw [cpow_add _ _ hM']
  have hs' : 1+s ≠ 0 := nz t
  have hz' : 1+z ≠ 0 := nz t'
  field_simp
  ring

theorem mixed_vector_norm {a : ℝ} (M : ℕ) (hM : 0 < M) (φ : ℝ → ℝ)
    (smooth : FiniteModelWeight φ) (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo a beta)
    (x : HardySpace a beta) (rep : ∀ ψ, finiteFunctionalValue M (companion φ) σ ψ = paperInner ψ x) :
    ‖x‖^2 = normFunctional M φ a := by
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  let g : ℝ → ℝ := fun t => c*mellinD (companion φ) (Real.exp (-t)/M)
  have cf : ContDiff ℝ 3 (companion φ) := (FiniteModel.companion_contDiff smooth).of_le (by norm_num)
  have support := FiniteModel.companion_support_subset smooth
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport M hM _ _ _ smooth.lower_pos support).mul_left
  let v := weightedTestVector a beta g cg gs
  have same : x = v := by
    apply ext_inner_right ℂ
    intro ψ
    change paperInner ψ x = paperInner ψ v
    rw [← rep,finiteFunctionalValue_density M hM _ cf _ _ support σ hs hab]
    dsimp only [v]
    rw [weightedTestVector_pairing]
    dsimp [g,c]
    push_cast
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  rw [same,normFunctional_density_integral M hM φ a]
  dsimp only [v]
  rw [weightedTestVector_norm_sq]
  dsimp only [g]
  change (∫ t : ℝ, (c*derivativeWeight φ (Real.exp (-t)/M))^2 / hardyWeight a beta t) = _
  simp only [mul_pow,mul_div_assoc,integral_const_mul]
  congr 1
  dsimp [c]
  rw [inv_pow,Real.sq_sqrt (by positivity)]

end GoldbachSpectral435
end LiLiuSource178

noncomputable section LiLiuSource179
open MeasureTheory ConditionalGoldbach Complex Set
namespace GoldbachSpectral435

def testVector (N M : ℕ) (hm : 0 < M) (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    HardySpace (alpha N) beta := Classical.choose
    (finite_functional_riesz_exists (a := alpha N) M hm (companion f)
      ((FiniteModel.companion_contDiff s).of_le (by norm_num)) _ _ s.lower_pos (FiniteModel.companion_support_subset s))

theorem testVector_rep (N M : ℕ) (hm : 0 < M) (f : ℝ → ℝ) (s : FiniteModelWeight f)
    (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) (ψ : HardySpace (alpha N) beta) :
    finiteFunctionalValue M (companion f) σ ψ = paperInner ψ (testVector N M hm f s) :=
  Classical.choose_spec (finite_functional_riesz_exists (a := alpha N) M hm (companion f)
    ((FiniteModel.companion_contDiff s).of_le (by norm_num)) _ _ s.lower_pos (FiniteModel.companion_support_subset s)) σ hs hab ψ

set_option maxHeartbeats 1600000 in
theorem multiple_quadratic (k : ℕ) (kp : 0 < k) (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ))
    (grh : GRH N) (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) (hu : σ ≤ 1/9) :
    let M := k*N
    let x := testVector N M (Nat.mul_pos kp (NeZero.pos N)) f sf
    ‖x‖^2 = normFunctional M f (alpha N) ∧ paperInner (residualOperator ha N x) x =
      ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N,
        characterSample χ M (companion f)*characterSample (star χ) M (companion f)) -
      (∑' i : ℕ, diagCoeff N i*(companion f ((i+1:ℕ)/(M:ℝ)):ℂ)^2) -
      ∑' j : ℕ, (singularSeries ((j+1)*N):ℂ)*(signedConvolution f (((j+1:ℕ):ℝ)/k):ℂ) := by
  intro M x
  have np := NeZero.pos N
  have hm : 0 < M := Nat.mul_pos kp np
  have nm : N ≤ M := by
    calc
      N = 1*N := (one_mul N).symm
      _ ≤ k*N := Nat.mul_le_mul_right N (show 1 ≤ k from kp)
  have rep := testVector_rep N M hm f sf σ hs hab
  refine ⟨mixed_vector_norm M hm f sf σ hs hab x rep,?_⟩
  obtain ⟨v,w,repr⟩ := mixed_kernel N M hm he lar grh ha (companion f) (companion f)
    ((FiniteModel.companion_contDiff sf).of_le (by norm_num)) ((FiniteModel.companion_contDiff sf).of_le (by norm_num))
    sf.lower_pos sf.lower_pos (FiniteModel.companion_support_subset sf) (FiniteModel.companion_support_subset sf)
  obtain ⟨rv,rw',ent⟩ := repr σ hs hab
  have eqV (u : HardySpace (alpha N) beta) (r : ∀ ψ, finiteFunctionalValue M (companion f) σ ψ = paperInner ψ u) : u=x := by
    apply ext_inner_right ℂ
    intro ψ
    change paperInner ψ u = paperInner ψ x
    exact (r ψ).symm.trans (rep ψ)
  rw [eqV v rv,eqV w rw'] at ent
  rw [ent]
  let L := mellinWeight f
  let W := fun s z : ℂ => (M:ℂ)^(s+z)*L s*L z
  let P := fun s z : ℂ => W s z*characterKernel N s z
  let D := fun s z : ℂ => W s z*diagonalSeries N (s+z)
  let K := fun s z : ℂ => W s z*continuedModel N s z
  obtain ⟨pi,pv⟩ := character_gram (large_parameters lar).1 grh M nm (companion f) (companion f)
    ((FiniteModel.companion_contDiff sf).of_le (by norm_num)) ((FiniteModel.companion_contDiff sf).of_le (by norm_num))
    (FiniteModel.companion_support_subset sf) (FiniteModel.companion_support_subset sf) σ hs (by linarith)
  obtain ⟨di,dv⟩ := diagonal_test N M hm f sf σ hs
  have kr : (1:ℝ) ≤ k := by exact_mod_cast kp
  obtain ⟨ki,kv⟩ := dilated_double_sampling (k:ℝ) kr N he np f sf σ hs hu
  simp only [Complex.ofReal_natCast] at ki kv
  let J := fun s z : ℂ => (k:ℂ)^(s+z)*(L s*L z*continuedDensity N (s+z)*betaKernel s z)
  have matchK (t v : ℝ) : K (line σ t) (line σ v) = J (line σ t) (line σ v) := by
    let s := line σ t
    let z := line σ v
    have fact : (M:ℂ)^(s+z)=(k:ℂ)^(s+z)*(N:ℂ)^(s+z) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N) (s+z)
    have eqn := weighted_continuedModel_cancel N np f s z (mellin_betaDomain_line σ hs hu t v)
    change (M:ℂ)^(s+z)*L s*L z*continuedModel N s z = J s z
    rw [fact]
    dsimp only [J,L]
    linear_combination (k:ℂ)^(s+z)*eqn
  have ki' : Integrable (fun p : ℝ × ℝ => K (line σ p.1) (line σ p.2)) :=
    ki.congr (Filter.Eventually.of_forall (fun p => (matchK p.1 p.2).symm))
  have kv' : verticalMellin σ (fun s => verticalMellin σ (K s)) =
      verticalMellin σ (fun s => verticalMellin σ (J s)) := by
    unfold verticalMellin
    apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
    apply integral_congr_ae
    filter_upwards [] with t
    apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
    apply integral_congr_ae
    filter_upwards [] with v
    exact matchK t v
  have split (s z : ℂ) : W s z*residual N s z = (P s z-D s z)-K s z := by
    dsimp [P,D,K,ConditionalGoldbach.residual]; ring
  change verticalMellin σ (fun s => verticalMellin σ (fun z => W s z*residual N s z)) = _
  simp_rw [split]
  rw [double_verticalMellin_sub σ _ K (pi.sub di) ki',double_verticalMellin_sub σ P D pi di,
    kv']
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) pv dv) kv

theorem doubled_quadratic (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ))
    (grh : GRH N) (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) (hu : σ ≤ 1/9) :
    let M := 2*N
    let x := testVector N M (by have := NeZero.pos N; change 0 < 2*N; omega) f sf
    ‖x‖^2 = normFunctional M f (alpha N) ∧ paperInner (residualOperator ha N x) x =
      ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N,
        characterSample χ M (companion f)*characterSample (star χ) M (companion f)) -
      (∑' i : ℕ, diagCoeff N i*(companion f ((i+1:ℕ)/(M:ℝ)):ℂ)^2) -
      ∑' j : ℕ, (singularSeries ((j+1)*N):ℂ)*(signedConvolution f (((j+1:ℕ):ℝ)/2):ℂ) := by
  simpa using multiple_quadratic 2 (by decide) N he lar grh ha f sf σ hs hab hu

end GoldbachSpectral435
end LiLiuSource179

noncomputable section LiLiuSource180
open ConditionalGoldbach Complex
open scoped ComplexConjugate
namespace GoldbachSpectral435

private theorem cast_strip {N m n : ℕ} (hm : 0 < m) (small : 4*m < N)
    (lo : 3*N < 4*n) (hi : 4*n < 5*N) :
    ((n:ZMod N) = m ↔ n = N+m) ∧ ((n:ZMod N) = -(m:ZMod N) ↔ n = N-m) := by
  have hn : 0 < N := by omega
  have hmN : m < N := by omega
  constructor
  · rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hmN]
    by_cases h : n < N
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : N ≤ n),Nat.mod_eq_of_lt (by omega : n-N < N)]
      omega
  · rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨j,hj⟩
      have lower : 0 < j := by by_contra! hh; interval_cases j; simp at hj; omega
      have upper : j < 2 := by
        by_contra! h
        have inc := Nat.mul_le_mul_left N h
        omega
      have : j=1 := by omega
      simp [this] at hj
      omega
    · intro h
      rw [h,Nat.sub_add_cancel hmN.le]

theorem opposite_projector (N m n : ℕ) [NeZero N] (even : Even N) (big : 4 ≤ N)
    (hm : 0 < m) (small : 4*m < N) (lo : 3*N < 4*n) (hi : 4*n < 5*N) :
    (2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, χ n * conj (χ m) =
      if m.Coprime N then (if n=N+m then (1:ℂ) else 0) - (if n=N-m then 1 else 0) else 0 := by
  rw [lemma_3_1_odd_orthogonality N even big]
  simp only [(cast_strip hm small lo hi).1,
    (cast_strip hm small lo hi).2,Nat.coprime_mul_iff_left]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    by_cases hp : n=N+m
    · subst n
      simp [hc]
    · by_cases hn : n=N-m
      · subst n
        have hdiff : (N-m).Coprime N := (Nat.coprime_self_sub_left (by omega)).mpr hc
        simp [hdiff,hc]
      · simp [hp,hn]
  · simp [hc]

theorem broad_projection (N m : ℕ) [NeZero N] (even : Even N) (big : 4 ≤ N)
    (hm : 0 < m) (small : 4*m < N) (v : ℕ → ℂ)
    (supp : ∀ n, v n ≠ 0 → 3*N < 4*n ∧ 4*n < 5*N) :
    (∑ n ∈ Finset.range (2*N), v n * ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, χ n*conj (χ m))) =
      if m.Coprime N then v (N+m)-v (N-m) else 0 := by
  have point (n : ℕ) : v n * ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, χ n*conj (χ m)) =
      if m.Coprime N then (if n=N+m then v n else 0) - (if n=N-m then v n else 0) else 0 := by
    by_cases h : v n = 0
    · simp [h]
    · have s := supp n h
      rw [opposite_projector N m n even big hm small s.1 s.2]
      split_ifs <;> ring
  simp_rw [point]
  split_ifs with hc
  · rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq',show N+m < 2*N by omega,show N-m < 2*N by omega]
  · simp

end GoldbachSpectral435
end LiLiuSource180

noncomputable section LiLiuSource181
open ConditionalGoldbach Complex MeasureTheory Set
open scoped ComplexConjugate
namespace GoldbachSpectral435

def sampleValue (M n : ℕ) (f : ℝ → ℝ) : ℝ := mangoldt n*f (n/(M:ℝ))/Real.sqrt M

private theorem coefficient_identity {q : ℕ} (χ : Character q) (M n : ℕ) (hm : 0 < M) (f : ℝ → ℝ) :
    ((mangoldt n:ℂ)*χ n/(n:ℂ)^(1/2:ℂ))*(companion f (n/(M:ℝ)):ℂ) =
      (sampleValue M n f:ℂ)*χ n := by
  by_cases nz : n=0
  · simp [nz,sampleValue,mangoldt]
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ns : (Real.sqrt (n:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr np).ne'
  have ms : (Real.sqrt (M:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr mp).ne'
  have eqn : (Real.sqrt (n:ℝ):ℂ) = (n:ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow np.le]
    norm_num
  rw [← eqn]
  unfold companion sampleValue
  rw [Real.sqrt_div np.le]
  push_cast
  field_simp

theorem finite_character_sample {q : ℕ} (χ : Character q) (M : ℕ) (hm : 0 < M)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) :
    characterSample χ M (companion f) = ∑ n ∈ Finset.range M, (sampleValue M n f:ℂ)*χ n := by
  let W := fun n : ℕ => (sampleValue M n f:ℂ)*χ n
  have cut (n : ℕ) (h : n ∉ Finset.range M) : W n=0 := by
    have le : M ≤ n := by simpa using h
    have mp : 0 < (M:ℝ) := by exact_mod_cast hm
    have z : f (n/(M:ℝ))=0 := by
      by_contra nn
      exact (not_lt_of_ge ((one_le_div mp).mpr (by exact_mod_cast le))) (sf.mem_support_unit nn).2
    simp only [W,sampleValue,z,mul_zero,zero_div,Complex.ofReal_zero,zero_mul]
  have zero : W 0=0 := by simp [W,sampleValue,mangoldt]
  have sm : Summable W := summable_of_ne_finset_zero cut
  have reduction : characterSample χ M (companion f) = ∑' i : ℕ, W (i+1) := by
    apply tsum_congr
    intro i
    dsimp only [W]
    simpa only [Nat.cast_add,Nat.cast_one] using coefficient_identity χ M (i+1) hm f
  rw [reduction]
  change (∑' i : ℕ, W (i+1)) = ∑ n ∈ Finset.range M, W n
  rw [← zero_add (∑' i : ℕ,W (i+1)),← zero,← sm.tsum_eq_zero_add,tsum_eq_sum cut]

theorem testVector_add (N M : ℕ) (hm : 0 < M) (f g : ℝ → ℝ)
    (F : FiniteModelWeight f) (G : FiniteModelWeight g) (A : FiniteModelWeight (f+g))
    (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) :
    testVector N M hm (f+g) A = testVector N M hm f F + testVector N M hm g G := by
  have addM (s : ℂ) : mellinWeight (f+g) s = mellinWeight f s + mellinWeight g s := by
    unfold mellinWeight mellin
    simp only [companion,Pi.add_apply,mul_add,Complex.ofReal_add,smul_add]
    exact integral_add (FiniteModel.mellinWeight_convergent F s) (FiniteModel.mellinWeight_convergent G s)
  apply ext_inner_right ℂ
  intro ψ
  rw [inner_add_left]
  change paperInner ψ _ = paperInner ψ _ + paperInner ψ _
  rw [← testVector_rep N M hm _ A σ hs hab,← testVector_rep N M hm _ F σ hs hab,← testVector_rep N M hm _ G σ hs hab]
  have hi (v : ℝ → ℝ) (s : FiniteModelWeight v) := finiteFunctionalValue_integrable M hm (companion v)
    ((FiniteModel.companion_contDiff s).of_le (by norm_num)) _ _ (FiniteModel.companion_support_subset s) σ hs hab ψ
  unfold finiteFunctionalValue verticalMellin
  change _ * (∫ t : ℝ,(M:ℂ)^(line σ t)*mellinWeight (f+g) (line σ t)*(1+line σ t)*fourierLaplace ψ (line σ t)) = _
  have point (s : ℂ) : (M:ℂ)^s*mellinWeight (f+g) s*(1+s)*fourierLaplace ψ s =
      (M:ℂ)^s*mellinWeight f s*(1+s)*fourierLaplace ψ s + (M:ℂ)^s*mellinWeight g s*(1+s)*fourierLaplace ψ s := by rw [addM]; ring
  simp_rw [point]
  exact (congrArg (fun t : ℂ => (2*(Real.pi:ℂ))⁻¹*t) (integral_add (hi f F) (hi g G))).trans (mul_add ..)

theorem diagonal_separated (N M : ℕ) (f g : ℝ → ℝ)
    (disjoint : ∀ u, f u*g u=0) (i : ℕ) :
    diagCoeff N i*(companion (f+g) ((i+1:ℕ)/(M:ℝ)):ℂ)^2 =
      diagCoeff N i*(companion f ((i+1:ℕ)/(M:ℝ)):ℂ)^2 +
      diagCoeff N i*(companion g ((i+1:ℕ)/(M:ℝ)):ℂ)^2 := by
  let u := (i+1:ℕ)/(M:ℝ)
  rcases mul_eq_zero.mp (disjoint u) with e|e <;>
    change diagCoeff N i*((Real.sqrt u*((f+g) u):ℝ):ℂ)^2 =
      diagCoeff N i*((Real.sqrt u*f u:ℝ):ℂ)^2 + diagCoeff N i*((Real.sqrt u*g u:ℝ):ℂ)^2 <;>
    simp only [Pi.add_apply,e,add_zero,zero_add,mul_zero,Complex.ofReal_zero,zero_pow (by decide : 2≠0)]

end GoldbachSpectral435
end LiLiuSource181

noncomputable section LiLiuSource182
open ConditionalGoldbach Set
namespace GoldbachSpectral435

def weightedMangoldt (M n : ℕ) (f : ℝ → ℝ) : ℝ := mangoldt n*f (n/(M:ℝ))
def classMass (q M : ℕ) (t : ZMod q) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, if (n:ZMod q)=t then weightedMangoldt M n f else 0
def principalMass (q M : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, if n.Coprime q then weightedMangoldt M n f else 0

theorem physical_AP (f : ℝ → ℝ) (F : FiniteModelWeight f) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q → GRH q →
      ∀ M : ℕ, 0 < M → ∀ t : ZMod q, IsUnit t →
        |classMass q M t f-principalMass q M f/q.totient| ≤
          Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2) := by
  obtain ⟨C,hC,H⟩ := smooth_character_bound (companion f)
    ((FiniteModel.companion_contDiff F).of_le (by norm_num)) (FiniteModel.companion_support_subset F)
  refine ⟨C,hC,?_⟩
  intro q inst hq g M hm t unit
  let w := fun n => (weightedMangoldt M n f:ℂ)
  let E := Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2)
  have pos : 0 < (M:ℝ) := by exact_mod_cast hm
  have root : Real.sqrt (M:ℝ)≠0 := (Real.sqrt_pos.mpr pos).ne'
  have coeff (n : ℕ) : w n = (Real.sqrt M:ℂ)*(sampleValue M n f:ℂ) := by
    dsimp [w,weightedMangoldt,sampleValue]
    push_cast
    have z : (Real.sqrt M:ℂ)≠0 := by exact_mod_cast root
    field_simp [z]
  have est (χ : Character q) (nc : χ≠1) :
      ‖∑ i ∈ Finset.range M,w i*χ (id i)‖ ≤ E := by
    have h := H q hq g χ nc M hm
    change ‖characterSample χ M (companion f)‖≤_ at h
    have eqn : ∑ i ∈ Finset.range M,w i*χ (id i) =
        (Real.sqrt M:ℂ)*characterSample χ M (companion f) := by
      rw [finite_character_sample χ M hm f F,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [coeff,id_eq,mul_assoc]
    rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have h := class_deviation_on t unit id (Finset.range M) w E (by dsimp [E]; positivity) est
  have main : ∑ i ∈ Finset.range M,w i*(1:Character q) (id i) = (principalMass q M f:ℂ) := by
    unfold principalMass
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases cp : i.Coprime q
    · rw [ite_eq_left cp]
      simp only [id_eq,MulChar.one_apply ((ZMod.isUnit_iff_coprime i q).mpr cp),mul_one,w]
    · rw [ite_eq_right cp]
      simp only [id_eq,MulChar.map_nonunit _ (fun h => cp ((ZMod.isUnit_iff_coprime i q).mp h)),mul_zero,Complex.ofReal_zero]
  have side : (∑ i ∈ Finset.range M, if ((id i):ZMod q)=t then w i else 0) = (classMass q M t f:ℂ) := by
    unfold classMass
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [id,w]
    split <;> simp_all only [Complex.ofReal_zero]
  simp only [id_eq] at h main side
  rw [main,side] at h
  have ident : (classMass q M t f:ℂ)-(principalMass q M f:ℂ)/(q.totient:ℂ) =
      ((classMass q M t f-principalMass q M f/q.totient:ℝ):ℂ) := by push_cast; rfl
  rwa [ident,Complex.norm_real,Real.norm_eq_abs] at h

end GoldbachSpectral435
end LiLiuSource182

noncomputable section LiLiuSource183
open ConditionalGoldbach Complex
open scoped ComplexConjugate
namespace GoldbachSpectral435

def selectOdd (N : ℕ) [NeZero N] (n m : ℕ) : ℂ :=
  (2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, χ n*conj (χ m)

private theorem selector_symm (N : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (m n : ℕ) :
    selectOdd N m n = selectOdd N n m := by
  unfold selectOdd
  simp_rw [lemma_3_1_odd_orthogonality N he hn]
  rw [Nat.mul_comm m n]
  have e : ((m:ZMod N) = -(n:ZMod N)) ↔ (n:ZMod N) = -(m:ZMod N) := by
    rw [← add_eq_zero_iff_eq_neg,← add_eq_zero_iff_eq_neg,add_comm]
  have ep : ((m:ZMod N)=(n:ZMod N)) ↔ (n:ZMod N)=(m:ZMod N) := eq_comm
  simp only [e,ep]

def projected (N M : ℕ) [NeZero N] (A B : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, A m*B n*selectOdd N n m

theorem gram_projected (N M : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (hm : 0 < M)
    (f g : ℝ → ℝ) (hf : FiniteModelWeight f) (hg : FiniteModelWeight g) :
    (2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N,
      characterSample χ M (companion f)*characterSample (star χ) M (companion g) =
    projected N M (fun n => (sampleValue M n f:ℂ)) (fun n => (sampleValue M n g:ℂ)) := by
  unfold projected
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [finite_character_sample _ M hm f hf,finite_character_sample _ M hm g hg]
  simp only [MulChar.star_apply,RCLike.star_def,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [selector_symm N he hn m n]
  unfold selectOdd
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  ring

theorem projected_symm (N M : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (A B : ℕ → ℂ) :
    projected N M A B = projected N M B A := by
  unfold projected
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [selector_symm N he hn n m]
  ring

theorem projected_add (N M : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (A B : ℕ → ℂ) :
    projected N M (A+B) (A+B) =
      projected N M A A + projected N M B B + 2*projected N M A B := by
  have identity : projected N M (A+B) (A+B) =
    projected N M A A + projected N M B B + (projected N M A B + projected N M B A) := by
    unfold projected
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    simp only [Pi.add_apply]
    ring
  rw [identity,projected_symm N M he hn B A]
  ring

theorem projected_shifts (N : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (A B : ℕ → ℂ)
    (sf : ∀ m, A m ≠ 0 → 0 < m ∧ 4*m < N) (sg : ∀ n, B n ≠ 0 → 3*N < 4*n ∧ 4*n < 5*N) :
    projected N (2*N) A B = ∑ m ∈ Finset.range (2*N), A m *
      (if m.Coprime N then B (N+m)-B (N-m) else 0) := by
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : A m=0
  · simp [h]
  · have sp := sf m h
    simp only [mul_assoc,← Finset.mul_sum]
    rw [← broad_projection N m he hn sp.1 sp.2 B sg]
    rfl

end GoldbachSpectral435
end LiLiuSource183

noncomputable section LiLiuSource184
open ConditionalGoldbach Complex Set
namespace GoldbachSpectral435

private def Dfin (N M : ℕ) (f : ℝ → ℝ) : ℂ := ∑ i ∈ Finset.range M,
  diagCoeff N i*(companion f ((i+1:ℕ)/(M:ℝ)):ℂ)^2
private def Bfin (N : ℕ) (f : ℝ → ℝ) : ℂ := ∑ j ∈ Finset.range 4,
  (singularSeries ((j+1)*N):ℂ)*(signedConvolution f (((j+1:ℕ):ℝ)/2):ℂ)

private theorem diag_trunc (N M : ℕ) (hm : 0 < M) (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    (∑' i : ℕ, diagCoeff N i*(companion f ((i+1:ℕ)/(M:ℝ)):ℂ)^2) = Dfin N M f := by
  apply tsum_eq_sum
  intro i hi
  have le : M ≤ i := by simpa using hi
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have large : 1 ≤ (i+1:ℕ)/(M:ℝ) := (one_le_div mp).mpr (by exact_mod_cast (by omega : M ≤ i+1))
  have z : f ((i+1:ℕ)/(M:ℝ))=0 := by by_contra nf; exact (not_lt_of_ge large) (s.mem_support_unit nf).2
  simp only [companion,z,mul_zero,Complex.ofReal_zero,zero_pow (by decide : 2≠0)]

private theorem beta_trunc (N : ℕ) (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    (∑' j : ℕ, (singularSeries ((j+1)*N):ℂ)*(signedConvolution f (((j+1:ℕ):ℝ)/2):ℂ)) = Bfin N f := by
  apply tsum_eq_sum
  intro j hj
  have big : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by simpa using hj)
  have z : signedConvolution f (((j+1:ℕ):ℝ)/2)=0 := by
    by_contra nf
    have hi := (FiniteModel.signedConvolution_support f s nf).2
    push_cast at hi
    linarith [s.upper_lt_one]
  rw [z,Complex.ofReal_zero,mul_zero]

def weights (M : ℕ) (f : ℝ → ℝ) : ℕ → ℂ := fun n => (sampleValue M n f:ℂ)

private theorem fin_quadratic (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ))
    (grh : GRH N) (ha : alpha N < beta) (f : ℝ → ℝ) (s : FiniteModelWeight f)
    (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) (hu : σ ≤ 1/9) :
    let M := 2*N
    let x := testVector N M (by have := NeZero.pos N; change 0 < 2*N; omega) f s
    paperInner (residualOperator ha N x) x =
      projected N M (weights M f) (weights M f) - Dfin N M f - Bfin N f := by
  intro M x
  have mp : 0 < M := by have := NeZero.pos N; dsimp [M]; omega
  have e := (doubled_quadratic N he lar grh ha f s σ hs hab hu).2
  exact e.trans (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (gram_projected N M he (large_parameters lar).1 mp f f s s) (diag_trunc N M mp f s)) (beta_trunc N f s))

theorem opposite_entry_bound (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ))
    (grh : GRH N) (ha : alpha N < beta) (f g : ℝ → ℝ)
    (F : FiniteModelWeight f) (G : FiniteModelWeight g) (A : FiniteModelWeight (f+g))
    (sf : Function.support f ⊆ Ioo (0:ℝ) (1/8)) (sg : Function.support g ⊆ Ioo (3/8:ℝ) (5/8))
    (refl : ∀ u, g (1-u)=g u) (σ : ℝ) (hs : 0 < σ) (hab : σ ∈ Ioo (alpha N) beta) (hu : σ ≤ 1/9) :
    let M := 2*N
    ‖∑ m ∈ Finset.range M, weights M f m *
      (if m.Coprime N then weights M g (N+m)-weights M g (N-m) else 0)‖ ≤
      ‖residualOperator ha N‖*Real.sqrt (normFunctional M f (alpha N))*Real.sqrt (normFunctional M g (alpha N)) := by
  intro M
  have mp : 0 < M := by have := NeZero.pos N; dsimp [M]; omega
  have pr : 0 < (M:ℝ) := by exact_mod_cast mp
  let T := residualOperator ha N
  let x := testVector N M mp f F
  let y := testVector N M mp g G
  let U := weights M f
  let V := weights M g
  have addW : weights M (f+g) = U+V := by
    funext n
    simp [U,V,weights,sampleValue,mul_add,add_div]
  have dis (u : ℝ) : f u*g u=0 := by
    by_contra h
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h
    linarith [(sf hf).2,(sg hg).1]
  have de : Dfin N M (f+g) = Dfin N M f+Dfin N M g := by
    unfold Dfin
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => diagonal_separated N M f g dis j)
  have be : Bfin N (f+g) = Bfin N f+Bfin N g := by
    unfold Bfin
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [half_cross_vanish f g F G A sf sg refl,Complex.ofReal_add,mul_add]
  have qx := fin_quadratic N he lar grh ha f F σ hs hab hu
  have qy := fin_quadratic N he lar grh ha g G σ hs hab hu
  have qa := fin_quadratic N he lar grh ha (f+g) A σ hs hab hu
  change paperInner (T (testVector N M mp (f+g) A)) (testVector N M mp (f+g) A) = _ at qa
  rw [testVector_add N M mp f g F G A σ hs hab,addW,projected_add N M he (large_parameters lar).1,de,be] at qa
  change paperInner (T x) x = projected N M U U - Dfin N M f - Bfin N f at qx
  change paperInner (T y) y = projected N M V V - Dfin N M g - Bfin N g at qy
  change paperInner (T (x+y)) (x+y) = _ at qa
  simp only [paperInner,map_add,inner_add_right,inner_add_left] at qa qx qy
  have eqn : inner ℂ x (T y) + inner ℂ y (T x) = 2*projected N M U V := by linear_combination qa-qx-qy
  have low (m : ℕ) (h : U m ≠ 0) : 0 < m ∧ 4*m < N := by
    have nz : f (m/(M:ℝ))≠0 := by intro z; apply h; simp [U,weights,sampleValue,z]
    obtain ⟨lo,hi⟩ := sf nz
    have l := (lt_div_iff₀ pr).mp lo
    have r := (div_lt_iff₀ pr).mp hi
    dsimp [M] at r
    push_cast at r
    exact ⟨by exact_mod_cast (by linarith : (0:ℝ) < m),
      by exact_mod_cast (by linarith : 4*(m:ℝ) < N)⟩
  have high (n : ℕ) (h : V n ≠ 0) : 3*N < 4*n ∧ 4*n < 5*N := by
    have nz : g (n/(M:ℝ))≠0 := by intro z; apply h; simp [V,weights,sampleValue,z]
    obtain ⟨lo,hi⟩ := sg nz
    have l := (lt_div_iff₀ pr).mp lo
    have r := (div_lt_iff₀ pr).mp hi
    dsimp [M] at l r
    push_cast at l r
    exact ⟨by exact_mod_cast (by linarith : 3*(N:ℝ) < 4*(n:ℝ)),
      by exact_mod_cast (by linarith : 4*(n:ℝ) < 5*(N:ℝ))⟩
  have norm (v w : HardySpace (alpha N) beta) : ‖inner ℂ v (T w)‖ ≤ ‖T‖*‖v‖*‖w‖ := by
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg v)).trans_eq (by ring))
  have n := norm_add_le (inner ℂ x (T y)) (inner ℂ y (T x))
  rw [eqn,norm_mul,Complex.norm_ofNat] at n
  have target : ‖projected N M U V‖ ≤ ‖T‖*‖x‖*‖y‖ := by nlinarith only [n,norm x y,norm y x]
  have xnorm := (doubled_quadratic N he lar grh ha f F σ hs hab hu).1
  have ynorm := (doubled_quadratic N he lar grh ha g G σ hs hab hu).1
  change ‖x‖^2 = normFunctional M f (alpha N) at xnorm
  change ‖y‖^2 = normFunctional M g (alpha N) at ynorm
  rw [← xnorm,← ynorm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rw [projected_shifts N he (large_parameters lar).1 U V low high] at target
  exact target

end GoldbachSpectral435
end LiLiuSource184

noncomputable section LiLiuSource185
open ConditionalGoldbach MeasureTheory Set
namespace GoldbachSpectral435

def physicalDensity (f : ℝ → ℝ) (u : ℝ) := f u/2-u*deriv f u
def physicalEnergy (f : ℝ → ℝ) : ℝ := ∫ u in Ioi (0:ℝ), (physicalDensity f u)^2

private theorem density_companion {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    derivativeWeight f u = Real.sqrt u*physicalDensity f u := by
  have de := (Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt
  have sq := Real.sq_sqrt hu.le
  have nz := (Real.sqrt_pos.mpr hu).ne'
  unfold derivativeWeight physicalDensity companion
  have d : deriv (fun v => Real.sqrt v*f v) u = 1/(2*Real.sqrt u)*f u + Real.sqrt u*deriv f u := de.deriv
  rw [d]
  field_simp
  nlinarith only [sq,
    show (Real.sqrt u)^2*f u=u*f u by rw [sq],
    show (Real.sqrt u)^2*u*deriv f u=u*u*deriv f u by rw [sq]]

theorem norm_at_double_le (N : ℕ) (lar : Real.exp 10 < (N:ℝ))
    (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    normFunctional (2*N) f (alpha N) ≤ ((2*Real.pi)⁻¹*Real.exp 4)*physicalEnergy f := by
  obtain ⟨n4,lg,_⟩ := large_parameters lar
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have mp : 0 < ((2*N:ℕ):ℝ) := by positivity
  have ad : 0 ≤ 2*alpha N := by unfold alpha; positivity
  have nf : Differentiable ℝ f := s.smooth.differentiable (by norm_num)
  have cf : Continuous (physicalDensity f) :=
    (s.continuous.div_const _).sub (continuous_id.mul (s.smooth.continuous_deriv (by norm_num)))
  have hh : HasCompactSupport (fun u => f u/2) := by
    simp only [div_eq_mul_inv]
    exact s.hasCompactSupport.mul_right
  have hs : HasCompactSupport (physicalDensity f) := hh.sub (s.hasCompactSupport.deriv.mul_left)
  have hp : HasCompactSupport (fun u => (physicalDensity f u)^2) := by
    simp only [pow_two]
    exact hs.mul_right
  have integr : Integrable (fun u => (physicalDensity f u)^2) := (cf.pow 2).integrable_of_hasCompactSupport hp
  let v := fun u : ℝ => Real.rpow (((2*N:ℕ):ℝ)*u) (2*alpha N) * derivativeWeight f u^2 /
    (1+Real.rpow (((2*N:ℕ):ℝ)*u) (-2*(beta-alpha N))) / u
  have non : ∀ u ∈ Ioi (0:ℝ), 0 ≤ v u := by
    intro u hu
    have hu' : 0 < u := hu
    dsimp [v]
    positivity
  have point (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : v u ≤ Real.exp 4*(physicalDensity f u)^2 := by
    have up : 0 < u := hu
    have pos := mul_pos mp up
    have num : 0 ≤ Real.rpow (((2*N:ℕ):ℝ)*u) (2*alpha N)*derivativeWeight f u^2 := mul_nonneg (Real.rpow_nonneg pos.le _) (sq_nonneg _)
    have den : 1 ≤ 1+Real.rpow (((2*N:ℕ):ℝ)*u) (-2*(beta-alpha N)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg pos.le _)
    apply (div_le_div_of_nonneg_right (div_le_self num den) up.le).trans
    rw [density_companion nf up,mul_pow,Real.sq_sqrt up.le]
    rw [show Real.rpow (((2*N:ℕ):ℝ)*u) (2*alpha N)*(u*(physicalDensity f u)^2)/u =
        Real.rpow (((2*N:ℕ):ℝ)*u) (2*alpha N)*(physicalDensity f u)^2 by field_simp]
    by_cases cut : u ≤ 1
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have ub : ((2*N:ℕ):ℝ)*u ≤ (N:ℝ)*N := by
        have l := mul_le_mul_of_nonneg_left cut mp.le
        push_cast at l ⊢
        nlinarith [show (2:ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega)]
      apply (Real.rpow_le_rpow pos.le ub ad).trans_eq
      rw [Real.rpow_def_of_pos (mul_pos np np),Real.log_mul np.ne' np.ne']
      unfold alpha
      congr 1
      field_simp
      norm_num
    · have out : u ∉ tsupport f := fun h => cut ((closure_minimal s.support_subset isClosed_Icc h).2.trans s.upper_lt_one.le)
      have zf := (notMem_tsupport_iff_eventuallyEq.mp out).eq_of_nhds
      simp [physicalDensity,zf,deriv_of_notMem_tsupport out]
  have upper := integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall non))
    ((integr.const_mul (Real.exp 4)).integrableOn (s := Ioi 0))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall point))
  unfold normFunctional physicalEnergy
  rw [integral_const_mul] at upper
  exact (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by ring)

theorem physical_rescale (b : ℝ → ℝ) (smooth : Differentiable ℝ b) (M : ℝ) (mp : 0 < M) :
    physicalEnergy (fun u => b (M*u)) = physicalEnergy b/M := by
  have de (u : ℝ) : deriv (fun x => b (M*x)) u = deriv b (M*u)*M := by
    have h := (smooth (M*u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul M)
    simpa only [Function.comp_def,mul_one] using h.deriv
  have eqn (u : ℝ) : physicalDensity (fun v => b (M*v)) u = physicalDensity b (M*u) := by
    unfold physicalDensity
    rw [de]
    ring
  unfold physicalEnergy
  simp_rw [eqn]
  rw [integral_comp_mul_left_Ioi (fun u => physicalDensity b u^2) _ mp,mul_zero,smul_eq_mul]
  ring

end GoldbachSpectral435
end LiLiuSource185

noncomputable section LiLiuSource186
namespace GoldbachSpectral
open MeasureTheory Set

noncomputable def localize (w : ℝ) (b : ℝ → ℝ) (u : ℝ) := b ((u-1/2)/w)

noncomputable def energy (f : ℝ → ℝ) : ℝ := ∫ u, (f u / 2 - u * deriv f u)^2

end GoldbachSpectral
end LiLiuSource186

noncomputable section LiLiuSource187
namespace GoldbachSpectral
open Set ArithmeticFunction
open scoped ContDiff

noncomputable def oppositeSum (N : ℕ) (b : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, if m.Coprime N then
    vonMangoldt m * b m * (vonMangoldt (N-m)-vonMangoldt (N+m)) else 0

structure ShiftTest (N : ℕ) (H P : ℝ) (b : ℝ → ℝ) : Prop where
  one_le : 1 ≤ H
  width_le : H ≤ P
  small : P < (N:ℝ)/20
  smooth : ContDiff ℝ ∞ b
  band : Function.support b ⊆ Icc P (2*P)
  short_support : ∃ t : ℝ, Function.support b ⊆ Icc t (t+H)
  normalized : ∀ u, |b u| ≤ 1 ∧ H*|deriv b u| ≤ 1

def ShiftTransfer (M : ℕ → ℝ) (G : ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ N ≥ K, Even N → G N → ∀ H P b,
    ShiftTest N H P b → H*(oppositeSum N b)^2 ≤ C*P^2*N*(M N)^2

end GoldbachSpectral
end LiLiuSource187

noncomputable section LiLiuSource188
namespace GoldbachSpectral
open Set MeasureTheory

theorem shift_energy {N : ℕ} {H P : ℝ} {b : ℝ → ℝ} (test : ShiftTest N H P b)
    (hi : Integrable (fun u => (b u/2-u*deriv b u)^2)) :
    energy b * H ≤ 9*P^2 := by
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one test.one_le
  have hP : 0 < P := hH.trans_le test.width_le
  obtain ⟨t,hJ⟩ := test.short_support
  let J := Icc t (t+H)
  let C := (3*P/H)^2
  have outside (a z u : ℝ) (hs : Function.support b ⊆ Icc a z) (hu : u ∉ Icc a z) :
      b u=0 ∧ deriv b u=0 := by
    have no : u ∉ tsupport b := fun h => hu ((closure_minimal hs isClosed_Icc) h)
    exact ⟨notMem_tsupport_iff_eventuallyEq.mp no |>.eq_of_nhds, deriv_of_notMem_tsupport no⟩
  have major (u : ℝ) : (b u/2-u*deriv b u)^2 ≤ J.indicator (fun _ => C) u := by
    by_cases hu : u ∈ J
    · rw [indicator_of_mem hu]
      by_cases hb : u ∈ Icc P (2*P)
      · have hpos : 0 ≤ u := hP.le.trans hb.1
        obtain ⟨v,d⟩ := test.normalized u
        have ha : |b u/2| ≤ 1/2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact div_le_div_of_nonneg_right v (by norm_num)
        have hd : |deriv b u| ≤ 1/H := (le_div_iff₀ hH).mpr (by linarith)
        have hu' : |u*deriv b u| ≤ 2*P*(1/H) := by
          rw [abs_mul, abs_of_nonneg hpos]
          exact mul_le_mul hb.2 hd (abs_nonneg _) (by positivity)
        have htot := (abs_sub _ _).trans (add_le_add ha hu')
        apply sq_le_sq.mpr
        apply le_trans htot
        rw [abs_of_pos (by positivity : 0 < 3*P/H)]
        field_simp
        linarith [test.width_le]
      · obtain ⟨h₁,h₂⟩ := outside _ _ _ test.band hb
        rw [h₁,h₂]; simpa using sq_nonneg (3*P/H)
    · obtain ⟨h₁,h₂⟩ := outside _ _ _ hJ hu
      rw [indicator_of_notMem hu,h₁,h₂]
      norm_num
  have hij : Integrable (J.indicator (fun _ : ℝ => C)) :=
    (integrableOn_const (s := J) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have est := integral_mono hi hij major
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (show t ≤ t+H by linarith), smul_eq_mul, add_sub_cancel_left] at est
  change energy b ≤ H*(3*P/H)^2 at est
  calc
    _ ≤ (H*(3*P/H)^2)*H := mul_le_mul_of_nonneg_right est hH.le
    _ = _ := by field_simp; ring

end GoldbachSpectral
end LiLiuSource188

noncomputable section LiLiuSource189
open ConditionalGoldbach GoldbachSpectral MeasureTheory Set
open scoped ContDiff
namespace GoldbachSpectral435

def broad : ContDiffBump (1/2:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩

theorem broad_support : Function.support (broad:ℝ → ℝ) ⊆ Ioo (3/8:ℝ) (5/8) := by
  rw [broad.support_eq]
  intro u hu
  have d : |u-1/2|<1/8 := (Metric.mem_ball.mp hu : dist u (1/2:ℝ) < broad.rOut)
  obtain ⟨l,r⟩ := abs_lt.mp d
  exact ⟨by linarith,by linarith⟩

def broadWeight : FiniteModelWeight (broad : ℝ → ℝ) :=
  ⟨broad.contDiff,3/8,5/8,by norm_num,by norm_num,by norm_num,
    broad_support.trans Ioo_subset_Icc_self⟩

private def plusWeight {f g : ℝ → ℝ} (s : FiniteModelWeight f) (t : FiniteModelWeight g) :
    FiniteModelWeight (f+g) where
  smooth := s.smooth.add t.smooth
  lower := min s.lower t.lower
  upper := max s.upper t.upper
  lower_pos := lt_min s.lower_pos t.lower_pos
  upper_lt_one := max_lt s.upper_lt_one t.upper_lt_one
  lower_le_upper := (min_le_left _ _).trans (s.lower_le_upper.trans (le_max_left _ _))
  support_subset := by
    intro u nu
    by_cases p : f u=0
    · have h := t.mem_support_interval (u := u) (by intro z; apply nu; simp [p,z])
      exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩
    · have h := s.mem_support_interval p
      exact ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩

private theorem physical_samples {N : ℕ} {P : ℝ} (np : 0 < N) (small : P < (N:ℝ)/20) (b : ℝ → ℝ)
    (sf : Function.support b ⊆ Icc P (2*P)) :
    let M := 2*N
    let f := fun u : ℝ => b ((M:ℝ)*u)
    (∑ m ∈ Finset.range M, weights M f m*
      (if m.Coprime N then weights M broad (N+m)-weights M broad (N-m) else 0)) =
      -((oppositeSum N b:ℝ):ℂ)/(M:ℂ) := by
  intro M f
  have mp : 0 < (M:ℝ) := by dsimp [M]; positivity
  have nz : (M:ℂ)≠0 := by exact_mod_cast mp.ne'
  have sn : (Real.sqrt (M:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr mp).ne'
  have sq : (Real.sqrt (M:ℝ):ℂ)^2=(M:ℂ) := by exact_mod_cast Real.sq_sqrt mp.le
  have samp (m : ℕ) : weights M f m = ((mangoldt m*b m / Real.sqrt M:ℝ):ℂ) := by
    simp [weights,sampleValue,f,mul_div_cancel₀ _ mp.ne',mul_div_assoc]
  let W := fun m : ℕ => if m.Coprime N then mangoldt m*b m*(mangoldt (N-m)-mangoldt (N+m)) else 0
  have point (m : ℕ) : weights M f m*(if m.Coprime N then weights M broad (N+m)-weights M broad (N-m) else 0) =
      -(W m:ℂ)/(M:ℂ) := by
    rw [samp]
    by_cases z : b m=0
    · simp [z,W]
    · obtain ⟨_,h₂⟩ := sf z
      have ml : m < N := by exact_mod_cast (by linarith : (m:ℝ) < N)
      have flat (u : ℝ) (near : |u-1/2|≤1/16) : broad u=1 :=
        broad.one_of_mem_closedBall (by exact near : u ∈ Metric.closedBall (1/2:ℝ) broad.rIn)
      have plus : broad ((N+m:ℕ)/(M:ℝ))=1 := by
        apply flat
        apply abs_le.mpr
        constructor
        · have h : 1/2-1/16 ≤ ((N+m:ℕ):ℝ)/(M:ℝ) := (le_div_iff₀ mp).mpr (by dsimp [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
          linarith
        · have h : ((N+m:ℕ):ℝ)/(M:ℝ) ≤ 1/2+1/16 := (div_le_iff₀ mp).mpr (by dsimp [M]; push_cast; linarith)
          linarith
      have minus : broad ((N-m:ℕ)/(M:ℝ))=1 := by
        apply flat
        have lo : 1/2-1/16 ≤ ((N-m:ℕ):ℝ)/(M:ℝ) := (le_div_iff₀ mp).mpr (by dsimp [M]; push_cast [ml.le]; linarith)
        have hi : ((N-m:ℕ):ℝ)/(M:ℝ) ≤ 1/2+1/16 := (div_le_iff₀ mp).mpr (by dsimp [M]; push_cast [ml.le]; linarith [Nat.cast_nonneg (α := ℝ) m])
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      by_cases hc : m.Coprime N
      · simp only [W,ite_eq_left hc,weights,sampleValue,plus,minus,mul_one,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub]
        field_simp
        rw [← sq]
        ring
      · simp [W,hc]
  simp_rw [point]
  rw [← Finset.sum_div,Finset.sum_neg_distrib,← Complex.ofReal_sum]
  have truncate : ∑ m ∈ Finset.range M,W m = ∑ m ∈ Finset.range N,W m := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.range_mono (by dsimp [M]; omega))
    intro m _ outside
    have le : N ≤ m := by simpa using outside
    have z : b m=0 := by by_contra h; have rb := (sf h).2; linarith [show (N:ℝ) ≤ m by exact_mod_cast le]
    simp [W,z]
  rw [truncate]
  rfl

theorem actual_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ [NeZero N], Even N → Real.exp 10 < (N:ℝ) → GRH N →
      ∀ ha : alpha N < beta, ∀ H P : ℝ, ∀ b : ℝ → ℝ, ShiftTest N H P b →
      H*(oppositeSum N b)^2 ≤ C*P^2*N*‖residualOperator ha N‖^2 := by
  let A := (2*Real.pi)⁻¹*Real.exp 4
  have ap : 0 < A := by dsimp [A]; positivity
  let J := A*physicalEnergy broad+1
  have epos : 0 ≤ physicalEnergy broad := integral_nonneg (fun _ => sq_nonneg _)
  have jp : 0 < J := by dsimp [J]; positivity
  refine ⟨18*A*J,by positivity,?_⟩
  intro N inst he lar grh ha H P b test
  let M := 2*N
  let f := fun u : ℝ => b ((M:ℝ)*u)
  have np := NeZero.pos N
  have nr : 0 < (N:ℝ) := by exact_mod_cast np
  have mp : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hp : 0 < H := zero_lt_one.trans_le test.one_le
  have pp := hp.trans_le test.width_le
  have compactB := HasCompactSupport.of_support_subset_isCompact isCompact_Icc test.band
  have smooth := test.smooth
  have fsm : ContDiff ℝ 6 f := (smooth.comp (contDiff_const.mul contDiff_id)).of_le (by norm_num)
  have kb : Function.support f ⊆ Icc (P/M) (2*P/M) := by
    intro u hu
    obtain ⟨l,r⟩ := test.band hu
    exact ⟨(div_le_iff₀ mp).mpr (by linarith only [l,mul_comm (M:ℝ) u]),(le_div_iff₀ mp).mpr (by linarith only [r,mul_comm (M:ℝ) u])⟩
  have cap : 2*P/(M:ℝ) < 1/8 := (div_lt_iff₀ mp).mpr (by dsimp [M]; push_cast; linarith [test.small])
  let F : FiniteModelWeight f := ⟨fsm,_,_,div_pos pp mp,by linarith,div_le_div_of_nonneg_right (by linarith) mp.le,kb⟩
  have inF : Function.support f ⊆ Ioo (0:ℝ) (1/8) :=
    fun _ h => ⟨(div_pos pp mp).trans_le (kb h).1,(kb h).2.trans_lt cap⟩
  have refl (u : ℝ) : broad (1-u)=broad u := by
    have eqn := broad.sub (u-1/2)
    simpa only [show 1/2-(u-1/2)=1-u by ring,show 1/2+(u-1/2)=u by ring] using eqn
  have log10 : 10 < Real.log (N:ℝ) := by simpa using Real.log_lt_log (Real.exp_pos _) lar
  have linein : sigmaStar ∈ Ioo (alpha N) beta := by
    unfold sigmaStar alpha beta
    constructor
    · exact (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
    · norm_num
  have h := opposite_entry_bound N he lar grh ha f broad F broadWeight (plusWeight F broadWeight)
    inF broad_support refl sigmaStar (by norm_num [sigmaStar]) linein (by norm_num [sigmaStar])
  let sum := ∑ m ∈ Finset.range M, weights M f m*(if m.Coprime N then weights M broad (N+m)-weights M broad (N-m) else 0)
  have phys : sum = -((oppositeSum N b:ℝ):ℂ)/(M:ℂ) := physical_samples np test.small b test.band
  change ‖sum‖ ≤ ‖residualOperator ha N‖*Real.sqrt (normFunctional M f (alpha N))*Real.sqrt (normFunctional M broad (alpha N)) at h
  rw [phys,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast] at h
  have xnorm := norm_at_double_le N lar f F
  have ynorm := norm_at_double_le N lar broad broadWeight
  have bd := smooth.differentiable (by simp)
  have scaled := physical_rescale b bd (M:ℝ) mp
  change normFunctional M f (alpha N) ≤ A*physicalEnergy f at xnorm
  rw [scaled] at xnorm
  have c : Continuous (physicalDensity b) := (smooth.continuous.div_const _).sub
    (continuous_id.mul (smooth.continuous_deriv (by simp)))
  have c₁ : HasCompactSupport (fun u => b u/2) := by simp only [div_eq_mul_inv]; exact compactB.mul_right
  have c₂ : HasCompactSupport (physicalDensity b) := c₁.sub compactB.deriv.mul_left
  have ib : Integrable (fun u => (physicalDensity b u)^2) := (c.pow 2).integrable_of_hasCompactSupport
    (by simp only [pow_two]; exact c₂.mul_right)
  have eb : physicalEnergy b ≤ energy b := setIntegral_le_integral ib
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have ene := (mul_le_mul_of_nonneg_right eb hp.le).trans (shift_energy test ib)
  have xp : 0 ≤ normFunctional M f (alpha N) := by
    rw [← (doubled_quadratic N he lar grh ha f F sigmaStar (by norm_num [sigmaStar]) linein (by norm_num [sigmaStar])).1]
    positivity
  have yp : 0 ≤ normFunctional M broad (alpha N) := by
    rw [← (doubled_quadratic N he lar grh ha broad broadWeight sigmaStar (by norm_num [sigmaStar]) linein (by norm_num [sigmaStar])).1]
    positivity
  have X : normFunctional M f (alpha N)*M*H ≤ A*(9*P^2) := by
    have val := (le_div_iff₀ mp).mp (xnorm.trans_eq (mul_div_assoc ..).symm)
    exact (mul_le_mul_of_nonneg_right val hp.le).trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left ene ap.le))
  have Y : normFunctional M broad (alpha N) ≤ J := by dsimp [J]; linarith only [ynorm,show (0:ℝ) ≤ 1 by norm_num]
  have mag := (div_le_iff₀ mp).mp h
  have sq := pow_le_pow_left₀ (abs_nonneg _) mag 2
  rw [sq_abs] at sq
  simp only [mul_pow,Real.sq_sqrt xp,Real.sq_sqrt yp] at sq
  have stat := mul_le_mul X Y yp (mul_nonneg ap.le (by positivity))
  have final := mul_le_mul_of_nonneg_right stat (sq_nonneg ‖residualOperator ha N‖)
  have hsq := mul_le_mul_of_nonneg_left sq hp.le
  have result : H*(oppositeSum N b)^2 ≤ A*(9*P^2)*J*‖residualOperator ha N‖^2*M := by
    apply hsq.trans
    calc
      _ = (normFunctional M f (alpha N)*M*H * normFunctional M broad (alpha N)*‖residualOperator ha N‖^2)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right final mp.le
  dsimp [M] at result
  push_cast at result
  exact result.trans_eq (by ring)

end GoldbachSpectral435
end LiLiuSource189

noncomputable section LiLiuSource195
theorem spectral_band_prime_number_theorem : Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1) := Chebyshev.tendsto_theta_div_atTop
end LiLiuSource195

noncomputable section LiLiuSource196
namespace GoldbachSpectral

noncomputable def deltaSq (N : ℕ) (s : ℝ) := s * Real.log N ^ 3 / N

noncomputable def width (N : ℕ) (s h : ℝ) := h^2 * Real.log N ^ 3 / (N*s)

def Sbound (D M η : ℝ) := 4*η*(1-η)*M^2 ≤ D

open scoped Quaternion

end GoldbachSpectral
end LiLiuSource196

noncomputable section LiLiuSource197
namespace GoldbachSpectral.BandSieve
open Finset
open scoped BigOperators

def free (s : Finset ℕ) (n : ℕ) : ℤ :=
  ∏ p ∈ s, if p ∣ n then (0:ℤ) else 1

def hit (d n : ℕ) : ℤ := if d ∣ n then 1 else 0

private theorem subset_term {t : Finset ℕ} {n : ℕ}
    (prime : ∀ p ∈ t, Nat.Prime p) :
    (∏ p ∈ t, (if p ∣ n then (-1:ℤ) else 0)) =
      (-1:ℤ)^t.card * hit (∏ p ∈ t,p) n := by
  classical
  by_cases hall : ∀ p ∈ t, p ∣ n
  · have hd := Finset.prod_primes_dvd n (fun p hp => (prime p hp).prime) hall
    rw [hit, ite_eq_left hd, mul_one]
    calc
      _ = ∏ _ ∈ t, (-1:ℤ) := Finset.prod_congr rfl (fun p hp => ite_eq_left (hall p hp))
      _ = _ := Finset.prod_const _
  · push Not at hall
    obtain ⟨p,hp,hno⟩ := hall
    have hn : ¬ (∏ q ∈ t,q) ∣ n := fun h => hno ((Finset.dvd_prod_of_mem id hp).trans h)
    rw [hit, ite_eq_right hn, mul_zero]
    exact Finset.prod_eq_zero hp (ite_eq_right hno)

theorem inclusion_exclusion (s : Finset ℕ) (n : ℕ) (prime : ∀ p ∈ s, Nat.Prime p) :
    free s n = ∑ t ∈ s.powerset, (-1:ℤ)^t.card * hit (∏ p ∈ t,p) n := by
  classical
  unfold free
  calc
    _ = ∏ p ∈ s, (1 + (if p ∣ n then (-1:ℤ) else 0)) := by
      apply Finset.prod_congr rfl
      intro p _
      split_ifs <;> norm_num
    _ = _ := (Finset.prod_one_add s).trans (Finset.sum_congr rfl (fun t ht =>
      subset_term (fun p hp => prime p ((mem_powerset.mp ht) hp))))

private theorem absent {s : Finset ℕ} {z n j : ℕ} (hz : 1 ≤ z)
    (lower : ∀ p ∈ s, z ≤ p) (hn : 0 < n) (small : n < z^j) (hj : j ≤ s.card) :
    hit (∏ p ∈ s,p) n = 0 := by
  have hpow : z^j ≤ z^s.card := Nat.pow_le_pow_right hz hj
  have hprod : z^s.card ≤ ∏ p ∈ s,p := by
    simpa using (Finset.prod_le_prod (s := s) (f := fun _ => z) (g := id) lower)
  exact ite_eq_right (fun h => (not_lt_of_ge (hpow.trans (hprod.trans (Nat.le_of_dvd hn h)))) small)

def below (s : Finset ℕ) (k x y : ℕ) : ℤ :=
  ∑ t ∈ s.powerset, if t.card < k then
    (-1:ℤ)^t.card * (hit (∏ p ∈ t,p) x - hit (∏ p ∈ t,p) y) else 0

theorem extra_layer {s : Finset ℕ} {z k x y : ℕ} (hz : 1 ≤ z) (odd : Odd k)
    (pr : ∀ p ∈ s, Nat.Prime p) (band : ∀ p ∈ s, z ≤ p)
    (hx : 0 < x) (hxs : x < z^k) (hy : 0 < y) (hys : y < z^(k+1)) :
    free s x - free s y = below s k x y +
      ∑ t ∈ s.powerset, if t.card = k then hit (∏ p ∈ t,p) y else 0 := by
  classical
  rw [inclusion_exclusion s x pr,inclusion_exclusion s y pr, ← Finset.sum_sub_distrib]
  unfold below
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have lo := fun p (hp : p ∈ t) => band p (mem_powerset.mp ht hp)
  rcases lt_trichotomy t.card k with h|h|h
  · simp [h,ne_of_lt h,mul_sub]
  · have no := absent hz lo hx hxs h.ge
    rw [ite_eq_right (by omega : ¬ t.card < k), ite_eq_left h, h, odd.neg_one_pow, no]
    ring
  · have nx := absent hz lo hx hxs h.le
    have ny := absent hz lo hy hys (by omega)
    simp [nx,ny,show ¬t.card < k by omega,ne_of_gt h]

end GoldbachSpectral.BandSieve
end LiLiuSource197

noncomputable section LiLiuSource198
namespace GoldbachSpectral.BandSieve
open Filter Chebyshev Finset
open scoped Topology

theorem prime_mass_windows {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ X : ℝ, ∀ x ≥ X, ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ C*x →
      c*x ≤ b-a → (b-a)/2 ≤ theta b - theta a := by
  let ε := c/(4*C)
  have he : 0 < ε := div_pos hc (by positivity)
  obtain ⟨Y,hY⟩ := (Metric.tendsto_atTop.mp spectral_band_prime_number_theorem) ε he
  refine ⟨max Y 1,fun x hx a b ha hab hb hwidth => ?_⟩
  have hA : 0 < a := by grind
  have hB := hA.trans_le hab
  have err (y : ℝ) (hy : a ≤ y) : |theta y-y| ≤ ε*y := by
    have q := hY y (by grind)
    have eqn : theta y/y-1 = (theta y-y)/y := by rw [sub_div,div_self (hA.trans_le hy).ne']
    change dist (theta y/y) 1 < ε at q
    rw [Real.dist_eq, eqn, abs_div, abs_of_pos (hA.trans_le hy)] at q
    exact ((div_lt_iff₀ (hA.trans_le hy)).mp q).le
  obtain ⟨_,h₁⟩ := abs_le.mp (err a le_rfl)
  obtain ⟨h₂,_⟩ := abs_le.mp (err b hab)
  have e₁ := mul_le_mul_of_nonneg_left (hab.trans hb) he.le
  have e₂ := mul_le_mul_of_nonneg_left hb he.le
  have id : ε*(C*x) = c*x/4 := by dsimp [ε]; field_simp
  rw [id] at e₁ e₂
  linarith

def bandPrimes (z : ℕ) := Nat.primesLE (2*z) \ Nat.primesLE z

theorem mem_band {z p : ℕ} : p ∈ bandPrimes z ↔ p.Prime ∧ z < p ∧ p ≤ 2*z := by
  simp only [bandPrimes,Finset.mem_sdiff,Nat.mem_primesLE]
  grind

theorem band_mass (z : ℕ) :
    ∑ p ∈ bandPrimes z, Real.log p = theta (2*z:ℕ) - theta (z:ℝ) := by
  have subset : Nat.primesLE z ⊆ Nat.primesLE (2*z) := by
    intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,eq_sub_iff_add_eq]
  exact Finset.sum_sdiff subset

theorem band_population :
    ∃ Z : ℕ, ∀ z ≥ Z, (z:ℝ)/2 ≤ ((bandPrimes z).card:ℝ)*Real.log (2*z) := by
  obtain ⟨X,H⟩ := prime_mass_windows (c := 1) (C := 2) (by norm_num) (by norm_num)
  obtain ⟨Z,hZ⟩ := exists_nat_gt X
  refine ⟨Z,fun z hz => ?_⟩
  have h := H z (hZ.le.trans (by exact_mod_cast hz)) z (2*z) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) z]) le_rfl (by linarith)
  have eqn := band_mass z
  push_cast at eqn
  rw [← eqn] at h
  have upper := Finset.sum_le_sum (s := bandPrimes z) (f := fun p : ℕ => Real.log p)
    (g := fun _ => Real.log (2*(z:ℝ))) (fun p hp => Real.log_le_log
      (by exact_mod_cast (mem_band.mp hp).1.pos) (by exact_mod_cast (mem_band.mp hp).2.2))
  simp only [sum_const,nsmul_eq_mul] at upper
  linarith

end GoldbachSpectral.BandSieve
end LiLiuSource198

noncomputable section LiLiuSource199
open ConditionalGoldbach Chebyshev Finset Set
namespace GoldbachSpectral435

theorem exceptional_mass (M : ℕ) (hm : 0 < M) (s : Finset ℕ) (W : ℕ → ℝ)
    (cut : ∀ n∈s,n ≤ M) (weight : ∀ n∈s, W n ≤ 1)
    (noPrime : ∀ n∈s,n.Prime → W n=0) :
    ∑ n∈s,mangoldt n*W n ≤ 2*Real.sqrt M*Real.log M := by
  classical
  let A := (Finset.Ioc 0 M).filter (fun n => ¬n.Prime)
  have z (n : ℕ) (hn : n∈s) (out : n∉A) : mangoldt n*W n ≤ 0 := by
    by_cases p : n.Prime
    · simp [noPrime n hn p]
    · have nz : n=0 := by
        by_contra nz
        exact out (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero nz,cut n hn⟩,p⟩)
      simp [nz,mangoldt]
  calc
    _ ≤ ∑ n∈s,if n∈A then mangoldt n else 0 := by
      apply sum_le_sum
      intro n hn
      split
      · exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (weight _ hn)
      · exact z _ hn (by assumption)
    _ = ∑ n∈s.filter (·∈A),mangoldt n := (sum_filter ..).symm
    _ ≤ ∑ n∈A,mangoldt n := sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp hn).2)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = psi M-theta M := by simpa [A] using (psi_sub_theta_eq_sum_not_prime (M:ℝ)).symm
    _ ≤ _ := psi_sub_theta_le (by exact_mod_cast hm)

theorem missing_coprime (M q : ℕ) (hm : 0 < M) (hq : 0 < q) (s : Finset ℕ) (W : ℕ → ℝ)
    (cut : ∀ n∈s,n ≤ M) (weight : ∀ n∈s,W n ≤ 1) (low : ∀ n∈s,n ≤ q → W n=0) :
    (∑ n∈s,if n.Coprime q then 0 else mangoldt n*W n) ≤ 2*Real.sqrt M*Real.log M := by
  classical
  let f := fun n => if n.Coprime q then 0 else W n
  have h := exceptional_mass M hm s f cut (fun n hn => by
    dsimp [f]; split <;> first | exact zero_le_one | exact weight n hn) (fun n hn p => by
      dsimp [f]
      split
      · rfl
      next bad =>
        have dvd : n∣q := Classical.not_not.mp (fun no => bad (p.coprime_iff_not_dvd.mpr no))
        exact low n hn (Nat.le_of_dvd hq dvd))
  apply le_trans _ h
  apply sum_le_sum
  intro n _
  dsimp [f]; split_ifs <;> simp

def restrictedMass (q M m : ℕ) (t : ZMod q) (f : ℝ → ℝ) : ℝ :=
  ∑ n∈range M, if (n:ZMod q)=t ∧ n.Coprime m then weightedMangoldt M n f else 0

private theorem small_broad (M n : ℕ) (mp : 0 < M) (low : 4*n ≤ M) : broad (n/(M:ℝ))=0 := by
  by_contra nz
  have p := (broad_support nz).1
  have hr : 4*(n:ℝ) ≤ M := by exact_mod_cast low
  have r := (lt_div_iff₀ (show 0 < (M:ℝ) by exact_mod_cast mp)).mp p
  linarith

theorem class_all (q M m : ℕ) [NeZero q] (mp : 0 < M) (smallq : 4*q ≤ M) (smallm : 4*m ≤ M)
    (mpos : 0 < m) (t : ZMod q) (E : ℝ) (ep : 0 ≤ E)
    (ap : IsUnit t → |classMass q M t broad-principalMass q M broad/q.totient|≤E) :
    |restrictedMass q M m t broad-(if IsUnit t then principalMass q M broad/q.totient else 0)| ≤
      E+2*Real.sqrt M*Real.log M := by
  classical
  let s := (range M).filter (fun n : ℕ => (n:ZMod q)=t)
  let W := fun n : ℕ => broad (n/(M:ℝ))
  have cut (n : ℕ) (hn : n∈s) : n ≤ M := (mem_range.mp (mem_filter.mp hn).1).le
  have w (n : ℕ) : 0 ≤ weightedMangoldt M n broad := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg broad.nonneg
  have sum0 : classMass q M t broad = ∑ n∈s,weightedMangoldt M n broad := by simp only [classMass,s,sum_filter]
  have sum1 : restrictedMass q M m t broad =
      ∑ n∈s,if n.Coprime m then weightedMangoldt M n broad else 0 := by
    simp only [restrictedMass,s,sum_filter]; apply sum_congr rfl
    intro n _; split_ifs <;> simp_all
  have nonneg : 0 ≤ restrictedMass q M m t broad := by
    rw [sum1]; exact sum_nonneg (fun n _ => by split <;> first | exact w n | exact le_rfl)
  have less : restrictedMass q M m t broad ≤ classMass q M t broad := by
    rw [sum1,sum0]; exact sum_le_sum (fun n _ => by split <;> first | exact le_rfl | exact w n)
  by_cases unit : IsUnit t
  · rw [ite_eq_left unit]
    have loss := missing_coprime M m mp mpos s W cut (fun _ _ => broad.le_one)
      (fun n _ low => small_broad M n mp (by omega))
    have diff : classMass q M t broad-restrictedMass q M m t broad =
        ∑ n∈s,if n.Coprime m then 0 else mangoldt n*W n := by
      rw [sum0,sum1,← sum_sub_distrib]
      apply sum_congr rfl
      intro n _; split_ifs <;> simp [weightedMangoldt,W]
    rw [← diff] at loss
    obtain ⟨lo,hi⟩ := abs_le.mp (ap unit)
    have logpos : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have ex : 0 ≤ 2*Real.sqrt (M:ℝ)*Real.log M := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [ite_eq_right unit,sub_zero,abs_of_nonneg nonneg]
    have thin := exceptional_mass M mp s W cut (fun _ _ => broad.le_one) (fun n hn prim => by
      have bad : ¬n.Coprime q := fun c => unit ((mem_filter.mp hn).2 ▸ (ZMod.isUnit_iff_coprime n q).mpr c)
      have dvd : n∣q := Classical.not_not.mp (fun no => bad (prim.coprime_iff_not_dvd.mpr no))
      exact small_broad M n mp (by have l := Nat.le_of_dvd (NeZero.pos q) dvd; omega))
    rw [sum0] at less
    exact less.trans (thin.trans (by linarith))

theorem principal_lower : ∃ K : ℕ, ∀ M ≥ K, ∀ q : ℕ, 0 < q → 4*q ≤ M → (M:ℝ)/16 ≤ principalMass q M broad := by
  obtain ⟨X,P⟩ := GoldbachSpectral.BandSieve.prime_mass_windows (c := 1/4) (C := 3) (by norm_num) (by norm_num)
  obtain ⟨K,large⟩ := exists_nat_gt (max (4*X) 16)
  refine ⟨K,?_⟩
  intro M hM q qp small
  have mk : (K:ℝ) ≤ M := by exact_mod_cast hM
  have mp : 0 < (M:ℝ) := by linarith [lt_of_le_of_lt (le_max_right _ _) large]
  let a : ℝ := 7*M/16
  let b : ℝ := 9*M/16
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have ab : a ≤ b := by dsimp [a,b]; linarith
  have m := P (M/4) (by linarith [lt_of_le_of_lt (le_max_left _ _) large]) a b
    (by dsimp [a]; linarith) ab (by dsimp [b]; linarith) (by dsimp [a,b]; linarith)
  let I := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  have sub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun n hn =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hn).1.trans (Nat.floor_mono ab),(Nat.mem_primesLE.mp hn).2⟩
  have diff : theta b-theta a=∑ n∈I,Real.log n := by
    rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,sub_eq_iff_eq_add]
    exact (sum_sdiff sub).symm
  rw [diff] at m
  have info (n : ℕ) (hn : n∈I) : a < (n:ℝ) ∧ (n:ℝ) ≤ b ∧ n.Prime := by
    obtain ⟨up,down⟩ := mem_sdiff.mp hn
    obtain ⟨le,p⟩ := Nat.mem_primesLE.mp up
    exact ⟨(Nat.floor_lt ap.le).mp (lt_of_not_ge (fun h => down (Nat.mem_primesLE.mpr ⟨h,p⟩))),
      (Nat.le_floor_iff bp.le).mp le,p⟩
  have inc : I ⊆ range M := by
    intro n hn
    have u := (info n hn).2.1
    dsimp [b] at u
    exact mem_range.mpr (by exact_mod_cast (by linarith : (n:ℝ) < M))
  have hit (n : ℕ) (hn : n∈I) : Real.log n = if n.Coprime q then weightedMangoldt M n broad else 0 := by
    obtain ⟨l,u,p⟩ := info n hn
    dsimp [a] at l
    dsimp [b] at u
    have qr : 4*(q:ℝ) ≤ M := by exact_mod_cast small
    have nq : q < n := by exact_mod_cast (by linarith : (q:ℝ) < n)
    have cp := p.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt nq) (Nat.le_of_dvd qp dv))
    rw [ite_eq_left cp,weightedMangoldt,ArithmeticFunction.vonMangoldt_apply_prime p,broad.one_of_mem_closedBall,mul_one]
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/16:ℝ) ≤ (n:ℝ)/M-1/2 ∧ (n:ℝ)/M-1/2 ≤ 1/16
    have L := (le_div_iff₀ mp).mpr (by linarith : 7/16*(M:ℝ) ≤ n)
    have U := (div_le_iff₀ mp).mpr (by linarith : (n:ℝ) ≤ 9/16*M)
    constructor <;> linarith
  change _ ≤ ∑ n∈range M,if n.Coprime q then weightedMangoldt M n broad else 0
  apply (show (M:ℝ)/16≤∑ n∈I,Real.log n by dsimp only [a,b] at m; linarith only [m]).trans
  rw [sum_congr rfl hit]
  exact sum_le_sum_of_subset_of_nonneg inc (fun n _ _ => by
    split <;> first | exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg broad.nonneg | exact le_rfl)

end GoldbachSpectral435
end LiLiuSource199

noncomputable section LiLiuSource200
open scoped ContDiff
open ConditionalGoldbach Finset Set
namespace GoldbachSpectral435

theorem broad_lipschitz : ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, |broad x-broad y|≤D*|x-y| := by
  have sm : ContDiff ℝ ∞ (broad : ℝ → ℝ) := broad.contDiff
  obtain ⟨C,B⟩ := (sm.continuous_deriv (by simp)).bounded_above_of_compact_support broad.hasCompactSupport.deriv
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x y
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => sm.differentiable (by simp) z) (fun z _ => B z) (Set.mem_univ y) (Set.mem_univ x)
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem translate_supported (M j : ℕ) (f : ℕ → ℝ)
    (lo : ∀ n < j, f n=0) (hi : ∀ n ≥ M, f n=0) :
    ∑ u∈range M, f (u+j) = ∑ n∈range M,f n := by
  have front : ∑ n∈range j,f n=0 := sum_eq_zero (fun n hn => lo n (mem_range.mp hn))
  have tail : ∑ u∈range j,f (M+u)=0 := sum_eq_zero (fun n _ => hi (M+n) (by omega))
  have left := Finset.sum_range_add f j M
  have right := Finset.sum_range_add f M j
  rw [front,zero_add,Nat.add_comm j M] at left
  rw [tail,add_zero] at right
  rw [← right,left]
  apply sum_congr rfl
  intro u _
  rw [Nat.add_comm]

theorem weight_zero_low (M n : ℕ) (hm : 0 < M) (h : 4*n ≤ M) : broad (n/(M:ℝ))=0 := by
  by_contra nz
  have p := (broad_support nz).1
  have hr : 4*(n:ℝ) ≤ M := by exact_mod_cast h
  have r := (lt_div_iff₀ (show 0 < (M:ℝ) by exact_mod_cast hm)).mp p
  linarith

theorem weight_zero_high (M n : ℕ) (hm : 0 < M) (h : M ≤ n) : broad (n/(M:ℝ))=0 := by
  by_contra nz
  have p := (broad_support nz).2
  have hr : (M:ℝ) ≤ n := by exact_mod_cast h
  have r := (div_lt_iff₀ (show 0 < (M:ℝ) by exact_mod_cast hm)).mp p
  linarith

theorem class_translate {q : ℕ} [NeZero q] (M i j m : ℕ) (hm : 0 < M) (small : 4*j ≤ M) (a : ZMod q) :
    (∑ u∈range M, if ((u+i:ℕ):ZMod q)=a ∧ (u+j).Coprime m then weightedMangoldt M (u+j) broad else 0) =
      restrictedMass q M m (a+j-i) broad := by
  let f := fun n : ℕ => if (n:ZMod q)=a+j-i ∧ n.Coprime m then weightedMangoldt M n broad else 0
  have low (n : ℕ) (hn : n < j) : f n=0 := by simp [f,weightedMangoldt,weight_zero_low M n hm (by omega)]
  have high (n : ℕ) (hn : M ≤ n) : f n=0 := by simp [f,weightedMangoldt,weight_zero_high M n hm hn]
  rw [← show ∑ n∈range M,f n=restrictedMass q M m (a+j-i) broad from rfl,← translate_supported M j f low high]
  apply sum_congr rfl
  intro u _
  have h : ((u+i:ℕ):ZMod q)=a ↔ ((u+j:ℕ):ZMod q)=a+j-i := by push_cast; constructor <;> intro v <;> linear_combination v
  simp only [f,h]

theorem shift_weight_error {q : ℕ} (M i j m : ℕ) (hm : 0 < M) (jcap : j ≤ M) (a : ZMod q)
    (D : ℝ) (dp : 0 ≤ D) (lip : ∀ x y : ℝ, |broad x-broad y|≤D*|x-y|) :
    |∑ u∈range M, if ((u+i:ℕ):ZMod q)=a ∧ (u+j).Coprime m then
      mangoldt (u+j)*(broad ((u+i:ℕ)/(M:ℝ))-broad ((u+j:ℕ)/(M:ℝ))) else 0| ≤
      D*(i+j)*Real.log (2*M) := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have lg : 0 ≤ Real.log (2*(M:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))
  let A : ℝ := D*((i:ℝ)+j)/(M:ℝ)
  have ap : 0 ≤ A := by dsimp [A]; positivity
  let L := Real.log (2*(M:ℝ))
  have each (u : ℕ) (hu : u∈range M) :
      |if ((u+i:ℕ):ZMod q)=a ∧ (u+j).Coprime m then mangoldt (u+j)*(broad ((u+i:ℕ)/(M:ℝ))-broad ((u+j:ℕ)/(M:ℝ))) else 0|≤L*A := by
    split
    · rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have bd : mangoldt (u+j) ≤ L := by
        by_cases z : u+j=0
        · simpa [z,mangoldt] using lg
        · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast Nat.pos_of_ne_zero z) (by exact_mod_cast (show u+j ≤ 2*M by have := mem_range.mp hu; omega)))
      apply mul_le_mul bd _ (abs_nonneg _) lg
      have cmp : |((u+i:ℕ):ℝ)/M-((u+j:ℕ):ℝ)/M| ≤ ((i:ℝ)+j)/M := by
        rw [← sub_div,abs_div,abs_of_pos mp]
        push_cast
        apply div_le_div_of_nonneg_right _ mp.le
        rw [show (u:ℝ)+i-(u+j)=i-j by ring]
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
      exact (lip _ _).trans ((mul_le_mul_of_nonneg_left cmp dp).trans_eq (by dsimp [A]; ring))
    · simpa using mul_nonneg lg ap
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum each).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,L,A]
  field_simp

end GoldbachSpectral435
end LiLiuSource200

noncomputable section LiLiuSource201
open ConditionalGoldbach Finset
namespace GoldbachSpectral435

def shiftedMass (q M m : ℕ) (a : ZMod q) (plus : Bool) : ℝ :=
  ∑ n∈range M, if (n:ZMod q)=a ∧ m.Coprime n then
    mangoldt (if plus then n+m else n-m)*broad (n/(M:ℝ)) else 0

private def moved (q M i j m : ℕ) (a : ZMod q) : ℝ :=
  ∑ u∈range M, if ((u+i:ℕ):ZMod q)=a ∧ (u+j).Coprime m then
    mangoldt (u+j)*broad ((u+i:ℕ)/(M:ℝ)) else 0

private theorem moves (q M m : ℕ) (a : ZMod q) (hm : 0 < M) (small : 4*m ≤ M) :
    shiftedMass q M m a false = moved q M m 0 m a ∧ shiftedMass q M m a true = moved q M 0 m m a := by
  let f := fun n : ℕ => if (n:ZMod q)=a ∧ m.Coprime n then
    mangoldt (n-m)*broad (n/(M:ℝ)) else 0
  have front (n : ℕ) (hn : n < m) : f n=0 := by simp [f,weight_zero_low M n hm (by omega)]
  have tail (n : ℕ) (hn : M ≤ n) : f n=0 := by simp [f,weight_zero_high M n hm hn]
  constructor
  · change ∑ n∈range M,f n=_
    rw [← translate_supported M m f front tail]
    unfold moved
    apply sum_congr rfl
    intro u _
    simp only [f,Nat.add_zero,Nat.add_sub_cancel,Nat.coprime_add_self_right,(Nat.coprime_comm : m.Coprime u ↔ u.Coprime m)]
  · unfold shiftedMass moved
    apply sum_congr rfl
    intro n _
    simp only [ite_true,Nat.add_zero,Nat.coprime_add_self_left,(Nat.coprime_comm : m.Coprime n ↔ n.Coprime m)]

private theorem moved_error {q : ℕ} [NeZero q] (M i j m : ℕ) (hm : 0 < M) (js : 4*j ≤ M)
    (a : ZMod q) (D : ℝ) (dp : 0 ≤ D) (lip : ∀ x y : ℝ, |broad x-broad y|≤D*|x-y|) :
    |moved q M i j m a-restrictedMass q M m (a+j-i) broad| ≤ D*(i+j)*Real.log (2*M) := by
  rw [← class_translate M i j m hm js a,moved,← sum_sub_distrib]
  have h := shift_weight_error M i j m hm (by omega) a D dp lip
  convert h using 2
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp only [weightedMangoldt,sub_self,mul_sub]

theorem shifted_estimate :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q → GRH q →
      ∀ M m : ℕ, 0 < M → 4*q ≤ M → 0 < m → 4*m ≤ M → ∀ a : ZMod q, ∀ plus : Bool,
        let t := if plus then a+m else a-m
        |shiftedMass q M m a plus-(if IsUnit t then principalMass q M broad/q.totient else 0)| ≤
          Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2) + 2*Real.sqrt M*Real.log M + D*m*Real.log (2*M) := by
  obtain ⟨C,cp,ap⟩ := physical_AP broad broadWeight
  obtain ⟨D,dp,lip⟩ := broad_lipschitz
  refine ⟨C,D,cp,dp,?_⟩
  intro q inst hq g M m hm sq mp sm a plus t
  let E := Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2)
  have h := class_all q M m hm sq sm mp t E (by dsimp [E]; positivity) (ap q hq g M hm t)
  have shift : |shiftedMass q M m a plus-restrictedMass q M m t broad| ≤ D*m*Real.log (2*M) := by
    cases plus
    · rw [(moves q M m a hm sm).1]
      simpa [t] using moved_error M m 0 m hm (by omega) a D dp.le lip
    · rw [(moves q M m a hm sm).2]
      simpa [t] using moved_error M 0 m m hm sm a D dp.le lip
  exact (abs_sub_le _ (restrictedMass q M m t broad) _).trans ((add_le_add shift h).trans_eq (by dsimp [E]; ring))

end GoldbachSpectral435
end LiLiuSource201

noncomputable section LiLiuSource202
namespace GoldbachSpectral.BandSieve
open Finset

theorem residue_discrepancy {d : ℤ} (hd : 0 < d) (u v A B : ℤ) (hab : A ≤ B) :
    |((Finset.Ioc A B).filter (fun n => n ≡ u [ZMOD d])).card -
      (((Finset.Ioc A B).filter (fun n => n ≡ v [ZMOD d])).card : ℤ)| ≤ 2 := by
  have hq : (0:ℚ) < d := by exact_mod_cast hd
  have floorBound (r : ℤ) :
      |(((Finset.Ioc A B).filter (fun n => n ≡ r [ZMOD d])).card : ℚ) -
        ((B:ℚ)-A)/d| ≤ 1 := by
    have order : ((A:ℚ)-r)/d ≤ ((B:ℚ)-r)/d :=
      div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _) hq.le
    have eqn := Int.Ioc_filter_modEq_card A B hd r
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono order))] at eqn
    have fromZ := congrArg (fun t : ℤ => (t:ℚ)) eqn
    push_cast at fromZ
    rw [fromZ]
    obtain ⟨l₁,l₂⟩ := Int.floor_eq_iff.mp (rfl : ⌊((A:ℚ)-r)/d⌋ = _)
    obtain ⟨r₁,r₂⟩ := Int.floor_eq_iff.mp (rfl : ⌊((B:ℚ)-r)/d⌋ = _)
    have add : ((B:ℚ)-r)/d - ((A:ℚ)-r)/d = ((B:ℚ)-A)/d := by ring
    rw [← add]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have a := abs_le.mp (floorBound u)
  have b := abs_le.mp (floorBound v)
  have up : |(((Finset.Ioc A B).filter (fun n => n ≡ u [ZMOD d])).card : ℚ) -
      (((Finset.Ioc A B).filter (fun n => n ≡ v [ZMOD d])).card : ℚ)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  exact_mod_cast up

theorem abel_finite (a w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, a i * w i =
      (∑ i ∈ range n, a i)*w n +
      ∑ i ∈ range n, (∑ k ∈ range (i+1), a k)*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      Finset.sum_range_succ (f := fun i => (∑ k ∈ range (i+1), a k)*(w i-w (i+1))),
      Finset.sum_range_succ]
    ring

theorem weighted_discrepancy (a w : ℕ → ℝ) (n : ℕ) {D : ℝ}
    (bound : ∀ k ≤ n, |∑ i ∈ range k, a i| ≤ D) :
    |∑ i ∈ range n, a i*w i| ≤ D*(|w n| + ∑ i ∈ range n, |w i-w (i+1)|) := by
  rw [abel_finite, mul_add, Finset.mul_sum]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound n le_rfl) (abs_nonneg _)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound _ (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)

end GoldbachSpectral.BandSieve
end LiLiuSource202

noncomputable section LiLiuSource203
namespace GoldbachSpectral.BandSieve
open Finset

private theorem odd_divisor_class {d h : ℤ} (odd : Odd d) :
    Odd h ∧ d ∣ h ↔ h ≡ d [ZMOD 2*d] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨ho,j,rfl⟩
    obtain ⟨k,hk⟩ := (Int.odd_mul.mp ho).2
    exact ⟨-k,by rw [hk]; ring⟩
  · rintro ⟨k,hk⟩
    have e : h=d*(2*(-k)+1) := by linarith only [hk,show d*(2*(-k)+1)=d-2*d*k by ring]
    rw [e]
    exact ⟨odd.mul ⟨-k,rfl⟩,dvd_mul_right _ _⟩

theorem opposite_class {d : ℤ} (odd : Odd d) (m h : ℤ) :
    Odd h ∧ d ∣ (2*m-h) ↔ h ≡ 2*m-d [ZMOD 2*d] := by
  have parity : Odd h ↔ Odd (2*m-h) := by
    constructor
    · rintro ⟨j,hj⟩; exact ⟨m-j-1,by omega⟩
    · rintro ⟨j,hj⟩; exact ⟨m-j-1,by omega⟩
  rw [parity,odd_divisor_class odd,Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  rw [show d-(2*m-h) = -(2*m-d-h) by ring,dvd_neg]

theorem odd_class_discrepancy {d : ℤ} (hd : 0 < d) (od : Odd d) (m A B : ℤ) (le : A ≤ B) :
    |(((Ioc A B).filter (fun h => Odd h ∧ d ∣ h)).card:ℤ) -
      (((Ioc A B).filter (fun h => Odd h ∧ d ∣ 2*m-h)).card:ℤ)| ≤ 2 := by
  simp only [odd_divisor_class od,opposite_class od]
  exact residue_discrepancy (by positivity : 0 < 2*d) d (2*m-d) A B le

private theorem card_prefix (k : ℕ) (S : ℤ → Prop) [DecidablePred S] :
    ((range k).filter (fun i : ℕ => S i)).card =
      ((Ioc (-1:ℤ) ((k:ℤ)-1)).filter S).card := by
  have matchSets : (((range k).filter (fun i : ℕ => S i)).map Nat.castEmbedding) =
      ((Ioc (-1:ℤ) ((k:ℤ)-1)).filter S) := by
    ext i
    simp only [mem_map,mem_filter,mem_range,mem_Ioc,Nat.castEmbedding_apply]
    constructor
    · rintro ⟨n,⟨hn,ps⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,ps⟩
    · rintro ⟨⟨i0,ik⟩,ps⟩
      lift i to ℕ using (by omega)
      exact ⟨i,⟨by omega,ps⟩,rfl⟩
  rw [← matchSets,Finset.card_map]

theorem rounded_weight {d : ℤ} (hd : 0 < d) (odd : Odd d) (m : ℤ) (n : ℕ) (w : ℕ → ℝ) :
    |∑ i ∈ range n,
      ((if Odd (i:ℤ) ∧ d ∣ (i:ℤ) then (1:ℝ) else 0) -
       (if Odd (i:ℤ) ∧ d ∣ 2*m-(i:ℤ) then (1:ℝ) else 0))*w i| ≤
      2*(|w n|+∑ i ∈ range n, |w i-w (i+1)|) := by
  apply weighted_discrepancy
  intro k _
  let U := fun i : ℤ => Odd i ∧ d ∣ i
  let V := fun i : ℤ => Odd i ∧ d ∣ 2*m-i
  have eq (S : ℤ → Prop) [DecidablePred S] :
      (∑ i ∈ range k, if S (i:ℤ) then (1:ℝ) else 0) =
        (((Ioc (-1:ℤ) ((k:ℤ)-1)).filter S).card:ℝ) := by
    simpa only [Finset.sum_boole] using congrArg (Nat.cast : ℕ → ℝ) (card_prefix k S)
  change |∑ i ∈ range k, ((if U i then (1:ℝ) else 0) - (if V i then (1:ℝ) else 0))| ≤ 2
  rw [sum_sub_distrib,eq U,eq V]
  exact_mod_cast odd_class_discrepancy hd odd m (-1) (k-1) (by omega)

theorem odd_multiple_near (d A : ℕ) (hd : 0 < d) (odd : Odd d) :
    ∃ t : ℕ, Odd t ∧ d ∣ t ∧ A ≤ t+d ∧ t ≤ A+d := by
  let j := A/(2*d)
  have rem := Nat.mod_add_div A (2*d)
  have lt := Nat.mod_lt A (show 0 < 2*d by omega)
  refine ⟨d*(2*j+1),odd.mul ⟨j,rfl⟩,dvd_mul_right _ _,?_,?_⟩ <;>
    dsimp [j] <;> nlinarith only [rem,lt,Nat.zero_le (A % (2*d))]

theorem positive_layer_geometry {H P d m t : ℕ} (hp : 32*H ≤ P) (hd : 32*d ≤ P)
    (l : 3*P ≤ t+d) (u : t ≤ 3*P+d) (lower : t+2*H ≤ 2*m) (upper : 2*m ≤ t+3*H)
    (od : Odd t) (om : Odd m) :
    let h := 2*m-t
    let a := t-m
    2*H ≤ h ∧ h ≤ 3*H ∧ Odd h ∧ Even a ∧ P ≤ a ∧ 4*a ≤ 7*P ∧
      P ≤ m ∧ m ≤ 2*P ∧ m=a+h ∧ 2*m-h=t := by
  obtain ⟨i,oi⟩ := od
  obtain ⟨j,oj⟩ := om
  dsimp
  refine ⟨by omega,by omega,⟨2*j-i,by omega⟩,⟨i-j,by omega⟩,?_⟩
  omega

end GoldbachSpectral.BandSieve
end LiLiuSource203

noncomputable section LiLiuSource204
namespace GoldbachSpectral.BandSieve
open Finset

private noncomputable def lowHit (d m h : ℕ) : ℝ :=
  (if Odd h ∧ d ∣ h then 1 else 0) - (if Odd h ∧ d ∣ 2*m-h then 1 else 0)
noncomputable def plusHit (d m h : ℕ) : ℝ := if Odd h ∧ d ∣ 2*m-h then 1 else 0
noncomputable def diffFree (s : Finset ℕ) (m h : ℕ) : ℝ :=
  if Odd h then (free s h:ℝ) - (free s (2*m-h):ℝ) else 0

private theorem split_at (s : Finset ℕ) (k m h z : ℕ) (hz : 1 ≤ z) (odd : Odd k)
    (prime : ∀ p∈s,p.Prime) (band : ∀ p∈s,z ≤ p)
    (small : h < z^k) (low : h < 2*m) (high : 2*m < z^(k+1)) :
    diffFree s m h =
      (∑ t ∈ s.powerset.filter (fun t => t.card < k), (-1:ℝ)^t.card*lowHit (∏ p∈t,p) m h) +
      ∑ t ∈ s.powersetCard k, plusHit (∏ p∈t,p) m h := by
  classical
  rw [Finset.sum_filter,Finset.powersetCard_eq_filter,Finset.sum_filter]
  by_cases oh : Odd h
  · have hp : 0 < h := by obtain ⟨j,hj⟩ := oh; omega
    have eqn := congrArg (Int.cast : ℤ → ℝ) (extra_layer hz odd prime band hp small (by omega : 0 < 2*m-h) (by omega : 2*m-h < z^(k+1)))
    unfold below hit at eqn
    push_cast at eqn
    simpa [diffFree,oh,lowHit,plusHit] using eqn
  · simp [diffFree,lowHit,plusHit,oh]

private theorem low_round (d m L : ℕ) (hd : 0 < d) (od : Odd d) (left : L ≤ 2*m) (w : ℕ → ℝ) :
    |∑ h ∈ range L, lowHit d m h*w h| ≤ 2*(|w L|+∑ h ∈ range L, |w h-w (h+1)|) := by
  have od' : Odd (d:ℤ) := by exact_mod_cast od
  have bound := rounded_weight (by exact_mod_cast hd : (0:ℤ) < d) od' (m:ℤ) L w
  suffices eqn : (∑ h ∈ range L, lowHit d m h*w h) =
     ∑ h ∈ range L, ((if Odd (h:ℤ) ∧ (d:ℤ) ∣ (h:ℤ) then (1:ℝ) else 0) -
       (if Odd (h:ℤ) ∧ (d:ℤ) ∣ 2*(m:ℤ)-(h:ℤ) then 1 else 0))*w h by
    rw [eqn]; exact bound
  apply Finset.sum_congr rfl
  intro h hh
  have le : h ≤ 2*m := (Finset.mem_range.mp hh).le.trans left
  have odd' : Odd (h:ℤ) ↔ Odd h := by exact_mod_cast Iff.rfl
  have cast' : ((2*m-h:ℕ):ℤ) = 2*(m:ℤ)-(h:ℤ) := by push_cast [le]; rfl
  simp only [← cast',odd',Int.natCast_dvd_natCast,lowHit]

theorem signed_column (s : Finset ℕ) (z k L m : ℕ) (w : ℕ → ℝ)
    (hz : 2 ≤ z) (odd : Odd k) (prime : ∀ p∈s,p.Prime) (band : ∀ p∈s,z < p)
    (small : L ≤ z^k) (left : L ≤ 2*m) (high : 2*m < z^(k+1)) :
    (∑ t ∈ s.powersetCard k, ∑ h ∈ range L, plusHit (∏ p∈t,p) m h*w h) -
        ((s.powerset.filter (fun t => t.card < k)).card:ℝ)*
          (2*(|w L|+∑ h ∈ range L, |w h-w (h+1)|)) ≤
      ∑ h ∈ range L, diffFree s m h*w h := by
  classical
  let V := 2*(|w L|+∑ h ∈ range L, |w h-w (h+1)|)
  let S := s.powerset.filter (fun t => t.card < k)
  let A := fun (t : Finset ℕ) h => (-1:ℝ)^t.card*lowHit (∏ p∈t,p) m h*w h
  let B := fun (t : Finset ℕ) h => plusHit (∏ p∈t,p) m h*w h
  have identity (h : ℕ) (hh : h ∈ range L) : diffFree s m h*w h =
      (∑ t ∈ S,A t h) + ∑ t ∈ s.powersetCard k,B t h := by
    have bounds := Finset.mem_range.mp hh
    rw [split_at s k m h z (by omega) odd prime (fun p hp => (band p hp).le) (by omega) (by omega) high, add_mul,Finset.sum_mul,Finset.sum_mul]
  rw [Finset.sum_congr rfl identity,Finset.sum_add_distrib,Finset.sum_comm (s := range L) (t := S),
    Finset.sum_comm (s := range L) (t := s.powersetCard k)]
  have each (t : Finset ℕ) (ht : t ∈ S) : -V ≤ ∑ h ∈ range L, A t h := by
    have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    have od : Odd (∏ p∈t,p) := by
      apply Finset.prod_induction (fun p : ℕ => p) (fun n : ℕ => Odd n) (fun _ _ h g => h.mul g) (by decide)
      intro p hp
      exact (prime p (sub hp)).odd_of_ne_two (by have := band p (sub hp); omega)
    have hd : 0 < ∏ p∈t,p := Finset.prod_pos (fun p hp => (prime p (sub hp)).pos)
    have r := low_round (∏ p∈t,p) m L hd od left w
    have eqn : (∑ h ∈ range L, A t h) = (-1:ℝ)^t.card * ∑ h ∈ range L, lowHit (∏ p∈t,p) m h*w h := by
      simp [A,Finset.mul_sum,mul_assoc]
    have absbd : |∑ h ∈ range L, A t h| ≤ V := by rw [eqn,abs_mul,abs_pow]; simpa [V] using r
    exact (abs_le.mp absbd).1
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg] at total
  change _ - (S.card:ℝ)*V ≤ (∑ t ∈ S,∑ h ∈ range L,A t h) + ∑ t ∈ s.powersetCard k,∑ h ∈ range L,B t h
  dsimp only [B]
  linarith only [total]

end GoldbachSpectral.BandSieve
end LiLiuSource204

noncomputable section LiLiuSource205
namespace GoldbachSpectral.BandSieve
open Finset Chebyshev

theorem top_divisor_mass (ρ : ℝ) (rp : 0 < ρ) :
    ∃ X : ℝ, ∀ P H L d : ℕ, X ≤ P → 32*H ≤ P → ρ*P ≤ H → 3*H < L → 0 < d → 32*d ≤ P → Odd d →
      ∀ w v : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ m, 0 ≤ v m) →
        (∀ i, 2*H ≤ i → i ≤ 3*H → 1 ≤ w i) →
        (∀ m, m.Prime → 7*P ≤ 5*m → 5*m ≤ 8*P → Real.log m ≤ v m) →
      (H:ℝ)/4 ≤ ∑ m ∈ Icc P (2*P), v m * ∑ h ∈ range L, plusHit d m h*w h := by
  obtain ⟨X,hX⟩ := prime_mass_windows (c := ρ/2) (C := 2) (by positivity) (by norm_num)
  refine ⟨max X 4,?_⟩
  intro P H L d hp hP frac hL dp dsmall dOdd w v wp vp plateau prime
  obtain ⟨t,od,dvd,low,high⟩ := odd_multiple_near d (3*P) dp dOdd
  let a : ℝ := ((t:ℝ)+2*H)/2
  let b : ℝ := ((t:ℝ)+3*H)/2
  have pn : 4 ≤ P := by exact_mod_cast (le_trans (le_max_right X 4) hp)
  have ar : (P:ℝ) ≤ a := by
    dsimp [a]
    have la : 2*(P:ℝ) ≤ t+2*H := by exact_mod_cast (by omega : 2*P ≤ t+2*H)
    linarith
  have ab : a ≤ b := by dsimp [a,b]; linarith [Nat.cast_nonneg (α := ℝ) H]
  have br : b ≤ 2*P := by
    change ((t:ℝ)+3*H)/2 ≤ 2*P
    have eq : (t:ℝ)+3*H ≤ 4*P := by exact_mod_cast (by omega : t+3*H ≤ 4*P)
    linarith
  have mass := hX P ((le_max_left X 4).trans hp) a b ar ab br (by dsimp [a,b]; linarith)
  have sdiff : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hh
    obtain ⟨half,prime'⟩ := Nat.mem_primesLE.mp hh
    exact Nat.mem_primesLE.mpr ⟨half.trans (Nat.floor_mono ab),prime'⟩
  let I := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  have massI : (H:ℝ)/4 ≤ ∑ m ∈ I, Real.log m := by
    have diff : ∑ m ∈ I, Real.log m = theta b-theta a := by
      rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,eq_sub_iff_add_eq]
      exact Finset.sum_sdiff sdiff
    rw [diff]
    dsimp only [a,b] at mass
    linarith
  have info {m : ℕ} (hm : m∈I) : m.Prime ∧ t+2*H ≤ 2*m ∧ 2*m ≤ t+3*H := by
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨ub,pm⟩ := Nat.mem_primesLE.mp hb
    have lb : ⌊a⌋₊ < m := lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,pm⟩))
    have above : a < (m:ℝ) := (Nat.floor_lt (by linarith [ar, Nat.cast_nonneg (α := ℝ) P])).mp lb
    have below : (m:ℝ) ≤ b := (Nat.le_floor_iff (by linarith [ar,ab,Nat.cast_nonneg (α := ℝ) P])).mp ub
    dsimp [a] at above
    dsimp [b] at below
    exact ⟨pm,by exact_mod_cast (by linarith : (t:ℝ)+2*H ≤ 2*m),by exact_mod_cast (by linarith : 2*(m:ℝ) ≤ t+3*H)⟩
  have region {m : ℕ} (hm : m∈I) : 7*P ≤ 5*m ∧ 5*m ≤ 8*P := by
    obtain ⟨_,a1,a2⟩ := info hm
    omega
  have contained : I ⊆ Icc P (2*P) := by
    intro m hm
    have ⟨_,l,r⟩ := info hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have plus_non (m h : ℕ) : 0 ≤ plusHit d m h*w h := by
    unfold plusHit
    split <;> simp [wp]
  apply massI.trans
  apply (Finset.sum_le_sum (g := fun m => v m * ∑ h ∈ range L, plusHit d m h*w h) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg contained (fun m _ _ => mul_nonneg (vp _) (Finset.sum_nonneg (fun h _ => plus_non m h))))
  intro m hm
  obtain ⟨pm,ml,mu⟩ := info hm
  have reg := region hm
  have mo := pm.odd_of_ne_two (by omega)
  obtain ⟨hl,hu,ho,_,_,_,_,_,_,eid⟩ := positive_layer_geometry hP dsmall low high ml mu od mo
  let j := 2*m-t
  have hit : plusHit d m j = 1 := by
    unfold plusHit
    exact ite_eq_left ⟨ho,eid.symm ▸ dvd⟩
  have htop : 1 ≤ ∑ h ∈ range L, plusHit d m h*w h := by
    apply le_trans _ (Finset.single_le_sum (fun h _ => plus_non m h) (show j ∈ range L from mem_range.mpr (by dsimp [j]; omega)))
    rw [hit,one_mul]
    exact plateau j hl hu
  exact (prime m pm reg.1 reg.2).trans (le_mul_of_one_le_right (vp m) htop)

theorem lower_layer_card (s : Finset ℕ) (k : ℕ) :
    (s.powerset.filter (fun t => t.card < k)).card ≤ k*(s.card+1)^(k-1) := by
  classical
  have sub : s.powerset.filter (fun t => t.card < k) ⊆ (range k).biUnion (fun j => s.powersetCard j) := by
    intro t ht
    obtain ⟨h,hk⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨t.card,mem_range.mpr hk,mem_powersetCard.mpr ⟨mem_powerset.mp h,rfl⟩⟩
  apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range k,(s.card+1)^(k-1) := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : s.card ≤ s.card+1) _).trans
        (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hj; omega)))
    _ = _ := by simp

theorem signed_matrix_lower (ρ : ℝ) (rp : 0 < ρ) :
    ∃ X : ℝ, ∀ (s : Finset ℕ) (z k H L P : ℕ) (w v : ℕ → ℝ),
      X ≤ P → 2 ≤ z → Odd k → (∀ p∈s,p.Prime) → (∀ p∈s,z < p) →
      L ≤ z^k → L ≤ P → 4*P < z^(k+1) → 32*H ≤ P → ρ*P ≤ H → 3*H < L →
      (∀ t∈s.powersetCard k, 32*(∏ p∈t,p) ≤ P) →
      (∀ i,0 ≤ w i) → (∀ m,0 ≤ v m) → (∀ i, 2*H ≤ i → i ≤ 3*H → 1 ≤ w i) →
      (∀ m, m.Prime → 7*P ≤ 5*m → 5*m ≤ 8*P → Real.log m ≤ v m) →
      ((s.card.choose k:ℕ):ℝ)*(H/4:ℝ) -
        ((k*(s.card+1)^(k-1):ℕ):ℝ)*(2*(|w L|+∑ h∈range L, |w h-w (h+1)|))*(∑ m∈Icc P (2*P),v m)
        ≤ ∑ m∈Icc P (2*P), v m*(∑ h ∈ range L,diffFree s m h*w h) := by
  obtain ⟨X,pos⟩ := top_divisor_mass ρ rp
  refine ⟨X,?_⟩
  intro s z k H L P w v x hz od pr band sl left top hr ratio span dmax wp vp flat vprime
  let V := 2*(|w L|+∑ h∈range L, |w h-w (h+1)|)
  let T := s.powersetCard k
  let C := Icc P (2*P)
  let B := fun (m : ℕ) (t : Finset ℕ) => ∑ h ∈ range L,plusHit (∏ p∈t,p) m h*w h
  let e : ℝ := ((s.powerset.filter (fun t=>t.card < k)).card:ℝ)*V
  have high (t : Finset ℕ) (ht : t∈T) : (H:ℝ)/4 ≤ ∑ m∈C,v m*B m t := by
    have sub := (mem_powersetCard.mp ht).1
    have dpos := Finset.prod_pos (s := t) (f := id) (fun p hp => (pr p (sub hp)).pos)
    have dOdd : Odd (∏ p∈t,p) := Finset.prod_induction id Odd (fun _ _ a b => a.mul b) (by decide)
      (fun p hp => (pr p (sub hp)).odd_of_ne_two (by have := band p (sub hp); omega))
    exact pos P H L (∏ p∈t,p) x hr ratio span dpos (dmax t ht) dOdd w v wp vp flat vprime
  have mass := Finset.sum_le_sum high
  simp only [Finset.sum_const,nsmul_eq_mul] at mass
  rw [Finset.sum_comm] at mass
  have row (m : ℕ) (hm : m∈C) : v m*((∑ t∈T,B m t)-e) ≤ v m*(∑ h∈range L,diffFree s m h*w h) := by
    obtain ⟨ml,mu⟩ := mem_Icc.mp hm
    exact mul_le_mul_of_nonneg_left (signed_column s z k L m w hz od pr band sl (by omega) (by omega)) (vp m)
  have all := Finset.sum_le_sum row
  have paid : ∑ m∈C,v m*((∑ t∈T,B m t)-e) = (∑ m∈C,∑ t∈T,v m*B m t)-e*∑ m∈C,v m := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    simp_rw [mul_comm (v _) e]
  rw [paid] at all
  have nn : 0 ≤ V := by dsimp [V]; positivity
  have vv : 0 ≤ ∑ m∈C,v m := sum_nonneg (fun m _ => vp m)
  have comp : e ≤ ((k*(s.card+1)^(k-1):ℕ):ℝ)*V :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast lower_layer_card s k) nn
  have ecomp := mul_le_mul_of_nonneg_right comp vv
  have tc : T.card=s.card.choose k := card_powersetCard _ _
  rw [tc] at mass
  exact (sub_le_sub mass ecomp).trans all

end GoldbachSpectral.BandSieve
end LiLiuSource205

noncomputable section LiLiuSource206
namespace GoldbachSpectral.BandSieve
open Finset

def wheel (s : Finset ℕ) := 2*∏ p∈s,p

private theorem free_indicator (s : Finset ℕ) (n : ℕ) (pr : ∀ p∈s,p.Prime) :
    free s n = if n.Coprime (∏ p∈s,p) then 1 else 0 := by
  classical
  by_cases h : n.Coprime (∏ p∈s,p)
  · rw [ite_eq_left h,free]
    apply Finset.prod_eq_one
    intro p hp
    have c := Nat.coprime_prod_right_iff.mp h p hp
    exact ite_eq_right ((pr p hp).coprime_iff_not_dvd.mp c.symm)
  · rw [ite_eq_right h,free]
    have hn : ¬∀ p ∈ s, n.Coprime p := fun all => h (Nat.coprime_prod_right_iff.mpr all)
    push Not at hn
    obtain ⟨p,hp,hc⟩ := hn
    apply Finset.prod_eq_zero hp
    apply ite_eq_left
    by_contra no
    exact hc ((pr p hp).coprime_iff_not_dvd.mpr no).symm

theorem wheel_at (s : Finset ℕ) (pr : ∀ p∈s,p.Prime) (m h : ℕ) (le : h ≤ m) :
    diffFree s m h = (if h.Coprime (wheel s) then (1:ℝ) else 0) -
        (if (2*m-h).Coprime (wheel s) then 1 else 0) := by
  have same : Odd (2*m-h) ↔ Odd h := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨m-t-1,by omega⟩
    · rintro ⟨t,ht⟩
      exact ⟨m-t-1,by omega⟩
  simp only [wheel,Nat.coprime_mul_iff_right,Nat.coprime_two_right,same,diffFree,free_indicator s _ pr]
  split_ifs <;> norm_num <;> tauto

private theorem reverse_short_sum {m L R : ℕ} (hr : m ≤ R) (hl : L ≤ m) (F : ℕ → ℕ → ℝ) :
    ∑ h∈range L, F (m-h) h =
      ∑ a∈range (R+1), if a ≤ m ∧ m-a < L then F a (m-a) else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun h _ => m-h)
  · intro h hh
    have hlt := mem_range.mp hh
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro h hh k hk eqn
    have := mem_range.mp hh
    have := mem_range.mp hk
    omega
  · intro a ha
    obtain ⟨_,l,r⟩ := mem_filter.mp ha
    exact ⟨m-a,mem_range.mpr r,by omega⟩
  · intro h hh
    congr 1
    have := mem_range.mp hh
    omega

theorem transpose (s : Finset ℕ) (pr : ∀ p∈s,p.Prime) (P L : ℕ) (left : L ≤ P)
    (w v : ℕ → ℝ) (vo : ∀ m, ¬Odd m → v m=0) :
    (∑ m∈Icc P (2*P), v m*∑ h∈range L,diffFree s m h*w h) =
      ∑ a∈(range (2*P+1)).filter Even, ∑ m∈Icc P (2*P),
        if a ≤ m ∧ m-a < L then v m*w (m-a)*((if (m-a).Coprime (wheel s) then (1:ℝ) else 0) -
          (if (a+m).Coprime (wheel s) then 1 else 0)) else 0 := by
  classical
  rw [Finset.sum_comm (s := (range (2*P+1)).filter Even)]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases om : Odd m
  · let F := fun a h : ℕ => if Even a then v m*w h*((if h.Coprime (wheel s) then (1:ℝ) else 0) -
      (if (a+m).Coprime (wheel s) then 1 else 0)) else 0
    have ml := (mem_Icc.mp hm).1
    have mu := (mem_Icc.mp hm).2
    have pt (h : ℕ) (hh : h∈range L) : v m*(diffFree s m h*w h) = F (m-h) h := by
      have lt := mem_range.mp hh
      have eqn : m-h+m = 2*m-h := by omega
      by_cases ea : Even (m-h)
      · rw [wheel_at s pr m h (by omega)]
        simp [F,ea,eqn,mul_comm,mul_left_comm,mul_assoc]
      · have eh : ¬Odd h := by
          rintro ⟨j,hj⟩
          obtain ⟨i,hi⟩ := om
          exact ea ⟨i-j,by omega⟩
        simp [diffFree,eh,F,ea]
    rw [Finset.mul_sum,Finset.sum_congr rfl pt,reverse_short_sum mu (left.trans ml),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [F]; split_ifs <;> rfl
  · simp [vo m om]

end GoldbachSpectral.BandSieve
end LiLiuSource206

noncomputable section LiLiuSource208
namespace GoldbachSpectral.BandSieve
open Finset Set ArithmeticFunction
open scoped ContDiff

def inner : ContDiffBump (5/2:ℝ) := ⟨1/2,3/2,by norm_num,by norm_num⟩
def outer : ContDiffBump (3/2:ℝ) := ⟨1/8,1/2,by norm_num,by norm_num⟩
def wfun (H : ℝ) (h : ℕ) : ℝ := inner ((h:ℝ)/H)
def vfun (P : ℝ) (m : ℕ) : ℝ := if Odd m then vonMangoldt m*outer ((m:ℝ)/P) else 0
def shape (a H P : ℝ) (x : ℝ) : ℝ := inner ((x-a)/H)*outer (x/P)

theorem sample_data {P H : ℕ} (pp : 4 ≤ P) (hp : 0 < H) :
    (∀ i,0 ≤ wfun H i) ∧ (∀ m,0 ≤ vfun P m) ∧
    (∀ i : ℕ, 2 * H ≤ i → i ≤ 3 * H → 1 ≤ wfun H i) ∧
    (∀ m : ℕ, m.Prime → 7*P ≤ 5*m → 5*m ≤ 8*P → Real.log m ≤ vfun P m) ∧
    (∑ m∈Finset.Icc P (2*P),vfun P m) ≤ (P+1:ℝ)*Real.log (2*P) := by
  have ph : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  refine ⟨fun _ => inner.nonneg,?_,?_,?_,?_⟩
  · intro m
    unfold vfun
    split
    · exact mul_nonneg vonMangoldt_nonneg outer.nonneg
    · exact le_rfl
  · intro i h1 h2
    unfold wfun
    apply le_of_eq
    symm
    apply inner.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/2:ℝ) ≤ i/H-5/2 ∧ (i:ℝ)/H-5/2 ≤ 1/2
    have x : 2 ≤ (i:ℝ)/H := (le_div_iff₀ hh).mpr (by exact_mod_cast h1)
    have y : (i:ℝ)/H ≤ 3 := (div_le_iff₀ hh).mpr (by exact_mod_cast h2)
    constructor <;> linarith
  · intro m pr h1 h2
    have od := pr.odd_of_ne_two (by omega)
    rw [vfun,ite_eq_left od,vonMangoldt_apply_prime pr,outer.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/8:ℝ) ≤ m/P-3/2 ∧ (m:ℝ)/P-3/2 ≤ 1/8
    have x : 7/5 ≤ (m:ℝ)/P := (le_div_iff₀ ph).mpr (by
      have a : 7*(P:ℝ) ≤ 5*m := by exact_mod_cast h1
      linarith)
    have y : (m:ℝ)/P ≤ 8/5 := (div_le_iff₀ ph).mpr (by
      have a : 5*(m:ℝ) ≤ 8*P := by exact_mod_cast h2
      linarith)
    constructor <;> linarith
  · have est (m : ℕ) (hm : m∈Finset.Icc P (2*P)) : vfun P m ≤ Real.log (2*(P:ℝ)) := by
      obtain ⟨l,r⟩ := Finset.mem_Icc.mp hm
      have lg := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast r : (m:ℝ) ≤ 2*P)
      unfold vfun
      split
      · exact (mul_le_of_le_one_right vonMangoldt_nonneg outer.le_one).trans (vonMangoldt_le_log.trans lg)
      · exact Real.log_nonneg (by linarith [show (4:ℝ) ≤ P by exact_mod_cast pp])
    have sum := Finset.sum_le_sum est
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc] at sum
    simpa only [show 2*P+1-P=P+1 by omega,Nat.cast_add,Nat.cast_one] using sum

theorem variation_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ, 0 < H →
      let L := 4*H+1
      2*(|wfun H L|+∑ i∈range L,|wfun H i-wfun H (i+1)|) ≤ D := by
  have sm : ContDiff ℝ ∞ (inner : ℝ → ℝ) := inner.contDiff
  obtain ⟨C,B⟩ := (sm.continuous_deriv (by simp)).bounded_above_of_compact_support inner.hasCompactSupport.deriv
  have cp : 0 ≤ C := (abs_nonneg _).trans (B 0)
  refine ⟨2*(1+5*C),by positivity,?_⟩
  intro H hp L
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have step (i : ℕ) (_hi : i∈range L) : |wfun H i-wfun H (i+1)| ≤ C/(H:ℝ) := by
    have bound := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => sm.differentiable (by simp) x) (fun x _ => B x)
      (Set.mem_univ (((i+1:ℕ):ℝ)/H)) (Set.mem_univ ((i:ℝ)/H))
    simp only [Real.norm_eq_abs, Nat.cast_add,Nat.cast_one] at bound
    have eqn : (i:ℝ)/H-(i+1)/H=-(1/(H:ℝ)) := by ring
    simpa only [wfun,Nat.cast_add,Nat.cast_one,eqn,abs_neg,abs_of_nonneg (one_div_nonneg.mpr hh.le),mul_one_div] using bound
  have sum := Finset.sum_le_sum step
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  have lc : (L:ℝ) ≤ 5*H := by exact_mod_cast (show L ≤ 5*H by dsimp [L]; omega)
  have s := mul_le_mul_of_nonneg_right lc (div_nonneg cp hh.le)
  have eqn : 5*(H:ℝ)*(C/H)=5*C := by field_simp
  have small : |wfun H L|≤1 := by rw [wfun,abs_of_nonneg inner.nonneg]; exact inner.le_one
  linarith

private theorem bump_derivative {t : ℝ} (B : ContDiffBump t) (a H x : ℝ) :
    HasDerivAt (fun y : ℝ => B ((y-a)/H)) (deriv (B : ℝ → ℝ) ((x-a)/H)/H) x := by
  have d := ((hasDerivAt_id x).sub_const a).div_const H
  simpa only [Function.comp_def,id_eq,mul_one_div] using
    (((B.contDiff : ContDiff ℝ ∞ (B : ℝ → ℝ)).differentiable (by simp) ((x-a)/H)).hasDerivAt.comp x d)

theorem row_tests : ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (a H P : ℝ), 1 ≤ H → 3*H ≤ P → P < (N:ℝ)/20 →
    ShiftTest N (3*H) P (fun x => shape a H P x/D) := by
  obtain ⟨A,hA⟩ := ((inner.contDiff : ContDiff ℝ ∞ (inner : ℝ → ℝ)).continuous_deriv (by simp)).bounded_above_of_compact_support inner.hasCompactSupport.deriv
  obtain ⟨B,hB⟩ := ((outer.contDiff : ContDiff ℝ ∞ (outer : ℝ → ℝ)).continuous_deriv (by simp)).bounded_above_of_compact_support outer.hasCompactSupport.deriv
  have ap : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have bp : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let D := 1+3*(A+B)
  have dp : 0 < D := by dsimp [D]; positivity
  refine ⟨D,dp,?_⟩
  intro N a H P hh size small
  have hp : 0 < H := by linarith
  have pp : 0 < P := by linarith
  have inside (x : ℝ) (hx : shape a H P x/D ≠ 0) : P < x ∧ x < 2*P ∧ a+H < x ∧ x < a+4*H := by
    have z := (div_ne_zero_iff.mp hx).1
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp z
    change (x-a)/H ∈ Function.support inner at l
    change x/P ∈ Function.support outer at r
    rw [inner.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at l
    rw [outer.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at r
    change -(3/2:ℝ) < (x-a)/H-5/2 ∧ (x-a)/H-5/2 < 3/2 at l
    change -(1/2:ℝ) < x/P-3/2 ∧ x/P-3/2 < 1/2 at r
    have l₁ := (lt_div_iff₀ hp).mp (by linarith [l.1] : 1 < (x-a)/H)
    have l₂ := (div_lt_iff₀ hp).mp (by linarith [l.2] : (x-a)/H < 4)
    have r₁ := (lt_div_iff₀ pp).mp (by linarith [r.1] : 1 < x/P)
    have r₂ := (div_lt_iff₀ pp).mp (by linarith [r.2] : x/P < 2)
    exact ⟨by linarith,r₂,by linarith,by linarith⟩
  refine ⟨by linarith,size,small,?_,?_,⟨a+H,?_⟩,?_⟩
  · exact ((inner.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (outer.contDiff.comp (contDiff_id.div_const _))).div_const _
  · intro x hx
    have z := inside x hx
    exact ⟨z.1.le,z.2.1.le⟩
  · intro x hx
    have z := inside x hx
    exact ⟨z.2.2.1.le,by linarith [z.2.2.2]⟩
  · intro x
    have d₁ := bump_derivative inner a H x
    have d₂ : HasDerivAt (fun y : ℝ => outer (y/P)) (deriv (outer : ℝ → ℝ) (x/P)/P) x := by
      simpa using bump_derivative outer 0 P x
    have d := ((d₁.mul d₂).div_const D).deriv
    simp only [Pi.mul_apply] at d
    rw [abs_div,abs_of_pos dp]
    constructor
    · apply (div_le_one dp).mpr
      rw [shape,abs_mul,abs_of_nonneg inner.nonneg,abs_of_nonneg outer.nonneg]
      exact ((mul_le_of_le_one_right inner.nonneg outer.le_one).trans inner.le_one).trans (by dsimp [D]; linarith)
    · change 3*H*|deriv (fun y => (inner ((y-a)/H)*outer (y/P))/D) x|≤1
      rw [d,abs_div,abs_of_pos dp,← mul_div_assoc,div_le_one dp]
      have tri := abs_add_le (deriv (inner : ℝ → ℝ) ((x-a)/H)/H*outer (x/P)) (inner ((x-a)/H)*(deriv (outer : ℝ → ℝ) (x/P)/P))
      simp only [abs_mul,abs_div,abs_of_pos hp,abs_of_pos pp,abs_of_nonneg inner.nonneg,abs_of_nonneg outer.nonneg] at tri
      have j := mul_le_of_le_one_right (div_nonneg (abs_nonneg (deriv (inner : ℝ → ℝ) ((x-a)/H))) hp.le) (outer.le_one (x := x/P))
      have k := mul_le_of_le_one_left (div_nonneg (abs_nonneg (deriv (outer : ℝ → ℝ) (x/P))) pp.le) (inner.le_one (x := (x-a)/H))
      have aa := div_le_div_of_nonneg_right (hA ((x-a)/H)) hp.le
      have bb := div_le_div_of_nonneg_right (hB (x/P)) pp.le
      have b' := div_le_div_of_nonneg_left bp hp (by linarith : H ≤ P)
      have bound := tri.trans (add_le_add (j.trans aa) (k.trans (bb.trans b')))
      have mul := mul_le_mul_of_nonneg_left bound (show 0 ≤ 3*H by positivity)
      have id : 3*H*(A/H+B/H)=3*(A+B) := by field_simp
      exact mul.trans (by rw [id]; dsimp [D]; linarith)

end GoldbachSpectral.BandSieve
end LiLiuSource208

noncomputable section LiLiuSource209
namespace GoldbachSpectral.BandSieve
open Finset ArithmeticFunction Filter
open scoped Topology

def row (q a H P : ℕ) : ℝ :=
  ∑ m∈Finset.Icc P (2*P),vonMangoldt m*shape a H P m*
    ((if (Int.natAbs ((a:ℤ)-m)).Coprime q then (1:ℝ) else 0)-
      (if (a+m).Coprime q then 1 else 0))

theorem row_identity (s : Finset ℕ) (a H P : ℕ) (he : Even a) (hp : 0 < H) :
    (∑ m∈Finset.Icc P (2*P), if a ≤ m ∧ m-a < 4*H+1 then
      vfun P m*wfun H (m-a)*((if (m-a).Coprime (wheel s) then (1:ℝ) else 0)-
        (if (a+m).Coprime (wheel s) then 1 else 0)) else 0) = row (wheel s) a H P := by
  apply Finset.sum_congr rfl
  intro m _
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  by_cases range : a ≤ m ∧ m-a < 4*H+1
  · rw [ite_eq_left range]
    have natabs : Int.natAbs ((a:ℤ)-m)=m-a := by omega
    rw [natabs]
    by_cases odd : Odd m
    · simp only [wfun,vfun,ite_eq_left odd,shape,Nat.cast_sub range.1]
      ring
    · have em := Nat.not_odd_iff_even.mp odd
      have ed : Even (m-a) := by
        obtain ⟨i,hi⟩ := em
        obtain ⟨j,hj⟩ := he
        exact ⟨i-j,by omega⟩
      have es : Even (a+m) := he.add em
      have notunit {n : ℕ} (even : Even n) : ¬n.Coprime (wheel s) := by
        intro u
        exact (Nat.not_odd_iff_even.mpr even) (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp u).1)
      simp [vfun,odd,notunit ed,notunit es]
  · rw [ite_eq_right range]
    have zero : inner (((m:ℝ)-a)/H)=0 := by
      by_contra z
      change ((m:ℝ)-a)/H ∈ Function.support inner at z
      rw [inner.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at z
      change -(3/2:ℝ) < ((m:ℝ)-a)/H-5/2 ∧ ((m:ℝ)-a)/H-5/2 < 3/2 at z
      have lo := (lt_div_iff₀ hh).mp (by linarith [z.1] : 1 < ((m:ℝ)-a)/H)
      have hi := (div_lt_iff₀ hh).mp (by linarith [z.2] : ((m:ℝ)-a)/H < 4)
      have l : a+H < m := by exact_mod_cast (by linarith : (a:ℝ)+H < m)
      have r : m < a+4*H := by exact_mod_cast (by linarith : (m:ℝ) < a+4*H)
      exact range ⟨by omega,by omega⟩
    simp [shape,zero]

theorem row_signal (ρ : ℝ) (rp : 0 < ρ) :
    ∃ X V : ℝ, 0 < V ∧ ∀ (s : Finset ℕ) (z k H P : ℕ),
      X ≤ P → 4 ≤ P → 0 < H → 2 ≤ z → Odd k → (∀ p∈s,p.Prime) → (∀ p∈s,z < p) →
      4*H+1 ≤ z^k → 4*H+1 ≤ P → 4*P < z^(k+1) → 32*H ≤ P → ρ*P ≤ H →
      (∀ t∈s.powersetCard k, 32*(∏ p∈t,p) ≤ P) →
      ∃ a ≤ 2*P, Even a ∧
        ((s.card.choose k:ℕ):ℝ)*(H/4:ℝ) -
          ((k*(s.card+1)^(k-1):ℕ):ℝ)*V*((P+1:ℝ)*Real.log (2*P)) ≤
            (2*P+1:ℝ)*max 0 (row (wheel s) a H P) := by
  obtain ⟨X,M⟩ := signed_matrix_lower ρ rp
  obtain ⟨V,vp,W⟩ := variation_bound
  refine ⟨X,V,vp,?_⟩
  intro s z k H P hX pp hp hz od pr band top left maxN len ratio bound
  obtain ⟨wp,np,plat,prime,mass⟩ := sample_data pp hp
  have lower := M s z k H (4*H+1) P (wfun H) (vfun P) hX hz od pr band top left maxN len ratio
    (by omega) bound wp np plat prime
  rw [transpose s pr P (4*H+1) left (wfun H) (vfun P) (fun m no => by simp [vfun,no])] at lower
  let A := (Finset.range (2*P+1)).filter Even
  have tab : (∑ a∈A, ∑ m∈Finset.Icc P (2*P), if a ≤ m ∧ m-a < 4*H+1 then
      vfun P m*wfun H (m-a)*((if (m-a).Coprime (wheel s) then (1:ℝ) else 0)-
        (if (a+m).Coprime (wheel s) then 1 else 0)) else 0) =
      ∑ a∈A,row (wheel s) a H P := by
    exact sum_congr rfl (fun a ha => row_identity s a H P (mem_filter.mp ha).2 hp)
  rw [tab] at lower
  have large := Finset.exists_max_image A (fun a => row (wheel s) a H P)
    (show A.Nonempty from ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),(by decide : Even (0:ℕ))⟩⟩)
  obtain ⟨a,ha,biggest⟩ := large
  obtain ⟨ra,ea⟩ := mem_filter.mp ha
  refine ⟨a, Nat.lt_succ_iff.mp (mem_range.mp ra),ea,?_⟩
  have m := mul_le_mul (mul_le_mul_of_nonneg_left (W H hp) (Nat.cast_nonneg (k*(s.card+1)^(k-1)))) mass
    (sum_nonneg (fun m _ => np m)) (mul_nonneg (Nat.cast_nonneg _) vp.le)
  apply (sub_le_sub_left m _).trans (lower.trans ?_)
  have h := sum_le_sum (s := A) (fun i hi => (biggest i hi).trans (le_max_right 0 _))
  simp only [sum_const,nsmul_eq_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
  have ca := (Finset.card_le_card (Finset.filter_subset Even (range (2*P+1)))).trans (card_range _).le
  exact_mod_cast ca

end GoldbachSpectral.BandSieve
end LiLiuSource209

noncomputable section LiLiuSource210
namespace GoldbachSpectral.BandSieve
open Finset Filter
open scoped Topology

def layerCost (k : ℕ) : ℝ := (2:ℝ)^k*k.factorial

theorem choose_scale (s k : ℕ) (many : 2*k ≤ s) :
    (s:ℝ)^k ≤ layerCost k*s.choose k := by
  have le : (s:ℝ) ≤ 2*((s+1-k:ℕ):ℝ) := by exact_mod_cast (show s ≤ 2*(s+1-k) by omega)
  have pow := pow_le_pow_left₀ (by positivity) le k
  rw [mul_pow] at pow
  have b := Nat.pow_le_choose (α := ℝ) k s
  have fp : 0 < (k.factorial:ℝ) := by positivity
  have z := (div_le_iff₀ fp).mp b
  calc
    _ ≤ _ := pow
    _ ≤ (2:ℝ)^k*((s.choose k:ℝ)*k.factorial) := mul_le_mul_of_nonneg_left z (by positivity)
    _ = _ := by unfold layerCost; ring

theorem absorb (k s P H : ℕ) (D V B : ℝ) (kp : 0 < k) (sp : 0 < s) (hp : 0 < H)
    (dp : 1 ≤ D) (vp : 0 ≤ V) (height : (P:ℝ)=D*H) (many : 2*k ≤ s)
    (room : 16*((k:ℝ)*2^(k-1)*V)*layerCost k*D*Real.log (2*P) ≤ s)
    (signal : (s.choose k:ℝ)*(H/4:ℝ) - ((k*(s+1)^(k-1):ℕ):ℝ)*V*((P+1:ℝ)*Real.log (2*P)) ≤ (2*P+1:ℝ)*max 0 B) :
    (s:ℝ)^k ≤ (24*layerCost k*D)*B := by
  let J : ℝ := (k:ℝ)*2^(k-1)*V
  have sf : 1 ≤ (s:ℝ) := by exact_mod_cast sp
  have hf : 1 ≤ (H:ℝ) := by exact_mod_cast hp
  have hfpos : 0 < (H:ℝ) := by positivity
  have pp : 1 ≤ (P:ℝ) := height ▸ one_le_mul_of_one_le_of_one_le dp hf
  have lg := Real.log_nonneg (show 1 ≤ 2*(P:ℝ) by linarith)
  have cp : 0 < layerCost k := by unfold layerCost; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have low : ((k*(s+1)^(k-1):ℕ):ℝ)*V ≤ J*s^(k-1) := by
    push_cast
    have p := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)+1 by positivity) (show (s:ℝ)+1 ≤ 2*s by linarith) (k-1)
    rw [mul_pow] at p
    dsimp [J]
    calc
      _ ≤ (k:ℝ)*((2:ℝ)^(k-1)*s^(k-1))*V := by gcongr
      _ = _ := by ring
  have paid := mul_le_mul low (mul_le_mul_of_nonneg_right (show (P:ℝ)+1 ≤ 2*(D*H) by linarith) lg)
    (mul_nonneg (by positivity) lg) (mul_nonneg jp (by positivity))
  have fuse := mul_le_mul_of_nonneg_right room (show 0 ≤ (s:ℝ)^(k-1)*(H:ℝ) by positivity)
  have id : (s:ℝ)*s^(k-1)=(s:ℝ)^k := by rw [← pow_succ',Nat.sub_add_cancel kp]
  change 16*J*layerCost k*D*Real.log (2*P)*(s^(k-1)*H) ≤ _ at fuse
  rw [← mul_assoc (s:ℝ) _ _,id] at fuse
  have first := mul_le_mul_of_nonneg_right (choose_scale s k many) (show 0 ≤ (H:ℝ) by positivity)
  have mg := mul_le_mul_of_nonneg_left signal cp.le
  have pay := mul_le_mul_of_nonneg_left paid cp.le
  have net : (s:ℝ)^k*H ≤ 8*layerCost k*(2*P+1)*max 0 B := by
    nlinarith only [first,mg,pay,fuse]
  have positive : 0 < B := by
    by_contra! bad
    rw [max_eq_left bad,mul_zero] at net
    exact (not_le_of_gt (mul_pos (pow_pos (by positivity) _) hfpos)) net
  rw [max_eq_right positive.le] at net
  have denom : (2*P+1:ℝ) ≤ 3*(D*H) := by linarith
  have ub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left denom (by positivity : 0 ≤ 8*layerCost k)) positive.le
  apply (mul_le_mul_iff_left₀ hfpos).mp
  exact net.trans (ub.trans_eq (by ring))

end GoldbachSpectral.BandSieve
end LiLiuSource210

noncomputable section LiLiuSource211
namespace GoldbachSpectral.BandSieve
open Finset Filter
open scoped Topology

theorem log_polynomial (A : ℝ) (ap : 0 < A) (d : ℕ) :
    ∀ᶠ t : ℕ in atTop, Real.log (A*(t:ℝ)^d) ≤ t := by
  let e := 1/(2*((d:ℝ)+1))
  have ep : 0 < e := by dsimp [e]; positivity
  have asym := ((Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound ep)
  filter_upwards [asym, eventually_ge_atTop (1:ℕ),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*Real.log A))] with t small one big
  have tp : 0 < (t:ℝ) := by exact_mod_cast one
  have lg : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (by exact_mod_cast one)
  change ‖Real.log (t:ℝ)‖≤e*‖(t:ℝ)‖ at small
  rw [Real.norm_eq_abs,abs_of_nonneg lg,Real.norm_eq_abs,abs_of_pos tp] at small
  rw [Real.log_mul ap.ne' (pow_pos tp _).ne',Real.log_pow]
  have scaled := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg d)
  have de : (d:ℝ)*e ≤ 1/2 := by
    dsimp [e]; rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith
  have side := mul_le_mul_of_nonneg_right de tp.le
  linarith only [big,scaled,side,show (d:ℝ)*(e*t)=d*e*t by ring]

def amplification (k : ℕ) := 32*16^k
def sieveHeight (t k : ℕ) := t^(4*k)
def sieveBand (t : ℕ) := 8*t^4

theorem band_grows : ∀ᶠ t : ℕ in atTop, t^3 ≤ (bandPrimes (sieveBand t)).card := by
  obtain ⟨Z,pop⟩ := band_population
  filter_upwards [eventually_ge_atTop (max Z 2), log_polynomial 16 (by norm_num) 4] with t far small
  have t1 : 1 ≤ t := by omega
  have tp : 0 < (t:ℝ) := by exact_mod_cast t1
  have pow : t ≤ t^4 := Nat.le_self_pow (by decide) _
  let z := sieveBand t
  have p := pop z (by dsimp [z,sieveBand]; omega)
  have idn : 2*(z:ℝ)=16*(t:ℝ)^4 := by dsimp [z,sieveBand]; push_cast; ring
  rw [idn] at p
  have h := p.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  have rz : (z:ℝ)=8*(t:ℝ)^4 := by dsimp [z,sieveBand]; push_cast; ring
  rw [rz] at h
  have rr : (t:ℝ)^3*t ≤ ((bandPrimes z).card:ℝ)*t := by nlinarith only [h,pow_nonneg tp.le 4]
  exact_mod_cast (mul_le_mul_iff_left₀ tp).mp rr

theorem band_product (t k : ℕ) (T : Finset ℕ) (h : T∈(bandPrimes (sieveBand t)).powersetCard k) :
    32*(∏ p∈T,p) ≤ amplification k*sieveHeight t k := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  have b := Finset.prod_le_prod (s := T) (fun p hp => (mem_band.mp (sub hp)).2.2)
  rw [Finset.prod_const,card] at b
  apply (Nat.mul_le_mul_left 32 b).trans_eq
  dsimp [sieveBand,amplification,sieveHeight]
  rw [← Nat.mul_assoc 2 8 _,mul_pow,← pow_mul]
  ring

theorem growing_rows (k : ℕ) (od : Odd k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      let H := sieveHeight t k
      let P := amplification k*H
      ∃ a ≤ 2*P, Even a ∧ (t:ℝ)^(3*k) ≤ C*row (wheel (bandPrimes (sieveBand t))) a H P := by
  have kp : 0 < k := by obtain ⟨u,hu⟩ := od; omega
  let D := amplification k
  have dn : 32 ≤ D := by
    have p := (show 1 ≤ 16^k from Nat.one_le_pow k 16 (by decide))
    dsimp [D,amplification]; omega
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨X,V,vp,rows⟩ := row_signal (1/(D:ℝ)) (by positivity)
  let A := 16*((k:ℝ)*2^(k-1)*V)*layerCost k*D
  have cost : 0 < layerCost k := by unfold layerCost; positivity
  have ap : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨24*layerCost k*D,by positivity,?_⟩
  filter_upwards [band_grows, eventually_ge_atTop (max (4*D+1) (2*k)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max X A),
    log_polynomial (2*(D:ℝ)) (by positivity) (4*k)] with t pop far big logB
  let H := sieveHeight t k
  let P := D*H
  let z := sieveBand t
  let s := bandPrimes z
  have tp : 0 < t := by omega
  have hp : 0 < H := pow_pos tp _
  have tH : t ≤ H := Nat.le_self_pow (by omega : 4*k≠0) _
  have ht3 : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have ht4 : t ≤ t^4 := Nat.le_self_pow (by decide) _
  have sp : 0 < s.card := tp.trans_le (ht3.trans pop)
  have hP : H ≤ P := Nat.le_mul_of_pos_left H (by omega)
  have height : (P:ℝ)=(D:ℝ)*H := by dsimp [P]; push_cast; rfl
  have wide : 32*H ≤ P := Nat.mul_le_mul_right H dn
  have zpow : z^k=8^k*H := by dsimp [z,sieveBand,H,sieveHeight]; rw [mul_pow,← pow_mul]
  have big8 : 8 ≤ 8^k := Nat.le_self_pow kp.ne' _
  have slab : 4*H+1 ≤ z^k := by rw [zpow]; have := Nat.mul_le_mul_right H big8; omega
  have top : 4*P < z^(k+1) := by
    have comp : 4*D < z := by dsimp [z,sieveBand]; omega
    have l := Nat.mul_lt_mul_of_pos_right comp hp
    have b : H ≤ z^k := by omega
    rw [pow_succ]
    dsimp [P]
    calc
      _ = (4*D)*H := by ring
      _ < z*H := l
      _ ≤ z^k*z := (Nat.mul_le_mul_left z b).trans_eq (Nat.mul_comm ..)
  have hs : X ≤ (P:ℝ) := (le_max_left X A).trans (big.trans (by exact_mod_cast tH.trans hP))
  have hratio : 1/(D:ℝ)*P ≤ H := by rw [height]; exact le_of_eq (by field_simp)
  have p4 : 4 ≤ P := by omega
  obtain ⟨a,ar,ev,sig⟩ := rows s z k H P hs p4 hp (by dsimp [z,sieveBand]; omega) od
    (fun p h => (mem_band.mp h).1) (fun p h => (mem_band.mp h).2.1) slab (by omega) top wide hratio
    (fun b hb => band_product t k b hb)
  have idp : 2*(P:ℝ)=(2*(D:ℝ))*t^(4*k) := by rw [height]; dsimp [H,sieveHeight]; push_cast; ring
  rw [← idp] at logB
  have rt : 1 ≤ (t:ℝ) := by exact_mod_cast tp
  have at' : A ≤ (t:ℝ) := (le_max_right X A).trans big
  have room : A*Real.log (2*P) ≤ s.card := by
    have h₁ := mul_le_mul_of_nonneg_left logB ap
    have h₂ := mul_le_mul_of_nonneg_right at' (zero_le_one.trans rt)
    have h₃ : (t:ℝ)^3 ≤ s.card := by exact_mod_cast pop
    apply h₁.trans (h₂.trans ?_)
    exact (by nlinarith [mul_nonneg (by positivity : 0 ≤ (t:ℝ)^2) (sub_nonneg.mpr rt)] : (t:ℝ)*t ≤ t^3).trans h₃
  have res := absorb k s.card P H D V (row (wheel s) a H P) kp sp hp (by exact_mod_cast (show 1 ≤ D by omega))
    vp.le height (((le_max_right _ _).trans far).trans (ht3.trans pop)) room sig
  refine ⟨a,ar,ev,?_⟩
  apply le_trans _ res
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast pop) k

end GoldbachSpectral.BandSieve
end LiLiuSource211

noncomputable section LiLiuSource212
open ConditionalGoldbach GoldbachSpectral GoldbachSpectral.BandSieve Finset
namespace GoldbachSpectral435

def bandObservable (P H a N : ℕ) : ℝ :=
  ∑ m∈Icc P (2*P), if m.Coprime N then
    mangoldt m*shape a H P m*(mangoldt (N-m)-mangoldt (N+m)) else 0

def rowMean (q M P H a : ℕ) : ℝ :=
  ∑ n∈range M, if (n:ZMod q)=(a:ZMod q) then broad (n/(M:ℝ))*bandObservable P H a n else 0

theorem transpose_mean (q M P H a : ℕ) :
    rowMean q M P H a = ∑ m∈Icc P (2*P),mangoldt m*shape a H P m*
      (shiftedMass q M m a false-shiftedMass q M m a true) := by
  unfold rowMean shiftedMass bandObservable
  simp only [Bool.false_eq_true,ite_false,ite_true,← sum_sub_distrib,mul_sum]
  rw [Finset.sum_comm (s := Icc P (2*P))]
  apply sum_congr rfl
  intro n _
  by_cases yes : (n:ZMod q)=(a:ZMod q)
  · rw [ite_eq_left yes]
    apply sum_congr rfl
    intro m _
    simp only [yes,true_and]
    split_ifs <;> ring
  · simp [yes]

private theorem abs_unit (q : ℕ) (z : ℤ) : IsUnit (z:ZMod q) ↔ z.natAbs.Coprime q := by
  cases z with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n q
  | negSucc n =>
    simpa only [Int.cast_negSucc, IsUnit.neg_iff,Int.natAbs_negSucc,Nat.cast_succ] using
      (show IsUnit (((n+1:ℕ):ZMod q)) ↔ (n+1).Coprime q from ZMod.isUnit_iff_coprime _ _)

private theorem weight_mass {P H a : ℕ} (hp : 0 < P) :
    (∑ m∈Icc P (2*P),mangoldt m*shape a H P m) ≤ (P+1:ℝ)*Real.log (2*P) := by
  have h (m : ℕ) (hm : m∈Icc P (2*P)) : mangoldt m*shape a H P m ≤ Real.log (2*(P:ℝ)) := by
    have pos := hp.trans_le (mem_Icc.mp hm).1
    have le := (mem_Icc.mp hm).2
    have sh : shape a H P m ≤ 1 := (mul_le_of_le_one_right inner.nonneg outer.le_one).trans inner.le_one
    exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg sh).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)))
  have total := sum_le_sum h
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,show 2*P+1-P=P+1 by omega,Nat.cast_add,Nat.cast_one] using total

def meanError (C D : ℝ) (q M P : ℕ) : ℝ :=
  Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2)+2*Real.sqrt M*Real.log M+D*(2*P)*Real.log (2*M)

theorem mean_lower :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q → GRH q →
      ∀ M H P a : ℕ, 0 < M → 4*q ≤ M → 0 < P → 8*P ≤ M →
        (principalMass q M broad/q.totient)*row q a H P-2*meanError C D q M P*((P+1:ℝ)*Real.log (2*P))
          ≤ rowMean q M P H a := by
  obtain ⟨C,D,cp,dp,est⟩ := shifted_estimate
  refine ⟨C,D,cp,dp,?_⟩
  intro q inst hq g M H P a mp qs pp ps
  let U := principalMass q M broad/q.totient
  let E := meanError C D q M P
  have lM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have l2 : 0 ≤ Real.log (2*(M:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))
  have ep : 0 ≤ E := by dsimp [E,meanError]; positivity
  have error (m : ℕ) (hm : m∈Icc P (2*P)) (plus : Bool) :
      |shiftedMass q M m a plus-(if IsUnit (if plus then (a:ZMod q)+m else (a:ZMod q)-m) then U else 0)|≤E := by
    obtain ⟨ml,mu⟩ := mem_Icc.mp hm
    apply (est q hq g M m mp qs (by omega) (by omega) a plus).trans
    dsimp [E,meanError]
    gcongr
    exact_mod_cast mu
  let v := fun m : ℕ => mangoldt m*shape a H P m
  let ca := fun m : ℕ => if (Int.natAbs ((a:ℤ)-m)).Coprime q then (1:ℝ) else 0
  let cb := fun m : ℕ => if (a+m).Coprime q then (1:ℝ) else 0
  have each (m : ℕ) (hm : m∈Icc P (2*P)) :
      U*(v m*(ca m-cb m))-2*E*v m ≤ v m*(shiftedMass q M m a false-shiftedMass q M m a true) := by
    have left := (abs_le.mp (error m hm false)).1
    have right := (abs_le.mp (error m hm true)).2
    have i1 : IsUnit ((a:ZMod q)-m) ↔ (Int.natAbs ((a:ℤ)-m)).Coprime q := by
      simpa using abs_unit q ((a:ℤ)-m)
    have i2 : IsUnit ((a:ZMod q)+m) ↔ (a+m).Coprime q := by simpa using ZMod.isUnit_iff_coprime (a+m) q
    have z : U*(ca m-cb m)-2*E ≤ shiftedMass q M m a false-shiftedMass q M m a true := by
      simp only [Bool.false_eq_true,ite_false,ite_true,i1,i2] at left right
      dsimp [ca,cb]
      split_ifs at * <;> linarith
    have nonneg : 0 ≤ v m := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg inner.nonneg outer.nonneg)
    exact le_trans (by ring_nf; rfl) (mul_le_mul_of_nonneg_left z nonneg)
  have all := sum_le_sum each
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at all
  rw [transpose_mean]
  apply le_trans _ all
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (weight_mass pp) (by positivity)

end GoldbachSpectral435
end LiLiuSource212

noncomputable section LiLiuSource213
open ConditionalGoldbach GoldbachSpectral GoldbachSpectral.BandSieve Finset
namespace GoldbachSpectral435

theorem center_count {M q a : ℕ} (qp : 0 < q) (small : q ≤ M) :
    (((range M).filter (fun n : ℕ => (n:ZMod q)=(a:ZMod q))).card:ℝ) ≤ 2*(M:ℝ)/q := by
  let S := (range M).filter (fun n : ℕ => (n:ZMod q)=(a:ZMod q))
  have ct := card_le_card_of_injOn (s := S) (t := range (M/q+1)) (fun n => n/q)
    (fun n hn => mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le)))
    (fun n hn m hm eqn => by
      have modn := (ZMod.natCast_eq_natCast_iff n a q).mp (mem_filter.mp hn).2
      have modm := (ZMod.natCast_eq_natCast_iff m a q).mp (mem_filter.mp hm).2
      have r : n % q=m % q := modn.trans modm.symm
      have idn := Nat.mod_add_div n q
      have idm := Nat.mod_add_div m q
      change n/q=m/q at eqn
      rw [r,eqn] at idn
      omega)
  rw [card_range] at ct
  have h := Nat.mul_le_mul_right q ct
  rw [Nat.add_mul,one_mul] at h
  have d := Nat.div_mul_le_self M q
  apply (le_div_iff₀ (by exact_mod_cast qp)).mpr
  exact_mod_cast (show S.card*q ≤ 2*M by omega)

theorem band_to_test {P H a N : ℕ} (pp : 0 < P) (cut : 2*P < N) (D : ℝ) :
    oppositeSum N (fun x => shape a H P x/D) = bandObservable P H a N/D := by
  classical
  have include' : Icc P (2*P) ⊆ range N := fun m hm => mem_range.mpr ((mem_Icc.mp hm).2.trans_lt cut)
  have zero (m : ℕ) (outside : m∉Icc P (2*P)) : shape a H P m=0 := by
    have op : outer ((m:ℝ)/P)=0 := by
      by_contra nz
      change (m:ℝ)/P ∈ Function.support outer at nz
      rw [outer.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at nz
      change -(1/2:ℝ) < (m:ℝ)/P-3/2 ∧ (m:ℝ)/P-3/2 < 1/2 at nz
      have pr : 0 < (P:ℝ) := by exact_mod_cast pp
      have l := (lt_div_iff₀ pr).mp (by linarith [nz.1] : 1 < (m:ℝ)/P)
      have u := (div_lt_iff₀ pr).mp (by linarith [nz.2] : (m:ℝ)/P < 2)
      exact outside (mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (P:ℝ) ≤ m),by exact_mod_cast u.le⟩)
    simp [shape,op]
  unfold oppositeSum bandObservable
  rw [← Finset.sum_subset include' (fun m _ no => by simp [zero m no]),Finset.sum_div]
  apply sum_congr rfl
  intro m _
  split_ifs <;> ring

theorem modulus_witness (M q P H a : ℕ) (qp : 0 < q) (small : q ≤ M) (eq : Even q) (ea : Even a)
    (B : ℝ) (bp : 0 < B) (signal : (2*(M:ℝ)/q)*B < rowMean q M P H a) :
    ∃ N < M, Even N ∧ M < 4*N ∧ B < bandObservable P H a N := by
  classical
  let S := (range M).filter (fun n : ℕ => (n:ZMod q)=(a:ZMod q))
  have mr : 0 < (M:ℝ) := by exact_mod_cast qp.trans_le small
  have total : rowMean q M P H a=∑ n∈S,broad (n/(M:ℝ))*bandObservable P H a n := by
    simp only [S,rowMean,sum_filter]
  by_contra! none
  have point (n : ℕ) (hn : n∈S) : broad (n/(M:ℝ))*bandObservable P H a n ≤ B := by
    by_cases nz : broad (n/(M:ℝ))=0
    · simp [nz,bp.le]
    · have ar := (mem_filter.mp hn).2
      have modN := (ZMod.natCast_eq_natCast_iff n a q).mp ar
      have par := modN.of_dvd (even_iff_two_dvd.mp eq)
      have eqn : Even n := (Nat.even_iff).mpr (Eq.trans (show n % 2=a % 2 from par) (Nat.even_iff.mp ea))
      have supp := (broad_support nz).1
      have h := (lt_div_iff₀ mr).mp supp
      have large : M < 4*n := by exact_mod_cast (by linarith : (M:ℝ) < 4*n)
      have v := none n (mem_range.mp (mem_filter.mp hn).1) eqn large
      exact (mul_le_mul_of_nonneg_left v broad.nonneg).trans (mul_le_of_le_one_left bp.le broad.le_one)
  have ub := Finset.sum_le_sum point
  rw [← total,sum_const,nsmul_eq_mul] at ub
  exact (not_le_of_gt signal) (ub.trans (mul_le_mul_of_nonneg_right (center_count qp small) bp.le))

end GoldbachSpectral435
end LiLiuSource213

noncomputable section LiLiuSource214
namespace GoldbachSpectral.BandSieve
open Finset Filter
open scoped Topology

def windowRoot (t : ℕ) := 2^(t^9)
def window (t : ℕ) := (windowRoot t)^64

theorem large_root (t : ℕ) : t ≤ windowRoot t := by
  exact (Nat.le_self_pow (by decide : 9≠0) t).trans Nat.lt_two_pow_self.le

theorem polynomial_le_root (D k : ℕ) : ∀ᶠ t : ℕ in atTop, D*t^k ≤ windowRoot t := by
  filter_upwards [eventually_ge_atTop (max (D+k) 2)] with t ht
  have high : D+t*k ≤ t^9 := by
    have a : D ≤ D*t := Nat.le_mul_of_pos_right D (by omega)
    have b := Nat.mul_le_mul_right t (show D+k ≤ t by omega)
    have c := Nat.pow_le_pow_right (n := t) (by omega : 0 < t) (by decide : 2 ≤ 9)
    nlinarith only [a,b,c]
  calc
    _ ≤ 2^D*(2^t)^k := Nat.mul_le_mul (show D < 2^D from Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _)
    _ = 2^(D+t*k) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) high

theorem wheel_small : ∀ᶠ t : ℕ in atTop, wheel (bandPrimes (sieveBand t)) ≤ windowRoot t := by
  filter_upwards [eventually_ge_atTop 274] with t ht
  let z := sieveBand t
  let s := bandPrimes z
  let B := 2*z
  have card : s.card ≤ B+1 := by
    have sub : s ⊆ range (B+1) := fun p hp => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_band.mp hp).2.2)
    exact (card_le_card sub).trans (card_range _).le
  have bound := Finset.prod_le_prod (s := s) (fun p hp => (mem_band.mp hp).2.2.trans (show B < 2^B from Nat.lt_two_pow_self).le)
  rw [prod_const,← pow_mul] at bound
  have bp : B=16*t^4 := by dsimp [B,z,sieveBand]; ring
  have s1 : 1 ≤ t^4 := Nat.one_le_pow _ _ (by omega)
  have s2 : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  have four : t^4 ≤ t^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have exp : B*s.card+1 ≤ t^9 := by
    have v := Nat.mul_le_mul_left B card
    rw [bp] at v ⊢
    have hi := Nat.mul_le_mul_right (t^8) ht
    nlinarith only [v,hi,s2,four]
  change 2*(∏ p∈s,p) ≤ 2^(t^9)
  exact (Nat.mul_le_mul_left 2 bound).trans ((by rw [pow_succ'] : 2*2^(B*s.card)=2^(B*s.card+1)).le.trans (Nat.pow_le_pow_right (by decide) exp))

theorem wheel_four {t : ℕ} (ht : 1 ≤ t) (many : t^3 ≤ (bandPrimes (sieveBand t)).card) :
    4 ≤ wheel (bandPrimes (sieveBand t)) := by
  let s := bandPrimes (sieveBand t)
  have p0 : 0 < s.card := (pow_pos ht 3).trans_le many
  obtain ⟨p,mem⟩ := card_pos.mp p0
  have pr := (mem_band.mp mem).1
  have full := Finset.prod_pos (s := s) (f := id) (fun u hu => (mem_band.mp hu).1.pos)
  have val := Nat.le_of_dvd full (Finset.dvd_prod_of_mem id mem)
  simp only [id_eq] at val
  have p2 := pr.two_le
  dsimp only [wheel]
  change 4 ≤ 2*∏ u∈s,u
  omega

theorem window_log (t : ℕ) : Real.log (window t:ℝ) ≤ 64*(t:ℝ)^9 := by
  simp only [window,windowRoot,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have two : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_left two (show 0 ≤ 64*(t:ℝ)^9 by positivity)]

end GoldbachSpectral.BandSieve
end LiLiuSource214

noncomputable section LiLiuSource215
open ConditionalGoldbach GoldbachSpectral GoldbachSpectral.BandSieve Finset Filter
open scoped Topology
namespace GoldbachSpectral435

theorem error_absorbed {r M q P : ℕ} (C D : ℝ) (cp : 0 < C) (dp : 0 < D)
    (hr : 640 ≤ r) (size : M=r^64) (qp : 0 < q) (qcap : q ≤ r) (pp : 0 < P) (pcap : P ≤ r)
    (cc : C ≤ r) (dc : D ≤ r) (logs : Real.log (2*M) ≤ r) :
    2*meanError C D q M P*((P+1:ℝ)*Real.log (2*P)) ≤ (M:ℝ)/(32*q) := by
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have pr : 0 < (P:ℝ) := by exact_mod_cast pp
  have qr : 0 < (q:ℝ) := by exact_mod_cast qp
  have rc : (q:ℝ) ≤ r := by exact_mod_cast qcap
  have pc : (P:ℝ) ≤ r := by exact_mod_cast pcap
  have sz : (M:ℝ)=(r:ℝ)^64 := by exact_mod_cast size
  have mono (i j : ℕ) (le : i ≤ j) : (r:ℝ)^i ≤ (r:ℝ)^j := pow_le_pow_right₀ hp le
  have Mbig : r ≤ M := size ▸ Nat.le_self_pow (by decide) _
  have mp : 0 < (M:ℝ) := by exact_mod_cast pp.trans_le (pcap.trans Mbig)
  have root : Real.sqrt (M:ℝ)=(r:ℝ)^32 := by
    rw [Real.sqrt_eq_rpow,sz,← Real.rpow_natCast_mul (by positivity)]; norm_num
  have fourth : (M:ℝ)^(1/4:ℝ)=(r:ℝ)^16 := by
    rw [sz,← Real.rpow_natCast_mul (by positivity)]; norm_num
  have lb := Real.log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast (pp.trans_le (pcap.trans Mbig)))
  have lm := (Real.log_le_log mp (by linarith : (M:ℝ) ≤ 2*M)).trans logs
  have lp : Real.log (2*(P:ℝ)) ≤ r := (Real.log_le_log (mul_pos (by norm_num : (0:ℝ) < 2) pr)
    (by exact_mod_cast (show 2*P ≤ 2*M by omega) : 2*(P:ℝ) ≤ 2*M)).trans logs
  have l2 := Real.log_nonneg (show 1 ≤ 2*(P:ℝ) by exact_mod_cast (show 1 ≤ 2*P by omega))
  have lM2 : 0 ≤ Real.log (2*(M:ℝ)) := lb.trans (Real.log_le_log mp (by linarith))
  have e : meanError C D q M P ≤ 5*(r:ℝ)^51 := by
    unfold meanError
    rw [root,fourth]
    calc
      _ ≤ (r:ℝ)^32*(r*r^16*r^2)+2*r^32*r+r*(2*r)*r := by gcongr
      _ = (r:ℝ)^51+2*r^33+2*r^3 := by ring
      _ ≤ _ := by linarith only [mono 33 51 (by decide),mono 3 51 (by decide)]
  have el : 0 ≤ meanError C D q M P := by
    have l := Real.log_nonneg (show 1 ≤ 2*(M:ℝ) by linarith [show (1:ℝ) ≤ M by exact_mod_cast (pp.trans_le (pcap.trans Mbig))])
    unfold meanError; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sz]
  calc
    _ ≤ 2*(5*(r:ℝ)^51)*((2*r)*r)*(32*r) := by gcongr; linarith
    _ = 640*(r:ℝ)^54 := by ring
    _ ≤ (r:ℝ)*(r:ℝ)^54 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    _ = (r:ℝ)^55 := by ring
    _ ≤ _ := mono 55 64 (by decide)

theorem large_shift (global : ∀ n, GRH n) (k : ℕ) (odd : Odd k) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℕ in atTop,
      let H := sieveHeight t k
      let P := amplification k*H
      ∃ N < window t, Even N ∧ window t < 4*N ∧ ∃ b : ℝ → ℝ,
        ShiftTest N (3*H) P b ∧ (t:ℝ)^(3*k) ≤ L*oppositeSum N b := by
  obtain ⟨C,D,cp,dp,avg⟩ := mean_lower
  obtain ⟨V,vp,tests⟩ := row_tests
  obtain ⟨A,ap,rows⟩ := growing_rows k odd
  obtain ⟨K,principal⟩ := principal_lower
  have kp : 0 < k := by obtain ⟨j,hj⟩ := odd; omega
  have root_inf : Tendsto windowRoot atTop atTop := tendsto_atTop.mpr (fun j =>
    (eventually_ge_atTop j).mono (fun t ht => ht.trans (large_root t)))
  have log_bound := root_inf.eventually (log_polynomial 2 (by norm_num) 64)
  refine ⟨A*128*V,by positivity,?_⟩
  filter_upwards [rows,band_grows,wheel_small,polynomial_le_root (amplification k) (4*k),log_bound,
    eventually_ge_atTop (max 640 K),(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max (max C D) A)]
    with t row' many small Psmall logs far constants
  let r := windowRoot t
  let M := window t
  let H := sieveHeight t k
  let P := amplification k*H
  let q := wheel (bandPrimes (sieveBand t))
  have tr := large_root t
  have high : 640 ≤ r := (le_max_left _ _).trans (far.trans tr)
  have tp : 0 < t := by omega
  have rp : 0 < r := by omega
  have pp : 0 < P := Nat.mul_pos (by dsimp [amplification]; positivity) (pow_pos tp _)
  have smallq : q ≤ r := small
  have smallp : P ≤ r := Psmall
  have rm : r^2 ≤ M := Nat.pow_le_pow_right rp (by decide : 2 ≤ 64)
  have cap : 81*r ≤ M := by
    have b := Nat.mul_le_mul_right r (by omega : 81 ≤ r)
    exact b.trans (by simpa only [pow_two] using rm)
  have mp : 0 < M := by omega
  have mq : q ≤ M := by omega
  have cut : 8*P ≤ M := by omega
  have qp := wheel_four (by omega : 1 ≤ t) many
  change 4 ≤ q at qp
  let : NeZero q := ⟨by omega⟩
  have Tle : (t:ℝ) ≤ r := by exact_mod_cast tr
  have err := error_absorbed C D cp dp high (rfl : M=r^64) (by omega : 0 < q) smallq pp smallp
    (((le_max_left C D).trans (le_max_left _ _)).trans (constants.trans Tle))
    (((le_max_right C D).trans (le_max_left _ _)).trans (constants.trans Tle)) (by simpa [M,window,r] using logs)
  obtain ⟨a,_,ae,large⟩ := row'
  let B := row q a H P
  change (t:ℝ)^(3*k) ≤ A*B at large
  have tt : t ≤ t^(3*k) := Nat.le_self_pow (by omega) _
  have big : 1 ≤ B := by
    have one : A ≤ (t:ℝ) := (le_max_right _ _).trans constants
    have lim : (t:ℝ) ≤ (t:ℝ)^(3*k) := by exact_mod_cast tt
    apply (mul_le_mul_iff_right₀ ap).mp
    simpa only [mul_one] using one.trans (lim.trans large)
  have pr := principal M (by omega) q (by omega) (by omega)
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have mpos : 0 < (M:ℝ) := by exact_mod_cast mp
  have U : (M:ℝ)/(16*q) ≤ principalMass q M broad/q.totient := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right pr qpos.le).trans
      (div_le_div_of_nonneg_left (by linarith : 0 ≤ principalMass q M broad)
        (by exact_mod_cast NeZero.pos q.totient) (by exact_mod_cast Nat.totient_le q))
  have sig := avg q qp (global q) M H P a mp (by omega) pp cut
  have bu := mul_le_mul_of_nonneg_right U (zero_le_one.trans big)
  have pn : 0 < (M:ℝ)/q := div_pos mpos qpos
  have micro : (2*(M:ℝ)/q)*(B/128) < rowMean q M P H a := by
    apply lt_of_lt_of_le _ sig
    have e := sub_le_sub bu err
    apply lt_of_lt_of_le _ e
    have g := mul_le_mul_of_nonneg_left big pn.le
    calc
      _ = ((M:ℝ)/q)*B/64 := by ring
      _ < ((M:ℝ)/q)*B/16-((M:ℝ)/q)/32 := by nlinarith only [g,pn]
      _ = _ := by ring
  have eq : Even q := ⟨∏ p∈bandPrimes (sieveBand t),p,by dsimp [q,wheel]; ring⟩
  obtain ⟨N,nM,ne,low,bias⟩ := modulus_witness M q P H a (by omega) mq eq ae (B/128) (by positivity) micro
  let b := fun x : ℝ => shape a H P x/V
  have len : 3*H ≤ P := by
    have v : 1 ≤ 16^k := Nat.one_le_pow k 16 (by decide)
    have l : 3 ≤ amplification k := by dsimp [amplification]; omega
    exact (Nat.mul_le_mul_right H l)
  have ht := tests N a H P (by exact_mod_cast (show 1 ≤ H from pow_pos tp _))
    (by exact_mod_cast len) ((lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show P*20 < N by omega)))
  refine ⟨N,nM,ne,low,b,ht,?_⟩
  rw [show oppositeSum N b=bandObservable P H a N/V from band_to_test pp (by omega) V]
  apply large.trans
  have rat := (div_lt_iff₀ (by norm_num : (0:ℝ) < 128)).mp bias
  have factor := mul_le_mul_of_nonneg_left rat.le ap.le
  exact factor.trans_eq (by field_simp)

end GoldbachSpectral435
end LiLiuSource215

noncomputable section LiLiuSource216
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

def zeroFreeWidth (N : ℕ) (h : ℕ → ℝ) : ℝ :=
  h N ^ 2 * Real.log N ^ 3 / (N * singularSeries N)

def IsAdmissible (h : ℕ → ℝ) : Prop :=
  (∀ N, Even N → 4 ≤ N → 0 < h N) ∧ EvenTendstoInfinity h ∧
  EvenEventually (fun N => zeroFreeWidth N h ≤ 1 / 4)

def SpectralR (N : ℕ) [NeZero N] (a : ℝ) (ha : a < beta) : Prop :=
  ∀ q : Quaternion ℝ, spectralQuaternion N (residualOperator ha N) q = 0 → q.re = 1 / 2

def SpectralZeroFree (N : ℕ) [NeZero N] (a : ℝ) (ha : a < beta) (η : ℝ) : Prop :=
  ∀ q : Quaternion ℝ, 1 - η < q.re → spectralQuaternion N (residualOperator ha N) q ≠ 0

def HypothesisS (h : ℕ → ℝ) : Prop := IsAdmissible h ∧ EvenEventually (fun N => GRH N →
  ∀ (_hN : NeZero N) (ha : alpha N < beta),
    @SpectralZeroFree N _hN (alpha N) ha (zeroFreeWidth N h))

end ConditionalGoldbach
end
end LiLiuSource216

noncomputable section LiLiuSource217
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical
local instance fuConductorSpectralAlgebra {N : ℕ} [NeZero N] (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

theorem spectralScale_sq (N : ℕ) (hN : 0 < (N : ℝ))
    (hS : 0 ≤ singularSeries N) (hlog : 0 ≤ Real.log N) :
    spectralScale N ^ 2 = (singularSeries N / N) * Real.log N ^ 3 := by
  unfold spectralScale
  rw [mul_pow, Real.sq_sqrt (div_nonneg hS hN.le)]
  congr 1
  rw [Real.rpow_eq_pow, ← Real.rpow_mul_natCast hlog (3 / 2) 2]
  norm_num

theorem spectralScale_pos (N : ℕ) (hN : 0 < (N : ℝ))
    (hS : 0 < singularSeries N) (hlog : 0 < Real.log N) :
    0 < spectralScale N := by
  unfold spectralScale
  exact mul_pos (Real.sqrt_pos.2 (div_pos hS hN)) (Real.rpow_pos_of_pos hlog _)

section SpectralNormalization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end SpectralNormalization
end ConditionalGoldbach
end
end LiLiuSource217

noncomputable section LiLiuSource218
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem spectralComplex_term_summable (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (q : ℂ) :
    Summable (fun j => (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q)) := by
  have hs : Summable (fun j => (eigenvalues T j ^ 2 : ℂ)) := by
    exact_mod_cast (Complex.summable_ofReal.mpr (eigenvalues_square_summable T hT))
  have hc := ((hs.mul_left (4 / (spectralScale N : ℂ) ^ 2)).mul_right q).mul_right (1 - q)
  convert hc using 1
  funext j
  push_cast
  ring

theorem spectralComplex_multipliable (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (q : ℂ) :
    Multipliable (fun j => 1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q)) := by
  simpa only [sub_eq_add_neg] using
    Complex.multipliable_one_add_of_summable (spectralComplex_term_summable N T hT q).neg

theorem spectralComplex_eq_zero_iff_factor (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (q : ℂ) :
    spectralComplex N T q = 0 ↔
      ∃ j, 1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q) = 0 := by
  constructor
  · intro hz
    by_contra hn
    push Not at hn
    have hne := tprod_one_add_ne_zero_of_summable
      (f := fun j => -((4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q)))
      (by simpa only [sub_eq_add_neg] using hn)
      ((spectralComplex_term_summable N T hT q).neg.norm)
    apply hne
    simpa only [spectralComplex, sub_eq_add_neg] using hz
  · intro hz
    exact (hasProd_zero_of_exists_eq_zero hz).tprod_eq

theorem spectralFactor_map (f : ℂ →ₐ[ℝ] Quaternion ℝ) (a : ℝ) (q : ℂ) :
    1 - a • (f q * (1 - f q)) = f (1 - (a : ℂ) * q * (1 - q)) := by
  have hf : f (a : ℂ) = (a : Quaternion ℝ) := f.commutes a
  simp only [map_sub, map_mul, map_one, hf, Algebra.smul_def]
  rw [mul_assoc]
  rfl
theorem spectralPartialQuaternion_map (N : ℕ) (T : H →L[ℂ] H)
    (f : ℂ →ₐ[ℝ] Quaternion ℝ) (q : ℂ) (k : ℕ) :
    spectralPartialQuaternion N T (f q) k =
      f (∏ j ∈ Finset.range k,
        (1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) * q * (1 - q))) := by
  induction k with
  | zero => simp [spectralPartialQuaternion]
  | succ k ih =>
    have hrec (q : Quaternion ℝ) :
      spectralPartialQuaternion N T q (k + 1) = spectralPartialQuaternion N T q k *
        (1 - (4 * eigenvalues T k ^ 2 / spectralScale N ^ 2 : ℝ) • (q * (1 - q))) := by
      simp [spectralPartialQuaternion, List.range_succ, List.foldl_append]
    rw [hrec, ih, Finset.prod_range_succ, map_mul]
    congr 1
    exact spectralFactor_map f _ q
theorem quaternion_exists_complex_slice (q : Quaternion ℝ) : ∃ f : ℂ →ₐ[ℝ] Quaternion ℝ, ∃ z : ℂ, f z = q := by
  by_cases him : q.im = 0
  · refine ⟨Quaternion.ofComplex, (q.re : ℂ), ?_⟩
    have h := Quaternion.re_add_im q
    simpa only [Quaternion.coe_ofComplex, Quaternion.coeComplex_coe, him, add_zero] using h
  · let J : Quaternion ℝ := ‖q.im‖⁻¹ • q.im
    have hJim : J.im = J := by
      dsimp [J]
      rw [Quaternion.im_smul]
      rfl
    have hJnorm : ‖J‖ = 1 := by
      dsimp [J]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr him)
    have hJsq : J * J = -1 := by
      calc
        J * J = J.im ^ 2 := by rw [hJim, pow_two]
        _ = -((Quaternion.normSq J.im : ℝ) : Quaternion ℝ) := Quaternion.im_sq J
        _ = -1 := by rw [hJim, Quaternion.normSq_eq_norm_mul_self, hJnorm]; norm_num
    refine ⟨Complex.liftAux J hJsq, ⟨q.re, ‖q.im‖⟩, ?_⟩
    change (q.re : Quaternion ℝ) + ‖q.im‖ • (‖q.im‖⁻¹ • q.im) = q
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr him), one_smul]
    exact Quaternion.re_add_im q
theorem spectralPartialQuaternion_tendsto_map (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (f : ℂ →ₐ[ℝ] Quaternion ℝ) (q : ℂ) :
    Tendsto (spectralPartialQuaternion N T (f q)) atTop (𝓝 (f (spectralComplex N T q))) := by
  have hc : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have ht := hc.continuousAt.tendsto.comp
    (spectralComplex_multipliable N T hT q).hasProd.tendsto_prod_nat
  convert ht using 1
  · funext k
    exact spectralPartialQuaternion_map N T f q k
  · rfl

theorem spectralQuaternion_apply_algHom (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (f : ℂ →ₐ[ℝ] Quaternion ℝ) (q : ℂ) :
    spectralQuaternion N T (f q) = f (spectralComplex N T q) := by
  have hconv := spectralPartialQuaternion_tendsto_map N T hT f q
  have hex : ∃ y, Tendsto (spectralPartialQuaternion N T (f q)) atTop (𝓝 y) := ⟨_, hconv⟩
  unfold spectralQuaternion
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hconv

theorem spectralPartialQuaternion_tendsto (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (q : Quaternion ℝ) :
    Tendsto (spectralPartialQuaternion N T q) atTop (𝓝 (spectralQuaternion N T q)) := by
  obtain ⟨f, z, rfl⟩ := quaternion_exists_complex_slice q
  rw [spectralQuaternion_apply_algHom N T hT f z]
  exact spectralPartialQuaternion_tendsto_map N T hT f z

theorem complex_quadratic_factor_zero_iff (δ μ : ℝ) (hδ : δ ≠ 0) (q : ℂ) :
    1 - (4 * μ ^ 2 / δ ^ 2 : ℝ) * q * (1 - q) = 0 ↔
      μ ≠ 0 ∧ q * (1 - q) = (δ ^ 2 / (4 * μ ^ 2) : ℝ) := by
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  constructor
  · intro hz
    have hμ : μ ≠ 0 := by
      intro hzero
      simp [hzero] at hz
    refine ⟨hμ, ?_⟩
    have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
    push_cast at hz ⊢
    field_simp at hz ⊢
    linear_combination -hz
  · rintro ⟨hμ, heq⟩
    have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
    push_cast at heq ⊢
    field_simp at heq ⊢
    linear_combination -heq

theorem spectralComplex_eq_zero_iff (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (hδ : spectralScale N ≠ 0) (q : ℂ) :
    spectralComplex N T q = 0 ↔ ∃ j, eigenvalues T j ≠ 0 ∧
      q * (1 - q) = (spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2) : ℝ) := by
  rw [spectralComplex_eq_zero_iff_factor N T hT q]
  apply exists_congr
  intro j
  exact complex_quadratic_factor_zero_iff _ _ hδ q

theorem spectralQuaternion_eq_zero_iff (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (hδ : spectralScale N ≠ 0) (q : Quaternion ℝ) :
    spectralQuaternion N T q = 0 ↔ ∃ j, eigenvalues T j ≠ 0 ∧
      q * (1 - q) = (spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2) : ℝ) := by
  obtain ⟨f, z, rfl⟩ := quaternion_exists_complex_slice q
  rw [spectralQuaternion_apply_algHom N T hT f z, map_eq_zero,
    spectralComplex_eq_zero_iff N T hT hδ z]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  have hc : f ((spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2) : ℝ) : ℂ) =
      ((spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2) : ℝ) : Quaternion ℝ) := f.commutes _
  rw [← hc, ← map_one f, ← map_sub, ← map_mul]
  exact f.injective.eq_iff.symm

end ConditionalGoldbach
end
end LiLiuSource218

noncomputable section LiLiuSource219
open scoped BigOperators ComplexConjugate Topology Quaternion
open MeasureTheory Filter Set Complex
noncomputable section
namespace ConditionalGoldbach
open scoped Classical

theorem quaternion_quadratic_real_of_off_critical (q : Quaternion ℝ) (c : ℝ)
    (hroot : q * (1 - q) = (c : Quaternion ℝ)) (hcrit : q.re ≠ 1 / 2) :
    q = (q.re : Quaternion ℝ) := by
  have hI := congrArg (fun q : Quaternion ℝ => q.imI) hroot
  have hJ := congrArg (fun q : Quaternion ℝ => q.imJ) hroot
  have hK := congrArg (fun q : Quaternion ℝ => q.imK) hroot
  simp at hI hJ hK
  have hc : 1 - 2 * q.re ≠ 0 := by intro h; apply hcrit; linarith
  have hi : q.imI = 0 := by
    apply (mul_eq_zero.mp (show (1 - 2 * q.re) * q.imI = 0 by nlinarith [hI])).resolve_left hc
  have hj : q.imJ = 0 := by
    apply (mul_eq_zero.mp (show (1 - 2 * q.re) * q.imJ = 0 by nlinarith [hJ])).resolve_left hc
  have hk : q.imK = 0 := by
    apply (mul_eq_zero.mp (show (1 - 2 * q.re) * q.imK = 0 by nlinarith [hK])).resolve_left hc
  ext <;> simp [hi, hj, hk]

theorem quaternion_quadratic_critical_of_bound (q : Quaternion ℝ) (c : ℝ)
    (hroot : q * (1 - q) = (c : Quaternion ℝ)) (hc : 1 / 4 ≤ c) : q.re = 1 / 2 := by
  by_contra hn
  have hreal := quaternion_quadratic_real_of_off_critical q c hroot hn
  rw [hreal] at hroot
  have heq := congrArg (fun q : Quaternion ℝ => q.re) hroot
  simp at heq
  have hs : (q.re - 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (q.re - 1 / 2)]
  have hz := sq_eq_zero_iff.mp hs
  exact hn (by linarith)

theorem quadratic_right_root (c : ℝ) (hc : c < 1 / 4) :
    ((1 + Real.sqrt (1 - 4 * c)) / 2) * (1 - (1 + Real.sqrt (1 - 4 * c)) / 2) = c ∧
      1 / 2 < (1 + Real.sqrt (1 - 4 * c)) / 2 := by
  have harg : 0 < 1 - 4 * c := by linarith
  have hs := Real.sq_sqrt harg.le
  have hp := Real.sqrt_pos.2 harg
  constructor <;> nlinarith

theorem norm_le_iff_eigenvalues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) (M : ℝ) (hM : 0 ≤ M) :
    ‖T‖ ≤ M ↔ ∀ j, |eigenvalues T j| ≤ M := by
  simpa only [eigenvalues, dite_eq_left hT] using (Classical.choice hT).norm_le_iff M hM

theorem spectral_R_iff_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) (hδ : 0 < spectralScale N) :
    (∀ q : Quaternion ℝ, spectralQuaternion N T q = 0 → q.re = 1 / 2) ↔
      ‖T‖ ≤ spectralScale N := by
  constructor
  · intro hR
    apply (norm_le_iff_eigenvalues T hT _ hδ.le).2
    intro j
    by_contra hn
    have hgt : spectralScale N < |eigenvalues T j| := lt_of_not_ge hn
    have hμ : eigenvalues T j ≠ 0 := by
      intro hz
      simp only [hz, abs_zero] at hgt
      linarith
    have hμ2 : 0 < eigenvalues T j ^ 2 := sq_pos_of_ne_zero hμ
    let c := spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2)
    have hc : c < 1 / 4 := by
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hμ2)).2
      have hs := (sq_lt_sq₀ hδ.le (abs_nonneg (eigenvalues T j))).2 hgt
      rw [sq_abs] at hs
      nlinarith
    obtain ⟨hroot, hhalf⟩ := quadratic_right_root c hc
    let x := (1 + Real.sqrt (1 - 4 * c)) / 2
    have hzero : spectralQuaternion N T (x : Quaternion ℝ) = 0 := by
      apply (spectralQuaternion_eq_zero_iff N T hT hδ.ne' _).2
      refine ⟨j, hμ, ?_⟩
      change (x : Quaternion ℝ) * (1 - (x : Quaternion ℝ)) = (c : Quaternion ℝ)
      simpa only [Quaternion.coe_mul, Quaternion.coe_sub, Quaternion.coe_one] using
        congrArg (fun y : ℝ => (y : Quaternion ℝ)) (show x * (1 - x) = c from hroot)
    have hr := hR (x : Quaternion ℝ) hzero
    change x = 1 / 2 at hr
    change 1 / 2 < x at hhalf
    linarith
  · intro hnorm q hzero
    obtain ⟨j, hμ, hroot⟩ := (spectralQuaternion_eq_zero_iff N T hT hδ.ne' q).1 hzero
    have hμ2 : 0 < eigenvalues T j ^ 2 := sq_pos_of_ne_zero hμ
    have hb := (abs_eigenvalues_le_norm T hT j).trans hnorm
    apply quaternion_quadratic_critical_of_bound q _ hroot
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hμ2)).2
    have hs := (sq_le_sq₀ (abs_nonneg (eigenvalues T j)) hδ.le).2 hb
    rw [sq_abs] at hs
    nlinarith

theorem eigenvalue_bound_iff_parameter (δ μ a : ℝ) (hδ : 0 < δ) (hμ : μ ≠ 0)
    (ha : 0 < a) : |μ| ≤ δ / (2 * Real.sqrt a) ↔ a ≤ δ ^ 2 / (4 * μ ^ 2) := by
  have hr := Real.sqrt_pos.2 ha
  have hd : 0 < 2 * Real.sqrt a := mul_pos (by norm_num) hr
  have hden : 0 < 4 * μ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hμ)
  constructor
  · intro hb
    have hmul := (le_div_iff₀ hd).mp hb
    have hs := (sq_le_sq₀ (mul_nonneg (abs_nonneg μ) hd.le) hδ.le).2 hmul
    simp only [mul_pow, sq_abs, Real.sq_sqrt ha.le] at hs
    apply (le_div_iff₀ hden).2
    nlinarith
  · intro hp
    have hmul := (le_div_iff₀ hden).mp hp
    apply (le_div_iff₀ hd).2
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg μ) hd.le) hδ.le).mp
    simp only [mul_pow, sq_abs, Real.sq_sqrt ha.le]
    nlinarith
theorem spectral_zeroFree_iff_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (T : H →L[ℂ] H) (hT : Nonempty (SpectralData T)) (hδ : 0 < spectralScale N)
    (η : ℝ) (hη : 0 < η) (hηhalf : η < 1 / 2) :
    (∀ q : Quaternion ℝ, 1 - η < q.re → spectralQuaternion N T q ≠ 0) ↔
      ‖T‖ ≤ spectralScale N / (2 * Real.sqrt (η * (1 - η))) := by
  have ha : 0 < η * (1 - η) := mul_pos hη (by linarith)
  have hM : 0 < spectralScale N / (2 * Real.sqrt (η * (1 - η))) :=
    div_pos hδ (mul_pos (by norm_num) (Real.sqrt_pos.2 ha))
  constructor
  · intro hzeroFree
    apply (norm_le_iff_eigenvalues T hT _ hM.le).2
    intro j
    by_cases hμ : eigenvalues T j = 0
    · simp only [hμ, abs_zero]
      exact hM.le
    · apply (eigenvalue_bound_iff_parameter _ _ _ hδ hμ ha).2
      by_contra hn
      let c := spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2)
      have hclt : c < η * (1 - η) := lt_of_not_ge hn
      have hc : c < 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
      obtain ⟨hroot, _⟩ := quadratic_right_root c hc
      have harg : 0 < 1 - 4 * c := by linarith
      have hs := Real.sq_sqrt harg.le
      have hsqrt : 1 - 2 * η < Real.sqrt (1 - 4 * c) := by
        by_contra hnot
        have hle : Real.sqrt (1 - 4 * c) ≤ 1 - 2 * η := le_of_not_gt hnot
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
        nlinarith
      let x := (1 + Real.sqrt (1 - 4 * c)) / 2
      have hxlarge : 1 - η < x := by dsimp [x]; linarith
      have hzero : spectralQuaternion N T (x : Quaternion ℝ) = 0 := by
        apply (spectralQuaternion_eq_zero_iff N T hT hδ.ne' _).2
        refine ⟨j, hμ, ?_⟩
        change (x : Quaternion ℝ) * (1 - (x : Quaternion ℝ)) = (c : Quaternion ℝ)
        simpa only [Quaternion.coe_mul, Quaternion.coe_sub, Quaternion.coe_one] using
          congrArg (fun y : ℝ => (y : Quaternion ℝ)) (show x * (1 - x) = c from hroot)
      exact hzeroFree (x : Quaternion ℝ) hxlarge hzero
  · intro hnorm q hlarge hzero
    obtain ⟨j, hμ, hroot⟩ := (spectralQuaternion_eq_zero_iff N T hT hδ.ne' q).1 hzero
    have hcrit : q.re ≠ 1 / 2 := by intro heq; rw [heq] at hlarge; linarith
    have hreal := quaternion_quadratic_real_of_off_critical q _ hroot hcrit
    have hb := (abs_eigenvalues_le_norm T hT j).trans hnorm
    have hc := (eigenvalue_bound_iff_parameter _ _ _ hδ hμ ha).1 hb
    rw [hreal] at hroot
    have heq := congrArg (fun q : Quaternion ℝ => q.re) hroot
    simp only [Quaternion.re_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub,
      Quaternion.imI_one, Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub,
      Quaternion.imK_one, zero_mul, sub_zero] at heq
    have hp : 0 < (q.re - η) * (q.re - (1 - η)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

theorem theorem_6_1_abstract_dictionary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : ℕ) (T : H →L[ℂ] H)
    (hT : Nonempty (SpectralData T)) (hδ : 0 < spectralScale N) :
    ((∀ q : Quaternion ℝ, spectralQuaternion N T q = 0 → q.re = 1 / 2) ↔
      ‖T‖ ≤ spectralScale N) ∧
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ((∀ q : Quaternion ℝ, 1 - η < q.re → spectralQuaternion N T q ≠ 0) ↔
        ‖T‖ ≤ spectralScale N / (2 * Real.sqrt (η * (1 - η)))) := by
  exact ⟨spectral_R_iff_norm N T hT hδ, spectral_zeroFree_iff_norm N T hT hδ⟩
end ConditionalGoldbach
end
end LiLiuSource219

noncomputable section LiLiuSource221
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff Quaternion
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
open scoped Classical

theorem spectralWidthFromBound_spec (N : ℕ) (M : ℝ)
    (hδ : 0 < spectralScale N) (hM : spectralScale N < M) :
    0 < spectralWidthFromBound N M ∧ spectralWidthFromBound N M < 1 / 2 ∧
      spectralWidthFromBound N M * (1 - spectralWidthFromBound N M) =
        spectralScale N ^ 2 / (4 * M ^ 2) := by
  have hMpos : 0 < M := lt_trans hδ hM
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have hratio : 0 < spectralScale N ^ 2 / M ^ 2 := div_pos (sq_pos_of_pos hδ) hM2
  have hratio_one : spectralScale N ^ 2 / M ^ 2 < 1 := by
    apply (div_lt_one hM2).2
    exact (sq_lt_sq₀ hδ.le hMpos.le).2 hM
  have harg : 0 < 1 - spectralScale N ^ 2 / M ^ 2 := sub_pos.mpr hratio_one
  have hr : 0 < Real.sqrt (1 - spectralScale N ^ 2 / M ^ 2) := Real.sqrt_pos.2 harg
  have hr2 := Real.sq_sqrt harg.le
  have hrlt : Real.sqrt (1 - spectralScale N ^ 2 / M ^ 2) < 1 := by
    nlinarith
  unfold spectralWidthFromBound
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show spectralScale N ^ 2 / (4 * M ^ 2) = (spectralScale N ^ 2 / M ^ 2) / 4 by ring]
  nlinarith

theorem theorem_6_1 (N : ℕ) [NeZero N] (hN : Even N) (hlarge : Real.exp 10 < (N : ℝ))
    (hGRH : GRH N) (ha : alpha N < beta) :
    (SpectralR N (alpha N) ha ↔ ‖residualOperator ha N‖ ≤ spectralScale N) ∧
    (∀ η : ℝ, 0 < η → η < 1 / 2 →
      (SpectralZeroFree N (alpha N) ha η ↔
        ‖residualOperator ha N‖ ≤ spectralScale N / (2 * Real.sqrt (η * (1 - η))))) ∧
    (∀ M : ℝ, spectralScale N < M → ‖residualOperator ha N‖ ≤ M →
      0 < spectralWidthFromBound N M ∧ spectralWidthFromBound N M < 1 / 2 ∧
      SpectralZeroFree N (alpha N) ha (spectralWidthFromBound N M)) := by
  have hparam := large_parameters hlarge
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ := spectralScale_pos N hNpos (singularSeries_pos N) hparam.2.1
  have hT := residualOperator_has_spectral_data N hN hlarge hGRH ha
  have hd := theorem_6_1_abstract_dictionary N (residualOperator ha N) hT hδ
  refine ⟨hd.1, hd.2, ?_⟩
  intro M hM hnorm
  obtain ⟨hηpos, hηhalf, hidentity⟩ := spectralWidthFromBound_spec N M hδ hM
  refine ⟨hηpos, hηhalf, ?_⟩
  apply (hd.2 _ hηpos hηhalf).2
  apply hnorm.trans
  have hMpos : 0 < M := lt_trans hδ hM
  have hprod : 0 < spectralWidthFromBound N M * (1 - spectralWidthFromBound N M) :=
    mul_pos hηpos (by linarith)
  have hh := (eigenvalue_bound_iff_parameter (spectralScale N) M _ hδ hMpos.ne' hprod).2
    (le_of_eq hidentity)
  simpa only [abs_of_pos hMpos] using hh

end ConditionalGoldbach
end
end LiLiuSource221

noncomputable section LiLiuSource252
open ConditionalGoldbach
namespace GoldbachSpectral435

def eligibleNorm (N : ℕ) : ℝ := by
  classical
  exact if e : N ≠ 0 ∧ alpha N < beta ∧ GRH N then
    @norm _ _ (@residualOperator (alpha N) e.2.1 N ⟨e.1⟩) else 0

theorem eligibleNorm_spec (N : ℕ) [NeZero N] (ha : alpha N < beta) (g : GRH N) :
    eligibleNorm N = ‖residualOperator ha N‖ := by
  simp [eligibleNorm, NeZero.ne N, ha, g]

end GoldbachSpectral435
end LiLiuSource252

noncomputable section LiLiuSource253
open ConditionalGoldbach GoldbachSpectral
namespace GoldbachSpectral435

theorem shiftTransfer_original : ShiftTransfer eligibleNorm GRH := by
  obtain ⟨C,hC,estimate⟩ := actual_transfer
  obtain ⟨K,L⟩ := evenEventually_large
  refine ⟨C,hC,max K 1,fun N hn he g H P b test => ?_⟩
  have lar := L N ((le_max_left _ _).trans hn) he
  have ha := (large_parameters lar).2.2
  let : NeZero N := ⟨by omega⟩
  rw [eligibleNorm_spec N ha g]
  exact estimate N he lar g ha H P b test

end GoldbachSpectral435
end LiLiuSource253

noncomputable section LiLiuSource255
namespace GoldbachSpectral
open Finset

noncomputable def twinFactor (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then 1 - 1/((n:ℝ)-1)^2 else 1

noncomputable def singular (N : ℕ) : ℝ :=
  2 * (∏' n : ℕ, twinFactor n) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))

theorem twinFactor_unit (n : ℕ) : 0 ≤ twinFactor n ∧ twinFactor n ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hh : 2 < (n:ℝ) := by exact_mod_cast h.2
    constructor
    · have hpos : 0 < ((n:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
      have hle : 1 / ((n:ℝ)-1)^2 ≤ 1 := (div_le_iff₀ hpos).mpr (by nlinarith)
      linarith
    · have := sq_nonneg ((n:ℝ)-1)
      linarith [one_div_nonneg.mpr this]
  · norm_num

private theorem range_lower (k : ℕ) :
    ((k:ℝ)+2)/(2*((k:ℝ)+1)) ≤ ∏ n ∈ range (k+3), twinFactor n := by
  induction k with
  | zero => norm_num [Finset.prod_range_succ, twinFactor]
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, prod_range_succ]
    have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    let a : ℝ := (k:ℝ)+2
    have ap : 0 < a := by dsimp [a]; linarith
    have lo : 1-1/a^2 ≤ twinFactor (k+3) := by
      unfold twinFactor
      split_ifs
      · push_cast
        have eqn : (k:ℝ)+3-1 = a := by dsimp [a]; ring
        rw [eqn]
      · linarith [one_div_nonneg.mpr (sq_nonneg a)]
    have first : 0 ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by positivity
    have factor : 0 ≤ 1-1/a^2 := by
      have h1 : 1 ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg (k:ℝ)]
      linarith [(div_le_iff₀ (sq_pos_of_pos ap)).mpr (by linarith : (1:ℝ) ≤ 1*a^2)]
    calc
      _ = (((k:ℝ)+2)/(2*((k:ℝ)+1))) * (1-1/a^2) := by
        dsimp [a]
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih lo factor (first.trans ih)

theorem twin_convergence :
    Multipliable twinFactor ∧ (1/2:ℝ) ≤ ∏' n, twinFactor n := by
  let F := fun (s : Finset ℕ) => ∏ i ∈ s, twinFactor i
  have anti : Antitone F := Finset.prod_anti_set_of_le_one₀
    (fun n => (twinFactor_unit n).1) (fun n => (twinFactor_unit n).2)
  have lower (s : Finset ℕ) : (1/2:ℝ) ≤ F s := by
    let k := s.sup id
    have inc : s ⊆ range (k+3) := by
      intro n hn
      have hk : n ≤ k := Finset.le_sup (f := id) hn
      exact mem_range.mpr (by omega)
    have hfrac : (1/2:ℝ) ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hfrac.trans ((range_lower k).trans (anti inc))
  have bd : BddBelow (Set.range F) := ⟨1/2,fun _ ⟨s,hs⟩ => hs ▸ lower s⟩
  have hprod : HasProd twinFactor (⨅ s, F s) := tendsto_atTop_ciInf anti bd
  exact ⟨hprod.multipliable, hprod.tprod_eq ▸ le_ciInf lower⟩

theorem singular_lower (N : ℕ) : 1 ≤ singular N := by
  have hf : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]; linarith
  unfold singular
  nlinarith [mul_nonneg (sub_nonneg.mpr twin_convergence.2) (sub_nonneg.mpr hf),
    twin_convergence.2]

private theorem correction_le (F : Finset ℕ) (h : ∀ p ∈ F, 2 < p) :
    (∏ p ∈ F, (((p:ℝ)-1)/((p:ℝ)-2))) ≤ (F.card:ℝ)+1 := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a F ha ih =>
    have ha' : 2 < a := h a (mem_insert_self _ _)
    have haR : 2 < (a:ℝ) := by exact_mod_cast ha'
    have sub : F ⊆ Ico 3 a := fun p hp =>
      mem_Ico.mpr ⟨h p (mem_insert_of_mem hp), ha p hp⟩
    have card := Finset.card_le_card sub
    rw [Nat.card_Ico] at card
    have cr : (F.card:ℝ)+3 ≤ a := by exact_mod_cast (show F.card+3 ≤ a by omega)
    have hm : a ∉ F := fun haF => (ha a haF).false
    rw [prod_insert hm, card_insert_of_notMem hm, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (((a:ℝ)-1)/((a:ℝ)-2)) * (F.card+1) :=
        mul_le_mul_of_nonneg_left (ih (fun p hp => h p (mem_insert_of_mem hp))) (div_nonneg (by linarith) (by linarith))
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

theorem singular_le (N : ℕ) (hN : 0 < N) :
    singular N ≤ 2 * (Real.log N / Real.log 2 + 1) := by
  let F := N.primeFactors.filter (2 < ·)
  have sub : F ⊆ N.primeFactors := Finset.filter_subset _ _
  have hF : ∀ p ∈ F, 2 < p := fun _ hp => (mem_filter.mp hp).2
  have hc : 2^N.primeFactors.card ≤ N :=
    (N.primeFactors.pow_card_le_prod id 2 (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  have hc' : (2:ℝ)^N.primeFactors.card ≤ N := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hc'
  rw [Real.log_pow] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (F.card:ℝ) ≤ Real.log N / Real.log 2 :=
    (show (F.card:ℝ) ≤ N.primeFactors.card by exact_mod_cast Finset.card_le_card sub).trans
      ((le_div_iff₀ hlog).mpr hl)
  have hprod : (∏' n : ℕ, twinFactor n) ≤ 1 :=
    tprod_le_of_prod_le' le_rfl (fun S => Finset.prod_le_one₀
      (fun n _ => (twinFactor_unit n).1) (fun n _ => (twinFactor_unit n).2))
  have hpos : 0 ≤ ∏ p ∈ F, (((p:ℝ)-1)/((p:ℝ)-2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have : 2 < (p:ℝ) := by exact_mod_cast hF p hp
    exact div_nonneg (by linarith) (by linarith)
  unfold singular
  change 2 * _ * (∏ p ∈ F, _) ≤ _
  calc
    _ ≤ (2*1) * (∏ p ∈ F, (((p:ℝ)-1)/((p:ℝ)-2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hpos
    _ ≤ _ := by linarith [correction_le F hF]

end GoldbachSpectral
end LiLiuSource255

noncomputable section LiLiuSource256
namespace GoldbachSpectral
open Filter
open scoped Quaternion Topology

def LiuInput (M : ℕ → ℝ) (G : ℕ → Prop) : Prop :=
  ∀ d K : ℕ, ∃ N : ℕ, K ≤ N ∧ Even N ∧ (G N → Real.log N ^ d < (N:ℝ)*(M N)^2)

noncomputable def logWidth (a : ℕ) (N : ℕ) : ℝ := 1/(4*Real.log N^a)

theorem eventually_small_series :
    ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log N ∧ singular N ≤ Real.log N^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [hl.eventually_ge_atTop (4 / Real.log 2 + 4), eventually_ge_atTop 1] with N h hn
  change 4 / Real.log 2 + 4 ≤ Real.log N at h
  have hp : 0 < 4 / Real.log 2 := div_pos (by norm_num) h2
  have hN : 0 < N := by omega
  refine ⟨by linarith, (singular_le N hN).trans ?_⟩
  have halfpos : 0 < 2/Real.log 2 := by positivity
  have twice : 4/Real.log 2 = 2*(2/Real.log 2) := by ring
  have H : 0 ≤ Real.log N * (Real.log N - (2/Real.log 2+1)) :=
    mul_nonneg (by linarith) (by linarith)
  have he : Real.log N * (2 / Real.log 2) = 2 * (Real.log N / Real.log 2) := by ring
  nlinarith

theorem logWidth_fails {a N : ℕ} {m : ℝ}
    (hn : 0 < N) (hl : 2 ≤ Real.log N) (hs : singular N ≤ Real.log N^2)
    (large : Real.log N^(a+6) < (N:ℝ)*m^2) :
    ¬ Sbound (deltaSq N (singular N)) m (logWidth a N) := by
  let L := Real.log N
  have Lpos : 0 < L := by dsimp [L]; linarith
  have P : 1 ≤ L^a := one_le_pow₀ (by linarith : 1 ≤ L)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  change L^(a+6) < (N:ℝ)*m^2 at large
  change singular N ≤ L^2 at hs
  intro h
  change 4 * (1/(4*L^a)) * (1-1/(4*L^a))*m^2 ≤ singular N * L^3 / N at h
  have hwidth : 1/(4*L^a) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hb : (3/4) * (m^2 / L^a) ≤ singular N * L^3 / N := by
    apply le_trans _ h
    have eqn : 4 * (1/(4*L^a)) * (1-1/(4*L^a))*m^2 =
        (1-1/(4*L^a)) * (m^2/L^a) := by field_simp
    rw [eqn]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcl : 3*((N:ℝ)*m^2) ≤ 4*singular N*L^(a+3) := by
    rw [pow_add]
    field_simp at hb
    nlinarith [hb]
  have hupper := mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*L^(a+3) by positivity)
  have h6 : L^(a+6) = L^(a+5)*L := by rw [show a+6 = a+5+1 by omega, pow_succ]
  have h5 : L^(a+5) = L^(a+3)*L^2 := by rw [show a+5 = a+3+2 by omega, pow_add]
  have hL : 2 ≤ L := hl
  have lower := mul_le_mul_of_nonneg_left hL (show 0 ≤ L^(a+5) by positivity)
  rw [← h6] at lower
  rw [h5] at lower
  nlinarith [large,hupper,hcl,lower]

end GoldbachSpectral
end LiLiuSource256

noncomputable section LiLiuSource257
open ConditionalGoldbach GoldbachSpectral Filter
open scoped Topology
namespace GoldbachSpectral435

theorem all_local_of_primitive (input : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2) :
    ∀ N, GRH N := fun _ _ _ _ χ prim => input _ χ prim

theorem original_series (N : ℕ) : singularSeries N=singular N := by
  open MathlibNt.SieveTheory.SingularSeries in
  have coeff (p : ℕ) : 1+liuBaseDeviation p=twinFactor p := by
    unfold liuBaseDeviation twinFactor
    split_ifs <;> ring
  unfold ConditionalGoldbach.singularSeries singular MathlibNt.SieveTheory.SingularSeries.liuSingularSeries
    MathlibNt.SieveTheory.SingularSeries.liuUniversalProduct
  simp_rw [coeff]
  unfold MathlibNt.SieveTheory.SingularSeries.liuCorrection MathlibNt.SieveTheory.SingularSeries.liuCorrectionFactor
  ring

theorem squared_bound_of_exclusion {N : ℕ} [NeZero N] (j : ℕ) (he : Even N)
    (lar : Real.exp 10 < (N:ℝ)) (g : GRH N) (ha : alpha N < beta) (lg : 2 ≤ Real.log N)
    (sub : SpectralZeroFree N (alpha N) ha (logWidth j N)) :
    Sbound (deltaSq N (singular N)) (eligibleNorm N) (logWidth j N) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (NeZero.pos N)
  have logp : 0 < Real.log N := by linarith
  have lp : 1 ≤ Real.log N^j := one_le_pow₀ (by linarith)
  have wp : 0 < logWidth j N := by unfold logWidth; positivity
  have narrow : logWidth j N < 1/2 := by unfold logWidth; rw [div_lt_iff₀ (by positivity)]; linarith
  have norm := ((theorem_6_1 N he lar g ha).2.1 _ wp narrow).mp sub
  have one : 0 < 1-logWidth j N := by linarith
  have denom : 0 < 2*Real.sqrt (logWidth j N*(1-logWidth j N)) := by positivity
  have m := (le_div_iff₀ denom).mp norm
  have root : 0 ≤ logWidth j N*(1-logWidth j N) := mul_nonneg wp.le (by linarith)
  have sq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) denom.le) m 2
  simp only [mul_pow,Real.sq_sqrt root] at sq
  rw [spectralScale_sq N np (singularSeries_pos N).le logp.le,original_series] at sq
  unfold Sbound deltaSq
  rw [eligibleNorm_spec N ha g]
  apply le_trans _ (sq.trans_eq ?_)
  · ring_nf
    rfl
  · field_simp

theorem actual_S_failure_of_growth (global : ∀ N, GRH N) (growth : LiuInput eligibleNorm GRH)
    (h : ℕ → ℝ) (j : ℕ) (strip : EvenEventually (fun N => logWidth j N ≤ zeroFreeWidth N h)) :
    ¬HypothesisS h := by
  intro S
  obtain ⟨L,cap⟩ := eventually_atTop.mp eventually_small_series
  obtain ⟨K,claim⟩ := S.2.and (strip.and evenEventually_large)
  obtain ⟨N,hn,he,up⟩ := growth (j+6) (max (max K L) 2)
  obtain ⟨s,wide,lar⟩ := claim N (by omega) he
  obtain ⟨lg,small⟩ := cap N (by omega)
  obtain ⟨four,logp,ha⟩ := large_parameters lar
  let : NeZero N := ⟨by omega⟩
  have g := global N
  have sub : SpectralZeroFree N (alpha N) ha (logWidth j N) := by
    intro x hx
    exact s g inferInstance ha x (by linarith)
  have lower := up g
  have bad := logWidth_fails (a := j) (by omega : 0 < N) lg small lower
  exact bad (squared_bound_of_exclusion j he lar g ha lg sub)

end GoldbachSpectral435
end LiLiuSource257

noncomputable section LiLiuSource258
namespace GoldbachSpectral
open Filter
open scoped Topology Quaternion

noncomputable def prescribedH (a N : ℕ) : ℝ :=
  if 1 < N then Real.sqrt ((N:ℝ)*singular N / (4*Real.log N^(a+3))) else 1

theorem prescribed_width (a N : ℕ) (hn : 1 < N) :
    width N (singular N) (prescribedH a N) = logWidth a N := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hN
  have hs : 0 < singular N := lt_of_lt_of_le zero_lt_one (singular_lower N)
  rw [prescribedH, ite_eq_left hn, width, Real.sq_sqrt (by positivity), logWidth, pow_add]
  field_simp

private theorem log_power_over_N (k : ℕ) :
    Tendsto (fun N : ℕ => Real.log N^k / N) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem prescribed_admissible (a : ℕ) :
    (∀ N, 0 < prescribedH a N) ∧ Tendsto (prescribedH a) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop, width N (singular N) (prescribedH a N) ≤ 1/4 := by
  have hs (N : ℕ) : 0 < singular N := lt_of_lt_of_le zero_lt_one (singular_lower N)
  constructor
  · intro N
    rw [prescribedH]
    split_ifs with hn
    · have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
      exact Real.sqrt_pos.mpr (by have := hs N; positivity)
    · norm_num
  constructor
  · apply tendsto_atTop.mpr
    intro t
    let b := max t 1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ht : t ≤ b := le_max_left _ _
    have hp : (0:ℝ) < 1/(4*b^2) := by positivity
    filter_upwards [(log_power_over_N (a+3)).eventually_lt_const hp,
      eventually_gt_atTop 1] with N hbnd hn
    have hN : 1 < (N:ℝ) := by exact_mod_cast hn
    have hl := Real.log_pos hN
    have bound : 4*b^2 * Real.log N^(a+3) < N := by
      change Real.log N^(a+3)/(N:ℝ) < 1/(4*b^2) at hbnd
      field_simp at hbnd
      nlinarith [hbnd]
    apply ht.trans
    rw [prescribedH, ite_eq_left hn]
    apply (Real.le_sqrt hb.le (by have := hs N; positivity)).mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (singular_lower N) (show (0:ℝ) ≤ N by positivity)]
  · have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [l.eventually_ge_atTop 1, eventually_gt_atTop 1] with N h hn
    change 1 ≤ Real.log N at h
    rw [prescribed_width a N hn, logWidth, div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ h (n := a)]

end GoldbachSpectral
end LiLiuSource258

noncomputable section LiLiuSource259
open ConditionalGoldbach GoldbachSpectral GoldbachSpectral.BandSieve Filter
open scoped Topology
namespace GoldbachSpectral435

theorem growth_from_shift_transfer (global : ∀ n, GRH n) {m : ℕ → ℝ}
    (transfer : ShiftTransfer m GRH) : LiuInput m GRH := by
  obtain ⟨C,cp,F,estimate⟩ := transfer
  intro d K
  let k := 2*(9*d+1)+1
  have od : Odd k := ⟨9*d+1,rfl⟩
  obtain ⟨L,lp,supply⟩ := large_shift global k od
  let A := amplification k
  have ap : 0 < (A:ℝ) := by dsimp [A,amplification]; positivity
  let J : ℝ := L^2*C*(A:ℝ)^2
  have jp : 0 < J := by dsimp [J]; positivity
  obtain ⟨t,hit,far,big⟩ := (supply.and ((eventually_ge_atTop (4*max K F+4)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (J*64^d)))).exists
  obtain ⟨N,limit,ev,above,b,test,bias⟩ := hit
  have tM : t ≤ window t := (large_root t).trans (Nat.le_self_pow (by decide : 64≠0) _)
  have nk : max K F ≤ N := by omega
  have tn : 1 ≤ t := by omega
  have tr : 1 ≤ (t:ℝ) := by exact_mod_cast tn
  have tp : 0 < (t:ℝ) := zero_lt_one.trans_le tr
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have logn := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
  let H := sieveHeight t k
  let B := oppositeSum N b
  have hR : (H:ℝ)=(t:ℝ)^(4*k) := by dsimp [H,sieveHeight]; push_cast; rfl
  have hp : 0 < (H:ℝ) := hR ▸ pow_pos tp _
  have tc : ShiftTest N (3*(H:ℝ)) ((A:ℝ)*H) b := by simpa [H,A] using test
  have mn := estimate N (by omega) ev (global N) _ _ b tc
  change 3*(H:ℝ)*B^2 ≤ C*((A:ℝ)*H)^2*N*(m N)^2 at mn
  have sq := pow_le_pow_left₀ (pow_nonneg tp.le _) bias 2
  change ((t:ℝ)^(3*k))^2 ≤ (L*B)^2 at sq
  rw [← pow_mul,mul_pow,show 3*k*2=6*k by omega] at sq
  have prod := mul_le_mul_of_nonneg_right sq hp.le
  have trans := mul_le_mul_of_nonneg_left mn (sq_nonneg L)
  have base : (t:ℝ)^(2*k)*(H:ℝ)^2 ≤ J*((N:ℝ)*(m N)^2)*H^2 := by
    have id : (t:ℝ)^(2*k)*(H:ℝ)^2=(t:ℝ)^(6*k)*H := by
      rw [hR,← pow_mul,← pow_add,← pow_add]
      congr 1; omega
    rw [id]
    dsimp only [J]
    nlinarith only [prod,trans,mul_nonneg (mul_nonneg (sq_nonneg L) hp.le) (sq_nonneg B)]
  have lower := (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp base
  have lg := (Real.log_le_log np (by exact_mod_cast limit.le : (N:ℝ) ≤ window t)).trans (window_log t)
  have bound := pow_le_pow_left₀ logn lg d
  rw [mul_pow,← pow_mul] at bound
  have hi := mul_lt_mul_of_pos_right big (pow_pos tp (9*d))
  have monot := pow_le_pow_right₀ tr (by dsimp [k]; omega : 9*d+1 ≤ 2*k)
  rw [pow_succ'] at monot
  have up : J*(Real.log N)^d < J*((N:ℝ)*(m N)^2) := by
    apply ((mul_le_mul_of_nonneg_left bound jp.le).trans_lt _).trans_le (monot.trans lower)
    simpa only [mul_assoc] using hi
  exact ⟨N,by omega,ev,fun _ => (mul_lt_mul_iff_right₀ jp).mp up⟩

theorem cofinal_growth (global : ∀ n, GRH n) : LiuInput eligibleNorm GRH :=
  growth_from_shift_transfer global shiftTransfer_original

theorem refute_S (global : ∀ N, GRH N) (h : ℕ → ℝ) (j : ℕ)
    (width : EvenEventually (fun N => logWidth j N ≤ zeroFreeWidth N h)) : ¬ HypothesisS h :=
  actual_S_failure_of_growth global (cofinal_growth global) h j width

theorem prescribed_failure (global : ∀ N, GRH N) (j : ℕ) :
    IsAdmissible (prescribedH j) ∧ ¬HypothesisS (prescribedH j) := by
  obtain ⟨positive,diverges,cap⟩ := prescribed_admissible j
  have same (N : ℕ) : zeroFreeWidth N (prescribedH j) = GoldbachSpectral.width N (singular N) (prescribedH j N) := by
    unfold zeroFreeWidth GoldbachSpectral.width
    rw [original_series]
  have admiss : IsAdmissible (prescribedH j) := by
    refine ⟨fun N _ _ => positive N,fun B => ?_,?_⟩
    · obtain ⟨K,hK⟩ := eventually_atTop.mp (diverges.eventually_ge_atTop B)
      exact ⟨K,fun N hn _ => hK N hn⟩
    · obtain ⟨K,hK⟩ := eventually_atTop.mp cap
      exact ⟨K,fun N hn _ => (same N).le.trans (hK N hn)⟩
  refine ⟨admiss,refute_S global _ j ⟨2,?_⟩⟩
  intro N hn _
  rw [same,prescribed_width j N (by omega)]

end GoldbachSpectral435
end LiLiuSource259

noncomputable section LiLiuSource260
open ConditionalGoldbach GoldbachSpectral Filter
namespace GoldbachSpectral435

theorem cofinal_original_zeros (grh : ∀ N, GRH N) (j K : ℕ) :
    ∃ N ≥ K, Even N ∧ ∃ inst : NeZero N, ∃ ha : alpha N < beta, ∃ x : ℝ,
      1-logWidth j N < x ∧ x < 1 ∧
        spectralQuaternion N (@residualOperator (alpha N) ha N inst) (x:Quaternion ℝ)=0 := by
  classical
  obtain ⟨ok,fails⟩ := prescribed_failure grh j
  by_contra no
  apply fails
  refine ⟨ok,?_⟩
  obtain ⟨F,large⟩ := evenEventually_large
  obtain ⟨L,cap⟩ := ok.2.2
  refine ⟨max (max K F) L,?_⟩
  intro N hn ev g inst ha q qr zero
  have big := large N (by omega) ev
  obtain ⟨four,logp,_⟩ := large_parameters big
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have width : zeroFreeWidth N (prescribedH j)=logWidth j N := by
    unfold zeroFreeWidth
    rw [original_series]
    exact prescribed_width j N (by omega)
  have small := cap N (by omega) ev
  change zeroFreeWidth N (prescribedH j) ≤ 1/4 at small
  rw [width] at small qr
  let T := residualOperator ha N
  have hT := residualOperator_has_spectral_data N ev big g ha
  have δ := spectralScale_pos N np (singularSeries_pos N) logp
  obtain ⟨i,nonzero,quad⟩ := (spectralQuaternion_eq_zero_iff N T hT δ.ne' q).mp zero
  have real := quaternion_quadratic_real_of_off_critical q _ quad (by linarith)
  apply no
  refine ⟨N,by omega,ev,inst,ha,q.re,qr,?_,?_⟩
  · rw [real] at quad
    have val := congrArg (fun q : Quaternion ℝ => q.re) quad
    simp only [Quaternion.re_mul,Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,
      Quaternion.imK_coe,Quaternion.re_sub,Quaternion.re_one,Quaternion.imI_sub,
      Quaternion.imI_one,Quaternion.imJ_sub,Quaternion.imJ_one,Quaternion.imK_sub,
      Quaternion.imK_one,zero_mul,sub_zero] at val
    have pos : 0 < spectralScale N^2/(4*eigenvalues T i^2) := by positivity
    by_contra! ge
    nlinarith only [val,pos,mul_nonneg (zero_le_one.trans ge) (sub_nonneg.mpr ge)]
  · rw [← real]
    exact zero

end GoldbachSpectral435
end LiLiuSource260

noncomputable section LiLiuAudit
open ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuHypothesisSAudit

def statement : Prop := (
  by
    classical
    exact
      let alpha : ℕ → ℝ := fun N => 1 / Real.log N
      let beta : ℝ := 1 / 8
      let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
      let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
        Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
      let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
        MeasureTheory.Measure.withDensity MeasureTheory.volume
          (fun τ => ENNReal.ofReal (hardyWeight N τ))
      let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
      let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
        fun N v s τ => v τ * Complex.exp (s * τ)
      let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
        (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
      let twin : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
      let localGRH : ℕ → Prop := fun N =>
        ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
      let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
        if 0 < n ∧ Nat.Coprime n N then
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
      let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
        if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
      let gammaRatio : ℂ → ℂ := fun s =>
        Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
      let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
        fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
      let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
        let w := s + star z
        let P := (2 / (N.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
            logDeriv N χ s * star (logDeriv N χ z)
        let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
          (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
        (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
      let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
        fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
          Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
          Multipliable (euler N (s + star z)) ∧
          (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
            χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
          (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
            MeasureTheory.Integrable (evalIntegrand N v z)) ∧
          ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
      let delta : ℕ → ℝ := fun N =>
        Real.sqrt (sigma N / N) * Real.rpow (Real.log N) (3 / 2)
      let h : ℕ → ℝ := fun N =>
        if 1 < N then Real.sqrt ((N : ℝ) * sigma N / (4 * Real.log N ^ 4)) else 1
      let width : ℕ → ℝ := fun N => h N ^ 2 * Real.log N ^ 3 / ((N : ℝ) * sigma N)
      Multipliable twin ∧ (∀ N, 0 < h N) ∧ Filter.Tendsto h Filter.atTop Filter.atTop ∧
        Filter.Eventually (fun N => width N ≤ 1 / 4 ∧ width N = 1 / (4 * Real.log N)) Filter.atTop ∧
        ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧ Even N ∧ Real.exp 10 < (N : ℝ) ∧
          localGRH N ∧ 0 < delta N ∧ ∃ inst : NeZero N,
          ∃ T : H N →L[ℂ] H N, @realizes N inst T ∧
            IsCompactOperator T ∧ IsSelfAdjoint T ∧
            ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
              Summable (fun j => mu j ^ 2) ∧
              (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j) ∧
              ∃ x : ℝ, 1 - 1 / (4 * Real.log N) < x ∧ x < 1 ∧
                let q : Quaternion ℝ := x
                let factor : ℕ → Quaternion ℝ := fun j =>
                  1 - (4 * mu j ^ 2 / delta N ^ 2) • (q * (1 - q))
                (∃ j, mu j ≠ 0 ∧ factor j = 0) ∧
                Filter.Tendsto (fun k : ℕ => (List.range k).foldl
                  (fun a j => a * factor j) 1) Filter.atTop (nhds 0)
)

theorem refutation (global : ∀ N : ℕ, GRH N) : statement := by
  classical
  obtain ⟨positive, grows, cap⟩ := GoldbachSpectral.prescribed_admissible 1
  refine ⟨GoldbachSpectral.twin_convergence.1, positive, grows, ?_, ?_⟩
  · filter_upwards [cap, Filter.eventually_gt_atTop (1 : ℕ)] with N hcap hN
    have widthEq := GoldbachSpectral.prescribed_width 1 N hN
    simp only [GoldbachSpectral.logWidth, pow_one] at widthEq
    exact ⟨hcap, widthEq⟩
  intro K
  obtain ⟨F, large⟩ := evenEventually_large
  obtain ⟨N, hN, even, inst, ha, x, lower, upper, zero⟩ :=
    GoldbachSpectral435.cofinal_original_zeros global 1 (max K F)
  let _ : NeZero N := inst
  have big := large N (le_trans (le_max_right K F) hN) even
  have localGRH := global N
  let T := residualOperator ha N
  obtain ⟨_, _, compact, symmetric, _, data, _⟩ :=
    proposition_5_3 N even big localGRH ha
  have deltaPos := spectralScale_pos N
    ((Real.exp_pos 10).trans big) (singularSeries_pos N) (large_parameters big).2.1
  have deltaEq : spectralScale N =
      Real.sqrt (GoldbachSpectral.singular N / N) * Real.rpow (Real.log N) (3 / 2) := by
    rw [spectralScale, GoldbachSpectral435.original_series]
  refine ⟨N, le_trans (le_max_left K F) hN, even, big, localGRH, ?_, inst, T,
    ?_, compact, symmetric, ?_⟩
  · rw [deltaEq] at deltaPos
    exact deltaPos
  · intro s z hs hz
    change s ∈ strip (alpha N) beta at hs
    change z ∈ strip (alpha N) beta at hz
    have haPos := large_alpha_pos big
    have hw : 0 < (s + star z).re := by
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      have hzRe : (star z).re = z.re := rfl
      rw [Complex.add_re, hzRe]
      linarith [hs.1, hz.1]
    have hwmem : s + star z ∈ ({w : ℂ | 0 < w.re} : Set ℂ) := hw
    have hsubset : ({s + star z} : Set ℂ) ⊆ {w : ℂ | 0 < w.re} :=
      Set.singleton_subset_iff.mpr hwmem
    have heuler := (densityEulerProduct_hasProdUniformlyOn N {s + star z}
      isCompact_singleton hsubset).hasProd (Set.mem_singleton _)
    refine ⟨?_, ?_, ?_, ?_,
      evaluationVector z, evaluationVector_spec hz, ?_⟩
    · simpa only [ConditionalGoldbach.mangoldt, apply_ite norm, norm_zero] using
        diagonalSeries_summable N hw
    · convert heuler.multipliable using 1
      funext p
      by_cases hp : p.Prime ∧ 2 < p ∧ ¬ p ∣ N
      · simp only [densityEulerTerm, ite_eq_left hp]
      · simp only [densityEulerTerm, ite_eq_right hp, add_zero]
    · intro χ hχ
      have nonprincipal := odd_character_ne_one χ hχ
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      constructor
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hs.1]
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hz.1]
    · intro v
      exact ⟨fourierLaplace_integrable v hs, fourierLaplace_integrable v hz⟩
    · have hpair := proposition_5_4_kernel_pairing N even big localGRH ha s z hs hz
      rw [← evaluationVector_spec hs] at hpair
      have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
      rw [weightedKernel, ConditionalGoldbach.residual, characterKernel, continuedModel,
        GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta] at hpair
      exact hpair.symm
  · let d := Classical.choice data
    have hvalues : eigenvalues T = d.values := by
      rw [eigenvalues, dite_eq_left data]
    have hlim := spectralPartialQuaternion_tendsto N T data (x : Quaternion ℝ)
    rw [zero] at hlim
    obtain ⟨j, hmu, hroot⟩ := (spectralQuaternion_eq_zero_iff N T data deltaPos.ne'
      (x : Quaternion ℝ)).mp zero
    have factorZero :
        1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) •
          ((x : Quaternion ℝ) * (1 - x)) = 0 := by
      rw [hroot, Quaternion.smul_coe]
      have cancel : (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) *
          (spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2)) = 1 := by
        field_simp [deltaPos.ne', hmu]
      rw [cancel, Quaternion.coe_one, sub_self]
    change Filter.Tendsto (fun k : ℕ => (List.range k).foldl
      (fun a i => a * (1 - (4 * eigenvalues T i ^ 2 / spectralScale N ^ 2 : ℝ) •
        ((x : Quaternion ℝ) * (1 - x)))) 1) Filter.atTop (nhds 0) at hlim
    rw [hvalues, deltaEq] at hlim
    rw [hvalues, deltaEq] at factorZero
    rw [hvalues] at hmu
    simp only [GoldbachSpectral.logWidth, pow_one] at lower
    exact ⟨d.basis, d.values, d.squareSummable, d.diagonal, x,
      lower, upper, ⟨j, hmu, factorZero⟩, hlim⟩

end LiLiuHypothesisSAudit

theorem LiLiuHypothesisSRefutation : LiLiuHypothesisSAudit.statement :=
  LiLiuHypothesisSAudit.refutation
    (GoldbachSpectral435.all_local_of_primitive LFunction_eq_zero_re_of_isPrimitive)

theorem Conjectures.Goldbach.LiLiuHypothesisSRefutation : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let delta : ℕ → ℝ := fun N =>
      Real.sqrt (sigma N / N) * Real.rpow (Real.log N) (3 / 2)
    let h : ℕ → ℝ := fun N =>
      if 1 < N then Real.sqrt ((N : ℝ) * sigma N / (4 * Real.log N ^ 4)) else 1
    let width : ℕ → ℝ := fun N => h N ^ 2 * Real.log N ^ 3 / ((N : ℝ) * sigma N)
    Multipliable twin ∧ (∀ N, 0 < h N) ∧ Filter.Tendsto h Filter.atTop Filter.atTop ∧
      Filter.Eventually (fun N => width N ≤ 1 / 4 ∧ width N = 1 / (4 * Real.log N)) Filter.atTop ∧
      ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧ Even N ∧ Real.exp 10 < (N : ℝ) ∧
        localGRH N ∧ 0 < delta N ∧ ∃ inst : NeZero N,
        ∃ T : H N →L[ℂ] H N, @realizes N inst T ∧
          IsCompactOperator T ∧ IsSelfAdjoint T ∧
          ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
            Summable (fun j => mu j ^ 2) ∧
            (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j) ∧
            ∃ x : ℝ, 1 - 1 / (4 * Real.log N) < x ∧ x < 1 ∧
              let q : Quaternion ℝ := x
              let factor : ℕ → Quaternion ℝ := fun j =>
                1 - (4 * mu j ^ 2 / delta N ^ 2) • (q * (1 - q))
              (∃ j, mu j ≠ 0 ∧ factor j = 0) ∧
              Filter.Tendsto (fun k : ℕ => (List.range k).foldl
                (fun a j => a * factor j) 1) Filter.atTop (nhds 0)) := LiLiuHypothesisSAudit.refutation (GoldbachSpectral435.all_local_of_primitive LFunction_eq_zero_re_of_isPrimitive)
end LiLiuAudit
