import Conjectures.Goldbach.B22ExtendedExteriorReduction

/-!
# Terminal prime reduction for the Type-II cell B22

This module proves the frozen task L-goldbach-b22-terminal-prime-reduction.
It builds directly on the verified community modules
Conjectures.Goldbach.B22ExtendedExteriorReduction (author skayla2007),
Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f, and
Conjectures.Goldbach.Type2MovingDiagonalMoment (author lifesize1).

The proof has four parts:
1. Using unique_large_prime_cofactor and shortSieve_l2 from Type2MovingDiagonalMoment,
   the large-prime core weight satisfies a sharpened L^2 initial-segment energy bound
   O(N * (1 + log n)^3) for every N <= n, saving two powers of log over the
   generic divisor bound and giving O(n / (1 + log n)^3) for endpoint removal on
   the core weight.
2. Combining this L^2 energy bound with denominator_shell_bound from
   B22ExtendedExteriorReduction and transition_power_saving from
   Type2MovingDiagonalMoment extends the uniform shell bound to
   D4 = max(B, floor(n / (H * (1 + log n)^4))).
3. Grouping the large-gcd exterior arcs G(n) by d = gcd(q, n) > n^(1/24) and
   applying additive_large_sieve from Type2MovingDiagonalMoment on dyadic
   denominator shells with enhanced spacing d / (2^(k+1))^2 yields O(n^(47/48) L^5)
   after summing over divisors d | n via divisorPower.
4. Combining the three bounds yields the uniform o(n) estimate across all
   D in [B n, D4 n].
-/

open Finset MeasureTheory Filter
open GoldbachTransitionSquare GoldbachBandExponent
open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux
open scoped Topology

namespace Conjectures.Goldbach.B22TerminalPrimeReduction_aux

noncomputable section

/-- Extended denominator cutoff with four logarithmic savings. -/
def extDenom4 (n : ℕ) : ℕ :=
  max (ceilingDenom n) ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^4)⌋₊

/-- Large-prime core weight on the B22 divisor band. -/
def coreWeight (n : ℕ) : ℕ → ℝ :=
  core n (cutoffU n) (cutoffL n) (cutoffB n)

/-- Trimmed large-prime core weight above the endpoint cutoff. -/
def primeInteriorWeight (n m : ℕ) : ℝ :=
  if endpointLimit n < m then coreWeight n m else 0

/-- Exterior arcs whose denominator shares a divisor larger than n^(1/24) with n. -/
def bigGcdArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a < q ∧
    Nat.Coprime a q ∧ (n : ℝ)^(1/24 : ℝ) < (q.gcd n : ℝ) ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-! ### Part 1: Sharpened L^2 energy bound for the large-prime core weight -/

private theorem lowMoebiusWeight_eq_neg_shortSieve {m : ℕ} (U : ℕ) (hm : 1 < m) :
    lowMoebiusWeight U m = -shortSieve U m := by
  have hne : m ≠ 1 := by omega
  have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hne]
  have hzr : (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 0 := by
    exact_mod_cast hz
  have hpart := sum_filter_add_sum_filter_not m.divisors (fun d => U < d)
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  simp only [not_lt] at hpart
  have heqs : m.divisors.filter (fun d => d ≤ U) = (Icc 1 U).filter (fun d => d ∣ m) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hU⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hU⟩, hd⟩
    · rintro ⟨⟨_, hU⟩, hd⟩
      exact ⟨⟨hd, by omega⟩, hU⟩
  rw [heqs, hzr] at hpart
  apply eq_neg_iff_add_eq_zero.mpr
  change lowMoebiusWeight U m +
    ∑ d ∈ Icc 1 U, (if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) = 0
  rw [← sum_filter]
  exact hpart

private theorem sq_sum_eq_sum_sq_of_unique_ne_zero {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ)
    (huniq : ∀ a ∈ s, ∀ b ∈ s, f a ≠ 0 → f b ≠ 0 → a = b) :
    (∑ a ∈ s, f a)^2 = ∑ a ∈ s, (f a)^2 := by
  by_cases hex : ∃ a ∈ s, f a ≠ 0
  · obtain ⟨a₀, ha₀, hf₀⟩ := hex
    have h1 : (∑ a ∈ s, f a) = f a₀ :=
      Finset.sum_eq_single a₀ (fun b hb hne => by
        by_contra hfb
        exact hne (huniq b hb a₀ ha₀ hfb hf₀)) (fun h => (h ha₀).elim)
    have h2 : (∑ a ∈ s, (f a)^2) = (f a₀)^2 :=
      Finset.sum_eq_single a₀ (fun b hb hne => by
        have : f b = 0 := by
          by_contra hfb
          exact hne (huniq b hb a₀ ha₀ hfb hf₀)
        simp [this]) (fun h => (h ha₀).elim)
    rw [h1, h2]
  · push Not at hex
    have h1 : (∑ a ∈ s, f a) = 0 := Finset.sum_eq_zero hex
    have h2 : (∑ a ∈ s, (f a)^2) = 0 := Finset.sum_eq_zero fun a ha => by simp [hex a ha]
    rw [h1, h2, zero_pow (by norm_num)]

private theorem coreWeight_sq_eq {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (coreWeight n m)^2 =
      ∑ a ∈ m.divisors.filter (fun a => cutoffL n < a ∧ a ≤ cutoffB n ∧ cutoffU n < m / a),
        (lowMoebiusWeight (cutoffU n) a * largePrimeWeight n (m / a))^2 := by
  change (∑ a ∈ m.divisors.filter (fun a => cutoffL n < a ∧ a ≤ cutoffB n ∧ cutoffU n < m / a),
    lowMoebiusWeight (cutoffU n) a * largePrimeWeight n (m / a))^2 = _
  apply sq_sum_eq_sum_sq_of_unique_ne_zero
  intro a ha b hb hfa hfb
  have had : a ∣ m := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
  have hbd : b ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hb).1).1
  have hla : largePrimeWeight n (m / a) ≠ 0 := right_ne_zero_of_mul hfa
  have hlb : largePrimeWeight n (m / b) ≠ 0 := right_ne_zero_of_mul hfb
  unfold largePrimeWeight primeWeight at hla hlb
  have hpa : n.sqrt < m / a ∧ (m / a).Prime := by
    by_contra h
    have h0 : (if n.sqrt < m / a then if (m / a).Prime then Real.log (m / a : ℕ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact (h ⟨h1, h2⟩).elim
      · rfl
      · rfl
    exact hla h0
  have hpb : n.sqrt < m / b ∧ (m / b).Prime := by
    by_contra h
    have h0 : (if n.sqrt < m / b then if (m / b).Prime then Real.log (m / b : ℕ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact (h ⟨h1, h2⟩).elim
      · rfl
      · rfl
    exact hlb h0
  exact unique_large_prime_cofactor hm hmn had hbd hpa.2 hpb.2 hpa.1 hpb.1

private theorem prime_log_sq_sum_le {n N a : ℕ} (hn : 1 ≤ n) (hNn : N ≤ n) (ha : 1 ≤ a) :
    (∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, (Real.log (q : ℝ))^2) ≤
      2 * (N : ℝ) * logScale n / (a : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'
  have hL : Real.log (n : ℝ) ≤ logScale n := by unfold logScale; linarith
  have hsum1 : (∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, (Real.log (q : ℝ))^2) ≤
      Real.log (n : ℝ) * ∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, Real.log (q : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hqI := mem_Icc.mp (mem_filter.mp hq).1
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqI.1
    have hqn : (q : ℝ) ≤ n := by
      exact_mod_cast (hqI.2.trans ((Nat.div_le_self N a).trans hNn))
    have hqlog : Real.log (q : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hqn
    rw [sq]
    exact mul_le_mul_of_nonneg_right hqlog (Real.log_nonneg hq1)
  have htheta : (∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, Real.log (q : ℝ)) ≤
      Chebyshev.theta ((N / a : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Finset.sum_filter]
    have heq : (Icc 1 (N / a)) = Finset.Ioc 0 (N / a) := by
      ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [heq, ← Finset.sum_filter]
  have hth4 := Chebyshev.theta_le_log4_mul_x (x := ((N / a : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    exact Nat.cast_div_le
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have htheta2 : (∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, Real.log (q : ℝ)) ≤
      2 * ((N : ℝ) / (a : ℝ)) := by
    calc
      _ ≤ Real.log 4 * ((N / a : ℕ) : ℝ) := htheta.trans hth4
      _ ≤ 2 * ((N / a : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _)
      _ ≤ 2 * ((N : ℝ) / (a : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
  calc
    _ ≤ Real.log (n : ℝ) * (2 * ((N : ℝ) / (a : ℝ))) :=
      hsum1.trans (mul_le_mul_of_nonneg_left htheta2 hlog_nonneg)
    _ ≤ logScale n * (2 * ((N : ℝ) / (a : ℝ))) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 2 * (N : ℝ) * logScale n / (a : ℝ) := by ring

private theorem lowMoebius_harmonic_bound {n : ℕ} (hn : 256 ≤ n) :
    (∑ a ∈ Ioc (cutoffL n) (cutoffB n),
      (lowMoebiusWeight (cutoffU n) a)^2 / (a : ℝ)) ≤ 18 * (logScale n)^2 := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnr
  have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hLpos : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one hn1)
  have hroot8 : (2 : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) h256 (by norm_num : (0 : ℝ) ≤ 1/8)
    have h2 : (256 : ℝ)^(1/8 : ℝ) = 2 := by
      rw [show (256 : ℝ) = 2^(8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hroot_sq : 2 * (n : ℝ)^(1/8 : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := by
    have hmul : (n : ℝ)^(1/8 : ℝ) * (n : ℝ)^(1/8 : ℝ) = (n : ℝ)^(1/4 : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hroot8 (by positivity)
  have hU_sq : ((cutoffU n : ℕ) : ℝ)^2 ≤ (n : ℝ)^(1/8 : ℝ) := by
    have hU : (cutoffU n : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (by positivity)
    calc
      ((cutoffU n : ℕ) : ℝ)^2 ≤ ((n : ℝ)^(1/16 : ℝ))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hU 2
      _ = (n : ℝ)^(1/8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hL4 : (4 : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := by linarith
  have hA1 : 1 ≤ cutoffL n := by
    unfold cutoffL
    exact (Nat.one_le_floor_iff _).mpr (by linarith)
  have hU_le_n : (cutoffU n : ℝ) ≤ n := by
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hnr (by norm_num : (1/16 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hlogU : 1 + Real.log (cutoffU n : ℝ) ≤ logScale n := by
    unfold logScale
    have hU1 : 1 ≤ cutoffU n := by
      unfold cutoffU
      exact (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnr (by norm_num))
    exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast (show 0 < cutoffU n by omega)) hU_le_n)
  let S := Ioc (cutoffL n) (cutoffB n)
  let K := (range (Nat.log 2 (cutoffB n) + 1)).filter (fun k => cutoffL n < 2^(k + 1))
  have hmaps : ∀ a ∈ S, Nat.log 2 a ∈ K := by
    intro a ha
    have haI := mem_Ioc.mp ha
    have ha1 : 0 < a := by omega
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right haI.2)), ?_⟩
    exact haI.1.trans (Nat.lt_pow_succ_log_self (by decide) a)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock (k : ℕ) (hk : k ∈ K) :
      (∑ a ∈ S.filter (fun a => Nat.log 2 a = k),
        (lowMoebiusWeight (cutoffU n) a)^2 / (a : ℝ)) ≤ 9 * logScale n := by
    have hkgt : cutoffL n < 2^(k + 1) := (mem_filter.mp hk).2
    have h2kpos : (0 : ℝ) < (2 : ℝ)^k := by positivity
    have hU_le_2k : ((cutoffU n : ℕ) : ℝ)^2 ≤ (2 : ℝ)^k := by
      have hfl : (n : ℝ)^(1/4 : ℝ) < (cutoffL n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hhk : (cutoffL n : ℝ) + 1 ≤ (2^(k + 1) : ℕ) := by exact_mod_cast hkgt
      have hpow2 : ((2^(k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ)^k := by
        push_cast; rw [pow_succ]; ring
      linarith
    have hsub : S.filter (fun a => Nat.log 2 a = k) ⊆ Icc 1 (2^(k + 1)) := by
      intro a ha
      obtain ⟨haS, halog⟩ := mem_filter.mp ha
      have haI := mem_Ioc.mp haS
      have hlt : a < 2^(k + 1) := by
        rw [← halog]
        exact Nat.lt_pow_succ_log_self (by decide) a
      exact mem_Icc.mpr ⟨by omega, hlt.le⟩
    calc
      _ ≤ ∑ a ∈ S.filter (fun a => Nat.log 2 a = k),
            (shortSieve (cutoffU n) a)^2 / (2 : ℝ)^k := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haS, halog⟩ := mem_filter.mp ha
        have haI := mem_Ioc.mp haS
        have ha_gt1 : 1 < a := by omega
        rw [lowMoebiusWeight_eq_neg_shortSieve (cutoffU n) ha_gt1, neg_sq]
        have h2ka : 2^k ≤ a := by
          rw [← halog]
          exact Nat.pow_log_le_self 2 (by omega)
        exact div_le_div_of_nonneg_left (sq_nonneg _) h2kpos (by exact_mod_cast h2ka)
      _ ≤ ∑ a ∈ Icc 1 (2^(k + 1)), (shortSieve (cutoffU n) a)^2 / (2 : ℝ)^k := by
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (∑ a ∈ Icc 1 (2^(k + 1)), (shortSieve (cutoffU n) a)^2) / (2 : ℝ)^k := by
        rw [sum_div]
      _ ≤ (4 * ((2^(k + 1) : ℕ) : ℝ) * (1 + Real.log (cutoffU n : ℝ)) +
            ((cutoffU n : ℕ) : ℝ)^2) / (2 : ℝ)^k := by
        exact div_le_div_of_nonneg_right (shortSieve_l2 (2^(k + 1)) (cutoffU n)) h2kpos.le
      _ ≤ (4 * (2 * (2 : ℝ)^k) * logScale n + (2 : ℝ)^k) / (2 : ℝ)^k := by
        apply div_le_div_of_nonneg_right _ h2kpos.le
        have hpow2 : ((2^(k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ)^k := by
          push_cast; rw [pow_succ]; ring
        rw [hpow2]
        have hmul := mul_le_mul_of_nonneg_left hlogU (show (0 : ℝ) ≤ 4 * (2 * (2 : ℝ)^k) by positivity)
        linarith
      _ = 8 * logScale n + 1 := by field_simp [h2kpos.ne']; ring
      _ ≤ 9 * logScale n := by linarith [logScale_ge_one hn1]
  have hKcard : (K.card : ℝ) ≤ 2 * logScale n := by
    have h1 : K.card ≤ Nat.log 2 (cutoffB n) + 1 :=
      (card_filter_le _ _).trans_eq (card_range _)
    have hB_le_n : cutoffB n ≤ n := by
      have : (cutoffB n : ℝ) ≤ n :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hnr (by norm_num : (1/3 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _))
      exact_mod_cast this
    have hlog2 : (Nat.log 2 (cutoffB n) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hraw := Real.natLog_le_logb (cutoffB n) 2
      rw [Real.logb] at hraw
      have hltwo : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpos2 : 0 < Real.log 2 := by linarith
      have hmul := (le_div_iff₀ hpos2).mp hraw
      have hB1 : 1 ≤ cutoffB n :=
        (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnr (by norm_num))
      have hlogB : Real.log (cutoffB n : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < cutoffB n by omega)) (by exact_mod_cast hB_le_n)
      have hfac := mul_le_mul_of_nonneg_left hltwo (Nat.cast_nonneg (Nat.log 2 (cutoffB n)) : (0 : ℝ) ≤ _)
      linarith
    have hcast : (K.card : ℝ) ≤ (Nat.log 2 (cutoffB n) : ℝ) + 1 := by exact_mod_cast h1
    unfold logScale
    linarith
  calc
    _ ≤ ∑ _k ∈ K, (9 * logScale n) := sum_le_sum hblock
    _ = (K.card : ℝ) * (9 * logScale n) := by simp
    _ ≤ (2 * logScale n) * (9 * logScale n) :=
      mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = 18 * (logScale n)^2 := by ring

/-- Sharpened L^2 initial-segment energy for coreWeight: O(N * (1 + log n)^3) for every N <= n. -/
theorem coreWeight_prefix_energy {n N : ℕ} (hn : 256 ≤ n) (hNn : N ≤ n) :
    (∑ m ∈ range (N + 1), (coreWeight n m)^2) ≤ 36 * (N : ℝ) * (logScale n)^3 := by
  have hn1 : 1 ≤ n := by omega
  let A := Ioc (cutoffL n) (cutoffB n)
  let pairs := A.sigma fun a => (Icc 1 (N / a)).filter Nat.Prime
  let F (m : ℕ) := m.divisors.filter (fun a => cutoffL n < a ∧ a ≤ cutoffB n ∧ cutoffU n < m / a)
  let dom := (Icc 1 N).sigma fun m => (F m).filter (fun a => largePrimeWeight n (m / a) ≠ 0)
  have hsum_eq : (∑ m ∈ range (N + 1), (coreWeight n m)^2) =
      ∑ i ∈ dom, (lowMoebiusWeight (cutoffU n) i.2 * Real.log ((i.1 / i.2 : ℕ) : ℝ))^2 := by
    have hzero : (coreWeight n 0)^2 = 0 := by simp [coreWeight, core, band]
    have hsplit : (∑ m ∈ range (N + 1), (coreWeight n m)^2) =
        ∑ m ∈ Icc 1 N, (coreWeight n m)^2 := by
      have hr : range (N + 1) = insert 0 (Icc 1 N) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), hzero, zero_add]
    rw [hsplit, Finset.sum_sigma]
    apply sum_congr rfl
    intro m hm
    have hmI := mem_Icc.mp hm
    rw [coreWeight_sq_eq hmI.1 (hmI.2.trans hNn)]
    symm
    calc
      _ = ∑ a ∈ (F m).filter (fun a => largePrimeWeight n (m / a) ≠ 0),
            (lowMoebiusWeight (cutoffU n) a * largePrimeWeight n (m / a))^2 := by
        apply sum_congr rfl
        intro a ha
        have hlp : largePrimeWeight n (m / a) ≠ 0 := (mem_filter.mp ha).2
        have hprime : n.sqrt < m / a ∧ (m / a).Prime := by
          unfold largePrimeWeight primeWeight at hlp
          by_contra h
          have h0 : (if n.sqrt < m / a then if (m / a).Prime then Real.log (m / a : ℕ) else 0 else 0) = 0 := by
            split_ifs with h1 h2
            · exact (h ⟨h1, h2⟩).elim
            · rfl
            · rfl
          exact hlp h0
        simp [largePrimeWeight, primeWeight, hprime.1, hprime.2]
      _ = ∑ a ∈ F m, (lowMoebiusWeight (cutoffU n) a * largePrimeWeight n (m / a))^2 := by
        apply sum_subset (filter_subset _ _)
        intro a ha hnot
        have hlp : largePrimeWeight n (m / a) = 0 := by
          by_contra hne
          exact hnot (mem_filter.mpr ⟨ha, hne⟩)
        simp [hlp]
  have hsum_le : (∑ i ∈ dom, (lowMoebiusWeight (cutoffU n) i.2 * Real.log ((i.1 / i.2 : ℕ) : ℝ))^2) ≤
      ∑ j ∈ pairs, (lowMoebiusWeight (cutoffU n) j.1 * Real.log (j.2 : ℝ))^2 := by
    let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun i => ⟨i.2, i.1 / i.2⟩
    have hmaps : ∀ i ∈ dom, φ i ∈ pairs := by
      intro i hi
      obtain ⟨hm, ha⟩ := mem_sigma.mp hi
      obtain ⟨haF, hlp⟩ := mem_filter.mp ha
      obtain ⟨hdiv, hL, hB, _⟩ := mem_filter.mp haF
      have hmI := mem_Icc.mp hm
      have hprime : (i.1 / i.2).Prime := by
        unfold largePrimeWeight primeWeight at hlp
        by_contra h
        have h0 : (if n.sqrt < i.1 / i.2 then if (i.1 / i.2).Prime then Real.log (i.1 / i.2 : ℕ) else 0 else 0) = 0 := by
          by_cases h1 : n.sqrt < i.1 / i.2 <;> simp [h1, h]
        exact hlp h0
      refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hL, hB⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, ?_⟩, hprime⟩⟩
      exact Nat.div_le_div_right hmI.2
    have hinj : ∀ i ∈ dom, ∀ j ∈ dom, φ i = φ j → i = j := by
      intro i hi j hj heq
      obtain ⟨_, ha⟩ := mem_sigma.mp hi
      obtain ⟨_, hb⟩ := mem_sigma.mp hj
      have hdivi : i.2 ∣ i.1 := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
      have hdivj : j.2 ∣ j.1 := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
      have h2 : i.2 = j.2 := congrArg Sigma.fst heq
      have hq : i.1 / i.2 = j.1 / j.2 := by
        have := congrArg Sigma.snd heq
        simpa [φ] using this
      have h1 : i.1 = j.1 := by
        calc
          i.1 = i.2 * (i.1 / i.2) := (Nat.mul_div_cancel' hdivi).symm
          _ = j.2 * (j.1 / j.2) := by rw [hq, h2]
          _ = j.1 := Nat.mul_div_cancel' hdivj
      cases i; cases j
      dsimp at h1 h2
      subst h1; subst h2; rfl
    calc
      _ = ∑ j ∈ dom.image φ, (lowMoebiusWeight (cutoffU n) j.1 * Real.log (j.2 : ℝ))^2 := by
        rw [Finset.sum_image (fun i hi j hj h => hinj i hi j hj h)]
      _ ≤ ∑ j ∈ pairs, (lowMoebiusWeight (cutoffU n) j.1 * Real.log (j.2 : ℝ))^2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact hmaps i hi
        · intro _ _ _; exact sq_nonneg _
  rw [hsum_eq]
  refine hsum_le.trans ?_
  rw [Finset.sum_sigma]
  calc
    _ = ∑ a ∈ A, (lowMoebiusWeight (cutoffU n) a)^2 *
          ∑ q ∈ (Icc 1 (N / a)).filter Nat.Prime, (Real.log (q : ℝ))^2 := by
      apply sum_congr rfl
      intro a _
      simp_rw [mul_pow, ← mul_sum]
    _ ≤ ∑ a ∈ A, (lowMoebiusWeight (cutoffU n) a)^2 *
          (2 * (N : ℝ) * logScale n / (a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      have ha1 : 1 ≤ a := by
        have := (mem_Ioc.mp ha).1
        omega
      exact mul_le_mul_of_nonneg_left (prime_log_sq_sum_le hn1 hNn ha1) (sq_nonneg _)
    _ = (2 * (N : ℝ) * logScale n) *
          ∑ a ∈ A, (lowMoebiusWeight (cutoffU n) a)^2 / (a : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ (2 * (N : ℝ) * logScale n) * (18 * (logScale n)^2) :=
      mul_le_mul_of_nonneg_left (lowMoebius_harmonic_bound hn)
        (by have := logScale_ge_one hn1; positivity)
    _ = 36 * (N : ℝ) * (logScale n)^3 := by ring

theorem coreWeight_energy {n : ℕ} (hn : 256 ≤ n) :
    (∑ m ∈ range (n + 1), (coreWeight n m)^2) ≤ 36 * (n : ℝ) * (logScale n)^3 :=
  coreWeight_prefix_energy hn le_rfl

theorem primeInteriorWeight_energy {n : ℕ} (hn : 256 ≤ n) :
    (∑ m ∈ range (n + 1), (primeInteriorWeight n m)^2) ≤ 36 * (n : ℝ) * (logScale n)^3 := by
  refine (sum_le_sum fun m _ => ?_).trans (coreWeight_energy hn)
  unfold primeInteriorWeight
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

theorem coreEndpointRemoval_bound (s : Set ℝ) (hs : MeasurableSet s) {n : ℕ} (hn : 256 ≤ n) :
    ‖pairIntegral s n (coreWeight n) (coreWeight n) -
      pairIntegral s n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
      90 * (n : ℝ) / (logScale n)^3 := by
  have hn1 : 1 ≤ n := by omega
  let L := logScale n
  have hL1 : 1 ≤ L := logScale_ge_one hn1
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  let T := endpointLimit n
  have hT_le : (T : ℝ) ≤ (n : ℝ) / L^12 := Nat.floor_le (by positivity)
  have hTnR : (T : ℝ) ≤ n := hT_le.trans (div_le_self (Nat.cast_nonneg n) (one_le_pow₀ hL1))
  have hTn : T ≤ n := by exact_mod_cast hTnR
  have hdiff : (∑ k ∈ range (n + 1), (coreWeight n k - primeInteriorWeight n k)^2) ≤
      36 * (n : ℝ) / L^9 := by
    have heq : (∑ k ∈ range (n + 1), (coreWeight n k - primeInteriorWeight n k)^2) =
        ∑ k ∈ range (T + 1), (coreWeight n k)^2 := by
      calc
        _ = ∑ k ∈ range (T + 1), (coreWeight n k - primeInteriorWeight n k)^2 := by
          symm
          apply sum_subset (range_mono (Nat.succ_le_succ hTn))
          intro k _ hk
          have hgt : endpointLimit n < k := by
            change T < k
            simpa only [mem_range, Nat.lt_succ_iff, not_le] using hk
          simp [primeInteriorWeight, hgt]
        _ = _ := by
          apply sum_congr rfl
          intro k hk
          have hle : ¬ endpointLimit n < k :=
            not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp hk))
          simp [primeInteriorWeight, hle]
    rw [heq]
    calc
      _ ≤ 36 * (T : ℝ) * L^3 := coreWeight_prefix_energy hn hTn
      _ ≤ 36 * ((n : ℝ) / L^12) * L^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by norm_num)) (by positivity)
      _ = 36 * (n : ℝ) / L^9 := by field_simp [hLp.ne']
  have hsum : (∑ k ∈ range (n + 1), (coreWeight n k + primeInteriorWeight n k)^2) ≤
      144 * (n : ℝ) * L^3 := by
    calc
      _ ≤ ∑ k ∈ range (n + 1), 4 * (coreWeight n k)^2 := by
        apply sum_le_sum
        intro k _
        unfold primeInteriorWeight
        split_ifs
        · rw [← two_mul, mul_pow]; norm_num
        · rw [add_zero]; nlinarith [sq_nonneg (coreWeight n k)]
      _ = 4 * ∑ k ∈ range (n + 1), (coreWeight n k)^2 := by rw [mul_sum]
      _ ≤ 4 * (36 * (n : ℝ) * L^3) :=
        mul_le_mul_of_nonneg_left (coreWeight_energy hn) (by norm_num)
      _ = 144 * (n : ℝ) * L^3 := by ring
  rw [pairIntegral_sub_squares s hs]
  apply (pairIntegral_le_energy s hs n _ _ (show (0 : ℝ) < L^6 by positivity)).trans
  calc
    _ ≤ (1/2 : ℝ) * (L^6 * (36 * (n : ℝ) / L^9) + (L^6)⁻¹ * (144 * (n : ℝ) * L^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left hdiff (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 90 * (n : ℝ) / L^3 := by field_simp [hLp.ne']; ring

/-! ### Part 2: Uniform extended denominator shell up to D4 -/

private theorem ceiling_bounds' {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^(5/12 : ℝ) / 2 ≤ (ceilingDenom n : ℝ) ∧
      (ceilingDenom n : ℝ) ≤ (n : ℝ)^(5/12 : ℝ) := by
  have hb : 1 ≤ ceilingDenom n :=
    ((Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))).trans
      (le_max_left ..)
  have hb' : (1 : ℝ) ≤ ceilingDenom n := by exact_mod_cast hb
  have hfloor : (⌊(n : ℝ)^(5/12 : ℝ)⌋₊ : ℝ) ≤ ceilingDenom n := by
    exact_mod_cast le_max_right (cutoffB n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊
  constructor
  · linarith [Nat.lt_floor_add_one ((n : ℝ)^(5/12 : ℝ))]
  · unfold ceilingDenom
    rw [Nat.cast_max]
    apply max_le _ (Nat.floor_le (by positivity))
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

private theorem height_budget' {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / (ceilingDenom n : ℝ) ≤
        8192 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 ∧
    (height n : ℝ) * (ceilingDenom n : ℝ) / n ≤
        4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by
  have hn1 : 1 ≤ n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hlower, hupper⟩ := ceiling_bounds' hn1
  have hheight := height_bound hn
  constructor
  · calc
      _ ≤ (4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) / ((n : ℝ)^(5/12 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hheight (by positivity) hlower
      _ = 8192 * ((n : ℝ)^(1/3 : ℝ) / (n : ℝ)^(5/12 : ℝ)) * (logScale n)^2 := by ring
      _ = _ := by rw [← Real.rpow_sub hpos]; norm_num
  · calc
      _ ≤ ((4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) * (n : ℝ)^(5/12 : ℝ)) / n := by gcongr
      _ = 4096 * ((n : ℝ)^((1/3 : ℝ) + 5/12) / (n : ℝ)^((1 : ℝ))) * (logScale n)^2 := by
        rw [Real.rpow_add hpos, Real.rpow_one]; ring
      _ = 4096 * (n : ℝ)^(-(1/4 : ℝ)) * (logScale n)^2 := by
        rw [← Real.rpow_sub hpos]; congr 2; norm_num
      _ ≤ 4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by
        have hle : (n : ℝ)^(-(1/4 : ℝ)) ≤ (n : ℝ)^(-(1/12 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
        gcongr

private theorem extDenom4_budget {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / n * (extDenom4 n : ℝ) ≤
      (height n : ℝ) * (ceilingDenom n : ℝ) / n + 1 / (logScale n)^4 := by
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one (by omega))
  let x := (n : ℝ) / ((height n : ℝ) * (logScale n)^4)
  have hx : 0 ≤ x := by positivity
  have hD : (extDenom4 n : ℝ) ≤ (ceilingDenom n : ℝ) + x := by
    change (max (ceilingDenom n) ⌊x⌋₊ : ℕ) ≤ ((ceilingDenom n : ℝ) + x)
    rw [Nat.cast_max]
    exact max_le (le_add_of_nonneg_right hx)
      ((Nat.floor_le hx).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  calc
    _ ≤ (height n : ℝ) / n * ((ceilingDenom n : ℝ) + x) := by gcongr
    _ = _ := by dsimp only [x]; field_simp [hH.ne', hn'.ne', hL.ne']

theorem core_shell_bound {n lo hi : ℕ} (hn : 256 ≤ n)
    (hlo : ceilingDenom n ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ extDenom4 n)
    {u : ℕ → ℝ} (hu : (∑ k ∈ range (n + 1), (u k)^2) ≤ 36 * (n : ℝ) * (logScale n)^3) :
    ‖pairIntegral (wide n hi (height n) \ wide n lo (height n)) n u u‖ ≤
      (n : ℝ) * (11796480 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 576 / logScale n) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB1 : 1 ≤ ceilingDenom n :=
    ((Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))).trans
      (le_max_left ..)
  have hlo1 : 1 ≤ lo := hB1.trans hlo
  have hBp : (0 : ℝ) < ceilingDenom n := by exact_mod_cast (show 0 < ceilingDenom n by omega)
  have hlop : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one hn1)
  have inner := denominator_shell_bound n (height n) lo hi (by omega) hlo1 horder u
  obtain ⟨hHB, hHBN⟩ := height_budget' hn2
  have hhi_cap : (height n : ℝ) / n * hi ≤
      4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 + 1 / (logScale n)^4 := by
    have h1 : (height n : ℝ) / n * hi ≤ (height n : ℝ) / n * extDenom4 n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (by positivity)
    exact (h1.trans (extDenom4_budget hn2)).trans (add_le_add hHBN le_rfl)
  have hpi : Real.pi * (n + 1 : ℕ) ≤ 8 * (n : ℝ) := by
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hs : 0 ≤ 2 * (Real.pi * (n + 1 : ℕ)) / (lo : ℝ) + 4 * (2 * (hi : ℝ) - lo) := by
    apply add_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    have : (lo : ℝ) ≤ hi := by exact_mod_cast horder
    linarith [Nat.cast_nonneg hi (α := ℝ)]
  have hdiv_lo : 2 * (Real.pi * (n + 1 : ℕ)) / (lo : ℝ) ≤ 16 * (n : ℝ) / (ceilingDenom n : ℝ) := by
    calc
      _ ≤ 16 * (n : ℝ) / (lo : ℝ) := by
        apply div_le_div_of_nonneg_right _ hlop.le
        linarith only [hpi]
      _ ≤ 16 * (n : ℝ) / (ceilingDenom n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hBp (by exact_mod_cast hlo)
  calc
    _ ≤ 2 * ((height n : ℝ) / n) * (∑ k ∈ range (n + 1), (u k)^2) *
        (2 * (Real.pi * (n + 1 : ℕ)) / lo + 4 * (2 * (hi : ℝ) - lo)) := inner
    _ ≤ 2 * ((height n : ℝ) / n) * (36 * (n : ℝ) * (logScale n)^3) *
        (16 * (n : ℝ) / (ceilingDenom n : ℝ) + 8 * (hi : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) _ hs (by positivity)
      apply add_le_add hdiv_lo
      linarith [Nat.cast_nonneg lo (α := ℝ)]
    _ = (n : ℝ) * (1152 * (logScale n)^3 * ((height n : ℝ) / ceilingDenom n) +
        576 * (logScale n)^3 * ((height n : ℝ) / n * hi)) := by
      field_simp [hBp.ne', hnp.ne']; ring
    _ ≤ (n : ℝ) * (1152 * (logScale n)^3 * (8192 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) +
        576 * (logScale n)^3 * (4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 + 1 / (logScale n)^4)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hHB (by positivity))
        (mul_le_mul_of_nonneg_left hhi_cap (by positivity))) (Nat.cast_nonneg n)
    _ = (n : ℝ) * (11796480 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 576 / logScale n) := by
      field_simp [hL.ne']; ring

private theorem logScale_pow_mul_rpow_tendsto (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (logScale n)^k * (n : ℝ)^(-α)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ((2 * (k : ℝ) / α + 2)^k) * (n : ℝ)^(-(α / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 * (k : ℝ) / α + 2)^k)).mul
        ((tendsto_rpow_neg_atTop (half_pos hα)).comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => by
    have : 0 ≤ logScale n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [logScale]
      · exact zero_le_one.trans (logScale_ge_one hn)
    positivity) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hnr
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
  · have hkp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hδ : 0 < α / (2 * (k : ℝ)) := by positivity
    have hlog := Real.log_le_rpow_div (x := (n : ℝ)) hnp.le hδ
    have h1 : 1 ≤ (n : ℝ)^(α / (2 * (k : ℝ))) := Real.one_le_rpow hnr hδ.le
    have hL : logScale n ≤ (2 * (k : ℝ) / α + 2) * (n : ℝ)^(α / (2 * (k : ℝ))) := by
      unfold logScale
      have heq : (n : ℝ)^(α / (2 * (k : ℝ))) / (α / (2 * (k : ℝ))) =
          (2 * (k : ℝ) / α) * (n : ℝ)^(α / (2 * (k : ℝ))) := by
        field_simp [hα.ne', hkp.ne']
      rw [heq] at hlog
      linarith
    have hpow : ((n : ℝ)^(α / (2 * (k : ℝ))))^k = (n : ℝ)^(α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]
      congr 1
      field_simp [hkp.ne']
    calc
      (logScale n)^k * (n : ℝ)^(-α)
          ≤ ((2 * (k : ℝ) / α + 2) * (n : ℝ)^(α / (2 * (k : ℝ))))^k * (n : ℝ)^(-α) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans (logScale_ge_one hn)) hL k) (by positivity)
      _ = (2 * (k : ℝ) / α + 2)^k * ((n : ℝ)^(α / 2) * (n : ℝ)^(-α)) := by
        rw [mul_pow, hpow, mul_assoc]
      _ = (2 * (k : ℝ) / α + 2)^k * (n : ℝ)^(-(α / 2)) := by
        rw [← Real.rpow_add hnp]; congr 2; ring

private theorem logScale_inv_tendsto :
    Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (𝓝 0) := by
  have hlog : Tendsto logScale atTop atTop :=
    tendsto_atTop_mono (fun n => by change Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ); linarith)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact hlog.inv_tendsto_atTop

theorem core_shell_small (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ lo hi : ℕ,
      ceilingDenom n ≤ lo → lo ≤ hi → hi ≤ extDenom4 n →
      ∀ u : ℕ → ℝ, (∑ k ∈ range (n + 1), (u k)^2) ≤ 36 * (n : ℝ) * (logScale n)^3 →
      ‖pairIntegral (wide n hi (height n) \ wide n lo (height n)) n u u‖ ≤ e * (n : ℝ) := by
  have h1 := (logScale_pow_mul_rpow_tendsto 5 (by norm_num : (0 : ℝ) < 1/12)).const_mul 11796480
  have h2 := logScale_inv_tendsto.const_mul 576
  have hlim : Tendsto (fun n : ℕ =>
      11796480 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 576 / logScale n) atTop (𝓝 0) := by
    have h := h1.add h2
    simp only [add_zero, mul_zero] at h
    exact h.congr fun n => by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 e he)
  refine ⟨max 256 N, fun n hn lo hi hlo horder hhi u hu => ?_⟩
  have hbound := core_shell_bound ((le_max_left 256 N).trans hn) hlo horder hhi hu
  have herr := (hN n ((le_max_right 256 N).trans hn)).le
  calc
    _ ≤ (n : ℝ) * (11796480 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 576 / logScale n) := hbound
    _ ≤ (n : ℝ) * e := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg n)
    _ = e * (n : ℝ) := mul_comm _ _

/-! ### Part 3: Enhanced-spacing integrated large sieve on bigGcdArcs -/

private theorem bigGcdArcs_measurable (n : ℕ) : MeasurableSet (bigGcdArcs n) := by
  unfold bigGcdArcs
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hcond : extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a < q ∧
      a.Coprime q ∧ (n : ℝ)^(1/24 : ℝ) < (q.gcd n : ℝ)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
    have heq : {t : ℝ | extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a < q ∧
        a.Coprime q ∧ (n : ℝ)^(1/24 : ℝ) < (q.gcd n : ℝ) ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))} =
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      exact ⟨fun ht => ht.2.2.2.2.2, fun ht => ⟨h1, h2, h3, h4, h5, ht⟩⟩
    rw [heq]
    exact measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|)
      (g := fun _ : ℝ => (height n : ℝ) / ((q : ℝ) * (n : ℝ))) (by fun_prop) measurable_const
  · have hemp : {t : ℝ | extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a < q ∧
        a.Coprime q ∧ (n : ℝ)^(1/24 : ℝ) < (q.gcd n : ℝ) ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, h3, h4, h5, _⟩
      exact hcond ⟨h1, h2, h3, h4, h5⟩
    rw [hemp]
    exact MeasurableSet.empty

private def divSamples (d lo hi : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Icc lo hi).filter (fun q => d ∣ q)).sigma fun q => (range q).filter fun a => a.Coprime q

private def divCenter (i : Σ _ : ℕ, ℕ) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

private theorem divCenter_inj {d lo hi : ℕ} (hlo : 1 ≤ lo) :
    Set.InjOn divCenter (divSamples d lo hi : Set (Σ _ : ℕ, ℕ)) := by
  intro i hi' j hj' heq
  obtain ⟨hi1, hi2⟩ := mem_sigma.mp hi'
  obtain ⟨hj1, hj2⟩ := mem_sigma.mp hj'
  have hi_pos : 0 < i.1 := by have := (mem_Icc.mp (mem_filter.mp hi1).1).1; omega
  have hj_pos : 0 < j.1 := by have := (mem_Icc.mp (mem_filter.mp hj1).1).1; omega
  have hcop_i : i.2.Coprime i.1 := (mem_filter.mp hi2).2
  have hcop_j : j.2.Coprime j.1 := (mem_filter.mp hj2).2
  have hi_r : (i.1 : ℝ) ≠ 0 := by exact_mod_cast hi_pos.ne'
  have hj_r : (j.1 : ℝ) ≠ 0 := by exact_mod_cast hj_pos.ne'
  have hcrossR : (i.2 : ℝ) * (j.1 : ℝ) = (j.2 : ℝ) * (i.1 : ℝ) := by
    unfold divCenter at heq
    exact (div_eq_div_iff hi_r hj_r).mp heq
  have hcross : i.2 * j.1 = j.2 * i.1 := by exact_mod_cast hcrossR
  have hdvd1 : i.1 ∣ j.1 := by
    have h : i.1 ∣ i.2 * j.1 := ⟨j.2, by linarith⟩
    exact (hcop_i.symm).dvd_of_dvd_mul_left h
  have hdvd2 : j.1 ∣ i.1 := by
    have h : j.1 ∣ j.2 * i.1 := ⟨i.2, by linarith⟩
    exact (hcop_j.symm).dvd_of_dvd_mul_left h
  have hq : i.1 = j.1 := Nat.dvd_antisymm hdvd1 hdvd2
  have ha : i.2 = j.2 := Nat.eq_of_mul_eq_mul_right hi_pos (by simpa [hq] using hcross)
  cases i; cases j
  dsimp at hq ha
  subst hq; subst ha; rfl

private theorem divCenter_sep {d lo hi : ℕ} (hd : 0 < d) (hlo : 1 ≤ lo) :
    ((divSamples d lo hi).image divCenter : Set ℝ).Pairwise
      (fun x y => (d : ℝ) / (hi : ℝ)^2 ≤ |x - y|) := by
  intro x hx y hy hxy
  obtain ⟨i, hi', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j, hj', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨hi1, _⟩ := mem_sigma.mp hi'
  obtain ⟨hj1, _⟩ := mem_sigma.mp hj'
  obtain ⟨hiI, hdi⟩ := mem_filter.mp hi1
  obtain ⟨hjI, hdj⟩ := mem_filter.mp hj1
  have hi_pos : 0 < i.1 := by have := (mem_Icc.mp hiI).1; omega
  have hj_pos : 0 < j.1 := by have := (mem_Icc.mp hjI).1; omega
  have hi_hi : i.1 ≤ hi := (mem_Icc.mp hiI).2
  have hj_hi : j.1 ≤ hi := (mem_Icc.mp hjI).2
  obtain ⟨r1, hr1⟩ := hdi
  obtain ⟨r2, hr2⟩ := hdj
  have hr1_pos : 0 < r1 := by nlinarith
  have hr2_pos : 0 < r2 := by nlinarith
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd
  have hr1_r : (0 : ℝ) < r1 := by exact_mod_cast hr1_pos
  have hr2_r : (0 : ℝ) < r2 := by exact_mod_cast hr2_pos
  have hdiff : divCenter i - divCenter j =
      (((i.2 : ℤ) * (r2 : ℤ) - (j.2 : ℤ) * (r1 : ℤ) : ℤ) : ℝ) / ((d : ℝ) * (r1 : ℝ) * (r2 : ℝ)) := by
    unfold divCenter
    have hi_c : (i.1 : ℝ) = (d : ℝ) * (r1 : ℝ) := by exact_mod_cast hr1
    have hj_c : (j.1 : ℝ) = (d : ℝ) * (r2 : ℝ) := by exact_mod_cast hr2
    rw [hi_c, hj_c]
    push_cast
    field_simp [hd_r.ne', hr1_r.ne', hr2_r.ne']
  have hnum_ne : (i.2 : ℤ) * (r2 : ℤ) - (j.2 : ℤ) * (r1 : ℤ) ≠ 0 := by
    intro h0
    apply hxy
    have hsub : divCenter i - divCenter j = 0 := by rw [hdiff, h0]; simp
    exact sub_eq_zero.mp hsub
  have hnum_ge : (1 : ℝ) ≤ |(((i.2 : ℤ) * (r2 : ℤ) - (j.2 : ℤ) * (r1 : ℤ) : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(i.2 : ℤ) * (r2 : ℤ) - (j.2 : ℤ) * (r1 : ℤ)| :=
      Int.one_le_abs hnum_ne
    exact_mod_cast h1
  have hden_le : (d : ℝ) * (r1 : ℝ) * (r2 : ℝ) ≤ (hi : ℝ)^2 / (d : ℝ) := by
    rw [le_div_iff₀ hd_r]
    have h1 : (d : ℝ) * (r1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (hr1 ▸ hi_hi)
    have h2 : (d : ℝ) * (r2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (hr2 ▸ hj_hi)
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) * (r1 : ℝ) * (r2 : ℝ))]
  calc
    (d : ℝ) / (hi : ℝ)^2 = 1 / ((hi : ℝ)^2 / (d : ℝ)) := by
      have hhi_pos : (0 : ℝ) < hi := by exact_mod_cast (show 0 < hi by omega)
      field_simp [hd_r.ne', hhi_pos.ne']
    _ ≤ 1 / ((d : ℝ) * (r1 : ℝ) * (r2 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (by positivity)

private theorem fourierSum_eq_mode_sum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    fourierSum n u t = ∑ j ∈ range (n + 1), (u j : ℂ) * DyadicMixedB4Fourier.mode (j : ℤ) t := by
  unfold fourierSum phase DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency
  apply sum_congr rfl
  intro j _
  congr 2
  push_cast
  ring

private theorem div_translated_large_sieve {n d lo hi : ℕ} (hd : 0 < d) (hlo : 1 ≤ lo)
    (u : ℕ → ℝ) (t : ℝ) :
    (∑ i ∈ divSamples d lo hi, ‖fourierSum n u (divCenter i + t)‖^2) ≤
      (3 * (hi : ℝ)^2 / (d : ℝ) + 6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ∑ k ∈ range (n + 1), (u k)^2 := by
  by_cases hle : d ≤ hi
  · let points := (divSamples d lo hi).image divCenter
    let rad : ℝ := (d : ℝ) / (2 * (hi : ℝ)^2)
    have hhi_pos : (0 : ℝ) < hi := by exact_mod_cast (show 0 < hi by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hrad_pos : 0 < rad := by dsimp [rad]; positivity
    have hrad_le : rad ≤ 1 := by
      dsimp [rad]
      rw [div_le_one (by positivity)]
      have h1 : (d : ℝ) ≤ hi := by exact_mod_cast hle
      have h2 : (1 : ℝ) ≤ hi := by exact_mod_cast (show 1 ≤ hi by omega)
      nlinarith
    have hunit : (points : Set ℝ) ⊆ Set.Icc 0 1 := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨hi1, hi2⟩ := mem_sigma.mp hi'
      have hi_pos : (0 : ℝ) < i.1 := by
        have := (mem_Icc.mp (mem_filter.mp hi1).1).1
        exact_mod_cast (show 0 < i.1 by omega)
      have ha_lt : i.2 < i.1 := mem_range.mp (mem_filter.mp hi2).1
      exact ⟨div_nonneg (Nat.cast_nonneg _) hi_pos.le,
        (div_le_one hi_pos).mpr (by exact_mod_cast ha_lt.le)⟩
    have hsep : (points : Set ℝ).Pairwise (fun x y => 2 * rad ≤ |x - y|) := by
      have h2r : 2 * rad = (d : ℝ) / (hi : ℝ)^2 := by dsimp [rad]; field_simp [hhi_pos.ne']
      rw [h2r]
      exact divCenter_sep hd hlo
    let coeff (k : ℕ) : ℂ := (u k : ℂ) * DyadicMixedB4Fourier.mode (k : ℤ) t
    have hshift (x : ℝ) : fourierSum n u (x + t) =
        ∑ k ∈ range (n + 1), coeff k * DyadicMixedB4Fourier.mode (k : ℤ) x := by
      rw [fourierSum_eq_mode_sum]
      apply sum_congr rfl
      intro k _
      dsimp only [coeff, DyadicMixedB4Fourier.mode]
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    have hcoeff_norm (k : ℕ) : ‖coeff k‖^2 = (u k)^2 := by
      dsimp only [coeff, DyadicMixedB4Fourier.mode, DyadicMixedB4Fourier.frequency]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))‖ = 1 := by
        have heq : ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) =
            ((((k : ℝ) * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one, sq_abs]
    have hsum_img : (∑ i ∈ divSamples d lo hi, ‖fourierSum n u (divCenter i + t)‖^2) =
        ∑ x ∈ points, ‖∑ k ∈ range (n + 1), coeff k * DyadicMixedB4Fourier.mode (k : ℤ) x‖^2 := by
      rw [Finset.sum_image (divCenter_inj hlo)]
      apply sum_congr rfl
      intro i _
      rw [hshift]
    rw [hsum_img]
    have hls := DyadicMixedB4Fourier.additive_large_sieve (n + 1) coeff points
      hrad_pos hrad_le hunit hsep
    refine hls.trans_eq ?_
    simp_rw [hcoeff_norm]
    congr 1
    dsimp only [rad]
    field_simp [hd_pos.ne', hhi_pos.ne']
  · have hemp : divSamples d lo hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi'
      obtain ⟨hi1, _⟩ := mem_sigma.mp hi'
      obtain ⟨hiI, hdi⟩ := mem_filter.mp hi1
      have hi_pos : 0 < i.1 := by have := (mem_Icc.mp hiI).1; omega
      have hdi_le : d ≤ i.1 := Nat.le_of_dvd hi_pos hdi
      have hi_hi : i.1 ≤ hi := (mem_Icc.mp hiI).2
      omega
    rw [hemp, sum_empty]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), (u k)^2 := sum_nonneg fun _ _ => sq_nonneg _
    positivity

private theorem div_window_energy {n d lo hi : ℕ} (hd : 0 < d) (hlo : 1 ≤ lo)
    (u : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (s : Set ℝ) (hs : MeasurableSet s) (hunit : s ⊆ Set.Icc 0 1)
    (cover : ∀ x ∈ s, ∃ i ∈ divSamples d lo hi, |x - divCenter i| ≤ r) :
    (∫ x in s, ‖fourierSum n u x‖^2) ≤
      2 * r * (3 * (hi : ℝ)^2 / (d : ℝ) + 6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ∑ k ∈ range (n + 1), (u k)^2 := by
  let g (x : ℝ) := ‖fourierSum n u x‖^2
  let cells (i : Σ _ : ℕ, ℕ) := Set.Icc (divCenter i - r) (divCenter i + r)
  let grid := divSamples d lo hi
  have hg : Continuous g := (continuous_fourierSum n u).norm.pow 2
  have hnonneg (x : ℝ) : 0 ≤ g x := sq_nonneg _
  have hc (i) : MeasurableSet (cells i) := measurableSet_Icc
  have intcell (i) : Integrable ((cells i).indicator g) :=
    (hg.continuousOn.integrableOn_Icc).integrable_indicator (hc i)
  have hi_int : IntegrableOn g s := hg.continuousOn.integrableOn_Icc.mono_set hunit
  have mass : (∫ x in s, g x) ≤ ∑ i ∈ grid, ∫ x in cells i, g x := by
    have eqsum : (∑ i ∈ grid, ∫ x in cells i, g x) =
        ∫ x, ∑ i ∈ grid, (cells i).indicator g x := by
      rw [integral_finsetSum grid (fun i _ => intcell i)]
      exact sum_congr rfl fun i _ => (integral_indicator (hc i)).symm
    rw [← integral_indicator hs, eqsum]
    apply integral_mono (hi_int.integrable_indicator hs)
      (integrable_finsetSum _ (fun i _ => intcell i))
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨i, hidx, hdist⟩ := cover x hx
      obtain ⟨hleft, hright⟩ := abs_le.mp hdist
      have hw : x ∈ cells i := ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hx]
      calc
        g x = (cells i).indicator g x := (Set.indicator_of_mem hw _).symm
        _ ≤ _ := single_le_sum (s := grid) (f := fun j => (cells j).indicator g x)
          (fun j _ => Set.indicator_nonneg (fun t _ => hnonneg t) x) hidx
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hnonneg _) _
  have shift (i : Σ _ : ℕ, ℕ) :
      (∫ x in cells i, g x) = ∫ t in -r..r, g (divCenter i + t) := by
    change (∫ x in Set.Icc (divCenter i - r) (divCenter i + r), g x) = _
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : divCenter i - r ≤ divCenter i + r)]
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left g (divCenter i) (a := -r) (b := r)).symm
  have cg (i : Σ _ : ℕ, ℕ) : Continuous (fun t => g (divCenter i + t)) :=
    hg.comp (continuous_const.add continuous_id)
  simp_rw [shift] at mass
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (cg i).intervalIntegrable (-r) r)] at mass
  refine mass.trans ?_
  let budget := (3 * (hi : ℝ)^2 / (d : ℝ) + 6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
      ∑ k ∈ range (n + 1), (u k)^2
  have bound := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hr)
    ((continuous_finsetSum grid (fun i _ => cg i)).intervalIntegrable (-r) r)
    (intervalIntegrable_const (c := budget))
    (fun t _ => div_translated_large_sieve hd hlo u t)
  refine bound.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [budget]
  ring

private theorem sum_pow_two_le (a b : ℕ) :
    (∑ k ∈ Icc a b, (2 : ℝ)^k) ≤ 2 * (2 : ℝ)^b := by
  have hsub : Icc a b ⊆ range (b + 1) := by
    intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  have h1 : (∑ k ∈ Icc a b, (2 : ℝ)^k) ≤ ∑ k ∈ range (b + 1), (2 : ℝ)^k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine h1.trans ?_
  have hgeom : (∑ k ∈ range (b + 1), (2 : ℝ)^k) = (2 : ℝ)^(b + 1) - 1 := by
    have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (b + 1)
    linarith
  rw [hgeom, pow_succ]
  linarith

private theorem sum_inv_pow_two_le (a b : ℕ) :
    (∑ k ∈ Icc a b, ((2 : ℝ)^k)⁻¹) ≤ 2 * ((2 : ℝ)^a)⁻¹ := by
  by_cases hab : a ≤ b
  · have heq : (∑ k ∈ Icc a b, ((2 : ℝ)^k)⁻¹) =
        ((2 : ℝ)^a)⁻¹ * ∑ j ∈ range (b + 1 - a), ((1/2 : ℝ)^j) := by
      rw [mul_sum]
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        have hI := mem_Icc.mp hk
        exact mem_range.mpr (by omega)
      · intro k1 hk1 k2 hk2 h
        have h1 := (mem_Icc.mp hk1).1
        have h2 := (mem_Icc.mp hk2).1
        omega
      · intro j hj
        have hj' := mem_range.mp hj
        exact ⟨a + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have h1 := (mem_Icc.mp hk).1
        have hk_eq : (2 : ℝ)^k = (2 : ℝ)^a * (2 : ℝ)^(k - a) := by
          rw [← pow_add, Nat.add_sub_of_le h1]
        rw [hk_eq, mul_inv, one_div, inv_pow]
    rw [heq]
    have hgeom : (∑ j ∈ range (b + 1 - a), (1/2 : ℝ)^j) ≤ 2 := by
      have h := geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1) (b + 1 - a)
      have hnn : (0 : ℝ) ≤ (1/2 : ℝ)^(b + 1 - a) := by positivity
      have hdiv : ((1/2 : ℝ)^(b + 1 - a) - 1) / (1/2 - 1) = 2 - 2 * (1/2 : ℝ)^(b + 1 - a) := by ring
      linarith
    calc
      ((2 : ℝ)^a)⁻¹ * ∑ j ∈ range (b + 1 - a), (1/2 : ℝ)^j ≤ ((2 : ℝ)^a)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * ((2 : ℝ)^a)⁻¹ := mul_comm _ _
  · have hemp : Icc a b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have := mem_Icc.mp hk
      omega
    rw [hemp, sum_empty]
    positivity

private def gcdLayer (n d k : ℕ) : Set ℝ :=
  {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ q a : ℕ,
    2^k ≤ q ∧ q ≤ 2^(k + 1) ∧ d ∣ q ∧ a < q ∧ a.Coprime q ∧
    |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))}

private theorem gcdLayer_measurable (n d k : ℕ) : MeasurableSet (gcdLayer n d k) := by
  unfold gcdLayer
  change MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩ {x : ℝ | ∃ q a : ℕ,
    2^k ≤ q ∧ q ≤ 2^(k + 1) ∧ d ∣ q ∧ a < q ∧ a.Coprime q ∧
    |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))})
  refine measurableSet_Ioc.inter ?_
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hcond : 2^k ≤ q ∧ q ≤ 2^(k + 1) ∧ d ∣ q ∧ a < q ∧ a.Coprime q
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
    have heq : {x : ℝ | 2^k ≤ q ∧ q ≤ 2^(k + 1) ∧ d ∣ q ∧ a < q ∧ a.Coprime q ∧
        |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))} =
        {x : ℝ | |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))} := by
      ext x
      exact ⟨fun hx => hx.2.2.2.2.2, fun hx => ⟨h1, h2, h3, h4, h5, hx⟩⟩
    rw [heq]
    exact measurableSet_le (f := fun x : ℝ => |x - (a : ℝ) / (q : ℝ)|)
      (g := fun _ : ℝ => (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))) (by fun_prop) measurable_const
  · have hemp : {x : ℝ | 2^k ≤ q ∧ q ≤ 2^(k + 1) ∧ d ∣ q ∧ a < q ∧ a.Coprime q ∧
        |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ))} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, h3, h4, h5, _⟩
      exact hcond ⟨h1, h2, h3, h4, h5⟩
    rw [hemp]
    exact MeasurableSet.empty

theorem bigGcdArcs_pairIntegral_bound {n : ℕ} (hn : 256 ≤ n) (u : ℕ → ℝ)
    (hu : (∑ k ∈ range (n + 1), (u k)^2) ≤ 36 * (n : ℝ) * (logScale n)^3)
    (s : Set ℝ) (hs : MeasurableSet s) (hsG : s ⊆ bigGcdArcs n) :
    ‖pairIntegral s n u u‖ ≤
      (n.divisors.card : ℝ) * (72 * (n : ℝ) * (logScale n)^3) *
        (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
         3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHpos : (0 : ℝ) < height n := by exact_mod_cast height_pos hn2
  let Dbig := n.divisors.filter (fun d : ℕ => (n : ℝ)^(1/24 : ℝ) < (d : ℝ))
  let k0 := Nat.log 2 (extendedDenom n)
  let k1 := Nat.log 2 (dirichletDenom n)
  let idx := Dbig ×ˢ Icc k0 k1
  let g (x : ℝ) := ‖fourierSum n u x‖^2
  have hg : Continuous g := (continuous_fourierSum n u).norm.pow 2
  have hnn (x : ℝ) : 0 ≤ g x := sq_nonneg _
  have hint_layer (p : ℕ × ℕ) : Integrable ((gcdLayer n p.1 p.2).indicator g) := by
    have hsubIcc : gcdLayer n p.1 p.2 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1.1.le, hx.1.2⟩
    exact (hg.continuousOn.integrableOn_Icc.mono_set hsubIcc).integrable_indicator
      (gcdLayer_measurable n p.1 p.2)
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ s ⊆ ⋃ p ∈ idx, gcdLayer n p.1 p.2 := by
    rintro x ⟨hxI, hxs⟩
    obtain ⟨q, a, hqM, hqQ, haq, hcop, hdg, hnear⟩ := hsG hxs
    let d := q.gcd n
    let k := Nat.log 2 q
    have hqpos : 0 < q := by omega
    have hd_mem : d ∈ Dbig :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, by omega⟩, hdg⟩
    have hk_mem : k ∈ Icc k0 k1 :=
      mem_Icc.mpr ⟨Nat.log_mono_right hqM.le, Nat.log_mono_right hqQ⟩
    have h2k_le : 2^k ≤ q := Nat.pow_log_le_self 2 hqpos.ne'
    have hq_le : q ≤ 2^(k + 1) := (Nat.lt_pow_succ_log_self (by decide) q).le
    have hnear' : |x - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ)) := by
      refine hnear.trans ?_
      apply div_le_div_of_nonneg_left hHpos.le (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2k_le) hnp.le
    refine Set.mem_iUnion₂.mpr ⟨(d, k), mem_product.mpr ⟨hd_mem, hk_mem⟩,
      hxI, q, a, h2k_le, hq_le, Nat.gcd_dvd_left q n, haq, hcop, hnear'⟩
  have hnorm_le : ‖pairIntegral s n u u‖ ≤ ∑ p ∈ idx, ∫ x in gcdLayer n p.1 p.2, g x := by
    have h1 : ‖pairIntegral s n u u‖ ≤ ∫ x in Set.Ioc (0 : ℝ) 1 ∩ s, g x := by
      change ‖∫ x in (0 : ℝ)..1, s.indicator
        (fun t => fourierSum n u t * fourierSum n u t * phase (-(n : ℝ) * t)) x‖ ≤ _
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply setIntegral_congr_fun (measurableSet_Ioc.inter hs)
      intro x _
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_phase, mul_one, sq]
    refine h1.trans ?_
    have h_meas : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩ s) := measurableSet_Ioc.inter hs
    have h_int : Integrable ((Set.Ioc (0 : ℝ) 1 ∩ s).indicator g) := by
      have hsubIcc : Set.Ioc (0 : ℝ) 1 ∩ s ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1.1.le, hx.1.2⟩
      exact (hg.continuousOn.integrableOn_Icc.mono_set hsubIcc).integrable_indicator h_meas
    rw [← integral_indicator h_meas]
    have heqsum : (∑ p ∈ idx, ∫ x in gcdLayer n p.1 p.2, g x) =
        ∫ x, ∑ p ∈ idx, (gcdLayer n p.1 p.2).indicator g x := by
      rw [integral_finsetSum idx (fun p _ => hint_layer p)]
      exact sum_congr rfl fun p _ => (integral_indicator (gcdLayer_measurable n p.1 p.2)).symm
    rw [heqsum]
    apply integral_mono h_int (integrable_finsetSum idx (fun p _ => hint_layer p))
    intro x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 ∩ s
    · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hsub hx)
      rw [Set.indicator_of_mem hx]
      calc
        g x = (gcdLayer n p.1 p.2).indicator g x := (Set.indicator_of_mem hxp _).symm
        _ ≤ _ := single_le_sum (s := idx) (f := fun q => (gcdLayer n q.1 q.2).indicator g x)
          (fun q _ => Set.indicator_nonneg (fun _ _ => hnn _) x) hp
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hnn _) _
  have hlayer (d k : ℕ) (hd : 0 < d) :
      (∫ x in gcdLayer n d k, g x) ≤
        2 * (36 * (n : ℝ) * (logScale n)^3) *
          (12 * ((height n : ℝ) / n) * (2 : ℝ)^k / (d : ℝ) +
           6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * ((height n : ℝ) / n) * ((2 : ℝ)^k)⁻¹) := by
    have h2k1 : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
    have h2kp : (0 : ℝ) < (2 : ℝ)^k := by positivity
    have hcover : ∀ x ∈ gcdLayer n d k,
        ∃ i ∈ divSamples d (2^k) (2^(k + 1)),
          |x - divCenter i| ≤ (height n : ℝ) / ((2^k : ℝ) * (n : ℝ)) := by
      rintro x ⟨_, q, a, hlo, hhi, hdq, haq, hcop, hnear⟩
      exact ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hdq⟩,
        mem_filter.mpr ⟨mem_range.mpr haq, hcop⟩⟩, hnear⟩
    have hwe := div_window_energy (n := n) hd h2k1 u (r := (height n : ℝ) / ((2^k : ℝ) * (n : ℝ)))
      (by positivity) (gcdLayer n d k) (gcdLayer_measurable n d k)
      (fun _ hx => ⟨hx.1.1.le, hx.1.2⟩) hcover
    refine hwe.trans ?_
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd
    have hfac_nn : 0 ≤ 2 * ((height n : ℝ) / ((2^k : ℝ) * n)) *
        (3 * ((2^(k + 1) : ℕ) : ℝ)^2 / (d : ℝ) + 6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ))) := by
      positivity
    refine (mul_le_mul_of_nonneg_left hu hfac_nn).trans_eq ?_
    have hpow2 : ((2^(k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ)^k := by push_cast; rw [pow_succ]; ring
    rw [hpow2]
    field_simp [h2kp.ne', hnp.ne', hd_r.ne']
    ring
  have hQmax : (height n : ℝ) / n * (2 : ℝ)^k1 ≤ 1 + 2 * (height n : ℝ) / n := by
    have hk1_le : (2 : ℝ)^k1 ≤ (dirichletDenom n : ℝ) := by
      have hpos : 0 < dirichletDenom n := Nat.succ_le_iff.mp (le_max_left ..)
      exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    have hdir_le : (dirichletDenom n : ℝ) ≤ (n : ℝ) / (height n : ℝ) + 2 := by
      unfold dirichletDenom
      rw [Nat.cast_max]
      apply max_le
      · have : (0 : ℝ) ≤ (n : ℝ) / (height n : ℝ) := by positivity
        norm_num; linarith
      · linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / (height n : ℝ) by positivity)]
    calc
      (height n : ℝ) / n * (2 : ℝ)^k1 ≤ (height n : ℝ) / n * ((n : ℝ) / (height n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (hk1_le.trans hdir_le) (by positivity)
      _ = 1 + 2 * (height n : ℝ) / n := by field_simp [hHpos.ne', hnp.ne']
  have hM_lo : ((2 : ℝ)^k0)⁻¹ ≤ 2 / (ceilingDenom n : ℝ) := by
    have hB1 : 1 ≤ ceilingDenom n :=
      ((Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))).trans
        (le_max_left ..)
    have hM_ge : ceilingDenom n ≤ extendedDenom n := le_max_left ..
    have hlt : extendedDenom n < 2^(k0 + 1) := Nat.lt_pow_succ_log_self (by decide) (extendedDenom n)
    have hltR : (ceilingDenom n : ℝ) ≤ 2 * (2 : ℝ)^k0 := by
      have h1 : (extendedDenom n : ℝ) ≤ ((2^(k0 + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      have h2 : (ceilingDenom n : ℝ) ≤ extendedDenom n := by exact_mod_cast hM_ge
      have h3 : ((2^(k0 + 1) : ℕ) : ℝ) = 2 * (2 : ℝ)^k0 := by push_cast; rw [pow_succ]; ring
      linarith
    have hBp : (0 : ℝ) < ceilingDenom n := by exact_mod_cast (show 0 < ceilingDenom n by omega)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hBp]
    linarith
  have hlin : 1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) ≤ 20 * (n : ℝ) := by
    push_cast
    have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_lt_four]
  have hHB := (height_budget' hn2).1
  have hper_d (d : ℕ) (hd_mem : d ∈ Dbig) :
      (∑ k ∈ Icc k0 k1, ∫ x in gcdLayer n d k, g x) ≤
        (72 * (n : ℝ) * (logScale n)^3) *
          (24 * (1 + 2 * (height n : ℝ) / n) * (n : ℝ)^(-(1/24 : ℝ)) +
           3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := by
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd_mem).1).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_gt : (n : ℝ)^(1/24 : ℝ) < (d : ℝ) := (mem_filter.mp hd_mem).2
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hinv_d : (d : ℝ)⁻¹ ≤ (n : ℝ)^(-(1/24 : ℝ)) := by
      rw [Real.rpow_neg hnp.le, inv_eq_one_div, one_div]
      exact inv_anti₀ (by positivity) hd_gt.le
    calc
      _ ≤ ∑ k ∈ Icc k0 k1, (72 * (n : ℝ) * (logScale n)^3) *
            (12 * ((height n : ℝ) / n) * (2 : ℝ)^k / (d : ℝ) +
             6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * ((height n : ℝ) / n) * ((2 : ℝ)^k)⁻¹) := by
        apply sum_le_sum
        intro k _
        refine (hlayer d k hd_pos).trans_eq ?_
        ring
      _ = (72 * (n : ℝ) * (logScale n)^3) *
            ((12 * ((height n : ℝ) / n) / (d : ℝ)) * (∑ k ∈ Icc k0 k1, (2 : ℝ)^k) +
             (6 * (1 + 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * ((height n : ℝ) / n)) *
               (∑ k ∈ Icc k0 k1, ((2 : ℝ)^k)⁻¹)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        congr 1; congr 1
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      _ ≤ (72 * (n : ℝ) * (logScale n)^3) *
            ((12 * ((height n : ℝ) / n) / (d : ℝ)) * (2 * (2 : ℝ)^k1) +
             (6 * (20 * (n : ℝ)) * ((height n : ℝ) / n)) * (2 * (2 / (ceilingDenom n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by have := logScale_ge_one hn1; positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (sum_pow_two_le k0 k1) (by positivity)
        · have h1 := sum_inv_pow_two_le k0 k1
          have h2 : 2 * ((2 : ℝ)^k0)⁻¹ ≤ 2 * (2 / (ceilingDenom n : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_lo (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlin (by norm_num)) (by positivity))
            (h1.trans h2) (by positivity) (by positivity)
      _ ≤ (72 * (n : ℝ) * (logScale n)^3) *
            (24 * (1 + 2 * (height n : ℝ) / n) * (n : ℝ)^(-(1/24 : ℝ)) +
             3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by have := logScale_ge_one hn1; positivity)
        apply add_le_add
        · calc
            (12 * ((height n : ℝ) / n) / (d : ℝ)) * (2 * (2 : ℝ)^k1)
                = 24 * ((height n : ℝ) / n * (2 : ℝ)^k1) * (d : ℝ)⁻¹ := by ring
            _ ≤ 24 * (1 + 2 * (height n : ℝ) / n) * (n : ℝ)^(-(1/24 : ℝ)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hQmax (by norm_num)) hinv_d
                (by positivity) (by positivity)
        · have heq : (6 * (20 * (n : ℝ)) * ((height n : ℝ) / n)) * (2 * (2 / (ceilingDenom n : ℝ))) =
              480 * ((height n : ℝ) / (ceilingDenom n : ℝ)) := by
            field_simp [hnp.ne']; ring
          rw [heq]
          calc
            480 * ((height n : ℝ) / (ceilingDenom n : ℝ))
                ≤ 480 * (8192 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) :=
              mul_le_mul_of_nonneg_left hHB (by norm_num)
            _ = 3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by ring
  refine hnorm_le.trans ?_
  rw [Finset.sum_product]
  have hDcard : (Dbig.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_filter_le n.divisors _
  have hrhs_nn : 0 ≤ (72 * (n : ℝ) * (logScale n)^3) *
      (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
       3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := by
    have := logScale_ge_one hn1; positivity
  calc
    _ ≤ ∑ _d ∈ Dbig, (72 * (n : ℝ) * (logScale n)^3) *
          (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
           3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := sum_le_sum hper_d
    _ = (Dbig.card : ℝ) * ((72 * (n : ℝ) * (logScale n)^3) *
          (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
           3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2)) := by simp
    _ ≤ (n.divisors.card : ℝ) * ((72 * (n : ℝ) * (logScale n)^3) *
          (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
           3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2)) :=
      mul_le_mul_of_nonneg_right hDcard hrhs_nn
    _ = _ := by ring

private theorem divisor_card_rpow_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^(1/48 : ℝ) := by
  obtain ⟨C, hC, hdiv⟩ := divisorPower 48 (by norm_num)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hpos : 0 < n := by omega
  have hpow := hdiv n hpos
  have hnn : (0 : ℝ) ≤ n.divisors.card := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ C * (n : ℝ) := by positivity
  have h1 : (n.divisors.card : ℝ) = ((n.divisors.card : ℝ)^48)^(1/48 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  have hC48 : C^(1/48 : ℝ) ≤ C := by
    calc
      C^(1/48 : ℝ) ≤ C^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
      _ = C := Real.rpow_one C
  calc
    (n.divisors.card : ℝ) = ((n.divisors.card : ℝ)^48)^(1/48 : ℝ) := h1
    _ ≤ (C * (n : ℝ))^(1/48 : ℝ) := Real.rpow_le_rpow (pow_nonneg hnn 48) hpow (by norm_num)
    _ = C^(1/48 : ℝ) * (n : ℝ)^(1/48 : ℝ) := Real.mul_rpow (by linarith) (Nat.cast_nonneg _)
    _ ≤ C * (n : ℝ)^(1/48 : ℝ) := mul_le_mul_of_nonneg_right hC48 (by positivity)

theorem bigGcdArcs_small (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : Set ℝ, MeasurableSet s → s ⊆ bigGcdArcs n →
      ‖pairIntegral s n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤ e * (n : ℝ) := by
  obtain ⟨C, hC, hdiv⟩ := divisor_card_rpow_bound
  have hHlim : Tendsto (fun n : ℕ => 8192 * (logScale n)^2 * (n : ℝ)^(-(2/3 : ℝ))) atTop (𝓝 0) := by
    have h := (logScale_pow_mul_rpow_tendsto 2 (by norm_num : (0 : ℝ) < 2/3)).const_mul 8192
    simp only [mul_zero] at h
    exact h.congr fun n => by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((tendsto_order.mp hHlim).2 1 one_pos)
  have hlim1 : Tendsto (fun n : ℕ =>
      (C * 72 * 48) * ((logScale n)^3 * (n : ℝ)^(-(1/48 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (logScale_pow_mul_rpow_tendsto 3 (by norm_num : (0 : ℝ) < 1/48)).const_mul (C * 72 * 48)
  have hlim2 : Tendsto (fun n : ℕ =>
      (C * 72 * 3932160) * ((logScale n)^5 * (n : ℝ)^(-(1/16 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (logScale_pow_mul_rpow_tendsto 5 (by norm_num : (0 : ℝ) < 1/16)).const_mul (C * 72 * 3932160)
  have hlim : Tendsto (fun n : ℕ =>
      (C * 72 * 48) * ((logScale n)^3 * (n : ℝ)^(-(1/48 : ℝ))) +
      (C * 72 * 3932160) * ((logScale n)^5 * (n : ℝ)^(-(1/16 : ℝ)))) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 e he)
  refine ⟨max 256 (max N0 N1), fun n hn s hs hsG => ?_⟩
  have hn256 : 256 ≤ n := (le_max_left ..).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH_le : 2 * (height n : ℝ) / (n : ℝ) ≤ 1 := by
    have hb := height_bound hn2
    have h0 := (hN0 n ((le_max_left N0 N1).trans ((le_max_right 256 _).trans hn))).le
    calc
      2 * (height n : ℝ) / (n : ℝ)
          ≤ 2 * (4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) / (n : ℝ) := by gcongr
      _ = 8192 * (logScale n)^2 * ((n : ℝ)^(1/3 : ℝ) / (n : ℝ)^(1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = 8192 * (logScale n)^2 * (n : ℝ)^(-(2/3 : ℝ)) := by
        rw [← Real.rpow_sub hnp]; norm_num
      _ ≤ 1 := h0
  have hbound := bigGcdArcs_pairIntegral_bound hn256 (primeInteriorWeight n)
    (primeInteriorWeight_energy hn256) s hs hsG
  have htau := hdiv n hn1
  have hLnn : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one hn1)
  have hfac1 : (n : ℝ)^(1/48 : ℝ) * (n : ℝ)^(-(1/24 : ℝ)) = (n : ℝ)^(-(1/48 : ℝ)) := by
    rw [← Real.rpow_add hnp]; norm_num
  have hfac2 : (n : ℝ)^(1/48 : ℝ) * (n : ℝ)^(-(1/12 : ℝ)) = (n : ℝ)^(-(1/16 : ℝ)) := by
    rw [← Real.rpow_add hnp]; norm_num
  have herr := (hN1 n ((le_max_right N0 N1).trans ((le_max_right 256 _).trans hn))).le
  refine hbound.trans ?_
  calc
    (n.divisors.card : ℝ) * (72 * (n : ℝ) * (logScale n)^3) *
        (24 * (1 + 2 * (height n : ℝ) / (n : ℝ)) * (n : ℝ)^(-(1/24 : ℝ)) +
         3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2)
        ≤ (C * (n : ℝ)^(1/48 : ℝ)) * (72 * (n : ℝ) * (logScale n)^3) *
          (48 * (n : ℝ)^(-(1/24 : ℝ)) + 3932160 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right htau (by positivity)) _ (by positivity) (by positivity)
      apply add_le_add _ le_rfl
      nlinarith [Real.rpow_nonneg hnp.le (-(1/24 : ℝ))]
    _ = ((C * 72 * 48) * ((logScale n)^3 * ((n : ℝ)^(1/48 : ℝ) * (n : ℝ)^(-(1/24 : ℝ)))) +
         (C * 72 * 3932160) * ((logScale n)^5 * ((n : ℝ)^(1/48 : ℝ) * (n : ℝ)^(-(1/12 : ℝ))))) * (n : ℝ) := by
      ring
    _ = ((C * 72 * 48) * ((logScale n)^3 * (n : ℝ)^(-(1/48 : ℝ))) +
         (C * 72 * 3932160) * ((logScale n)^5 * (n : ℝ)^(-(1/16 : ℝ)))) * (n : ℝ) := by
      rw [hfac1, hfac2]
    _ ≤ e * (n : ℝ) := mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg n)

/-! ### Part 4: Assembly of the uniform terminal prime reduction -/

private theorem transition_power_small (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : Set ℝ, MeasurableSet s →
      ‖pairIntegral s n (weight n) (weight n) -
        pairIntegral s n (coreWeight n) (coreWeight n)‖ ≤ e * (n : ℝ) := by
  obtain ⟨K, hK, hps⟩ := transition_power_saving
  have hlim : Tendsto (fun n : ℕ => K * (n : ℝ)^(-(1/32 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/32)).comp
        tendsto_natCast_atTop_atTop).const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 e he)
  refine ⟨max 1 N, fun n hn s hs => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB : (cutoffB n : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
  have hbound := hps n (cutoffU n) (cutoffL n) (cutoffB n) hn1 hB s hs
  have herr := (hN n ((le_max_right 1 N).trans hn)).le
  change ‖pairIntegral s n (full n (cutoffU n) (cutoffL n) (cutoffB n))
      (full n (cutoffU n) (cutoffL n) (cutoffB n)) -
      pairIntegral s n (core n (cutoffU n) (cutoffL n) (cutoffB n))
      (core n (cutoffU n) (cutoffL n) (cutoffB n))‖ ≤ _
  refine hbound.trans ?_
  calc
    K * (n : ℝ)^(124/128 : ℝ) = (K * (n : ℝ)^(-(1/32 : ℝ))) * (n : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_one hnp.ne']; norm_num
    _ ≤ e * (n : ℝ) := mul_le_mul_of_nonneg_right herr hnp.le

private theorem extendedDenom_le_extDenom4 {n : ℕ} (hn : 1 ≤ n) :
    extendedDenom n ≤ extDenom4 n := by
  unfold extendedDenom extDenom4
  apply max_le_max le_rfl
  apply Nat.floor_mono
  have hL : 1 ≤ logScale n := logScale_ge_one hn
  have hpow : (logScale n)^4 ≤ (logScale n)^6 := pow_le_pow_right₀ hL (by norm_num)
  by_cases hH : height n = 0
  · simp [hH]
  · have hHp : (0 : ℝ) < height n := by exact_mod_cast Nat.pos_of_ne_zero hH
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (mul_le_mul_of_nonneg_left hpow hHp.le)

private theorem pairIntegral_sdiff_disjoint (n : ℕ) (u : ℕ → ℝ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    pairIntegral A n u u - pairIntegral (A \ B) n u u = pairIntegral B n u u := by
  have h1 := integrable_pair (A \ B) (hA.diff hB) n u u
  have h2 := integrable_pair B hB n u u
  have heq : pairIntegral A n u u = pairIntegral (A \ B) n u u + pairIntegral B n u u := by
    unfold pairIntegral
    rw [← intervalIntegral.integral_add h1 h2]
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hxB : x ∈ B
    · have hxA : x ∈ A := hBA hxB
      simp [hxA, hxB]
    · by_cases hxA : x ∈ A <;> simp [hxA, hxB]
  rw [heq, add_sub_cancel_left]

private theorem wide_mono' (n H : ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    wide n lo H ⊆ wide n hi H := by
  rintro x ⟨q, a, hq, hqlo, ha, hcop, hnear⟩
  exact ⟨q, a, hq, hqlo.trans h, ha, hcop, hnear⟩

set_option maxHeartbeats 1200000 in
theorem uniform_terminal_reduction :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ D : ℕ, ceilingDenom n ≤ D → D ≤ extDenom4 n →
        let Jw := pairIntegral (exteriorAt n D) n (weight n) (weight n)
        let Jv := pairIntegral (exteriorAt n D) n (interiorWeight n) (interiorWeight n)
        let R := pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n)
        let T := pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
          n (primeInteriorWeight n) (primeInteriorWeight n)
        ‖fullValue n - Jw‖ + ‖Jw - Jv‖ + ‖R - T‖ ≤ e * (n : ℝ) := by
  intro e he
  have he9 : 0 < e / 9 := by positivity
  have hprev : smallEven (fun n => GoldbachB22Band.shellValue n (cutoffB n)) :=
    Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f
  obtain ⟨N0, hN0⟩ := hprev (e / 9) he9
  obtain ⟨N1, hN1⟩ := transition_power_small (e / 9) he9
  obtain ⟨N2, hN2⟩ := core_shell_small (e / 9) he9
  obtain ⟨N3, hN3⟩ := bigGcdArcs_small (e / 9) he9
  have hlim_ep : Tendsto (fun n : ℕ => 2 / logScale n) atTop (𝓝 0) := by
    have h := logScale_inv_tendsto.const_mul 2
    simp only [mul_zero] at h
    exact h.congr fun n => by ring
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_ep).2 (e / 9) he9)
  have hlim_cep : Tendsto (fun n : ℕ => 90 / (logScale n)^3) atTop (𝓝 0) := by
    have h := (logScale_inv_tendsto.pow 3).const_mul 90
    simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h
    exact h.congr fun n => by rw [div_eq_mul_inv, inv_pow]
  obtain ⟨N5, hN5⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_cep).2 (e / 9) he9)
  refine ⟨max 256 (max N0 (max N1 (max N2 (max N3 (max N4 N5))))), ?_⟩
  intro n hn heven D hBD hDD4
  dsimp only
  have hn256 : 256 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hMD4 : extendedDenom n ≤ extDenom4 n := extendedDenom_le_extDenom4 hn1
  -- Term 1: ‖fullValue n - Jw‖ <= 3 * (e / 9) * n
  have hterm1 : ‖fullValue n - pairIntegral (exteriorAt n D) n (weight n) (weight n)‖ ≤
      3 * (e / 9) * (n : ℝ) := by
    rw [fullValue_eq_shells_add_exteriorAt n D hBD, add_sub_cancel_right]
    have hsh0 := hN0 n (by omega) heven
    let sD := wide n D (height n) \ wide n (ceilingDenom n) (height n)
    have hsD : MeasurableSet sD := (wide_measurable ..).diff (wide_measurable ..)
    have hdiff_wc := hN1 n (by omega) sD hsD
    have hcore_sh := hN2 n (by omega) (ceilingDenom n) D le_rfl hBD hDD4
      (coreWeight n) (coreWeight_energy hn256)
    have hshD : ‖extendedShellAt n D‖ ≤ 2 * (e / 9) * (n : ℝ) := by
      change ‖pairIntegral sD n (weight n) (weight n)‖ ≤ _
      calc
        _ = ‖(pairIntegral sD n (weight n) (weight n) -
              pairIntegral sD n (coreWeight n) (coreWeight n)) +
              pairIntegral sD n (coreWeight n) (coreWeight n)‖ := by ring_nf
        _ ≤ ‖pairIntegral sD n (weight n) (weight n) -
              pairIntegral sD n (coreWeight n) (coreWeight n)‖ +
            ‖pairIntegral sD n (coreWeight n) (coreWeight n)‖ := norm_add_le ..
        _ ≤ (e / 9) * (n : ℝ) + (e / 9) * (n : ℝ) := add_le_add hdiff_wc hcore_sh
        _ = 2 * (e / 9) * (n : ℝ) := by ring
    calc
      _ ≤ ‖GoldbachB22Band.shellValue n (cutoffB n)‖ + ‖extendedShellAt n D‖ := norm_add_le ..
      _ ≤ (e / 9) * (n : ℝ) + 2 * (e / 9) * (n : ℝ) := add_le_add hsh0 hshD
      _ = 3 * (e / 9) * (n : ℝ) := by ring
  -- Term 2: ‖Jw - Jv‖ <= (e / 9) * n
  have hterm2 : ‖pairIntegral (exteriorAt n D) n (weight n) (weight n) -
      pairIntegral (exteriorAt n D) n (interiorWeight n) (interiorWeight n)‖ ≤
      (e / 9) * (n : ℝ) := by
    have hb := endpointRemoval_bound (exteriorAt n D) (wide_measurable ..).compl hn1
    have h4 := (hN4 n (by omega)).le
    refine hb.trans ?_
    calc
      2 * (n : ℝ) / logScale n = (2 / logScale n) * (n : ℝ) := by ring
      _ ≤ (e / 9) * (n : ℝ) := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)
  -- Term 3: ‖R - T‖ <= 5 * (e / 9) * n
  have hterm3 : ‖pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
      pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
        n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
      5 * (e / 9) * (n : ℝ) := by
    have hMmeas : MeasurableSet (exterior n) := (wide_measurable ..).compl
    have hD4meas : MeasurableSet (exteriorAt n (extDenom4 n)) := (wide_measurable ..).compl
    have hGmeas : MeasurableSet (bigGcdArcs n) := bigGcdArcs_measurable n
    -- Step 3a: replace interiorWeight by primeInteriorWeight on exterior n (3 * e / 9)
    have h3a : ‖pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
        pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
        3 * (e / 9) * (n : ℝ) := by
      have ha1 : ‖pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
          pairIntegral (exterior n) n (weight n) (weight n)‖ ≤ (e / 9) * (n : ℝ) := by
        rw [norm_sub_rev]
        have hb := endpointRemoval_bound (exterior n) hMmeas hn1
        have h4 := (hN4 n (by omega)).le
        refine hb.trans ?_
        calc
          2 * (n : ℝ) / logScale n = (2 / logScale n) * (n : ℝ) := by ring
          _ ≤ (e / 9) * (n : ℝ) := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)
      have ha2 : ‖pairIntegral (exterior n) n (weight n) (weight n) -
          pairIntegral (exterior n) n (coreWeight n) (coreWeight n)‖ ≤ (e / 9) * (n : ℝ) :=
        hN1 n (by omega) (exterior n) hMmeas
      have ha3 : ‖pairIntegral (exterior n) n (coreWeight n) (coreWeight n) -
          pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
          (e / 9) * (n : ℝ) := by
        have hb := coreEndpointRemoval_bound (exterior n) hMmeas hn256
        have h5 := (hN5 n (by omega)).le
        refine hb.trans ?_
        calc
          90 * (n : ℝ) / (logScale n)^3 = (90 / (logScale n)^3) * (n : ℝ) := by ring
          _ ≤ (e / 9) * (n : ℝ) := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg n)
      have htri : pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
          pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n) =
          (pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
            pairIntegral (exterior n) n (weight n) (weight n)) +
          (pairIntegral (exterior n) n (weight n) (weight n) -
            pairIntegral (exterior n) n (coreWeight n) (coreWeight n)) +
          (pairIntegral (exterior n) n (coreWeight n) (coreWeight n) -
            pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)) := by ring
      rw [htri]
      calc
        _ ≤ ‖pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
              pairIntegral (exterior n) n (weight n) (weight n)‖ +
            ‖pairIntegral (exterior n) n (weight n) (weight n) -
              pairIntegral (exterior n) n (coreWeight n) (coreWeight n)‖ +
            ‖pairIntegral (exterior n) n (coreWeight n) (coreWeight n) -
              pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)‖ :=
          (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
        _ ≤ (e / 9) * (n : ℝ) + (e / 9) * (n : ℝ) + (e / 9) * (n : ℝ) := by
          exact add_le_add (add_le_add ha1 ha2) ha3
        _ = 3 * (e / 9) * (n : ℝ) := by ring
    -- Step 3b: pass from exterior n to exteriorAt n (extDenom4 n) on primeInteriorWeight (e / 9)
    have h3b : ‖pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n) -
        pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
        (e / 9) * (n : ℝ) := by
      have hsub : wide n (extDenom4 n) (height n) \ wide n (extendedDenom n) (height n) ⊆ exterior n :=
        fun _ hx => hx.2
      have hset : exterior n \ (wide n (extDenom4 n) (height n) \ wide n (extendedDenom n) (height n)) =
          exteriorAt n (extDenom4 n) := by
        ext x
        have hmono := @wide_mono' n (height n) (extendedDenom n) (extDenom4 n) hMD4 x
        simp only [exterior, exteriorAt, Set.mem_sdiff, Set.mem_compl_iff]
        tauto
      have heq := pairIntegral_sdiff_disjoint n (primeInteriorWeight n) hMmeas
        ((wide_measurable ..).diff (wide_measurable ..)) hsub
      rw [hset] at heq
      rw [heq]
      exact hN2 n (by omega) (extendedDenom n) (extDenom4 n) (le_max_left ..) hMD4 le_rfl
        (primeInteriorWeight n) (primeInteriorWeight_energy hn256)
    -- Step 3c: remove bigGcdArcs n from exteriorAt n (extDenom4 n) on primeInteriorWeight (e / 9)
    have h3c : ‖pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n) -
        pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
          n (primeInteriorWeight n) (primeInteriorWeight n)‖ ≤
        (e / 9) * (n : ℝ) := by
      have hset : exteriorAt n (extDenom4 n) \ (exteriorAt n (extDenom4 n) ∩ bigGcdArcs n) =
          ((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n) := by
        ext x
        have hmono := @wide_mono' n (height n) (extendedDenom n) (extDenom4 n) hMD4 x
        simp only [exterior, exteriorAt, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      have heq := pairIntegral_sdiff_disjoint n (primeInteriorWeight n) hD4meas
        (hD4meas.inter hGmeas) Set.inter_subset_left
      rw [hset] at heq
      rw [heq]
      exact hN3 n (by omega) (exteriorAt n (extDenom4 n) ∩ bigGcdArcs n)
        (hD4meas.inter hGmeas) Set.inter_subset_right
    have htri3 : pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
        pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
          n (primeInteriorWeight n) (primeInteriorWeight n) =
        (pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
          pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)) +
        (pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n) -
          pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n)) +
        (pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n) -
          pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
            n (primeInteriorWeight n) (primeInteriorWeight n)) := by ring
    rw [htri3]
    calc
      _ ≤ ‖pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n) -
            pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n)‖ +
          ‖pairIntegral (exterior n) n (primeInteriorWeight n) (primeInteriorWeight n) -
            pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n)‖ +
          ‖pairIntegral (exteriorAt n (extDenom4 n)) n (primeInteriorWeight n) (primeInteriorWeight n) -
            pairIntegral (((exterior n) \ bigGcdArcs n) \ wide n (extDenom4 n) (height n))
              n (primeInteriorWeight n) (primeInteriorWeight n)‖ :=
        (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
      _ ≤ 3 * (e / 9) * (n : ℝ) + (e / 9) * (n : ℝ) + (e / 9) * (n : ℝ) := by
        exact add_le_add (add_le_add h3a h3b) h3c
      _ = 5 * (e / 9) * (n : ℝ) := by ring
  linarith

end
end Conjectures.Goldbach.B22TerminalPrimeReduction_aux

set_option maxHeartbeats 1200000 in
/-- Uniform terminal prime reduction for the Type-II cell B22. -/
theorem Conjectures.Goldbach.B22TerminalPrimeReduction :
    let Q := fun n : ℕ => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊;
    let H : ℕ → ℕ := fun n => 256 * Q n * (Nat.log 2 (n+2))^2;
    let B := fun n : ℕ => max (Q n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊;
    let L := fun n : ℕ => 1 + Real.log (n : ℝ);
    let M := fun n : ℕ => max (B n) ⌊(n : ℝ) / ((H n : ℝ) * (L n)^6)⌋₊;
    let D₄ := fun n : ℕ => max (B n) ⌊(n : ℝ) / ((H n : ℝ) * (L n)^4)⌋₊;
    let Qmax := fun n : ℕ => max 1 ⌈(n : ℝ) / (H n : ℝ)⌉₊;
    let U := fun n : ℕ => ⌊(n : ℝ)^(1/16 : ℝ)⌋₊;
    let A := fun n : ℕ => ⌊(n : ℝ)^(1/4 : ℝ)⌋₊;
    let c := fun n a : ℕ => ∑ d ∈ a.divisors.filter (fun d => U n < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ);
    let w := fun n m : ℕ => ∑ a ∈ m.divisors.filter (fun a => A n < a ∧ a ≤ Q n ∧ U n < m/a),
      c n a * ArithmeticFunction.vonMangoldt (m/a);
    let v := fun n m : ℕ => if ⌊(n : ℝ)/(L n)^12⌋₊ < m then w n m else 0;
    let p := fun n m : ℕ => if ⌊(n : ℝ)/(L n)^12⌋₊ < m then
      ∑ a ∈ m.divisors.filter (fun a => A n < a ∧ a ≤ Q n ∧ U n < m/a),
        c n a * (if n.sqrt < m/a then (if (m/a).Prime then Real.log ((m/a : ℕ) : ℝ) else 0) else 0)
      else 0;
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I);
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (u k : ℂ) * E ((k : ℝ)*t);
    let W := fun n D : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t-(a : ℝ)/(q : ℝ)| ≤ (H n : ℝ)/((q : ℝ)*(n : ℝ))};
    let G := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, M n < q ∧ q ≤ Qmax n ∧ a < q ∧
      Nat.Coprime a q ∧ (n : ℝ)^(1/24 : ℝ) < (q.gcd n : ℝ) ∧
      |t-(a : ℝ)/(q : ℝ)| ≤ (H n : ℝ)/((q : ℝ)*(n : ℝ))};
    let J := fun (n : ℕ) (s : Set ℝ) (u : ℕ → ℝ) =>
      intervalIntegral (s.indicator fun t => S n u t * S n u t * E (-(n : ℝ)*t))
        (0 : ℝ) 1 MeasureTheory.volume;
    let R := fun n : ℕ => J n (W n (M n))ᶜ (v n);
    let T := fun n : ℕ => J n (((W n (M n))ᶜ \ G n) \ W n (D₄ n)) (p n);
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ D : ℕ, B n ≤ D → D ≤ D₄ n →
        ‖J n (W n (Q n))ᶜ (w n) - J n (W n D)ᶜ (w n)‖ +
          ‖J n (W n D)ᶜ (w n) - J n (W n D)ᶜ (v n)‖ + ‖R n - T n‖ ≤ e * (n : ℝ) :=
  Conjectures.Goldbach.B22TerminalPrimeReduction_aux.uniform_terminal_reduction

