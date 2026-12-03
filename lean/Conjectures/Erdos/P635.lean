import Mathlib

/-
Task L-erdos-p635 (Erdos problem 635).

Let t be at least 1 and let f(t, N) be the largest size of a set A inside [1, N] such that
b - a does not divide b whenever a, b lie in A and b - a is at least t.
We show that f(t, N) / N tends to 1 / 2.

Lower bound.  The odd numbers of [1, N] form such a set: a difference of two odd numbers is
even and cannot divide an odd number.

Upper bound.  For a prime p with t at most p the set A cannot contain two consecutive
multiples j * p and (j + 1) * p, so A contains at most N / (2 p) + 1 multiples of p.  Take a
finite set P of primes, all at least t, with L the sum of 1 / p over P, and write w(n) for the
number of p in P dividing n.  Summing the bound over P gives
  2 * (sum of w over A) is at most N * L + card P.
A direct second moment count (in the style of Turan and Kubilius) gives
  sum over n in [1, N] of (L - w(n)) ^ 2 is at most N * L + 2 * L * card P.
Combining the two with 2 * K * (L - w) at most (L - w) ^ 2 + K ^ 2 yields, when L is at least
K ^ 2,
  card A is at most N / 2 + N / K + 2 * card P.
Since the sum of 1 / p over the primes diverges, P can be chosen for every K, and the limit
follows.

Sources: the statement is Erdos problem 635 (erdosproblems.com/635).  The argument above was
worked out for this task; it only uses Mathlib (the divergence of the sum of prime reciprocals
is not_summable_one_div_on_primes).
-/

namespace Erdos635Proof

open Finset

/-- The condition of the problem. -/
def Ok (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

/-- The number of members of `P` dividing `n`, as a real number. -/
noncomputable def om (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0

theorem count_dvd (N p : ℕ) :
    (∑ n ∈ Ioc 0 N, if p ∣ n then (1 : ℝ) else 0) = ((N / p : ℕ) : ℝ) := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div N p, Finset.card_filter]
  push_cast
  rfl

/-- No two consecutive multiples of `p` lie in `A`. -/
theorem chain_bound {t N : ℕ} {A : Finset ℕ} (hA : A ⊆ Ioc 0 N) (hok : Ok t A)
    {p : ℕ} (hp0 : 0 < p) (htp : t ≤ p) :
    2 * (A.filter (fun n => p ∣ n)).card ≤ N / p + 1 := by
  classical
  have hdisj : Disjoint (A.filter (fun n => p ∣ n))
      ((A.filter (fun n => p ∣ n)).image (fun x => x + p)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hdv : p ∣ x := (Finset.mem_filter.mp hx).2
    have h := hok y hyA x hxA
    have e : x - y = p := by omega
    rw [e] at h
    exact h htp hdv
  have hsub : (A.filter (fun n => p ∣ n)) ∪ ((A.filter (fun n => p ∣ n)).image (fun x => x + p))
      ⊆ (Ioc 0 (N + p)).filter (fun n => p ∣ n) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have h1 := Finset.mem_filter.mp hx
      have h2 := Finset.mem_Ioc.mp (hA h1.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2.1, by omega⟩, h1.2⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      have h1 := Finset.mem_filter.mp hy
      have h2 := Finset.mem_Ioc.mp (hA h1.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [← hyx]
      exact Dvd.dvd.add h1.2 (dvd_refl p)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective p),
    Nat.Ioc_filter_dvd_card_eq_div, Nat.add_div_right _ hp0] at hcard
  omega

theorem sum_om_le {t N : ℕ} {A P : Finset ℕ} (hA : A ⊆ Ioc 0 N) (hok : Ok t A)
    (hP : ∀ p ∈ P, p.Prime ∧ t ≤ p) :
    2 * ∑ n ∈ A, om P n ≤ N * (∑ p ∈ P, (1 : ℝ) / p) + P.card := by
  have hc : (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
  unfold om
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : 0 < p := (hP p hp).1.pos
  have h := chain_bound hA hok hp0 (hP p hp).2
  have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
  have h3 : (2 : ℝ) * ((A.filter (fun n => p ∣ n)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
    exact_mod_cast h
  have h4 : (∑ n ∈ A, if p ∣ n then (1 : ℝ) else 0) = ((A.filter (fun n => p ∣ n)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h4, mul_one_div]
  linarith

theorem sum_om_ge (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) - P.card ≤ ∑ n ∈ Ioc 0 N, om P n := by
  have hc : (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
  unfold om
  rw [Finset.sum_comm, Finset.mul_sum, hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [count_dvd]
  have hp0 : 0 < p := (hP p hp).pos
  have h := Nat.lt_div_mul_add hp0 (a := N)
  have h' : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hpr]
  nlinarith

theorem pair_count (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ p ∈ P, ∀ q ∈ P,
      (∑ n ∈ Ioc 0 N, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0))
        ≤ (if p = q then (N : ℝ) / p else 0) + (N : ℝ) / ((p : ℝ) * q) := by
  intro p hp q hq
  by_cases hpq : p = q
  · subst hpq
    have e : ∀ n : ℕ, (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then (1 : ℝ) else 0)
        = if p ∣ n then (1 : ℝ) else 0 := by
      intro n
      split_ifs <;> simp
    simp only [e, count_dvd, ite_true]
    have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have h3 : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * p) := by positivity
    linarith
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
    have e : ∀ n : ℕ, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0)
        = if p * q ∣ n then (1 : ℝ) else 0 := by
      intro n
      by_cases h1 : p ∣ n
      · by_cases h2 : q ∣ n
        · simp [h1, h2, hcop.mul_dvd_of_dvd_of_dvd h1 h2]
        · have h3 : ¬ p * q ∣ n := fun h => h2 (dvd_trans (dvd_mul_left q p) h)
          simp [h1, h2, h3]
      · have h3 : ¬ p * q ∣ n := fun h => h1 (dvd_trans (dvd_mul_right p q) h)
        simp [h1, h3]
    simp only [e, count_dvd, hpq, ite_false, zero_add]
    have h2 : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p * q : ℕ) : ℝ) = (p : ℝ) * q := by push_cast; ring
    rw [h3] at h2
    exact h2

theorem sum_om_sq_le (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Ioc 0 N, (om P n) ^ 2
      ≤ (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) ^ 2 := by
  have e0 : ∑ n ∈ Ioc 0 N, (om P n) ^ 2
      = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 N,
          (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) := by
    unfold om
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  have e1 : ∑ p ∈ P, ∑ q ∈ P, (if p = q then (N : ℝ) / p else 0)
      = (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_ite_eq]
    simp only [hp, ite_true]
    ring
  have e2 : ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * q)
      = (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [e0, ← e1, ← e2, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  exact pair_count N hP p hp q hq

theorem second_moment (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Ioc 0 N, ((∑ p ∈ P, (1 : ℝ) / p) - om P n) ^ 2
      ≤ (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + 2 * (∑ p ∈ P, (1 : ℝ) / p) * P.card := by
  have hL0 : (0 : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
  have hS1 := sum_om_ge N hP
  have hS2 := sum_om_sq_le N hP
  generalize (∑ p ∈ P, (1 : ℝ) / p) = L at *
  have e : ∑ n ∈ Ioc 0 N, (L - om P n) ^ 2
      = (N : ℝ) * L ^ 2 - 2 * L * (∑ n ∈ Ioc 0 N, om P n) + ∑ n ∈ Ioc 0 N, (om P n) ^ 2 := by
    have e' : ∀ n ∈ Ioc 0 N, (L - om P n) ^ 2 = L ^ 2 - 2 * L * om P n + (om P n) ^ 2 := by
      intro n _
      ring
    rw [Finset.sum_congr rfl e', Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc]
    simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hS1 hL0]

theorem key_ineq {t N : ℕ} {A P : Finset ℕ} (hA : A ⊆ Ioc 0 N) (hok : Ok t A)
    (hP : ∀ p ∈ P, p.Prime ∧ t ≤ p) (θ : ℝ) (hθ : 0 ≤ θ) :
    2 * θ * (∑ p ∈ P, (1 : ℝ) / p) * A.card
      ≤ θ * ((N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + P.card)
        + ((N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + 2 * (∑ p ∈ P, (1 : ℝ) / p) * P.card)
        + θ ^ 2 * N := by
  have h1 := sum_om_le hA hok hP
  have h2 := second_moment N (fun p hp => (hP p hp).1)
  generalize (∑ p ∈ P, (1 : ℝ) / p) = L at *
  have h3 : ∑ n ∈ A, (L - om P n) ^ 2 ≤ ∑ n ∈ Ioc 0 N, (L - om P n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun n _ _ => sq_nonneg _)
  have h4 : ∀ n ∈ A, 2 * θ * (L - om P n) ≤ (L - om P n) ^ 2 + θ ^ 2 := by
    intro n _
    nlinarith [sq_nonneg (L - om P n - θ)]
  have h5 := Finset.sum_le_sum h4
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h5
  simp only [Finset.sum_const, nsmul_eq_mul] at h5
  have hcard : (A.card : ℝ) ≤ N := by
    have h6 := Finset.card_le_card hA
    rw [Nat.card_Ioc] at h6
    exact_mod_cast h6
  have h7 := mul_le_mul_of_nonneg_left h1 hθ
  have h8 := mul_le_mul_of_nonneg_right hcard (sq_nonneg θ)
  nlinarith

theorem upper_bound {t N K : ℕ} (hK : 1 ≤ K) {A P : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hok : Ok t A) (hP : ∀ p ∈ P, p.Prime ∧ t ≤ p)
    (hL : (K : ℝ) ^ 2 ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    (A.card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) / K + 2 * P.card := by
  have hA' : A ⊆ Ioc 0 N := by
    intro x hx
    have h := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
  have h := key_ineq hA' hok hP (K : ℝ) (by positivity)
  generalize (∑ p ∈ P, (1 : ℝ) / p) = L at *
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hL1 : (1 : ℝ) ≤ L := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hP0 : (0 : ℝ) ≤ P.card := by positivity
  have hpos : (0 : ℝ) < 2 * K * L := by positivity
  have e : 2 * K * L * ((N : ℝ) / 2 + (N : ℝ) / K + 2 * P.card - A.card)
      = K * L * N + 2 * L * N + 4 * K * L * P.card - 2 * K * L * A.card := by
    field_simp
    ring
  have a1 : 0 ≤ (N : ℝ) * (L - (K : ℝ) ^ 2) := mul_nonneg hN0 (by linarith)
  have a2 : 0 ≤ (P.card : ℝ) * ((K : ℝ) * (L - 1)) :=
    mul_nonneg hP0 (mul_nonneg hK0.le (by linarith))
  have a3 : 0 ≤ (P.card : ℝ) * (L * ((K : ℝ) - 1)) :=
    mul_nonneg hP0 (mul_nonneg (by linarith) (by linarith))
  have a4 : 0 ≤ (P.card : ℝ) * ((K : ℝ) * L) :=
    mul_nonneg hP0 (mul_nonneg hK0.le (by linarith))
  have hnn : 0 ≤ 2 * K * L * ((N : ℝ) / 2 + (N : ℝ) / K + 2 * P.card - A.card) := by
    rw [e]
    nlinarith
  have := nonneg_of_mul_nonneg_right hnn hpos
  linarith

/-- Finitely many primes, all at least `t`, with a large sum of reciprocals. -/
theorem exists_primes (t K : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ t ≤ p) ∧ (K : ℝ) ^ 2 ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
    intro n
    apply Set.indicator_nonneg
    intro x _
    positivity
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp
    not_summable_one_div_on_primes
  obtain ⟨n, hn⟩ := (htend.eventually_ge_atTop ((K : ℝ) ^ 2 + t)).exists
  refine ⟨(Finset.range n).filter (fun p => p.Prime ∧ t ≤ p), ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · have hterm : ∀ i ∈ Finset.range n,
        Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
          ≤ (if i.Prime ∧ t ≤ i then (1 : ℝ) / i else 0) + (if i < t then (1 : ℝ) else 0) := by
      intro i _
      by_cases hi : i.Prime
      · have hmem : i ∈ {p : ℕ | p.Prime} := hi
        rw [Set.indicator_of_mem hmem]
        by_cases hti : t ≤ i
        · have hlt : ¬ i < t := by omega
          simp [hi, hti, hlt]
        · have hlt : i < t := by omega
          have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.pos
          have h2 : (1 : ℝ) / i ≤ 1 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          simp only [hi, hti, hlt, and_false, ite_false, ite_true, zero_add]
          exact h2
      · have hmem : i ∉ {p : ℕ | p.Prime} := hi
        rw [Set.indicator_of_notMem hmem]
        have h0 : (0 : ℝ) ≤ if i < t then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        simp only [hi, false_and, ite_false, zero_add]
        exact h0
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
    have hsmall : (∑ i ∈ Finset.range n, if i < t then (1 : ℝ) else 0) ≤ t := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.range n).filter (fun i => i < t) ⊆ Finset.range t := by
        intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    linarith

/-- The odd numbers give the lower bound. -/
theorem odd_set (t : ℕ) (ht : 1 ≤ t) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Ok t A ∧ N ≤ 2 * A.card := by
  refine ⟨(Finset.range ((N + 1) / 2)).image (fun i => 2 * i + 1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab hdvd
    obtain ⟨i, _, hia⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hjb⟩ := Finset.mem_image.mp hb
    have h2 : 2 ∣ b - a := ⟨j - i, by omega⟩
    have h3 : 2 ∣ b := dvd_trans h2 hdvd
    omega
  · rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h), Finset.card_range]
    omega

theorem main_limit (t : ℕ) (ht : 1 ≤ t) (F : ℕ → ℕ)
    (hatt : ∀ N, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Ok t A ∧ F N = A.card)
    (hmax : ∀ N (A : Finset ℕ), A ⊆ Icc 1 N → Ok t A → A.card ≤ F N) :
    Filter.Tendsto (fun N : ℕ => (F N : ℝ) / N) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by
    have : 0 < K := by exact_mod_cast hKpos
    omega
  obtain ⟨P, hP, hL⟩ := exists_primes t K
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (P.card : ℝ) / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNN : N0 < N := by omega
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN0' : 4 * (P.card : ℝ) / ε < N := by
    have : (N0 : ℝ) < N := by exact_mod_cast hNN
    linarith
  rw [div_lt_iff₀ hε] at hN0' hK
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨A0, hA0, hok0, hc0⟩ := odd_set t ht N
    have h1 := hmax N A0 hA0 hok0
    have h2 : (N : ℝ) ≤ 2 * (F N : ℝ) := by
      have : N ≤ 2 * F N := by omega
      exact_mod_cast this
    have h3 : (1 : ℝ) / 2 ≤ (F N : ℝ) / N := by
      rw [le_div_iff₀ hNpos]
      linarith
    linarith
  · obtain ⟨A, hA, hok, hF⟩ := hatt N
    have hup := upper_bound hK1 hA hok hP hL
    have h1 : (N : ℝ) / K < ε / 2 * N := by
      rw [div_lt_iff₀ hKpos]
      nlinarith
    have h2 : (F N : ℝ) / N < 1 / 2 + ε := by
      rw [div_lt_iff₀ hNpos, hF]
      nlinarith
    linarith

/-- The supremum in the statement is attained, for any decidability instance. -/
theorem sup_attained (t N : ℕ) [DecidablePred (Ok t)] :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Ok t A ∧
      ((Icc 1 N).powerset.filter (Ok t)).sup Finset.card = A.card := by
  have hne : ((Icc 1 N).powerset.filter (Ok t)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro a ha
    exact absurd ha (Finset.notMem_empty a)
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hAeq⟩

theorem sup_max (t N : ℕ) [DecidablePred (Ok t)] (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hok : Ok t A) : A.card ≤ ((Icc 1 N).powerset.filter (Ok t)).sup Finset.card :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hok⟩)

end Erdos635Proof

theorem Conjectures.Erdos.P635 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let ok (t : ℕ) (A : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ A, t ≤ b-a → ¬ (b-a) ∣ b;
let f (t N : ℕ) := ((Finset.Icc 1 N).powerset.filter (ok t)).sup Finset.card;
∀ t : ℕ, 1 ≤ t → Tendsto (fun N : ℕ => (f t N : ℝ)/N) atTop (𝓝 ((1 : ℝ)/2))
) := by
  intro ok f t ht
  apply Erdos635Proof.main_limit t ht (f t)
  · intro N
    exact @Erdos635Proof.sup_attained t N (fun a => Classical.propDecidable (ok t a))
  · intro N A hA hok
    exact @Erdos635Proof.sup_max t N (fun a => Classical.propDecidable (ok t a)) A hA hok
