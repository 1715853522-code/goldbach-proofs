import Mathlib

/-!
General Selberg-weight identity for an arbitrary finite set of primes and an arbitrary
sieve density.
-/

namespace SelbergAbsSum

noncomputable def fA (g : ℕ → ℝ) (p : ℕ) : ℝ := 1 / (1 - g p)

noncomputable def fB (g : ℕ → ℝ) (p : ℕ) : ℝ := g p / (1 - g p)

noncomputable def ff (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, fA g p

noncomputable def hh (g : ℕ → ℝ) (k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, fB g p

lemma fA_add_fB {g : ℕ → ℝ} {p : ℕ} (h : g p < 1) : fA g p + fB g p = (1 + g p) / (1 - g p) := by
  have h1 : 1 - g p ≠ 0 := by linarith
  unfold fA fB
  field_simp [h1]

lemma ff_nonneg {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) {d : ℕ}
    (hd : d.primeFactors ⊆ P) : 0 ≤ ff g d := by
  refine Finset.prod_nonneg fun p hp => ?_
  have h := hg p (hd hp)
  exact div_nonneg zero_le_one (by linarith)

lemma hh_nonneg {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) {k : ℕ}
    (hk : k.primeFactors ⊆ P) : 0 ≤ hh g k := by
  refine Finset.prod_nonneg fun p hp => ?_
  have h := hg p (hk hp)
  exact div_nonneg h.1 (by linarith)

lemma abs_moebius_of_squarefree {d : ℕ} (hd : Squarefree d) :
    |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
  have h : ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  rw [← sq_abs] at h
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact h1
  · linarith [abs_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℝ)]

lemma abs_term {a b c V : ℝ} (ha : |a| = 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hV : 0 < V) :
    |a * b * c / V| = b * c / V := by
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hV, ha, abs_of_nonneg hb, abs_of_nonneg hc]
  ring

lemma sum_divisors_conv (g : ℕ → ℝ) {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, ff g d * hh g (n / d) = ∏ p ∈ n.primeFactors, (fA g p + fB g p) := by
  rw [Finset.prod_add]
  symm
  refine Finset.sum_nbij' (fun t => ∏ p ∈ t, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht' hp)
    have hdvd : ∏ p ∈ t, p ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree hn]
      exact Finset.prod_dvd_prod_of_subset t n.primeFactors id ht'
    exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne_zero⟩
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne_zero)
  · intro t ht
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (ht' hp)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1 hn)
  · intro t ht
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht' hp)
    have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod hpr
    have hdvd : ∏ p ∈ t, p ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree hn]
      exact Finset.prod_dvd_prod_of_subset t n.primeFactors id ht'
    have hne : ∏ p ∈ t, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
    have hdiv : (n / ∏ p ∈ t, p).primeFactors = n.primeFactors \ t := by
      have hq := Nat.primeFactors_div_gcd hn hne
      rw [Nat.gcd_eq_right hdvd] at hq
      rw [hq, hpf]
    have hff : ff g (∏ p ∈ t, p) = ∏ p ∈ t, fA g p := by simp only [ff, hpf]
    have hhh : hh g (n / ∏ p ∈ t, p) = ∏ p ∈ n.primeFactors \ t, fB g p := by simp only [hh, hdiv]
    rw [hff, hhh]

lemma sum_reindex (g : ℕ → ℝ) {N d : ℕ} (hN : Squarefree N) (hd : d ∣ N) (z : ℕ) :
    ∑ k ∈ N.divisors with Nat.Coprime k d ∧ d * k < z, hh g k =
      ∑ n ∈ N.divisors with d ∣ n ∧ n < z, hh g (n / d) := by
  symm
  refine Finset.sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnD, hdn, hnz⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hN0⟩ := Nat.mem_divisors.mp hnD
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hdn) hnN, hN0⟩,
      ?_, ?_⟩
    · have hsq : Squarefree (n / d * d) := by
        rw [Nat.div_mul_cancel hdn]
        exact Squarefree.squarefree_of_dvd hnN hN
      exact Nat.coprime_of_squarefree_mul hsq
    · rw [mul_comm, Nat.div_mul_cancel hdn]
      exact hnz
  · intro k hk
    obtain ⟨hkD, hcop, hkz⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, hN0⟩ := Nat.mem_divisors.mp hkD
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm hd hkN, hN0⟩, dvd_mul_right d k, hkz⟩
  · intro n hn
    obtain ⟨_, hdn, _⟩ := Finset.mem_filter.mp hn
    rw [mul_comm, Nat.div_mul_cancel hdn]
  · intro k _
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
      rw [h] at hd
      exact hN.ne_zero (by simpa using hd)
    exact Nat.mul_div_right k hd0
  · intro n _
    rfl

lemma sum_swap (g : ℕ → ℝ) {N : ℕ} (hN0 : N ≠ 0) (z : ℕ) :
    ∑ d ∈ N.divisors, ∑ n ∈ N.divisors, (if d ∣ n ∧ n < z then ff g d * hh g (n / d) else 0) =
      ∑ n ∈ N.divisors with n < z, ∑ d ∈ n.divisors, ff g d * hh g (n / d) := by
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_filter]
  have hnN : n ∣ N := (Nat.mem_divisors.mp hn).1
  have hn0 : n ≠ 0 := by
    intro h
    have h0 : 0 ∣ N := by rw [← h]; exact hnN
    exact hN0 (Nat.zero_dvd.mp h0)
  by_cases hz : n < z
  · simp only [hz, ↓reduceIte]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdn, _⟩
      exact ⟨hdn, hn0⟩
    · rintro ⟨hdn, _⟩
      exact ⟨⟨dvd_trans hdn hnN, hN0⟩, hdn, trivial⟩
  · have hemp : N.divisors.filter (fun d => d ∣ n ∧ n < z) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, h⟩
      exact hz h
    rw [hemp]
    simp [hz]

lemma pos_of_mem_divisors {N k : ℕ} (hN0 : N ≠ 0) (hk : k ∈ N.divisors) : 0 < k := by
  have hkN : k ∣ N := (Nat.mem_divisors.mp hk).1
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h] at hkN
  exact hN0 (Nat.zero_dvd.mp hkN)

lemma main_sum (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (z : ℕ) :
    ∑ d ∈ (∏ p ∈ P, p).divisors with d < z,
        ff g d * (∑ k ∈ (∏ p ∈ P, p).divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, hh g k) =
      ∑ n ∈ (∏ p ∈ P, p).divisors with n < z, ∏ p ∈ n.primeFactors, (fA g p + fB g p) := by
  set N := ∏ p ∈ P, p
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have hNpf : N.primeFactors = P := Nat.primeFactors_prod hP
  have hNsq : Squarefree N := by
    have hq : N = ∏ p ∈ N.primeFactors, p := by rw [hNpf]
    rw [hq]
    exact Nat.squarefree_prod_primeFactors N
  have hA : ∑ d ∈ N.divisors with d < z,
        ff g d * (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, hh g k) =
      ∑ d ∈ N.divisors, ∑ k ∈ N.divisors,
        (if Nat.Coprime k d ∧ d * k < z then ff g d * hh g k else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := pos_of_mem_divisors hN0 hd
    have hk : N.divisors.filter (fun k => k < z ∧ Nat.Coprime k d ∧ d * k < z) =
        N.divisors.filter (fun k => Nat.Coprime k d ∧ d * k < z) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hkm, _, h2, h3⟩
        exact ⟨hkm, h2, h3⟩
      · rintro ⟨hkm, h2, h3⟩
        exact ⟨hkm, lt_of_le_of_lt (Nat.le_mul_of_pos_left k hd0) h3, h2, h3⟩
    rw [hk, ← Finset.sum_filter, ← Finset.mul_sum]
    by_cases hz : d < z
    · simp only [hz, ↓reduceIte]
    · have hemp : N.divisors.filter (fun k => Nat.Coprime k d ∧ d * k < z) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hk', _, h3⟩
        have hk0 : 0 < k := pos_of_mem_divisors hN0 hk'
        exact hz (lt_of_le_of_lt (Nat.le_mul_of_pos_right d hk0) h3)
      rw [hemp]
      simp [hz]
  calc ∑ d ∈ N.divisors with d < z,
        ff g d * (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, hh g k)
      = ∑ d ∈ N.divisors, ∑ k ∈ N.divisors,
          (if Nat.Coprime k d ∧ d * k < z then ff g d * hh g k else 0) := hA
    _ = ∑ d ∈ N.divisors, ff g d *
          (∑ k ∈ N.divisors with Nat.Coprime k d ∧ d * k < z, hh g k) := by
          simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    _ = ∑ d ∈ N.divisors, ff g d *
          (∑ n ∈ N.divisors with d ∣ n ∧ n < z, hh g (n / d)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [sum_reindex g hNsq (Nat.mem_divisors.mp hd).1 z]
    _ = ∑ d ∈ N.divisors, ∑ n ∈ N.divisors,
          (if d ∣ n ∧ n < z then ff g d * hh g (n / d) else 0) := by
          simp_rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ n ∈ N.divisors with n < z, ∑ d ∈ n.divisors, ff g d * hh g (n / d) :=
          sum_swap g hN0 z
    _ = ∑ n ∈ N.divisors with n < z, ∏ p ∈ n.primeFactors, (fA g p + fB g p) := by
          refine Finset.sum_congr rfl fun n hn => sum_divisors_conv g
            (Squarefree.squarefree_of_dvd
              (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).1 hNsq)

end SelbergAbsSum

theorem Conjectures.Goldbach.SelbergLambdaAbsSumGeneral : (∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (g : ℕ → ℝ), (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) → ∀ z : ℕ, ∑ d ∈ (∏ p ∈ P, p).divisors with d < z, |((ArithmeticFunction.moebius d : ℤ) : ℝ) * (∏ p ∈ d.primeFactors, 1 / (1 - g p)) * (∑ k ∈ (∏ p ∈ P, p).divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, ∏ p ∈ k.primeFactors, g p / (1 - g p)) / (∑ k ∈ (∏ p ∈ P, p).divisors with k < z, ∏ p ∈ k.primeFactors, g p / (1 - g p))| = (∑ n ∈ (∏ p ∈ P, p).divisors with n < z, ∏ p ∈ n.primeFactors, (1 + g p) / (1 - g p)) / (∑ k ∈ (∏ p ∈ P, p).divisors with k < z, ∏ p ∈ k.primeFactors, g p / (1 - g p))) := by
  intro P hP g hg z
  change ∑ d ∈ (∏ p ∈ P, p).divisors with d < z,
      |((ArithmeticFunction.moebius d : ℤ) : ℝ) * SelbergAbsSum.ff g d *
        (∑ k ∈ (∏ p ∈ P, p).divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, SelbergAbsSum.hh g k) /
        (∑ k ∈ (∏ p ∈ P, p).divisors with k < z, SelbergAbsSum.hh g k)| =
    (∑ n ∈ (∏ p ∈ P, p).divisors with n < z, ∏ p ∈ n.primeFactors, (1 + g p) / (1 - g p)) /
      (∑ k ∈ (∏ p ∈ P, p).divisors with k < z, SelbergAbsSum.hh g k)
  set N := ∏ p ∈ P, p
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have hNpf : N.primeFactors = P := Nat.primeFactors_prod hP
  have hNsq : Squarefree N := by
    have hq : N = ∏ p ∈ N.primeFactors, p := by rw [hNpf]
    rw [hq]
    exact Nat.squarefree_prod_primeFactors N
  have hsub : ∀ n ∈ N.divisors, n.primeFactors ⊆ P := fun n hn => by
    rw [← hNpf]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp hn).1 hN0
  set V := ∑ k ∈ N.divisors with k < z, SelbergAbsSum.hh g k
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun k hk =>
    SelbergAbsSum.hh_nonneg hg (hsub k (Finset.mem_filter.mp hk).1)
  by_cases hV : V = 0
  · simp [hV]
  · have hVpos : 0 < V := lt_of_le_of_ne hVnn (fun h => hV h.symm)
    have hmain : ∑ d ∈ N.divisors with d < z,
        SelbergAbsSum.ff g d * (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z,
          SelbergAbsSum.hh g k) =
      ∑ n ∈ N.divisors with n < z, ∏ p ∈ n.primeFactors, (1 + g p) / (1 - g p) := by
      rw [SelbergAbsSum.main_sum g hP z]
      refine Finset.sum_congr rfl fun n hn => Finset.prod_congr rfl fun p hp => ?_
      exact SelbergAbsSum.fA_add_fB (hg p (hsub n (Finset.mem_filter.mp hn).1 hp)).2
    calc ∑ d ∈ N.divisors with d < z,
          |((ArithmeticFunction.moebius d : ℤ) : ℝ) * SelbergAbsSum.ff g d *
            (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, SelbergAbsSum.hh g k) / V|
        = ∑ d ∈ N.divisors with d < z, SelbergAbsSum.ff g d *
            (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, SelbergAbsSum.hh g k) / V := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdD : d ∈ N.divisors := (Finset.mem_filter.mp hd).1
          have hdsq : Squarefree d := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hdD).1 hNsq
          have hff : 0 ≤ SelbergAbsSum.ff g d := SelbergAbsSum.ff_nonneg hg (hsub d hdD)
          have hS : 0 ≤ ∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z,
              SelbergAbsSum.hh g k :=
            Finset.sum_nonneg fun k hk =>
              SelbergAbsSum.hh_nonneg hg (hsub k (Finset.mem_filter.mp hk).1)
          exact SelbergAbsSum.abs_term (SelbergAbsSum.abs_moebius_of_squarefree hdsq) hff hS hVpos
      _ = (∑ d ∈ N.divisors with d < z, SelbergAbsSum.ff g d *
            (∑ k ∈ N.divisors with k < z ∧ Nat.Coprime k d ∧ d * k < z, SelbergAbsSum.hh g k)) / V := by
          rw [← Finset.sum_div]
      _ = (∑ n ∈ N.divisors with n < z, ∏ p ∈ n.primeFactors, (1 + g p) / (1 - g p)) / V := by
          rw [hmain]
