import Mathlib

open Filter

namespace ErdosP256

/-! ### Section 1: Core definitions and sSup / sInf helpers -/

private noncomputable def prodSup {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup {y : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ y = ‖∏ i, (1 - z ^ a i)‖}

private noncomputable def bestFn (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ v = prodSup a}

private lemma prodSup_bddAbove {n : ℕ} (a : Fin n → ℕ) :
    BddAbove {y : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ y = ‖∏ i, (1 - z ^ a i)‖} := by
  refine ⟨(2 : ℝ) ^ n, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  calc
    ‖∏ i : Fin n, (1 - z ^ a i)‖ = ∏ i : Fin n, ‖1 - z ^ a i‖ := by rw [norm_prod]
    _ ≤ ∏ _i : Fin n, (2 : ℝ) := by
      gcongr with i
      calc
        ‖1 - z ^ a i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a i‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ a i := by simp
        _ = 2 := by rw [hz]; norm_num
    _ = (2 : ℝ) ^ n := by simp

private lemma prodSup_nonempty {n : ℕ} (a : Fin n → ℕ) :
    ({y : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ y = ‖∏ i, (1 - z ^ a i)‖}).Nonempty :=
  ⟨‖∏ i : Fin n, (1 - (1 : ℂ) ^ a i)‖, 1, by simp, rfl⟩

private lemma le_prodSup {n : ℕ} (a : Fin n → ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∏ i, (1 - z ^ a i)‖ ≤ prodSup a :=
  le_csSup (prodSup_bddAbove a) ⟨z, hz, rfl⟩

private lemma prodSup_nonneg {n : ℕ} (a : Fin n → ℕ) : 0 ≤ prodSup a :=
  le_trans (norm_nonneg _) (le_prodSup a (z := 1) (by simp))

private lemma prodSup_le {n : ℕ} (a : Fin n → ℕ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖∏ i, (1 - z ^ a i)‖ ≤ B) :
    prodSup a ≤ B := by
  refine csSup_le (prodSup_nonempty a) ?_
  rintro y ⟨z, hz, rfl⟩
  exact hB z hz

private lemma bestFn_bddBelow (n : ℕ) :
    BddBelow {v : ℝ | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ v = prodSup a} := by
  refine ⟨0, ?_⟩
  rintro v ⟨a, _, _, rfl⟩
  exact prodSup_nonneg a

private lemma bestFn_nonempty (n : ℕ) :
    ({v : ℝ | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ v = prodSup a}).Nonempty :=
  ⟨prodSup (fun _ : Fin n => (1 : ℕ)), fun _ => 1, fun _ => le_rfl, fun _ _ _ => le_rfl, rfl⟩

private lemma le_bestFn {n : ℕ} {L : ℝ}
    (hL : ∀ a : Fin n → ℕ, (∀ i, 1 ≤ a i) → Monotone a → L ≤ prodSup a) :
    L ≤ bestFn n := by
  refine le_csInf (bestFn_nonempty n) ?_
  rintro v ⟨a, ha1, ham, rfl⟩
  exact hL a ha1 ham

private lemma bestFn_le {n : ℕ} (a : Fin n → ℕ) (ha1 : ∀ i, 1 ≤ a i) (ham : Monotone a) :
    bestFn n ≤ prodSup a :=
  csInf_le (bestFn_bddBelow n) ⟨a, ha1, ham, rfl⟩

/-! ### Section 2: Lower bound Real.sqrt (2 * n) < bestFn n for all n ≥ 1 -/

private noncomputable def thetaOp (Q : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.X * Polynomial.derivative Q

private lemma thetaOp_coeff (Q : Polynomial ℤ) (k : ℕ) :
    (thetaOp Q).coeff k = (k : ℤ) * Q.coeff k := by
  cases k with
  | zero =>
    simp [thetaOp]
  | succ m =>
    simp [thetaOp, Polynomial.coeff_derivative]
    ring

private lemma thetaOp_iter_coeff (j : ℕ) (Q : Polynomial ℤ) (k : ℕ) :
    ((thetaOp^[j]) Q).coeff k = (k : ℤ) ^ j * Q.coeff k := by
  induction j generalizing Q with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', thetaOp_coeff, ih]
    ring

private lemma one_sub_X_pow_dvd_thetaOp {m : ℕ} {Q : Polynomial ℤ}
    (h : (1 - Polynomial.X) ^ (m + 1) ∣ Q) :
    (1 - Polynomial.X) ^ m ∣ thetaOp Q := by
  rcases h with ⟨R, rfl⟩
  have hder : Polynomial.derivative ((1 - Polynomial.X) ^ (m + 1) * R) =
      (1 - Polynomial.X) ^ m *
        (-(((m + 1 : ℕ) : Polynomial ℤ) * R) + (1 - Polynomial.X) * Polynomial.derivative R) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd1 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℤ) = -1 := by simp
    rw [hd1]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring
  refine ⟨Polynomial.X *
      (-(((m + 1 : ℕ) : Polynomial ℤ) * R) + (1 - Polynomial.X) * Polynomial.derivative R), ?_⟩
  unfold thetaOp
  rw [hder]
  ring

private lemma one_sub_X_pow_dvd_thetaOp_iter {n : ℕ} {Q : Polynomial ℤ}
    (h : (1 - Polynomial.X) ^ n ∣ Q) :
    ∀ j ≤ n, (1 - Polynomial.X) ^ (n - j) ∣ (thetaOp^[j]) Q := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using h
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub] at hprev
    rw [Function.iterate_succ_apply']
    exact one_sub_X_pow_dvd_thetaOp hprev

private lemma one_sub_X_dvd_one_sub_X_pow (k : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) ∣ (1 - Polynomial.X ^ k) := by
  refine ⟨∑ i ∈ Finset.range k, Polynomial.X ^ i, ?_⟩
  have h := geom_sum_mul (Polynomial.X : Polynomial ℤ) k
  linear_combination h

private lemma poly_factor_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp [zero_pow (by omega : k ≠ 0)] at hev

private lemma poly_factor_natDegree (k : ℕ) (hk : 1 ≤ k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ).natDegree = k := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℤ).natDegree = k := Polynomial.natDegree_X_pow k
  have hlt : (1 : Polynomial ℤ).natDegree < (Polynomial.X ^ k : Polynomial ℤ).natDegree := by
    simp [hdeg]; omega
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt)]
  simp [hdeg]

private lemma poly_factor_leadingCoeff (k : ℕ) (hk : 1 ≤ k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, poly_factor_natDegree k hk]
  simp [Polynomial.coeff_one, show k ≠ 0 by omega]

private lemma newton_linear_dvd (c : ℚ) (M : ℕ) :
    Polynomial.X ^ M ∣
      (1 - Polynomial.C c * Polynomial.X) *
        (∑ j ∈ Finset.range M, Polynomial.C (c ^ (j + 1)) * Polynomial.X ^ j) +
      Polynomial.derivative (1 - Polynomial.C c * Polynomial.X) := by
  have hder : Polynomial.derivative (1 - Polynomial.C c * Polynomial.X) = -Polynomial.C c := by
    simp
  rw [hder]
  have hsum : ∑ j ∈ Finset.range M, Polynomial.C (c ^ (j + 1)) * Polynomial.X ^ j =
      Polynomial.C c * ∑ j ∈ Finset.range M, (Polynomial.C c * Polynomial.X) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, pow_succ', map_mul, map_pow]
    ring
  rw [hsum]
  have hgeom := geom_sum_mul (Polynomial.C c * Polynomial.X) M
  refine ⟨-Polynomial.C (c ^ (M + 1)), ?_⟩
  have hpow : (Polynomial.C c * Polynomial.X) ^ M = Polynomial.C (c ^ M) * Polynomial.X ^ M := by
    rw [mul_pow, map_pow]
  have hring : (1 - Polynomial.C c * Polynomial.X) *
        (Polynomial.C c * ∑ j ∈ Finset.range M, (Polynomial.C c * Polynomial.X) ^ j) +
      -Polynomial.C c =
      Polynomial.C c * ((1 - Polynomial.C c * Polynomial.X) *
        (∑ j ∈ Finset.range M, (Polynomial.C c * Polynomial.X) ^ j) - 1) := by ring
  rw [hring]
  have hmul : (1 - Polynomial.C c * Polynomial.X) *
      (∑ j ∈ Finset.range M, (Polynomial.C c * Polynomial.X) ^ j) =
      1 - (Polynomial.C c * Polynomial.X) ^ M := by
    linear_combination -hgeom
  rw [hmul, hpow, pow_succ', map_mul]
  ring

private lemma newton_mul_dvd {M : ℕ} {F1 F2 P1 P2 : Polynomial ℚ}
    (h1 : Polynomial.X ^ M ∣ F1 * P1 + Polynomial.derivative F1)
    (h2 : Polynomial.X ^ M ∣ F2 * P2 + Polynomial.derivative F2) :
    Polynomial.X ^ M ∣ (F1 * F2) * (P1 + P2) + Polynomial.derivative (F1 * F2) := by
  rcases h1 with ⟨Q1, hQ1⟩
  rcases h2 with ⟨Q2, hQ2⟩
  refine ⟨F2 * Q1 + F1 * Q2, ?_⟩
  rw [Polynomial.derivative_mul]
  linear_combination F2 * hQ1 + F1 * hQ2

private lemma newton_pow_dvd (c : ℚ) (M m : ℕ) :
    Polynomial.X ^ M ∣
      (1 - Polynomial.C c * Polynomial.X) ^ m *
        (∑ j ∈ Finset.range M, Polynomial.C ((m : ℚ) * c ^ (j + 1)) * Polynomial.X ^ j) +
      Polynomial.derivative ((1 - Polynomial.C c * Polynomial.X) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hP : ∑ j ∈ Finset.range M, Polynomial.C (((m + 1 : ℕ) : ℚ) * c ^ (j + 1)) * Polynomial.X ^ j =
        (∑ j ∈ Finset.range M, Polynomial.C ((m : ℚ) * c ^ (j + 1)) * Polynomial.X ^ j) +
        (∑ j ∈ Finset.range M, Polynomial.C (c ^ (j + 1)) * Polynomial.X ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [add_mul, one_mul, map_add]
      ring
    rw [hP]
    exact newton_mul_dvd ih (newton_linear_dvd c M)

private lemma newton_prod_dvd (s : Finset ℕ) (w : ℕ → ℕ) (M : ℕ) :
    Polynomial.X ^ M ∣
      (∏ k ∈ s, (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ w k) *
        (∑ j ∈ Finset.range M,
          Polynomial.C (∑ k ∈ s, (w k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (j + 1)) * Polynomial.X ^ j) +
      Polynomial.derivative
        (∏ k ∈ s, (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hP :
        ∑ j ∈ Finset.range M,
          Polynomial.C (∑ k ∈ insert a s, (w k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (j + 1)) * Polynomial.X ^ j =
        (∑ j ∈ Finset.range M,
          Polynomial.C ((w a : ℚ) * ((a + 1 : ℕ) : ℚ) ^ (j + 1)) * Polynomial.X ^ j) +
        (∑ j ∈ Finset.range M,
          Polynomial.C (∑ k ∈ s, (w k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (j + 1)) * Polynomial.X ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_insert ha, map_add, add_mul]
    rw [hP]
    exact newton_mul_dvd (newton_pow_dvd ((a + 1 : ℕ) : ℚ) M (w a)) ih

private lemma coeff_eq_of_newton_dvd {S : ℕ} {f g P : Polynomial ℚ}
    (hf0 : f.coeff 0 = 1) (hg0 : g.coeff 0 = 1)
    (hfdeg : f.natDegree ≤ S) (hgdeg : g.natDegree ≤ S)
    (hf : Polynomial.X ^ S ∣ f * P + Polynomial.derivative f)
    (hg : Polynomial.X ^ S ∣ g * P + Polynomial.derivative g) :
    f = g := by
  have hcoeff : ∀ k : ℕ, k ≤ S → f.coeff k = g.coeff k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => rw [hf0, hg0]
      | succ r =>
        have hr : r < S := Nat.lt_of_succ_le hk
        have hfr : (f * P + Polynomial.derivative f).coeff r = 0 := by
          rcases hf with ⟨Q, hQ⟩
          rw [hQ, Polynomial.coeff_X_pow_mul']
          exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hr)
        have hgr : (g * P + Polynomial.derivative g).coeff r = 0 := by
          rcases hg with ⟨Q, hQ⟩
          rw [hQ, Polynomial.coeff_X_pow_mul']
          exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hr)
        have hfp : (f * P).coeff r = (g * P).coeff r := by
          rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp1 : p.1 < r + 1 := by
            have hadd : p.1 + p.2 = r := by simpa using hp
            omega
          rw [ih p.1 hp1 (by omega)]
        rw [Polynomial.coeff_add, Polynomial.coeff_derivative] at hfr hgr
        have heq : (f.coeff (r + 1)) * ((r : ℚ) + 1) = (g.coeff (r + 1)) * ((r : ℚ) + 1) := by
          linarith
        have hne : ((r : ℚ) + 1) ≠ 0 := by positivity
        exact mul_right_cancel₀ hne heq
  ext k
  by_cases hk : k ≤ S
  · exact hcoeff k hk
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfdeg (not_le.mp hk)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hgdeg (not_le.mp hk))]

private lemma natDegree_prod_linear_pow (s : Finset ℕ) (w : ℕ → ℕ) :
    (∏ k ∈ s, (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ w k).natDegree ≤
      ∑ k ∈ s, w k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      ((1 - Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X) ^ w a *
          ∏ k ∈ s, (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ w k).natDegree
          ≤ ((1 - Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X) ^ w a).natDegree +
            (∏ k ∈ s, (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ w k).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ w a * (1 - Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X).natDegree + ∑ k ∈ s, w k := by
        gcongr
        exact Polynomial.natDegree_pow_le
      _ ≤ w a * 1 + ∑ k ∈ s, w k := by
        have h1 : (1 - Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X).natDegree ≤ 1 := by
          calc
            (1 - Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X).natDegree
                ≤ max (1 : Polynomial ℚ).natDegree
                  (Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X).natDegree :=
              Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by
              simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
              exact le_trans Polynomial.natDegree_mul_le (by simp)
        gcongr
      _ = w a + ∑ k ∈ s, w k := by ring

private lemma pte_sum_sq_ge {n D : ℕ} (hn : 1 ≤ n) (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ D) (hc0 : P.coeff 0 = 1)
    (hdvd : (1 - Polynomial.X) ^ n ∣ P) :
    (2 * n : ℤ) ≤ ∑ k ∈ Finset.range (D + 1), (P.coeff k) ^ 2 := by
  let pos : ℕ → ℕ := fun k => (P.coeff k).toNat
  let neg : ℕ → ℕ := fun k => (-P.coeff k).toNat
  have hsub : ∀ k, (pos k : ℤ) - (neg k : ℤ) = P.coeff k := fun k => by
    dsimp [pos, neg]
    omega
  have habs : ∀ k, (pos k : ℤ) + (neg k : ℤ) = |P.coeff k| := fun k => by
    dsimp [pos, neg]
    rcases le_or_gt 0 (P.coeff k) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hvanish : ∀ j < n, ∑ k ∈ Finset.range (D + 1), (k : ℤ) ^ j * P.coeff k = 0 := by
    intro j hj
    have hd := one_sub_X_pow_dvd_thetaOp_iter hdvd j (Nat.le_of_lt hj)
    have h1 : (1 - Polynomial.X) ∣ (thetaOp^[j]) P := by
      have hpos : 1 ≤ n - j := by omega
      exact dvd_trans (dvd_pow_self _ (by omega : n - j ≠ 0)) hd
    rcases h1 with ⟨R, hR⟩
    have hev : ((thetaOp^[j]) P).eval 1 = 0 := by rw [hR]; simp
    have hdeg' : ((thetaOp^[j]) P).natDegree ≤ D := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [thetaOp_iter_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk),
        mul_zero]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg')] at hev
    simpa [thetaOp_iter_coeff] using hev
  have hpow_eq : ∀ j < n,
      ∑ k ∈ Finset.range (D + 1), (pos k : ℚ) * (k : ℚ) ^ j =
      ∑ k ∈ Finset.range (D + 1), (neg k : ℚ) * (k : ℚ) ^ j := by
    intro j hj
    have h0 := hvanish j hj
    have h1 : (∑ k ∈ Finset.range (D + 1), (k : ℤ) ^ j * ((pos k : ℤ) - (neg k : ℤ))) = 0 := by
      simpa [hsub] using h0
    have h2 : ∑ k ∈ Finset.range (D + 1), (pos k : ℤ) * (k : ℤ) ^ j =
        ∑ k ∈ Finset.range (D + 1), (neg k : ℤ) * (k : ℤ) ^ j := by
      have : ∑ k ∈ Finset.range (D + 1),
          ((pos k : ℤ) * (k : ℤ) ^ j - (neg k : ℤ) * (k : ℤ) ^ j) = 0 := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_sub_distrib, sub_eq_zero] at this
      exact this
    exact_mod_cast h2
  set S : ℕ := ∑ k ∈ Finset.range (D + 1), pos k
  have hSneg : ∑ k ∈ Finset.range (D + 1), neg k = S := by
    have h0 := hpow_eq 0 hn
    simp only [pow_zero, mul_one] at h0
    exact_mod_cast h0.symm
  have hS_ge : n ≤ S := by
    by_contra hlt
    push Not at hlt
    have hshift : ∀ j ≤ S,
        ∑ k ∈ Finset.range (D + 1), (pos k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ j =
        ∑ k ∈ Finset.range (D + 1), (neg k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ j := by
      intro j hj
      have hbin : ∀ (w : ℕ → ℕ),
          ∑ k ∈ Finset.range (D + 1), (w k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ j =
          ∑ r ∈ Finset.range (j + 1), ((Nat.choose j r : ℚ) *
            ∑ k ∈ Finset.range (D + 1), (w k : ℚ) * (k : ℚ) ^ r) := by
        intro w
        calc
          ∑ k ∈ Finset.range (D + 1), (w k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ j
              = ∑ k ∈ Finset.range (D + 1), (w k : ℚ) *
                  ∑ r ∈ Finset.range (j + 1), (k : ℚ) ^ r * (1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.cast_add, Nat.cast_one, add_pow]
          _ = ∑ k ∈ Finset.range (D + 1), ∑ r ∈ Finset.range (j + 1),
                (Nat.choose j r : ℚ) * ((w k : ℚ) * (k : ℚ) ^ r) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by simp only [one_pow, mul_one]; ring
          _ = ∑ r ∈ Finset.range (j + 1), ((Nat.choose j r : ℚ) *
                ∑ k ∈ Finset.range (D + 1), (w k : ℚ) * (k : ℚ) ^ r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      rw [hbin pos, hbin neg]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hpow_eq r (by rw [Finset.mem_range] at hr; omega)]
    let f : Polynomial ℚ :=
      ∏ k ∈ Finset.range (D + 1), (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ pos k
    let g : Polynomial ℚ :=
      ∏ k ∈ Finset.range (D + 1), (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) ^ neg k
    let Pq : Polynomial ℚ :=
      ∑ j ∈ Finset.range S,
        Polynomial.C (∑ k ∈ Finset.range (D + 1), (pos k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (j + 1)) *
          Polynomial.X ^ j
    have hf0 : f.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp [f]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun _ _ => by simp
    have hg0 : g.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp [g]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun _ _ => by simp
    have hfdeg : f.natDegree ≤ S := natDegree_prod_linear_pow (Finset.range (D + 1)) pos
    have hgdeg : g.natDegree ≤ S := by
      dsimp [g]
      rw [← hSneg]
      exact natDegree_prod_linear_pow (Finset.range (D + 1)) neg
    have hf_dvd : Polynomial.X ^ S ∣ f * Pq + Polynomial.derivative f :=
      newton_prod_dvd (Finset.range (D + 1)) pos S
    have hg_dvd : Polynomial.X ^ S ∣ g * Pq + Polynomial.derivative g := by
      have hPq : Pq = ∑ j ∈ Finset.range S,
          Polynomial.C (∑ k ∈ Finset.range (D + 1), (neg k : ℚ) * ((k + 1 : ℕ) : ℚ) ^ (j + 1)) *
            Polynomial.X ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hshift (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
      rw [hPq]
      exact newton_prod_dvd (Finset.range (D + 1)) neg S
    have hfg : f = g := coeff_eq_of_newton_dvd hf0 hg0 hfdeg hgdeg hf_dvd hg_dvd
    have hf1 : f.eval 1 = 0 := by
      dsimp [f]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos D)) ?_
      have hp0 : pos 0 = 1 := by simp [pos, hc0]
      simp [hp0]
    have hg1 : g.eval 1 ≠ 0 := by
      dsimp [g]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      cases k with
      | zero =>
        have hn0 : neg 0 = 0 := by simp [neg, hc0]
        simp [hn0]
      | succ m =>
        rw [Polynomial.eval_pow]
        refine pow_ne_zero _ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_one]
        have : (1 : ℚ) - ((m + 1 + 1 : ℕ) : ℚ) = -((m + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [this]
        exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    rw [hfg] at hf1
    exact hg1 hf1
  calc
    (2 * n : ℤ) ≤ (2 * S : ℤ) := by omega
    _ = ∑ k ∈ Finset.range (D + 1), ((pos k : ℤ) + (neg k : ℤ)) := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k ∈ Finset.range (D + 1), (pos k : ℤ)) = (S : ℤ) := by
        exact_mod_cast rfl
      have h2 : (∑ k ∈ Finset.range (D + 1), (neg k : ℤ)) = (S : ℤ) := by
        exact_mod_cast hSneg
      omega
    _ = ∑ k ∈ Finset.range (D + 1), |P.coeff k| := by
      refine Finset.sum_congr rfl fun k _ => habs k
    _ ≤ ∑ k ∈ Finset.range (D + 1), (P.coeff k) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hsq : |P.coeff k| * |P.coeff k| = (P.coeff k) ^ 2 := by rw [sq, abs_mul_abs_self]
      rw [← hsq]
      rcases eq_or_ne |P.coeff k| 0 with h0 | hne
      · simp [h0]
      · have hnn : 0 ≤ |P.coeff k| := abs_nonneg _
        have hge1 : 1 ≤ |P.coeff k| := by omega
        nlinarith

private lemma root_unity_sum_zpow {M : ℕ} (hM : 1 ≤ M) (m : ℤ)
    (hm_lo : -(M : ℤ) < m) (hm_hi : m < (M : ℤ)) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    ∑ r ∈ Finset.range M, (ζ ^ r) ^ m = if m = 0 then (M : ℂ) else 0 := by
  intro ζ
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
    have hpow : ∀ r : ℕ, (ζ ^ r) ^ m = (ζ ^ m) ^ r := fun r => by
      rw [← zpow_natCast ζ r, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    simp_rw [hpow]
    have hne : ζ ^ m ≠ 1 := by
      intro h1
      have hzm : ζ ^ m = Complex.exp (m * (2 * Real.pi * Complex.I / (M : ℂ))) := by
        rw [← Complex.exp_int_mul]
      rw [hzm, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (M : ℂ) * (2 * Real.pi * Complex.I) := by
        have := congrArg (· * (M : ℂ)) hk
        rw [mul_div_assoc', div_mul_cancel₀ _ hM0] at this
        linear_combination this
      have hmk : (m : ℂ) = (k : ℂ) * (M : ℂ) := mul_right_cancel₀ hpiI hmul
      have hmk_int : m = k * (M : ℤ) := by exact_mod_cast hmk
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · nlinarith
      · simp at hmk_int; exact hm hmk_int
      · nlinarith
    have hMpow : (ζ ^ m) ^ M = 1 := by
      rw [← zpow_natCast (ζ ^ m) M, ← zpow_mul, mul_comm, zpow_mul]
      have hζM : ζ ^ (M : ℤ) = 1 := by
        rw [zpow_natCast]
        rw [← Complex.exp_nat_mul]
        have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hM0, Complex.exp_two_pi_mul_I]
      rw [hζM, one_zpow]
    have hgeom := geom_sum_mul (ζ ^ m) M
    rw [hMpow, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hne)

private lemma lower_bound_prodSup {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) (ha1 : ∀ i, 1 ≤ a i) :
    Real.sqrt (2 * (n : ℝ) + 1) ≤ prodSup a := by
  let P : Polynomial ℤ := ∏ i : Fin n, (1 - Polynomial.X ^ a i)
  let D : ℕ := ∑ i : Fin n, a i
  have hD_ge : n ≤ D := by
    calc
      n = ∑ _i : Fin n, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin n, a i := Finset.sum_le_sum fun i _ => ha1 i
  have hD_pos : 1 ≤ D := le_trans hn hD_ge
  have hP_deg : P.natDegree = D := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => poly_factor_ne_zero (a i) (ha1 i))]
    exact Finset.sum_congr rfl fun i _ => poly_factor_natDegree (a i) (ha1 i)
  have hP_lc : P.coeff D = (-1 : ℤ) ^ n := by
    rw [← hP_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_prod]
    calc
      ∏ i : Fin n, (1 - Polynomial.X ^ a i : Polynomial ℤ).leadingCoeff
          = ∏ _i : Fin n, (-1 : ℤ) :=
        Finset.prod_congr rfl fun i _ => poly_factor_leadingCoeff (a i) (ha1 i)
      _ = (-1 : ℤ) ^ n := by simp
  have hP_c0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [zero_pow (by have := ha1 i; omega : a i ≠ 0)]
  have hP_dvd : (1 - Polynomial.X) ^ n ∣ P := by
    have : (1 - Polynomial.X : Polynomial ℤ) ^ n = ∏ _i : Fin n, (1 - Polynomial.X) := by simp
    rw [this]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => one_sub_X_dvd_one_sub_X_pow (a i)
  have hsq : (2 * n : ℤ) ≤ ∑ k ∈ Finset.range (D + 1), (P.coeff k) ^ 2 :=
    pte_sum_sq_ge hn P (le_of_eq hP_deg) hP_c0 hP_dvd
  -- Finite Parseval with weight W(z) = 1 + (-1)^n * Re(z^D) over M = 2 * D + 1 roots of unity
  let M : ℕ := 2 * D + 1
  have hM_pos : 1 ≤ M := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    have : (2 * Real.pi * Complex.I / (M : ℂ)) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hP_eval : ∀ z : ℂ, ∏ i : Fin n, (1 - z ^ a i) =
      ∑ k ∈ Finset.range (D + 1), (P.coeff k : ℂ) * z ^ k := by
    intro z
    have hmap : (P.map (Int.castRingHom ℂ)).eval z = ∏ i : Fin n, (1 - z ^ a i) := by
      dsimp [P]
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [← hmap, Polynomial.eval_eq_sum_range' (n := D + 1)]
    · refine Finset.sum_congr rfl fun k _ => by simp
    · exact Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le (le_of_eq hP_deg))
  let sgn : ℝ := (-1 : ℝ) ^ n
  let W : ℂ → ℝ := fun z => 1 + sgn * (z ^ D).re
  have hW_nonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ W z := by
    intro z hz
    dsimp [W, sgn]
    have hre : |(z ^ D).re| ≤ 1 := by
      calc
        |(z ^ D).re| ≤ ‖z ^ D‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ D := norm_pow _ _
        _ = 1 := by rw [hz, one_pow]
    have hsgn : |(-1 : ℝ) ^ n| = 1 := by simp
    have hmul : |(-1 : ℝ) ^ n * (z ^ D).re| ≤ 1 := by
      rw [abs_mul, hsgn, one_mul]; exact hre
    linarith [(abs_le.mp hmul).1]
  -- Complex identity for |P(z)|^2 * W(z) on |z| = 1
  have h_ident : ∀ z : ℂ, ‖z‖ = 1 →
      ((‖∏ i : Fin n, (1 - z ^ a i)‖ ^ 2 * W z : ℝ) : ℂ) =
      (∑ k ∈ Finset.range (D + 1), (P.coeff k : ℂ) * z ^ (k : ℤ)) *
      (∑ j ∈ Finset.range (D + 1), (P.coeff j : ℂ) * z ^ (-(j : ℤ))) *
      (1 + ((sgn : ℂ) / 2) * (z ^ (D : ℤ) + z ^ (-(D : ℤ)))) := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hstar : starRingEnd ℂ z = z⁻¹ := by
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hnormsq : ((‖∏ i : Fin n, (1 - z ^ a i)‖ ^ 2 : ℝ) : ℂ) =
        (∑ k ∈ Finset.range (D + 1), (P.coeff k : ℂ) * z ^ (k : ℤ)) *
        (∑ j ∈ Finset.range (D + 1), (P.coeff j : ℂ) * z ^ (-(j : ℤ))) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hP_eval z]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast, map_pow, hstar, zpow_neg, zpow_natCast, inv_pow]
    have hW_c : ((W z : ℝ) : ℂ) =
        1 + ((sgn : ℂ) / 2) * (z ^ (D : ℤ) + z ^ (-(D : ℤ))) := by
      dsimp [W]
      push_cast
      have hre : ((z ^ D).re : ℂ) = (z ^ D + starRingEnd ℂ (z ^ D)) / 2 := by
        rw [Complex.add_conj]
        push_cast; ring
      rw [hre, map_pow, hstar, zpow_neg, zpow_natCast, inv_pow]
      ring
    rw [Complex.ofReal_mul, hnormsq, hW_c]
  -- Evaluate the sum of W(ζ^r) over r < M
  have hsum_W : ∑ r ∈ Finset.range M, W (ζ ^ r) = (M : ℝ) := by
    have hsum_zD : ∑ r ∈ Finset.range M, (ζ ^ r) ^ (D : ℤ) = 0 := by
      have h := root_unity_sum_zpow hM_pos (D : ℤ) (by omega) (by omega)
      have hD0 : D ≠ 0 := by omega
      simpa [ζ, hD0] using h
    have hre : ∑ r ∈ Finset.range M, ((ζ ^ r) ^ D).re = 0 := by
      have : (∑ r ∈ Finset.range M, (ζ ^ r) ^ D).re = 0 := by
        have h1 : ∑ r ∈ Finset.range M, (ζ ^ r) ^ D = 0 := by
          simpa [zpow_natCast] using hsum_zD
        rw [h1, Complex.zero_re]
      simpa [Complex.re_sum] using this
    dsimp [W]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hre]
    simp
  -- Evaluate the weighted Parseval sum over r < M
  have hsum_parseval :
      ∑ r ∈ Finset.range M, ‖∏ i : Fin n, (1 - (ζ ^ r) ^ a i)‖ ^ 2 * W (ζ ^ r) =
      (M : ℝ) * ((∑ k ∈ Finset.range (D + 1), ((P.coeff k : ℝ) ^ 2)) + 1) := by
    have hC :
        ((∑ r ∈ Finset.range M, ‖∏ i : Fin n, (1 - (ζ ^ r) ^ a i)‖ ^ 2 * W (ζ ^ r) : ℝ) : ℂ) =
        ((M : ℝ) * ((∑ k ∈ Finset.range (D + 1), ((P.coeff k : ℝ) ^ 2)) + 1) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hstep : ∀ r ∈ Finset.range M,
          ((‖∏ i : Fin n, (1 - (ζ ^ r) ^ a i)‖ ^ 2 * W (ζ ^ r) : ℝ) : ℂ) =
          ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) +
                ((sgn : ℂ) / 2) * (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) + (D : ℤ)) +
                ((sgn : ℂ) / 2) * (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) - (D : ℤ))) := by
        intro r _
        have hzr : ‖ζ ^ r‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
        have hzr_ne : ζ ^ r ≠ 0 := pow_ne_zero r hζ_ne
        rw [h_ident (ζ ^ r) hzr, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (ζ ^ r) ^ (k : ℤ) * (ζ ^ r) ^ (-(j : ℤ)) = (ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) := by
          rw [← zpow_add₀ hzr_ne, sub_eq_add_neg]
        have h2 : (ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) * (ζ ^ r) ^ (D : ℤ) =
            (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) + (D : ℤ)) := by
          rw [← zpow_add₀ hzr_ne]
        have h3 : (ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) * (ζ ^ r) ^ (-(D : ℤ)) =
            (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) - (D : ℤ)) := by
          rw [← zpow_add₀ hzr_ne]
          rfl
        calc
          (P.coeff k : ℂ) * (ζ ^ r) ^ (k : ℤ) * ((P.coeff j : ℂ) * (ζ ^ r) ^ (-(j : ℤ))) *
              (1 + (sgn : ℂ) / 2 * ((ζ ^ r) ^ (D : ℤ) + (ζ ^ r) ^ (-(D : ℤ))))
              = (P.coeff k : ℂ) * (P.coeff j : ℂ) *
                ((ζ ^ r) ^ (k : ℤ) * (ζ ^ r) ^ (-(j : ℤ))) *
                (1 + (sgn : ℂ) / 2 * ((ζ ^ r) ^ (D : ℤ) + (ζ ^ r) ^ (-(D : ℤ)))) := by ring
          _ = (P.coeff k : ℂ) * (P.coeff j : ℂ) * (ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) *
                (1 + (sgn : ℂ) / 2 * ((ζ ^ r) ^ (D : ℤ) + (ζ ^ r) ^ (-(D : ℤ)))) := by rw [h1]
          _ = (P.coeff k : ℂ) * (P.coeff j : ℂ) *
                ((ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) +
                  (sgn : ℂ) / 2 * ((ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) * (ζ ^ r) ^ (D : ℤ)) +
                  (sgn : ℂ) / 2 * ((ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) * (ζ ^ r) ^ (-(D : ℤ)))) := by
                ring
          _ = _ := by rw [h2, h3]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have hswap : ∀ k ∈ Finset.range (D + 1),
          ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((ζ ^ r) ^ ((k : ℤ) - (j : ℤ)) +
                ((sgn : ℂ) / 2) * (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) + (D : ℤ)) +
                ((sgn : ℂ) / 2) * (ζ ^ r) ^ ((k : ℤ) - (j : ℤ) - (D : ℤ))) =
          ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((if (k : ℤ) - (j : ℤ) = 0 then (M : ℂ) else 0) +
                ((sgn : ℂ) / 2) * (if (k : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0) +
                ((sgn : ℂ) / 2) * (if (k : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0)) := by
        intro k hk
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [root_unity_sum_zpow hM_pos ((k : ℤ) - (j : ℤ)) (by omega) (by omega),
            root_unity_sum_zpow hM_pos ((k : ℤ) - (j : ℤ) + (D : ℤ)) (by omega) (by omega),
            root_unity_sum_zpow hM_pos ((k : ℤ) - (j : ℤ) - (D : ℤ)) (by omega) (by omega)]
      rw [Finset.sum_congr rfl hswap]
      -- Simplify the three diagonal / corner sums
      have hterm1 : ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          (P.coeff k : ℂ) * (P.coeff j : ℂ) * (if (k : ℤ) - (j : ℤ) = 0 then (M : ℂ) else 0) =
          (M : ℂ) * ∑ k ∈ Finset.range (D + 1), (P.coeff k : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hcond : ∀ j : ℕ, ((k : ℤ) - (j : ℤ) = 0) ↔ j = k := fun j => by omega
        simp_rw [hcond, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' (Finset.range (D + 1)) k, ite_eq_left_iff.mpr fun h => absurd hk h]
        ring
      have hterm2 : ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          (P.coeff k : ℂ) * (P.coeff j : ℂ) *
            ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0)) =
          (M : ℂ) / 2 := by
        have hcond : ∀ k ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D + 1),
            ((k : ℤ) - (j : ℤ) + (D : ℤ) = 0) ↔ k = 0 ∧ j = D := by
          intro k hk j hj
          have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          omega
        calc
          ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
              (P.coeff k : ℂ) * (P.coeff j : ℂ) *
                ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0))
              = ∑ k ∈ Finset.range (D + 1),
                  if k = 0 then
                    (P.coeff 0 : ℂ) * (P.coeff D : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ))
                  else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            by_cases hk0 : k = 0
            · subst hk0
              simp only [ite_true]
              have hc : ∀ j ∈ Finset.range (D + 1),
                  (P.coeff 0 : ℂ) * (P.coeff j : ℂ) *
                    ((sgn : ℂ) / 2 * (if ((0 : ℕ) : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0)) =
                  if j = D then (P.coeff 0 : ℂ) * (P.coeff D : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ))
                  else 0 := by
                intro j hj
                simp only [hcond 0 hk j hj, true_and]
                by_cases hjD : j = D
                · subst hjD; simp
                · simp [hjD]
              rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Finset.range (D + 1)) D]
              simp [Finset.mem_range.mpr (Nat.lt_succ_self D)]
            · simp only [hk0, ite_false]
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [hcond k hk j hj, hk0, false_and, ite_false, mul_zero]
          _ = (P.coeff 0 : ℂ) * (P.coeff D : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ)) := by
            rw [Finset.sum_ite_eq' (Finset.range (D + 1)) 0]
            simp [Finset.mem_range.mpr (Nat.succ_pos D)]
          _ = (M : ℂ) / 2 := by
            rw [hP_c0, hP_lc]
            dsimp [sgn]
            push_cast
            have hs : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination ((M : ℂ) / 2) * hs
      have hterm3 : ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          (P.coeff k : ℂ) * (P.coeff j : ℂ) *
            ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0)) =
          (M : ℂ) / 2 := by
        have hcond : ∀ k ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D + 1),
            ((k : ℤ) - (j : ℤ) - (D : ℤ) = 0) ↔ k = D ∧ j = 0 := by
          intro k hk j hj
          have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          omega
        calc
          ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
              (P.coeff k : ℂ) * (P.coeff j : ℂ) *
                ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0))
              = ∑ k ∈ Finset.range (D + 1),
                  if k = D then
                    (P.coeff D : ℂ) * (P.coeff 0 : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ))
                  else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            by_cases hkD : k = D
            · subst hkD
              simp only [ite_true]
              have hc : ∀ j ∈ Finset.range (D + 1),
                  (P.coeff D : ℂ) * (P.coeff j : ℂ) *
                    ((sgn : ℂ) / 2 * (if (D : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0)) =
                  if j = 0 then (P.coeff D : ℂ) * (P.coeff 0 : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ))
                  else 0 := by
                intro j hj
                simp only [hcond D hk j hj, true_and]
                by_cases hj0 : j = 0
                · subst hj0; simp
                · simp [hj0]
              rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Finset.range (D + 1)) 0]
              simp [Finset.mem_range.mpr (Nat.succ_pos D)]
            · simp only [hkD, ite_false]
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [hcond k hk j hj, hkD, false_and, ite_false, mul_zero]
          _ = (P.coeff D : ℂ) * (P.coeff 0 : ℂ) * ((sgn : ℂ) / 2 * (M : ℂ)) := by
            rw [Finset.sum_ite_eq' (Finset.range (D + 1)) D]
            simp [Finset.mem_range.mpr (Nat.lt_succ_self D)]
          _ = (M : ℂ) / 2 := by
            rw [hP_c0, hP_lc]
            dsimp [sgn]
            push_cast
            have hs : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination ((M : ℂ) / 2) * hs
      have hsplit :
          ∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((if (k : ℤ) - (j : ℤ) = 0 then (M : ℂ) else 0) +
                ((sgn : ℂ) / 2) * (if (k : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0) +
                ((sgn : ℂ) / 2) * (if (k : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0)) =
          (∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) * (if (k : ℤ) - (j : ℤ) = 0 then (M : ℂ) else 0)) +
          (∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) + (D : ℤ) = 0 then (M : ℂ) else 0))) +
          (∑ k ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            (P.coeff k : ℂ) * (P.coeff j : ℂ) *
              ((sgn : ℂ) / 2 * (if (k : ℤ) - (j : ℤ) - (D : ℤ) = 0 then (M : ℂ) else 0))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit, hterm1, hterm2, hterm3]
      push_cast
      ring
    exact_mod_cast hC
  -- Compare Parseval sum with (prodSup a)^2 * M
  have hle : (M : ℝ) * (2 * (n : ℝ) + 1) ≤ (prodSup a) ^ 2 * (M : ℝ) := by
    have hsq_real : (2 * (n : ℝ)) ≤ ∑ k ∈ Finset.range (D + 1), ((P.coeff k : ℝ) ^ 2) := by
      exact_mod_cast hsq
    calc
      (M : ℝ) * (2 * (n : ℝ) + 1)
          ≤ (M : ℝ) * ((∑ k ∈ Finset.range (D + 1), ((P.coeff k : ℝ) ^ 2)) + 1) := by
        gcongr
      _ = ∑ r ∈ Finset.range M, ‖∏ i : Fin n, (1 - (ζ ^ r) ^ a i)‖ ^ 2 * W (ζ ^ r) :=
        hsum_parseval.symm
      _ ≤ ∑ r ∈ Finset.range M, (prodSup a) ^ 2 * W (ζ ^ r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hzr : ‖ζ ^ r‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_prodSup a hzr) 2) (hW_nonneg (ζ ^ r) hzr)
      _ = (prodSup a) ^ 2 * (M : ℝ) := by rw [← Finset.mul_sum, hsum_W]
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_le : 2 * (n : ℝ) + 1 ≤ (prodSup a) ^ 2 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨prodSup_nonneg a, hsq_le⟩

private lemma lower_bound_bestFn {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (n : ℝ)) < bestFn n := by
  have hlt : Real.sqrt (2 * (n : ℝ)) < Real.sqrt (2 * (n : ℝ) + 1) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact lt_of_lt_of_le hlt (le_bestFn fun a ha1 _ => lower_bound_prodSup hn a ha1)

/-! ### Section 3: Poisson kernel lemma (cosine lower bound -> product upper bound) -/

private lemma norm_one_sub_exp_sq_le {r : ℝ} (hr0 : 0 < r) (φ : ℝ) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 ≤
      r⁻¹ * ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
  have h1 : ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos φ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  have h2 : ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * r * Real.cos φ + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  rw [h1, h2]
  rw [le_inv_mul_iff₀ hr0]
  nlinarith [sq_nonneg (1 - r)]

private lemma hasSum_log_norm_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    HasSum (fun m : ℕ => r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * φ))
      (-Real.log ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by
  let w : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hw : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hC : HasSum (fun n : ℕ => w ^ n / (n : ℂ)) (-Complex.log (1 - w)) :=
    Complex.hasSum_taylorSeries_neg_log hw
  have hshift : HasSum (fun m : ℕ => w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-Complex.log (1 - w)) := by
    rw [← hasSum_nat_add_iff' 1] at hC
    simpa using hC
  have hre := Complex.reCLM.hasSum hshift
  have hlog : (Complex.reCLM (-Complex.log (1 - w))) = -Real.log ‖1 - w‖ := by
    simp [Complex.log_re]
  rw [hlog] at hre
  refine hre.congr_fun fun m => ?_
  symm
  change (w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re = _
  dsimp [w]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have harg : ((m + 1 : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) =
      ((((m + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  have hcast : ((r : ℂ) ^ (m + 1) * Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I)) /
      ((m + 1 : ℕ) : ℂ) =
      ((r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I) := by
    push_cast; ring
  rw [hcast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma poisson_prodSup_le {N : ℕ} (hN : 2 ≤ N) (b : Fin N → ℕ)
    {c0 : ℝ}
    (hcos : ∀ x : ℝ, -c0 ≤ ∑ i : Fin N, Real.cos ((b i : ℝ) * x)) :
    prodSup b ≤ Real.exp (1 + c0 * Real.log (N : ℝ)) := by
  refine prodSup_le b fun z hz => ?_
  let θ : ℝ := z.arg
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa [θ] using h.symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := 1 - 1 / (N : ℝ)
  have hr_half : (1 / 2 : ℝ) ≤ r := by
    dsimp [r]
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    dsimp [r]
    have : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
    linarith
  have h1mr : 1 - r = 1 / (N : ℝ) := by dsimp [r]; ring
  -- Pointwise norm bound via r
  have hnorm_sq : ‖∏ i : Fin N, (1 - z ^ b i)‖ ^ 2 ≤
      (r⁻¹) ^ N * ∏ i : Fin N, ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    calc
      ∏ i : Fin N, ‖1 - z ^ b i‖ ^ 2
          ≤ ∏ i : Fin N, (r⁻¹ * ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2) := by
        gcongr with i
        have hzb : z ^ b i = Complex.exp ((((b i : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [hz_eq, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rw [hzb]
        exact norm_one_sub_exp_sq_le hr0 ((b i : ℝ) * θ)
      _ = (r⁻¹) ^ N * ∏ i : Fin N, ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Bound the log of the product using Taylor series + cosine lower bound
  have hsum_i : ∀ i : Fin N,
      HasSum (fun m : ℕ => r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((m + 1 : ℕ) : ℝ) * ((b i : ℝ) * θ)))
        (-Real.log ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖) :=
    fun i => hasSum_log_norm_one_sub hr0 hr1 ((b i : ℝ) * θ)
  have hsum_all : HasSum (fun m : ℕ => ∑ i : Fin N,
      r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * ((b i : ℝ) * θ)))
      (∑ i : Fin N, -Real.log ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖) :=
    hasSum_sum fun i _ => hsum_i i
  have hsum_geom : HasSum (fun m : ℕ => r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
    have habs : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_c0 : HasSum (fun m : ℕ => -c0 * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)))
      (-c0 * (-Real.log (1 - r))) :=
    hsum_geom.mul_left (-c0)
  have hterm_le : ∀ m : ℕ, -c0 * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ i : Fin N, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
        Real.cos (((m + 1 : ℕ) : ℝ) * ((b i : ℝ) * θ)) := by
    intro m
    rw [← Finset.mul_sum]
    have hcoeff : 0 ≤ r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by positivity
    have hcs : -c0 ≤ ∑ i : Fin N, Real.cos (((m + 1 : ℕ) : ℝ) * ((b i : ℝ) * θ)) := by
      have h := hcos (((m + 1 : ℕ) : ℝ) * θ)
      refine le_trans h (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => by congr 1; ring
    have := mul_le_mul_of_nonneg_left hcs hcoeff
    linarith
  have hneg_log_ge : -c0 * (-Real.log (1 - r)) ≤
      ∑ i : Fin N, -Real.log ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ :=
    hasSum_le hterm_le hsum_c0 hsum_all
  have hlog_prod_le : ∑ i : Fin N,
      Real.log ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ≤
      c0 * Real.log (N : ℝ) := by
    rw [h1mr, one_div, Real.log_inv] at hneg_log_ge
    rw [Finset.sum_neg_distrib] at hneg_log_ge
    linarith
  -- Exponentiate the log bound
  have hpos_i : ∀ i : Fin N,
      0 < ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ := by
    intro i
    have h1 : 1 - r ≤ ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ := by
      have htr := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I))
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0),
          Complex.norm_exp_ofReal_mul_I, mul_one] at htr
      exact htr
    linarith
  have hprod_le : ∏ i : Fin N,
      ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ≤
      Real.exp (c0 * Real.log (N : ℝ)) := by
    have heq : ∏ i : Fin N, ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ =
        Real.exp (∑ i : Fin N, Real.log ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos_i i)).symm
    rw [heq]
    exact Real.exp_le_exp.mpr hlog_prod_le
  -- Bound (r⁻¹)^N ≤ exp 2
  have hrinv_le : (r⁻¹) ^ N ≤ Real.exp 2 := by
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
    have hlog_rinv : Real.log (r⁻¹) ≤ 2 / (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hr_inv_pos
      have h2 : r⁻¹ - 1 = (1 / (N : ℝ)) / r := by
        rw [← h1mr]
        have hrne : r ≠ 0 := ne_of_gt hr0
        field_simp [hrne]
      have h3 : (1 / (N : ℝ)) / r ≤ (1 / (N : ℝ)) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_half
      have h4 : (1 / (N : ℝ)) / (1 / 2) = 2 / (N : ℝ) := by ring
      linarith
    have hN_log : (N : ℝ) * Real.log (r⁻¹) ≤ 2 := by
      calc
        (N : ℝ) * Real.log (r⁻¹) ≤ (N : ℝ) * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_rinv (le_of_lt hN_pos)
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hN_pos)
    calc
      (r⁻¹) ^ N = Real.exp ((N : ℝ) * Real.log (r⁻¹)) := by
        rw [Real.exp_nat_mul, Real.exp_log hr_inv_pos]
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hN_log
  -- Combine both bounds
  have hsq_final : ‖∏ i : Fin N, (1 - z ^ b i)‖ ^ 2 ≤
      (Real.exp (1 + c0 * Real.log (N : ℝ))) ^ 2 := by
    have hprod_sq : ∏ i : Fin N,
        ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 ≤
        (Real.exp (c0 * Real.log (N : ℝ))) ^ 2 := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => le_of_lt (hpos_i i)) hprod_le 2
    calc
      ‖∏ i : Fin N, (1 - z ^ b i)‖ ^ 2
          ≤ (r⁻¹) ^ N * ∏ i : Fin N,
              ‖1 - (r : ℂ) * Complex.exp (((b i : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 := hnorm_sq
      _ ≤ Real.exp 2 * (Real.exp (c0 * Real.log (N : ℝ))) ^ 2 := by
        exact mul_le_mul hrinv_le hprod_sq
          (Finset.prod_nonneg fun i _ => sq_nonneg _) (le_of_lt (Real.exp_pos 2))
      _ = (Real.exp (1 + c0 * Real.log (N : ℝ))) ^ 2 := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
  nlinarith [norm_nonneg (∏ i : Fin N, (1 - z ^ b i)), Real.exp_pos (1 + c0 * Real.log (N : ℝ))]

/-! ### Section 4A: Dirichlet kernel and trigonometric helpers -/

private noncomputable def dirichlet (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * x)

private lemma dirichlet_telescope (m : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * (dirichlet m x + 1 / 2) = Real.sin (((m : ℝ) + 1 / 2) * x) := by
  induction m with
  | zero =>
    simp [dirichlet]
    ring_nf
  | succ m ih =>
    unfold dirichlet at ih ⊢
    rw [Finset.sum_range_succ]
    have hstep : 2 * Real.sin (x / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * x) - Real.sin (((m : ℝ) + 1 / 2) * x) := by
      have hadd := Real.sin_add (((m + 1 : ℕ) : ℝ) * x) (x / 2)
      have hsub := Real.sin_sub (((m + 1 : ℕ) : ℝ) * x) (x / 2)
      have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x + x / 2 := by
        push_cast; ring
      have h2 : ((m : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x - x / 2 := by
        push_cast; ring
      rw [h1, h2, hadd, hsub]
      ring
    linarith

private lemma sum_sin_half_telescope (L : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * (∑ m ∈ Finset.range L, Real.sin (((m : ℝ) + 1 / 2) * x)) =
      1 - Real.cos ((L : ℝ) * x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : 2 * Real.sin (x / 2) * Real.sin (((L : ℝ) + 1 / 2) * x) =
        Real.cos ((L : ℝ) * x) - Real.cos (((L + 1 : ℕ) : ℝ) * x) := by
      have hadd := Real.cos_add (((L : ℝ) + 1 / 2) * x) (x / 2)
      have hsub := Real.cos_sub (((L : ℝ) + 1 / 2) * x) (x / 2)
      have h1 : ((L : ℝ) * x) = ((L : ℝ) + 1 / 2) * x - x / 2 := by ring
      have h2 : (((L + 1 : ℕ) : ℝ) * x) = ((L : ℝ) + 1 / 2) * x + x / 2 := by
        push_cast; ring
      rw [h1, h2, hadd, hsub]
      ring
    linarith

private lemma sum_sin_half_nonneg (L : ℕ) {x : ℝ} (hsin : 0 < Real.sin (x / 2)) :
    0 ≤ ∑ m ∈ Finset.range L, Real.sin (((m : ℝ) + 1 / 2) * x) := by
  have h := sum_sin_half_telescope L x
  have hcos : 0 ≤ 1 - Real.cos ((L : ℝ) * x) := by linarith [Real.cos_le_one ((L : ℝ) * x)]
  nlinarith

private lemma dirichlet_abs_le (m : ℕ) {x : ℝ} (hsin : 0 < Real.sin (x / 2)) :
    |dirichlet m x| ≤ 1 / (2 * Real.sin (x / 2)) + 1 / 2 := by
  have h := dirichlet_telescope m x
  have hne : 2 * Real.sin (x / 2) ≠ 0 := by linarith
  have heq : dirichlet m x = Real.sin (((m : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) - 1 / 2 := by
    rw [← h, mul_div_cancel_left₀ _ hne]
    ring
  rw [heq]
  have habs_den : |2 * Real.sin (x / 2)| = 2 * Real.sin (x / 2) := abs_of_pos (by linarith)
  have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  calc
    |Real.sin (((m : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) - 1 / 2|
        ≤ |Real.sin (((m : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2))| + |(1 / 2 : ℝ)| :=
      abs_sub _ _
    _ = |Real.sin (((m : ℝ) + 1 / 2) * x)| / (2 * Real.sin (x / 2)) + 1 / 2 := by
      rw [abs_div, habs_den, habs_half]
    _ ≤ 1 / (2 * Real.sin (x / 2)) + 1 / 2 := by
      gcongr
      exact Real.abs_sin_le_one _

private lemma dirichlet_ge_half (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1 / 4) :
    (m : ℝ) / 2 ≤ dirichlet m x := by
  unfold dirichlet
  have hterm : ∀ k ∈ Finset.range m, (1 / 2 : ℝ) ≤ Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    intro k hk
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hkx_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * x := by positivity
    have hkx_le : ((k + 1 : ℕ) : ℝ) * x ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hk_le hx0) hmx
    have hcos := Real.one_sub_sq_div_two_le_cos (x := ((k + 1 : ℕ) : ℝ) * x)
    nlinarith
  calc
    (m : ℝ) / 2 = ∑ _k ∈ Finset.range m, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * x) := Finset.sum_le_sum hterm

private lemma sin_half_ge_quarter {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    x / 4 ≤ Real.sin (x / 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hu : 0 < x / 2 := by linarith
    have h := Real.sin_gt_sub_cube hu
    have hsq : (x / 2) ^ 2 ≤ 1 := by nlinarith
    have hcube : (x / 2) ^ 3 / 6 ≤ x / 4 := by nlinarith
    linarith

private lemma sin_half_ge_const {x : ℝ} (hx0 : 1 / 16 ≤ x) (hxpi : x ≤ Real.pi) :
    (1 / 40 : ℝ) ≤ Real.sin (x / 2) := by
  have h1 : (1 / 40 : ℝ) < Real.sin (1 / 32) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 32)
    linarith
  have h2 : Real.sin (1 / 32) ≤ Real.sin (x / 2) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · linarith [Real.pi_pos]
    · linarith
    · linarith
  linarith

private lemma exists_Icc_pi_cos_eq (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) Real.pi, ∀ k : ℕ, Real.cos ((k : ℝ) * x) = Real.cos ((k : ℝ) * y) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌊x / (2 * Real.pi)⌋
  let u : ℝ := x - (m : ℝ) * (2 * Real.pi)
  have hu0 : 0 ≤ u := by
    dsimp [u, m]
    have h := Int.floor_le (x / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt h2pi)
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    linarith
  have hu2 : u < 2 * Real.pi := by
    dsimp [u, m]
    have h := Int.lt_floor_add_one (x / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right h h2pi
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    linarith
  have hcos_u : ∀ k : ℕ, Real.cos ((k : ℝ) * x) = Real.cos ((k : ℝ) * u) := by
    intro k
    have hx_eq : (k : ℝ) * x = (k : ℝ) * u + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [u]; push_cast; ring
    rw [hx_eq, Real.cos_add_int_mul_two_pi]
  by_cases hupi : u ≤ Real.pi
  · exact ⟨u, ⟨hu0, hupi⟩, hcos_u⟩
  · refine ⟨2 * Real.pi - u, ⟨by linarith, by linarith⟩, fun k => ?_⟩
    rw [hcos_u k]
    have hy : (k : ℝ) * (2 * Real.pi - u) = -((k : ℝ) * u) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hy, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-! ### Section 4B: Finite product space expectation, Chernoff-Hoeffding, and Chebyshev -/

private noncomputable def finAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

private lemma finAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    finAvg (fun _ : α => c) = c := by
  unfold finAvg
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [ne_of_gt hpos]

private lemma finAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    finAvg (fun x => f x + g x) = finAvg f + finAvg g := by
  unfold finAvg
  rw [Finset.sum_add_distrib, add_div]

private lemma finAvg_sum {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    finAvg (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, finAvg (f b) := by
  unfold finAvg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma finAvg_mul_const {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    finAvg (fun x => c * f x) = c * finAvg f := by
  unfold finAvg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma finAvg_le_finAvg {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    finAvg f ≤ finAvg g := by
  unfold finAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private lemma finAvg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ finAvg f := by
  unfold finAvg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private lemma finAvg_prod_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (g : (i : ι) → κ i → ℝ) :
    finAvg (fun ω : ((i : ι) → κ i) => ∏ i : ι, g i (ω i)) = ∏ i : ι, finAvg (g i) := by
  unfold finAvg
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) = 1 + u := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum] at h
  have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ) : ℝ) = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hcoeff, sq_abs] at h
  have hle := (abs_le.mp h).2
  nlinarith [sq_nonneg u]

private lemma subgaussian_tail_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (S : Finset ι) (h : (i : ι) → κ i → ℝ)
    (hzero : ∀ i ∈ S, finAvg (h i) = 0)
    (hbdd : ∀ i ∈ S, ∀ y, |h i y| ≤ 2)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (lam : ℝ) :
    finAvg (fun ω : ((i : ι) → κ i) => if lam ≤ ∑ i ∈ S, h i (ω i) then (1 : ℝ) else 0) ≤
      Real.exp (-s * lam + 4 * (S.card : ℝ) * s ^ 2) := by
  let g : (i : ι) → κ i → ℝ := fun i y => if i ∈ S then Real.exp (s * h i y) else 1
  have hmarkov : ∀ ω : ((i : ι) → κ i),
      (if lam ≤ ∑ i ∈ S, h i (ω i) then (1 : ℝ) else 0) ≤
        Real.exp (-s * lam) * ∏ i : ι, g i (ω i) := by
    intro ω
    have hprod : ∏ i : ι, g i (ω i) = Real.exp (s * ∑ i ∈ S, h i (ω i)) := by
      have hsub : ∏ i : ι, g i (ω i) = ∏ i ∈ S, g i (ω i) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ S) ?_
        intro i _ hi
        simp [g, hi]
      rw [hsub, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [g, hi]
    rw [hprod, ← Real.exp_add]
    by_cases hle : lam ≤ ∑ i ∈ S, h i (ω i)
    · simp only [hle, ite_true]
      have harg : 0 ≤ -s * lam + s * ∑ i ∈ S, h i (ω i) := by nlinarith
      exact Real.one_le_exp harg
    · simp only [hle, ite_false]
      exact le_of_lt (Real.exp_pos _)
  have hcoord : ∀ i : ι, finAvg (g i) ≤ if i ∈ S then Real.exp (4 * s ^ 2) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      have hpt : ∀ y : κ i, g i y ≤ 1 + s * h i y + 4 * s ^ 2 := by
        intro y
        dsimp [g]
        simp only [hi, ite_true]
        have hu : |s * h i y| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs0]
          have := hbdd i hi y
          nlinarith
        have hexp := exp_le_one_add_add_sq hu
        have hsq : (s * h i y) ^ 2 ≤ 4 * s ^ 2 := by
          have hab := abs_le.mp (hbdd i hi y)
          have hh : (h i y) ^ 2 ≤ 4 := by nlinarith [hab.1, hab.2]
          rw [mul_pow]
          nlinarith [sq_nonneg s]
        linarith
      calc
        finAvg (g i) ≤ finAvg (fun y => (1 + 4 * s ^ 2) + s * h i y) :=
          finAvg_le_finAvg fun y => by linarith [hpt y]
        _ = (1 + 4 * s ^ 2) + s * finAvg (h i) := by
          rw [finAvg_add, finAvg_const, finAvg_mul_const]
        _ = 1 + 4 * s ^ 2 := by rw [hzero i hi]; ring
        _ ≤ Real.exp (4 * s ^ 2) := by linarith [Real.add_one_le_exp (4 * s ^ 2)]
    · simp only [hi, ite_false]
      have : g i = fun _ => 1 := by ext y; simp [g, hi]
      rw [this, finAvg_const]
  have hprod_le : ∏ i : ι, finAvg (g i) ≤ ∏ i : ι, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) := by
    gcongr with i
    · intro i _
      exact finAvg_nonneg fun y => by
        dsimp [g]; split_ifs; exact le_of_lt (Real.exp_pos _); norm_num
    · exact hcoord i
  have hprod_eval : ∏ i : ι, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) =
      Real.exp (4 * (S.card : ℝ) * s ^ 2) := by
    have hsub : ∏ i : ι, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) =
        ∏ i ∈ S, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) ?_
      intro i _ hi
      simp [hi]
    rw [hsub]
    have hcongr : ∏ i ∈ S, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) =
        ∏ _i ∈ S, Real.exp (4 * s ^ 2) :=
      Finset.prod_congr rfl fun i hi => by simp [hi]
    rw [hcongr, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1; ring
  have h1 : finAvg (fun ω : ((i : ι) → κ i) => if lam ≤ ∑ i ∈ S, h i (ω i) then (1 : ℝ) else 0) ≤
      finAvg (fun ω : ((i : ι) → κ i) => Real.exp (-s * lam) * ∏ i : ι, g i (ω i)) :=
    finAvg_le_finAvg hmarkov
  have h2 : finAvg (fun ω : ((i : ι) → κ i) => Real.exp (-s * lam) * ∏ i : ι, g i (ω i)) =
      Real.exp (-s * lam) * ∏ i : ι, finAvg (g i) := by
    rw [finAvg_mul_const, finAvg_prod_coord]
  calc
    finAvg (fun ω : ((i : ι) → κ i) => if lam ≤ ∑ i ∈ S, h i (ω i) then (1 : ℝ) else 0)
        ≤ Real.exp (-s * lam) * ∏ i : ι, finAvg (g i) := by linarith [h1, h2]
    _ ≤ Real.exp (-s * lam) * ∏ i : ι, (if i ∈ S then Real.exp (4 * s ^ 2) else 1) :=
      mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-s * lam + 4 * (S.card : ℝ) * s ^ 2) := by
      rw [hprod_eval, ← Real.exp_add]

private lemma chebyshev_sum_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (h : (i : ι) → κ i → ℝ) (v : ι → ℝ)
    (hzero : ∀ i, finAvg (h i) = 0)
    (hv : ∀ i, ∀ y, (h i y) ^ 2 ≤ v i)
    {lam : ℝ} (hlam : 0 < lam) :
    finAvg (fun ω : ((i : ι) → κ i) => if lam < |∑ i : ι, h i (ω i)| then (1 : ℝ) else 0) ≤
      (∑ i : ι, v i) / lam ^ 2 := by
  have hmarkov : ∀ ω : ((i : ι) → κ i),
      (if lam < |∑ i : ι, h i (ω i)| then (1 : ℝ) else 0) ≤
        (1 / lam ^ 2) * (∑ i : ι, h i (ω i)) ^ 2 := by
    intro ω
    by_cases hlt : lam < |∑ i : ι, h i (ω i)|
    · simp only [hlt, ite_true]
      have hsq : lam ^ 2 ≤ (∑ i : ι, h i (ω i)) ^ 2 := by
        have h1 : lam ^ 2 ≤ |∑ i : ι, h i (ω i)| ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hlam) (le_of_lt hlt) 2
        rwa [sq_abs] at h1
      have hpos : 0 < lam ^ 2 := sq_pos_of_pos hlam
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
      exact hsq
    · simp only [hlt, ite_false]
      positivity
  have hcross : ∀ p q : ι,
      finAvg (fun ω : ((i : ι) → κ i) => h p (ω p) * h q (ω q)) =
        if p = q then finAvg (fun y => (h p y) ^ 2) else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true]
      let g : (i : ι) → κ i → ℝ := fun i y => if i = p then (h i y) ^ 2 else 1
      have hfun : (fun ω : ((i : ι) → κ i) => h p (ω p) * h p (ω p)) =
          (fun ω : ((i : ι) → κ i) => ∏ i : ι, g i (ω i)) := by
        ext ω
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ω i)) (Finset.mem_univ p)]
        have hgp : g p (ω p) = (h p (ω p)) ^ 2 := by simp [g]
        have hrest : ∏ i ∈ (Finset.univ : Finset ι).erase p, g i (ω i) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [g, (Finset.mem_erase.mp hi).1]
        rw [hgp, hrest, mul_one, sq]
      rw [hfun, finAvg_prod_coord]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => finAvg (g i)) (Finset.mem_univ p)]
      have hgp : g p = fun y => (h p y) ^ 2 := by ext y; simp [g]
      have hrest : ∏ i ∈ (Finset.univ : Finset ι).erase p, finAvg (g i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have : g i = fun _ => 1 := by ext y; simp [g, (Finset.mem_erase.mp hi).1]
        rw [this, finAvg_const]
      rw [hgp, hrest, mul_one]
    · simp only [hpq, ite_false]
      let g : (i : ι) → κ i → ℝ :=
        fun i y => if i = p then h i y else if i = q then h i y else 1
      have hfun : (fun ω : ((i : ι) → κ i) => h p (ω p) * h q (ω q)) =
          (fun ω : ((i : ι) → κ i) => ∏ i : ι, g i (ω i)) := by
        ext ω
        have hp_mem : p ∈ (Finset.univ : Finset ι) := Finset.mem_univ p
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ω i)) hp_mem]
        have hgp : g p (ω p) = h p (ω p) := by simp [g]
        rw [hgp]
        congr 1
        have hq_mem : q ∈ (Finset.univ : Finset ι).erase p :=
          Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
        rw [← Finset.mul_prod_erase _ (fun i => g i (ω i)) hq_mem]
        have hgq : g q (ω q) = h q (ω q) := by simp [g, Ne.symm hpq]
        rw [hgq]
        have hrest : ∏ i ∈ ((Finset.univ : Finset ι).erase p).erase q, g i (ω i) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have h1 : i ≠ q := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g, h1, h2]
        rw [hrest, mul_one]
      rw [hfun, finAvg_prod_coord]
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      have : g p = h p := by ext y; simp [g]
      rw [this, hzero p]
  have hvar : finAvg (fun ω : ((i : ι) → κ i) => (∑ i : ι, h i (ω i)) ^ 2) ≤ ∑ i : ι, v i := by
    have hexp : (fun ω : ((i : ι) → κ i) => (∑ i : ι, h i (ω i)) ^ 2) =
        fun ω : ((i : ι) → κ i) => ∑ p : ι, ∑ q : ι, h p (ω p) * h q (ω q) := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    have hsum1 : finAvg (fun ω : ((i : ι) → κ i) => ∑ p : ι, ∑ q : ι, h p (ω p) * h q (ω q)) =
        ∑ p : ι, finAvg (fun ω : ((i : ι) → κ i) => ∑ q : ι, h p (ω p) * h q (ω q)) :=
      finAvg_sum Finset.univ (fun p (ω : (i : ι) → κ i) => ∑ q : ι, h p (ω p) * h q (ω q))
    rw [hexp, hsum1]
    have hsum2 : ∀ p : ι,
        finAvg (fun ω : ((i : ι) → κ i) => ∑ q : ι, h p (ω p) * h q (ω q)) =
          ∑ q : ι, finAvg (fun ω : ((i : ι) → κ i) => h p (ω p) * h q (ω q)) :=
      fun p => finAvg_sum Finset.univ (fun q (ω : (i : ι) → κ i) => h p (ω p) * h q (ω q))
    calc
      ∑ p : ι, finAvg (fun ω : ((i : ι) → κ i) => ∑ q : ι, h p (ω p) * h q (ω q))
          = ∑ p : ι, ∑ q : ι, finAvg (fun ω : ((i : ι) → κ i) => h p (ω p) * h q (ω q)) :=
        Finset.sum_congr rfl fun p _ => hsum2 p
      _ = ∑ p : ι, finAvg (fun y => (h p y) ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hq : ∑ q : ι, finAvg (fun ω : ((i : ι) → κ i) => h p (ω p) * h q (ω q)) =
            ∑ q : ι, if p = q then finAvg (fun y => (h p y) ^ 2) else 0 :=
          Finset.sum_congr rfl fun q _ => hcross p q
        rw [hq, Finset.sum_ite_eq Finset.univ p]
        simp
      _ ≤ ∑ p : ι, v p := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc
          finAvg (fun y => (h p y) ^ 2) ≤ finAvg (fun _ : κ p => v p) :=
            finAvg_le_finAvg (hv p)
          _ = v p := finAvg_const (v p)
  have h1 : finAvg (fun ω : ((i : ι) → κ i) => if lam < |∑ i : ι, h i (ω i)| then (1 : ℝ) else 0) ≤
      finAvg (fun ω : ((i : ι) → κ i) => (1 / lam ^ 2) * (∑ i : ι, h i (ω i)) ^ 2) :=
    finAvg_le_finAvg hmarkov
  have h2 : finAvg (fun ω : ((i : ι) → κ i) => (1 / lam ^ 2) * (∑ i : ι, h i (ω i)) ^ 2) =
      (1 / lam ^ 2) * finAvg (fun ω : ((i : ι) → κ i) => (∑ i : ι, h i (ω i)) ^ 2) :=
    finAvg_mul_const _ _
  calc
    finAvg (fun ω : ((i : ι) → κ i) => if lam < |∑ i : ι, h i (ω i)| then (1 : ℝ) else 0)
        ≤ (1 / lam ^ 2) * finAvg (fun ω : ((i : ι) → κ i) => (∑ i : ι, h i (ω i)) ^ 2) := by
      linarith [h1, h2]
    _ ≤ (1 / lam ^ 2) * (∑ i : ι, v i) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (∑ i : ι, v i) / lam ^ 2 := by ring

/-! ### Section 4C: Parameter selection, analytic bounds, and list-to-monotone conversion -/

private def stFn (J : ℕ) : ℕ := 4000 * J

private def tFn (J : ℕ) : ℕ := (stFn J) ^ 2

private noncomputable def muReal (J tJ : ℕ) : ℝ :=
  ((tFn J : ℝ) * ((2 : ℝ) ^ J - 1 - (J : ℝ)) + (tJ : ℝ) * ((2 : ℝ) ^ J - 1)) / 2

private lemma sixtyfour_mul_le_two_pow {J : ℕ} (hJ : 10 ≤ J) :
    64 * (J + 6) ≤ 2 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma param_interval_overlap {J : ℕ} (hJ : 10 ≤ J) :
    muReal (J + 1) (tFn (J + 1)) + 4 * (stFn (J + 1) : ℝ) * (2 : ℝ) ^ (J + 1) ≤
      muReal J (5 * tFn J) + 3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
  have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hP_ge : (64 : ℝ) * ((J : ℝ) + 6) ≤ (2 : ℝ) ^ J := by
    exact_mod_cast sixtyfour_mul_le_two_pow hJ
  set P : ℝ := (2 : ℝ) ^ J
  have hP_pos : 0 < P := by positivity
  have hP1 : (2 : ℝ) ^ (J + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
  have hA : muReal (J + 1) (tFn (J + 1)) + 4 * (stFn (J + 1) : ℝ) * (2 : ℝ) ^ (J + 1) ≤
      32000000 * ((J : ℝ) + 1) ^ 2 * P + 32000 * ((J : ℝ) + 1) * P := by
    unfold muReal tFn stFn
    rw [hP1]
    push_cast
    nlinarith [sq_nonneg ((J : ℝ) + 1)]
  have hB : 47875000 * (J : ℝ) ^ 2 * P ≤
      muReal J (5 * tFn J) + 3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
    unfold muReal tFn stFn
    change 47875000 * (J : ℝ) ^ 2 * P ≤
      (((4000 * J) ^ 2 : ℕ) * (P - 1 - (J : ℝ)) +
        ((5 * (4000 * J) ^ 2 : ℕ) : ℝ) * (P - 1)) / 2 +
        3 * ((4000 * J : ℕ) : ℝ) * P
    push_cast
    nlinarith [sq_nonneg (J : ℝ)]
  have hmid : 32000000 * ((J : ℝ) + 1) ^ 2 * P + 32000 * ((J : ℝ) + 1) * P ≤
      47875000 * (J : ℝ) ^ 2 * P := by
    have hq : 32000000 * ((J : ℝ) + 1) ^ 2 + 32000 * ((J : ℝ) + 1) ≤ 47875000 * (J : ℝ) ^ 2 := by
      nlinarith
    nlinarith
  linarith

private lemma exists_params {N : ℕ} (hN : 10 ^ 14 ≤ N) :
    ∃ J tJ : ℕ, 10 ≤ J ∧ tFn J ≤ tJ ∧ tJ ≤ 5 * tFn J ∧ 2 ^ J ≤ N ∧
      (N : ℝ) - 4 * (stFn J : ℝ) * (2 : ℝ) ^ J ≤ muReal J tJ ∧
      muReal J tJ ≤ (N : ℝ) - 3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
  classical
  let A : ℕ → ℝ := fun J => muReal J (tFn J) + 4 * (stFn J : ℝ) * (2 : ℝ) ^ J
  let B : ℕ → ℝ := fun J => muReal J (5 * tFn J) + 3 * (stFn J : ℝ) * (2 : ℝ) ^ J
  have hA10 : A 10 ≤ (10 ^ 14 : ℝ) := by
    dsimp [A, muReal, tFn, stFn]
    norm_num
  have hB_unbdd : ∃ J : ℕ, 10 ≤ J ∧ (N : ℝ) ≤ B J := by
    refine ⟨N + 10, by omega, ?_⟩
    have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (N + 10) := by
      have : N ≤ 2 ^ (N + 10) := le_trans (le_of_lt (Nat.lt_two_pow_self (n := N)))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hJ : 10 ≤ N + 10 := by omega
    have hmu_nn : 0 ≤ muReal (N + 10) (5 * tFn (N + 10)) := by
      have h64 : (64 : ℝ) * ((N + 10 : ℕ) + 6 : ℝ) ≤ (2 : ℝ) ^ (N + 10) := by
        exact_mod_cast sixtyfour_mul_le_two_pow hJ
      dsimp [muReal]
      have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (N + 10) - 1 - ((N + 10 : ℕ) : ℝ) := by linarith
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (N + 10) - 1 := by linarith
      positivity
    have hst : (1 : ℝ) ≤ 3 * (stFn (N + 10) : ℝ) := by
      dsimp [stFn]; push_cast; linarith
    dsimp [B]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (N + 10)]
  let J : ℕ := Nat.find hB_unbdd
  have hJ_spec : 10 ≤ J ∧ (N : ℝ) ≤ B J := Nat.find_spec hB_unbdd
  have hJ10 : 10 ≤ J := hJ_spec.1
  have hN_le_B : (N : ℝ) ≤ B J := hJ_spec.2
  have hA_le_N : A J ≤ (N : ℝ) := by
    by_cases h10 : J = 10
    · rw [h10]
      have hNr : (10 ^ 14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    · have hprev_ge : 10 ≤ J - 1 := by omega
      have hprev_lt : J - 1 < J := by omega
      have hnot := Nat.find_min hB_unbdd hprev_lt
      have hB_lt : B (J - 1) < (N : ℝ) := by
        by_contra hle
        exact hnot ⟨hprev_ge, not_lt.mp hle⟩
      have hov := param_interval_overlap hprev_ge
      have hsub : J - 1 + 1 = J := by omega
      rw [hsub] at hov
      exact le_trans hov (le_of_lt hB_lt)
  have h2J_le_N : 2 ^ J ≤ N := by
    have h64 : (64 : ℝ) * ((J : ℝ) + 6) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast sixtyfour_mul_le_two_pow hJ10
    have hmu_nn : 0 ≤ muReal J (tFn J) := by
      dsimp [muReal]
      have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ J - 1 - (J : ℝ) := by linarith
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ J - 1 := by linarith
      positivity
    have hst : (1 : ℝ) ≤ 4 * (stFn J : ℝ) := by
      dsimp [stFn]
      exact_mod_cast (show 1 ≤ 4 * (4000 * J) by omega)
    have hreal : (2 : ℝ) ^ J ≤ (N : ℝ) := by
      dsimp [A] at hA_le_N
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]
    exact_mod_cast hreal
  -- Choose tJ in [tFn J, 5 * tFn J]
  have htJ_ex : ∃ tJ : ℕ, tFn J ≤ tJ ∧ (N : ℝ) - 4 * (stFn J : ℝ) * (2 : ℝ) ^ J ≤ muReal J tJ := by
    refine ⟨5 * tFn J, by omega, ?_⟩
    dsimp [B] at hN_le_B
    have hst_nn : 0 ≤ (stFn J : ℝ) * (2 : ℝ) ^ J := by positivity
    linarith
  let tJ : ℕ := Nat.find htJ_ex
  have htJ_spec := Nat.find_spec htJ_ex
  have htJ_ge : tFn J ≤ tJ := htJ_spec.1
  have htJ_lo : (N : ℝ) - 4 * (stFn J : ℝ) * (2 : ℝ) ^ J ≤ muReal J tJ := htJ_spec.2
  have htJ_le : tJ ≤ 5 * tFn J := by
    refine Nat.find_min' htJ_ex ⟨by omega, ?_⟩
    dsimp [B] at hN_le_B
    have hst_nn : 0 ≤ (stFn J : ℝ) * (2 : ℝ) ^ J := by positivity
    linarith
  have htJ_hi : muReal J tJ ≤ (N : ℝ) - 3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
    by_cases hbase : tJ = tFn J
    · rw [hbase]
      dsimp [A] at hA_le_N
      have hst_nn : 0 ≤ (stFn J : ℝ) * (2 : ℝ) ^ J := by positivity
      linarith
    · have hprev_ge : tFn J ≤ tJ - 1 := by omega
      have hnot := Nat.find_min htJ_ex (by omega : tJ - 1 < tJ)
      have hlt : muReal J (tJ - 1) < (N : ℝ) - 4 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
        by_contra hle
        exact hnot ⟨hprev_ge, not_lt.mp hle⟩
      have hstep : muReal J tJ = muReal J (tJ - 1) + ((2 : ℝ) ^ J - 1) / 2 := by
        dsimp [muReal]
        have hcast : (tJ : ℝ) = ((tJ - 1 : ℕ) : ℝ) + 1 := by
          have : tJ = (tJ - 1) + 1 := by omega
          exact_mod_cast this
        rw [hcast]; ring
      have hst1 : (1 : ℝ) ≤ (stFn J : ℝ) := by
        dsimp [stFn]
        exact_mod_cast (show 1 ≤ 4000 * J by omega)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]
  exact ⟨J, tJ, hJ10, htJ_ge, htJ_le, h2J_le_N, htJ_lo, htJ_hi⟩

private lemma poly_lt_thousand_pow {J : ℕ} (hJ : 10 ≤ J) :
    (10 ^ 9 : ℝ) * (J : ℝ) ^ 3 < (1000 : ℝ) ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcube : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (k : ℝ) ^ 3 := by
      have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) - 10) := by
        exact mul_nonneg (sq_nonneg _) (by linarith)
      push_cast
      nlinarith
    have h1 : (10 ^ 9 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * ((10 ^ 9 : ℝ) * (k : ℝ) ^ 3) := by
      linarith
    rw [pow_succ (1000 : ℝ) k]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1000) k]

private lemma exp_union_bound_1 {J : ℕ} (hJ : 10 ≤ J) :
    ((J + 1 : ℕ) : ℝ) * ((5 * tFn J * 2 ^ J + 1 : ℕ) : ℝ) * Real.exp (-(8 * (J : ℝ))) < 1 / 4 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he8 : (2000 : ℝ) < Real.exp 8 := by
    have hpow : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h8 : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8] at hpow
    have hnum : (2000 : ℝ) < (2.7 : ℝ) ^ 8 := by norm_num
    linarith
  have hratio : (2 : ℝ) / Real.exp 8 < 1 / 1000 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 8) (by norm_num)]
    linarith
  have hexp_split : (2 : ℝ) ^ J * Real.exp (-(8 * (J : ℝ))) ≤ (1 / 1000 : ℝ) ^ J := by
    have h1 : Real.exp (-(8 * (J : ℝ))) = (Real.exp 8)⁻¹ ^ J := by
      rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [← div_eq_mul_inv]; exact le_of_lt hratio) J
  have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hP_pos : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hpref : ((J + 1 : ℕ) : ℝ) * ((5 * tFn J * 2 ^ J + 1 : ℕ) : ℝ) ≤
      (2 * 10 ^ 8 : ℝ) * (J : ℝ) ^ 3 * (2 : ℝ) ^ J := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by push_cast; linarith
    have h2 : ((5 * tFn J * 2 ^ J + 1 : ℕ) : ℝ) ≤ (10 ^ 8 : ℝ) * (J : ℝ) ^ 2 * (2 : ℝ) ^ J := by
      unfold tFn stFn
      push_cast
      have hJ2 : (100 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc
      ((J + 1 : ℕ) : ℝ) * ((5 * tFn J * 2 ^ J + 1 : ℕ) : ℝ)
          ≤ 2 * (J : ℝ) * ((10 ^ 8 : ℝ) * (J : ℝ) ^ 2 * (2 : ℝ) ^ J) := hmul
      _ = (2 * 10 ^ 8 : ℝ) * (J : ℝ) ^ 3 * (2 : ℝ) ^ J := by ring
  have hpoly := poly_lt_thousand_pow hJ
  have h1000_pos : (0 : ℝ) < (1000 : ℝ) ^ J := by positivity
  calc
    ((J + 1 : ℕ) : ℝ) * ((5 * tFn J * 2 ^ J + 1 : ℕ) : ℝ) * Real.exp (-(8 * (J : ℝ)))
        ≤ (2 * 10 ^ 8 : ℝ) * (J : ℝ) ^ 3 * ((2 : ℝ) ^ J * Real.exp (-(8 * (J : ℝ)))) := by
      have hmul := mul_le_mul_of_nonneg_right hpref (le_of_lt (Real.exp_pos (-(8 * (J : ℝ)))))
      linarith
    _ ≤ (2 * 10 ^ 8 : ℝ) * (J : ℝ) ^ 3 * (1 / 1000 : ℝ) ^ J := by
      exact mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = ((2 * 10 ^ 8 : ℝ) * (J : ℝ) ^ 3) / (1000 : ℝ) ^ J := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    _ < 1 / 4 := by
      rw [div_lt_iff₀ h1000_pos]
      nlinarith

private lemma exp_union_bound_2 {J : ℕ} (hJ : 10 ≤ J) :
    ((J + 1 : ℕ) : ℝ) * Real.exp (-((tFn J : ℝ) / 1024)) < 1 / 4 := by
  have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hbig : 4 * ((J + 1 : ℕ) : ℝ) < (tFn J : ℝ) / 1024 := by
    unfold tFn stFn; push_cast; nlinarith
  have hexp : 4 * ((J + 1 : ℕ) : ℝ) < Real.exp ((tFn J : ℝ) / 1024) := by
    linarith [Real.add_one_le_exp ((tFn J : ℝ) / 1024)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith

private lemma finAvg_fin_val {L : ℕ} (hL : 0 < L) :
    finAvg (fun y : Fin L => (y.val : ℝ)) = ((L : ℝ) - 1) / 2 := by
  unfold finAvg
  rw [Fintype.card_fin]
  have hsum : ∑ y : Fin L, (y.val : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ)) L]
    clear hL
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [hsum]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hLne]

private lemma list_range_cos_sum (m : ℕ) (x : ℝ) :
    (((List.range m).map (· + 1)).map (fun k : ℕ => Real.cos ((k : ℝ) * x))).sum =
      dirichlet m x := by
  unfold dirichlet
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
    simp

private lemma fin_sum_list_get (L : List ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ fun i : Fin (l.length + 1) => f ((a :: l).get i)

private lemma list_dirichlet_to_monotone {N : ℕ} (lengths : List ℕ) (hlen : lengths.sum = N) :
    ∃ b : Fin N → ℕ, (∀ i, 1 ≤ b i) ∧ Monotone b ∧
      ∀ x : ℝ, ∑ i : Fin N, Real.cos ((b i : ℝ) * x) =
        (lengths.map (fun m => dirichlet m x)).sum := by
  let L : List ℕ := lengths.flatMap (fun m => (List.range m).map (· + 1))
  have hL_len : L.length = N := by
    rw [← hlen]
    dsimp [L]
    clear hlen
    induction lengths with
    | nil => simp
    | cons m ms ih =>
      simp [List.flatMap_cons]
  have hL_ge1 : ∀ k ∈ L, 1 ≤ k := by
    intro k hk
    dsimp [L] at hk
    rw [List.mem_flatMap] at hk
    rcases hk with ⟨m, _, hk'⟩
    rw [List.mem_map] at hk'
    rcases hk' with ⟨r, _, rfl⟩
    omega
  have hL_cos : ∀ x : ℝ, (L.map (fun k : ℕ => Real.cos ((k : ℝ) * x))).sum =
      (lengths.map (fun m => dirichlet m x)).sum := by
    intro x
    dsimp [L]
    clear hlen hL_len hL_ge1
    induction lengths with
    | nil => simp
    | cons m ms ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
          list_range_cos_sum]
  let b0 : Fin N → ℕ := fun i => L.get (i.cast hL_len.symm)
  let σ := Tuple.sort b0
  refine ⟨b0 ∘ σ, ?_, Tuple.monotone_sort b0, ?_⟩
  · intro i
    exact hL_ge1 _ (List.get_mem L _)
  · intro x
    calc
      ∑ i : Fin N, Real.cos (((b0 ∘ σ) i : ℝ) * x)
          = ∑ i : Fin N, Real.cos ((b0 i : ℝ) * x) :=
        Equiv.sum_comp σ (fun i => Real.cos ((b0 i : ℝ) * x))
      _ = ∑ i : Fin L.length, Real.cos ((L.get i : ℝ) * x) := by
        refine Fintype.sum_equiv (finCongr hL_len.symm) _ _ fun i => rfl
      _ = (L.map (fun k : ℕ => Real.cos ((k : ℝ) * x))).sum :=
        fin_sum_list_get L (fun k : ℕ => Real.cos ((k : ℝ) * x))
      _ = (lengths.map (fun m => dirichlet m x)).sum := hL_cos x

/-! ### Section 4D: Probabilistic dyadic Dirichlet construction and upper bound -/

private abbrev DyadIdx (J tJ : ℕ) : Type :=
  (j : Fin (J + 1)) × Fin (if j.val = J then tJ else tFn J)

private abbrev DyadSpace (J tJ : ℕ) : Type :=
  (p : DyadIdx J tJ) → Fin (2 ^ p.1.val)

private lemma sum_dyadIdx_eq {J tJ : ℕ} (f : ℕ → ℝ) :
    ∑ p : DyadIdx J tJ, f p.1.val =
      (tFn J : ℝ) * (∑ j ∈ Finset.range J, f j) + (tJ : ℝ) * f J := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ j : Fin (J + 1),
      ∑ _r : Fin (if j.val = J then tJ else tFn J), f j.val =
        ((if j.val = J then tJ else tFn J : ℕ) : ℝ) * f j.val := by
    intro j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((if k = J then tJ else tFn J : ℕ) : ℝ) * f k) (J + 1)]
  rw [Finset.sum_range_succ]
  simp only [ite_true]
  have hlt : ∑ k ∈ Finset.range J, ((if k = J then tJ else tFn J : ℕ) : ℝ) * f k =
      (tFn J : ℝ) * ∑ k ∈ Finset.range J, f k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ J := ne_of_lt (Finset.mem_range.mp hk)
    simp [hne]
  rw [hlt]

private lemma dyadIdx_card (J tJ : ℕ) :
    (Fintype.card (DyadIdx J tJ) : ℝ) = (J : ℝ) * (tFn J : ℝ) + (tJ : ℝ) := by
  have h := sum_dyadIdx_eq (J := J) (tJ := tJ) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.card_range] at h
  linarith

private lemma sum_range_two_pow_real (J : ℕ) :
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = (2 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_range_four_pow_real (J : ℕ) :
    ∑ j ∈ Finset.range J, (4 : ℝ) ^ j = ((4 : ℝ) ^ J - 1) / 3 := by
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma dyadIdx_sum_mean (J tJ : ℕ) :
    ∑ p : DyadIdx J tJ, ((2 : ℝ) ^ p.1.val - 1) / 2 = muReal J tJ := by
  rw [sum_dyadIdx_eq (fun k => ((2 : ℝ) ^ k - 1) / 2)]
  have hrange : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j - 1) / 2 = ((2 : ℝ) ^ J - 1 - (J : ℝ)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_range_two_pow_real]
    simp
  rw [hrange]
  unfold muReal
  ring

private lemma dyadIdx_sum_var {J tJ : ℕ} (htJ_le : tJ ≤ 5 * tFn J) :
    ∑ p : DyadIdx J tJ, ((2 : ℝ) ^ p.1.val / 2) ^ 2 ≤ 2 * (tFn J : ℝ) * (4 : ℝ) ^ J := by
  have hsq : ∀ k : ℕ, ((2 : ℝ) ^ k / 2) ^ 2 = (4 : ℝ) ^ k / 4 := fun k => by
    have : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, this]; norm_num
  simp_rw [hsq]
  rw [sum_dyadIdx_eq (fun k => (4 : ℝ) ^ k / 4), ← Finset.sum_div, sum_range_four_pow_real]
  have htJ_r : (tJ : ℝ) ≤ 5 * (tFn J : ℝ) := by exact_mod_cast htJ_le
  have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ J := by positivity
  have ht_nn : (0 : ℝ) ≤ (tFn J : ℝ) := by positivity
  nlinarith

private lemma dyadIdx_sum_two_pow {J tJ : ℕ} (htJ_le : tJ ≤ 5 * tFn J) :
    ∑ p : DyadIdx J tJ, (2 : ℝ) ^ p.1.val ≤ 10 * (tFn J : ℝ) * (2 : ℝ) ^ J := by
  rw [sum_dyadIdx_eq (fun k => (2 : ℝ) ^ k), sum_range_two_pow_real]
  have htJ_r : (tJ : ℝ) ≤ 5 * (tFn J : ℝ) := by exact_mod_cast htJ_le
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
  have ht_nn : (0 : ℝ) ≤ (tFn J : ℝ) := by positivity
  nlinarith

private lemma dyadIdx_tail_card_le {J tJ : ℕ} (hJ : 10 ≤ J) (htJ_le : tJ ≤ 5 * tFn J)
    (j0 : Fin (J + 1)) :
    ((Finset.univ.filter fun p : DyadIdx J tJ => j0.val < p.1.val).card : ℝ) ≤
      2 * (J : ℝ) * (tFn J : ℝ) := by
  have hsub : ((Finset.univ.filter fun p : DyadIdx J tJ => j0.val < p.1.val).card : ℝ) ≤
      (Fintype.card (DyadIdx J tJ) : ℝ) := by
    exact_mod_cast Finset.card_filter_le Finset.univ _
  rw [dyadIdx_card] at hsub
  have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have htJ_r : (tJ : ℝ) ≤ 5 * (tFn J : ℝ) := by exact_mod_cast htJ_le
  have ht_nn : (0 : ℝ) ≤ (tFn J : ℝ) := by positivity
  nlinarith

private noncomputable def phiTail (J tJ : ℕ) (j0 : Fin (J + 1)) (x : ℝ)
    (ω : DyadSpace J tJ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : DyadIdx J tJ => j0.val < p.1.val),
    (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
      finAvg (fun y : Fin (2 ^ p.1.val) => Real.sin (((y.val : ℝ) + 1 / 2) * x)))

private lemma phiTail_lipschitz {J tJ : ℕ} (htJ_le : tJ ≤ 5 * tFn J)
    (j0 : Fin (J + 1)) (x y : ℝ) (ω : DyadSpace J tJ) :
    |phiTail J tJ j0 x ω - phiTail J tJ j0 y ω| ≤
      20 * (tFn J : ℝ) * (2 : ℝ) ^ J * |x - y| := by
  unfold phiTail
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p : DyadIdx J tJ,
      |(Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))) -
       (Real.sin ((((ω p).val : ℝ) + 1 / 2) * y) -
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * y)))| ≤
        2 * (2 : ℝ) ^ p.1.val * |x - y| := by
    intro p
    have h1 : |Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
        Real.sin ((((ω p).val : ℝ) + 1 / 2) * y)| ≤ (2 : ℝ) ^ p.1.val * |x - y| := by
      have hlip := Real.abs_sin_sub_sin_le ((((ω p).val : ℝ) + 1 / 2) * x)
        ((((ω p).val : ℝ) + 1 / 2) * y)
      have hfac : ((((ω p).val : ℝ) + 1 / 2) * x) - ((((ω p).val : ℝ) + 1 / 2) * y) =
          (((ω p).val : ℝ) + 1 / 2) * (x - y) := by ring
      have habs_pos : |((ω p).val : ℝ) + 1 / 2| = ((ω p).val : ℝ) + 1 / 2 :=
        abs_of_nonneg (by positivity)
      rw [hfac, abs_mul, habs_pos] at hlip
      have hbd : ((ω p).val : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ p.1.val := by
        have hlt : (ω p).val + 1 ≤ 2 ^ p.1.val := Nat.succ_le_of_lt (ω p).isLt
        have hlt_r : ((ω p).val : ℝ) + 1 ≤ (2 : ℝ) ^ p.1.val := by exact_mod_cast hlt
        linarith
      exact le_trans hlip (mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
    have h2 : |finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)) -
        finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * y))| ≤
        (2 : ℝ) ^ p.1.val * |x - y| := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (2 ^ p.1.val)) : ℝ) := by
        rw [Fintype.card_fin]
        exact Nat.cast_pos.mpr (Nat.two_pow_pos p.1.val)
      unfold finAvg
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_pos,
          div_le_iff₀ hcard_pos]
      calc
        |∑ u : Fin (2 ^ p.1.val), (Real.sin (((u.val : ℝ) + 1 / 2) * x) -
            Real.sin (((u.val : ℝ) + 1 / 2) * y))|
            ≤ ∑ u : Fin (2 ^ p.1.val), |Real.sin (((u.val : ℝ) + 1 / 2) * x) -
                Real.sin (((u.val : ℝ) + 1 / 2) * y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin (2 ^ p.1.val), (2 : ℝ) ^ p.1.val * |x - y| := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hlip := Real.abs_sin_sub_sin_le (((u.val : ℝ) + 1 / 2) * x)
            (((u.val : ℝ) + 1 / 2) * y)
          have hfac : (((u.val : ℝ) + 1 / 2) * x) - (((u.val : ℝ) + 1 / 2) * y) =
              ((u.val : ℝ) + 1 / 2) * (x - y) := by ring
          have habs_pos : |(u.val : ℝ) + 1 / 2| = (u.val : ℝ) + 1 / 2 :=
            abs_of_nonneg (by positivity)
          rw [hfac, abs_mul, habs_pos] at hlip
          have hbd : (u.val : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ p.1.val := by
            have hlt : u.val + 1 ≤ 2 ^ p.1.val := Nat.succ_le_of_lt u.isLt
            have hlt_r : (u.val : ℝ) + 1 ≤ (2 : ℝ) ^ p.1.val := by exact_mod_cast hlt
            linarith
          exact le_trans hlip (mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
        _ = (2 : ℝ) ^ p.1.val * |x - y| * (Fintype.card (Fin (2 ^ p.1.val)) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have htri : ∀ a b c d : ℝ, |(a - b) - (c - d)| ≤ |a - c| + |b - d| := fun a b c d => by
      have : (a - b) - (c - d) = (a - c) - (b - d) := by ring
      rw [this]; exact abs_sub _ _
    linarith [htri (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x))
      (finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)))
      (Real.sin ((((ω p).val : ℝ) + 1 / 2) * y))
      (finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * y)))]
  calc
    |∑ p ∈ Finset.univ.filter (fun p : DyadIdx J tJ => j0.val < p.1.val), _|
        ≤ ∑ p ∈ Finset.univ.filter (fun p : DyadIdx J tJ => j0.val < p.1.val),
            (2 * (2 : ℝ) ^ p.1.val * |x - y|) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => hterm p)
    _ ≤ ∑ p : DyadIdx J tJ, (2 * (2 : ℝ) ^ p.1.val * |x - y|) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => by
        positivity
    _ = 2 * (∑ p : DyadIdx J tJ, (2 : ℝ) ^ p.1.val) * |x - y| := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * (10 * (tFn J : ℝ) * (2 : ℝ) ^ J) * |x - y| := by
      have h := dyadIdx_sum_two_pow htJ_le
      have habs := abs_nonneg (x - y)
      nlinarith
    _ = 20 * (tFn J : ℝ) * (2 : ℝ) ^ J * |x - y| := by ring

private lemma finAvg_exists_le_sum {α β : Type} [Fintype α] [Fintype β]
    (P : β → α → Prop) [∀ b x, Decidable (P b x)] [∀ x, Decidable (∃ b, P b x)] :
    finAvg (fun x : α => if ∃ b : β, P b x then (1 : ℝ) else 0) ≤
      ∑ b : β, finAvg (fun x : α => if P b x then (1 : ℝ) else 0) := by
  rw [← finAvg_sum]
  refine finAvg_le_finAvg fun x => ?_
  by_cases hex : ∃ b : β, P b x
  · simp only [hex, ite_true]
    rcases hex with ⟨b0, hb0⟩
    calc
      (1 : ℝ) = if P b0 x then (1 : ℝ) else 0 := by simp [hb0]
      _ ≤ ∑ b : β, if P b x then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun b => if P b x then (1 : ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ b0)
  · simp only [hex, ite_false]
    exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num

private lemma prob_bad1_lt {J tJ : ℕ} (hJ : 10 ≤ J) (htJ_le : tJ ≤ 5 * tFn J) :
    let M_grid : ℕ := 5 * tFn J * 2 ^ J
    let δ : ℝ := 1 / (4 * (M_grid : ℝ))
    finAvg (fun ω : DyadSpace J tJ =>
      if ∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
          phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
        then (1 : ℝ) else 0) < 1 / 4 := by
  intro M_grid δ
  have : ∀ p : DyadIdx J tJ, Nonempty (Fin (2 ^ p.1.val)) :=
    fun p => ⟨⟨0, Nat.two_pow_pos p.1.val⟩⟩
  have hsingle : ∀ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
      finAvg (fun ω : DyadSpace J tJ =>
        if phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
          then (1 : ℝ) else 0) ≤ Real.exp (-(8 * (J : ℝ))) := by
    intro j0 m
    let x : ℝ := (m.val : ℝ) * δ
    let S : Finset (DyadIdx J tJ) := Finset.univ.filter fun p => j0.val < p.1.val
    let h : (p : DyadIdx J tJ) → Fin (2 ^ p.1.val) → ℝ := fun p y =>
      finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)) -
        Real.sin (((y.val : ℝ) + 1 / 2) * x)
    have hzero : ∀ p ∈ S, finAvg (h p) = 0 := by
      intro p _
      have heq : h p = fun y =>
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)) +
          (-1) * Real.sin (((y.val : ℝ) + 1 / 2) * x) := by
        ext y; dsimp [h]; ring
      rw [heq, finAvg_add, finAvg_const, finAvg_mul_const]
      ring
    have hbdd : ∀ p ∈ S, ∀ y : Fin (2 ^ p.1.val), |h p y| ≤ 2 := by
      intro p _ y
      dsimp [h]
      have havg_le : |finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))| ≤ 1 := by
        rw [abs_le]
        constructor
        · calc
            (-1 : ℝ) = finAvg (fun _ : Fin (2 ^ p.1.val) => (-1 : ℝ)) := (finAvg_const (-1)).symm
            _ ≤ finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)) :=
              finAvg_le_finAvg fun u => Real.neg_one_le_sin _
        · calc
            finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))
                ≤ finAvg (fun _ : Fin (2 ^ p.1.val) => (1 : ℝ)) :=
              finAvg_le_finAvg fun u => Real.sin_le_one _
            _ = 1 := finAvg_const 1
      calc
        |finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x)) -
            Real.sin (((y.val : ℝ) + 1 / 2) * x)|
            ≤ |finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))| +
              |Real.sin (((y.val : ℝ) + 1 / 2) * x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add havg_le (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    have hiff : ∀ ω : DyadSpace J tJ,
        (phiTail J tJ j0 x ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))) ↔
          (16 * (J : ℝ) * (stFn J : ℝ) ≤ ∑ p ∈ S, h p (ω p)) := by
      intro ω
      have hneg : ∑ p ∈ S, h p (ω p) = -phiTail J tJ j0 x ω := by
        unfold phiTail
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by dsimp [h]; ring
      rw [hneg]
      constructor <;> intro hle <;> linarith
    have hfun_eq : (fun ω : DyadSpace J tJ =>
        if phiTail J tJ j0 x ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ)) then (1 : ℝ) else 0) =
        (fun ω : DyadSpace J tJ =>
          if 16 * (J : ℝ) * (stFn J : ℝ) ≤ ∑ p ∈ S, h p (ω p) then (1 : ℝ) else 0) := by
      ext ω
      simp only [hiff ω]
    rw [hfun_eq]
    let s : ℝ := 1 / (stFn J : ℝ)
    have hst_pos : (0 : ℝ) < (stFn J : ℝ) := by
      unfold stFn; positivity
    have hs0 : 0 ≤ s := by dsimp [s]; positivity
    have hs1 : s ≤ 1 / 2 := by
      dsimp [s]
      have h2 : (2 : ℝ) ≤ (stFn J : ℝ) := by
        unfold stFn; exact_mod_cast (show 2 ≤ 4000 * J by omega)
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hsub := subgaussian_tail_bound S h hzero hbdd hs0 hs1 (16 * (J : ℝ) * (stFn J : ℝ))
    refine le_trans hsub (Real.exp_le_exp.mpr ?_)
    have hScard : (S.card : ℝ) ≤ 2 * (J : ℝ) * (tFn J : ℝ) := dyadIdx_tail_card_le hJ htJ_le j0
    have hs_sq : (tFn J : ℝ) * s ^ 2 = 1 := by
      unfold tFn
      dsimp [s]
      push_cast
      have hne : (stFn J : ℝ) ≠ 0 := ne_of_gt hst_pos
      field_simp [hne]
    have hterm1 : -s * (16 * (J : ℝ) * (stFn J : ℝ)) = -(16 * (J : ℝ)) := by
      dsimp [s]
      have hne : (stFn J : ℝ) ≠ 0 := ne_of_gt hst_pos
      field_simp [hne]
    have hterm2 : 4 * (S.card : ℝ) * s ^ 2 ≤ 8 * (J : ℝ) := by
      calc
        4 * (S.card : ℝ) * s ^ 2 ≤ 4 * (2 * (J : ℝ) * (tFn J : ℝ)) * s ^ 2 := by
          gcongr
        _ = 8 * (J : ℝ) * ((tFn J : ℝ) * s ^ 2) := by ring
        _ = 8 * (J : ℝ) := by rw [hs_sq, mul_one]
    linarith
  have hunion :
      finAvg (fun ω : DyadSpace J tJ =>
        if ∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
            phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
          then (1 : ℝ) else 0) ≤
      ∑ p : Fin (J + 1) × Fin (M_grid + 1),
        finAvg (fun ω : DyadSpace J tJ =>
          if phiTail J tJ p.1 ((p.2.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
            then (1 : ℝ) else 0) := by
    have hiff : ∀ ω : DyadSpace J tJ,
        (∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
            phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))) ↔
          (∃ p : Fin (J + 1) × Fin (M_grid + 1),
            phiTail J tJ p.1 ((p.2.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))) := by
      intro ω
      exact ⟨fun ⟨j0, m, hm⟩ => ⟨⟨j0, m⟩, hm⟩, fun ⟨⟨j0, m⟩, hm⟩ => ⟨j0, m, hm⟩⟩
    have hfun : (fun ω : DyadSpace J tJ =>
        if ∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
            phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
          then (1 : ℝ) else 0) =
        (fun ω : DyadSpace J tJ =>
          if ∃ p : Fin (J + 1) × Fin (M_grid + 1),
            phiTail J tJ p.1 ((p.2.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
          then (1 : ℝ) else 0) := by
      ext ω; exact ite_congr (propext (hiff ω)) (fun _ => rfl) (fun _ => rfl)
    rw [hfun]
    exact finAvg_exists_le_sum (fun (p : Fin (J + 1) × Fin (M_grid + 1)) (ω : DyadSpace J tJ) =>
      phiTail J tJ p.1 ((p.2.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ)))
  calc
    finAvg (fun ω : DyadSpace J tJ =>
        if ∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
            phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
          then (1 : ℝ) else 0)
        ≤ ∑ p : Fin (J + 1) × Fin (M_grid + 1), Real.exp (-(8 * (J : ℝ))) :=
      le_trans hunion (Finset.sum_le_sum fun p _ => hsingle p.1 p.2)
    _ = ((J + 1 : ℕ) : ℝ) * ((M_grid + 1 : ℕ) : ℝ) * Real.exp (-(8 * (J : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
    _ < 1 / 4 := exp_union_bound_1 hJ

private noncomputable def scaleSum (J tJ : ℕ) (j : Fin (J + 1)) (ω : DyadSpace J tJ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : DyadIdx J tJ => p.1 = j ∧ p.2.val < tFn J), ((ω p).val : ℝ)

private lemma scale_filter_card {J tJ : ℕ} (htJ_ge : tFn J ≤ tJ) (j : Fin (J + 1)) :
    (Finset.univ.filter fun p : DyadIdx J tJ => p.1 = j ∧ p.2.val < tFn J).card = tFn J := by
  have hcnt : tFn J ≤ (if j.val = J then tJ else tFn J) := by
    split_ifs
    · exact htJ_ge
    · exact le_rfl
  let emb : Fin (tFn J) ↪ DyadIdx J tJ :=
    ⟨fun r => ⟨j, Fin.castLE hcnt r⟩, fun r1 r2 hr => by
      have h1 : (Fin.castLE hcnt r1).val = (Fin.castLE hcnt r2).val := by
        have h2 := (Sigma.mk.inj_iff.mp hr).2
        rw [heq_eq_eq] at h2
        exact congrArg Fin.val h2
      exact Fin.ext h1⟩
  have heq : (Finset.univ.filter fun p : DyadIdx J tJ => p.1 = j ∧ p.2.val < tFn J) =
      (Finset.univ : Finset (Fin (tFn J))).map emb := by
    ext ⟨j', r'⟩
    simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨rfl, hrlt⟩
      refine ⟨⟨r'.val, hrlt⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · rintro ⟨r, hr⟩
      rcases Sigma.mk.inj_iff.mp hr with ⟨rfl, hre⟩
      rw [heq_eq_eq] at hre
      subst hre
      exact ⟨rfl, r.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma prob_bad2_single {J tJ : ℕ} (htJ_ge : tFn J ≤ tJ) (j : Fin (J + 1)) :
    finAvg (fun ω : DyadSpace J tJ =>
      if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
        then (1 : ℝ) else 0) ≤ Real.exp (-((tFn J : ℝ) / 1024)) := by
  have : ∀ p : DyadIdx J tJ, Nonempty (Fin (2 ^ p.1.val)) :=
    fun p => ⟨⟨0, Nat.two_pow_pos p.1.val⟩⟩
  by_cases hj2 : 2 ≤ j.val
  · let S : Finset (DyadIdx J tJ) :=
      Finset.univ.filter fun p => p.1 = j ∧ p.2.val < tFn J
    have hScard : S.card = tFn J := scale_filter_card htJ_ge j
    let h : (p : DyadIdx J tJ) → Fin (2 ^ p.1.val) → ℝ := fun p y =>
      (((2 : ℝ) ^ p.1.val - 1) / 2 - (y.val : ℝ)) / (2 : ℝ) ^ p.1.val
    have hzero : ∀ p ∈ S, finAvg (h p) = 0 := by
      intro p _
      have hfun : h p = fun y =>
          ((((2 : ℝ) ^ p.1.val - 1) / 2) / (2 : ℝ) ^ p.1.val) +
          (-((2 : ℝ) ^ p.1.val)⁻¹) * (y.val : ℝ) := by
        ext y; dsimp [h]; ring
      rw [hfun, finAvg_add, finAvg_const, finAvg_mul_const,
          finAvg_fin_val (Nat.two_pow_pos p.1.val)]
      push_cast
      ring
    have hbdd : ∀ p ∈ S, ∀ y : Fin (2 ^ p.1.val), |h p y| ≤ 2 := by
      intro p _ y
      dsimp [h]
      have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.1.val := one_le_pow₀ (by norm_num)
      have hP : (0 : ℝ) < (2 : ℝ) ^ p.1.val := by linarith
      rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_le]
      have hy0 : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
      have hy1 : (y.val : ℝ) ≤ (2 : ℝ) ^ p.1.val := by
        exact_mod_cast le_of_lt y.isLt
      constructor <;> linarith
    have himp : ∀ ω : DyadSpace J tJ,
        (2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4) →
          (tFn J : ℝ) / 8 ≤ ∑ p ∈ S, h p (ω p) := by
      intro ω ⟨_, hle⟩
      have hP : (0 : ℝ) < (2 : ℝ) ^ j.val := by positivity
      have hP4 : (4 : ℝ) ≤ (2 : ℝ) ^ j.val := by
        have : 4 ≤ 2 ^ j.val := le_trans (by norm_num : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by norm_num) hj2)
        exact_mod_cast this
      have hsum_eq : ∑ p ∈ S, h p (ω p) =
          ((tFn J : ℝ) * (((2 : ℝ) ^ j.val - 1) / 2) - scaleSum J tJ j ω) / (2 : ℝ) ^ j.val := by
        have h1 : ∑ p ∈ S, h p (ω p) =
            ∑ p ∈ S, ((((2 : ℝ) ^ j.val - 1) / 2) / (2 : ℝ) ^ j.val -
              ((ω p).val : ℝ) / (2 : ℝ) ^ j.val) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpj : p.1 = j := (Finset.mem_filter.mp hp).2.1
          have h2p : (2 : ℝ) ^ p.1.val = (2 : ℝ) ^ j.val := by rw [hpj]
          dsimp [h]
          rw [sub_div, h2p]
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, ← Finset.sum_div]
        unfold scaleSum
        dsimp [S]
        ring
      rw [hsum_eq, le_div_iff₀ hP]
      have ht_nn : (0 : ℝ) ≤ (tFn J : ℝ) := by positivity
      nlinarith
    have hle_avg :
        finAvg (fun ω : DyadSpace J tJ =>
          if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
            then (1 : ℝ) else 0) ≤
        finAvg (fun ω : DyadSpace J tJ =>
          if (tFn J : ℝ) / 8 ≤ ∑ p ∈ S, h p (ω p) then (1 : ℝ) else 0) := by
      refine finAvg_le_finAvg fun ω => ?_
      by_cases hcond : 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
      · simp only [hcond, ite_true, himp ω hcond]
        exact le_rfl
      · simp only [hcond, ite_false]
        split_ifs <;> norm_num
    have hsub := subgaussian_tail_bound S h hzero hbdd
      (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num : (1 / 64 : ℝ) ≤ 1 / 2) ((tFn J : ℝ) / 8)
    refine le_trans hle_avg (le_trans hsub (Real.exp_le_exp.mpr ?_))
    rw [hScard]
    linarith
  · have hzero : (fun ω : DyadSpace J tJ =>
        if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
          then (1 : ℝ) else 0) = (fun _ : DyadSpace J tJ => (0 : ℝ)) := by
      ext ω; simp [hj2]
    rw [hzero, finAvg_const]
    exact le_of_lt (Real.exp_pos _)

private lemma prob_bad2_lt {J tJ : ℕ} (hJ : 10 ≤ J) (htJ_ge : tFn J ≤ tJ) :
    finAvg (fun ω : DyadSpace J tJ =>
      if ∃ j : Fin (J + 1), 2 ≤ j.val ∧
          scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
        then (1 : ℝ) else 0) < 1 / 4 := by
  have hunion :
      finAvg (fun ω : DyadSpace J tJ =>
        if ∃ j : Fin (J + 1), 2 ≤ j.val ∧
            scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
          then (1 : ℝ) else 0) ≤
      ∑ j : Fin (J + 1), finAvg (fun ω : DyadSpace J tJ =>
        if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
          then (1 : ℝ) else 0) := by
    rw [← finAvg_sum Finset.univ (fun (j : Fin (J + 1)) (ω : DyadSpace J tJ) =>
      if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
        then (1 : ℝ) else 0)]
    refine finAvg_le_finAvg fun ω => ?_
    by_cases hex : ∃ j : Fin (J + 1), 2 ≤ j.val ∧
        scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
    · simp only [hex, ite_true]
      rcases hex with ⟨j0, hj0⟩
      calc
        (1 : ℝ) = if 2 ≤ j0.val ∧ scaleSum J tJ j0 ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j0.val / 4
            then (1 : ℝ) else 0 := by simp [hj0]
        _ ≤ ∑ j : Fin (J + 1),
            if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
              then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun j : Fin (J + 1) =>
              if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
                then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
    · simp only [hex, ite_false]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc
    finAvg (fun ω : DyadSpace J tJ =>
        if ∃ j : Fin (J + 1), 2 ≤ j.val ∧
            scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
          then (1 : ℝ) else 0)
        ≤ ∑ j : Fin (J + 1), finAvg (fun ω : DyadSpace J tJ =>
            if 2 ≤ j.val ∧ scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
              then (1 : ℝ) else 0) := hunion
    _ ≤ ∑ _j : Fin (J + 1), Real.exp (-((tFn J : ℝ) / 1024)) :=
      Finset.sum_le_sum fun j _ => prob_bad2_single htJ_ge j
    _ = ((J + 1 : ℕ) : ℝ) * Real.exp (-((tFn J : ℝ) / 1024)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < 1 / 4 := exp_union_bound_2 hJ

private lemma prob_bad3_lt {J tJ : ℕ} (hJ : 10 ≤ J) (htJ_le : tJ ≤ 5 * tFn J) :
    finAvg (fun ω : DyadSpace J tJ =>
      if 3 * (stFn J : ℝ) * (2 : ℝ) ^ J <
          |(∑ p : DyadIdx J tJ, ((ω p).val : ℝ)) - muReal J tJ|
        then (1 : ℝ) else 0) < 1 / 4 := by
  have : ∀ p : DyadIdx J tJ, Nonempty (Fin (2 ^ p.1.val)) :=
    fun p => ⟨⟨0, Nat.two_pow_pos p.1.val⟩⟩
  let h : (p : DyadIdx J tJ) → Fin (2 ^ p.1.val) → ℝ := fun p y =>
    (y.val : ℝ) - ((2 : ℝ) ^ p.1.val - 1) / 2
  let v : DyadIdx J tJ → ℝ := fun p => ((2 : ℝ) ^ p.1.val / 2) ^ 2
  have hzero : ∀ p : DyadIdx J tJ, finAvg (h p) = 0 := by
    intro p
    have hfun : h p = fun y => (y.val : ℝ) + (-(((2 : ℝ) ^ p.1.val - 1) / 2)) := by
      ext y; dsimp [h]; ring
    rw [hfun, finAvg_add, finAvg_fin_val (Nat.two_pow_pos p.1.val), finAvg_const]
    push_cast; ring
  have hv : ∀ p : DyadIdx J tJ, ∀ y : Fin (2 ^ p.1.val), (h p y) ^ 2 ≤ v p := by
    intro p y
    dsimp [h, v]
    have hy0 : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
    have hy1 : (y.val : ℝ) + 1 ≤ (2 : ℝ) ^ p.1.val := by
      exact_mod_cast Nat.succ_le_of_lt y.isLt
    have habs : |(y.val : ℝ) - ((2 : ℝ) ^ p.1.val - 1) / 2| ≤ (2 : ℝ) ^ p.1.val / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  have hlam : 0 < 3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
    unfold stFn
    have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hsum_eq : ∀ ω : DyadSpace J tJ,
      ∑ p : DyadIdx J tJ, h p (ω p) = (∑ p : DyadIdx J tJ, ((ω p).val : ℝ)) - muReal J tJ := by
    intro ω
    dsimp [h]
    rw [Finset.sum_sub_distrib, dyadIdx_sum_mean]
  have hcheb := chebyshev_sum_bound h v hzero hv hlam
  simp_rw [hsum_eq] at hcheb
  have hvar_le : ∑ p : DyadIdx J tJ, v p ≤ 2 * (tFn J : ℝ) * (4 : ℝ) ^ J :=
    dyadIdx_sum_var htJ_le
  have hden : (3 * (stFn J : ℝ) * (2 : ℝ) ^ J) ^ 2 = 9 * (tFn J : ℝ) * (4 : ℝ) ^ J := by
    unfold tFn
    push_cast
    have h24 : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      (3 * (stFn J : ℝ) * (2 : ℝ) ^ J) ^ 2 = 9 * (stFn J : ℝ) ^ 2 * ((2 : ℝ) ^ J) ^ 2 := by ring
      _ = 9 * (stFn J : ℝ) ^ 2 * (4 : ℝ) ^ J := by rw [h24]
  have hden_pos : 0 < 9 * (tFn J : ℝ) * (4 : ℝ) ^ J := by
    rw [← hden]; exact sq_pos_of_pos hlam
  calc
    finAvg (fun ω : DyadSpace J tJ =>
        if 3 * (stFn J : ℝ) * (2 : ℝ) ^ J <
            |(∑ p : DyadIdx J tJ, ((ω p).val : ℝ)) - muReal J tJ|
          then (1 : ℝ) else 0)
        ≤ (∑ p : DyadIdx J tJ, v p) / (3 * (stFn J : ℝ) * (2 : ℝ) ^ J) ^ 2 := hcheb
    _ ≤ (2 * (tFn J : ℝ) * (4 : ℝ) ^ J) / (9 * (tFn J : ℝ) * (4 : ℝ) ^ J) := by
      rw [hden]
      exact div_le_div_of_nonneg_right hvar_le (le_of_lt hden_pos)
    _ < 1 / 4 := by
      rw [div_lt_iff₀ hden_pos]
      linarith

private lemma exists_good_omega {J tJ : ℕ} (hJ : 10 ≤ J)
    (htJ_ge : tFn J ≤ tJ) (htJ_le : tJ ≤ 5 * tFn J) :
    let M_grid : ℕ := 5 * tFn J * 2 ^ J
    let δ : ℝ := 1 / (4 * (M_grid : ℝ))
    ∃ ω : DyadSpace J tJ,
      (∀ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
        -(16 * (J : ℝ) * (stFn J : ℝ)) < phiTail J tJ j0 ((m.val : ℝ) * δ) ω) ∧
      (∀ j : Fin (J + 1), 2 ≤ j.val →
        (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4 < scaleSum J tJ j ω) ∧
      |(∑ p : DyadIdx J tJ, ((ω p).val : ℝ)) - muReal J tJ| ≤
        3 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
  intro M_grid δ
  have : Nonempty (DyadSpace J tJ) := ⟨fun p => ⟨0, Nat.two_pow_pos p.1.val⟩⟩
  let bad1 : DyadSpace J tJ → Prop := fun ω =>
    ∃ (j0 : Fin (J + 1)) (m : Fin (M_grid + 1)),
      phiTail J tJ j0 ((m.val : ℝ) * δ) ω ≤ -(16 * (J : ℝ) * (stFn J : ℝ))
  let bad2 : DyadSpace J tJ → Prop := fun ω =>
    ∃ j : Fin (J + 1), 2 ≤ j.val ∧
      scaleSum J tJ j ω ≤ (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4
  let bad3 : DyadSpace J tJ → Prop := fun ω =>
    3 * (stFn J : ℝ) * (2 : ℝ) ^ J < |(∑ p : DyadIdx J tJ, ((ω p).val : ℝ)) - muReal J tJ|
  have h1 : finAvg (fun ω : DyadSpace J tJ => if bad1 ω then (1 : ℝ) else 0) < 1 / 4 :=
    prob_bad1_lt hJ htJ_le
  have h2 : finAvg (fun ω : DyadSpace J tJ => if bad2 ω then (1 : ℝ) else 0) < 1 / 4 :=
    prob_bad2_lt hJ htJ_ge
  have h3 : finAvg (fun ω : DyadSpace J tJ => if bad3 ω then (1 : ℝ) else 0) < 1 / 4 :=
    prob_bad3_lt hJ htJ_le
  have hsum_lt :
      finAvg (fun ω : DyadSpace J tJ =>
        (if bad1 ω then (1 : ℝ) else 0) +
        (if bad2 ω then (1 : ℝ) else 0) +
        (if bad3 ω then (1 : ℝ) else 0)) < 1 := by
    rw [finAvg_add, finAvg_add]
    linarith
  have hex : ∃ ω : DyadSpace J tJ, ¬ bad1 ω ∧ ¬ bad2 ω ∧ ¬ bad3 ω := by
    by_contra hall
    push Not at hall
    have hge1 : (1 : ℝ) ≤ finAvg (fun ω : DyadSpace J tJ =>
        (if bad1 ω then (1 : ℝ) else 0) +
        (if bad2 ω then (1 : ℝ) else 0) +
        (if bad3 ω then (1 : ℝ) else 0)) := by
      calc
        (1 : ℝ) = finAvg (fun _ : DyadSpace J tJ => (1 : ℝ)) := (finAvg_const 1).symm
        _ ≤ finAvg (fun ω : DyadSpace J tJ =>
            (if bad1 ω then (1 : ℝ) else 0) +
            (if bad2 ω then (1 : ℝ) else 0) +
            (if bad3 ω then (1 : ℝ) else 0)) := by
          refine finAvg_le_finAvg fun ω => ?_
          by_cases hb1 : bad1 ω
          · simp only [hb1, ite_true]
            have h2nn : (0 : ℝ) ≤ if bad2 ω then 1 else 0 := by split_ifs <;> norm_num
            have h3nn : (0 : ℝ) ≤ if bad3 ω then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · by_cases hb2 : bad2 ω
            · simp only [hb1, hb2, ite_false, ite_true]
              have h3nn : (0 : ℝ) ≤ if bad3 ω then 1 else 0 := by split_ifs <;> norm_num
              linarith
            · have hb3 : bad3 ω := hall ω hb1 hb2
              simp [hb1, hb2, hb3]
    linarith
  rcases hex with ⟨ω, hnb1, hnb2, hnb3⟩
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro j0 m
    by_contra hle
    exact hnb1 ⟨j0, m, not_lt.mp hle⟩
  · intro j hj2
    by_contra hle
    exact hnb2 ⟨j, hj2, not_lt.mp hle⟩
  · exact not_lt.mp hnb3

private lemma finset_toList_map_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma dirichlet_sum_lower_bound_mid {J tJ q r0 : ℕ}
    (hJ10 : 10 ≤ J) (htJ_le : tJ ≤ 5 * tFn J) (hq_le : q ≤ 7 * stFn J)
    (ω : DyadSpace J tJ)
    (hgood1 : ∀ (j0 : Fin (J + 1)) (m : Fin (5 * tFn J * 2 ^ J + 1)),
      -(16 * (J : ℝ) * (stFn J : ℝ)) <
        phiTail J tJ j0 ((m.val : ℝ) * (1 / (4 * ((5 * tFn J * 2 ^ J : ℕ) : ℝ)))) ω)
    (hgood2 : ∀ j : Fin (J + 1), 2 ≤ j.val →
      (tFn J : ℝ) * (2 : ℝ) ^ j.val / 4 < scaleSum J tJ j ω)
    {x : ℝ} (hcase1 : 1 / (4 * (2 : ℝ) ^ J) < x) (hcase2 : x ≤ 1 / 16) :
    -(50 * (J : ℝ) * (tFn J : ℝ)) ≤
      (∑ p : DyadIdx J tJ, dirichlet (ω p).val x) +
        (q : ℝ) * dirichlet (2 ^ J) x + dirichlet r0 x := by
  let M_grid : ℕ := 5 * tFn J * 2 ^ J
  let δ : ℝ := 1 / (4 * (M_grid : ℝ))
  have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ10
  have hst1 : (1 : ℝ) ≤ (stFn J : ℝ) := by
    unfold stFn; exact_mod_cast (show 1 ≤ 4000 * J by omega)
  have ht_eq : (tFn J : ℝ) = 4000 * (J : ℝ) * (stFn J : ℝ) := by
    unfold tFn stFn; push_cast; ring
  have hxpos : 0 < x := lt_trans (by positivity) hcase1
  have hx0 : 0 ≤ x := le_of_lt hxpos
  have hsin_ge : x / 4 ≤ Real.sin (x / 2) := sin_half_ge_quarter hx0 (by linarith)
  have hsin_pos : 0 < Real.sin (x / 2) := by linarith
  have hinv_sin : 1 / (2 * Real.sin (x / 2)) ≤ 2 / x := by
    rw [div_le_div_iff₀ (by linarith) hxpos]
    linarith
  let u : ℕ := Nat.floor (1 / (4 * x))
  have hu_ge4 : 4 ≤ u := by
    dsimp [u]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by linarith)]
    push_cast
    linarith
  have hu_lt : u < 2 ^ J := by
    have h1 : (u : ℝ) ≤ 1 / (4 * x) := Nat.floor_le (by positivity)
    have h2 : 1 / (4 * x) < (2 : ℝ) ^ J := by
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ (by positivity)] at hcase1
      linarith
    exact_mod_cast lt_of_le_of_lt h1 h2
  let j0n : ℕ := Nat.log 2 u
  have hj0_ge2 : 2 ≤ j0n := Nat.le_log_of_pow_le (by norm_num) hu_ge4
  have hj0_lt : j0n < J + 1 := by
    have hpow : 2 ^ j0n ≤ u := Nat.pow_log_le_self 2 (by omega)
    have hlt2 : 2 ^ j0n < 2 ^ J := lt_of_le_of_lt hpow hu_lt
    have : j0n < J := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  let j0 : Fin (J + 1) := ⟨j0n, hj0_lt⟩
  have h2j0_le : (2 : ℝ) ^ j0.val ≤ 1 / (4 * x) := by
    have hpow : (2 : ℝ) ^ j0.val ≤ (u : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : u ≠ 0)
    exact le_trans hpow (Nat.floor_le (by positivity))
  have h2j0_gt : 1 / (8 * x) < (2 : ℝ) ^ j0.val := by
    have hlt_u : 1 / (4 * x) < (u : ℝ) + 1 := Nat.lt_floor_add_one (1 / (4 * x))
    have hsucc : u + 1 ≤ 2 ^ (j0.val + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) u)
    have hsucc_r : (u : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j0.val := by
      have : ((u + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j0.val + 1) := by exact_mod_cast hsucc
      rw [pow_succ'] at this
      simpa using this
    have hhalf : 1 / (8 * x) = (1 / (4 * x)) / 2 := by ring
    linarith
  let S_le : Finset (DyadIdx J tJ) := Finset.univ.filter fun p => p.1.val ≤ j0.val
  let S_gt : Finset (DyadIdx J tJ) := Finset.univ.filter fun p => j0.val < p.1.val
  have hsplit : ∑ p : DyadIdx J tJ, dirichlet (ω p).val x =
      (∑ p ∈ S_le, dirichlet (ω p).val x) + (∑ p ∈ S_gt, dirichlet (ω p).val x) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DyadIdx J tJ))
      (fun p => p.1.val ≤ j0.val) (fun p => dirichlet (ω p).val x)
    rw [← h]
    congr 2
    ext p; simp [S_gt, not_le]
  have hS_le_ge : (tFn J : ℝ) / (64 * x) ≤ ∑ p ∈ S_le, dirichlet (ω p).val x := by
    let S_j0 : Finset (DyadIdx J tJ) :=
      Finset.univ.filter fun p => p.1 = j0 ∧ p.2.val < tFn J
    have hsub : S_j0 ⊆ S_le := by
      intro p hp
      simp only [S_j0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hp.1]
    have hnn_le : ∀ p ∈ S_le, 0 ≤ dirichlet (ω p).val x := by
      intro p hp
      have hpj : p.1.val ≤ j0.val := (Finset.mem_filter.mp hp).2
      have hm_le : ((ω p).val : ℝ) ≤ (2 : ℝ) ^ j0.val := by
        have : (ω p).val ≤ 2 ^ j0.val := le_trans (le_of_lt (ω p).isLt)
          (Nat.pow_le_pow_right (by norm_num) hpj)
        exact_mod_cast this
      have hmx : ((ω p).val : ℝ) * x ≤ 1 / 4 := by
        calc
          ((ω p).val : ℝ) * x ≤ (2 : ℝ) ^ j0.val * x :=
            mul_le_mul_of_nonneg_right hm_le hx0
          _ ≤ (1 / (4 * x)) * x := mul_le_mul_of_nonneg_right h2j0_le hx0
          _ = 1 / 4 := by field_simp [ne_of_gt hxpos]
      exact le_trans (by positivity) (dirichlet_ge_half _ hx0 hmx)
    have hge_half : ∑ p ∈ S_j0, ((ω p).val : ℝ) / 2 ≤ ∑ p ∈ S_j0, dirichlet (ω p).val x := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpj : p.1 = j0 := (Finset.mem_filter.mp hp).2.1
      have hm_le : ((ω p).val : ℝ) ≤ (2 : ℝ) ^ j0.val := by
        have : (ω p).val ≤ 2 ^ j0.val := by rw [← hpj]; exact le_of_lt (ω p).isLt
        exact_mod_cast this
      have hmx : ((ω p).val : ℝ) * x ≤ 1 / 4 := by
        calc
          ((ω p).val : ℝ) * x ≤ (2 : ℝ) ^ j0.val * x :=
            mul_le_mul_of_nonneg_right hm_le hx0
          _ ≤ (1 / (4 * x)) * x := mul_le_mul_of_nonneg_right h2j0_le hx0
          _ = 1 / 4 := by field_simp [ne_of_gt hxpos]
      exact dirichlet_ge_half _ hx0 hmx
    have hscale := hgood2 j0 hj0_ge2
    have hsum_j0 : ∑ p ∈ S_j0, ((ω p).val : ℝ) / 2 = scaleSum J tJ j0 ω / 2 := by
      unfold scaleSum
      rw [Finset.sum_div]
    have hpos_term : (tFn J : ℝ) / (64 * x) ≤ scaleSum J tJ j0 ω / 2 := by
      have h1 : (tFn J : ℝ) * (2 : ℝ) ^ j0.val / 8 ≤ scaleSum J tJ j0 ω / 2 := by linarith
      have h2 : (tFn J : ℝ) / (64 * x) ≤ (tFn J : ℝ) * (2 : ℝ) ^ j0.val / 8 := by
        have : (tFn J : ℝ) / (64 * x) = (tFn J : ℝ) * (1 / (8 * x)) / 8 := by ring
        rw [this]
        gcongr
      linarith
    exact le_trans hpos_term (le_trans (by rw [← hsum_j0]; exact hge_half)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn_le p hp))
  have hphi_ge : -(16 * (J : ℝ) * (stFn J : ℝ) + 1) ≤ phiTail J tJ j0 x ω := by
    have hMpos : (0 : ℝ) < (M_grid : ℝ) := by
      dsimp [M_grid]; unfold tFn stFn
      have : (0 : ℝ) < (J : ℝ) := by linarith
      positivity
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    let m0 : ℕ := Nat.floor (x / δ)
    have hm0_le : m0 ≤ M_grid := by
      dsimp [m0]
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hδpos]
      have : (M_grid : ℝ) * δ = 1 / 4 := by
        dsimp [δ]; field_simp [ne_of_gt hMpos]
      linarith
    let mf : Fin (M_grid + 1) := ⟨m0, Nat.lt_succ_of_le hm0_le⟩
    have hdist : |x - (mf.val : ℝ) * δ| ≤ δ := by
      have h1 : (m0 : ℝ) * δ ≤ x := by
        have := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ x / δ))
          (le_of_lt hδpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at this
      have h2 : x < ((m0 : ℝ) + 1) * δ := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x / δ)) hδpos
        rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at this
      rw [abs_le]
      constructor <;> dsimp [mf] <;> linarith
    have hlip := phiTail_lipschitz htJ_le j0 x ((mf.val : ℝ) * δ) ω
    have hlip_le1 : |phiTail J tJ j0 x ω - phiTail J tJ j0 ((mf.val : ℝ) * δ) ω| ≤ 1 := by
      calc
        |phiTail J tJ j0 x ω - phiTail J tJ j0 ((mf.val : ℝ) * δ) ω|
            ≤ 20 * (tFn J : ℝ) * (2 : ℝ) ^ J * |x - (mf.val : ℝ) * δ| := hlip
        _ ≤ 20 * (tFn J : ℝ) * (2 : ℝ) ^ J * δ :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 1 := by
          dsimp [δ, M_grid]
          push_cast
          have hne1 : (tFn J : ℝ) ≠ 0 := by unfold tFn stFn; positivity
          have hne2 : (2 : ℝ) ^ J ≠ 0 := by positivity
          field_simp [hne1, hne2]
          ring
    have hgrid := hgood1 j0 mf
    linarith [(abs_le.mp hlip_le1).1]
  have hS_gt_ge :
      -((S_gt.card : ℝ) / 2) - 2 * (16 * (J : ℝ) * (stFn J : ℝ) + 1) / x ≤
        ∑ p ∈ S_gt, dirichlet (ω p).val x := by
    have hterm_ge : ∀ p ∈ S_gt,
        -1 / 2 + (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
            finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))) /
              (2 * Real.sin (x / 2)) ≤ dirichlet (ω p).val x := by
      intro p _
      have htel := dirichlet_telescope (ω p).val x
      have hne : 2 * Real.sin (x / 2) ≠ 0 := by linarith
      have heq : dirichlet (ω p).val x =
          -1 / 2 + Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
        rw [← htel, mul_div_cancel_left₀ _ hne]; ring
      have havg_nn : 0 ≤ finAvg (fun u : Fin (2 ^ p.1.val) =>
          Real.sin (((u.val : ℝ) + 1 / 2) * x)) := by
        unfold finAvg
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => Real.sin (((m : ℝ) + 1 / 2) * x))]
        exact sum_sin_half_nonneg (2 ^ p.1.val) hsin_pos
      rw [heq]
      have hsub_le : (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))) /
            (2 * Real.sin (x / 2)) ≤
          Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hsum_ge :
        ∑ p ∈ S_gt, (-1 / 2 + (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))) /
            (2 * Real.sin (x / 2))) ≤
        ∑ p ∈ S_gt, dirichlet (ω p).val x :=
      Finset.sum_le_sum fun p hp => hterm_ge p hp
    have hlhs :
        ∑ p ∈ S_gt, (-1 / 2 + (Real.sin ((((ω p).val : ℝ) + 1 / 2) * x) -
          finAvg (fun u : Fin (2 ^ p.1.val) => Real.sin (((u.val : ℝ) + 1 / 2) * x))) /
            (2 * Real.sin (x / 2))) =
        -((S_gt.card : ℝ) / 2) + phiTail J tJ j0 x ω / (2 * Real.sin (x / 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      unfold phiTail
      ring
    rw [hlhs] at hsum_ge
    have hdiv_ge : -(2 * (16 * (J : ℝ) * (stFn J : ℝ) + 1) / x) ≤
        phiTail J tJ j0 x ω / (2 * Real.sin (x / 2)) := by
      have h1 : -(16 * (J : ℝ) * (stFn J : ℝ) + 1) / (2 * Real.sin (x / 2)) ≤
          phiTail J tJ j0 x ω / (2 * Real.sin (x / 2)) :=
        div_le_div_of_nonneg_right hphi_ge (by linarith)
      have h2 : (16 * (J : ℝ) * (stFn J : ℝ) + 1) * (1 / (2 * Real.sin (x / 2))) ≤
          (16 * (J : ℝ) * (stFn J : ℝ) + 1) * (2 / x) :=
        mul_le_mul_of_nonneg_left hinv_sin (by positivity)
      have h3 : (16 * (J : ℝ) * (stFn J : ℝ) + 1) * (2 / x) =
          2 * (16 * (J : ℝ) * (stFn J : ℝ) + 1) / x := by ring
      have h4 : (16 * (J : ℝ) * (stFn J : ℝ) + 1) * (1 / (2 * Real.sin (x / 2))) =
          (16 * (J : ℝ) * (stFn J : ℝ) + 1) / (2 * Real.sin (x / 2)) := by ring
      have h5 : -(16 * (J : ℝ) * (stFn J : ℝ) + 1) / (2 * Real.sin (x / 2)) =
          -((16 * (J : ℝ) * (stFn J : ℝ) + 1) / (2 * Real.sin (x / 2))) := by ring
      linarith
    linarith
  have hpad_ge : -(7 * (stFn J : ℝ) + 1) * (2 / x + 1 / 2) ≤
      (q : ℝ) * dirichlet (2 ^ J) x + dirichlet r0 x := by
    have hd1 : -(2 / x + 1 / 2) ≤ dirichlet (2 ^ J) x := by
      have habs := dirichlet_abs_le (2 ^ J) hsin_pos
      linarith [(abs_le.mp habs).1]
    have hd2 : -(2 / x + 1 / 2) ≤ dirichlet r0 x := by
      have habs := dirichlet_abs_le r0 hsin_pos
      linarith [(abs_le.mp habs).1]
    have hq_r : (q : ℝ) ≤ 7 * (stFn J : ℝ) := by exact_mod_cast hq_le
    have hmul1 : -(q : ℝ) * (2 / x + 1 / 2) ≤ (q : ℝ) * dirichlet (2 ^ J) x := by
      have := mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg q)
      linarith
    have hpos_br : 0 ≤ 2 / x + 1 / 2 := by positivity
    nlinarith
  have hScard_le : (S_gt.card : ℝ) ≤ 2 * (J : ℝ) * (tFn J : ℝ) :=
    dyadIdx_tail_card_le hJ10 htJ_le j0
  have hcoeff_pos :
      0 ≤ (tFn J : ℝ) / (64 * x) - 2 * (16 * (J : ℝ) * (stFn J : ℝ) + 1) / x -
        (7 * (stFn J : ℝ) + 1) * (2 / x) := by
    have hfactor :
        (tFn J : ℝ) / (64 * x) - 2 * (16 * (J : ℝ) * (stFn J : ℝ) + 1) / x -
          (7 * (stFn J : ℝ) + 1) * (2 / x) =
        ((tFn J : ℝ) / 64 - 32 * (J : ℝ) * (stFn J : ℝ) - 14 * (stFn J : ℝ) - 4) / x := by
      ring
    rw [hfactor]
    refine div_nonneg ?_ (le_of_lt hxpos)
    nlinarith
  have hconst_ge : -(50 * (J : ℝ) * (tFn J : ℝ)) ≤
      -((S_gt.card : ℝ) / 2) - (7 * (stFn J : ℝ) + 1) * (1 / 2) := by
    nlinarith
  rw [hsplit]
  have hpad_exp : -(7 * (stFn J : ℝ) + 1) * (2 / x + 1 / 2) =
      -(7 * (stFn J : ℝ) + 1) * (2 / x) - (7 * (stFn J : ℝ) + 1) * (1 / 2) := by ring
  linarith

private lemma exists_cosine_poly_bound {N : ℕ} (hN : 10 ^ 14 ≤ N) :
    ∃ b : Fin N → ℕ, (∀ i, 1 ≤ b i) ∧ Monotone b ∧
      ∀ x : ℝ, -((50 : ℝ) * (2 * Real.log (N : ℝ)) * (4000 * (2 * Real.log (N : ℝ))) ^ 2) ≤
        ∑ i : Fin N, Real.cos ((b i : ℝ) * x) := by
  rcases exists_params hN with ⟨J, tJ, hJ10, htJ_ge, htJ_le, h2J_le_N, hmu_lo, hmu_hi⟩
  rcases exists_good_omega hJ10 htJ_ge htJ_le with ⟨ω, hgood1, hgood2, hgood3⟩
  let N1 : ℕ := ∑ p : DyadIdx J tJ, (ω p).val
  have hN1_cast : (N1 : ℝ) = ∑ p : DyadIdx J tJ, ((ω p).val : ℝ) := by
    dsimp [N1]; push_cast; rfl
  have habs3 := abs_le.mp hgood3
  have hN1_le_N : N1 ≤ N := by
    have hreal : (N1 : ℝ) ≤ (N : ℝ) := by rw [hN1_cast]; linarith
    exact_mod_cast hreal
  let R : ℕ := N - N1
  have hR_le : (R : ℝ) ≤ 7 * (stFn J : ℝ) * (2 : ℝ) ^ J := by
    have hcast : (R : ℝ) = (N : ℝ) - (N1 : ℝ) := Nat.cast_sub hN1_le_N
    rw [hcast, hN1_cast]
    linarith
  let q : ℕ := R / 2 ^ J
  let r0 : ℕ := R - q * 2 ^ J
  have hq_le : q ≤ 7 * stFn J := by
    have hmul : q * 2 ^ J ≤ R := Nat.div_mul_le_self R (2 ^ J)
    have hmul_r : (q : ℝ) * (2 : ℝ) ^ J ≤ 7 * (stFn J : ℝ) * (2 : ℝ) ^ J :=
      le_trans (by exact_mod_cast hmul) hR_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hq_r : (q : ℝ) ≤ 7 * (stFn J : ℝ) := by nlinarith
    exact_mod_cast hq_r
  have hr0_lt : r0 < 2 ^ J := by
    have hmod : q * 2 ^ J + Nat.mod R (2 ^ J) = R := by
      have := Nat.div_add_mod R (2 ^ J)
      dsimp [q]; rw [Nat.mul_comm]; exact this
    have hlt := Nat.mod_lt R (Nat.two_pow_pos J)
    have heq : r0 = Nat.mod R (2 ^ J) := by
      dsimp [r0]
      omega
    rw [heq]; exact hlt
  have hR_eq : q * 2 ^ J + r0 = R := by
    have hmul : q * 2 ^ J ≤ R := Nat.div_mul_le_self R (2 ^ J)
    dsimp [r0]
    omega
  let lengths : List ℕ :=
    ((Finset.univ : Finset (DyadIdx J tJ)).toList.map fun p => (ω p).val) ++
      List.replicate q (2 ^ J) ++ [r0]
  have hlen : lengths.sum = N := by
    dsimp [lengths]
    rw [List.sum_append, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton,
        finset_toList_map_sum]
    change N1 + q * 2 ^ J + r0 = N
    omega
  have hcos_eq : ∀ x : ℝ, (lengths.map (fun m => dirichlet m x)).sum =
      (∑ p : DyadIdx J tJ, dirichlet (ω p).val x) +
        (q : ℝ) * dirichlet (2 ^ J) x + dirichlet r0 x := by
    intro x
    dsimp [lengths]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_singleton, List.sum_singleton,
        List.map_map, finset_toList_map_sum]
    rfl
  have hmain_Icc : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      -(50 * (J : ℝ) * (tFn J : ℝ)) ≤
        (∑ p : DyadIdx J tJ, dirichlet (ω p).val x) +
          (q : ℝ) * dirichlet (2 ^ J) x + dirichlet r0 x := by
    intro x ⟨hx0, hxpi⟩
    have hJ_r : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ10
    have hst1 : (1 : ℝ) ≤ (stFn J : ℝ) := by
      unfold stFn; exact_mod_cast (show 1 ≤ 4000 * J by omega)
    have ht_eq : (tFn J : ℝ) = 4000 * (J : ℝ) * (stFn J : ℝ) := by
      unfold tFn stFn; push_cast; ring
    by_cases hcase1 : x ≤ 1 / (4 * (2 : ℝ) ^ J)
    · have hterm_nn : ∀ m : ℕ, m ≤ 2 ^ J → 0 ≤ dirichlet m x := by
        intro m hm
        have hmx : (m : ℝ) * x ≤ 1 / 4 := by
          have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast hm
          have h1 : (m : ℝ) * x ≤ (2 : ℝ) ^ J * (1 / (4 * (2 : ℝ) ^ J)) :=
            mul_le_mul hm_r hcase1 hx0 (by positivity)
          have h2 : (2 : ℝ) ^ J * (1 / (4 * (2 : ℝ) ^ J)) = 1 / 4 := by
            have hne : (2 : ℝ) ^ J ≠ 0 := by positivity
            field_simp [hne]
          linarith
        exact le_trans (by positivity) (dirichlet_ge_half m hx0 hmx)
      have h1 : 0 ≤ ∑ p : DyadIdx J tJ, dirichlet (ω p).val x := by
        refine Finset.sum_nonneg fun p _ => hterm_nn _ ?_
        exact le_trans (le_of_lt (ω p).isLt)
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp p.1.isLt))
      have h2 : 0 ≤ (q : ℝ) * dirichlet (2 ^ J) x :=
        mul_nonneg (Nat.cast_nonneg _) (hterm_nn _ le_rfl)
      have h3 : 0 ≤ dirichlet r0 x := hterm_nn _ (le_of_lt hr0_lt)
      have hneg : -(50 * (J : ℝ) * (tFn J : ℝ)) ≤ 0 := by
        have : (0 : ℝ) ≤ 50 * (J : ℝ) * (tFn J : ℝ) := by positivity
        linarith
      linarith
    · push Not at hcase1
      by_cases hcase2 : x ≤ 1 / 16
      · exact dirichlet_sum_lower_bound_mid hJ10 htJ_le hq_le ω hgood1 hgood2 hcase1 hcase2
      · push Not at hcase2
        have hsin_ge : (1 / 40 : ℝ) ≤ Real.sin (x / 2) := sin_half_ge_const (le_of_lt hcase2) hxpi
        have hsin_pos : 0 < Real.sin (x / 2) := by linarith
        have hdir_ge : ∀ m : ℕ, (-21 : ℝ) ≤ dirichlet m x := by
          intro m
          have habs := dirichlet_abs_le m hsin_pos
          have hinv : 1 / (2 * Real.sin (x / 2)) ≤ 20 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          linarith [(abs_le.mp habs).1]
        have h1 : -(21 : ℝ) * (Fintype.card (DyadIdx J tJ) : ℝ) ≤
            ∑ p : DyadIdx J tJ, dirichlet (ω p).val x := by
          calc
            -(21 : ℝ) * (Fintype.card (DyadIdx J tJ) : ℝ)
                = ∑ _p : DyadIdx J tJ, (-21 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ p : DyadIdx J tJ, dirichlet (ω p).val x :=
              Finset.sum_le_sum fun p _ => hdir_ge _
        have h2 : -(21 : ℝ) * (q : ℝ) ≤ (q : ℝ) * dirichlet (2 ^ J) x := by
          have := mul_le_mul_of_nonneg_left (hdir_ge (2 ^ J)) (Nat.cast_nonneg q)
          linarith
        have h3 : (-21 : ℝ) ≤ dirichlet r0 x := hdir_ge r0
        have hcard := dyadIdx_card J tJ
        have hq_r : (q : ℝ) ≤ 7 * (stFn J : ℝ) := by exact_mod_cast hq_le
        have htJ_r : (tJ : ℝ) ≤ 5 * (tFn J : ℝ) := by exact_mod_cast htJ_le
        nlinarith
  rcases list_dirichlet_to_monotone lengths hlen with ⟨b, hb1, hbm, hbcos⟩
  refine ⟨b, hb1, hbm, fun x => ?_⟩
  rcases exists_Icc_pi_cos_eq x with ⟨y, hy, hcos_xy⟩
  have hsum_xy : ∑ i : Fin N, Real.cos ((b i : ℝ) * x) = ∑ i : Fin N, Real.cos ((b i : ℝ) * y) :=
    Finset.sum_congr rfl fun i _ => hcos_xy (b i)
  rw [hsum_xy, hbcos y, hcos_eq y]
  have hJ_le_log : (J : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ J ≤ (N : ℝ) := by exact_mod_cast h2J_le_N
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    nlinarith
  have hconst_le : 50 * (J : ℝ) * (tFn J : ℝ) ≤
      50 * (2 * Real.log (N : ℝ)) * (4000 * (2 * Real.log (N : ℝ))) ^ 2 := by
    unfold tFn stFn
    push_cast
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hlog_nn : 0 ≤ 2 * Real.log (N : ℝ) := le_trans hJ_nn hJ_le_log
    have hsq : (4000 * (J : ℝ)) ^ 2 ≤ (4000 * (2 * Real.log (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h1 : 50 * (J : ℝ) ≤ 50 * (2 * Real.log (N : ℝ)) := by linarith
    exact mul_le_mul h1 hsq (by positivity) (by positivity)
  linarith [hmain_Icc y hy]

private lemma upper_bound_bestFn {N : ℕ} (hN : 10 ^ 14 ≤ N) :
    Real.log (bestFn N) ≤ (7 * 10 ^ 9 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
  rcases exists_cosine_poly_bound hN with ⟨b, hb1, hbm, hcos⟩
  have hN2 : 2 ≤ N := by omega
  let c0 : ℝ := 50 * (2 * Real.log (N : ℝ)) * (4000 * (2 * Real.log (N : ℝ))) ^ 2
  have hprod : prodSup b ≤ Real.exp (1 + c0 * Real.log (N : ℝ)) :=
    poisson_prodSup_le hN2 b hcos
  have hbest_le : bestFn N ≤ Real.exp (1 + c0 * Real.log (N : ℝ)) :=
    le_trans (bestFn_le b hb1 hbm) hprod
  have hbest_pos : 0 < bestFn N :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) (lower_bound_bestFn (by omega : 1 ≤ N))
  have hlog_le : Real.log (bestFn N) ≤ 1 + c0 * Real.log (N : ℝ) := by
    have := Real.log_le_log hbest_pos hbest_le
    rwa [Real.log_exp] at this
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlog4_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlogN_ge1
  have hcalc : c0 * Real.log (N : ℝ) = (64 * 10 ^ 8 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
    dsimp [c0]; ring
  linarith

/-! ### Section 5: Disproof of polynomial log growth and final target theorem -/

private lemma not_poly_log_growth
    (hupper : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Real.log (bestFn n) ≤ C * (Real.log (n : ℝ)) ^ 4) :
    ¬ ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ c ≤ Real.log (bestFn n) := by
  rintro ⟨c, hc, b, hb, hlb⟩
  rcases hupper with ⟨C, hC, hub⟩
  have hboth : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ c ≤ C * (Real.log (n : ℝ)) ^ 4 :=
    (hlb.and hub).mono fun n ⟨h1, h2⟩ => le_trans h1 h2
  have hc4 : 0 < c / 4 := by positivity
  have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (c / 4)) := isLittleO_log_rpow_atTop hc4
  have hpow : (fun x : ℝ => (Real.log x) ^ 4) =o[atTop] (fun x : ℝ => (x ^ (c / 4)) ^ 4) :=
    hlo.pow (n := 4) (by norm_num)
  have hε : 0 < b / (2 * C) := by positivity
  have hbound_real := hpow.bound hε
  have hbound_nat : ∀ᶠ n : ℕ in atTop,
      ‖(Real.log (n : ℝ)) ^ 4‖ ≤ b / (2 * C) * ‖((n : ℝ) ^ (c / 4)) ^ 4‖ :=
    tendsto_natCast_atTop_atTop.eventually hbound_real
  have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  rcases ((hboth.and hbound_nat).and hge2).exists with ⟨n, ⟨⟨hle, hsmall⟩, hn2⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrpow_eq : ((n : ℝ) ^ (c / 4)) ^ 4 = (n : ℝ) ^ c := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (c / 4)) 4, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  rw [hrpow_eq, Real.norm_of_nonneg (pow_nonneg hlog_nn 4),
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) c)] at hsmall
  have hCsmall : C * (Real.log (n : ℝ)) ^ 4 ≤ (b / 2) * (n : ℝ) ^ c := by
    have hmul := mul_le_mul_of_nonneg_left hsmall (le_of_lt hC)
    have hsimp : C * (b / (2 * C) * (n : ℝ) ^ c) = (b / 2) * (n : ℝ) ^ c := by
      field_simp [ne_of_gt hC]
    linarith
  have hrpow_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
  nlinarith

end ErdosP256

theorem Conjectures.Erdos.P256 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let best (n : ℕ) : ℝ := sInf {v : ℝ | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧
  Monotone a ∧ v = sSup {y : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ y = ‖∏ i, (1 - z ^ a i)‖}};
(∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Real.sqrt (2*n) < best n ∧
  Real.log (best n) ≤ C * (Real.log n)^4) ∧
  ¬ ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, b*(n : ℝ)^c ≤ Real.log (best n)
) := by
  have hmain : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (2 * (n : ℝ)) < ErdosP256.bestFn n ∧
      Real.log (ErdosP256.bestFn n) ≤ C * (Real.log (n : ℝ)) ^ 4 := by
    refine ⟨7 * 10 ^ 9, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (10 ^ 14)] with n hn
    exact ⟨ErdosP256.lower_bound_bestFn (by omega), ErdosP256.upper_bound_bestFn hn⟩
  have hneg : ¬ ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      b * (n : ℝ) ^ c ≤ Real.log (ErdosP256.bestFn n) := by
    apply ErdosP256.not_poly_log_growth
    rcases hmain with ⟨C, hC, h⟩
    exact ⟨C, hC, h.mono fun n hn => hn.2⟩
  exact ⟨hmain, hneg⟩
