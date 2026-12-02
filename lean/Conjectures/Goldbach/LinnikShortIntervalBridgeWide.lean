import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.LinnikShortIntervalBridgeWide_aux

/-- Binary expansion with a count bound: `M < 2^c` is a sum of `k ≤ c` powers of two,
and `k = c` forces `M = 2^c − 1`.  Copied from the verified module
Conjectures.Goldbach.LinnikTwelveBinaryBridge (author SaladDay). -/
lemma rep_two_pow : ∀ (c M : ℕ), M < 2 ^ c →
    ∃ (k : ℕ) (f : Fin k → ℕ), k ≤ c ∧ M = ∑ j : Fin k, 2 ^ (f j) ∧ (k = c → M = 2 ^ c - 1) := by
  intro c
  induction c with
  | zero =>
    intro M hM
    simp only [pow_zero] at hM
    have hM0 : M = 0 := by omega
    subst hM0
    refine ⟨0, Fin.elim0, le_rfl, ?_, ?_⟩
    · simp
    · intro _; simp
  | succ c ih =>
    intro M hM
    by_cases h : M < 2 ^ c
    · obtain ⟨k, f, hk, hsum, hkc⟩ := ih M h
      exact ⟨k, f, by omega, hsum, fun hk' => absurd hk' (by omega)⟩
    · have hMge : 2 ^ c ≤ M := by omega
      have hpow : 2 ^ (c + 1) = 2 ^ c * 2 := by ring
      have hM' : M - 2 ^ c < 2 ^ c := by omega
      obtain ⟨k, f, hk, hsum, hkc⟩ := ih (M - 2 ^ c) hM'
      refine ⟨k + 1, Fin.snoc f c, by omega, ?_, ?_⟩
      · have hMeq : M = (M - 2 ^ c) + 2 ^ c := by omega
        rw [hMeq, hsum, Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      · intro hk1
        have hk' : k = c := by omega
        have h1 := hkc hk'
        omega

/-- Splitting one summand `2^e = 2^(e−1) + 2^(e−1)` (available when `e ≥ 1`).
Adapted from `split_step` of Conjectures.Goldbach.LinnikTwelveBinaryBridge (author SaladDay). -/
lemma split_step0 {k : ℕ} (f : Fin k → ℕ) (h : ∃ i, 1 ≤ f i) :
    ∃ g : Fin (k + 1) → ℕ, ∑ i : Fin k, 2 ^ (f i) = ∑ i : Fin (k + 1), 2 ^ (g i) := by
  obtain ⟨i₀, hi₀⟩ := h
  let g : Fin k → ℕ := fun j => if j = i₀ then f i₀ - 1 else f j
  refine ⟨Fin.snoc g (f i₀ - 1), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : ∑ i : Fin k, 2 ^ (f i) =
      2 ^ (f i₀) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hgsum : ∑ i : Fin k, 2 ^ (g i) =
      2 ^ (f i₀ - 1) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i) := by
    have hins : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    conv_lhs => rw [hins]
    rw [Finset.sum_insert (by simp)]
    have hg₀ : g i₀ = f i₀ - 1 := by simp [g]
    rw [hg₀]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
    simp only [g, hne, ↓reduceIte]
  have hdouble : 2 ^ (f i₀) = 2 ^ (f i₀ - 1) + 2 ^ (f i₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi₀]
    rw [Nat.pow_succ]
    ring
  rw [hgsum, hsplit, hdouble]
  omega

/-- A total `≥ K` written with `k ≤ K` powers of two can be written with exactly `K`. -/
lemma pad0 : ∀ (K m k : ℕ), k + m = K → ∀ (f : Fin k → ℕ), K ≤ ∑ i : Fin k, 2 ^ (f i) →
    ∃ a : Fin K → ℕ, ∑ i : Fin k, 2 ^ (f i) = ∑ i : Fin K, 2 ^ (a i) := by
  intro K m
  induction m with
  | zero =>
    intro k hk f _
    have hkK : k = K := by omega
    subst hkK
    exact ⟨f, rfl⟩
  | succ m ih =>
    intro k hk f hT
    have hklt : k < K := by omega
    have hex : ∃ i, 1 ≤ f i := by
      by_contra h
      have hall : ∀ i, f i = 0 := fun i => by have := not_exists.mp h i; omega
      have hconst : ∑ i : Fin k, 2 ^ (f i) = k := by
        have h2 : ∀ i : Fin k, 2 ^ (f i) = 1 := fun i => by rw [hall i]; rfl
        rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_univ]
        simp
      omega
    obtain ⟨g, hg⟩ := split_step0 f hex
    obtain ⟨a, ha⟩ := ih (k + 1) (by omega) g (by omega)
    exact ⟨a, hg.trans ha⟩

end Conjectures.Goldbach.LinnikShortIntervalBridgeWide_aux

theorem Conjectures.Goldbach.LinnikShortIntervalBridgeWide : (∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ → (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, Even N → X₀ ≤ (N : ℝ) - (2 ^ (K + 2) - 4) → (N : ℝ) - (2 ^ (K + 2) - 4) ≤ X₁ → C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 2) - 4 - 2 * (K : ℝ) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1)) := by
  intro K C X₀ X₁ hC hX₀ hShort N hEven hX₀le hX₁le hlog
  let X : ℝ := (N : ℝ) - (2 ^ (K + 2) - 4)
  have hXpos : 0 < X := by
    have h1 : (1 : ℝ) ≤ X := by linarith
    linarith
  have hXleN : X ≤ (N : ℝ) := by
    have h2 : (0 : ℝ) ≤ 2 ^ (K + 2) - 4 := by
      have : (4 : ℝ) ≤ 2 ^ (K + 2) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (K + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  have hlogX : Real.log X ≤ Real.log (N : ℝ) := Real.log_le_log hXpos hXleN
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hsq : Real.log X ^ 2 ≤ Real.log (N : ℝ) ^ 2 := pow_le_pow_left₀ hlogX0 hlogX 2
  have hCX : C * Real.log X ^ 2 ≤ C * Real.log (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hC.le
  obtain ⟨n, hnX, hnle, hnEven, p, q, hp, hq, hpq⟩ := hShort X hX₀le hX₁le
  have hnK : (n : ℝ) + 2 * (K : ℝ) ≤ (N : ℝ) := by linarith
  have hnNK : n + 2 * K ≤ N := by exact_mod_cast hnK
  have hNn : (N : ℝ) ≤ (n : ℝ) + ((2 : ℝ) ^ (K + 2) - 4) := by linarith
  have h4le : (4 : ℕ) ≤ 2 ^ (K + 2) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : ((2 ^ (K + 2) - 4 : ℕ) : ℝ) = (2 : ℝ) ^ (K + 2) - 4 := by
    rw [Nat.cast_sub h4le, Nat.cast_pow]
    norm_num
  have hNn' : (N : ℝ) ≤ (n : ℝ) + ((2 ^ (K + 2) - 4 : ℕ) : ℝ) := by
    rw [hcast]
    exact hNn
  have hNnN : N ≤ n + (2 ^ (K + 2) - 4) := by exact_mod_cast hNn'
  have hmub : N - n ≤ 2 ^ (K + 2) - 4 := by omega
  have hmlo : 2 * K ≤ N - n := by omega
  have hmEven : Even (N - n) := by
    rw [Nat.even_iff] at hEven hnEven ⊢
    omega
  have hdiv : 2 ∣ N - n := Nat.dvd_of_mod_eq_zero (by rw [Nat.even_iff] at hmEven; omega)
  have hm2 : 2 * ((N - n) / 2) = N - n := Nat.mul_div_cancel' hdiv
  have hpow : 2 ^ (K + 2) = 2 ^ (K + 1) * 2 := Nat.pow_succ 2 (K + 1)
  have htlo : K ≤ (N - n) / 2 := by omega
  have htub : (N - n) / 2 ≤ 2 ^ (K + 1) - 2 := by omega
  have htlt : (N - n) / 2 < 2 ^ (K + 1) := by
    have h1 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    omega
  obtain ⟨k, f, hk, hsum, hkc⟩ :=
    Conjectures.Goldbach.LinnikShortIntervalBridgeWide_aux.rep_two_pow (K + 1) ((N - n) / 2) htlt
  have hkK : k ≤ K := by
    by_contra h
    have hk1 : k = K + 1 := by omega
    have h1 := hkc hk1
    omega
  have hKle : K ≤ ∑ i : Fin k, 2 ^ (f i) := by omega
  obtain ⟨a, ha⟩ :=
    Conjectures.Goldbach.LinnikShortIntervalBridgeWide_aux.pad0 K (K - k) k (by omega) f hKle
  have htsum : (N - n) / 2 = ∑ i : Fin K, 2 ^ (a i) := hsum.trans ha
  refine ⟨p, q, hp, hq, a, ?_⟩
  have hmeq : N - n = ∑ i : Fin K, 2 ^ (a i + 1) := by
    rw [← hm2, htsum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
  calc N = n + (N - n) := by omega
    _ = p + q + (N - n) := by rw [hpq]
    _ = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by rw [hmeq]
