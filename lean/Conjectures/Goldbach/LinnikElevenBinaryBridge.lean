import Mathlib

-- Adapted from the registered LinnikTwelveBinaryBridge auxiliary lemmas.
open scoped BigOperators

namespace Conjectures.Goldbach.LinnikElevenBinaryBridge_aux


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


lemma rep_shift {M : ℕ} (hM : M ≤ 2 ^ 12 - 2) :
    ∃ (k : ℕ) (f : Fin k → ℕ), k ≤ 11 ∧ M * 2 ^ 61 = ∑ j : Fin k, 2 ^ (f j + 1) := by
  have hM12 : M < 2 ^ 12 := by omega
  obtain ⟨k, f, hk, hsum, hkc⟩ := rep_two_pow 12 M hM12
  have hk11 : k ≤ 11 := by
    by_contra h
    have hk12 : k = 12 := by omega
    have h1 := hkc hk12
    omega
  refine ⟨k, fun j => f j + 60, hk11, ?_⟩
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show f j + 60 + 1 = f j + 61 by omega, pow_add]


lemma split_step {k : ℕ} (f : Fin k → ℕ) (h : ∃ i, 1 ≤ f i) :
    ∃ g : Fin (k + 1) → ℕ, ∑ i : Fin k, 2 ^ (f i + 1) = ∑ i : Fin (k + 1), 2 ^ (g i + 1) := by
  obtain ⟨i₀, hi₀⟩ := h
  let g : Fin k → ℕ := fun j => if j = i₀ then f i₀ - 1 else f j
  refine ⟨Fin.snoc g (f i₀ - 1), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : ∑ i : Fin k, 2 ^ (f i + 1) =
      2 ^ (f i₀ + 1) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hgsum : ∑ i : Fin k, 2 ^ (g i + 1) =
      2 ^ (f i₀) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i + 1) := by
    have hins : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    conv_lhs => rw [hins]
    rw [Finset.sum_insert (by simp)]
    have hg₀ : g i₀ = f i₀ - 1 := by simp [g]
    rw [hg₀, Nat.sub_add_cancel hi₀]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
    simp only [g, hne, ↓reduceIte]
  have hlast : 2 ^ (f i₀ - 1 + 1) = 2 ^ (f i₀) := by rw [Nat.sub_add_cancel hi₀]
  have hdouble : 2 ^ (f i₀ + 1) = 2 ^ (f i₀) + 2 ^ (f i₀) := by ring
  rw [hgsum, hlast, hsplit, hdouble]
  omega


lemma pad : ∀ (m k : ℕ), k + m = 11 → ∀ (f : Fin k → ℕ),
    22 ≤ ∑ i : Fin k, 2 ^ (f i + 1) →
    ∃ a : Fin 11 → ℕ, ∑ i : Fin k, 2 ^ (f i + 1) = ∑ i : Fin 11, 2 ^ (a i + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk f _
    have hk11 : k = 11 := by omega
    subst hk11
    exact ⟨f, rfl⟩
  | succ m ih =>
    intro k hk f hT
    have hk11 : k ≤ 11 := by omega
    have hex : ∃ i, 1 ≤ f i := by
      by_contra h
      have hall : ∀ i, f i = 0 := fun i => by have := not_exists.mp h i; omega
      have hconst : ∑ i : Fin k, 2 ^ (f i + 1) = 2 * k := by
        have h2 : ∀ i : Fin k, 2 ^ (f i + 1) = 2 := fun i => by rw [hall i]; rfl
        rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_univ]
        simp
        ring
      omega
    obtain ⟨g, hg⟩ := split_step f hex
    obtain ⟨a, ha⟩ := ih (k + 1) (by omega) g (by omega)
    exact ⟨a, hg.trans ha⟩


lemma exists_shift {K X : ℕ} (hK : 0 < K) (hK2 : 2 ∣ K) (hX : K + 4 ≤ X) {N : ℕ}
    (hgt : X + 22 < N) (hub : N ≤ (2 ^ 12 - 2) * K + X) (hE : Even N) :
    ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 ^ 12 - 2 ∧ 4 ≤ N - M * K ∧ N - M * K ≤ X ∧
      Even (N - M * K) ∧ M * K ≤ N := by
  let x := N - X
  have hNeq : N = x + X := by dsimp [x]; omega
  have hx22 : 22 < x := by dsimp [x]; omega
  have hxub : x ≤ (2 ^ 12 - 2) * K := by dsimp [x]; omega
  let q := (x + K - 1) / K
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact Nat.div_pos (by omega) hK
  have hqub : q ≤ 2 ^ 12 - 2 := by
    dsimp [q]
    have hlt : x + K - 1 < (2 ^ 12 - 1) * K := by omega
    have h1 := (Nat.div_lt_iff_lt_mul hK).mpr hlt
    omega
  set P := q * K
  have hP1 : P ≤ x + K - 1 := by
    dsimp [P, q]
    exact Nat.div_mul_le_self _ _
  have hP2 : x ≤ P := by
    have h1 : P + (x + K - 1) % K = x + K - 1 := by
      dsimp [P, q]
      have h := Nat.div_add_mod (x + K - 1) K
      rw [mul_comm] at h
      exact h
    have h2 : (x + K - 1) % K < K := Nat.mod_lt _ hK
    omega
  have hPle : P ≤ N := by omega
  have hr4 : 4 ≤ N - P := by omega
  have hrX : N - P ≤ X := by omega
  have hrE : Even (N - P) := by
    have hdvd : 2 ∣ P := by
      dsimp [P]
      exact dvd_mul_of_dvd_right hK2 q
    rw [Nat.even_iff] at hE ⊢
    have hP2' : P % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact ⟨q, hq1, hqub, hr4, hrX, hrE, hPle⟩

end Conjectures.Goldbach.LinnikElevenBinaryBridge_aux

theorem Conjectures.Goldbach.LinnikElevenBinaryBridge :
(∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 26 ≤ N → N ≤ (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1)) := by
  intro hLow N hN26 hNub hEven
  open Conjectures.Goldbach.LinnikElevenBinaryBridge_aux in
  by_cases hA : N ≤ 4 * 10 ^ 18 + 22
  · have hn4 : 4 ≤ N - 22 := by omega
    have hnX : N - 22 ≤ 4 * 10 ^ 18 := by omega
    have hnE : Even (N - 22) := by
      rw [Nat.even_iff] at hEven ⊢
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := hLow (N - 22) hn4 hnX hnE
    refine ⟨p, q, hp, hq, fun _ => 0, ?_⟩
    have hsum : ∑ i : Fin 11, 2 ^ ((0 : ℕ) + 1) = 22 := by
      rw [Finset.sum_const, Finset.card_univ]
      simp
    have hN : N = (N - 22) + 22 := by omega
    rw [hN, hpq, hsum]
  · have hgt : 4 * 10 ^ 18 + 22 < N := by omega
    have hX : 2 ^ 61 + 4 ≤ 4 * 10 ^ 18 := by norm_num
    have hK : 0 < 2 ^ 61 := by positivity
    have hK2 : (2 : ℕ) ∣ 2 ^ 61 := by norm_num
    obtain ⟨M, hM1, hMub, hr4, hrX, hrE, hMKleN⟩ :=
      exists_shift hK hK2 hX hgt hNub hEven
    obtain ⟨p, q, hp, hq, hpq⟩ := hLow (N - M * 2 ^ 61) hr4 hrX hrE
    obtain ⟨k, f, hk, hsum⟩ := rep_shift hMub
    have hT22 : 22 ≤ M * 2 ^ 61 := by
      have h2 : 2 ^ 61 ≤ M * 2 ^ 61 := by
        calc 2 ^ 61 = 1 * 2 ^ 61 := by ring
          _ ≤ M * 2 ^ 61 := Nat.mul_le_mul_right _ hM1
      omega
    have hpad : k + (11 - k) = 11 := by omega
    obtain ⟨a, ha⟩ := pad (11 - k) k hpad f (hT22.trans_eq hsum)
    refine ⟨p, q, hp, hq, a, ?_⟩
    have hN : N = (N - M * 2 ^ 61) + M * 2 ^ 61 := by omega
    rw [hN, hpq, hsum, ha]
