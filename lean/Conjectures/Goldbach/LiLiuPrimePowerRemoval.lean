import Mathlib

open Finset

namespace LiLiuPPR

noncomputable section

private def eulerProd : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

private def localFac (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private def ss (N : ℕ) : ℝ := 2 * eulerProd * localFac N

private def term (φ : ℝ → ℝ) (N n : ℕ) : ℝ :=
  if Nat.Coprime (n * (N - n)) N then
    (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
      φ ((n : ℝ) / (N : ℝ)) * φ (((N - n : ℕ) : ℝ) / (N : ℝ))
  else 0

private def ppFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)

private def goodFinset (φ : ℝ → ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n.Prime ∧ (N - n).Prime ∧ φ ((n : ℝ) / (N : ℝ)) ≠ 0)

private def target (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun p => Nat.Prime p ∧ 3 * p ≥ N ∧ 3 * p ≤ 2 * N ∧ Nat.Prime (N - p))

private lemma localFac_ge_one (N : ℕ) : 1 ≤ localFac N := by
  unfold localFac
  refine Finset.prod_induction (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))
    (fun x : ℝ => 1 ≤ x) ?_ (by norm_num) ?_
  · intro a b ha hb
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ a * b := mul_le_mul ha hb (by linarith) (by linarith)
  · intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [le_div_iff₀ hpos]
    linarith

private lemma localFac_pos (N : ℕ) : 0 < localFac N := by
  unfold localFac
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  exact div_pos (by linarith) (by linarith)

private lemma mangoldt_le_log_of_le {m N : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    (ArithmeticFunction.vonMangoldt m : ℝ) ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    calc (ArithmeticFunction.vonMangoldt 0 : ℝ) ≤ Real.log ((0 : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ = 0 := by simp
      _ ≤ Real.log (N : ℝ) := h0
  · refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
    exact Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hm)

private lemma term_le {φ : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {N n : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) : term φ N n ≤ (Real.log (N : ℝ)) ^ 2 := by
  unfold term
  split_ifs
  · have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (N : ℝ) :=
      mangoldt_le_log_of_le hn hN
    have h2 : (ArithmeticFunction.vonMangoldt (N - n) : ℝ) ≤ Real.log (N : ℝ) :=
      mangoldt_le_log_of_le (Nat.sub_le N n) hN
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have ha : 0 ≤ φ ((n : ℝ) / (N : ℝ)) := hφ0 _
    have hb : 0 ≤ φ (((N - n : ℕ) : ℝ) / (N : ℝ)) := hφ0 _
    have ha1 : φ ((n : ℝ) / (N : ℝ)) ≤ 1 := hφ1 _
    have hb1 : φ (((N - n : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := hφ1 _
    have hA : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hB : 0 ≤ (ArithmeticFunction.vonMangoldt (N - n) : ℝ) :=
      ArithmeticFunction.vonMangoldt_nonneg
    calc (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          φ ((n : ℝ) / (N : ℝ)) * φ (((N - n : ℕ) : ℝ) / (N : ℝ))
        ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
            1 * 1 := by
          refine mul_le_mul ?_ hb1 hb (by positivity)
          exact mul_le_mul_of_nonneg_left ha1 (mul_nonneg hA hB)
      _ = (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) :=
          by ring
      _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul h1 h2 hB hL
      _ = (Real.log (N : ℝ)) ^ 2 := by ring
  · exact sq_nonneg _

private lemma ppFinset_card (N : ℕ) : (ppFinset N).card ≤ Nat.sqrt N * Nat.log 2 N := by
  classical
  have hsub : ∀ m ∈ ppFinset N, (m.minFac, m.factorization m.minFac) ∈
      (Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hpp, hnpr⟩
    have hm1 : m ≠ 1 := fun h => by rw [h] at hpp; exact not_isPrimePow_one hpp
    have hmk : m.minFac ^ m.factorization m.minFac = m := hpp.minFac_pow_factorization_eq
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hk0 : m.factorization m.minFac ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hmk
      exact hm1 hmk.symm
    have hk1 : m.factorization m.minFac ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hmk
      exact hnpr (hmk ▸ hp)
    have hk2 : 2 ≤ m.factorization m.minFac := by omega
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    have hp2 : m.minFac * m.minFac ≤ N := by
      calc m.minFac * m.minFac = m.minFac ^ 2 := by ring
        _ ≤ m.minFac ^ m.factorization m.minFac :=
            pow_le_pow_right₀ (Nat.Prime.one_lt hp).le hk2
        _ = m := hmk
        _ ≤ N := hmN
    have hklog : m.factorization m.minFac ≤ Nat.log 2 N := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      calc 2 ^ m.factorization m.minFac ≤ m.minFac ^ m.factorization m.minFac :=
            Nat.pow_le_pow_left (Nat.Prime.two_le hp) _
        _ = m := hmk
        _ ≤ N := hmN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.two_le hp, Nat.le_sqrt.mpr hp2⟩,
       Finset.mem_Icc.mpr ⟨hk2, hklog⟩⟩
  have hinj : ((ppFinset N : Finset ℕ) : Set ℕ).InjOn
      (fun m => (m.minFac, m.factorization m.minFac)) := by
    intro a ha b hb hab
    have hka : a.minFac ^ a.factorization a.minFac = a :=
      (Finset.mem_filter.mp ha).2.1.minFac_pow_factorization_eq
    have hkb : b.minFac ^ b.factorization b.minFac = b :=
      (Finset.mem_filter.mp hb).2.1.minFac_pow_factorization_eq
    have e1 : a.minFac = b.minFac := (Prod.mk.inj hab).1
    have e2 : a.factorization a.minFac = b.factorization b.minFac := (Prod.mk.inj hab).2
    calc a = a.minFac ^ a.factorization a.minFac := hka.symm
      _ = b.minFac ^ b.factorization b.minFac := by rw [e2, e1]
      _ = b := hkb
  have hcard : (ppFinset N).card ≤
      ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card :=
    Finset.card_le_card_of_injOn _ hsub hinj
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hcard
  have hs1 : Nat.sqrt N + 1 - 2 ≤ Nat.sqrt N := by omega
  have hs2 : Nat.log 2 N + 1 - 2 ≤ Nat.log 2 N := by omega
  exact le_trans hcard (Nat.mul_le_mul hs1 hs2)

private lemma ppFinset_card_real {N : ℕ} (hN : 1 ≤ N) :
    ((ppFinset N).card : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
  have hcard := ppFinset_card N
  have hsqrt : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
    have hsq' : ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hsq
    rw [sq]
    exact hsq'
  have hlog : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hN0 : N ≠ 0 := by omega
    have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hN0
    have hlg : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2 hk
    linarith
  calc ((ppFinset N).card : ℝ) ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private lemma sum_term_le {φ : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, term φ N n ≤
      (Real.log (N : ℝ)) ^ 2 *
        (((goodFinset φ N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)) := by
  classical
  have hpoint : ∀ n ∈ Finset.Icc 1 N, term φ N n ≤ (Real.log (N : ℝ)) ^ 2 *
      ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
       (if n ∈ ppFinset N then (1 : ℝ) else 0) +
       (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hterm := term_le hφ0 hφ1 hnIcc.2 hN
    have hnn : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
    by_cases hφn : φ ((n : ℝ) / (N : ℝ)) = 0
    · have hz : term φ N n = 0 := by
        unfold term
        split_ifs
        · rw [hφn]; ring
        · rfl
      have hpos : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 *
          ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
           (if n ∈ ppFinset N then (1 : ℝ) else 0) +
           (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) :=
        mul_nonneg hnn (by split_ifs <;> norm_num)
      linarith
    · by_cases hg : n.Prime ∧ (N - n).Prime
      · have hmem : n ∈ goodFinset φ N := Finset.mem_filter.mpr ⟨hn, hg.1, hg.2, hφn⟩
        have e1 : (if n ∈ goodFinset φ N then (1 : ℝ) else 0) = 1 := by simp [hmem]
        have h2 : (0 : ℝ) ≤ (if n ∈ ppFinset N then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if N - n ∈ ppFinset N then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hge : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 *
            ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
             (if n ∈ ppFinset N then (1 : ℝ) else 0) +
             (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
          calc (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
            _ ≤ (Real.log (N : ℝ)) ^ 2 *
                ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
                 (if n ∈ ppFinset N then (1 : ℝ) else 0) +
                 (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
              refine mul_le_mul_of_nonneg_left ?_ hnn
              rw [e1]
              linarith
        linarith
      · by_cases h1 : n ∈ ppFinset N
        · have e1 : (if n ∈ ppFinset N then (1 : ℝ) else 0) = 1 := by simp [h1]
          have h2 : (0 : ℝ) ≤ (if n ∈ goodFinset φ N then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ (if N - n ∈ ppFinset N then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have hge : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 *
              ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
               (if n ∈ ppFinset N then (1 : ℝ) else 0) +
               (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
            calc (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
              _ ≤ (Real.log (N : ℝ)) ^ 2 *
                  ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
                   (if n ∈ ppFinset N then (1 : ℝ) else 0) +
                   (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
                refine mul_le_mul_of_nonneg_left ?_ hnn
                rw [e1]
                linarith
          linarith
        · by_cases h2 : N - n ∈ ppFinset N
          · have e2 : (if N - n ∈ ppFinset N then (1 : ℝ) else 0) = 1 := by simp [h2]
            have h3 : (0 : ℝ) ≤ (if n ∈ goodFinset φ N then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have h4 : (0 : ℝ) ≤ (if n ∈ ppFinset N then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have hge : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 *
                ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
                 (if n ∈ ppFinset N then (1 : ℝ) else 0) +
                 (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
              calc (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
                _ ≤ (Real.log (N : ℝ)) ^ 2 *
                    ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
                     (if n ∈ ppFinset N then (1 : ℝ) else 0) +
                     (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hnn
                  rw [e2]
                  linarith
            linarith
          · have hz : term φ N n = 0 := by
              have hnp : IsPrimePow n → n.Prime := by
                intro h
                by_contra hnp'
                exact h1 (Finset.mem_filter.mpr ⟨hn, h, hnp'⟩)
              have hmp : IsPrimePow (N - n) → (N - n).Prime := by
                intro h
                by_contra hmp'
                rcases Nat.eq_zero_or_pos (N - n) with h0 | hpos
                · rw [h0] at h
                  exact absurd h not_isPrimePow_zero
                · exact h2 (Finset.mem_filter.mpr
                    ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.sub_le N n⟩, h, hmp'⟩)
              have hnot : ¬ (IsPrimePow n ∧ IsPrimePow (N - n)) := by
                rintro ⟨ha, hb⟩
                exact hg ⟨hnp ha, hmp hb⟩
              have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) *
                  (ArithmeticFunction.vonMangoldt (N - n) : ℝ) = 0 := by
                by_contra hne
                have h1' : (ArithmeticFunction.vonMangoldt n : ℝ) ≠ 0 := by
                  intro h0; exact hne (by rw [h0, zero_mul])
                have h2' : (ArithmeticFunction.vonMangoldt (N - n) : ℝ) ≠ 0 := by
                  intro h0; exact hne (by rw [h0, mul_zero])
                exact hnot ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h1',
                  ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h2'⟩
              unfold term
              split_ifs
              · rw [hΛ]; ring
              · rfl
            have hpos : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 *
                ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
                 (if n ∈ ppFinset N then (1 : ℝ) else 0) +
                 (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) :=
              mul_nonneg hnn (by split_ifs <;> norm_num)
            linarith
  have hsum : ∑ n ∈ Finset.Icc 1 N, term φ N n ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
         (if n ∈ ppFinset N then (1 : ℝ) else 0) +
         (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hg1 : ∑ n ∈ Finset.Icc 1 N, (if n ∈ goodFinset φ N then (1 : ℝ) else 0) =
      ((goodFinset φ N).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfeq : (Finset.Icc 1 N).filter (fun n => n ∈ goodFinset φ N) = goodFinset φ N := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfeq]
    simp
  have hg2 : ∑ n ∈ Finset.Icc 1 N, (if n ∈ ppFinset N then (1 : ℝ) else 0) =
      ((ppFinset N).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfeq : (Finset.Icc 1 N).filter (fun n => n ∈ ppFinset N) = ppFinset N := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfeq]
    simp
  have hg3 : ∑ n ∈ Finset.Icc 1 N, (if N - n ∈ ppFinset N then (1 : ℝ) else 0) ≤
      ((ppFinset N).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hsub : ((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N)).image
        (fun n => N - n) ⊆ ppFinset N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact (Finset.mem_filter.mp hn).2
    have hinj : Set.InjOn (fun n : ℕ => N - n)
        ((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      dsimp only at hab
      omega
    have hcard : (((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N)).card : ℝ) ≤
        ((ppFinset N).card : ℝ) := by
      calc (((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N)).card : ℝ)
          = ((((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N)).image
              (fun n => N - n)).card : ℝ) := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ ((ppFinset N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N), (1 : ℝ)
        = (((Finset.Icc 1 N).filter (fun n => N - n ∈ ppFinset N)).card : ℝ) := by simp
      _ ≤ ((ppFinset N).card : ℝ) := hcard
  calc ∑ n ∈ Finset.Icc 1 N, term φ N n
      ≤ (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N,
          ((if n ∈ goodFinset φ N then (1 : ℝ) else 0) +
           (if n ∈ ppFinset N then (1 : ℝ) else 0) +
           (if N - n ∈ ppFinset N then (1 : ℝ) else 0)) := hsum
    _ = (Real.log (N : ℝ)) ^ 2 *
        ((∑ n ∈ Finset.Icc 1 N, (if n ∈ goodFinset φ N then (1 : ℝ) else 0)) +
         (∑ n ∈ Finset.Icc 1 N, (if n ∈ ppFinset N then (1 : ℝ) else 0)) +
         (∑ n ∈ Finset.Icc 1 N, (if N - n ∈ ppFinset N then (1 : ℝ) else 0))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (Real.log (N : ℝ)) ^ 2 *
        (((goodFinset φ N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        linarith

private lemma good_subset {φ : ℝ → ℝ}
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} (hN : 1 ≤ N) :
    goodFinset φ N ⊆ target N := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hpr, hpr2, hφn⟩
  refine Finset.mem_filter.mpr ⟨hnIcc, hpr, ?_, ?_, hpr2⟩
  · have h := (hφsupp _ hφn).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h' : (1 / 3 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by
      rw [le_div_iff₀ hNpos] at h
      linarith
    have h'' : (N : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact_mod_cast h''
  · have h := (hφsupp _ hφn).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h' : (n : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) := by
      rw [div_le_iff₀ hNpos] at h
      linarith
    have h'' : 3 * (n : ℝ) ≤ 2 * (N : ℝ) := by linarith
    exact_mod_cast h''

private lemma main_ineq {φ : ℝ → ℝ} {c : ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} (hN : 1 ≤ N)
    (h : c * ss N ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, term φ N n) :
    c * ss N * (N : ℝ) ≤
      (Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)) := by
  have hsum := sum_term_le hφ0 hφ1 hN
  have hsub := good_subset hφsupp hN
  have hcard : ((goodFinset φ N).card : ℝ) ≤ ((target N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, term φ N n ≤
      (Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)) := by
    refine le_trans hsum ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2 : c * ss N ≤ (1 / (N : ℝ)) *
      ((Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ))) :=
    le_trans h (mul_le_mul_of_nonneg_left hsum2 (by positivity))
  have h3 : c * ss N * (N : ℝ) ≤
      ((1 / (N : ℝ)) *
        ((Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)))) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt hNpos)
  have h4 : (1 / (N : ℝ)) *
      ((Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ))) * (N : ℝ) =
      (Real.log (N : ℝ)) ^ 2 * (((target N).card : ℝ) + 2 * ((ppFinset N).card : ℝ)) := by
    field_simp
  linarith

end
end LiLiuPPR

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.LiLiuPrimePowerRemoval : (by
  classical
  exact let SS : ℕ → ℝ := fun N =>
      2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ (φ : ℝ → ℝ) (c : ℝ), 0 < c → (∀ u : ℝ, 0 ≤ φ u) → (∀ u : ℝ, φ u ≤ 1) →
    (∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) →
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      c * SS N ≤
        (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime (n * (N - n)) N then
          (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
            φ ((n : ℝ) / (N : ℝ)) * φ (((N - n : ℕ) : ℝ) / (N : ℝ)) else 0) →
      c' * SS N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        (((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 3 * p ≥ N ∧ 3 * p ≤ 2 * N ∧
          Nat.Prime (N - p))).card : ℝ)) := by
  dsimp only
  change ∀ (φ : ℝ → ℝ) (c : ℝ), 0 < c → (∀ u : ℝ, 0 ≤ φ u) → (∀ u : ℝ, φ u ≤ 1) →
    (∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) →
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (c * LiLiuPPR.ss N ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, LiLiuPPR.term φ N n) →
      c' * LiLiuPPR.ss N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ((LiLiuPPR.target N).card : ℝ)
  intro φ c hc hφ0 hφ1 hφsupp
  by_cases hP : 0 < LiLiuPPR.eulerProd
  · refine ⟨c / 2, half_pos hc, ?_⟩
    have hs0 : 0 < 2 * LiLiuPPR.eulerProd := by linarith
    have hε : 0 < c * (2 * LiLiuPPR.eulerProd) / 32 := by positivity
    have hev := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).def hε
    have hevN : ∀ᶠ N : ℕ in Filter.atTop,
        (Real.log (N : ℝ)) ^ 3 ≤ (c * (2 * LiLiuPPR.eulerProd) / 32) * Real.sqrt (N : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, Filter.eventually_ge_atTop 1]
        with N hN1 hN2
      have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1'
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog ((3 : ℕ) : ℝ)),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2 : ℝ)),
        ← Real.sqrt_eq_rpow, Real.rpow_natCast (Real.log (N : ℝ)) 3] at hN1
      exact hN1
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hevN
    refine ⟨max N₁ 2, ?_⟩
    intro N hN _ hhyp
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hN1 : 1 ≤ N := by omega
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    set L := Real.log (N : ℝ)
    set R := Real.sqrt (N : ℝ)
    set S := LiLiuPPR.ss N
    set X := ((LiLiuPPR.target N).card : ℝ)
    set Y := ((LiLiuPPR.ppFinset N).card : ℝ)
    have hC : c * S * (N : ℝ) ≤ L ^ 2 * (X + 2 * Y) :=
      LiLiuPPR.main_ineq hφ0 hφ1 hφsupp hN1 hhyp
    have hpp : Y ≤ R * (2 * L) := LiLiuPPR.ppFinset_card_real hN1
    have hcube : L ^ 3 ≤ (c * (2 * LiLiuPPR.eulerProd) / 32) * R := hN₁ N (le_trans (le_max_left _ _) hN)
    have hs0le : 2 * LiLiuPPR.eulerProd ≤ S := by
      calc 2 * LiLiuPPR.eulerProd = 2 * LiLiuPPR.eulerProd * 1 := by ring
        _ ≤ 2 * LiLiuPPR.eulerProd * LiLiuPPR.localFac N :=
            mul_le_mul_of_nonneg_left (LiLiuPPR.localFac_ge_one N) (le_of_lt hs0)
    have hA1 : 2 * L ^ 2 * Y ≤ 2 * L ^ 2 * (R * (2 * L)) :=
      mul_le_mul_of_nonneg_left hpp (by positivity)
    have hA2 : 2 * L ^ 2 * (R * (2 * L)) = 4 * L ^ 3 * R := by ring
    have hA3 : 4 * L ^ 3 * R ≤ 4 * ((c * (2 * LiLiuPPR.eulerProd) / 32) * R) * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 4)) (Real.sqrt_nonneg _)
    have hA4 : 4 * ((c * (2 * LiLiuPPR.eulerProd) / 32) * R) * R =
        (c * (2 * LiLiuPPR.eulerProd) / 8) * R ^ 2 := by ring
    have hR2 : R ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hA : 2 * L ^ 2 * Y ≤ (c * (2 * LiLiuPPR.eulerProd) / 8) * (N : ℝ) := by
      calc 2 * L ^ 2 * Y ≤ 2 * L ^ 2 * (R * (2 * L)) := hA1
        _ = 4 * L ^ 3 * R := hA2
        _ ≤ 4 * ((c * (2 * LiLiuPPR.eulerProd) / 32) * R) * R := hA3
        _ = (c * (2 * LiLiuPPR.eulerProd) / 8) * R ^ 2 := hA4
        _ = (c * (2 * LiLiuPPR.eulerProd) / 8) * (N : ℝ) := by rw [hR2]
    have hB : (c * (2 * LiLiuPPR.eulerProd) / 8) * (N : ℝ) ≤ (c * S / 8) * (N : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs0le (le_of_lt hc)) (by norm_num)
    have hD : c * S * (N : ℝ) ≤ L ^ 2 * X + (c * S / 8) * (N : ℝ) := by
      calc c * S * (N : ℝ) ≤ L ^ 2 * (X + 2 * Y) := hC
        _ = L ^ 2 * X + 2 * L ^ 2 * Y := by ring
        _ ≤ L ^ 2 * X + (c * (2 * LiLiuPPR.eulerProd) / 8) * (N : ℝ) := by
          refine add_le_add (le_refl (L ^ 2 * X)) hA
        _ ≤ L ^ 2 * X + (c * S / 8) * (N : ℝ) := by
          refine add_le_add (le_refl (L ^ 2 * X)) hB
    have hE : (7 * c / 8) * S * (N : ℝ) ≤ L ^ 2 * X := by linarith
    have hSN : 0 ≤ S * (N : ℝ) :=
      mul_nonneg (le_of_lt (lt_of_lt_of_le hs0 hs0le)) (by positivity)
    have hF : (c / 2) * S * (N : ℝ) ≤ (7 * c / 8) * S * (N : ℝ) := by
      calc (c / 2) * S * (N : ℝ) = (c / 2) * (S * (N : ℝ)) := by ring
        _ ≤ (7 * c / 8) * (S * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hSN
        _ = (7 * c / 8) * S * (N : ℝ) := by ring
    have hG : (c / 2) * S * (N : ℝ) ≤ L ^ 2 * X := le_trans hF hE
    rw [div_le_iff₀ (sq_pos_of_pos hlogN)]
    calc (c / 2) * S * (N : ℝ) ≤ L ^ 2 * X := hG
      _ = X * L ^ 2 := by ring
  · refine ⟨1, one_pos, 0, ?_⟩
    intro N _ _ _
    have hQ : 0 ≤ LiLiuPPR.localFac N := le_of_lt (LiLiuPPR.localFac_pos N)
    have hPe : LiLiuPPR.eulerProd ≤ 0 := le_of_not_gt hP
    have hS : LiLiuPPR.ss N ≤ 0 := by
      have h1 : 2 * LiLiuPPR.eulerProd ≤ 0 := by linarith
      have h2 : (2 * LiLiuPPR.eulerProd) * LiLiuPPR.localFac N ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 hQ
      linarith [show LiLiuPPR.ss N = (2 * LiLiuPPR.eulerProd) * LiLiuPPR.localFac N from rfl]
    have hnum : 1 * LiLiuPPR.ss N * (N : ℝ) ≤ 0 := by
      calc 1 * LiLiuPPR.ss N * (N : ℝ) = LiLiuPPR.ss N * (N : ℝ) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS (Nat.cast_nonneg _)
    have hcard : (0 : ℝ) ≤ ((LiLiuPPR.target N).card : ℝ) := Nat.cast_nonneg _
    linarith [div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (Real.log (N : ℝ)))]
