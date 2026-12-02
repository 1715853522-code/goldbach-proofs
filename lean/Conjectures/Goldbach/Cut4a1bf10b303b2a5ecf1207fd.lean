import Mathlib

namespace OC0109

open Finset

/-- The prime logarithmic weight. -/
noncomputable def w (n : ℕ) : ℝ := if Nat.Prime n then Real.log (n : ℝ) else 0

/-- The odd central window. -/
def win (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1)

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

theorem theta_nat (n : ℕ) : Chebyshev.theta (n : ℝ) = ∑ x ∈ Ioc 0 n, w x := by
  unfold Chebyshev.theta w
  rw [Nat.floor_natCast, Finset.sum_filter]

theorem sum_Ioc_w (A B : ℕ) (hAB : A ≤ B) :
    ∑ x ∈ Ioc A B, w x = Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) := by
  rw [theta_nat, theta_nat, ← Finset.sum_Ioc_consecutive w (Nat.zero_le A) hAB]
  ring

/-- Twice the number of odd integers in the interval, plus one, is at least its length. -/
theorem odd_count (A : ℕ) : ∀ B : ℕ, A ≤ B →
    B - A + B % 2 ≤ 2 * ((Ioc A B).filter (fun x => x % 2 = 1)).card + 1 := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.card_empty]
    omega
  | succ B hB ih =>
    have hins : Ioc A (B + 1) = insert (B + 1) (Ioc A B) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hins, Finset.filter_insert]
    by_cases hodd : (B + 1) % 2 = 1
    · rw [if_pos hodd, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg hodd]
      omega

theorem window_eq (N A B : ℕ) (hN : 1 ≤ N) (hA : A = (N - 1) / 3) (hB : B = 2 * N / 3) :
    win N = (Ioc A B).filter (fun x => x % 2 = 1) := by
  subst hA hB
  ext x
  simp only [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

/-- The reflection of the window through its centre preserves it when the target is even. -/
theorem reflect_sum (N : ℕ) (hN : N % 2 = 0) :
    ∑ x ∈ win N, w (N - x) = ∑ x ∈ win N, w x := by
  apply Finset.sum_nbij' (fun x => N - x) (fun x => N - x)
  · intro x hx
    simp only [win, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [win, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [win, Finset.mem_filter, Finset.mem_range] at hx
    show N - (N - x) = x
    omega
  · intro x hx
    simp only [win, Finset.mem_filter, Finset.mem_range] at hx
    show N - (N - x) = x
    omega
  · intro x _
    rfl

/-- The prime number theorem in two-sided eventual form. -/
theorem pnt_eventually (η : ℝ) (hη : 0 < η) :
    ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (1 - η) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + η) * x := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 1 - η < Chebyshev.theta x / x :=
    h.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.theta x / x < 1 + η :=
    h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨max a 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  obtain ⟨hl, hu⟩ := ha x (le_trans (le_max_left _ _) hx)
  rw [lt_div_iff₀ hxpos] at hl
  rw [div_lt_iff₀ hxpos] at hu
  exact ⟨hl.le, hu.le⟩

theorem main_bound (η : ℝ) (hη : 0 < η) (x0 : ℝ) (hx0 : 1 ≤ x0)
    (hpnt : ∀ x : ℝ, x0 ≤ x →
      (1 - η) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + η) * x)
    (N : ℕ) (hN2 : N % 2 = 0) (hNbig : 3 * x0 + 4 ≤ (N : ℝ)) :
    ∑ x ∈ win N, (2 * w x + 2 * w (N - x) - 4) ≤ (2 / 3 + 4 * η) * (N : ℝ) + 4 := by
  have hN1 : 1 ≤ N := by
    have h : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (N - 1) / 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 * N / 3 := ⟨_, rfl⟩
  have hAB : A ≤ B := by omega
  have h3A : N ≤ 3 * A + 3 := by omega
  have h3A' : 3 * A + 1 ≤ N := by omega
  have h3B : 3 * B ≤ 2 * N := by omega
  have hwin : win N = (Ioc A B).filter (fun x => x % 2 = 1) := window_eq N A B hN1 hA hB
  have hsplit : ∑ x ∈ win N, (2 * w x + 2 * w (N - x) - 4) =
      4 * ∑ x ∈ win N, w x - 4 * ((win N).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      reflect_sum N hN2, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum : ∑ x ∈ win N, w x ≤ Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) := by
    rw [← sum_Ioc_w A B hAB, hwin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => w_nonneg x)
  have hcard : B - A ≤ 2 * (win N).card + 1 := by
    have h := odd_count A B hAB
    rw [hwin]
    omega
  have hcardR : (B : ℝ) - (A : ℝ) ≤ 2 * ((win N).card : ℝ) + 1 := by
    have h : ((B - A : ℕ) : ℝ) ≤ ((2 * (win N).card + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub hAB] at h
    push_cast at h
    exact h
  have hAr : (N : ℝ) ≤ 3 * (A : ℝ) + 3 := by exact_mod_cast h3A
  have hAr' : 3 * (A : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h3A'
  have hBr : 3 * (B : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h3B
  have hABr : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hAx : x0 ≤ (A : ℝ) := by linarith
  have hBx : x0 ≤ (B : ℝ) := le_trans hAx hABr
  have hθB := (hpnt (B : ℝ) hBx).2
  have hθA := (hpnt (A : ℝ) hAx).1
  have hη1 : η * ((A : ℝ) + (B : ℝ)) ≤ η * (N : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  rw [hsplit]
  nlinarith [hsum, hcardR, hθB, hθA, hη1, hAr, hAr', hBr]

end OC0109

theorem Conjectures.Goldbach.Cut4a1bf10b303b2a5ecf1207fd : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ∑ x4 ∈ Finset.range ((2 : ℕ) ^ x3 + (1 : ℕ)) with (2 : ℕ) ^ x3 ≤ (3 : ℕ) * x4 ∧ (3 : ℕ) * x4 ≤ (2 : ℕ) * (2 : ℕ) ^ x3 ∧ x4 % (2 : ℕ) = (1 : ℕ), ((((2 : ℝ) * if Nat.Prime x4 then Real.log ↑x4 else (0 : ℝ)) + (2 : ℝ) * if Nat.Prime ((2 : ℕ) ^ x3 - x4) then Real.log ↑((2 : ℕ) ^ x3 - x4) else (0 : ℝ)) - (4 : ℝ)) ≤ ((2 / 3 : ℝ) + x1) * (2 : ℝ) ^ x3) := by
  intro ε hε
  obtain ⟨x0, hx0, hpnt⟩ := OC0109.pnt_eventually (ε / 8) (by positivity)
  refine ⟨Nat.ceil (3 * x0 + 4 + 8 / ε) + 1, fun k hk => ?_⟩
  have hkR : 3 * x0 + 4 + 8 / ε ≤ (k : ℝ) := by
    have h1 : 3 * x0 + 4 + 8 / ε ≤ (Nat.ceil (3 * x0 + 4 + 8 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 * x0 + 4 + 8 / ε) : ℝ) ≤ (k : ℝ) := by
      have h3 : Nat.ceil (3 * x0 + 4 + 8 / ε) ≤ k := by omega
      exact_mod_cast h3
    linarith
  have hpow : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have h3 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast h3
  have h8 : 0 < 8 / ε := by positivity
  have hpar : (2 ^ k) % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    omega
  have hmain := OC0109.main_bound (ε / 8) (by positivity) x0 hx0 hpnt (2 ^ k) hpar (by linarith)
  calc _ = ∑ x ∈ OC0109.win (2 ^ k), (2 * OC0109.w x + 2 * OC0109.w (2 ^ k - x) - 4) := rfl
    _ ≤ (2 / 3 + 4 * (ε / 8)) * ((2 ^ k : ℕ) : ℝ) + 4 := hmain
    _ ≤ ((2 / 3 : ℝ) + ε) * (2 : ℝ) ^ k := by
      have hN : (8 / ε : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by linarith
      have hN' : 8 ≤ ε * ((2 ^ k : ℕ) : ℝ) := by
        rw [div_le_iff₀ hε] at hN
        linarith
      push_cast at hN' ⊢
      nlinarith [hN']
