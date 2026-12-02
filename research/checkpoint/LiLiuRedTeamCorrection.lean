import Mathlib

namespace LiLiuRedTeamCorrection

/-- A nonzero sample vector with a large Rayleigh quotient gives a norm lower bound. -/
theorem sample_norm_obstruction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (v : E) {s : ℝ} (hv : 0 < ‖v‖ ^ 2)
    (h : s * ‖v‖ ^ 2 < ‖inner ℂ v (T v)‖) : s < ‖T‖ := by
  have hu := (norm_inner_le_norm (𝕜 := ℂ) v (T v)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v))
  rw [show ‖v‖ * (‖T‖ * ‖v‖) = ‖T‖ * ‖v‖ ^ 2 by ring] at hu
  exact lt_of_mul_lt_mul_right (h.trans_le hu) hv.le

/-- Apply on each eigenvalue before summing against its spectral mass. -/
theorem filtered_minorant (x t p : ℝ) (hp : |p| ≤ 1) :
    (x - t) * p ^ 2 ≤ max (x - t) 0 := by
  rcases le_total x t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hsq : p ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg p) hp 2
    simpa using mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr h)

/-- Strict positivity in both real central directions, including their cross term. -/
theorem plane_margin {a b d u v : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d)
    (unit : u ^ 2 + v ^ 2 = 1) : 0 < a*u^2 + 2*b*u*v + d*v^2 := by
  by_cases hv : v = 0
  · subst v
    have hu : u ^ 2 = 1 := by simpa using unit
    simpa [hu] using ha
  · have hpos := mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hv)
    have h : 0 < a * (a*u^2 + 2*b*u*v + d*v^2) := by
      nlinarith only [hpos, sq_nonneg (a*u + b*v)]
    exact pos_of_mul_pos_right h ha.le

/-- The small-prime divisor sum gives weight one to each rough complement. -/
theorem rough_weight {N m : ℕ} (hm : 0 < m) (w : ℕ →₀ ℚ) (hw : w 1 = 1)
    (small : ∀ d ∈ w.support, ∀ r ∈ d.primeFactors, r ^ 3 ≤ N)
    (rough : ∀ r : ℕ, r.Prime → r ∣ m → N < r ^ 3) :
    (∑ d ∈ m.divisors, w d) = 1 := by
  classical
  calc
    _ = w 1 := by
      apply Finset.sum_eq_single 1
      · intro d hd hd1
        by_contra hn
        have dvd := Nat.dvd_of_mem_divisors hd
        have prime := Nat.minFac_prime hd1
        have factor := Nat.minFac_dvd d
        have mem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨prime, factor, (Nat.pos_of_dvd_of_pos dvd hm).ne'⟩
        exact (small d (Finsupp.mem_support_iff.mpr hn) _ mem).not_gt
          (rough _ prime (factor.trans dvd))
      · exact fun h => (h (Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩)).elim
    _ = 1 := hw

/-- Apply with S the set of prime inputs with a rough semiprime complement. -/
theorem window_count {I S : Finset ℕ} {p q : ℕ} (w : ℕ → ℚ)
    (sub : S ⊆ I) (wp : p ∈ I) (wq : q ∈ I) (ne : p ≠ q)
    (ps : p ∉ S) (qs : q ∉ S)
    (ones : ∀ n ∈ S, w n = 1) (hp : w p = 1) (hq : w q = 1) :
    (S.card : ℚ) + 2 ≤ ∑ n ∈ I, (w n) ^ 2 := by
  classical
  have incl : insert p (insert q S) ⊆ I := Finset.insert_subset wp (Finset.insert_subset wq sub)
  have low := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => (w n) ^ 2) incl
    (fun n _ _ => sq_nonneg _)
  have hs : (∑ n ∈ S, (w n)^2) = S.card := by
    calc
      _ = ∑ _n ∈ S, (1 : ℚ) := Finset.sum_congr rfl (fun n hn => by simp [ones n hn])
      _ = _ := by simp
  rw [Finset.sum_insert (by simp [ne, ps]), Finset.sum_insert qs, hp, hq, hs] at low
  linarith

end LiLiuRedTeamCorrection
