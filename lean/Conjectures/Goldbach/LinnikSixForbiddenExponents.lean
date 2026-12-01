import Mathlib
import Conjectures.Cuts.Task356f2f21291abfecdf3a992b

/-!
Weighted loss under arbitrary deletions of positive binary exponents.
The six-power count extracted from @yanze6767 and the two-shift upper bound are
imported through @qmhou's verified closed-endpoint proof (upstream Apache-2.0).
-/

open Finset Filter Goldbach.Linnik Goldbach.Linnik6

namespace LinnikSixForbidden

def shift {r l : ℕ} (v : Fin l → ℕ) (t : Fin r → Fin l) : ℕ :=
  ∑ j, v (t j)

noncomputable def mass (r : ℕ) {l : ℕ} (v : Fin l → ℕ)
    (w : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ t : Fin r → Fin l, w (M-shift v t)

private theorem shift_cons {r l : ℕ} (v : Fin l → ℕ) (i : Fin l)
    (t : Fin r → Fin l) : shift v (Fin.cons i t) = v i + shift v t := by
  unfold shift
  rw [Fin.sum_univ_succ]
  rfl

private theorem mass_succ (r : ℕ) {l : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (M : ℕ) :
    mass (r+1) v w M = ∑ i : Fin l, mass r v w (M-v i) := by
  unfold mass
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (r+1) => Fin l)
    (fun p => w (M - shift v (Fin.cons p.1 p.2))) _ (fun _ => rfl), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  rw [shift_cons, Nat.sub_sub]

private theorem mass_many {l N : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2)
    (r : ℕ) (M : ℕ) (hM : M ≤ N) : mass (r+2) v w M ≤ C*N*(l:ℝ)^(r+2) := by
  induction r generalizing M with
  | zero =>
    rw [show 0+2=2 by rfl, show (2:ℕ)=1+1 by rfl, mass_succ]
    change (∑ i : Fin l, mass (0+1) v w (M-v i)) ≤ _
    simp_rw [mass_succ 0]
    have hzero (K : ℕ) : mass 0 v w K = w K := by
      unfold mass shift
      simp only [Fin.sum_univ_zero, Nat.sub_zero, Fintype.sum_unique]
    simpa only [hzero] using hTwo M hM
  | succ r ih =>
    rw [show r+1+2=r+2+1 by omega, mass_succ]
    calc
      _ ≤ ∑ i : Fin l, C*N*(l:ℝ)^(r+2) :=
        sum_le_sum fun i _ => ih _ ((Nat.sub_le _ _).trans hM)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring

private theorem bad_at_zero {l N : ℕ} (F : Finset ℕ) (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2) :
    (∑ t : Fin 6 → Fin l, if (t 0).val + 1 ∈ F then w (N-shift v t) else 0)
      ≤ (F.card:ℝ)*C*N*(l:ℝ)^5 := by
  classical
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin 6 => Fin l)
    (fun p => if p.1.val + 1 ∈ F then w (N-shift v (Fin.cons p.1 p.2)) else 0) _
    (fun _ => rfl), Fintype.sum_prod_type]
  have hsum (i : Fin l) :
      (∑ t : Fin 5 → Fin l,
        if i.val + 1 ∈ F then w (N-shift v (Fin.cons i t)) else 0) =
      if i.val + 1 ∈ F then mass 5 v w (N-v i) else 0 := by
    by_cases h : i.val + 1 ∈ F
    · simp only [h,ite_true,mass,shift_cons,Nat.sub_sub]
    · simp only [h,ite_false,sum_const_zero]
  simp_rw [hsum]
  let I := (univ : Finset (Fin l)).filter (fun i => i.val + 1 ∈ F)
  rw [← sum_filter]

  have hI : I.card ≤ F.card := by
    apply card_le_card_of_injOn (fun i : Fin l ↦ i.val + 1)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext (Nat.add_right_cancel hij)
  calc
    _ ≤ ∑ i ∈ I, C*N*(l:ℝ)^5 := by
      apply sum_le_sum
      intro i _
      exact mass_many v w C hTwo 3 (N-v i) (Nat.sub_le _ _)
    _ = (I.card:ℝ)*(C*N*(l:ℝ)^5) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI : (I.card:ℝ) ≤ F.card)
        (show 0 ≤ C*N*(l:ℝ)^5 by positivity)
      exact h.trans_eq (by ring)

/-- Weighted loss from tuples that use a forbidden exponent in at least one coordinate. -/
theorem bad_mass_le {l N : ℕ} (F : Finset ℕ) (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, 0 ≤ w m)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2) :
    (∑ t : Fin 6 → Fin l, if ∃ k : Fin 6, (t k).val + 1 ∈ F then
      w (N-shift v t) else 0) ≤ 6*(F.card:ℝ)*C*N*(l:ℝ)^5 := by
  classical
  let f (k : Fin 6) (t : Fin 6 → Fin l) :=
    if (t k).val + 1 ∈ F then w (N-shift v t) else 0
  have hf (k t) : 0 ≤ f k t := by
    dsimp only [f]
    split
    · exact hw _
    · exact le_rfl
  have point (t : Fin 6 → Fin l) :
      (if ∃ k : Fin 6, (t k).val + 1 ∈ F then w (N-shift v t) else 0) ≤ ∑ k, f k t := by
    split
    · rename_i h
      obtain ⟨k,hk⟩ := h
      have hle := single_le_sum (f := fun j => f j t) (fun j _ => hf j t) (mem_univ k)
      simpa only [f,hk,ite_true] using hle
    · exact sum_nonneg fun k _ => hf k t
  have hcoord (k : Fin 6) : (∑ t, f k t) ≤ (F.card:ℝ)*C*N*(l:ℝ)^5 := by
    let p : Fin 6 ≃ Fin 6 := Equiv.swap 0 k
    let e : (Fin 6 → Fin l) ≃ (Fin 6 → Fin l) := Equiv.arrowCongr p (Equiv.refl _)
    have he (t : Fin 6 → Fin l) (i : Fin 6) : e t i = t (p.symm i) := rfl
    have heq (t : Fin 6 → Fin l) : f k (e t) = f 0 t := by
      have hk : p.symm k = 0 := by simp only [p,Equiv.symm_swap,Equiv.swap_apply_right]
      have hs : shift v (e t) = shift v t := by
        simp only [shift,he]
        exact p.symm.sum_comp (fun i => v (t i))
      simp only [f,he,hk,hs]
    calc
      _ = ∑ t, f k (e t) := (e.sum_comp (f k)).symm
      _ = ∑ t, f 0 t := sum_congr rfl fun t _ => heq t
      _ ≤ _ := bad_at_zero F v w C hC hTwo
  calc
    _ ≤ ∑ t, ∑ k, f k t := sum_le_sum fun t _ => point t
    _ = ∑ k, ∑ t, f k t := sum_comm
    _ ≤ ∑ _k : Fin 6, (F.card:ℝ)*C*N*(l:ℝ)^5 := sum_le_sum fun k _ => hcoord k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring


/-- The prime conditions make both choices of endpoints in the prime sum equivalent. -/
private theorem weight_eq (m : ℕ) :
    primeWeight m =
      ∑ p ∈ (Icc 2 m).filter (fun p ↦ Nat.Prime p ∧ Nat.Prime (m-p)),
        Real.log (p : ℝ) * Real.log ((m-p : ℕ) : ℝ) := by
  classical
  unfold primeWeight
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext p
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hpm⟩, hp, hq⟩
    exact ⟨⟨hp.two_le, hpm.trans (Nat.sub_le _ _)⟩, hp, hq⟩
  · rintro ⟨⟨hp2, _⟩, hp, hq⟩
    have hpos := hq.pos
    exact ⟨⟨by omega, by omega⟩, hp, hq⟩

/-- Adding one to each finite index identifies the retained tuples with the frozen product. -/
private theorem good_mass_eq (N l : ℕ) (F : Finset ℕ) :
    (∑ t : Fin 6 → Fin l, if (∃ k : Fin 6, (t k).val + 1 ∈ F) then 0 else
      primeWeight (N - shift (fun j : Fin l ↦ 2^(j.val+1)) t)) =
    ∑ t ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Icc 1 l \ F),
      primeWeight (N - ∑ i, (2 : ℕ)^(t i)) := by
  classical
  rw [show (∑ t : Fin 6 → Fin l, if (∃ k : Fin 6, (t k).val + 1 ∈ F) then 0 else
      primeWeight (N - shift (fun j : Fin l ↦ 2^(j.val+1)) t)) =
        ∑ t ∈ (univ : Finset (Fin 6 → Fin l)).filter (fun t ↦ ¬ ∃ k : Fin 6, (t k).val + 1 ∈ F),
          primeWeight (N - shift (fun j : Fin l ↦ 2^(j.val+1)) t) by
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : ∃ k : Fin 6, (t k).val + 1 ∈ F <;> simp only [h, not_true, not_false_eq_true,
      ite_true, ite_false]]
  apply sum_bij (fun (t : Fin 6 → Fin l) _ (i : Fin 6) ↦ (t i).val+1)
  · intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_left _ _, (t i).isLt⟩,
      fun h ↦ (mem_filter.mp ht).2 ⟨i,h⟩⟩
  · intro t _ u _ h
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrFun h i))
  · intro t ht
    have hi (i : Fin 6) := mem_sdiff.mp (Fintype.mem_piFinset.mp ht i)
    have hil (i : Fin 6) := mem_Icc.mp (hi i).1
    let u (i : Fin 6) : Fin l := ⟨t i - 1, by have := hil i; omega⟩
    have hu (i : Fin 6) : (u i).val + 1 = t i := by
      dsimp only [u]
      have := (hil i).1
      omega
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext hu⟩
    rintro ⟨k,hk⟩
    exact (hi k).2 ((hu k) ▸ hk)
  · intro _ _
    rfl

end LinnikSixForbidden

open LinnikSixForbidden

theorem Conjectures.Goldbach.LinnikSixForbiddenExponents : (by
  classical
  exact let L := fun N : ℕ => Nat.log 2 N / 2
    let W := fun (N : ℕ) (F : Finset ℕ) =>
      ∑ t ∈ Fintype.piFinset (fun _ : Fin 6 => Finset.Icc 1 (L N) \ F),
        let s : ℕ := ∑ i : Fin 6, (2 : ℕ) ^ (t i)
        ∑ p ∈ (Finset.Icc 2 (N - s)).filter (fun p => Nat.Prime p ∧ Nat.Prime (N - s - p)),
          Real.log (p : ℝ) * Real.log ((N - s - p : ℕ) : ℝ)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ F : Finset ℕ, F ⊆ Finset.Icc 1 (L N) →
        (N : ℝ) * (L N : ℝ) ^ 6 / 500 - C * (F.card : ℝ) * (N : ℝ) * (L N : ℝ) ^ 5 ≤ W N F) := by
  classical
  dsimp only
  intro _hGRH
  obtain ⟨A,hA,T₁,hT₁⟩ := Goldbach.Linnik6.shiftedPrimeCount_sq_weighted
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp Goldbach.Linnik6.six_count_lower
  refine ⟨6*A, by positivity, max T₁ T₂, ?_⟩
  intro N hN heven F _hF
  let l := halfLen N
  let v (i : Fin l) := (2:ℕ)^(i.val+1)
  have two : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, primeWeight (M-v i-v j)) ≤ A*N*(l:ℝ)^2 :=
    fun M hM ↦ (LinnikSixResearch.two_free_le_hits N M l hM).trans
      (hT₁ N ((le_max_left _ _).trans hN))
  have hw (m : ℕ) : 0 ≤ primeWeight m :=
    sum_nonneg fun p _ ↦ mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)
  have lower := hT₂ N ((le_max_right _ _).trans hN) heven
  change (1/500:ℝ)*((N:ℝ)*(l:ℝ)^6) ≤ mass 6 v primeWeight N at lower
  let w (t : Fin 6 → Fin l) := primeWeight (N-shift v t)
  let bad (t : Fin 6 → Fin l) := ∃ k : Fin 6, (t k).val + 1 ∈ F
  have loss : (∑ t, if bad t then w t else 0) ≤ 6*(F.card:ℝ)*A*N*(l:ℝ)^5 :=
    bad_mass_le F v primeWeight A hA.le hw two
  have split_mass : mass 6 v primeWeight N =
      (∑ t, if bad t then w t else 0) + (∑ t, if bad t then 0 else w t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : bad t <;> simp only [h, ite_true, ite_false, zero_add, add_zero, w]
  have good : (N:ℝ)*(l:ℝ)^6/500 - (6*A)*(F.card:ℝ)*N*(l:ℝ)^5 ≤
      ∑ t, if bad t then 0 else w t := by
    linarith only [lower, split_mass, loss]
  have hsum := good_mass_eq N l F
  change (∑ t, if bad t then 0 else w t) = _ at hsum
  rw [hsum] at good
  simpa only [weight_eq, l, halfLen] using good
