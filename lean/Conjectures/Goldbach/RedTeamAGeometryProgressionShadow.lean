import Mathlib

namespace Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux

/-- progression window -/
def prog (l h q r : ℕ) : Finset ℕ := (Finset.Icc l h).filter (fun k => k % q = r)

/-- full two-set colouring statement -/
def CoreProp (C : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) →
    ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧
      ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
         |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
           |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)))

/-- cost function of the entropy method -/
noncomputable def gcost (K t : ℝ) : ℝ :=
  if 2 ≤ t then K * Real.exp (-(t ^ 2) / 9) else K * Real.log (2 + 1 / t)

/-- entropy-method colouring lemma for an abstract set system (a round colours a tenth) -/
def EntropyProp (K : ℝ) : Prop :=
  ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)) (D : Finset ℕ → ℝ),
    (∀ S ∈ F, S ⊆ X ∧ S.Nonempty ∧ 0 < D S) →
    ∑ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 →
    ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      ∀ S ∈ F, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ D S

/-- primes are sparse in every long segment of an arithmetic progression -/
def SieveProp (C : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ a d L : ℕ, 0 < d → a + (L - 1) * d ≤ n → (n : ℝ) ^ (1 / 8 : ℝ) ≤ (L : ℝ) →
    (((Finset.range L).filter (fun j => Nat.Prime (a + j * d))).card : ℝ)
      ≤ C * (L : ℝ) / Real.sqrt (Real.log n)

/-- Chebyshev bound for a set of primes below `n` -/
def ChebProp (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X : Finset ℕ, X ⊆ Finset.range (n + 1) → (∀ p ∈ X, Nat.Prime p) →
    (X.card : ℝ) * Real.log n ≤ 4 * (n : ℝ)

/-- one round: a colouring of a tenth of `X` with decaying error on all windows of `X` and `Y` -/
def RoundProp (C c : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) →
    ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ c ∧
         |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ c) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                * ((X.card : ℝ) * Real.log n / n) ^ c ∧
           |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                * ((X.card : ℝ) * Real.log n / n) ^ c))

/-- rank of `z` inside `Z` -/
def rk (Z : Finset ℕ) (z : ℕ) : ℕ := (Z.filter (fun y => y < z)).card

/-- the `j`-th dyadic block of level `e` of `Z` (elements of rank in `[j*2^e, (j+1)*2^e)`) -/
def blk (Z : Finset ℕ) (e j : ℕ) : Finset ℕ := Z.filter (fun z => rk Z z / 2 ^ e = j)

/-- dyadic decomposition of a window of `Z` into full blocks, at most two per level -/
def DyadicProp : Prop :=
  (∀ (Z : Finset ℕ) (e j : ℕ), (j + 1) * 2 ^ e ≤ Z.card → (blk Z e j).card = 2 ^ e) ∧
  ∀ (Z : Finset ℕ) (l h : ℕ), ∃ T : Finset (ℕ × ℕ),
    (∀ p ∈ T, (p.2 + 1) * 2 ^ p.1 ≤ Z.card) ∧
    (∀ e : ℕ, (T.filter (fun p => p.1 = e)).card ≤ 2) ∧
    ∀ f : ℕ → ℤ, ∑ k ∈ Z ∩ Finset.Icc l h, f k = ∑ p ∈ T, ∑ k ∈ blk Z p.1 p.2, f k

/-- incidence bound: total mass of `X` in residue classes (mod `q ≤ Q`) holding `≥ m` points -/
def CountProp : Prop :=
  ∀ (n m Q : ℕ) (X : Finset ℕ), X ⊆ Finset.range (n + 1) → 2 ≤ m → 1 ≤ Q →
    ((∑ q ∈ Finset.Icc 1 Q,
        (X.filter (fun k => m ≤ (X.filter (fun j => j % q = k % q)).card)).card : ℕ) : ℝ)
      ≤ (X.card : ℝ) + (Q : ℝ) * (X.card : ℝ) ^ (3 / 2 : ℝ) / (m : ℝ)
        + 4 * Real.sqrt (Q : ℝ) * (X.card : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          / Real.sqrt (m : ℝ)

/-- fibre of `g` through `ω` -/
def entropy_coloring_fib {α β : Type} [DecidableEq β] (Ω : Finset α) (g : α → β) (ω : α) :
    Finset α :=
  Ω.filter (fun ω' => g ω' = g ω)

/-- unnormalised Shannon entropy of `g` under the uniform measure on `Ω` -/
noncomputable def entropy_coloring_ent {α β : Type} [DecidableEq β] (Ω : Finset α) (g : α → β) :
    ℝ :=
  ∑ ω ∈ Ω, Real.log ((Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ))

theorem entropy_coloring_fib_pos {α β : Type} [DecidableEq β] (Ω : Finset α) (g : α → β)
    (ω : α) (hω : ω ∈ Ω) : 0 < ((entropy_coloring_fib Ω g ω).card : ℝ) := by
  have h : ω ∈ entropy_coloring_fib Ω g ω := by
    simp [entropy_coloring_fib, hω]
  exact_mod_cast Finset.card_pos.mpr ⟨ω, h⟩

/-- Gibbs inequality against reference weights `q` -/
theorem entropy_coloring_gibbs {α β : Type} [DecidableEq β] (Ω : Finset α) (g : α → β)
    (q : β → ℝ) (hq : ∀ ω ∈ Ω, 0 < q (g ω)) (hsum : ∑ y ∈ Ω.image g, q y ≤ 1) :
    entropy_coloring_ent Ω g ≤ ∑ ω ∈ Ω, Real.log (1 / q (g ω)) := by
  unfold entropy_coloring_ent
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  have key : ∀ ω ∈ Ω,
      Real.log ((Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ))
        - Real.log (1 / q (g ω))
      ≤ (Ω.card : ℝ) * (q (g ω) / ((Ω.filter (fun a => g a = g ω)).card : ℝ)) - 1 := by
    intro ω hω
    have hfpos := entropy_coloring_fib_pos Ω g ω hω
    have hΩpos : 0 < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨ω, hω⟩
    have hqpos := hq ω hω
    have e : Real.log ((Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ))
          - Real.log (1 / q (g ω))
        = Real.log ((Ω.card : ℝ) * (q (g ω) / ((entropy_coloring_fib Ω g ω).card : ℝ))) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [e]
    exact Real.log_le_sub_one_of_pos (by positivity)
  calc ∑ ω ∈ Ω, (Real.log ((Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ))
          - Real.log (1 / q (g ω)))
      ≤ ∑ ω ∈ Ω, ((Ω.card : ℝ) * (q (g ω) / ((Ω.filter (fun a => g a = g ω)).card : ℝ)) - 1) :=
        Finset.sum_le_sum key
    _ = (Ω.card : ℝ) * ∑ y ∈ Ω.image g, q y - Ω.card := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        rw [Finset.sum_comp (fun y => q y / ((Ω.filter (fun a => g a = y)).card : ℝ)) g]
        apply Finset.sum_congr rfl
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        have hpos := entropy_coloring_fib_pos Ω g a ha
        unfold entropy_coloring_fib at hpos
        rw [nsmul_eq_mul]
        field_simp
    _ ≤ 0 := by
        have h0 : (0 : ℝ) ≤ Ω.card := by positivity
        nlinarith

/-- subadditivity of entropy for a pair -/
theorem entropy_coloring_pair {α β γ : Type} [DecidableEq β] [DecidableEq γ] (Ω : Finset α)
    (g : α → β) (f : α → γ) :
    entropy_coloring_ent Ω (fun ω => (g ω, f ω))
      ≤ entropy_coloring_ent Ω g + entropy_coloring_ent Ω f := by
  rcases Ω.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp [entropy_coloring_ent]
  have hΩpos : 0 < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hone : ∀ {δ : Type} [DecidableEq δ] (k : α → δ),
      ∑ y ∈ Ω.image k, ((Ω.filter (fun a => k a = y)).card : ℝ) / Ω.card = 1 := by
    intro δ _ k
    rw [← Finset.sum_div, div_eq_one_iff_eq hΩpos.ne']
    have := Finset.card_eq_sum_card_image k Ω
    exact_mod_cast this.symm
  have h1 := entropy_coloring_gibbs Ω (fun ω => (g ω, f ω))
    (fun p => ((Ω.filter (fun a => g a = p.1)).card : ℝ) / Ω.card
      * (((Ω.filter (fun a => f a = p.2)).card : ℝ) / Ω.card)) ?_ ?_
  · refine h1.trans (le_of_eq ?_)
    unfold entropy_coloring_ent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω hω
    have hG := entropy_coloring_fib_pos Ω g ω hω
    have hF := entropy_coloring_fib_pos Ω f ω hω
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    unfold entropy_coloring_fib at hG hF ⊢
    field_simp
  · intro ω hω
    have hG := entropy_coloring_fib_pos Ω g ω hω
    have hF := entropy_coloring_fib_pos Ω f ω hω
    unfold entropy_coloring_fib at hG hF
    positivity
  · calc ∑ y ∈ Ω.image (fun ω => (g ω, f ω)),
          ((Ω.filter (fun a => g a = y.1)).card : ℝ) / Ω.card
            * (((Ω.filter (fun a => f a = y.2)).card : ℝ) / Ω.card)
        ≤ ∑ y ∈ Ω.image g ×ˢ Ω.image f,
          ((Ω.filter (fun a => g a = y.1)).card : ℝ) / Ω.card
            * (((Ω.filter (fun a => f a = y.2)).card : ℝ) / Ω.card) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem f ha⟩
          · intro _ _ _; positivity
      _ = (∑ y ∈ Ω.image g, ((Ω.filter (fun a => g a = y)).card : ℝ) / Ω.card)
            * ∑ z ∈ Ω.image f, ((Ω.filter (fun a => f a = z)).card : ℝ) / Ω.card := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ = 1 := by rw [hone g, hone f, one_mul]
      _ ≤ 1 := le_refl _

/-- two-sided geometric series over a finite set of integers -/
theorem entropy_coloring_geo (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (T : Finset ℤ) :
    ∑ j ∈ T, ρ ^ j.natAbs ≤ (1 + ρ) / (1 - ρ) := by
  have hs : HasSum (fun j : ℤ => ρ ^ j.natAbs) ((1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa using hasSum_geometric_of_lt_one h0.le h1
    · have h := (hasSum_geometric_of_lt_one h0.le h1).mul_left ρ
      convert h using 2 with n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
  have h2 := sum_le_hasSum T (fun i _ => by positivity) hs
  have h3 : (1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹ = (1 + ρ) / (1 - ρ) := by
    have : (1 - ρ) ≠ 0 := by linarith
    field_simp
  linarith

/-- entropy bound from a first absolute moment, via geometric reference weights -/
theorem entropy_coloring_geom_bound {α : Type} (Ω : Finset α) (g : α → ℤ) (ρ : ℝ) (h0 : 0 < ρ)
    (h1 : ρ < 1) :
    entropy_coloring_ent Ω g
      ≤ (Ω.card : ℝ) * Real.log ((1 + ρ) / (1 - ρ))
        + Real.log (1 / ρ) * ∑ ω ∈ Ω, |((g ω : ℤ) : ℝ)| := by
  have h1' : 0 < 1 - ρ := by linarith
  have hc : 0 < (1 - ρ) / (1 + ρ) := by positivity
  have h := entropy_coloring_gibbs Ω g (fun j => (1 - ρ) / (1 + ρ) * ρ ^ j.natAbs)
    (fun ω _ => by positivity) ?_
  · refine h.trans (le_of_eq ?_)
    have hconst : (Ω.card : ℝ) * Real.log ((1 + ρ) / (1 - ρ))
        = ∑ _ω ∈ Ω, Real.log ((1 + ρ) / (1 - ρ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    have e : 1 / ((1 - ρ) / (1 + ρ) * ρ ^ (g ω).natAbs)
        = (1 + ρ) / (1 - ρ) * (1 / ρ) ^ (g ω).natAbs := by
      rw [one_div_pow]
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_natAbs,
      Int.cast_abs]
    ring
  · rw [← Finset.mul_sum]
    have h2 := entropy_coloring_geo ρ h0 h1 (Ω.image g)
    calc (1 - ρ) / (1 + ρ) * ∑ j ∈ Ω.image g, ρ ^ j.natAbs
        ≤ (1 - ρ) / (1 + ρ) * ((1 + ρ) / (1 - ρ)) := mul_le_mul_of_nonneg_left h2 hc.le
      _ = 1 := by field_simp

/-- exponential moment of the centred intersection count -/
theorem entropy_coloring_mgf (X S : Finset ℕ) (hS : S ⊆ X) (θ : ℝ) :
    ∑ A ∈ X.powerset, Real.exp (θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))
      ≤ 2 ^ X.card * Real.exp (θ ^ 2 * S.card / 8) := by
  classical
  have hprod := Finset.prod_add
    (fun i : ℕ => Real.exp (θ * (if i ∈ S then (1 : ℝ) else 0) / 2))
    (fun i : ℕ => Real.exp (-(θ * (if i ∈ S then (1 : ℝ) else 0) / 2))) X
  have hterm : ∀ A ∈ X.powerset,
      Real.exp (θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))
      = (∏ i ∈ A, Real.exp (θ * (if i ∈ S then (1 : ℝ) else 0) / 2))
        * ∏ i ∈ X \ A, Real.exp (-(θ * (if i ∈ S then (1 : ℝ) else 0) / 2)) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    have e1 : ∑ i ∈ A, θ * (if i ∈ S then (1 : ℝ) else 0) / 2
        = θ / 2 * ((S ∩ A).card : ℝ) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_comm]
      ring
    have e2 : ∑ i ∈ X \ A, -(θ * (if i ∈ S then (1 : ℝ) else 0) / 2)
        = -(θ / 2 * ((S \ A).card : ℝ)) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_boole,
        Finset.filter_mem_eq_inter]
      have hXS : (X \ A) ∩ S = S \ A := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩
          exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨hS h1, h2⟩, h1⟩
      rw [hXS]
      ring
    have e3 : ((S ∩ A).card : ℝ) + ((S \ A).card : ℝ) = S.card := by
      exact_mod_cast Finset.card_inter_add_card_sdiff S A
    have e4 : ((S \ A).card : ℝ) = S.card - (S ∩ A).card := by linarith
    rw [e1, e2, e4]
    ring
  rw [Finset.sum_congr rfl hterm, ← hprod]
  calc ∏ i ∈ X, (Real.exp (θ * (if i ∈ S then (1 : ℝ) else 0) / 2)
          + Real.exp (-(θ * (if i ∈ S then (1 : ℝ) else 0) / 2)))
      ≤ ∏ i ∈ X, (2 * Real.exp (θ ^ 2 / 8 * (if i ∈ S then (1 : ℝ) else 0))) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have h := Real.cosh_le_exp_half_sq (θ * (if i ∈ S then (1 : ℝ) else 0) / 2)
          rw [Real.cosh_eq] at h
          have e : (θ * (if i ∈ S then (1 : ℝ) else 0) / 2) ^ 2 / 2
              = θ ^ 2 / 8 * (if i ∈ S then (1 : ℝ) else 0) := by
            split_ifs <;> ring
          rw [e] at h
          linarith
    _ = 2 ^ X.card * Real.exp (θ ^ 2 * S.card / 8) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
        ring_nf

/-- exponential moment of the absolute centred intersection count -/
theorem entropy_coloring_mgf_abs (X S : Finset ℕ) (hS : S ⊆ X) (θ : ℝ) :
    ∑ A ∈ X.powerset, Real.exp (θ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|)
      ≤ 2 * (2 ^ X.card * Real.exp (θ ^ 2 * S.card / 8)) := by
  have h1 := entropy_coloring_mgf X S hS θ
  have h2 := entropy_coloring_mgf X S hS (-θ)
  rw [neg_sq] at h2
  calc ∑ A ∈ X.powerset, Real.exp (θ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|)
      ≤ ∑ A ∈ X.powerset, (Real.exp (θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))
          + Real.exp (-θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))) := by
        apply Finset.sum_le_sum
        intro A _
        rcases abs_cases (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
          have := Real.exp_pos (-θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))
          linarith
        · rw [h, mul_neg, ← neg_mul]
          have := Real.exp_pos (θ * (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2))
          linarith
    _ ≤ 2 * (2 ^ X.card * Real.exp (θ ^ 2 * S.card / 8)) := by
        rw [Finset.sum_add_distrib]
        linarith

theorem entropy_coloring_round_le (x : ℝ) : |((round x : ℤ) : ℝ)| ≤ |x| + 1 / 2 := by
  have h := abs_sub_round x
  have h2 : |((round x : ℤ) : ℝ)| ≤ |x| + |x - round x| := by
    have h3 := abs_sub x (x - round x)
    rwa [sub_sub_cancel] at h3
  linarith

theorem entropy_coloring_round_exp (x μ : ℝ) (hμ : 1 ≤ μ) :
    |((round x : ℤ) : ℝ)| ≤ Real.exp (μ * (|x| - 1 / 4)) := by
  have h := entropy_coloring_round_le x
  by_cases hx : |x| < 1 / 2
  · have h0 : round x = 0 := by
      have h1 : |((round x : ℤ) : ℝ)| < 1 := by linarith
      have h' : |round x| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.mp h'
    rw [h0]
    simp only [Int.cast_zero, abs_zero]
    positivity
  · have hx := not_lt.mp hx
    have h1 : |x| + 1 / 2 ≤ Real.exp (|x| - 1 / 2) := by
      have := Real.add_one_le_exp (|x| - 1 / 2)
      linarith
    have h2 : Real.exp (|x| - 1 / 2) ≤ Real.exp (μ * (|x| - 1 / 4)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    linarith

/-- entropy of one rounded centred count: the large regime -/
theorem entropy_coloring_single_large (X S : Finset ℕ) (hS : S ⊆ X) (D s σ lam : ℝ)
    (hD : 0 < D) (hs : s = (S.card : ℝ)) (hσ : 0 < σ) (hσ2 : σ ^ 2 = s) (hlam : lam = D / σ)
    (h2 : 2 ≤ lam) :
    entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D))
      ≤ 2 ^ X.card * (24 * Real.exp (-(lam ^ 2) / 9)) := by
  have hspos : 0 < s := by rw [← hσ2]; positivity
  have hcard : ((X.powerset.card : ℕ) : ℝ) = 2 ^ X.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  have hN : (0 : ℝ) < 2 ^ X.card := by positivity
  have hρ0 : 0 < Real.exp (-(lam ^ 2) / 8) := Real.exp_pos _
  have hρ1 : Real.exp (-(lam ^ 2) / 8) ≤ 2 / 3 := by
    have ha : Real.exp (-(lam ^ 2) / 8) ≤ Real.exp (-(1 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hb : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      have h3 := Real.add_one_le_exp (1 / 2 : ℝ)
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      linarith
    linarith
  have hgeo := entropy_coloring_geom_bound X.powerset
    (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D)) _ hρ0 (by linarith)
  have hsum : ∑ A ∈ X.powerset,
      |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)|
      ≤ 2 * 2 ^ X.card * Real.exp (-(lam ^ 2) / 8) := by
    have hm := entropy_coloring_mgf_abs X S hS (D / s)
    calc ∑ A ∈ X.powerset, |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)|
        ≤ ∑ A ∈ X.powerset, Real.exp (-(lam ^ 2) / 4)
            * Real.exp (D / s * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by
          apply Finset.sum_le_sum
          intro A _
          have h3 := entropy_coloring_round_exp ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D)
            (lam ^ 2) (by nlinarith)
          rw [← Real.exp_add]
          refine h3.trans (le_of_eq ?_)
          congr 1
          rw [abs_div, abs_of_pos hD, hlam, div_pow, hσ2]
          field_simp
          ring
      _ = Real.exp (-(lam ^ 2) / 4)
            * ∑ A ∈ X.powerset, Real.exp (D / s * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (-(lam ^ 2) / 4)
            * (2 * (2 ^ X.card * Real.exp ((D / s) ^ 2 * S.card / 8))) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = 2 * 2 ^ X.card * Real.exp (-(lam ^ 2) / 8) := by
          have e1 : (D / s) ^ 2 * S.card / 8 = lam ^ 2 / 8 := by
            rw [← hs, hlam, ← hσ2]
            field_simp
          have e2 : Real.exp (-(lam ^ 2) / 4) * Real.exp (lam ^ 2 / 8)
              = Real.exp (-(lam ^ 2) / 8) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [e1, ← e2]
          ring
  have hlog1 : Real.log ((1 + Real.exp (-(lam ^ 2) / 8)) / (1 - Real.exp (-(lam ^ 2) / 8)))
      ≤ 6 * Real.exp (-(lam ^ 2) / 8) := by
    have hpos : 0 < 1 - Real.exp (-(lam ^ 2) / 8) := by linarith
    have h3 := Real.log_le_sub_one_of_pos
      (x := (1 + Real.exp (-(lam ^ 2) / 8)) / (1 - Real.exp (-(lam ^ 2) / 8))) (by positivity)
    have h4 : (1 + Real.exp (-(lam ^ 2) / 8)) / (1 - Real.exp (-(lam ^ 2) / 8)) - 1
        ≤ 6 * Real.exp (-(lam ^ 2) / 8) := by
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith
  have hlog2 : Real.log (1 / Real.exp (-(lam ^ 2) / 8)) = lam ^ 2 / 8 := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]
    ring
  rw [hcard, hlog2] at hgeo
  have hfin : (6 + lam ^ 2 / 4) * Real.exp (-(lam ^ 2) / 8) ≤ 24 * Real.exp (-(lam ^ 2) / 9) := by
    have h3 := Real.add_one_le_exp (lam ^ 2 / 72)
    have e : Real.exp (-(lam ^ 2) / 9) = Real.exp (lam ^ 2 / 72) * Real.exp (-(lam ^ 2) / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hρ0.le
    nlinarith [sq_nonneg lam]
  have hl8 : 0 ≤ lam ^ 2 / 8 := by positivity
  calc entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D))
      ≤ 2 ^ X.card * Real.log ((1 + Real.exp (-(lam ^ 2) / 8)) / (1 - Real.exp (-(lam ^ 2) / 8)))
        + lam ^ 2 / 8 * ∑ A ∈ X.powerset,
            |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)| := hgeo
    _ ≤ 2 ^ X.card * (6 * Real.exp (-(lam ^ 2) / 8))
        + lam ^ 2 / 8 * (2 * 2 ^ X.card * Real.exp (-(lam ^ 2) / 8)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hlog1 hN.le)
          (mul_le_mul_of_nonneg_left hsum hl8))
    _ = 2 ^ X.card * ((6 + lam ^ 2 / 4) * Real.exp (-(lam ^ 2) / 8)) := by ring
    _ ≤ 2 ^ X.card * (24 * Real.exp (-(lam ^ 2) / 9)) := mul_le_mul_of_nonneg_left hfin hN.le

theorem entropy_coloring_exp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  rw [Real.exp_neg]
  have h3 := Real.add_one_le_exp (1 / 2 : ℝ)
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  linarith

/-- entropy of one rounded centred count: the small regime -/
theorem entropy_coloring_single_small (X S : Finset ℕ) (hS : S ⊆ X) (D s σ lam : ℝ)
    (hD : 0 < D) (hs : s = (S.card : ℝ)) (hσ : 0 < σ) (hσ2 : σ ^ 2 = s) (hlam : lam = D / σ)
    (h2 : lam < 2) :
    entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D))
      ≤ 2 ^ X.card * (24 * Real.log (2 + 1 / lam)) := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hcard : ((X.powerset.card : ℕ) : ℝ) = 2 ^ X.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  have hN : (0 : ℝ) < 2 ^ X.card := by positivity
  have hρ0 : 0 < Real.exp (-lam) := Real.exp_pos _
  have hρ1 : Real.exp (-lam) ≤ 1 / (1 + lam) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp lam])
  have hρlt : Real.exp (-lam) < 1 := by
    calc Real.exp (-lam) ≤ 1 / (1 + lam) := hρ1
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgeo := entropy_coloring_geom_bound X.powerset
    (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D)) _ hρ0 hρlt
  have hsumY : ∑ A ∈ X.powerset, |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|
      ≤ σ * 2 ^ X.card * (2 / 3) := by
    have hm := entropy_coloring_mgf_abs X S hS (2 / σ)
    have e1 : (2 / σ) ^ 2 * S.card / 8 = 1 / 2 := by
      rw [← hs, ← hσ2]
      field_simp
      ring
    rw [e1] at hm
    calc ∑ A ∈ X.powerset, |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|
        ≤ ∑ A ∈ X.powerset, σ / 2 * Real.exp (-1)
            * Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by
          apply Finset.sum_le_sum
          intro A _
          have h3 := Real.add_one_le_exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2| - 1)
          have h4 : Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2| - 1)
              = Real.exp (-1) * Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [h4] at h3
          calc |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|
              = σ / 2 * (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by field_simp
            _ ≤ σ / 2 * (Real.exp (-1)
                  * Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = σ / 2 * Real.exp (-1)
                  * Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by ring
      _ = σ / 2 * Real.exp (-1)
            * ∑ A ∈ X.powerset, Real.exp (2 / σ * |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) := by
          rw [Finset.mul_sum]
      _ ≤ σ / 2 * Real.exp (-1) * (2 * (2 ^ X.card * Real.exp (1 / 2))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = σ * 2 ^ X.card * Real.exp (-(1 / 2)) := by
          have e2 : Real.exp (-1) * Real.exp (1 / 2) = Real.exp (-(1 / 2 : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            norm_num
          rw [← e2]
          ring
      _ ≤ σ * 2 ^ X.card * (2 / 3) :=
          mul_le_mul_of_nonneg_left entropy_coloring_exp_half (by positivity)
  have hsum : ∑ A ∈ X.powerset,
      |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)|
      ≤ 2 ^ X.card * (2 / (3 * lam) + 1 / 2) := by
    calc ∑ A ∈ X.powerset, |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)|
        ≤ ∑ A ∈ X.powerset, (|((S ∩ A).card : ℝ) - (S.card : ℝ) / 2| / D + 1 / 2) := by
          apply Finset.sum_le_sum
          intro A _
          have h3 := entropy_coloring_round_le ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D)
          rwa [abs_div, abs_of_pos hD] at h3
      _ = (∑ A ∈ X.powerset, |((S ∩ A).card : ℝ) - (S.card : ℝ) / 2|) / D
            + 2 ^ X.card * (1 / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ (σ * 2 ^ X.card * (2 / 3)) / D + 2 ^ X.card * (1 / 2) := by
          have := div_le_div_of_nonneg_right hsumY hD.le
          linarith
      _ = 2 ^ X.card * (2 / (3 * lam) + 1 / 2) := by
          rw [hlam]
          field_simp
  have hlog2 : Real.log (1 / Real.exp (-lam)) = lam := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]
    ring
  have hL : Real.log 2 ≤ Real.log (2 + 1 / lam) := by
    apply Real.log_le_log (by norm_num)
    have : 0 < 1 / lam := by positivity
    linarith
  have hlog1 : Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam)))
      ≤ Real.log 2 + Real.log (2 + 1 / lam) := by
    have hpos : 0 < 1 - Real.exp (-lam) := by linarith
    have h1m : lam / (1 + lam) ≤ 1 - Real.exp (-lam) := by
      have e : 1 / (1 + lam) = 1 - lam / (1 + lam) := by
        field_simp
        ring
      linarith
    have h5 : 2 ≤ 2 * (2 + 1 / lam) * (lam / (1 + lam)) := by
      have e : 2 * (2 + 1 / lam) * (lam / (1 + lam)) = 2 + 2 * lam / (1 + lam) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ 2 * lam / (1 + lam) := by positivity
      linarith
    have h6 : (1 + Real.exp (-lam)) / (1 - Real.exp (-lam)) ≤ 2 * (2 + 1 / lam) := by
      rw [div_le_iff₀ hpos]
      have h7 : 2 * (2 + 1 / lam) * (lam / (1 + lam))
          ≤ 2 * (2 + 1 / lam) * (1 - Real.exp (-lam)) :=
        mul_le_mul_of_nonneg_left h1m (by positivity)
      linarith
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) h6
  rw [hcard, hlog2] at hgeo
  have hl2 := Real.log_two_gt_d9
  have hlamsum : lam * (2 ^ X.card * (2 / (3 * lam) + 1 / 2))
      = 2 ^ X.card * (2 / 3 + lam / 2) := by
    field_simp
  calc entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D))
      ≤ 2 ^ X.card * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam)))
        + lam * ∑ A ∈ X.powerset,
            |((round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D) : ℤ) : ℝ)| := hgeo
    _ ≤ 2 ^ X.card * (Real.log 2 + Real.log (2 + 1 / lam))
        + lam * (2 ^ X.card * (2 / (3 * lam) + 1 / 2)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hlog1 hN.le)
          (mul_le_mul_of_nonneg_left hsum hlam0.le))
    _ = 2 ^ X.card * (Real.log 2 + Real.log (2 + 1 / lam) + 2 / 3 + lam / 2) := by
        rw [hlamsum]
        ring
    _ ≤ 2 ^ X.card * (24 * Real.log (2 + 1 / lam)) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        linarith

/-- entropy of one rounded centred count is at most the cost function -/
theorem entropy_coloring_single (X S : Finset ℕ) (hS : S ⊆ X) (hne : S.Nonempty) (D : ℝ)
    (hD : 0 < D) :
    entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D))
      ≤ 2 ^ X.card * gcost 24 (D / Real.sqrt (S.card : ℝ)) := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hσ : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hs
  have hσ2 : Real.sqrt (S.card : ℝ) ^ 2 = (S.card : ℝ) := Real.sq_sqrt hs.le
  unfold gcost
  split_ifs with h2
  · exact entropy_coloring_single_large X S hS D _ _ _ hD rfl hσ hσ2 rfl h2
  · exact entropy_coloring_single_small X S hS D _ _ _ hD rfl hσ hσ2 rfl (not_le.mp h2)

/-- subadditivity over a finite family: a joint map whose entropy is at most the sum -/
theorem entropy_coloring_joint {α : Type} (Ω : Finset α) (b : Finset ℕ → α → ℤ)
    (F : Finset (Finset ℕ)) :
    ∃ (β : Type) (inst : DecidableEq β) (J : α → β),
      (∀ ω ω', J ω' = J ω → ∀ S ∈ F, b S ω' = b S ω) ∧
      @entropy_coloring_ent α β inst Ω J ≤ ∑ S ∈ F, entropy_coloring_ent Ω (b S) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => (),
      fun _ _ _ S hS => absurd hS (Finset.notMem_empty S), ?_⟩
    simp only [Finset.sum_empty]
    unfold entropy_coloring_ent
    apply Finset.sum_nonpos
    intro ω hω
    have hfib : entropy_coloring_fib Ω (fun _ : α => ()) ω = Ω := by
      simp [entropy_coloring_fib]
    rw [hfib]
    have hpos : (0 : ℝ) < Ω.card := by exact_mod_cast Finset.card_pos.mpr ⟨ω, hω⟩
    rw [div_self hpos.ne', Real.log_one]
  | insert S0 F hS0 ih =>
    obtain ⟨β, inst, J, hJ, hent⟩ := ih
    refine ⟨β × ℤ, inferInstance, fun ω => (J ω, b S0 ω), ?_, ?_⟩
    · intro ω ω' h S hS
      have h1 := Prod.ext_iff.mp h
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact h1.2
      · exact hJ ω ω' h1.1 S hS'
    · rw [Finset.sum_insert hS0]
      have h3 := entropy_coloring_pair Ω J (b S0)
      linarith

/-- the largest atom is at least as heavy as the entropy predicts -/
theorem entropy_coloring_atom {α β : Type} [DecidableEq β] (Ω : Finset α) (hne : Ω.Nonempty)
    (g : α → β) (c : ℝ) (h : entropy_coloring_ent Ω g ≤ (Ω.card : ℝ) * c) :
    ∃ ω ∈ Ω, (Ω.card : ℝ) * Real.exp (-c) ≤ ((entropy_coloring_fib Ω g ω).card : ℝ) := by
  have h1 : ∑ ω ∈ Ω, Real.log ((Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ))
      ≤ ∑ _ω ∈ Ω, c := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact h
  obtain ⟨ω, hω, hle⟩ := Finset.exists_le_of_sum_le hne h1
  refine ⟨ω, hω, ?_⟩
  have hfpos := entropy_coloring_fib_pos Ω g ω hω
  have hΩpos : 0 < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have h2 : (Ω.card : ℝ) / ((entropy_coloring_fib Ω g ω).card : ℝ) ≤ Real.exp c := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact hle
  rw [div_le_iff₀ hfpos] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos c)]
  linarith

/-- few subsets of `X` have fewer than a tenth of the points -/
theorem entropy_coloring_ball (X : Finset ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (((X.powerset.filter (fun T => 10 * T.card < X.card)).card : ℕ) : ℝ)
      ≤ ((1 + x ^ 10) / x) ^ X.card := by
  have h1 : ∀ T ∈ X.powerset.filter (fun T => 10 * T.card < X.card),
      (1 : ℝ) ≤ (x ^ 10) ^ T.card / x ^ X.card := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [le_div_iff₀ (by positivity), one_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hx0.le hx1 hT.2.le
  calc (((X.powerset.filter (fun T => 10 * T.card < X.card)).card : ℕ) : ℝ)
      = ∑ T ∈ X.powerset.filter (fun T => 10 * T.card < X.card), (1 : ℝ) := by simp
    _ ≤ ∑ T ∈ X.powerset.filter (fun T => 10 * T.card < X.card),
          (x ^ 10) ^ T.card / x ^ X.card := Finset.sum_le_sum h1
    _ ≤ ∑ T ∈ X.powerset, (x ^ 10) ^ T.card / x ^ X.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (1 + x ^ 10) ^ X.card / x ^ X.card := by
        rw [← Finset.sum_div]
        congr 1
        have h2 := Finset.sum_pow_mul_eq_add_pow (x ^ 10) (1 : ℝ) X
        simp only [one_pow, mul_one] at h2
        rw [h2, add_comm]
    _ = ((1 + x ^ 10) / x) ^ X.card := by rw [div_pow]

/-- Hamming pigeonhole: a large family holds two sets differing in a tenth of the points -/
theorem entropy_coloring_hamming (X : Finset ℕ) (𝒜 : Finset (Finset ℕ)) (h𝒜 : 𝒜 ⊆ X.powerset)
    (A : Finset ℕ) (hA : A ∈ 𝒜) (hbig : ((3 : ℝ) / 2) ^ X.card < (𝒜.card : ℝ)) :
    ∃ B ∈ 𝒜, X.card ≤ 10 * (symmDiff A B).card := by
  by_contra hcon
  have hcon' : ∀ B ∈ 𝒜, 10 * (symmDiff A B).card < X.card := by
    intro B hB
    by_contra h
    exact hcon ⟨B, hB, not_lt.mp h⟩
  have himg : 𝒜.image (fun B => symmDiff A B)
      ⊆ X.powerset.filter (fun T => 10 * T.card < X.card) := by
    intro T hT
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hcon' B hB⟩
    have hAX := Finset.mem_powerset.mp (h𝒜 hA)
    have hBX := Finset.mem_powerset.mp (h𝒜 hB)
    intro k hk
    rw [Finset.mem_symmDiff] at hk
    rcases hk with h | h
    · exact hAX h.1
    · exact hBX h.1
  have hcard : 𝒜.card ≤ (X.powerset.filter (fun T => 10 * T.card < X.card)).card := by
    rw [← Finset.card_image_of_injective 𝒜 (symmDiff_right_injective A)]
    exact Finset.card_le_card himg
  have hball := entropy_coloring_ball X (4 / 5) (by norm_num) (by norm_num)
  have hbase : ((1 + ((4 : ℝ) / 5) ^ 10) / (4 / 5)) ^ X.card ≤ ((3 : ℝ) / 2) ^ X.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcardR : (𝒜.card : ℝ)
      ≤ (((X.powerset.filter (fun T => 10 * T.card < X.card)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- REMAINING 1: the entropy-method colouring lemma. -/
theorem entropy_coloring : ∃ K : ℝ, 0 < K ∧ EntropyProp K := by
  refine ⟨24, by norm_num, ?_⟩
  intro X F D hF hcost
  classical
  by_cases hX0 : X.card = 0
  · refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun k hk => absurd rfl hk, ?_, ?_⟩
    · rw [hX0]
      exact Nat.zero_le _
    · intro S hS
      simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
      exact (hF S hS).2.2.le
  obtain ⟨β, inst, J, hJ, hent⟩ := entropy_coloring_joint X.powerset
    (fun S A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S)) F
  have hcard : ((X.powerset.card : ℕ) : ℝ) = 2 ^ X.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  have hsum : ∑ S ∈ F, entropy_coloring_ent X.powerset
        (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S))
      ≤ (X.powerset.card : ℝ) * ((X.card : ℝ) / 5) := by
    rw [hcard]
    calc ∑ S ∈ F, entropy_coloring_ent X.powerset
          (fun A => round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S))
        ≤ ∑ S ∈ F, 2 ^ X.card * gcost 24 (D S / Real.sqrt (S.card : ℝ)) :=
          Finset.sum_le_sum (fun S hS =>
            entropy_coloring_single X S (hF S hS).1 (hF S hS).2.1 (D S) (hF S hS).2.2)
      _ = 2 ^ X.card * ∑ S ∈ F, gcost 24 (D S / Real.sqrt (S.card : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 ^ X.card * ((X.card : ℝ) / 5) := mul_le_mul_of_nonneg_left hcost (by positivity)
  obtain ⟨A, hA, hfib⟩ := entropy_coloring_atom X.powerset
    ⟨∅, Finset.empty_mem_powerset X⟩ J _ (hent.trans hsum)
  have hbig : ((3 : ℝ) / 2) ^ X.card
      < ((entropy_coloring_fib X.powerset J A).card : ℝ) := by
    refine lt_of_lt_of_le ?_ hfib
    rw [hcard]
    have h1 : Real.exp (-((X.card : ℝ) / 5)) = (Real.exp (-(1 / 5 : ℝ))) ^ X.card := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h1, ← mul_pow]
    apply pow_lt_pow_left₀ _ (by norm_num) hX0
    have h2 := Real.add_one_le_exp (-(1 / 5 : ℝ))
    linarith
  have hAfib : A ∈ entropy_coloring_fib X.powerset J A := by
    simp [entropy_coloring_fib, Finset.mem_powerset.mp hA]
  obtain ⟨B, hB, hAB⟩ := entropy_coloring_hamming X _ (Finset.filter_subset _ _) A hAfib hbig
  have hB' := Finset.mem_filter.mp hB
  have hAX := Finset.mem_powerset.mp hA
  have hBX := Finset.mem_powerset.mp hB'.1
  refine ⟨fun k => (if k ∈ A then (1 : ℤ) else 0) - (if k ∈ B then (1 : ℤ) else 0), ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h1 : k ∈ A <;> by_cases h2 : k ∈ B <;> simp [h1, h2]
  · intro k hk
    by_cases h1 : k ∈ A
    · exact hAX h1
    · by_cases h2 : k ∈ B
      · exact hBX h2
      · exact absurd (by simp [h1, h2]) hk
  · have hsub : symmDiff A B ⊆ X.filter
        (fun k => (if k ∈ A then (1 : ℤ) else 0) - (if k ∈ B then (1 : ℤ) else 0) ≠ 0) := by
      intro k hk
      rw [Finset.mem_symmDiff] at hk
      rw [Finset.mem_filter]
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hAX h1, by simp [h1, h2]⟩
      · exact ⟨hBX h1, by simp [h1, h2]⟩
    exact hAB.trans (Nat.mul_le_mul_left 10 (Finset.card_le_card hsub))
  · intro S hS
    have hr : round ((((S ∩ B).card : ℝ) - (S.card : ℝ) / 2) / D S)
        = round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S) := hJ A B hB'.2 S hS
    have hD := (hF S hS).2.2
    have h1 := abs_sub_round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S)
    have h2 := abs_sub_round ((((S ∩ B).card : ℝ) - (S.card : ℝ) / 2) / D S)
    rw [hr] at h2
    have h3 : |(((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S
        - (((S ∩ B).card : ℝ) - (S.card : ℝ) / 2) / D S| ≤ 1 := by
      have h4 := abs_sub_le ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S)
        (round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S) : ℝ)
        ((((S ∩ B).card : ℝ) - (S.card : ℝ) / 2) / D S)
      rw [abs_sub_comm (round ((((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S) : ℝ)] at h4
      linarith
    have h5 : (((S ∩ A).card : ℝ) - (S.card : ℝ) / 2) / D S
        - (((S ∩ B).card : ℝ) - (S.card : ℝ) / 2) / D S
        = (((S ∩ A).card : ℝ) - ((S ∩ B).card : ℝ)) / D S := by ring
    rw [h5, abs_div, abs_of_pos hD, div_le_one hD] at h3
    have hsumψ : ((∑ k ∈ S, ((if k ∈ A then (1 : ℤ) else 0) - (if k ∈ B then (1 : ℤ) else 0)) : ℤ) : ℝ)
        = ((S ∩ A).card : ℝ) - ((S ∩ B).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter]
      push_cast
      ring
    rw [hsumψ]
    exact h3

section sieve_occupancy_section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sieve_occupancy_moebius_dvd (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [ite_eq_right hdl.symm, smul_zero]
    · intro h; rw [mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [ite_eq_right hl, sum_eq_zero]; intro d hd
    rw [ite_eq_right, smul_zero]
    by_contra h; rw [← h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem sieve_occupancy_moebius (P l m : ℕ) (hP : Squarefree P) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0)
      = if l = m then (μ l : ℝ) else 0 := by
  have h1 := sieve_occupancy_moebius_dvd l m (hP.squarefree_of_dvd hm)
  have h2 : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0)
      = if l = m then (μ l : ℤ) else 0 := by
    rw [← h1, ← Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h1 : l ∣ d <;> by_cases h2 : d ∣ m <;> simp [h1, h2]
  exact_mod_cast h2

theorem sieve_occupancy_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
    (∑ d ∈ n.divisors, ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
     if d = Nat.lcm d1 d2 then f d1 d2 d else 0) := by
  congr! 1 with d hd
  rw [mem_divisors] at hd
  suffices ∀ d1 d2, (d1 ∣ d ∧ d2 ∣ d ∧ d = d1.lcm d2) = (d = d1.lcm d2) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ite_sum_zero, ← ite_and, this]
  simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]

theorem sieve_occupancy_lamsq_sum (w : ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared w d = (∑ d ∈ n.divisors, w d) ^ 2 := by
  dsimp only [BoundingSieve.lambdaSquared]
  rw [sieve_occupancy_larger_sum (fun d1 d2 _ => w d1 * w d2) n, sum_comm]
  symm
  simp_rw [sq, mul_sum, sum_mul]
  congr! 1 with d1 hd1
  rw [sum_comm]
  congr! 1 with d2 hd2
  rw [sum_ite_eq_of_mem', mul_comm]
  rw [mem_divisors, Nat.lcm_dvd_iff]
  exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩

theorem sieve_occupancy_selberg (s : BoundingSieve) (D : ℕ)
    (hrem : ∀ e ∈ divisors s.prodPrimes, |s.rem e| ≤ 1)
    (hnu : ∀ e ∈ divisors s.prodPrimes, (s.nu e)⁻¹ ≤ (e : ℝ)) (hD : 1 ≤ D) :
    s.siftedSum ≤ s.totalMass *
      (∑ l ∈ divisors s.prodPrimes, if l ≤ D then s.selbergTerms l else 0)⁻¹ + (D : ℝ) ^ 4 := by
  classical
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  set S : ℝ := ∑ l ∈ divisors s.prodPrimes, if l ≤ D then s.selbergTerms l else 0 with hSdef
  have hgpos : ∀ l ∈ divisors s.prodPrimes, 0 < s.selbergTerms l :=
    fun l hl => BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hl)
  have hSpos : 0 < S := by
    rw [hSdef, ← sum_filter]
    apply sum_pos
    · intro l hl; exact hgpos l (mem_filter.mp hl).1
    · exact ⟨1, mem_filter.mpr ⟨one_mem_divisors.mpr hP0, hD⟩⟩
  set T : ℕ → ℝ := fun d =>
    ∑ m ∈ divisors s.prodPrimes, if d ∣ m ∧ m ≤ D then s.selbergTerms m else 0 with hTdef
  set w : ℕ → ℝ := fun d => (s.nu d)⁻¹ * (μ d : ℝ) * S⁻¹ * T d with hwdef
  have hT1 : T 1 = S := by simp [hTdef, hSdef]
  have hw1 : w 1 = 1 := by
    simp only [hwdef, hT1, s.nu_mult.map_one]
    simp
    exact inv_mul_cancel₀ hSpos.ne'
  have hTnonneg : ∀ d, 0 ≤ T d := by
    intro d
    refine sum_nonneg fun m hm => ?_
    split_ifs
    · exact (hgpos m hm).le
    · exact le_rfl
  have hTle : ∀ d, T d ≤ S := by
    intro d
    refine sum_le_sum fun m hm => ?_
    by_cases h1 : d ∣ m <;> by_cases h2 : m ≤ D <;> simp [h1, h2, (hgpos m hm).le]
  have hTzero : ∀ d, D < d → T d = 0 := by
    intro d hd
    refine sum_eq_zero fun m hm => ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hm) h1
    omega
  have key := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  have hinner : ∀ l ∈ divisors s.prodPrimes,
      (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0)
        = if l ≤ D then (μ l : ℝ) * s.selbergTerms l * S⁻¹ else 0 := by
    intro l hl
    calc (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0)
        = ∑ d ∈ divisors s.prodPrimes, ∑ m ∈ divisors s.prodPrimes,
            (if m ≤ D then (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0)
              * (s.selbergTerms m * S⁻¹) else 0) := by
          refine sum_congr rfl fun d hd => ?_
          have hnu0 : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (dvd_of_mem_divisors hd)
          by_cases hld : l ∣ d
          · rw [ite_eq_left hld]
            simp only [hwdef, hTdef]
            rw [show s.nu d * ((s.nu d)⁻¹ * (μ d : ℝ) * S⁻¹ *
                ∑ m ∈ divisors s.prodPrimes, if d ∣ m ∧ m ≤ D then s.selbergTerms m else 0)
                = ((μ d : ℝ) * S⁻¹) *
                ∑ m ∈ divisors s.prodPrimes, if d ∣ m ∧ m ≤ D then s.selbergTerms m else 0 from by
              field_simp]
            rw [mul_sum]
            refine sum_congr rfl fun m hm => ?_
            by_cases h1 : d ∣ m <;> by_cases h2 : m ≤ D <;> simp [h1, h2, hld]
            ring
          · rw [ite_eq_right hld]; symm; apply sum_eq_zero; intro m hm; simp [hld]
      _ = ∑ m ∈ divisors s.prodPrimes,
            (if m ≤ D then (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0)
              * (s.selbergTerms m * S⁻¹) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun m hm => ?_
          by_cases h2 : m ≤ D
          · simp only [ite_eq_left h2]; rw [sum_mul]
          · simp [h2]
      _ = ∑ m ∈ divisors s.prodPrimes,
            (if m ≤ D then (if l = m then (μ l : ℝ) else 0)
              * (s.selbergTerms m * S⁻¹) else 0) := by
          refine sum_congr rfl fun m hm => ?_
          rw [sieve_occupancy_moebius s.prodPrimes l m s.prodPrimes_squarefree
            (dvd_of_mem_divisors hm)]
      _ = if l ≤ D then (μ l : ℝ) * s.selbergTerms l * S⁻¹ else 0 := by
          rw [sum_eq_single l]
          · by_cases h : l ≤ D
            · simp [h]; ring
            · simp [h]
          · intro m _ hml
            simp [Ne.symm hml]
          · intro h; exact absurd hl h
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = S⁻¹ := by
    rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    calc (∑ l ∈ divisors s.prodPrimes, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2)
        = ∑ l ∈ divisors s.prodPrimes, (if l ≤ D then s.selbergTerms l else 0) * S⁻¹ ^ 2 := by
          refine sum_congr rfl fun l hl => ?_
          rw [hinner l hl]
          have hg := (hgpos l hl).ne'
          have hmu : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
            have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree
              (BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl)
            exact_mod_cast this
          by_cases h : l ≤ D
          · simp only [ite_eq_left h]
            rw [mul_pow, mul_pow, hmu]
            field_simp
          · simp [h]
      _ = S * S⁻¹ ^ 2 := by rw [← sum_mul]
      _ = S⁻¹ := by field_simp
  have hwabs : ∀ d ∈ divisors s.prodPrimes, |w d| ≤ if d ≤ D then (d : ℝ) else 0 := by
    intro d hd
    by_cases h : d ≤ D
    · rw [ite_eq_left h]
      have hnupos : 0 < s.nu d := BoundingSieve.nu_pos_of_dvd_prodPrimes (dvd_of_mem_divisors hd)
      have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have h1 : S⁻¹ * T d ≤ 1 := by
        rw [inv_mul_le_iff₀ hSpos]; simpa using hTle d
      have h1' : 0 ≤ S⁻¹ * T d := mul_nonneg (inv_pos.mpr hSpos).le (hTnonneg d)
      simp only [hwdef]
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hnupos, abs_of_pos (inv_pos.mpr hSpos),
        abs_of_nonneg (hTnonneg d)]
      calc (s.nu d)⁻¹ * |((μ d : ℤ) : ℝ)| * S⁻¹ * T d
          = ((s.nu d)⁻¹ * |((μ d : ℤ) : ℝ)|) * (S⁻¹ * T d) := by ring
        _ ≤ ((d : ℝ) * 1) * 1 := by
          have h0 : 0 ≤ (s.nu d)⁻¹ := (inv_pos.mpr hnupos).le
          have := hnu d hd
          gcongr
        _ = d := by ring
    · rw [ite_eq_right h]
      simp [hwdef, hTzero d (not_le.mp h)]
  have hsumw : ∑ d ∈ divisors s.prodPrimes, |w d| ≤ (D : ℝ) ^ 2 := by
    calc ∑ d ∈ divisors s.prodPrimes, |w d|
        ≤ ∑ d ∈ divisors s.prodPrimes, (if d ≤ D then (d : ℝ) else 0) := sum_le_sum hwabs
      _ = ∑ d ∈ (divisors s.prodPrimes).filter (fun d => d ≤ D), (d : ℝ) := by rw [sum_filter]
      _ ≤ ∑ d ∈ (divisors s.prodPrimes).filter (fun d => d ≤ D), (D : ℝ) :=
          sum_le_sum (fun d hd => by exact_mod_cast (mem_filter.mp hd).2)
      _ = (((divisors s.prodPrimes).filter (fun d => d ≤ D)).card : ℝ) * D := by simp
      _ ≤ (D : ℝ) * D := by
          have hc : ((divisors s.prodPrimes).filter (fun d => d ≤ D)).card ≤ D := by
            calc ((divisors s.prodPrimes).filter (fun d => d ≤ D)).card
                ≤ (Finset.Icc 1 D).card := by
                  apply card_le_card
                  intro d hd
                  rw [mem_filter] at hd
                  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
              _ = D := by simp
          have : (((divisors s.prodPrimes).filter (fun d => d ≤ D)).card : ℝ) ≤ D := by
            exact_mod_cast hc
          gcongr
      _ = (D : ℝ) ^ 2 := by ring
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (D : ℝ) ^ 4 := by
    unfold BoundingSieve.errSum
    calc ∑ d ∈ divisors s.prodPrimes, |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ divisors s.prodPrimes, BoundingSieve.lambdaSquared (fun d => |w d|) d := by
          refine sum_le_sum fun d hd => ?_
          calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
              ≤ |BoundingSieve.lambdaSquared w d| * 1 := by
                gcongr
                exact hrem d hd
            _ = |BoundingSieve.lambdaSquared w d| := mul_one _
            _ ≤ BoundingSieve.lambdaSquared (fun d => |w d|) d := by
              unfold BoundingSieve.lambdaSquared
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d1 _ =>
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d2 _ => ?_))
              split_ifs <;> simp [abs_mul]
      _ = (∑ d ∈ divisors s.prodPrimes, |w d|) ^ 2 := sieve_occupancy_lamsq_sum _ _
      _ ≤ ((D : ℝ) ^ 2) ^ 2 := by
          have h0 : 0 ≤ ∑ d ∈ divisors s.prodPrimes, |w d| := sum_nonneg fun _ _ => abs_nonneg _
          gcongr
      _ = (D : ℝ) ^ 4 := by ring
  calc s.siftedSum
      ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared w)
        + s.errSum (BoundingSieve.lambdaSquared w) := key
    _ ≤ s.totalMass * S⁻¹ + (D : ℝ) ^ 4 := by rw [hmain]; linarith

/-- squarefree harmonic sum avoiding a set of primes -/
noncomputable def sieve_occupancy_F (Q : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ l ∈ (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ p ∈ Q, ¬ p ∣ l), (1 / (l : ℝ))

theorem sieve_occupancy_F_nonneg (Q : Finset ℕ) (D : ℕ) : 0 ≤ sieve_occupancy_F Q D := by
  unfold sieve_occupancy_F
  exact sum_nonneg fun l _ => by positivity

theorem sieve_occupancy_F_empty (D : ℕ) :
    Real.log ((D : ℝ) + 1) ≤ 2 * sieve_occupancy_F ∅ D := by
  classical
  have hex : ∀ m : ℕ, ∃ ab : ℕ × ℕ,
      (0 < m → 0 < ab.1 ∧ 0 < ab.2 ∧ ab.2 ^ 2 * ab.1 = m ∧ Squarefree ab.1) := by
    intro m
    by_cases hm : 0 < m
    · obtain ⟨a, b, h⟩ := Nat.sq_mul_squarefree_of_pos hm
      exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(1, 1), fun h => absurd h hm⟩
  choose dec hdec using hex
  set A := (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ l)
    with hA
  set B := Finset.Icc 1 D with hB
  have h1 : ∑ m ∈ Finset.Icc 1 D, (1 / (m : ℝ))
      = ∑ m ∈ Finset.Icc 1 D, (1 / ((dec m).1 : ℝ)) * (1 / ((dec m).2 : ℝ) ^ 2) := by
    refine sum_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    obtain ⟨ha, hb, hab, _⟩ := hdec m hm1
    have hcast : (m : ℝ) = ((dec m).2 : ℝ) ^ 2 * ((dec m).1 : ℝ) := by exact_mod_cast hab.symm
    have ha' : ((dec m).1 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : ((dec m).2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [hcast]
    field_simp
  have h2 : ∑ m ∈ Finset.Icc 1 D, (1 / ((dec m).1 : ℝ)) * (1 / ((dec m).2 : ℝ) ^ 2)
      = ∑ q ∈ (Finset.Icc 1 D).image dec, (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2) := by
    rw [Finset.sum_image]
    intro m hm m' hm' heq
    have e1 := (hdec m (Finset.mem_Icc.mp hm).1).2.2.1
    have e2 := (hdec m' (Finset.mem_Icc.mp hm').1).2.2.1
    rw [← e1, ← e2, heq]
  have h3 : (Finset.Icc 1 D).image dec ⊆ A ×ˢ B := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hm
    obtain ⟨ha, hb, hab, hsq⟩ := hdec m hm1
    rw [Finset.mem_product]
    have hale : (dec m).1 ≤ m := by
      calc (dec m).1 ≤ (dec m).2 ^ 2 * (dec m).1 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = m := hab
    have hble : (dec m).2 ≤ m := by
      calc (dec m).2 ≤ (dec m).2 ^ 2 := Nat.le_self_pow two_ne_zero _
        _ ≤ (dec m).2 ^ 2 * (dec m).1 := Nat.le_mul_of_pos_right _ ha
        _ = m := hab
    exact ⟨mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩, hsq, by simp⟩,
      Finset.mem_Icc.mpr ⟨hb, by omega⟩⟩
  have h4 : ∑ q ∈ A ×ˢ B, (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2)
      = (∑ l ∈ A, 1 / (l : ℝ)) * (∑ k ∈ B, 1 / (k : ℝ) ^ 2) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have h5 : ∑ k ∈ B, 1 / (k : ℝ) ^ 2 ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (D + 1)
    have hIoo : Finset.Ioo 0 (D + 1) = Finset.Icc 1 D := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hIoo] at h
    simpa [one_div] using h
  have h6 : Real.log ((D : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 D, 1 / (m : ℝ) := by
    have h := log_add_one_le_harmonic D
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have hAnn : 0 ≤ ∑ l ∈ A, 1 / (l : ℝ) := sum_nonneg fun l _ => by positivity
  calc Real.log ((D : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 D, 1 / (m : ℝ) := h6
    _ = ∑ q ∈ (Finset.Icc 1 D).image dec, (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2) := by rw [h1, h2]
    _ ≤ ∑ q ∈ A ×ˢ B, (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg h3 (fun q _ _ => by positivity)
    _ = (∑ l ∈ A, 1 / (l : ℝ)) * (∑ k ∈ B, 1 / (k : ℝ) ^ 2) := h4
    _ ≤ (∑ l ∈ A, 1 / (l : ℝ)) * 2 := mul_le_mul_of_nonneg_left h5 hAnn
    _ = 2 * sieve_occupancy_F ∅ D := by rw [sieve_occupancy_F, mul_comm]

theorem sieve_occupancy_F_step (Q : Finset ℕ) (D p : ℕ) (hp : p.Prime) :
    sieve_occupancy_F Q D ≤ (1 + 1 / (p : ℝ)) * sieve_occupancy_F (insert p Q) D := by
  classical
  set A := (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ q ∈ Q, ¬ q ∣ l) with hA
  set B := (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ q ∈ insert p Q, ¬ q ∣ l) with hB
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsplit : ∑ l ∈ A, (1 / (l : ℝ))
      = ∑ l ∈ A.filter (fun l => p ∣ l), (1 / (l : ℝ))
        + ∑ l ∈ A.filter (fun l => ¬ p ∣ l), (1 / (l : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun l => p ∣ l) _).symm
  have hsecond : ∑ l ∈ A.filter (fun l => ¬ p ∣ l), (1 / (l : ℝ)) ≤ ∑ l ∈ B, (1 / (l : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro l hl
      rw [mem_filter, hA, mem_filter] at hl
      rw [hB, mem_filter]
      refine ⟨hl.1.1, hl.1.2.1, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hl.2
      · exact hl.1.2.2 q hq
    · intro l _ _; positivity
  have hfirst : ∑ l ∈ A.filter (fun l => p ∣ l), (1 / (l : ℝ))
      ≤ (1 / (p : ℝ)) * ∑ l ∈ B, (1 / (l : ℝ)) := by
    have hinj : Set.InjOn (fun l : ℕ => l / p) (A.filter (fun l => p ∣ l) : Set ℕ) := by
      intro l hl l' hl' heq
      have h1 : p ∣ l := (mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h2 : p ∣ l' := (mem_filter.mp (Finset.mem_coe.mp hl')).2
      have heq' : l / p = l' / p := heq
      rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq']
    calc ∑ l ∈ A.filter (fun l => p ∣ l), (1 / (l : ℝ))
        = ∑ l ∈ A.filter (fun l => p ∣ l), (1 / (p : ℝ)) * (1 / ((l / p : ℕ) : ℝ)) := by
          refine sum_congr rfl fun l hl => ?_
          have h1 : p ∣ l := (mem_filter.mp hl).2
          have hl0 : 0 < l := by
            have := (mem_filter.mp hl).1
            rw [hA, mem_filter, Finset.mem_Icc] at this
            omega
          have hq0 : 0 < l / p := Nat.div_pos (Nat.le_of_dvd hl0 h1) hp.pos
          have hq0' : ((l / p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
          have hcast : (l : ℝ) = (p : ℝ) * ((l / p : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' h1).symm
          rw [hcast]
          field_simp
      _ = (1 / (p : ℝ)) * ∑ l ∈ A.filter (fun l => p ∣ l), (1 / ((l / p : ℕ) : ℝ)) := by
          rw [mul_sum]
      _ = (1 / (p : ℝ)) * ∑ l' ∈ (A.filter (fun l => p ∣ l)).image (fun l : ℕ => l / p),
            (1 / (l' : ℝ)) := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / (p : ℝ)) * ∑ l ∈ B, (1 / (l : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg
          · intro l' hl'
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
            rw [mem_filter, hA, mem_filter, Finset.mem_Icc] at hl
            obtain ⟨⟨⟨hl1, hlD⟩, hsq, hQ⟩, hpl⟩ := hl
            have hq0 : 0 < l / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpl) hp.pos
            have hqdvd : l / p ∣ l := Nat.div_dvd_of_dvd hpl
            rw [hB, mem_filter, Finset.mem_Icc]
            refine ⟨⟨hq0, (Nat.div_le_self l p).trans hlD⟩, hsq.squarefree_of_dvd hqdvd, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · intro hdiv
              have hpp : q * q ∣ l := by
                have := Nat.mul_dvd_mul_left q hdiv
                rwa [Nat.mul_div_cancel' hpl] at this
              have := hsq q hpp
              rw [Nat.isUnit_iff] at this
              exact hp.one_lt.ne' this
            · intro hdiv
              exact hQ q hq (hdiv.trans hqdvd)
          · intro l _ _; positivity
  unfold sieve_occupancy_F
  rw [hsplit]
  calc ∑ l ∈ A.filter (fun l => p ∣ l), (1 / (l : ℝ))
        + ∑ l ∈ A.filter (fun l => ¬ p ∣ l), (1 / (l : ℝ))
      ≤ (1 / (p : ℝ)) * ∑ l ∈ B, (1 / (l : ℝ)) + ∑ l ∈ B, (1 / (l : ℝ)) := by
        exact add_le_add hfirst hsecond
    _ = (1 + 1 / (p : ℝ)) * ∑ l ∈ B, (1 / (l : ℝ)) := by ring

theorem sieve_occupancy_F_induct (Q : Finset ℕ) (D : ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    sieve_occupancy_F ∅ D ≤ (∏ p ∈ Q, (1 + 1 / (p : ℝ))) * sieve_occupancy_F Q D := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have ih' := ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq))
    have hstep := sieve_occupancy_F_step Q D p hp
    have hprod : 0 ≤ ∏ q ∈ Q, (1 + 1 / (q : ℝ)) := prod_nonneg fun q _ => by positivity
    rw [Finset.prod_insert hpQ]
    calc sieve_occupancy_F ∅ D ≤ (∏ q ∈ Q, (1 + 1 / (q : ℝ))) * sieve_occupancy_F Q D := ih'
      _ ≤ (∏ q ∈ Q, (1 + 1 / (q : ℝ))) *
            ((1 + 1 / (p : ℝ)) * sieve_occupancy_F (insert p Q) D) :=
          mul_le_mul_of_nonneg_left hstep hprod
      _ = ((1 + 1 / (p : ℝ)) * ∏ q ∈ Q, (1 + 1 / (q : ℝ))) * sieve_occupancy_F (insert p Q) D := by
          ring

/-- the density function `1 / n` -/
noncomputable def sieve_occupancy_nu : ArithmeticFunction ℝ :=
  ⟨fun n => ((n : ℝ))⁻¹, by simp⟩

theorem sieve_occupancy_nu_apply (n : ℕ) : sieve_occupancy_nu n = ((n : ℝ))⁻¹ := rfl

/-- the sifting primes: primes up to `D` not dividing `d` -/
def sieve_occupancy_primes (d D : ℕ) : Finset ℕ :=
  (Finset.range (D + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ d)

theorem sieve_occupancy_prod_sqfree (d D : ℕ) :
    Squarefree (∏ p ∈ sieve_occupancy_primes d D, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · have hp' := (mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hq' := (mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hp' hq').mpr hpq)
  · exact (mem_filter.mp hp).2.1.prime.squarefree

/-- the sieve attached to a segment of an arithmetic progression -/
noncomputable def sieve_occupancy_sieve (a d L D : ℕ) : BoundingSieve where
  support := (Finset.range L).image (fun j => a + j * d)
  prodPrimes := ∏ p ∈ sieve_occupancy_primes d D, p
  prodPrimes_squarefree := sieve_occupancy_prod_sqfree d D
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := L
  nu := sieve_occupancy_nu
  nu_mult := by
    constructor
    · simp [sieve_occupancy_nu_apply]
    · intro m n _
      simp [sieve_occupancy_nu_apply, mul_comm]
  nu_pos_of_prime := fun p hp _ => by
    rw [sieve_occupancy_nu_apply]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [sieve_occupancy_nu_apply]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem sieve_occupancy_dvd_coprime {d D e : ℕ}
    (he : e ∣ ∏ p ∈ sieve_occupancy_primes d D, p) : Nat.Coprime e d := by
  apply Nat.Coprime.coprime_dvd_left he
  apply Nat.Coprime.prod_left
  intro p hp
  have hp' := (mem_filter.mp hp).2
  exact (Nat.Prime.coprime_iff_not_dvd hp'.1).2 hp'.2

theorem sieve_occupancy_count (a d L e : ℕ) (he : 0 < e) (hcop : Nat.Coprime e d) :
    |(((Finset.range L).filter (fun j => e ∣ a + j * d)).card : ℝ) - (L : ℝ) / e| ≤ 1 := by
  obtain ⟨j0, -, hj0⟩ := Nat.exists_mul_mod_eq_of_coprime ((e - 1) * a) hcop.symm he.ne'
  have hj0' : e ∣ a + j0 * d := by
    have h1 : d * j0 ≡ (e - 1) * a [MOD e] := hj0
    have h2 : a + j0 * d ≡ a + (e - 1) * a [MOD e] := by
      rw [mul_comm j0 d]; exact Nat.ModEq.add_left a h1
    have h3 : a + (e - 1) * a = e * a := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [h3] at h2
    exact (Nat.modEq_zero_iff_dvd.mp
      (h2.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right e a))))
  have hiff : ∀ j, e ∣ a + j * d ↔ j ≡ j0 [MOD e] := by
    intro j
    constructor
    · intro h
      have h1 : a + j * d ≡ a + j0 * d [MOD e] :=
        (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hj0').symm
      have h2 : j * d ≡ j0 * d [MOD e] := Nat.ModEq.add_left_cancel' a h1
      exact Nat.ModEq.cancel_right_of_coprime hcop h2
    · intro h
      have h1 : a + j * d ≡ a + j0 * d [MOD e] := Nat.ModEq.add_left a (h.mul_right d)
      exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hj0'))
  have hcard : ((Finset.range L).filter (fun j => e ∣ a + j * d)).card
      = L / e + if j0 % e < L % e then 1 else 0 := by
    have h := Nat.count_modEq_card (b := L) he j0
    rw [Nat.count_eq_card_filter_range] at h
    rw [← h]
    congr 1
    ext j
    simp only [mem_filter, mem_range, hiff j]
  rw [hcard]
  have hdm : e * (L / e) + L % e = L := Nat.div_add_mod L e
  have hmod : L % e < e := Nat.mod_lt L he
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hLR : (L : ℝ) = (e : ℝ) * ((L / e : ℕ) : ℝ) + ((L % e : ℕ) : ℝ) := by
    exact_mod_cast hdm.symm
  have hr : ((L % e : ℕ) : ℝ) < e := by exact_mod_cast hmod
  have hr0 : (0 : ℝ) ≤ ((L % e : ℕ) : ℝ) := by positivity
  have hdiv : (L : ℝ) / e = ((L / e : ℕ) : ℝ) + ((L % e : ℕ) : ℝ) / e := by
    rw [hLR]; field_simp
  have hre0 : 0 ≤ ((L % e : ℕ) : ℝ) / e := div_nonneg hr0 heR.le
  have hre1 : ((L % e : ℕ) : ℝ) / e < 1 := (div_lt_one heR).2 hr
  rw [hdiv, abs_le]
  split_ifs
  · push_cast
    constructor <;> linarith
  · push_cast
    constructor <;> linarith

theorem sieve_occupancy_rem (a d L D : ℕ) (hd : 0 < d) :
    ∀ e ∈ Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes,
      |(sieve_occupancy_sieve a d L D).rem e| ≤ 1 := by
  intro e he
  have hedvd : e ∣ ∏ p ∈ sieve_occupancy_primes d D, p := Nat.dvd_of_mem_divisors he
  have hepos : 0 < e := Nat.pos_of_mem_divisors he
  have hcop : Nat.Coprime e d := sieve_occupancy_dvd_coprime hedvd
  have hms : (sieve_occupancy_sieve a d L D).multSum e
      = (((Finset.range L).filter (fun j => e ∣ a + j * d)).card : ℝ) := by
    simp only [BoundingSieve.multSum, sieve_occupancy_sieve]
    rw [Finset.sum_image]
    · rw [Finset.card_filter]
      push_cast
      rfl
    · intro j1 _ j2 _ h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hc := sieve_occupancy_count a d L e hepos hcop
  rw [BoundingSieve.rem, hms]
  have hnu : (sieve_occupancy_sieve a d L D).nu e * (sieve_occupancy_sieve a d L D).totalMass
      = (L : ℝ) / e := by
    simp only [sieve_occupancy_sieve, sieve_occupancy_nu_apply]
    rw [div_eq_inv_mul]
  rw [hnu]
  exact hc

theorem sieve_occupancy_prime_le (a d L D : ℕ) (hd : 0 < d) :
    (((Finset.range L).filter (fun j => Nat.Prime (a + j * d))).card : ℝ)
      ≤ (sieve_occupancy_sieve a d L D).siftedSum + ((D : ℝ) + 1) := by
  classical
  have hss : (sieve_occupancy_sieve a d L D).siftedSum
      = (((Finset.range L).filter
          (fun j => Nat.Coprime (∏ p ∈ sieve_occupancy_primes d D, p) (a + j * d))).card : ℝ) := by
    simp only [BoundingSieve.siftedSum, sieve_occupancy_sieve]
    rw [Finset.sum_image]
    · rw [Finset.card_filter]
      push_cast
      rfl
    · intro j1 _ j2 _ h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  rw [hss]
  have hsub : (Finset.range L).filter (fun j => Nat.Prime (a + j * d))
      ⊆ (Finset.range L).filter
          (fun j => Nat.Coprime (∏ p ∈ sieve_occupancy_primes d D, p) (a + j * d))
        ∪ Finset.range (D + 1) := by
    intro j hj
    rw [mem_filter] at hj
    by_cases hq : a + j * d ≤ D
    · apply mem_union_right
      rw [mem_range]
      have : j ≤ j * d := Nat.le_mul_of_pos_right j hd
      omega
    · apply mem_union_left
      rw [mem_filter]
      refine ⟨hj.1, ?_⟩
      rw [Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hj.2).2 fun hdvd => ?_
      obtain ⟨p, hp, hqp⟩ := hj.2.prime.exists_mem_finset_dvd hdvd
      have hp' := mem_filter.mp hp
      have heq : a + j * d = p := (Nat.prime_dvd_prime_iff_eq hj.2 hp'.2.1).mp hqp
      have := mem_range.mp hp'.1
      omega
  have h1 := card_le_card hsub
  have h2 := card_union_le ((Finset.range L).filter
      (fun j => Nat.Coprime (∏ p ∈ sieve_occupancy_primes d D, p) (a + j * d)))
      (Finset.range (D + 1))
  rw [card_range] at h2
  have h3 : ((Finset.range L).filter (fun j => Nat.Prime (a + j * d))).card
      ≤ ((Finset.range L).filter
          (fun j => Nat.Coprime (∏ p ∈ sieve_occupancy_primes d D, p) (a + j * d))).card
        + (D + 1) := h1.trans h2
  exact_mod_cast h3

theorem sieve_occupancy_S_ge (a d L D : ℕ) (hd : 0 < d) :
    sieve_occupancy_F d.primeFactors D
      ≤ ∑ l ∈ Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes,
          if l ≤ D then (sieve_occupancy_sieve a d L D).selbergTerms l else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold sieve_occupancy_F
  have hP0 : (sieve_occupancy_sieve a d L D).prodPrimes ≠ 0 :=
    (sieve_occupancy_sieve a d L D).prodPrimes_ne_zero
  have hsub : (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ l)
      ⊆ (Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes).filter (fun l => l ≤ D) := by
    intro l hl
    rw [mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨hl1, hlD⟩, hsq, hQ⟩ := hl
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hP0⟩, hlD⟩
    have hss : l.primeFactors ⊆ sieve_occupancy_primes d D := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpl := Nat.dvd_of_mem_primeFactors hp
      rw [sieve_occupancy_primes, mem_filter, mem_range]
      refine ⟨?_, hpp, fun hpd => hQ p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd.ne'⟩) hpl⟩
      have := Nat.le_of_dvd hl1 hpl
      omega
    have h := Finset.prod_dvd_prod_of_subset l.primeFactors (sieve_occupancy_primes d D)
      (fun p => p) hss
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at h
  have hterm : ∀ l ∈ Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes,
      1 / (l : ℝ) ≤ (sieve_occupancy_sieve a d L D).selbergTerms l := by
    intro l hl
    rw [BoundingSieve.selbergTerms_apply]
    have hnu : (sieve_occupancy_sieve a d L D).nu = sieve_occupancy_nu := rfl
    rw [hnu]
    have hprod : (1 : ℝ) ≤ ∏ p ∈ l.primeFactors, (1 - sieve_occupancy_nu p)⁻¹ := by
      calc (1 : ℝ) = ∏ p ∈ l.primeFactors, (1 : ℝ) := by simp
        _ ≤ ∏ p ∈ l.primeFactors, (1 - sieve_occupancy_nu p)⁻¹ := by
          apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
          rw [sieve_occupancy_nu_apply]
          have hinv : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp2
          have hinv0 : 0 < ((p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
          rw [one_le_inv₀ (by linarith)]
          linarith
    rw [sieve_occupancy_nu_apply, one_div]
    have hl0 : (0 : ℝ) ≤ ((l : ℝ))⁻¹ := by positivity
    calc ((l : ℝ))⁻¹ = ((l : ℝ))⁻¹ * 1 := (mul_one _).symm
      _ ≤ ((l : ℝ))⁻¹ * ∏ p ∈ l.primeFactors, (1 - sieve_occupancy_nu p)⁻¹ :=
          mul_le_mul_of_nonneg_left hprod hl0
  calc ∑ l ∈ (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ l),
        (1 / (l : ℝ))
      ≤ ∑ l ∈ (Finset.Icc 1 D).filter (fun l => Squarefree l ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ l),
        (sieve_occupancy_sieve a d L D).selbergTerms l :=
        sum_le_sum fun l hl => hterm l (mem_filter.mp (hsub hl)).1
    _ ≤ ∑ l ∈ (Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes).filter (fun l => l ≤ D),
        (sieve_occupancy_sieve a d L D).selbergTerms l :=
        sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ =>
          (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le)

theorem sieve_occupancy_sum_inv_le (Q : Finset ℕ) (K : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : Q.card ≤ K) :
    ∑ p ∈ Q, (1 / (p : ℝ)) ≤ 2 + Real.log K / 2 := by
  classical
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsplit : ∑ p ∈ Q, (1 / (p : ℝ))
      = ∑ p ∈ Q.filter (fun p => p ≤ K), (1 / (p : ℝ))
        + ∑ p ∈ Q.filter (fun p => ¬ p ≤ K), (1 / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun p => p ≤ K) _).symm
  have hbig : ∑ p ∈ Q.filter (fun p => ¬ p ≤ K), (1 / (p : ℝ)) ≤ 1 := by
    calc ∑ p ∈ Q.filter (fun p => ¬ p ≤ K), (1 / (p : ℝ))
        ≤ ∑ p ∈ Q.filter (fun p => ¬ p ≤ K), (1 / (K : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          have hpK : K ≤ p := by
            have := (mem_filter.mp hp).2
            omega
          have hpKR : (K : ℝ) ≤ p := by exact_mod_cast hpK
          exact one_div_le_one_div_of_le (by linarith) hpKR
      _ = ((Q.filter (fun p => ¬ p ≤ K)).card : ℝ) * (1 / (K : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (1 / (K : ℝ)) := by
          have h1 : (Q.filter (fun p => ¬ p ≤ K)).card ≤ K :=
            (card_le_card (filter_subset _ _)).trans hcard
          have h2 : ((Q.filter (fun p => ¬ p ≤ K)).card : ℝ) ≤ K := by exact_mod_cast h1
          have h3 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right h2 h3
      _ = 1 := by
          have : (K : ℝ) ≠ 0 := by linarith
          field_simp
  set A := Q.filter (fun p => p ≤ K) with hA
  have hsplit2 : ∑ p ∈ A, (1 / (p : ℝ))
      = ∑ p ∈ A.filter (fun p => p = 2), (1 / (p : ℝ))
        + ∑ p ∈ A.filter (fun p => ¬ p = 2), (1 / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun p => p = 2) _).symm
  have htwo : ∑ p ∈ A.filter (fun p => p = 2), (1 / (p : ℝ)) ≤ 1 / 2 := by
    calc ∑ p ∈ A.filter (fun p => p = 2), (1 / (p : ℝ))
        ≤ ∑ p ∈ ({2} : Finset ℕ), (1 / (p : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_singleton]
            exact (mem_filter.mp hp).2
          · intro p _ _; positivity
      _ = 1 / 2 := by simp
  have hodd : ∑ p ∈ A.filter (fun p => ¬ p = 2), (1 / (p : ℝ))
      ≤ (1 / 2) * (1 + Real.log K) := by
    have hprops : ∀ p ∈ A.filter (fun p => ¬ p = 2), p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ K := by
      intro p hp
      rw [mem_filter, hA, mem_filter] at hp
      obtain ⟨⟨hpQ, hpK⟩, hp2⟩ := hp
      have hpp := hQ p hpQ
      have h2 := hpp.two_le
      rcases hpp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact ⟨h, by omega, hpK⟩
    have hinj : Set.InjOn (fun p : ℕ => p / 2) (A.filter (fun p => ¬ p = 2) : Set ℕ) := by
      intro p hp q hq heq
      have h1 := (hprops p (Finset.mem_coe.mp hp)).1
      have h2 := (hprops q (Finset.mem_coe.mp hq)).1
      have heq' : p / 2 = q / 2 := heq
      omega
    calc ∑ p ∈ A.filter (fun p => ¬ p = 2), (1 / (p : ℝ))
        ≤ ∑ p ∈ A.filter (fun p => ¬ p = 2), (1 / 2) * (1 / ((p / 2 : ℕ) : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨h1, h3, _⟩ := hprops p hp
          have hi : 1 ≤ p / 2 := by omega
          have hp' : p = 2 * (p / 2) + 1 := by omega
          have hiR : (1 : ℝ) ≤ ((p / 2 : ℕ) : ℝ) := by exact_mod_cast hi
          have hpR : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
          rw [hpR, show (1 : ℝ) / 2 * (1 / ((p / 2 : ℕ) : ℝ)) = 1 / (2 * ((p / 2 : ℕ) : ℝ)) from by ring]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = (1 / 2) * ∑ p ∈ A.filter (fun p => ¬ p = 2), (1 / ((p / 2 : ℕ) : ℝ)) := by
          rw [mul_sum]
      _ = (1 / 2) * ∑ i ∈ (A.filter (fun p => ¬ p = 2)).image (fun p : ℕ => p / 2),
            (1 / (i : ℝ)) := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / 2) * ∑ i ∈ Finset.Icc 1 K, (1 / (i : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
            obtain ⟨h1, h3, hpK⟩ := hprops p hp
            rw [Finset.mem_Icc]
            constructor <;> omega
          · intro i _ _; positivity
      _ ≤ (1 / 2) * (1 + Real.log K) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h := harmonic_le_one_add_log K
          rw [harmonic_eq_sum_Icc] at h
          push_cast at h
          simpa [one_div] using h
  rw [hsplit, hsplit2]
  linarith

theorem sieve_occupancy_prod_le (d n : ℕ) (hd : 0 < d) (hdn : d ≤ n) (hn : 3 ≤ n) :
    ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ)) ≤ Real.exp 2 * Real.sqrt (3 * Real.log n) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log n := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set K := Nat.log 2 n + 1 with hK
  have hcard : d.primeFactors.card ≤ K := by
    have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
      calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_le_prod₀ (fun _ _ => by norm_num)
              (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
    have h3 : d.primeFactors.card ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (h1.trans (h2.trans hdn))
    omega
  have hKle : (K : ℝ) ≤ 3 * Real.log n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    have h1R : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast h1
    have h2 := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) h1R
    have h3 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := by positivity
    have h5 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by nlinarith
    rw [hK]
    push_cast
    linarith
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hsum := sieve_occupancy_sum_inv_le d.primeFactors K hK1
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
  calc ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))
      ≤ ∏ p ∈ d.primeFactors, Real.exp (1 / (p : ℝ)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p _
        have := Real.add_one_le_exp (1 / (p : ℝ))
        linarith
    _ = Real.exp (∑ p ∈ d.primeFactors, (1 / (p : ℝ))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 + Real.log K / 2) := Real.exp_le_exp.mpr hsum
    _ = Real.exp 2 * Real.sqrt K := by
        rw [Real.exp_add, ← Real.log_sqrt hKpos.le, Real.exp_log (Real.sqrt_pos.mpr hKpos)]
    _ ≤ Real.exp 2 * Real.sqrt (3 * Real.log n) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKle) (Real.exp_pos 2).le

theorem sieve_occupancy_log_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    Real.log n ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hnR : (2 : ℝ) ^ 64 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set y := (n : ℝ) ^ (1 / 16 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hn0 _
  have h1 : Real.log n ≤ y / (1 / 16) := Real.log_le_rpow_div hn0 (by norm_num)
  have h2 : (n : ℝ) ^ (1 / 8 : ℝ) = y * y := by
    rw [hy, ← Real.rpow_add' hn0 (by norm_num)]
    norm_num
  have h3 : (16 : ℝ) ≤ y := by
    by_contra hlt
    push Not at hlt
    have h4 : y ^ 16 < (16 : ℝ) ^ 16 := pow_lt_pow_left₀ hlt hy0 (by norm_num)
    have h5 : y ^ 16 = (n : ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    rw [h5] at h4
    norm_num at h4 hnR
    linarith
  rw [h2]
  calc Real.log n ≤ y / (1 / 16) := h1
    _ = 16 * y := by ring
    _ ≤ y * y := mul_le_mul_of_nonneg_right h3 hy0

end sieve_occupancy_section

/-- REMAINING 2: a weak Brun-Titchmarsh bound in progression segments. -/
theorem sieve_occupancy : ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ SieveProp C N := by
  refine ⟨128 * (Real.exp 2 * Real.sqrt 3) + 3, 2 ^ 64, by positivity, ?_⟩
  intro n hn a d L hd hle hL
  have hn' : 2 ^ 64 ≤ n := hn
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn'
  have hnR : (2 : ℝ) ^ 64 ≤ n := by exact_mod_cast hn'
  have hn1 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogle := sieve_occupancy_log_le n hn'
  have hlog1 : 1 ≤ Real.log n := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hL1 : (1 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2 : 2 ≤ L := by
    have h1 : (1 : ℝ) < L := lt_of_lt_of_le hL1 hL
    have h2 : 1 < L := by exact_mod_cast h1
    omega
  have hdn : d ≤ n := by
    have h1 : d ≤ (L - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = Nat.sqrt (Nat.sqrt (Nat.sqrt L)) := ⟨_, rfl⟩
  have hD8 : D ^ 8 ≤ L := by
    have h1 := Nat.sqrt_le' L
    have h2 := Nat.sqrt_le' (Nat.sqrt L)
    have h3 := Nat.sqrt_le' (Nat.sqrt (Nat.sqrt L))
    rw [← hDdef] at h3
    calc D ^ 8 = ((D ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt L)) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
      _ ≤ (Nat.sqrt L) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ L := h1
  have hD8' : L < (D + 1) ^ 8 := by
    have h1 := Nat.lt_succ_sqrt' L
    have h2 := Nat.lt_succ_sqrt' (Nat.sqrt L)
    have h3 := Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt L))
    rw [← hDdef] at h3
    have e3 : Nat.sqrt (Nat.sqrt L) + 1 ≤ (D + 1) ^ 2 := h3
    have e2 : Nat.sqrt L + 1 ≤ (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 := h2
    have e1 : L + 1 ≤ (Nat.sqrt L + 1) ^ 2 := h1
    calc L < L + 1 := Nat.lt_succ_self L
      _ ≤ (Nat.sqrt L + 1) ^ 2 := e1
      _ ≤ ((Nat.sqrt (Nat.sqrt L) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left e2 2
      _ ≤ (((D + 1) ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left e3 2) 2
      _ = (D + 1) ^ 8 := by ring
  have hD1 : 1 ≤ D := by
    by_contra h
    have h0 : D = 0 := by omega
    rw [h0] at hD8'
    norm_num at hD8'
    omega
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hnu : ∀ e ∈ Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes,
      ((sieve_occupancy_sieve a d L D).nu e)⁻¹ ≤ (e : ℝ) := by
    intro e _
    have h : (sieve_occupancy_sieve a d L D).nu e = ((e : ℝ))⁻¹ := rfl
    rw [h, inv_inv]
  have h1 := sieve_occupancy_prime_le a d L D hd
  have h2 := sieve_occupancy_selberg (sieve_occupancy_sieve a d L D) D
    (sieve_occupancy_rem a d L D hd) hnu hD1
  have h3 := sieve_occupancy_S_ge a d L D hd
  have h4 := sieve_occupancy_F_induct d.primeFactors D
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h5 := sieve_occupancy_F_empty D
  have h6 := sieve_occupancy_prod_le d n hd hdn hn3
  have htm : (sieve_occupancy_sieve a d L D).totalMass = (L : ℝ) := rfl
  rw [htm] at h2
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l ∈ Nat.divisors (sieve_occupancy_sieve a d L D).prodPrimes,
      if l ≤ D then (sieve_occupancy_sieve a d L D).selbergTerms l else 0 := ⟨_, rfl⟩
  rw [← hS] at h2 h3
  obtain ⟨FQ, hFQdef⟩ : ∃ x : ℝ, x = sieve_occupancy_F d.primeFactors D := ⟨_, rfl⟩
  obtain ⟨F0, hF0def⟩ : ∃ x : ℝ, x = sieve_occupancy_F ∅ D := ⟨_, rfl⟩
  obtain ⟨Pi, hPidef⟩ : ∃ x : ℝ, x = ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ)) := ⟨_, rfl⟩
  have hFQ0 : 0 ≤ FQ := hFQdef ▸ sieve_occupancy_F_nonneg d.primeFactors D
  have hPi0 : 0 ≤ Pi := by
    rw [hPidef]
    exact Finset.prod_nonneg fun p _ => by positivity
  rw [← hFQdef] at h3 h4
  rw [← hF0def] at h4 h5
  rw [← hPidef] at h4 h6
  obtain ⟨ℓ, hℓ⟩ : ∃ x : ℝ, x = Real.log n := ⟨_, rfl⟩
  rw [← hℓ] at hlogle hlog1 h6
  rw [← hℓ]
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = Real.sqrt ℓ := ⟨_, rfl⟩
  rw [← hr]
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hr2 : r * r = ℓ := by rw [hr]; exact Real.mul_self_sqrt hℓ0
  have hr1 : 1 ≤ r := by
    rw [hr, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hlog1
  have hr0 : 0 < r := by linarith
  have hsq3 : Real.sqrt (3 * ℓ) = Real.sqrt 3 * r := by
    rw [hr]; exact Real.sqrt_mul (by norm_num) ℓ
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = Real.exp 2 * Real.sqrt 3 := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; positivity
  have hPi : Pi ≤ c * r := by
    rw [hsq3] at h6
    rw [hc]
    linarith
  have h7 : ℓ ≤ 64 * Real.log ((D : ℝ) + 1) := by
    have hLR : (L : ℝ) ≤ ((D : ℝ) + 1) ^ 8 := by exact_mod_cast hD8'.le
    have ha : Real.log ((n : ℝ) ^ (1 / 8 : ℝ)) ≤ Real.log L :=
      Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hL
    rw [Real.log_rpow hn0, ← hℓ] at ha
    have hb : Real.log L ≤ Real.log (((D : ℝ) + 1) ^ 8) := Real.log_le_log hLpos hLR
    rw [Real.log_pow] at hb
    push_cast at hb
    linarith
  have h8 : ℓ ≤ 128 * (c * r) * S := by
    have hmul : Pi * FQ ≤ (c * r) * S := mul_le_mul hPi h3 hFQ0 (by positivity)
    linarith
  have hSpos : 0 < S := by
    by_contra hneg
    push Not at hneg
    have hnp : 128 * (c * r) * S ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have h9 : r ≤ 128 * c * S := by
    have hrr : r * r ≤ r * (128 * c * S) := by
      rw [hr2]
      linarith
    exact le_of_mul_le_mul_left hrr hr0
  have h10 : S⁻¹ ≤ 128 * c / r := by
    rw [le_div_iff₀ hr0, inv_mul_le_iff₀ hSpos]
    linarith
  have hD4 : (D : ℝ) ^ 4 ≤ Real.sqrt L := by
    have hsq : ((D : ℝ) ^ 4) ^ 2 ≤ L := by
      have h : (D ^ 4) ^ 2 ≤ L := by
        calc (D ^ 4) ^ 2 = D ^ 8 := by ring
          _ ≤ L := hD8
      exact_mod_cast h
    calc (D : ℝ) ^ 4 = Real.sqrt (((D : ℝ) ^ 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hsq
  have hDle : (D : ℝ) + 1 ≤ 2 * (D : ℝ) ^ 4 := by
    have e1 : (D : ℝ) ≤ (D : ℝ) ^ 4 := le_self_pow₀ hD1R (by norm_num)
    have e2 : (1 : ℝ) ≤ (D : ℝ) ^ 4 := one_le_pow₀ hD1R
    linarith
  have hsqL : Real.sqrt L ≤ (L : ℝ) / r := by
    rw [le_div_iff₀ hr0]
    have hrL : r ≤ Real.sqrt L := by
      rw [hr]
      exact Real.sqrt_le_sqrt (hlogle.trans hL)
    calc Real.sqrt L * r ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_left hrL (Real.sqrt_nonneg _)
      _ = L := Real.mul_self_sqrt hLpos.le
  have hmain : (L : ℝ) * S⁻¹ ≤ (L : ℝ) * (128 * c / r) :=
    mul_le_mul_of_nonneg_left h10 hLpos.le
  calc (((Finset.range L).filter (fun j => Nat.Prime (a + j * d))).card : ℝ)
      ≤ (sieve_occupancy_sieve a d L D).siftedSum + ((D : ℝ) + 1) := h1
    _ ≤ (L : ℝ) * (128 * c / r) + 3 * ((L : ℝ) / r) := by linarith
    _ = (128 * c + 3) * (L : ℝ) / r := by
        field_simp

theorem dyadic_blocks_rk_mono (Z : Finset ℕ) {y z : ℕ} (h : y ≤ z) : rk Z y ≤ rk Z z := by
  unfold rk
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, lt_of_lt_of_le hw.2 h⟩

theorem dyadic_blocks_rk_succ (Z : Finset ℕ) {y : ℕ} (hy : y ∈ Z) :
    rk Z (y + 1) = rk Z y + 1 := by
  unfold rk
  have h : Z.filter (fun w => w < y + 1) = insert y (Z.filter (fun w => w < y)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hw : w = y
      · exact Or.inl hw
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · subst h1
        exact ⟨hy, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [h, Finset.card_insert_of_notMem]
  simp

theorem dyadic_blocks_rk_lt (Z : Finset ℕ) {y z : ℕ} (hy : y ∈ Z) (h : y < z) :
    rk Z y < rk Z z := by
  have h1 := dyadic_blocks_rk_succ Z hy
  have h2 := dyadic_blocks_rk_mono Z (show y + 1 ≤ z from h)
  omega

theorem dyadic_blocks_rk_le_card (Z : Finset ℕ) (y : ℕ) : rk Z y ≤ Z.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem dyadic_blocks_rk_lt_card (Z : Finset ℕ) {y : ℕ} (hy : y ∈ Z) : rk Z y < Z.card := by
  have h1 := dyadic_blocks_rk_succ Z hy
  have h2 := dyadic_blocks_rk_le_card Z (y + 1)
  omega

theorem dyadic_blocks_rk_injOn (Z : Finset ℕ) : Set.InjOn (rk Z) (Z : Set ℕ) := by
  intro y hy z hz hyz
  have hy' : y ∈ Z := Finset.mem_coe.1 hy
  have hz' : z ∈ Z := Finset.mem_coe.1 hz
  rcases lt_trichotomy y z with h | h | h
  · have h1 := dyadic_blocks_rk_lt Z hy' h
    omega
  · exact h
  · have h1 := dyadic_blocks_rk_lt Z hz' h
    omega

theorem dyadic_blocks_rk_image (Z : Finset ℕ) : Z.image (rk Z) = Finset.range Z.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (dyadic_blocks_rk_lt_card Z hz)
  · rw [Finset.card_range, Finset.card_image_of_injOn (dyadic_blocks_rk_injOn Z)]

theorem dyadic_blocks_div_iff (r e j : ℕ) :
    r / 2 ^ e = j ↔ j * 2 ^ e ≤ r ∧ r < (j + 1) * 2 ^ e := by
  have hp : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  rw [← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
  generalize r / 2 ^ e = y
  omega

theorem dyadic_blocks_card (Z : Finset ℕ) (e j : ℕ) (h : (j + 1) * 2 ^ e ≤ Z.card) :
    (blk Z e j).card = 2 ^ e := by
  have hinj : Set.InjOn (rk Z) ((blk Z e j : Finset ℕ) : Set ℕ) :=
    (dyadic_blocks_rk_injOn Z).mono (by
      intro z hz
      exact Finset.mem_coe.2 (Finset.mem_of_mem_filter z (Finset.mem_coe.1 hz)))
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (blk Z e j).image (rk Z) = Finset.Ico (j * 2 ^ e) ((j + 1) * 2 ^ e) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_Ico, blk, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨hz, hzj⟩, rfl⟩
      exact (dyadic_blocks_div_iff _ _ _).1 hzj
    · intro hr
      have hr' : r ∈ Z.image (rk Z) := by
        rw [dyadic_blocks_rk_image]
        exact Finset.mem_range.2 (lt_of_lt_of_le hr.2 h)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr'
      exact ⟨z, ⟨hz, (dyadic_blocks_div_iff _ _ _).2 hr⟩, rfl⟩
  rw [himg, Nat.card_Ico, Nat.add_mul]
  omega

theorem dyadic_blocks_one (c : Prop) [Decidable c] (q : ℕ × ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    (((if c then ({q} : Finset (ℕ × ℕ)) else ∅)).filter P).card = if c ∧ P q then 1 else 0 := by
  by_cases hc : c
  · by_cases hP : P q
    · simp [hc, hP, Finset.filter_singleton]
    · simp [hc, hP, Finset.filter_singleton]
  · simp [hc]

theorem dyadic_blocks_one_mem (c : Prop) [Decidable c] (q p : ℕ × ℕ)
    (hp : p ∈ (if c then ({q} : Finset (ℕ × ℕ)) else ∅)) : c ∧ p = q := by
  by_cases hc : c
  · rw [ite_eq_left hc] at hp
    exact ⟨hc, Finset.mem_singleton.1 hp⟩
  · rw [ite_eq_right hc] at hp
    exact absurd hp (Finset.notMem_empty p)

theorem dyadic_blocks_glue (T' : Finset (ℕ × ℕ)) (e a b : ℕ) (hlev : ∀ p ∈ T', e + 1 ≤ p.1) :
    ∃ T : Finset (ℕ × ℕ),
      (∀ p ∈ T, p ∈ T' ∨ p = (e, a) ∨ p = (e, b - 1)) ∧
      ∀ (P : ℕ × ℕ → Prop) [DecidablePred P], (T.filter P).card = (T'.filter P).card
        + ((if a % 2 = 1 ∧ P (e, a) then 1 else 0)
          + (if b % 2 = 1 ∧ P (e, b - 1) then 1 else 0)) := by
  have hd2 : Disjoint (if a % 2 = 1 then ({(e, a)} : Finset (ℕ × ℕ)) else ∅)
      (if b % 2 = 1 then ({(e, b - 1)} : Finset (ℕ × ℕ)) else ∅) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨ha, rfl⟩ := dyadic_blocks_one_mem _ _ _ h1
    obtain ⟨hb1, hpe⟩ := dyadic_blocks_one_mem _ _ _ h2
    have h3 : a = b - 1 := (Prod.mk.inj hpe).2
    omega
  have hd1 : Disjoint T' ((if a % 2 = 1 then ({(e, a)} : Finset (ℕ × ℕ)) else ∅) ∪
      (if b % 2 = 1 then ({(e, b - 1)} : Finset (ℕ × ℕ)) else ∅)) := by
    rw [Finset.disjoint_left]
    intro p hpT hpS
    have h1 := hlev p hpT
    rcases Finset.mem_union.1 hpS with h | h
    · obtain ⟨_, rfl⟩ := dyadic_blocks_one_mem _ _ _ h
      exact Nat.not_succ_le_self e h1
    · obtain ⟨_, rfl⟩ := dyadic_blocks_one_mem _ _ _ h
      exact Nat.not_succ_le_self e h1
  refine ⟨T' ∪ ((if a % 2 = 1 then ({(e, a)} : Finset (ℕ × ℕ)) else ∅) ∪
      (if b % 2 = 1 then ({(e, b - 1)} : Finset (ℕ × ℕ)) else ∅)), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact Or.inl h
    · rcases Finset.mem_union.1 h with h | h
      · exact Or.inr (Or.inl (dyadic_blocks_one_mem _ _ _ h).2)
      · exact Or.inr (Or.inr (dyadic_blocks_one_mem _ _ _ h).2)
  · intro P _
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
      dyadic_blocks_one, dyadic_blocks_one]

theorem dyadic_blocks_nat_empty (e a b : ℕ) (hab : b ≤ a) : ∃ T : Finset (ℕ × ℕ),
    (∀ p ∈ T, e ≤ p.1 ∧ (p.2 + 1) * 2 ^ p.1 ≤ b * 2 ^ e) ∧
    (∀ e' : ℕ, (T.filter (fun p => p.1 = e')).card ≤ 2) ∧
    ∀ x : ℕ, (T.filter (fun p => x / 2 ^ p.1 = p.2)).card
      = if a * 2 ^ e ≤ x ∧ x < b * 2 ^ e then 1 else 0 := by
  refine ⟨∅, by simp, by simp, ?_⟩
  intro x
  have hneg : ¬ (a * 2 ^ e ≤ x ∧ x < b * 2 ^ e) := by
    rintro ⟨h1, h2⟩
    have h3 := Nat.mul_le_mul_right (2 ^ e) hab
    omega
  rw [ite_eq_right hneg]
  simp

theorem dyadic_blocks_nat : ∀ (n e a b : ℕ), b ≤ n → ∃ T : Finset (ℕ × ℕ),
    (∀ p ∈ T, e ≤ p.1 ∧ (p.2 + 1) * 2 ^ p.1 ≤ b * 2 ^ e) ∧
    (∀ e' : ℕ, (T.filter (fun p => p.1 = e')).card ≤ 2) ∧
    ∀ x : ℕ, (T.filter (fun p => x / 2 ^ p.1 = p.2)).card
      = if a * 2 ^ e ≤ x ∧ x < b * 2 ^ e then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro e a b hb
    exact dyadic_blocks_nat_empty e a b (by omega)
  | succ n ih =>
    intro e a b hb
    by_cases hab : b ≤ a
    · exact dyadic_blocks_nat_empty e a b hab
    · have hab' : a < b := Nat.lt_of_not_le hab
      obtain ⟨T', hT1, hT2, hT3⟩ := ih (e + 1) ((a + 1) / 2) (b / 2) (by omega)
      have hp : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
      have e2 : ∀ c : ℕ, c * 2 ^ (e + 1) = c * 2 * 2 ^ e := by
        intro c
        ring
      obtain ⟨T, hG1, hG2⟩ := dyadic_blocks_glue T' e a b (fun p hp' => (hT1 p hp').1)
      refine ⟨T, ?_, ?_, ?_⟩
      · intro p hp'
        rcases hG1 p hp' with h | h | h
        · obtain ⟨h1, h2⟩ := hT1 p h
          refine ⟨by omega, le_trans h2 ?_⟩
          rw [e2]
          exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self b 2)
        · subst h
          exact ⟨le_refl _, Nat.mul_le_mul_right _ hab'⟩
        · subst h
          refine ⟨le_refl _, ?_⟩
          show (b - 1 + 1) * 2 ^ e ≤ b * 2 ^ e
          rw [Nat.sub_add_cancel (by omega)]
      · intro e'
        have h := hG2 (fun p : ℕ × ℕ => p.1 = e')
        dsimp only at h
        rw [h]
        by_cases he : e' = e
        · have h0 : (T'.filter (fun p : ℕ × ℕ => p.1 = e')).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp' hpe
            have h1 := (hT1 p hp').1
            omega
          rw [h0]
          split_ifs <;> omega
        · have h1 := hT2 e'
          have h2 : ¬ (a % 2 = 1 ∧ e = e') := fun h' => he h'.2.symm
          have h3 : ¬ (b % 2 = 1 ∧ e = e') := fun h' => he h'.2.symm
          rw [ite_eq_right h2, ite_eq_right h3]
          omega
      · intro x
        have h := hG2 (fun p : ℕ × ℕ => x / 2 ^ p.1 = p.2)
        dsimp only at h
        rw [h, hT3 x]
        have k1 : (a + 1) / 2 * 2 ^ (e + 1) ≤ x ↔ (a + 1) / 2 * 2 ≤ x / 2 ^ e := by
          rw [e2, Nat.le_div_iff_mul_le hp]
        have k2 : x < b / 2 * 2 ^ (e + 1) ↔ x / 2 ^ e < b / 2 * 2 := by
          rw [e2, Nat.div_lt_iff_lt_mul hp]
        have k3 : a * 2 ^ e ≤ x ↔ a ≤ x / 2 ^ e := by
          rw [Nat.le_div_iff_mul_le hp]
        have k4 : x < b * 2 ^ e ↔ x / 2 ^ e < b := by
          rw [Nat.div_lt_iff_lt_mul hp]
        simp only [k1, k2, k3, k4]
        generalize x / 2 ^ e = y
        split_ifs <;> omega

theorem dyadic_blocks_window (Z : Finset ℕ) (l h : ℕ) :
    Z ∩ Finset.Icc l h = Z.filter (fun z => rk Z l ≤ rk Z z ∧ rk Z z < rk Z (h + 1)) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, dyadic_blocks_rk_mono Z h1, dyadic_blocks_rk_lt Z hz (by omega)⟩
  · rintro ⟨hz, h1, h2⟩
    refine ⟨hz, ?_, ?_⟩
    · by_contra hc
      have h3 := dyadic_blocks_rk_lt Z hz (Nat.lt_of_not_le hc)
      omega
    · by_contra hc
      have h3 := dyadic_blocks_rk_mono Z (show h + 1 ≤ z by omega)
      omega

/-- REMAINING 3: dyadic block decomposition. -/
theorem dyadic_blocks : DyadicProp := by
  refine ⟨dyadic_blocks_card, ?_⟩
  intro Z l h
  obtain ⟨T, hT1, hT2, hT3⟩ :=
    dyadic_blocks_nat (rk Z (h + 1)) 0 (rk Z l) (rk Z (h + 1)) le_rfl
  refine ⟨T, ?_, hT2, ?_⟩
  · intro p hp
    have h1 := (hT1 p hp).2
    have h2 := dyadic_blocks_rk_le_card Z (h + 1)
    simp only [pow_zero, mul_one] at h1
    exact le_trans h1 h2
  · intro f
    rw [dyadic_blocks_window]
    have step : ∀ k ∈ Z, (∑ p ∈ T, if rk Z k / 2 ^ p.1 = p.2 then f k else 0)
        = if rk Z l ≤ rk Z k ∧ rk Z k < rk Z (h + 1) then f k else 0 := by
      intro k _
      have h3 := hT3 (rk Z k)
      simp only [pow_zero, mul_one] at h3
      rw [← Finset.sum_filter, Finset.sum_const, h3]
      split_ifs <;> simp
    calc ∑ k ∈ Z.filter (fun z => rk Z l ≤ rk Z z ∧ rk Z z < rk Z (h + 1)), f k
        = ∑ k ∈ Z, if rk Z l ≤ rk Z k ∧ rk Z k < rk Z (h + 1) then f k else 0 :=
          Finset.sum_filter _ _
      _ = ∑ k ∈ Z, ∑ p ∈ T, if rk Z k / 2 ^ p.1 = p.2 then f k else 0 :=
          (Finset.sum_congr rfl step).symm
      _ = ∑ p ∈ T, ∑ k ∈ Z, if rk Z k / 2 ^ p.1 = p.2 then f k else 0 := Finset.sum_comm
      _ = ∑ p ∈ T, ∑ k ∈ blk Z p.1 p.2, f k := by
          refine Finset.sum_congr rfl ?_
          intro p _
          unfold blk
          rw [Finset.sum_filter]

-- ===== lemma 4 block: helper lemmas count_rich_* and count_rich =====

theorem count_rich_fiber (n L c : ℕ) :
    ((Finset.range (n + 1)).filter (fun x => x % L = c)).card ≤ n / L + 1 := by
  have h : ((Finset.range (n + 1)).filter (fun x => x % L = c)).card
      ≤ (Finset.range (n / L + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / L)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := L) (Nat.lt_succ_iff.mp hx.1)
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
      have h1 := Nat.div_add_mod x L
      have h2 := Nat.div_add_mod y L
      simp only at hxy
      rw [hxy, hx.2] at h1
      rw [hy.2] at h2
      omega
  simpa using h

theorem count_rich_classes (X : Finset ℕ) (m q : ℕ) :
    ((X.image (fun x => x % q)).filter
        (fun a => m ≤ (X.filter (fun j => j % q = a)).card)).card * m ≤ X.card := by
  calc ((X.image (fun x => x % q)).filter
          (fun a => m ≤ (X.filter (fun j => j % q = a)).card)).card * m
      = ∑ _a ∈ (X.image (fun x => x % q)).filter
          (fun a => m ≤ (X.filter (fun j => j % q = a)).card), m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ (X.image (fun x => x % q)).filter
          (fun a => m ≤ (X.filter (fun j => j % q = a)).card),
          (X.filter (fun j => j % q = a)).card :=
        Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2)
    _ ≤ ∑ a ∈ X.image (fun x => x % q), (X.filter (fun j => j % q = a)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = X.card := (Finset.card_eq_sum_card_image (fun x => x % q) X).symm

theorem count_rich_pair (n m q1 q2 : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.range (n + 1)) :
    (X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card * (m * m)
      ≤ X.card * X.card * (n / Nat.lcm q1 q2 + 1) := by
  set T := X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card) with hT
  set A1 := (X.image (fun x => x % q1)).filter
        (fun a => m ≤ (X.filter (fun j => j % q1 = a)).card) with hA1
  set A2 := (X.image (fun x => x % q2)).filter
        (fun a => m ≤ (X.filter (fun j => j % q2 = a)).card) with hA2
  have h1 : T.card ≤ (n / Nat.lcm q1 q2 + 1) * (T.image (fun x => (x % q1, x % q2))).card := by
    apply Finset.card_le_mul_card_image
    intro p hp
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hp
    refine le_trans (Finset.card_le_card ?_) (count_rich_fiber n (Nat.lcm q1 q2) (x0 % Nat.lcm q1 q2))
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxT, hxe⟩ := hx
    rw [Prod.mk.injEq] at hxe
    refine ⟨hX (Finset.mem_filter.mp hxT).1, ?_⟩
    exact Nat.mod_lcm hxe.1 hxe.2
  have h2 : T.image (fun x => (x % q1, x % q2)) ⊆ A1 ×ˢ A2 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    rw [hT, Finset.mem_filter] at hx
    rw [Finset.mem_product, hA1, hA2, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_image_of_mem _ hx.1, hx.2.1⟩, ⟨Finset.mem_image_of_mem _ hx.1, hx.2.2⟩⟩
  have h3 : (T.image (fun x => (x % q1, x % q2))).card ≤ A1.card * A2.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card h2
  have h4 : A1.card * m ≤ X.card := count_rich_classes X m q1
  have h5 : A2.card * m ≤ X.card := count_rich_classes X m q2
  calc T.card * (m * m)
      ≤ ((n / Nat.lcm q1 q2 + 1) * (A1.card * A2.card)) * (m * m) :=
        Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h3))
    _ = (n / Nat.lcm q1 q2 + 1) * ((A1.card * m) * (A2.card * m)) := by ring
    _ ≤ (n / Nat.lcm q1 q2 + 1) * (X.card * X.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h5)
    _ = X.card * X.card * (n / Nat.lcm q1 q2 + 1) := by ring

theorem count_rich_swap3 {α β : Type*} (s : Finset α) (t : Finset β) (f : α → α → β → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, f a b c = ∑ c ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, f a b c = ∑ a ∈ s, ∑ c ∈ t, ∑ b ∈ s, f a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c := Finset.sum_comm

theorem count_rich_cs (X : Finset ℕ) (Qs : Finset ℕ) (P : ℕ → ℕ → Prop)
    [∀ q, DecidablePred (P q)] :
    ((∑ q ∈ Qs, (X.filter (P q)).card : ℕ) : ℝ) ^ 2
      ≤ (X.card : ℝ) * ∑ q1 ∈ Qs, ∑ q2 ∈ Qs,
          ((X.filter (fun x => P q1 x ∧ P q2 x)).card : ℝ) := by
  have h1 : ((∑ q ∈ Qs, (X.filter (P q)).card : ℕ) : ℝ)
      = ∑ x ∈ X, ∑ q ∈ Qs, (if P q x then (1 : ℝ) else 0) := by
    push_cast
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.natCast_card_filter]
  have h2 : ∀ q1 q2, ((X.filter (fun x => P q1 x ∧ P q2 x)).card : ℝ)
      = ∑ x ∈ X, (if P q1 x then (1 : ℝ) else 0) * (if P q2 x then (1 : ℝ) else 0) := by
    intro q1 q2
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : P q1 x <;> by_cases h2 : P q2 x <;> simp [h1, h2]
  rw [h1]
  calc (∑ x ∈ X, ∑ q ∈ Qs, (if P q x then (1 : ℝ) else 0)) ^ 2
      ≤ (X.card : ℝ) * ∑ x ∈ X, (∑ q ∈ Qs, (if P q x then (1 : ℝ) else 0)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (X.card : ℝ) * ∑ q1 ∈ Qs, ∑ q2 ∈ Qs,
          ((X.filter (fun x => P q1 x ∧ P q2 x)).card : ℝ) := by
        congr 1
        simp_rw [h2]
        rw [count_rich_swap3]
        apply Finset.sum_congr rfl
        intro x _
        rw [sq, Finset.sum_mul_sum]

theorem count_rich_sqrt_step (D : ℕ) :
    2 * Real.sqrt (D : ℝ) + 1 / Real.sqrt ((D : ℝ) + 1) ≤ 2 * Real.sqrt ((D : ℝ) + 1) := by
  have hx : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  have hy : 0 < Real.sqrt ((D : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hx2 : Real.sqrt (D : ℝ) ^ 2 = D := Real.sq_sqrt (by positivity)
  have hy2 : Real.sqrt ((D : ℝ) + 1) ^ 2 = D + 1 := Real.sq_sqrt (by positivity)
  have h : 1 / Real.sqrt ((D : ℝ) + 1) ≤ 2 * Real.sqrt ((D : ℝ) + 1) - 2 * Real.sqrt (D : ℝ) := by
    rw [div_le_iff₀ hy]
    nlinarith [sq_nonneg (Real.sqrt ((D : ℝ) + 1) - Real.sqrt (D : ℝ))]
  linarith

theorem count_rich_F (e : ℕ) (he : 0 < e) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)
      ≤ 2 * Real.sqrt ((Q / e : ℕ) : ℝ) / Real.sqrt (e : ℝ) := by
  have hse : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast he)
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    by_cases hd : e ∣ Q + 1
    · rw [ite_eq_left hd]
      have h1 : (Q + 1) / e = Q / e + 1 := Nat.succ_div_of_dvd hd
      have h2 : ((Q + 1 : ℕ) : ℝ) = (e : ℝ) * (((Q / e : ℕ) : ℝ) + 1) := by
        have h3 := Nat.mul_div_cancel' hd
        rw [h1] at h3
        exact_mod_cast h3.symm
      rw [h1, h2, Real.sqrt_mul (by positivity)]
      push_cast
      have h4 := count_rich_sqrt_step (Q / e)
      have hy : 0 < Real.sqrt (((Q / e : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      calc ∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)
            + 1 / (Real.sqrt (e : ℝ) * Real.sqrt (((Q / e : ℕ) : ℝ) + 1))
          ≤ 2 * Real.sqrt ((Q / e : ℕ) : ℝ) / Real.sqrt (e : ℝ)
            + 1 / (Real.sqrt (e : ℝ) * Real.sqrt (((Q / e : ℕ) : ℝ) + 1)) := by linarith
        _ = (2 * Real.sqrt ((Q / e : ℕ) : ℝ) + 1 / Real.sqrt (((Q / e : ℕ) : ℝ) + 1))
              / Real.sqrt (e : ℝ) := by field_simp
        _ ≤ 2 * Real.sqrt (((Q / e : ℕ) : ℝ) + 1) / Real.sqrt (e : ℝ) :=
            div_le_div_of_nonneg_right h4 hse.le
    · rw [ite_eq_right hd, add_zero]
      refine ih.trans ?_
      have h5 : ((Q / e : ℕ) : ℝ) ≤ (((Q + 1) / e : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_div_right (Nat.le_succ Q)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h5) (by norm_num)) hse.le

theorem count_rich_T (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ e ∈ Finset.Icc 1 Q, 1 / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤ 3 - 2 / Real.sqrt (Q : ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => simp; norm_num
  | succ Q hQ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hx : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ0
    have hy : 0 < Real.sqrt ((Q : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hx2 : Real.sqrt (Q : ℝ) ^ 2 = Q := Real.sq_sqrt hQ0.le
    have hy2 : Real.sqrt ((Q : ℝ) + 1) ^ 2 = Q + 1 := Real.sq_sqrt (by positivity)
    have hxy : Real.sqrt (Q : ℝ) ≤ Real.sqrt ((Q : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    set x := Real.sqrt (Q : ℝ) with hxdef
    set y := Real.sqrt ((Q : ℝ) + 1) with hydef
    have key : 1 / (((Q : ℝ) + 1) * y) ≤ 2 / x - 2 / y := by
      have e1 : 2 / x - 2 / y = 2 / ((y + x) * x * y) := by
        field_simp
        nlinarith
      have e2 : ((Q : ℝ) + 1) * y = y ^ 2 * y := by rw [hy2]
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (y + x) * x ≤ 2 * y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hy.le]
    linarith

theorem count_rich_gcd_sum (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
        1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ) ≤ 12 * (Q : ℝ) := by
  have hterm : ∀ q1 ∈ Finset.Icc 1 Q, ∀ q2 ∈ Finset.Icc 1 Q,
      1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ)
        ≤ ∑ e ∈ Finset.Icc 1 Q, Real.sqrt (e : ℝ)
            * (if e ∣ q1 then 1 / Real.sqrt (q1 : ℝ) else 0)
            * (if e ∣ q2 then 1 / Real.sqrt (q2 : ℝ) else 0) := by
    intro q1 hq1 q2 hq2
    rw [Finset.mem_Icc] at hq1 hq2
    have hg : Nat.gcd q1 q2 ∈ Finset.Icc 1 Q := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.gcd_pos_of_pos_left _ (by omega),
        (Nat.gcd_le_left _ (by omega)).trans hq1.2⟩
    have hnn : ∀ e ∈ Finset.Icc 1 Q, 0 ≤ Real.sqrt (e : ℝ)
            * (if e ∣ q1 then 1 / Real.sqrt (q1 : ℝ) else 0)
            * (if e ∣ q2 then 1 / Real.sqrt (q2 : ℝ) else 0) := by
      intro e _
      split_ifs <;> positivity
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hg)
    rw [ite_eq_left (Nat.gcd_dvd_left q1 q2), ite_eq_left (Nat.gcd_dvd_right q1 q2)]
    have key : ((Nat.gcd q1 q2 : ℕ) : ℝ) * ((Nat.lcm q1 q2 : ℕ) : ℝ) = (q1 : ℝ) * (q2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm q1 q2
    have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hq1.1
    have hq2r : (0 : ℝ) < q2 := by exact_mod_cast hq2.1
    have hlr : (0 : ℝ) < ((Nat.lcm q1 q2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have hs1 : 0 < Real.sqrt (q1 : ℝ) := Real.sqrt_pos.mpr hq1r
    have hs2 : 0 < Real.sqrt (q2 : ℝ) := Real.sqrt_pos.mpr hq2r
    have hsl : 0 < Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hlr
    have hsq : Real.sqrt ((Nat.gcd q1 q2 : ℕ) : ℝ) * Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ)
        = Real.sqrt (q1 : ℝ) * Real.sqrt (q2 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), key, Real.sqrt_mul hq1r.le]
    rw [div_eq_iff hsl.ne']
    calc (1 : ℝ) = Real.sqrt (q1 : ℝ) * Real.sqrt (q2 : ℝ)
            * (1 / Real.sqrt (q1 : ℝ)) * (1 / Real.sqrt (q2 : ℝ)) := by
          field_simp
      _ = Real.sqrt ((Nat.gcd q1 q2 : ℕ) : ℝ) * (1 / Real.sqrt (q1 : ℝ))
            * (1 / Real.sqrt (q2 : ℝ)) * Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ) := by
          rw [← hsq]; ring
  have hsq : ∀ e : ℕ, Real.sqrt (e : ℝ)
        * (∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)) ^ 2
      = ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q, Real.sqrt (e : ℝ)
            * (if e ∣ q1 then 1 / Real.sqrt (q1 : ℝ) else 0)
            * (if e ∣ q2 then 1 / Real.sqrt (q2 : ℝ) else 0) := by
    intro e
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q2 _
    ring
  have hF : ∀ e ∈ Finset.Icc 1 Q, Real.sqrt (e : ℝ)
        * (∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)) ^ 2
      ≤ 4 * (Q : ℝ) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
    intro e he
    rw [Finset.mem_Icc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he.1
    have hse : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he0
    have hse2 : Real.sqrt (e : ℝ) ^ 2 = e := Real.sq_sqrt he0.le
    have h0 : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro q _
      split_ifs <;> positivity
    have h1 := count_rich_F e he.1 Q
    have hD : (((Q / e : ℕ) : ℕ) : ℝ) ≤ (Q : ℝ) / e := Nat.cast_div_le
    have h2 : (∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)) ^ 2
        ≤ (2 * Real.sqrt ((Q / e : ℕ) : ℝ) / Real.sqrt (e : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have h3 : (2 * Real.sqrt ((Q / e : ℕ) : ℝ) / Real.sqrt (e : ℝ)) ^ 2
        = 4 * ((Q / e : ℕ) : ℝ) / e := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hse2]
      norm_num
    have h4 : 4 * (((Q / e : ℕ) : ℕ) : ℝ) / e ≤ 4 * ((Q : ℝ) / e) / e := by
      apply div_le_div_of_nonneg_right _ he0.le
      linarith
    have h5 : Real.sqrt (e : ℝ) * (4 * ((Q : ℝ) / e) / e)
        = 4 * (Q : ℝ) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
      field_simp
      rw [hse2]
    rw [← h5]
    apply mul_le_mul_of_nonneg_left _ hse.le
    linarith
  calc ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
          1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ)
      ≤ ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q, ∑ e ∈ Finset.Icc 1 Q,
          Real.sqrt (e : ℝ) * (if e ∣ q1 then 1 / Real.sqrt (q1 : ℝ) else 0)
            * (if e ∣ q2 then 1 / Real.sqrt (q2 : ℝ) else 0) :=
        Finset.sum_le_sum (fun q1 hq1 => Finset.sum_le_sum (fun q2 hq2 => hterm q1 hq1 q2 hq2))
    _ = ∑ e ∈ Finset.Icc 1 Q, Real.sqrt (e : ℝ)
          * (∑ q ∈ Finset.Icc 1 Q, (if e ∣ q then 1 / Real.sqrt (q : ℝ) else 0)) ^ 2 := by
        rw [count_rich_swap3]
        exact Finset.sum_congr rfl (fun e _ => (hsq e).symm)
    _ ≤ ∑ e ∈ Finset.Icc 1 Q, 4 * (Q : ℝ) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
        Finset.sum_le_sum hF
    _ = 4 * (Q : ℝ) * ∑ e ∈ Finset.Icc 1 Q, 1 / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (Q : ℝ) * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := count_rich_T Q hQ
        have h2 : 0 ≤ 2 / Real.sqrt (Q : ℝ) := by positivity
        linarith
    _ = 12 * (Q : ℝ) := by ring

theorem count_rich_pair_real (n m q1 q2 : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.range (n + 1))
    (hm : 0 < m) (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ((X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card : ℝ)
      ≤ ((X.card : ℝ) / m) ^ 2 + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n)
          * (1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ)) := by
  have h1 := count_rich_pair n m q1 q2 X hX
  have h2 : (X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card ≤ X.card :=
    Finset.card_filter_le _ _
  generalize (X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card = I at h1 h2 ⊢
  have hL : 0 < Nat.lcm q1 q2 := Nat.lcm_pos hq1 hq2
  generalize Nat.lcm q1 q2 = L at h1 hL ⊢
  generalize X.card = s at h1 h2 ⊢
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hMr : (0 : ℝ) < m := by exact_mod_cast hm
  have hS0 : (0 : ℝ) ≤ s := by positivity
  have hN0 : (0 : ℝ) ≤ n := by positivity
  have h2r : (I : ℝ) ≤ s := by exact_mod_cast h2
  have h1r : (I : ℝ) * ((m : ℝ) * m) ≤ (s : ℝ) * s * ((n : ℝ) / L + 1) := by
    have hdiv : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L := Nat.cast_div_le
    have h1' : (I : ℝ) * ((m : ℝ) * m) ≤ (s : ℝ) * s * (((n / L : ℕ) : ℝ) + 1) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hA : (I : ℝ) ≤ ((s : ℝ) / m) ^ 2 * ((n : ℝ) / L + 1) := by
    have e : ((s : ℝ) / m) ^ 2 * ((n : ℝ) / L + 1)
        = (s : ℝ) * s * ((n : ℝ) / L + 1) / ((m : ℝ) * m) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact h1r
  have hrhs0 : 0 ≤ (s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (1 / Real.sqrt (L : ℝ)) := by
    positivity
  have hA0 : 0 ≤ ((s : ℝ) / m) ^ 2 := by positivity
  suffices hsuff : (I : ℝ) - ((s : ℝ) / m) ^ 2
      ≤ (s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (1 / Real.sqrt (L : ℝ)) by linarith
  by_cases ht : (I : ℝ) - ((s : ℝ) / m) ^ 2 ≤ 0
  · linarith
  · have ht := not_le.mp ht
    have ht1 : (I : ℝ) - ((s : ℝ) / m) ^ 2 ≤ s := by linarith
    have ht2 : (I : ℝ) - ((s : ℝ) / m) ^ 2 ≤ ((s : ℝ) / m) ^ 2 * ((n : ℝ) / L) := by
      have : ((s : ℝ) / m) ^ 2 * ((n : ℝ) / L + 1)
          = ((s : ℝ) / m) ^ 2 * ((n : ℝ) / L) + ((s : ℝ) / m) ^ 2 := by ring
      linarith
    have e : ((s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (1 / Real.sqrt (L : ℝ))) ^ 2
        = (s : ℝ) * (((s : ℝ) / m) ^ 2 * ((n : ℝ) / L)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_div, inv_pow,
        Real.sq_sqrt hLr.le]
      field_simp
    have hsq : ((I : ℝ) - ((s : ℝ) / m) ^ 2) ^ 2
        ≤ ((s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (1 / Real.sqrt (L : ℝ))) ^ 2 := by
      rw [e, sq]
      exact mul_le_mul ht1 ht2 ht.le hS0
    exact (abs_le_of_sq_le_sq' hsq hrhs0).2

/-- REMAINING 4: the incidence bound. -/
theorem count_rich : CountProp := by
  intro n m Q X hX hm hQ
  have hcs := count_rich_cs X (Finset.Icc 1 Q)
    (fun q k => m ≤ (X.filter (fun j => j % q = k % q)).card)
  have hpair : ∀ q1 ∈ Finset.Icc 1 Q, ∀ q2 ∈ Finset.Icc 1 Q,
      ((X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card : ℝ)
      ≤ ((X.card : ℝ) / m) ^ 2 + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n)
          * (1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ)) := by
    intro q1 hq1 q2 hq2
    rw [Finset.mem_Icc] at hq1 hq2
    exact count_rich_pair_real n m q1 q2 X hX (by omega) (by omega) (by omega)
  have hG := count_rich_gcd_sum Q hQ
  have hsum : ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
      ((X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card : ℝ)
      ≤ (Q : ℝ) ^ 2 * ((X.card : ℝ) / m) ^ 2
        + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n) * (12 * (Q : ℝ)) := by
    calc ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
          ((X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
            m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card : ℝ)
        ≤ ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
            (((X.card : ℝ) / m) ^ 2 + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n)
              * (1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum (fun q1 hq1 => Finset.sum_le_sum (fun q2 hq2 => hpair q1 hq1 q2 hq2))
      _ = (Q : ℝ) ^ 2 * ((X.card : ℝ) / m) ^ 2
          + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n)
            * ∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
                1 / Real.sqrt ((Nat.lcm q1 q2 : ℕ) : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Q : ℝ) ^ 2 * ((X.card : ℝ) / m) ^ 2
          + (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n) * (12 * (Q : ℝ)) := by
          have : 0 ≤ (X.card : ℝ) / m * Real.sqrt ((X.card : ℝ) * n) := by positivity
          linarith [mul_le_mul_of_nonneg_left hG this]
  generalize (∑ q1 ∈ Finset.Icc 1 Q, ∑ q2 ∈ Finset.Icc 1 Q,
      ((X.filter (fun k => m ≤ (X.filter (fun j => j % q1 = k % q1)).card ∧
        m ≤ (X.filter (fun j => j % q2 = k % q2)).card)).card : ℝ)) = J at hcs hsum
  generalize ((∑ q ∈ Finset.Icc 1 Q,
        (X.filter (fun k => m ≤ (X.filter (fun j => j % q = k % q)).card)).card : ℕ) : ℝ)
      = W at hcs ⊢
  generalize X.card = s at hcs hsum ⊢
  have hS0 : (0 : ℝ) ≤ s := by positivity
  have hN0 : (0 : ℝ) ≤ n := by positivity
  have hM0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hu : ((s : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (s : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hv : ((s : ℝ) ^ (5 / 4 : ℝ)) ^ 2 = (s : ℝ) ^ 2 * Real.sqrt (s : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS0,
      ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_add_of_nonneg hS0 (by norm_num) (by norm_num)]
    norm_num
  have hw : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hu0 : 0 ≤ (s : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hS0 _
  have hv0 : 0 ≤ (s : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_nonneg hS0 _
  have hw0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
  generalize (s : ℝ) ^ (3 / 2 : ℝ) = u at hu hu0 ⊢
  generalize (s : ℝ) ^ (5 / 4 : ℝ) = v at hv hv0 ⊢
  generalize (n : ℝ) ^ (1 / 4 : ℝ) = w at hw hw0 ⊢
  have ha0 : 0 ≤ (Q : ℝ) * u / m := by positivity
  have hb0 : 0 ≤ 4 * Real.sqrt (Q : ℝ) * v * w / Real.sqrt (m : ℝ) := by positivity
  have ha2 : ((Q : ℝ) * u / m) ^ 2 = (s : ℝ) * ((Q : ℝ) ^ 2 * ((s : ℝ) / m) ^ 2) := by
    rw [div_pow, mul_pow, hu]
    field_simp
  have hb2 : (4 * Real.sqrt (Q : ℝ) * v * w / Real.sqrt (m : ℝ)) ^ 2
      = (s : ℝ) * ((s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (16 * (Q : ℝ))) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hv, hw, Real.sq_sqrt hQ0.le, Real.sq_sqrt hM0.le,
      Real.sqrt_mul hS0]
    field_simp
    ring
  have hWsq : W ^ 2 ≤ ((Q : ℝ) * u / m + 4 * Real.sqrt (Q : ℝ) * v * w / Real.sqrt (m : ℝ)) ^ 2 := by
    have h1 : W ^ 2 ≤ (s : ℝ) * ((Q : ℝ) ^ 2 * ((s : ℝ) / m) ^ 2
        + (s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (12 * (Q : ℝ))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsum hS0)
    have h2 : (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) / m * Real.sqrt ((s : ℝ) * n) * (Q : ℝ)) := by
      positivity
    have h3 : 0 ≤ (Q : ℝ) * u / m * (4 * Real.sqrt (Q : ℝ) * v * w / Real.sqrt (m : ℝ)) :=
      mul_nonneg ha0 hb0
    nlinarith
  have hfin := (abs_le_of_sq_le_sq' hWsq (add_nonneg ha0 hb0)).2
  linarith

-- ===== end of lemma 4 block =====

theorem round_assembly_geom (ρ x c : ℝ) (hρ : 1 < ρ) (hx : 0 < x) (hc : 0 ≤ c) (a : ℕ → ℝ)
    (h1 : ∀ e, x * ρ ^ e ≤ 1 → a e ≤ c * (x * ρ ^ e))
    (h2 : ∀ e, 1 < x * ρ ^ e → a e * (x * ρ ^ e) ≤ c) (E : ℕ) :
    ∑ e ∈ Finset.range E, a e ≤ c * (2 * (1 + ρ) / (ρ - 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have key : ∀ e, a e ≤ c * (2 * (1 + ρ) / (ρ - 1)) *
      (x * ρ ^ (e + 1) / (1 + x * ρ ^ (e + 1)) - x * ρ ^ e / (1 + x * ρ ^ e)) := by
    intro e
    have hu0 : 0 < x * ρ ^ e := by positivity
    have e1 : x * ρ ^ (e + 1) = ρ * (x * ρ ^ e) := by rw [pow_succ]; ring
    rw [e1]
    have h1e := h1 e
    have h2e := h2 e
    generalize x * ρ ^ e = u at hu0 h1e h2e ⊢
    have e2 : c * (2 * (1 + ρ) / (ρ - 1)) * (ρ * u / (1 + ρ * u) - u / (1 + u))
        = c * (2 * (1 + ρ)) * u / ((1 + u) * (1 + ρ * u)) := by
      field_simp
      ring
    rw [e2, le_div_iff₀ (by positivity)]
    rcases le_or_gt u 1 with h | h
    · have h3 := h1e h
      have hP : (1 + u) * (1 + ρ * u) ≤ 2 * (1 + ρ) := by
        apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by norm_num)
      calc a e * ((1 + u) * (1 + ρ * u)) ≤ c * u * ((1 + u) * (1 + ρ * u)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ c * u * (2 * (1 + ρ)) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = c * (2 * (1 + ρ)) * u := by ring
    · have h3 := h2e h
      have hP : (1 + u) * (1 + ρ * u) / u ≤ 2 * (1 + ρ) * u := by
        rw [div_le_iff₀ hu0]
        have h4 : (1 + u) * (1 + ρ * u) ≤ (2 * u) * ((1 + ρ) * u) := by
          apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
        linarith
      calc a e * ((1 + u) * (1 + ρ * u)) = (a e * u) * ((1 + u) * (1 + ρ * u) / u) := by
            field_simp
        _ ≤ c * ((1 + u) * (1 + ρ * u) / u) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ c * (2 * (1 + ρ) * u) := mul_le_mul_of_nonneg_left hP hc
        _ = c * (2 * (1 + ρ)) * u := by ring
  have hc' : 0 ≤ c * (2 * (1 + ρ) / (ρ - 1)) := by positivity
  calc ∑ e ∈ Finset.range E, a e
      ≤ ∑ e ∈ Finset.range E, c * (2 * (1 + ρ) / (ρ - 1)) *
        (x * ρ ^ (e + 1) / (1 + x * ρ ^ (e + 1)) - x * ρ ^ e / (1 + x * ρ ^ e)) :=
        Finset.sum_le_sum (fun e _ => key e)
    _ = c * (2 * (1 + ρ) / (ρ - 1)) *
        (x * ρ ^ E / (1 + x * ρ ^ E) - x * ρ ^ 0 / (1 + x * ρ ^ 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun e => x * ρ ^ e / (1 + x * ρ ^ e))]
    _ ≤ c * (2 * (1 + ρ) / (ρ - 1)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hc'
        have h5 : x * ρ ^ E / (1 + x * ρ ^ E) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have h6 : 0 ≤ x * ρ ^ 0 / (1 + x * ρ ^ 0) := by positivity
        linarith
    _ = c * (2 * (1 + ρ) / (ρ - 1)) := by ring

theorem round_assembly_rho : ∃ ρ : ℝ, ρ ^ 4 = 2 ∧ (118 / 100 : ℝ) ≤ ρ ∧ ρ ≤ 12 / 10 := by
  refine ⟨Real.sqrt (Real.sqrt 2), ?_, ?_, ?_⟩
  · have h1 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 := by rw [h1, h2]
  · rw [Real.le_sqrt' (by norm_num), Real.le_sqrt' (by positivity)]
    norm_num
  · rw [Real.sqrt_le_left (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num

theorem round_assembly_rpow8 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 8 : ℝ)) ^ 8 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem round_assembly_rpowk (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (y : ℝ) (hy : y = (k : ℝ) / 8) :
    x ^ y = (x ^ (1 / 8 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hy]
  congr 1
  ring

theorem round_assembly_span (n q r : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n + 1)) (hne : S.Nonempty) (hr : ∀ k ∈ S, k % q = r) :
    ∃ a L : ℕ, a + (L - 1) * q ≤ n ∧ 1 ≤ L ∧
      S.card ≤ ((Finset.range L).filter (fun j => a + j * q ∈ S)).card := by
  classical
  have haS : S.min' hne ∈ S := S.min'_mem hne
  have hbS : S.max' hne ∈ S := S.max'_mem hne
  have hmin : ∀ k ∈ S, S.min' hne ≤ k := fun k hk => S.min'_le k hk
  have hmax : ∀ k ∈ S, k ≤ S.max' hne := fun k hk => S.le_max' k hk
  generalize S.min' hne = a at haS hmin
  generalize S.max' hne = b at hbS hmax
  have hbn : b ≤ n := by
    have := Finset.mem_range.mp (hS hbS)
    omega
  have hdiv : ∀ k ∈ S, a + ((k - a) / q) * q = k := by
    intro k hk
    have h1 : a ≤ k := hmin k hk
    have h3 : q ∣ k - a := by
      apply (Nat.modEq_iff_dvd' h1).mp
      unfold Nat.ModEq
      rw [hr a haS, hr k hk]
    rw [Nat.div_mul_cancel h3]
    omega
  refine ⟨a, (b - a) / q + 1, ?_, Nat.le_add_left 1 _, ?_⟩
  · have := hdiv b hbS
    rw [Nat.add_sub_cancel, this]
    exact hbn
  · apply Finset.card_le_card_of_injOn (fun k => (k - a) / q)
    · intro k hk
      have hk' : k ∈ S := hk
      have h3 := hdiv k hk'
      have h2 := hmax k hk'
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by rw [h3]; exact hk'⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro k hk k' hk' hkk
      have h3 := hdiv k hk
      have h3' := hdiv k' hk'
      have hkk' : (k - a) / q = (k' - a) / q := hkk
      rw [← h3, ← h3', hkk']

theorem round_assembly_occ_gen (n q r : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n + 1)) (hr : ∀ k ∈ S, k % q = r) (h2 : 2 ≤ S.card) :
    q * S.card ≤ 2 * n := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, L, h1, hL, h3⟩ := round_assembly_span n q r S hS hne hr
  have h4 : S.card ≤ L := h3.trans ((Finset.card_filter_le _ _).trans (by simp))
  have h5 : (L - 1) * q ≤ n := by omega
  have h6 : L ≤ 2 * (L - 1) := by omega
  calc q * S.card ≤ q * L := Nat.mul_le_mul_left _ h4
    _ ≤ q * (2 * (L - 1)) := Nat.mul_le_mul_left _ h6
    _ = 2 * ((L - 1) * q) := by ring
    _ ≤ 2 * n := by omega

theorem round_assembly_occ_prime {C₁ : ℝ} {N₁ : ℕ} (hC₁ : 0 < C₁) (hS₁ : SieveProp C₁ N₁)
    (n q r : ℕ) (S : Finset ℕ) (hn : N₁ ≤ n) (hn2 : 2 ≤ n) (hq : 0 < q)
    (hS : S ⊆ Finset.range (n + 1)) (hp : ∀ p ∈ S, Nat.Prime p)
    (hr : ∀ k ∈ S, k % q = r) (h2 : 2 ≤ S.card)
    (hν : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ)) :
    (q : ℝ) * (S.card : ℝ) * Real.sqrt (Real.log n) ≤ 2 * C₁ * n := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, L, h1, hL, h3⟩ := round_assembly_span n q r S hS hne hr
  have h4 : S.card ≤ L := h3.trans ((Finset.card_filter_le _ _).trans (by simp))
  have h5 : S.card ≤ ((Finset.range L).filter (fun j => Nat.Prime (a + j * q))).card := by
    refine h3.trans (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hp _ hj.2⟩
  have h4' : (S.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h4
  have h6 := hS₁ n hn a q L hq h1 (hν.trans h4')
  have h7 : (S.card : ℝ) ≤ C₁ * (L : ℝ) / Real.sqrt (Real.log n) :=
    le_trans (by exact_mod_cast h5) h6
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog
  rw [le_div_iff₀ hsq] at h7
  have h8 : q * L ≤ 2 * n := by
    have h5' : (L - 1) * q ≤ n := by omega
    have h6' : L ≤ 2 * (L - 1) := by omega
    calc q * L ≤ q * (2 * (L - 1)) := Nat.mul_le_mul_left _ h6'
      _ = 2 * ((L - 1) * q) := by ring
      _ ≤ 2 * n := by omega
  have h8' : (q : ℝ) * (L : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h8
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (q : ℝ) * (S.card : ℝ) * Real.sqrt (Real.log n)
      = (q : ℝ) * ((S.card : ℝ) * Real.sqrt (Real.log n)) := by ring
    _ ≤ (q : ℝ) * (C₁ * (L : ℝ)) := mul_le_mul_of_nonneg_left h7 hq0
    _ = C₁ * ((q : ℝ) * (L : ℝ)) := by ring
    _ ≤ C₁ * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left h8' hC₁.le
    _ = 2 * C₁ * n := by ring

/-- residue class of `k` modulo `q` inside `V` -/
def round_assembly_cls (V : Finset ℕ) (q k : ℕ) : Finset ℕ := V.filter (fun j => j % q = k % q)

/-- the level-`e` block of the class of `k` that contains `k` -/
def round_assembly_bk (V : Finset ℕ) (q e k : ℕ) : Finset ℕ :=
  blk (round_assembly_cls V q k) e (rk (round_assembly_cls V q k) k / 2 ^ e)

/-- points of `V` whose class modulo `q` holds at least `m` points -/
def round_assembly_W (V : Finset ℕ) (q m : ℕ) : Finset ℕ :=
  V.filter (fun k => m ≤ (V.filter (fun j => j % q = k % q)).card)

/-- full level-`e` blocks of classes modulo `q` -/
def round_assembly_G (V : Finset ℕ) (q e : ℕ) : Finset (Finset ℕ) :=
  ((round_assembly_W V q (2 ^ e)).image (round_assembly_bk V q e)).filter
    (fun S => S.card = 2 ^ e)

theorem round_assembly_bk_eq (V : Finset ℕ) (q e k k₀ : ℕ)
    (hk : k ∈ round_assembly_bk V q e k₀) :
    k ∈ V ∧ k % q = k₀ % q ∧ round_assembly_bk V q e k = round_assembly_bk V q e k₀ := by
  unfold round_assembly_bk blk at hk
  rw [Finset.mem_filter] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk3 : k ∈ V ∧ k % q = k₀ % q := by
    unfold round_assembly_cls at hk1
    exact Finset.mem_filter.mp hk1
  have hcls : round_assembly_cls V q k = round_assembly_cls V q k₀ := by
    unfold round_assembly_cls
    rw [hk3.2]
  refine ⟨hk3.1, hk3.2, ?_⟩
  unfold round_assembly_bk
  rw [hcls, hk2]

theorem round_assembly_G_card (V : Finset ℕ) (q e : ℕ) :
    2 ^ e * (round_assembly_G V q e).card ≤ (round_assembly_W V q (2 ^ e)).card := by
  classical
  refine (Finset.mul_card_image_le_card_of_maps_to
    (s := (round_assembly_W V q (2 ^ e)).filter
      (fun k => round_assembly_bk V q e k ∈ round_assembly_G V q e))
    (t := round_assembly_G V q e) (f := round_assembly_bk V q e)
    (fun k hk => (Finset.mem_filter.mp hk).2) (2 ^ e) ?_).trans (Finset.card_filter_le _ _)
  intro S hS
  have hS' := hS
  unfold round_assembly_G at hS'
  rw [Finset.mem_filter, Finset.mem_image] at hS'
  obtain ⟨⟨k₀, hk₀, rfl⟩, hcard⟩ := hS'
  refine hcard.symm.le.trans (Finset.card_le_card ?_)
  intro k hk
  obtain ⟨hkV, hkq, hkeq⟩ := round_assembly_bk_eq V q e k k₀ hk
  rw [Finset.mem_filter, Finset.mem_filter]
  refine ⟨⟨?_, ?_⟩, hkeq⟩
  · unfold round_assembly_W at hk₀ ⊢
    rw [Finset.mem_filter] at hk₀ ⊢
    refine ⟨hkV, ?_⟩
    rw [hkq]
    exact hk₀.2
  · rw [hkeq]
    exact hS

theorem round_assembly_G_mem (V : Finset ℕ) (q r e j : ℕ) (S : Finset ℕ)
    (hfull : (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q = r)).card)
    (hS : S = blk (V.filter (fun k => k % q = r)) e j) (hcard : S.card = 2 ^ e) :
    S ∈ round_assembly_G V q e := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨k₀, hk₀⟩ := hne
  have hk₀' := hk₀
  rw [hS] at hk₀'
  unfold blk at hk₀'
  rw [Finset.mem_filter, Finset.mem_filter] at hk₀'
  obtain ⟨⟨hkV, hkr⟩, hkj⟩ := hk₀'
  have hcls : round_assembly_cls V q k₀ = V.filter (fun k => k % q = r) := by
    unfold round_assembly_cls
    rw [hkr]
  unfold round_assembly_G
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨k₀, ?_, ?_⟩, hcard⟩
  · unfold round_assembly_W
    rw [Finset.mem_filter]
    refine ⟨hkV, ?_⟩
    rw [hkr]
    have : 2 ^ e ≤ (j + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · unfold round_assembly_bk
    rw [hcls, hkj, hS]

theorem round_assembly_GG_card (V : Finset ℕ) (Q e : ℕ) :
    2 ^ e * ((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G V q e)).card
      ≤ ∑ q ∈ Finset.Icc 1 Q,
        (V.filter (fun k => 2 ^ e ≤ (V.filter (fun j => j % q = k % q)).card)).card := by
  calc 2 ^ e * ((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G V q e)).card
      ≤ 2 ^ e * ∑ q ∈ Finset.Icc 1 Q, (round_assembly_G V q e).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ q ∈ Finset.Icc 1 Q, 2 ^ e * (round_assembly_G V q e).card := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun q _ => round_assembly_G_card V q e)

theorem round_assembly_level (hW : CountProp) (n e Q : ℕ) (V : Finset ℕ)
    (hV : V ⊆ Finset.range (n + 1)) (he : 2 ≤ 2 ^ e) (hQ : 1 ≤ Q) :
    (2 : ℝ) ^ e * (((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G V q e)).card : ℝ)
      ≤ (V.card : ℝ) + (Q : ℝ) * (V.card : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ e
        + 4 * Real.sqrt (Q : ℝ) * (V.card : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          / Real.sqrt ((2 : ℝ) ^ e) := by
  have h := hW n (2 ^ e) Q V hV he hQ
  have h2 := round_assembly_GG_card V Q e
  have h3 : (((2 ^ e * ((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G V q e)).card : ℕ)) : ℝ)
      ≤ ((∑ q ∈ Finset.Icc 1 Q,
        (V.filter (fun k => 2 ^ e ≤ (V.filter (fun j => j % q = k % q)).card)).card : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h4 := h3.trans h
  push_cast at h4
  exact h4

theorem round_assembly_arith (a b d m Q N : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d)
    (hd1 : d ≤ 1) (hba : b ≤ 2 * a) (hm : 0 < m) (hQ : 0 ≤ Q)
    (hQm : Q * m ≤ 2 * d ^ 8 * a ^ 8)
    (hN : m * N ≤ 2 * (b ^ 8 + Q * b ^ 12 / m + 4 * Real.sqrt Q * b ^ 10 * a ^ 2 / Real.sqrt m)) :
    N ≤ b ^ 8 * (2 / m + 8 * (a ^ 3 * d ^ 2 * b) ^ 3 / m ^ 3
      + 12 * (a ^ 3 * d ^ 2 * b) ^ 2 / m ^ 2) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hdb : d ^ 2 * b ≤ 2 * a := by
    have h1 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
    calc d ^ 2 * b ≤ 1 * b := mul_le_mul_of_nonneg_right h1 hb
      _ ≤ 2 * a := by linarith
  have hsq : Real.sqrt Q * Real.sqrt m ≤ 3 / 2 * d ^ 4 * a ^ 4 := by
    rw [← Real.sqrt_mul hQ, Real.sqrt_le_left (by positivity)]
    have h1 : 0 ≤ d ^ 8 * a ^ 8 := by positivity
    calc Q * m ≤ 2 * d ^ 8 * a ^ 8 := hQm
      _ ≤ (3 / 2 * d ^ 4 * a ^ 4) ^ 2 := by ring_nf; nlinarith
  have t1 : Q * b ^ 12 / m ≤ 4 * a ^ 9 * d ^ 6 * b ^ 11 / m ^ 2 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    have h2 : (Q * m) * (b ^ 12 * m) ≤ (2 * d ^ 8 * a ^ 8) * (b ^ 12 * m) :=
      mul_le_mul_of_nonneg_right hQm (by positivity)
    have h4 : (d ^ 2 * b) * (2 * d ^ 6 * a ^ 8 * b ^ 11 * m)
        ≤ (2 * a) * (2 * d ^ 6 * a ^ 8 * b ^ 11 * m) :=
      mul_le_mul_of_nonneg_right hdb (by positivity)
    nlinarith
  have t2 : 4 * Real.sqrt Q * b ^ 10 * a ^ 2 / Real.sqrt m ≤ 6 * a ^ 6 * d ^ 4 * b ^ 10 / m := by
    rw [div_le_div_iff₀ hsm hm]
    have h2 : (Real.sqrt Q * Real.sqrt m) * (4 * b ^ 10 * a ^ 2 * Real.sqrt m)
        ≤ (3 / 2 * d ^ 4 * a ^ 4) * (4 * b ^ 10 * a ^ 2 * Real.sqrt m) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    calc 4 * Real.sqrt Q * b ^ 10 * a ^ 2 * m
        = 4 * Real.sqrt Q * b ^ 10 * a ^ 2 * (Real.sqrt m * Real.sqrt m) := by rw [hsmm]
      _ = (Real.sqrt Q * Real.sqrt m) * (4 * b ^ 10 * a ^ 2 * Real.sqrt m) := by ring
      _ ≤ (3 / 2 * d ^ 4 * a ^ 4) * (4 * b ^ 10 * a ^ 2 * Real.sqrt m) := h2
      _ = 6 * a ^ 6 * d ^ 4 * b ^ 10 * Real.sqrt m := by ring
  have e1 : m * (b ^ 8 * (2 / m + 8 * (a ^ 3 * d ^ 2 * b) ^ 3 / m ^ 3
      + 12 * (a ^ 3 * d ^ 2 * b) ^ 2 / m ^ 2))
      = 2 * (b ^ 8 + 4 * a ^ 9 * d ^ 6 * b ^ 11 / m ^ 2 + 6 * a ^ 6 * d ^ 4 * b ^ 10 / m) := by
    field_simp
    ring
  have key : m * N ≤ m * (b ^ 8 * (2 / m + 8 * (a ^ 3 * d ^ 2 * b) ^ 3 / m ^ 3
      + 12 * (a ^ 3 * d ^ 2 * b) ^ 2 / m ^ 2)) := by
    rw [e1]
    linarith
  exact le_of_mul_le_mul_left key hm

theorem round_assembly_gcost_exp (K A u : ℝ) (hA : 3 ≤ A) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < 3 * Real.sqrt (Real.log (A / u ^ 16)) ∧
    gcost K (3 * Real.sqrt (Real.log (A / u ^ 16))) = K * (u ^ 16 / A) ∧
    Real.sqrt (Real.log (A / u ^ 16)) ≤ (Real.log A + 16) / u := by
  have hA0 : 0 < A := by linarith
  have hu16 : 0 < u ^ 16 := by positivity
  have hu16' : u ^ 16 ≤ 1 := pow_le_one₀ hu.le hu1
  have hy : 3 ≤ A / u ^ 16 := by
    rw [le_div_iff₀ hu16]
    nlinarith
  have hy0 : 0 < A / u ^ 16 := by positivity
  have hL : 1 ≤ Real.log (A / u ^ 16) := by
    rw [Real.le_log_iff_exp_le hy0]
    exact (Real.exp_one_lt_three.le).trans hy
  have hsq1 : 1 ≤ Real.sqrt (Real.log (A / u ^ 16)) := Real.one_le_sqrt.mpr hL
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨by positivity, ?_, ?_⟩
  · unfold gcost
    rw [ite_eq_left (by linarith)]
    have e1 : (3 * Real.sqrt (Real.log (A / u ^ 16))) ^ 2 = 9 * Real.log (A / u ^ 16) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      norm_num
    rw [e1]
    have e2 : -(9 * Real.log (A / u ^ 16)) / 9 = -Real.log (A / u ^ 16) := by ring
    rw [e2, Real.exp_neg, Real.exp_log hy0, inv_div]
  · have h1 : Real.sqrt (Real.log (A / u ^ 16)) ≤ Real.log (A / u ^ 16) := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : Real.log (A / u ^ 16) = Real.log A - 16 * Real.log u := by
      rw [Real.log_div hA0.ne' hu16.ne', Real.log_pow]
      norm_num
    have h3 : -Real.log u ≤ 1 / u - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
      rw [Real.log_inv] at this
      rw [one_div]
      exact this
    refine h1.trans ?_
    rw [h2, le_div_iff₀ hu]
    have h4 : (1 / u - 1) * u = 1 - u := by field_simp
    have h5 : -Real.log u * u ≤ (1 / u - 1) * u := mul_le_mul_of_nonneg_right h3 hu.le
    nlinarith

theorem round_assembly_gcost_log (K u : ℝ) (hK : 0 < K) (hu1 : 1 < u) :
    gcost K (1 / u ^ 4) ≤ K * (4 * u) := by
  have hu0 : 0 < u := by linarith
  have hu4 : 1 < u ^ 4 := one_lt_pow₀ hu1 (by norm_num)
  have h1 : 1 / u ^ 4 < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold gcost
  rw [ite_eq_right (not_le.mpr h1), one_div_one_div]
  apply mul_le_mul_of_nonneg_left _ hK.le
  have h2 : Real.log (2 + u ^ 4) ≤ Real.log (3 * u ^ 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (3 * u ^ 4) = Real.log 3 + 4 * Real.log u := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have h4 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h5 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  linarith

theorem round_assembly_cost_low (K A s N m μ M u : ℝ) (hK : 0 < K) (hA : 2750 * K ≤ A)
    (hA0 : 0 < A) (hs : 0 ≤ s) (hm : 1 ≤ m) (hM0 : 0 ≤ M)
    (hM : M ≤ μ) (hu : 0 < u) (hu1 : u ≤ 1) (hmu : m = μ * u ^ 4)
    (hN : N ≤ s * (2 / m + 8 * M ^ 3 / m ^ 3 + 12 * M ^ 2 / m ^ 2)) :
    N * (K * (u ^ 16 / A)) ≤ s / 125 * u := by
  have hm0 : 0 < m := by linarith
  have hu4 : 0 < u ^ 4 := by positivity
  set w : ℝ := M / m with hw
  have hw0 : 0 ≤ w := by positivity
  have hwu : w * u ^ 4 ≤ 1 := by
    rw [hw, div_mul_eq_mul_div, div_le_one hm0, hmu]
    exact mul_le_mul_of_nonneg_right hM hu4.le
  have e1 : 8 * M ^ 3 / m ^ 3 = 8 * w ^ 3 := by rw [hw]; field_simp
  have e2 : 12 * M ^ 2 / m ^ 2 = 12 * w ^ 2 := by rw [hw]; field_simp
  have h2m : 2 / m ≤ 2 := by
    rw [div_le_iff₀ hm0]; linarith
  rw [e1, e2] at hN
  have hwu0 : 0 ≤ w * u ^ 4 := by positivity
  have hp3 : (w * u ^ 4) ^ 3 ≤ 1 := pow_le_one₀ hwu0 hwu
  have hp2 : (w * u ^ 4) ^ 2 ≤ 1 := pow_le_one₀ hwu0 hwu
  have hu15 : u ^ 15 ≤ 1 := pow_le_one₀ hu.le hu1
  have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu.le hu1
  have hu7 : u ^ 7 ≤ 1 := pow_le_one₀ hu.le hu1
  have hu16 : u ^ 16 ≤ u := by
    calc u ^ 16 = u ^ 15 * u := by ring
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu15 hu.le
      _ = u := one_mul u
  have h3 : (2 / m + 8 * w ^ 3 + 12 * w ^ 2) * u ^ 16 ≤ 22 * u := by
    have a1 : 2 / m * u ^ 16 ≤ 2 * u := by
      calc 2 / m * u ^ 16 ≤ 2 * u ^ 16 := mul_le_mul_of_nonneg_right h2m (by positivity)
        _ ≤ 2 * u := by linarith
    have a2 : 8 * w ^ 3 * u ^ 16 ≤ 8 * u := by
      have e : 8 * w ^ 3 * u ^ 16 = 8 * ((w * u ^ 4) ^ 3 * u ^ 3 * u) := by ring
      rw [e]
      have h' : (w * u ^ 4) ^ 3 * u ^ 3 ≤ 1 := by
        calc (w * u ^ 4) ^ 3 * u ^ 3 ≤ 1 * 1 :=
              mul_le_mul hp3 hu3 (by positivity) (by norm_num)
          _ = 1 := by norm_num
      have h'' : (w * u ^ 4) ^ 3 * u ^ 3 * u ≤ 1 * u := mul_le_mul_of_nonneg_right h' hu.le
      linarith
    have a3 : 12 * w ^ 2 * u ^ 16 ≤ 12 * u := by
      have e : 12 * w ^ 2 * u ^ 16 = 12 * ((w * u ^ 4) ^ 2 * u ^ 7 * u) := by ring
      rw [e]
      have h' : (w * u ^ 4) ^ 2 * u ^ 7 ≤ 1 := by
        calc (w * u ^ 4) ^ 2 * u ^ 7 ≤ 1 * 1 :=
              mul_le_mul hp2 hu7 (by positivity) (by norm_num)
          _ = 1 := by norm_num
      have h'' : (w * u ^ 4) ^ 2 * u ^ 7 * u ≤ 1 * u := mul_le_mul_of_nonneg_right h' hu.le
      linarith
    have e3 : (2 / m + 8 * w ^ 3 + 12 * w ^ 2) * u ^ 16
        = 2 / m * u ^ 16 + 8 * w ^ 3 * u ^ 16 + 12 * w ^ 2 * u ^ 16 := by ring
    rw [e3]
    linarith
  have h4 : N * u ^ 16 ≤ s * (22 * u) := by
    calc N * u ^ 16 ≤ s * (2 / m + 8 * w ^ 3 + 12 * w ^ 2) * u ^ 16 :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = s * ((2 / m + 8 * w ^ 3 + 12 * w ^ 2) * u ^ 16) := by ring
      _ ≤ s * (22 * u) := mul_le_mul_of_nonneg_left h3 hs
  have h5 : N * (K * (u ^ 16 / A)) = (N * u ^ 16) * (K / A) := by ring
  rw [h5]
  have h6 : K / A ≤ 1 / 2750 := by
    rw [div_le_div_iff₀ hA0 (by norm_num)]
    linarith
  calc (N * u ^ 16) * (K / A) ≤ (s * (22 * u)) * (K / A) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ (s * (22 * u)) * (1 / 2750) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = s / 125 * u := by ring

theorem round_assembly_cost_high (K T₀ s N m μ M u g : ℝ) (hK : 0 < K)
    (hT : 11000 * K + 1 ≤ T₀) (hs : 0 ≤ s) (hN0 : 0 ≤ N) (hμ : T₀ ≤ μ) (hM0 : 0 ≤ M)
    (hM : T₀ * M ≤ μ) (hu1 : 1 < u) (hmu : m = μ * u ^ 4)
    (hN : N ≤ s * (2 / m + 8 * M ^ 3 / m ^ 3 + 12 * M ^ 2 / m ^ 2))
    (hg : g ≤ K * (4 * u)) :
    N * g * u ≤ s / 125 := by
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T₀ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu1.le
  have hm0 : 0 < m := by rw [hmu]; positivity
  set z : ℝ := 1 / (T₀ * u ^ 4) with hz
  have hz0 : 0 < z := by positivity
  have hT1 : 1 ≤ T₀ := by linarith
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le hT1 hu4
  set w : ℝ := M / m with hw
  have hw0 : 0 ≤ w := by positivity
  have hwz : w ≤ z := by
    rw [hw, hz, div_le_div_iff₀ hm0 (by positivity), hmu]
    have h' := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ u ^ 4)
    calc M * (T₀ * u ^ 4) = T₀ * M * u ^ 4 := by ring
      _ ≤ μ * u ^ 4 := h'
      _ = 1 * (μ * u ^ 4) := (one_mul _).symm
  have h2m : 2 / m ≤ 2 * z := by
    rw [hz, hmu, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ u ^ 4)
    linarith
  have e1 : 8 * M ^ 3 / m ^ 3 = 8 * w ^ 3 := by rw [hw]; field_simp
  have e2 : 12 * M ^ 2 / m ^ 2 = 12 * w ^ 2 := by rw [hw]; field_simp
  rw [e1, e2] at hN
  have hw1 : w ≤ 1 := hwz.trans hz1
  have hw3 : w ^ 3 ≤ z := by
    have h' : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
    have h'' : w ^ 3 ≤ w := by
      calc w ^ 3 = w * w ^ 2 := by ring
        _ ≤ w * 1 := mul_le_mul_of_nonneg_left h' hw0
        _ = w := mul_one w
    linarith
  have hw2 : w ^ 2 ≤ z := by
    have h'' : w ^ 2 ≤ w := by
      calc w ^ 2 = w * w := by ring
        _ ≤ w * 1 := mul_le_mul_of_nonneg_left hw1 hw0
        _ = w := mul_one w
    linarith
  have h3 : N ≤ s * (22 * z) := by
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ hs)
    linarith
  have h4 : N * g ≤ N * (K * (4 * u)) := mul_le_mul_of_nonneg_left hg hN0
  have h5 : z * u ^ 2 ≤ 1 / T₀ := by
    rw [hz, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hT0]
    have h' : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1.le (by norm_num)
    have h'' := mul_le_mul_of_nonneg_right h' hT0.le
    linarith
  have h6 : K / T₀ ≤ 1 / 11000 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]
    linarith
  calc N * g * u ≤ N * (K * (4 * u)) * u := mul_le_mul_of_nonneg_right h4 hu0.le
    _ = N * (4 * K * u ^ 2) := by ring
    _ ≤ s * (22 * z) * (4 * K * u ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 88 * s * K * (z * u ^ 2) := by ring
    _ ≤ 88 * s * K * (1 / T₀) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 88 * s * (K / T₀) := by ring
    _ ≤ 88 * s * (1 / 11000) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = s / 125 := by ring

theorem round_assembly_triv (ψ : ℕ → ℤ) (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1)
    (S : Finset ℕ) : |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ (S.card : ℝ) := by
  have h1 : |∑ k ∈ S, ψ k| ≤ ∑ k ∈ S, |ψ k| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ S, |ψ k| ≤ ∑ k ∈ S, (1 : ℤ) :=
    Finset.sum_le_sum (fun k _ => by rcases hψ k with h | h | h <;> simp [h])
  have h3 : |∑ k ∈ S, ψ k| ≤ (S.card : ℤ) := by simpa using h1.trans h2
  have h4 := (Int.cast_le (R := ℝ)).mpr h3
  simpa [Int.cast_abs] using h4

theorem round_assembly_two_le (n : ℕ) (hn : 256 ≤ n) : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha0 : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hn0 _
  by_contra hlt
  have h1 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 < 2 ^ 8 :=
    pow_lt_pow_left₀ (not_le.mp hlt) ha0 (by norm_num)
  rw [round_assembly_rpow8 _ hn0] at h1
  have h2 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- membership predicate of the block family -/
def round_assembly_P (ν : ℝ) (V S : Finset ℕ) : Prop :=
  ∃ e q r j : ℕ, ν ≤ (2 : ℝ) ^ e ∧ 0 < q ∧
    (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q = r)).card ∧
    S = blk (V.filter (fun k => k % q = r)) e j

theorem round_assembly_P_unpack (hD : DyadicProp) (ν : ℝ) (V S : Finset ℕ)
    (h : round_assembly_P ν V S) :
    ∃ e q r j : ℕ, ν ≤ (2 : ℝ) ^ e ∧ 0 < q ∧
      (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q = r)).card ∧
      S = blk (V.filter (fun k => k % q = r)) e j ∧ S.card = 2 ^ e ∧
      Nat.log 2 S.card = e ∧ S ⊆ V ∧ (∀ k ∈ S, k % q = r) := by
  obtain ⟨e, q, r, j, h1, h2, h3, h4⟩ := h
  have h5 : S.card = 2 ^ e := by
    rw [h4]
    exact hD.1 _ e j h3
  refine ⟨e, q, r, j, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · rw [h5]
    exact Nat.log_pow (by norm_num) e
  · rw [h4]
    unfold blk
    exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro k hk
    rw [h4] at hk
    unfold blk at hk
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2

theorem round_assembly_level_count (hD : DyadicProp) (hW : CountProp) (n : ℕ)
    (X Y : Finset ℕ) (ε₀ : ℝ) (hn : 256 ≤ n) (hYX : Y ⊆ X) (hXr : X ⊆ Finset.range (n + 1))
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
      (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * ε₀ * n)
    (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, round_assembly_P ((n : ℝ) ^ (1 / 8 : ℝ)) X S ∨
      round_assembly_P ((n : ℝ) ^ (1 / 8 : ℝ)) Y S) (e : ℕ) :
    ((F.filter (fun S => Nat.log 2 S.card = e)).card : ℝ) ≤
      (X.card : ℝ) * (2 / (2 : ℝ) ^ e
        + 8 * (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
            * (X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 3 / ((2 : ℝ) ^ e) ^ 3
        + 12 * (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
            * (X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / ((2 : ℝ) ^ e) ^ 2) := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have ha8 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = n := round_assembly_rpow8 _ hn0
  have hb8 : ((X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = X.card := round_assembly_rpow8 _ hs0
  have hd8 : (ε₀ ^ (1 / 8 : ℝ)) ^ 8 = ε₀ := round_assembly_rpow8 _ hε0.le
  have ha2 : 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := round_assembly_two_le n hn
  have hb0 : 0 ≤ (X.card : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hs0 _
  have hd0 : 0 < ε₀ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hd1 : ε₀ ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have e32 : (X.card : ℝ) ^ (3 / 2 : ℝ) = ((X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 12 :=
    round_assembly_rpowk _ hs0 12 _ (by norm_num)
  have e54 : (X.card : ℝ) ^ (5 / 4 : ℝ) = ((X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 10 :=
    round_assembly_rpowk _ hs0 10 _ (by norm_num)
  have e14 : (n : ℝ) ^ (1 / 4 : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
    round_assembly_rpowk _ hn0 2 _ (by norm_num)
  have hYc : (Y.card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_le_card hYX
  have hY0 : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  have hY32 : (Y.card : ℝ) ^ (3 / 2 : ℝ) ≤ ((X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 12 := by
    rw [← e32]
    exact Real.rpow_le_rpow hY0 hYc (by norm_num)
  have hY54 : (Y.card : ℝ) ^ (5 / 4 : ℝ) ≤ ((X.card : ℝ) ^ (1 / 8 : ℝ)) ^ 10 := by
    rw [← e54]
    exact Real.rpow_le_rpow hY0 hYc (by norm_num)
  have hsn : (X.card : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Finset.card_le_card hXr
    rw [Finset.card_range] at h1
    have h2 : (X.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  generalize (n : ℝ) ^ (1 / 8 : ℝ) = a at *
  generalize (X.card : ℝ) ^ (1 / 8 : ℝ) = b at *
  generalize ε₀ ^ (1 / 8 : ℝ) = d at *
  have hba : b ≤ 2 * a := by
    by_contra hlt
    have h1 : (2 * a) ^ 8 < b ^ 8 := pow_lt_pow_left₀ (not_le.mp hlt) (by linarith) (by norm_num)
    have h2 : (2 * a) ^ 8 = 256 * a ^ 8 := by ring
    have h3 : (0 : ℝ) ≤ a ^ 8 := by positivity
    linarith
  have hm0 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hrhs : 0 ≤ (X.card : ℝ) * (2 / (2 : ℝ) ^ e + 8 * (a ^ 3 * d ^ 2 * b) ^ 3 / ((2 : ℝ) ^ e) ^ 3
      + 12 * (a ^ 3 * d ^ 2 * b) ^ 2 / ((2 : ℝ) ^ e) ^ 2) := by positivity
  rcases (F.filter (fun S => Nat.log 2 S.card = e)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    simpa using hrhs
  have hmem : ∀ S ∈ F.filter (fun S => Nat.log 2 S.card = e), a ≤ (2 : ℝ) ^ e ∧
      (S ∈ (Finset.Icc 1 (Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e))).biUnion
          (fun q => round_assembly_G X q e) ∨
       S ∈ (Finset.Icc 1 (Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e))).biUnion
          (fun q => round_assembly_G Y q e)) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hSF, hSe⟩ := hS
    have aux : ∀ V : Finset ℕ, V ⊆ X → round_assembly_P a V S →
        a ≤ (2 : ℝ) ^ e ∧ S ∈ (Finset.Icc 1 (Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e))).biUnion
          (fun q => round_assembly_G V q e) := by
      intro V hVX hP
      obtain ⟨e', q, r, j, h1, hq, hfull, hSeq, hcard, hlog, hSV, hres⟩ :=
        round_assembly_P_unpack hD a V S hP
      have hee : e' = e := by rw [← hlog, hSe]
      subst hee
      refine ⟨h1, ?_⟩
      have hcardR : (S.card : ℝ) = (2 : ℝ) ^ e' := by
        rw [hcard]
        push_cast
        rfl
      have h2 := hocc q r S hq (hSV.trans hVX) hres (by rw [hcardR]; exact h1)
      rw [hcardR] at h2
      have hqQ : q ≤ Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e') := by
        apply Nat.le_floor
        rw [le_div_iff₀ hm0]
        exact h2
      rw [Finset.mem_biUnion]
      exact ⟨q, Finset.mem_Icc.mpr ⟨hq, hqQ⟩,
        round_assembly_G_mem V q r e' j S hfull hSeq hcard⟩
    rcases hF S hSF with hP | hP
    · obtain ⟨h1, h2⟩ := aux X (Finset.Subset.refl _) hP
      exact ⟨h1, Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := aux Y hYX hP
      exact ⟨h1, Or.inr h2⟩
  have hQfl : ((Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e) : ℕ) : ℝ) * (2 : ℝ) ^ e
      ≤ 2 * d ^ 8 * a ^ 8 := by
    rw [hd8, ha8]
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * ε₀ * n / (2 : ℝ) ^ e by positivity)
    rwa [le_div_iff₀ hm0] at this
  generalize Nat.floor (2 * ε₀ * n / (2 : ℝ) ^ e) = Q at hmem hQfl
  obtain ⟨S₀, hS₀⟩ := hne
  have hae : a ≤ (2 : ℝ) ^ e := (hmem S₀ hS₀).1
  have hQ1 : 1 ≤ Q := by
    rcases (hmem S₀ hS₀).2 with h | h <;>
    · rw [Finset.mem_biUnion] at h
      obtain ⟨q, hq, _⟩ := h
      have := Finset.mem_Icc.mp hq
      omega
  have he2 : 2 ≤ 2 ^ e := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ e := ha2.trans hae
    exact_mod_cast this
  have hsub : F.filter (fun S => Nat.log 2 S.card = e) ⊆
      (Finset.Icc 1 Q).biUnion (fun q => round_assembly_G X q e) ∪
      (Finset.Icc 1 Q).biUnion (fun q => round_assembly_G Y q e) := by
    intro S hS
    rw [Finset.mem_union]
    exact (hmem S hS).2
  have hcard1 : ((F.filter (fun S => Nat.log 2 S.card = e)).card : ℝ) ≤
      (((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G X q e)).card : ℝ) +
      (((Finset.Icc 1 Q).biUnion (fun q => round_assembly_G Y q e)).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  have hX := round_assembly_level hW n e Q X hXr he2 hQ1
  have hY := round_assembly_level hW n e Q Y (hYX.trans hXr) he2 hQ1
  rw [e32, e54, e14] at hX
  rw [e14] at hY
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hYb : (Y.card : ℝ) + (Q : ℝ) * (Y.card : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ e
        + 4 * Real.sqrt (Q : ℝ) * (Y.card : ℝ) ^ (5 / 4 : ℝ) * a ^ 2 / Real.sqrt ((2 : ℝ) ^ e)
      ≤ b ^ 8 + (Q : ℝ) * b ^ 12 / (2 : ℝ) ^ e
        + 4 * Real.sqrt (Q : ℝ) * b ^ 10 * a ^ 2 / Real.sqrt ((2 : ℝ) ^ e) := by
    rw [hb8]
    gcongr
  have hN : (2 : ℝ) ^ e * ((F.filter (fun S => Nat.log 2 S.card = e)).card : ℝ)
      ≤ 2 * (b ^ 8 + (Q : ℝ) * b ^ 12 / (2 : ℝ) ^ e
        + 4 * Real.sqrt (Q : ℝ) * b ^ 10 * a ^ 2 / Real.sqrt ((2 : ℝ) ^ e)) := by
    have h1 := mul_le_mul_of_nonneg_left hcard1 hm0.le
    rw [← hb8] at hX
    linarith
  have hfin := round_assembly_arith a b d ((2 : ℝ) ^ e) Q _ (by linarith) hb0 hd0 hd1 hba hm0
    hQ0 hQfl hN
  rw [← hb8]
  exact hfin

theorem round_assembly_final_gen (n s : ℝ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    n ^ (1 / 8 : ℝ) + Real.sqrt ((n ^ (1 / 8 : ℝ)) ^ 3 * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2
        * s ^ (1 / 8 : ℝ))
      ≤ 2 * (n ^ (1 / 4 : ℝ) * (s / n) ^ (1 / 16 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < s := by linarith
  have ha1 : 1 ≤ n ^ (1 / 8 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hb1 : 1 ≤ s ^ (1 / 8 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have e14 : n ^ (1 / 4 : ℝ) = (n ^ (1 / 8 : ℝ)) ^ 2 :=
    round_assembly_rpowk _ hn0.le 2 _ (by norm_num)
  have e16 : ((s / n) ^ (1 / 16 : ℝ)) ^ 2 = s ^ (1 / 8 : ℝ) / n ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.div_rpow hs0.le hn0.le]
    norm_num
  have ht0 : 0 ≤ (s / n) ^ (1 / 16 : ℝ) := by positivity
  rw [Real.one_rpow, e14]
  generalize n ^ (1 / 8 : ℝ) = a at *
  generalize s ^ (1 / 8 : ℝ) = b at *
  generalize (s / n) ^ (1 / 16 : ℝ) = t at *
  have ha0 : 0 < a := by linarith
  have hG0 : 0 ≤ a ^ 2 * t := by positivity
  have hG2 : (a ^ 2 * t) ^ 2 = a ^ 3 * 1 ^ 2 * b := by
    rw [mul_pow, e16]
    field_simp
  rw [← hG2, Real.sqrt_sq hG0]
  have h1 : a ≤ a ^ 2 * t := by
    rw [← pow_le_pow_iff_left₀ ha0.le hG0 (two_ne_zero), hG2]
    have h2 : 1 ≤ a * b := by nlinarith
    have h3 : a ^ 2 * 1 ≤ a ^ 2 * (a * b) := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  linarith

theorem round_assembly_final_prime (n s ℓ C₁ : ℝ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) (hC : 0 < C₁) :
    n ^ (1 / 8 : ℝ) + Real.sqrt ((n ^ (1 / 8 : ℝ)) ^ 3
        * ((C₁ / Real.sqrt ℓ) ^ (1 / 8 : ℝ)) ^ 2 * s ^ (1 / 8 : ℝ))
      ≤ (1 + C₁ ^ (1 / 8 : ℝ))
        * (n ^ (1 / 4 : ℝ) / ℓ ^ (1 / 8 : ℝ) * (s * ℓ / n) ^ (1 / 16 : ℝ)) ∧
    n ^ (1 / 4 : ℝ) / ℓ ^ (1 / 8 : ℝ) * (s * ℓ / n) ^ (1 / 16 : ℝ)
      ≤ n ^ (1 / 4 : ℝ) * (s / n) ^ (1 / 16 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < s := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha1 : 1 ≤ n ^ (1 / 8 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hb1 : 1 ≤ s ^ (1 / 8 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have hg1 : 1 ≤ ℓ ^ (1 / 8 : ℝ) := Real.one_le_rpow hℓ (by norm_num)
  have hga : ℓ ^ (1 / 8 : ℝ) ≤ n ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hℓ0.le hℓn (by norm_num)
  have hc0 : 0 < C₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hC _
  have e14 : n ^ (1 / 4 : ℝ) = (n ^ (1 / 8 : ℝ)) ^ 2 :=
    round_assembly_rpowk _ hn0.le 2 _ (by norm_num)
  have e16 : ((s * ℓ / n) ^ (1 / 16 : ℝ)) ^ 2
      = s ^ (1 / 8 : ℝ) * ℓ ^ (1 / 8 : ℝ) / n ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.mul_rpow hs0.le hℓ0.le,
      ← Real.div_rpow (by positivity) hn0.le]
    norm_num
  have e16' : ((s / n) ^ (1 / 16 : ℝ)) ^ 2 = s ^ (1 / 8 : ℝ) / n ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.div_rpow hs0.le hn0.le]
    norm_num
  have ed : ((C₁ / Real.sqrt ℓ) ^ (1 / 8 : ℝ)) ^ 2
      = (C₁ ^ (1 / 8 : ℝ)) ^ 2 / ℓ ^ (1 / 8 : ℝ) := by
    rw [Real.div_rpow hC.le (Real.sqrt_nonneg _), div_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hℓ0.le]
    norm_num
  have ht0 : 0 ≤ (s * ℓ / n) ^ (1 / 16 : ℝ) := by positivity
  have ht0' : 0 ≤ (s / n) ^ (1 / 16 : ℝ) := by positivity
  rw [ed, e14]
  generalize n ^ (1 / 8 : ℝ) = a at *
  generalize s ^ (1 / 8 : ℝ) = b at *
  generalize ℓ ^ (1 / 8 : ℝ) = g at *
  generalize C₁ ^ (1 / 8 : ℝ) = c at *
  generalize (s * ℓ / n) ^ (1 / 16 : ℝ) = t at *
  generalize (s / n) ^ (1 / 16 : ℝ) = t' at *
  have ha0 : 0 < a := by linarith
  have hg0 : 0 < g := by linarith
  have hP0 : 0 ≤ a ^ 2 / g * t := by positivity
  have hP2 : (a ^ 2 / g * t) ^ 2 = a ^ 3 * b / g := by
    rw [mul_pow, e16]
    field_simp
  have hM : a ^ 3 * (c ^ 2 / g) * b = (c * (a ^ 2 / g * t)) ^ 2 := by
    rw [mul_pow, hP2]
    field_simp
  have hG0 : 0 ≤ a ^ 2 * t' := by positivity
  have hG2 : (a ^ 2 * t') ^ 2 = a ^ 3 * b := by
    rw [mul_pow, e16']
    field_simp
  rw [hM, Real.sqrt_sq (by positivity)]
  have h1 : a ≤ a ^ 2 / g * t := by
    rw [← pow_le_pow_iff_left₀ ha0.le hP0 (two_ne_zero), hP2, le_div_iff₀ hg0]
    have h2 : g ≤ a * b := hga.trans (le_mul_of_one_le_right ha0.le hb1)
    have h3 : a ^ 2 * g ≤ a ^ 2 * (a * b) := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  refine ⟨by linarith, ?_⟩
  rw [← pow_le_pow_iff_left₀ hP0 hG0 (two_ne_zero), hP2, hG2, div_le_iff₀ hg0]
  have h4 : 0 ≤ a ^ 3 * b := by positivity
  exact le_mul_of_one_le_right h4 hg1

/-- discrepancy-to-size ratio used at relative scale `v` -/
noncomputable def round_assembly_lam (A v : ℝ) : ℝ :=
  if v ≤ 1 then 3 * Real.sqrt (Real.log (A / v ^ 16)) else 1 / v ^ 4

theorem round_assembly_lam_low (K A v : ℝ) (hA : 3 ≤ A) (hv : 0 < v) (hv1 : v ≤ 1) :
    0 < round_assembly_lam A v ∧ gcost K (round_assembly_lam A v) = K * (v ^ 16 / A) ∧
      round_assembly_lam A v ≤ 3 * ((Real.log A + 16) / v) := by
  have h := round_assembly_gcost_exp K A v hA hv hv1
  unfold round_assembly_lam
  rw [ite_eq_left hv1]
  exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩

theorem round_assembly_lam_high (K A v : ℝ) (hK : 0 < K) (hv1 : 1 < v) :
    round_assembly_lam A v = 1 / v ^ 4 ∧ gcost K (round_assembly_lam A v) ≤ K * (4 * v) := by
  unfold round_assembly_lam
  rw [ite_eq_right (not_le.mpr hv1)]
  exact ⟨rfl, round_assembly_gcost_log K v hK hv1⟩

theorem round_assembly_lam_pos (A v : ℝ) (hA : 3 ≤ A) (hv : 0 < v) :
    0 < round_assembly_lam A v := by
  rcases le_or_gt v 1 with h | h
  · exact (round_assembly_lam_low 1 A v hA hv h).1
  · rw [(round_assembly_lam_high 1 A v one_pos h).1]
    positivity

theorem round_assembly_Dsum (ρ x μ A : ℝ) (hρ1 : 1 < ρ) (hgeom : 2 * (1 + ρ) / (ρ - 1) ≤ 25)
    (hx0 : 0 < x) (hμ0 : 0 < μ) (hA : 3 ≤ A)
    (hu4 : ∀ e : ℕ, (2 : ℝ) ^ e = μ * (x * ρ ^ e) ^ 4) (E : ℕ) :
    ∑ e ∈ Finset.range E, round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e)
      ≤ 25 * (3 * (Real.log A + 16) * Real.sqrt μ) := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hu0 : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => by positivity
  have hsq : ∀ e : ℕ, Real.sqrt ((2 : ℝ) ^ e) = Real.sqrt μ * (x * ρ ^ e) ^ 2 := by
    intro e
    rw [hu4 e, Real.sqrt_mul hμ0.le, show (x * ρ ^ e) ^ 4 = ((x * ρ ^ e) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  refine (round_assembly_geom ρ x (3 * (Real.log A + 16) * Real.sqrt μ) hρ1 hx0
    (by positivity) _ ?_ ?_ E).trans ?_
  · intro e he
    obtain ⟨_, _, h3⟩ := round_assembly_lam_low 1 A _ hA (hu0 e) he
    rw [hsq]
    have hv := hu0 e
    generalize x * ρ ^ e = v at h3 hv ⊢
    calc round_assembly_lam A v * (Real.sqrt μ * v ^ 2)
        ≤ 3 * ((Real.log A + 16) / v) * (Real.sqrt μ * v ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 3 * (Real.log A + 16) * Real.sqrt μ * v := by
          field_simp
  · intro e he
    obtain ⟨h1, _⟩ := round_assembly_lam_high 1 A _ one_pos he
    rw [hsq, h1]
    have hv := hu0 e
    generalize x * ρ ^ e = v at he hv ⊢
    have e1 : 1 / v ^ 4 * (Real.sqrt μ * v ^ 2) * v = Real.sqrt μ / v := by
      field_simp
    rw [e1]
    have h2 : Real.sqrt μ / v ≤ Real.sqrt μ := div_le_self hsμ.le he.le
    have h3 : 1 * Real.sqrt μ ≤ 3 * (Real.log A + 16) * Real.sqrt μ :=
      mul_le_mul_of_nonneg_right (by linarith) hsμ.le
    linarith
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hgeom (by positivity)

theorem round_assembly_smsum (a : ℝ) (ha0 : 0 < a) (E : ℕ) :
    ∑ e ∈ Finset.range E, (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) ≤ 6 * a := by
  refine (round_assembly_geom 2 (1 / a) a (by norm_num) (by positivity) ha0.le _
    ?_ ?_ E).trans ?_
  · intro e _
    have e1 : a * (1 / a * (2 : ℝ) ^ e) = (2 : ℝ) ^ e := by field_simp
    rw [e1]
    split_ifs
    · exact le_rfl
    · positivity
  · intro e he
    have h1 : a < (2 : ℝ) ^ e := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ ha0, one_mul] at he
      exact he
    rw [ite_eq_right (not_lt.mpr h1.le), zero_mul]
    exact ha0.le
  · have e6 : a * (2 * (1 + 2) / (2 - 1)) = 6 * a := by ring
    exact e6.le

theorem round_assembly_costsum (K A T₀ ρ x μ M s : ℝ) (hK : 0 < K) (hA : A = 2750 * K + 3)
    (hT : T₀ = 11000 * K + 1) (hρ1 : 1 < ρ) (hgeom : 2 * (1 + ρ) / (ρ - 1) ≤ 25)
    (hx0 : 0 < x) (hM0 : 0 ≤ M) (hμ : μ = T₀ * (M + 1)) (hs : 0 ≤ s)
    (hu4 : ∀ e : ℕ, (2 : ℝ) ^ e = μ * (x * ρ ^ e) ^ 4) (Nc : ℕ → ℝ) (hNc0 : ∀ e, 0 ≤ Nc e)
    (hNc : ∀ e, Nc e ≤ s * (2 / (2 : ℝ) ^ e + 8 * M ^ 3 / ((2 : ℝ) ^ e) ^ 3
      + 12 * M ^ 2 / ((2 : ℝ) ^ e) ^ 2)) (E : ℕ) :
    ∑ e ∈ Finset.range E, Nc e * gcost K (round_assembly_lam A (x * ρ ^ e)) ≤ s / 5 := by
  have hT1 : 1 ≤ T₀ := by rw [hT]; linarith
  have hA3 : 3 ≤ A := by rw [hA]; linarith
  have hμT : T₀ ≤ μ := by rw [hμ]; nlinarith
  have hMμ : T₀ * M ≤ μ := by rw [hμ]; nlinarith
  have hMμ' : M ≤ μ := by nlinarith
  have hu0 : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => by positivity
  refine (round_assembly_geom ρ x (s / 125) hρ1 hx0 (by positivity) _ ?_ ?_ E).trans ?_
  · intro e he
    obtain ⟨_, h2, _⟩ := round_assembly_lam_low K A _ hA3 (hu0 e) he
    rw [h2]
    exact round_assembly_cost_low K A s _ ((2 : ℝ) ^ e) μ M (x * ρ ^ e) hK
      (by rw [hA]; linarith) (by linarith) hs (one_le_pow₀ (by norm_num)) hM0 hMμ'
      (hu0 e) he (hu4 e) (hNc e)
  · intro e he
    obtain ⟨_, h2⟩ := round_assembly_lam_high K A _ hK he
    exact round_assembly_cost_high K T₀ s _ ((2 : ℝ) ^ e) μ M (x * ρ ^ e) _ hK
      (by rw [hT]) hs (hNc0 e) hμT hM0 hMμ he (hu4 e) (hNc e) h2
  · calc s / 125 * (2 * (1 + ρ) / (ρ - 1)) ≤ s / 125 * 25 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = s / 5 := by ring

theorem round_assembly_window (hD : DyadicProp) (n : ℕ) (a : ℝ) (Dl : ℕ → ℝ)
    (hDl0 : ∀ e, 0 ≤ Dl e) (ψ : ℕ → ℤ) (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1)
    (V : Finset ℕ) (hV : V.card ≤ n + 1)
    (hblk : ∀ q r e j : ℕ, 0 < q → a ≤ (2 : ℝ) ^ e →
      (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q = r)).card →
      |((∑ k ∈ blk (V.filter (fun k => k % q = r)) e j, ψ k : ℤ) : ℝ)| ≤ Dl e)
    (l h q r : ℕ) (hq : 0 < q) :
    |((∑ k ∈ V ∩ prog l h q r, ψ k : ℤ) : ℝ)|
      ≤ 2 * (∑ e ∈ Finset.range (n + 2), (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0)
        + ∑ e ∈ Finset.range (n + 2), Dl e) := by
  classical
  have hwin_eq : V ∩ prog l h q r = (V.filter (fun k => k % q = r)) ∩ Finset.Icc l h := by
    ext k
    simp only [prog, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
    tauto
  obtain ⟨T, hT1, hT2, hT3⟩ := hD.2 (V.filter (fun k => k % q = r)) l h
  rw [hwin_eq, hT3 ψ, Int.cast_sum]
  have hD1 := hD.1 (V.filter (fun k => k % q = r))
  have hZc : (V.filter (fun k => k % q = r)).card ≤ n + 1 :=
    (Finset.card_filter_le _ _).trans hV
  have hblk' := hblk q r
  generalize V.filter (fun k => k % q = r) = Z at hT1 hT2 hT3 hD1 hZc hblk' ⊢
  obtain ⟨sm, hsm⟩ : ∃ sm : ℕ → ℝ, ∀ e, sm e = if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0 :=
    ⟨fun e => if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0, fun e => rfl⟩
  have hsm0 : ∀ e, 0 ≤ sm e := by
    intro e
    rw [hsm]
    split_ifs <;> positivity
  have hblock : ∀ p ∈ T, |((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)| ≤ sm p.1 + Dl p.1 := by
    intro p hp
    have hfull := hT1 p hp
    have hcard := hD1 p.1 p.2 hfull
    by_cases hlt : (2 : ℝ) ^ p.1 < a
    · rw [hsm, ite_eq_left hlt]
      have h1 := round_assembly_triv ψ hψ (blk Z p.1 p.2)
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h1
      linarith [hDl0 p.1]
    · have h1 := hblk' p.1 p.2 hq (not_lt.mp hlt) hfull
      linarith [hsm0 p.1]
  have hTe : ∀ p ∈ T, p.1 ∈ Finset.range (n + 2) := by
    intro p hp
    have hfull := hT1 p hp
    have h1 : 2 ^ p.1 ≤ (p.2 + 1) * 2 ^ p.1 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : p.1 < 2 ^ p.1 := Nat.lt_two_pow_self
    rw [Finset.mem_range]
    omega
  have hfib : ∀ e ∈ Finset.range (n + 2),
      ∑ p ∈ T.filter (fun p => p.1 = e), (sm p.1 + Dl p.1) ≤ 2 * (sm e + Dl e) := by
    intro e _
    have h1 : ∑ p ∈ T.filter (fun p => p.1 = e), (sm p.1 + Dl p.1)
        = ((T.filter (fun p => p.1 = e)).card : ℝ) * (sm e + Dl e) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (by linarith [hsm0 e, hDl0 e])
    exact_mod_cast hT2 e
  calc |∑ p ∈ T, ((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)|
      ≤ ∑ p ∈ T, |((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, (sm p.1 + Dl p.1) := Finset.sum_le_sum hblock
    _ = ∑ e ∈ Finset.range (n + 2), ∑ p ∈ T.filter (fun p => p.1 = e), (sm p.1 + Dl p.1) :=
        (Finset.sum_fiberwise_of_maps_to hTe _).symm
    _ ≤ ∑ e ∈ Finset.range (n + 2), 2 * (sm e + Dl e) := Finset.sum_le_sum hfib
    _ = 2 * (∑ e ∈ Finset.range (n + 2), sm e + ∑ e ∈ Finset.range (n + 2), Dl e) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * (∑ e ∈ Finset.range (n + 2), (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0)
        + ∑ e ∈ Finset.range (n + 2), Dl e) := by
        rw [Finset.sum_congr rfl (fun e _ => hsm e)]

theorem round_assembly_fourth (μ : ℝ) (hμ0 : 0 < μ) : ∃ x : ℝ, 0 < x ∧ x ^ 4 = 1 / μ := by
  refine ⟨Real.sqrt (Real.sqrt (1 / μ)), by positivity, ?_⟩
  have h1 : Real.sqrt (Real.sqrt (1 / μ)) ^ 2 = Real.sqrt (1 / μ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (1 / μ) ^ 2 = 1 / μ := Real.sq_sqrt (by positivity)
  calc Real.sqrt (Real.sqrt (1 / μ)) ^ 4 = (Real.sqrt (Real.sqrt (1 / μ)) ^ 2) ^ 2 := by ring
    _ = 1 / μ := by rw [h1, h2]

theorem round_assembly_fin (a M T₀ cerr μ : ℝ) (ha : 1 ≤ a) (hM0 : 0 ≤ M) (hT0 : 0 < T₀)
    (hc : 0 ≤ cerr) (hμ : μ = T₀ * (M + 1)) :
    2 * (6 * a + 25 * (cerr * Real.sqrt μ))
      ≤ (12 + 50 * cerr * Real.sqrt T₀) * (a + Real.sqrt M) := by
  have h1 : Real.sqrt μ = Real.sqrt T₀ * Real.sqrt (M + 1) := by
    rw [hμ, Real.sqrt_mul hT0.le]
  have h2 : Real.sqrt (M + 1) ≤ Real.sqrt M + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hM0, Real.sqrt_nonneg M]
  have h3 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have h4 : 0 ≤ cerr * Real.sqrt T₀ := by positivity
  rw [h1]
  have h5 : cerr * (Real.sqrt T₀ * Real.sqrt (M + 1))
      ≤ cerr * Real.sqrt T₀ * (Real.sqrt M + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) hc
  have h6 : cerr * Real.sqrt T₀ * 1 ≤ cerr * Real.sqrt T₀ * a :=
    mul_le_mul_of_nonneg_left ha h4
  have e7 : (12 + 50 * cerr * Real.sqrt T₀) * (a + Real.sqrt M)
      = 12 * a + 12 * Real.sqrt M + 50 * (cerr * Real.sqrt T₀ * a)
        + 50 * (cerr * Real.sqrt T₀ * Real.sqrt M) := by ring
  have e8 : cerr * Real.sqrt T₀ * (Real.sqrt M + 1)
      = cerr * Real.sqrt T₀ * Real.sqrt M + cerr * Real.sqrt T₀ * 1 := by ring
  rw [e7]
  linarith

theorem round_assembly_main {K : ℝ} (hK : 0 < K) (hE : EntropyProp K) (hD : DyadicProp)
    (hW : CountProp) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (X Y : Finset ℕ) (ε₀ : ℝ), 256 ≤ n → Y ⊆ X →
      X ⊆ Finset.range (n + 1) → 0 < ε₀ → ε₀ ≤ 1 →
      (∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
          (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * ε₀ * n) →
      ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
        X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
        ∀ l h q r : ℕ, 0 < q →
          |((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
              * (X.card : ℝ) ^ (1 / 8 : ℝ))) ∧
          |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
              * (X.card : ℝ) ^ (1 / 8 : ℝ))) := by
  classical
  obtain ⟨ρ, hρ4, hρlo, _⟩ := round_assembly_rho
  have hρ1 : 1 < ρ := by linarith
  have hgeom : 2 * (1 + ρ) / (ρ - 1) ≤ 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = 11000 * K + 1 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2750 * K + 3 := ⟨_, rfl⟩
  obtain ⟨cerr, hcerr⟩ : ∃ cerr : ℝ, cerr = 3 * (Real.log A + 16) := ⟨_, rfl⟩
  have hT0 : 0 < T₀ := by rw [hT₀]; linarith
  have hA3 : 3 ≤ A := by rw [hAdef]; linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hcerr0 : 0 < cerr := by rw [hcerr]; linarith
  refine ⟨12 + 50 * cerr * Real.sqrt T₀, by positivity, ?_⟩
  intro n X Y ε₀ hn hYX hXr hε0 hε1 hocc
  have hlc := round_assembly_level_count hD hW n X Y ε₀ hn hYX hXr hε0 hε1 hocc
  have ha2 : 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := round_assembly_two_le n hn
  have hb0 : 0 ≤ (X.card : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hd0 : 0 < ε₀ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hM0 : 0 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
      * (X.card : ℝ) ^ (1 / 8 : ℝ) := by positivity
  generalize ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
      * (X.card : ℝ) ^ (1 / 8 : ℝ) = M at hlc hM0 ⊢
  generalize (n : ℝ) ^ (1 / 8 : ℝ) = a at hlc ha2 ⊢
  clear hocc hb0 hd0
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = T₀ * (M + 1) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨x, hx0, hx4⟩ := round_assembly_fourth μ hμ0
  have hu0 : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => by positivity
  have hu4 : ∀ e : ℕ, (2 : ℝ) ^ e = μ * (x * ρ ^ e) ^ 4 := by
    intro e
    rw [mul_pow, hx4, ← pow_mul, mul_comm e 4, pow_mul, hρ4]
    field_simp
  obtain ⟨Dl, hDl⟩ : ∃ Dl : ℕ → ℝ, ∀ e, Dl e
      = round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e) :=
    ⟨fun e => round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e), fun e => rfl⟩
  have hDl_pos : ∀ e, 0 < Dl e := fun e => by
    rw [hDl]
    exact mul_pos (round_assembly_lam_pos A _ hA3 (hu0 e)) (Real.sqrt_pos.mpr (by positivity))
  have hDsum : ∑ e ∈ Finset.range (n + 2), Dl e ≤ 25 * (cerr * Real.sqrt μ) := by
    rw [Finset.sum_congr rfl (fun e _ => hDl e), hcerr]
    exact round_assembly_Dsum ρ x μ A hρ1 hgeom hx0 hμ0 hA3 hu4 (n + 2)
  obtain ⟨F, hFmem⟩ : ∃ F : Finset (Finset ℕ), ∀ S, S ∈ F ↔
      S ⊆ X ∧ (round_assembly_P a X S ∨ round_assembly_P a Y S) :=
    ⟨X.powerset.filter (fun S => round_assembly_P a X S ∨ round_assembly_P a Y S),
      fun S => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hF : ∀ S ∈ F, round_assembly_P a X S ∨ round_assembly_P a Y S :=
    fun S hS => ((hFmem S).mp hS).2
  have hFinfo : ∀ S ∈ F, ∃ e : ℕ, S.card = 2 ^ e ∧ Nat.log 2 S.card = e := by
    intro S hS
    rcases hF S hS with hP | hP
    · obtain ⟨e, q, r, j, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
    · obtain ⟨e, q, r, j, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Finset ℕ → ℝ, ∀ S, D S = Dl (Nat.log 2 S.card) :=
    ⟨fun S => Dl (Nat.log 2 S.card), fun S => rfl⟩
  have hF1 : ∀ S ∈ F, S ⊆ X ∧ S.Nonempty ∧ 0 < D S := by
    intro S hS
    obtain ⟨e, h5, _⟩ := hFinfo S hS
    refine ⟨((hFmem S).mp hS).1, Finset.card_pos.mp (by rw [h5]; positivity), ?_⟩
    rw [hDdef]
    exact hDl_pos _
  have hcostS : ∀ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ))
      = gcost K (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card))) := by
    intro S hS
    obtain ⟨e, h5, h6⟩ := hFinfo S hS
    rw [hDdef, h6, hDl]
    have hc : (S.card : ℝ) = (2 : ℝ) ^ e := by rw [h5, Nat.cast_pow, Nat.cast_ofNat]
    rw [hc, mul_div_assoc, div_self (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
  have hcost : ∑ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 := by
    rw [Finset.sum_congr rfl hcostS]
    have hmaps : ∀ S ∈ F, Nat.log 2 S.card ∈ Finset.range (n + 2) := by
      intro S hS
      rw [Finset.mem_range]
      have h1 : Nat.log 2 S.card ≤ S.card := Nat.log_le_self 2 _
      have h2 : S.card ≤ X.card := Finset.card_le_card ((hFmem S).mp hS).1
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ Finset.range (n + 2),
        ∑ S ∈ F.filter (fun S => Nat.log 2 S.card = e),
          gcost K (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card)))
        = ((F.filter (fun S => Nat.log 2 S.card = e)).card : ℝ)
          * gcost K (round_assembly_lam A (x * ρ ^ e)) := by
      intro e _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
    rw [Finset.sum_congr rfl hfib]
    have hNc := hlc F hF
    exact round_assembly_costsum K A T₀ ρ x μ M (X.card) hK hAdef hT₀ hρ1 hgeom hx0 hM0 hμdef
      (Nat.cast_nonneg _) hu4 _ (fun e => Nat.cast_nonneg _) hNc (n + 2)
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4⟩ := hE X F D hF1 hcost
  refine ⟨ψ, hψ1, hψ2, hψ3, ?_⟩
  have hwin : ∀ V : Finset ℕ, V ⊆ X →
      (∀ S, round_assembly_P a V S → S ⊆ X → S ∈ F) → ∀ l h q r : ℕ, 0 < q →
      |((∑ k ∈ V ∩ prog l h q r, ψ k : ℤ) : ℝ)|
        ≤ (12 + 50 * cerr * Real.sqrt T₀) * (a + Real.sqrt M) := by
    intro V hVX hVF l h q r hq
    have h1 := round_assembly_window hD n a Dl (fun e => (hDl_pos e).le) ψ hψ1 V
      ((Finset.card_le_card hVX).trans hcardX) ?_ l h q r hq
    · refine h1.trans (le_trans ?_ (round_assembly_fin a M T₀ cerr μ (by linarith) hM0 hT0
        hcerr0.le hμdef))
      have h2 := round_assembly_smsum a (by linarith) (n + 2)
      linarith
    · intro q' r' e j hq' hae hfull
      have hP : round_assembly_P a V (blk (V.filter (fun k => k % q' = r')) e j) :=
        ⟨e, q', r', j, hae, hq', hfull, rfl⟩
      have hsubX : blk (V.filter (fun k => k % q' = r')) e j ⊆ X := by
        unfold blk
        exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hVX)
      have h1 := hψ4 _ (hVF _ hP hsubX)
      rw [hDdef, hD.1 _ e j hfull, Nat.log_pow (by norm_num)] at h1
      exact h1
  intro l h q r hq
  exact ⟨hwin X (Finset.Subset.refl _) (fun S hP hs => (hFmem S).mpr ⟨hs, Or.inl hP⟩)
      l h q r hq,
    hwin Y hYX (fun S hP hs => (hFmem S).mpr ⟨hs, Or.inr hP⟩) l h q r hq⟩

/-- REMAINING 5: one round, assembled from the four inputs above. -/
theorem round_assembly {K C₁ : ℝ} {N₁ : ℕ} (hK : 0 < K) (hE : EntropyProp K)
    (hC₁ : 0 < C₁) (hS : SieveProp C₁ N₁) (hD : DyadicProp) (hW : CountProp) :
    ∃ C c : ℝ, ∃ N : ℕ, 0 < C ∧ 0 < c ∧ RoundProp C c N := by
  classical
  obtain ⟨C₂, hC₂, hmain⟩ := round_assembly_main hK hE hD hW
  have hc0 : 0 < C₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hC₁ _
  refine ⟨C₂ * (2 + C₁ ^ (1 / 8 : ℝ)), 1 / 16,
    max (max 256 N₁) (Nat.ceil (Real.exp (C₁ ^ 2))), by positivity, by norm_num, ?_⟩
  intro n hn X Y hYX hXr
  have hn256 : 256 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnexp : Real.exp (C₁ ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn256
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlogC : C₁ ^ 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact hnexp
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 < Real.log n := by linarith
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · subst hX0
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun k hk => absurd rfl hk, by simp, ?_⟩
    intro l h q r _ _ _ _
    simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
    exact ⟨⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
  have hs1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hG0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by positivity
  have hP0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by positivity
  by_cases hpr : ∀ p ∈ X, Nat.Prime p
  · have hsl : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog0
    have hε0 : 0 < C₁ / Real.sqrt (Real.log n) := by positivity
    have hε1 : C₁ / Real.sqrt (Real.log n) ≤ 1 := by
      rw [div_le_one hsl]
      exact (Real.le_sqrt' hC₁).mpr hlogC
    have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
        (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) →
        (q : ℝ) * (S.card : ℝ) ≤ 2 * (C₁ / Real.sqrt (Real.log n)) * n := by
      intro q r S hq hSX hres hν
      have h2 : 2 ≤ S.card := by
        have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans hν
        exact_mod_cast this
      have h := round_assembly_occ_prime hC₁ hS n q r S hnN₁ (by omega) hq (hSX.trans hXr)
        (fun p hp => hpr p (hSX hp)) hres h2 hν
      rw [show 2 * (C₁ / Real.sqrt (Real.log n)) * (n : ℝ)
        = 2 * C₁ * n / Real.sqrt (Real.log n) by ring, le_div_iff₀ hsl]
      exact h
    obtain ⟨ψ, h1, h2, h3, h4⟩ := hmain n X Y _ hn256 hYX hXr hε0 hε1 hocc
    obtain ⟨hf1, hf2⟩ := round_assembly_final_prime n X.card (Real.log n) C₁ hn1 hs1 hlog1
      hlogn hC₁
    have key_p : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2
            * (X.card : ℝ) ^ (1 / 8 : ℝ))) := hz
        _ ≤ C₂ * ((1 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf1 hC₂.le
        _ ≤ C₂ * ((2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hP0) hC₂.le
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by ring
    have key_g : ∀ z : ℝ, z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := hz
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)) := by ring
        _ ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by ring
    refine ⟨ψ, h1, h2, h3, ?_⟩
    intro l h q r _ _ hq _
    obtain ⟨hx, hy⟩ := h4 l h q r hq
    exact ⟨⟨key_g _ (key_p _ hx), key_g _ (key_p _ hy)⟩, fun _ => ⟨key_p _ hx, key_p _ hy⟩⟩
  · have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
        (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * 1 * n := by
      intro q r S _ hSX hres hν
      have h2 : 2 ≤ S.card := by
        have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans hν
        exact_mod_cast this
      have h := round_assembly_occ_gen n q r S (hSX.trans hXr) hres h2
      have h' : (q : ℝ) * (S.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h
      linarith
    obtain ⟨ψ, h1, h2, h3, h4⟩ := hmain n X Y 1 hn256 hYX hXr one_pos le_rfl hocc
    have hf := round_assembly_final_gen n X.card hn1 hs1
    have key_g : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) := hz
        _ ≤ C₂ * (2 * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf hC₂.le
        _ = C₂ * (2 * 1) * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) := by
          ring
        _ ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC₂.le) hG0
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by ring
    refine ⟨ψ, h1, h2, h3, ?_⟩
    intro l h q r _ _ hq _
    obtain ⟨hx, hy⟩ := h4 l h q r hq
    exact ⟨⟨key_g _ hx, key_g _ hy⟩, fun hp => absurd hp hpr⟩

theorem cheb_card : ∃ N : ℕ, ChebProp N := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [Filter.eventually_atTop] at h
  obtain ⟨x₀, hx₀⟩ := h
  refine ⟨max (Nat.ceil x₀) 3, ?_⟩
  intro n hn X hX hp
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hx : x₀ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil x₀) (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have h1 := hx₀ n hx
  rw [Nat.floor_natCast] at h1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard : X.card ≤ Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro p hp'
    simp only [Finset.mem_filter]
    exact ⟨hX hp', hp p hp'⟩
  have h4 : Real.log 4 ≤ 3 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [e]; have := Real.log_two_lt_d9; linarith
  have h2 : (X.card : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n :=
    le_trans (by exact_mod_cast hcard) h1
  rw [le_div_iff₀ hlog] at h2
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem round_step {A ρ T T' a b : ℝ} (hρ1 : ρ < 1) (hA : 0 ≤ A)
    (hT : T' ≤ ρ * T) (ha : |a| ≤ A * T) (hb : |b| ≤ A / (1 - ρ) * T') :
    |a + b| ≤ A / (1 - ρ) * T := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 ≤ A / (1 - ρ) := div_nonneg hA h1.le
  have h3 : A / (1 - ρ) * T' ≤ A / (1 - ρ) * (ρ * T) := mul_le_mul_of_nonneg_left hT h2
  have h4 : A * T + A / (1 - ρ) * (ρ * T) = A / (1 - ρ) * T := by
    field_simp; ring
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ A * T + A / (1 - ρ) * (ρ * T) := by linarith
    _ = A / (1 - ρ) * T := h4

theorem pow_step {x x' c : ℝ} (hc : 0 < c) (h0 : 0 ≤ x') (h : x' ≤ 9 / 10 * x) :
    x' ^ c ≤ (9 / 10 : ℝ) ^ c * x ^ c := by
  have hx : 0 ≤ x := by linarith
  rw [← Real.mul_rpow (by norm_num) hx]
  exact Real.rpow_le_rpow h0 h hc.le

theorem iterate_rounds {C c : ℝ} {N : ℕ} (hC : 0 < C) (hc : 0 < c) (hR : RoundProp C c N)
    (n : ℕ) (hn : n ≥ N) (hn1 : 1 ≤ n) :
    ∀ s : ℕ, ∀ X Y : Finset ℕ, X.card = s → Y ⊆ X → X ⊆ Finset.range (n + 1) →
    ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧ (∀ k, k ∉ X → ε k = 0) ∧
      ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * ((X.card : ℝ) / n) ^ c ∧
         |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * ((X.card : ℝ) / n) ^ c) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
                * ((X.card : ℝ) * Real.log n / n) ^ c ∧
           |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
                * ((X.card : ℝ) * Real.log n / n) ^ c)) := by
  classical
  have hρ1 : (9 / 10 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hA : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hA' : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro X Y hs hYX hXr
    obtain ⟨ψ, hψ, hsupp, hcol, hb⟩ := hR n hn X Y hYX hXr
    by_cases hX0 : X = ∅
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl, ?_⟩
      · intro k hk; rw [hX0] at hk; simp at hk
      · intro l h q r _ _ _ _
        have hY0 : Y = ∅ := by rw [hX0] at hYX; exact Finset.subset_empty.mp hYX
        simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
        refine ⟨⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
    · have hXpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
      set X' := X.filter (fun k => ψ k = 0) with hX'
      set Y' := Y.filter (fun k => ψ k = 0) with hY'
      have hsplit : X'.card + (X.filter (fun k => ψ k ≠ 0)).card = X.card := by
        rw [hX']; exact Finset.card_filter_add_card_filter_not (s := X) (p := fun k => ψ k = 0)
      have hlt : X'.card < s := by omega
      have hY'X' : Y' ⊆ X' := by
        intro k hk
        simp only [hX', hY', Finset.mem_filter] at hk ⊢
        exact ⟨hYX hk.1, hk.2⟩
      have hX'r : X' ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hXr
      obtain ⟨ε', hε', hε'0, hb'⟩ := ih X'.card hlt X' Y' rfl hY'X' hX'r
      have hcards : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ) := by
        have h1 : (X.card : ℝ) ≤ 10 * ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) := by
          exact_mod_cast hcol
        have h2 : (X'.card : ℝ) + ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hsplit
        linarith
      have hmemX' : ∀ k, k ∈ X' ↔ k ∈ X ∧ ψ k = 0 := fun k => by
        simp only [hX', Finset.mem_filter]
      refine ⟨fun k => ψ k + ε' k, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h0 : ψ k = 0
        · have := hε' k ((hmemX' k).mpr ⟨hk, h0⟩)
          simpa [h0] using this
        · have h1 : ε' k = 0 := hε'0 k (fun h => h0 ((hmemX' k).mp h).2)
          rcases hψ k with h | h | h
          · exact absurd h h0
          · left; simp [h, h1]
          · right; simp [h, h1]
      · intro k hk
        have h1 : ψ k = 0 := by
          by_contra h; exact hk (hsupp k h)
        have h2 : ε' k = 0 := hε'0 k (fun h => hk ((hmemX' k).mp h).1)
        simp [h1, h2]
      · intro l h q r hlh hhn hq hr
        obtain ⟨⟨hx1, hy1⟩, hp1⟩ := hb l h q r hlh hhn hq hr
        obtain ⟨⟨hx2, hy2⟩, hp2⟩ := hb' l h q r hlh hhn hq hr
        have eX : (∑ k ∈ X ∩ prog l h q r, ε' k) = ∑ k ∈ X' ∩ prog l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            exact ⟨((hmemX' k).mp hk.1).1, hk.2⟩
          · intro k _ hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at *
            exact ⟨h', (by assumption : k ∈ X ∧ k ∈ prog l h q r).2⟩
        have eY : (∑ k ∈ Y ∩ prog l h q r, ε' k) = ∑ k ∈ Y' ∩ prog l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            simp only [hY', Finset.mem_filter] at hk
            exact ⟨hk.1.1, hk.2⟩
          · intro k hk1 hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at hk1 ⊢
            simp only [hY', Finset.mem_filter]
            exact ⟨⟨hk1.1, ((hmemX' k).mp h').2⟩, hk1.2⟩
        have sX : ((∑ k ∈ X ∩ prog l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ X' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eX]; push_cast; ring
        have sY : ((∑ k ∈ Y ∩ prog l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ Y' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eY]; push_cast; ring
        have hT1 : ((X'.card : ℝ) / n) ^ c ≤ (9 / 10 : ℝ) ^ c * ((X.card : ℝ) / n) ^ c := by
          apply pow_step hc (by positivity)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hcards hnpos.le
        have hT2 : ((X'.card : ℝ) * Real.log n / n) ^ c
            ≤ (9 / 10 : ℝ) ^ c * ((X.card : ℝ) * Real.log n / n) ^ c := by
          apply pow_step hc (by positivity)
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcards hlog0) hnpos.le
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [sX]; exact round_step hρ1 hA hT1 hx1 hx2
        · rw [sY]; exact round_step hρ1 hA hT1 hy1 hy2
        · intro hprime
          have hprime' : ∀ p ∈ X', Nat.Prime p := fun p hp => hprime p ((hmemX' p).mp hp).1
          obtain ⟨hx3, hy3⟩ := hp1 hprime
          obtain ⟨hx4, hy4⟩ := hp2 hprime'
          refine ⟨?_, ?_⟩
          · rw [sX]; exact round_step hρ1 hA' hT2 hx3 hx4
          · rw [sY]; exact round_step hρ1 hA' hT2 hy3 hy4

theorem core_of_round {C c : ℝ} {N N₁ : ℕ} (hC : 0 < C) (hc : 0 < c) (hR : RoundProp C c N)
    (hCh : ChebProp N₁) : ∃ C' : ℝ, ∃ N' : ℕ, 0 < C' ∧ CoreProp C' N' := by
  have hρ1 : (9 / 10 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have h1ρ : 0 < 1 - (9 / 10 : ℝ) ^ c := by linarith
  have h4c : 0 < (4 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c, max (max N N₁) 3, by positivity, ?_⟩
  intro n hn X Y hYX hXr
  have hnN : n ≥ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : n ≥ N₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨ε, hε, _, hb⟩ := iterate_rounds hC hc hR n hnN (by omega) X.card X Y rfl hYX hXr
  refine ⟨ε, hε, ?_⟩
  intro l h q r hlh hhn hq hr
  obtain ⟨⟨hx1, hy1⟩, hp1⟩ := hb l h q r hlh hhn hq hr
  have hcardle : (X.card : ℝ) ≤ (n : ℝ) + 1 := by
    have := Finset.card_le_card hXr
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hT : ((X.card : ℝ) / n) ^ c ≤ (4 : ℝ) ^ c := by
    apply Real.rpow_le_rpow (by positivity) _ hc.le
    rw [div_le_iff₀ hnpos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hK : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) := by positivity
  have e1 : C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c * (n : ℝ) ^ (1 / 4 : ℝ)
      = C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c := by ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e1]; exact hx1.trans (mul_le_mul_of_nonneg_left hT hK)
  · rw [e1]; exact hy1.trans (mul_le_mul_of_nonneg_left hT hK)
  · intro hprime
    obtain ⟨hx2, hy2⟩ := hp1 hprime
    have hch := hCh n hnN₁ X hXr hprime
    have hT' : ((X.card : ℝ) * Real.log n / n) ^ c ≤ (4 : ℝ) ^ c := by
      apply Real.rpow_le_rpow (by positivity) _ hc.le
      rw [div_le_iff₀ hnpos]; exact hch
    have hK' : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        / (1 - (9 / 10 : ℝ) ^ c) := by positivity
    have e2 : C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ)
        = C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
          * (4 : ℝ) ^ c := by ring
    refine ⟨?_, ?_⟩
    · rw [e2]; exact hx2.trans (mul_le_mul_of_nonneg_left hT' hK')
    · rw [e2]; exact hy2.trans (mul_le_mul_of_nonneg_left hT' hK')

theorem two_card_sub (S : Finset ℕ) (χ : ℕ → ℤ) (h : ∀ k ∈ S, χ k = 1 ∨ χ k = -1) :
    2 * ((S.filter (fun k => χ k = 1)).card : ℤ) - (S.card : ℤ) = ∑ k ∈ S, χ k := by
  have h1 : ∀ k ∈ S, χ k = 2 * (if χ k = 1 then (1 : ℤ) else 0) - 1 := by
    intro k hk
    rcases h k hk with h' | h' <;> simp [h']
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem refl_mod {n k q r : ℕ} (hk : k ≤ n) (hr : r < q) :
    (n - k) % q = (n + (q - r)) % q ↔ k % q = r := by
  have h1 : (n - k) % q = (n + (q - r)) % q ↔ (n - k) ≡ (n + (q - r)) [MOD q] := Iff.rfl
  have h2 : k % q = r ↔ r ≡ k [MOD q] := by
    constructor
    · intro h; unfold Nat.ModEq; rw [h]; exact Nat.mod_eq_of_lt hr
    · intro h; unfold Nat.ModEq at h; rw [← h]; exact Nat.mod_eq_of_lt hr
  rw [h1, h2, Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
  push_cast [Nat.cast_sub hk, Nat.cast_sub hr.le]
  have e : ((n : ℤ) + ((q : ℤ) - r) - ((n : ℤ) - k)) = (k - r) + q := by ring
  rw [e]
  exact (dvd_add_left (dvd_refl _))

theorem mem_prog_refl {n k l h q r : ℕ} (hk : k ≤ n) (hlh : l ≤ h) (hhn : h ≤ n) (hr : r < q) :
    n - k ∈ prog (n - h) (n - l) q ((n + (q - r)) % q) ↔ k ∈ prog l h q r := by
  unfold prog
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rw [refl_mod hk hr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩

theorem main_of_core {C : ℝ} {N : ℕ} (hC : 0 < C) (hcore : CoreProp C N) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ k ∈ U, n-k ∉ U) ∧
          ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
            |2 * ((U ∩ prog l h q r).card:ℝ) - ((E ∩ prog l h q r).card:ℝ)|
                ≤ C'*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                |2 * ((U ∩ prog l h q r).card:ℝ) - ((E ∩ prog l h q r).card:ℝ)|
                  ≤ C'*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ)) := by
  classical
  refine ⟨2 * C + 1, by linarith, max N 3, ?_⟩
  intro n hn _ E hE
  have hnN : n ≥ N := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => by
    have := Finset.mem_range.mp (hE hk); omega
  set X : Finset ℕ := E.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hX
  set Y : Finset ℕ := E.filter (fun k => 2 * k < n ∧ n - k ∈ E) with hY
  have hYX : Y ⊆ X := by
    intro k hk
    simp only [hX, hY, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, Or.inl hk.2.1⟩
  have hXr : X ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hE
  obtain ⟨ε, hε, hb⟩ := hcore n hnN X Y hYX hXr
  let χ : ℕ → ℤ := fun k => if 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E) then ε k
     else if n < 2 * k ∧ n - k ∈ E then - ε (n - k) else -1
  have hχ1 : ∀ k, (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → χ k = ε k := by
    intro k h; simp only [χ]; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  have hχ2 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → (n < 2 * k ∧ n - k ∈ E) →
      χ k = - ε (n - k) := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  have hχ3 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → ¬ (n < 2 * k ∧ n - k ∈ E) →
      χ k = -1 := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  have hεY : ∀ j, j ∈ E → 2 * j < n → ε j = 1 ∨ ε j = -1 := by
    intro j hj h2
    exact hε j (by simp only [hX, Finset.mem_filter]; exact ⟨hj, Or.inl h2⟩)
  have hχpm : ∀ k ∈ E, χ k = 1 ∨ χ k = -1 := by
    intro k hk
    have hkn := hEn k hk
    by_cases c1 : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)
    · rw [hχ1 k c1]
      exact hε k (by simp only [hX, Finset.mem_filter]; exact ⟨hk, c1⟩)
    · by_cases c2 : n < 2 * k ∧ n - k ∈ E
      · rw [hχ2 k c1 c2]
        rcases hεY (n - k) c2.2 (by omega) with h | h <;> simp [h]
      · rw [hχ3 k c1 c2]; right; rfl
  refine ⟨E.filter (fun k => χ k = 1), Finset.filter_subset _ _, ?_, ?_⟩
  · intro k hk hk'
    simp only [Finset.mem_filter] at hk hk'
    obtain ⟨hkE, hk1⟩ := hk
    obtain ⟨hkE', hk1'⟩ := hk'
    have hkn := hEn k hkE
    have hnk : n - (n - k) = k := by omega
    rcases lt_trichotomy (2 * k) n with h | h | h
    · have e1 : χ k = ε k := hχ1 k (Or.inl h)
      have c1 : ¬ (2 * (n - k) < n ∨ (n < 2 * (n - k) ∧ n - (n - k) ∉ E)) := by
        rw [hnk]; rintro (h' | h')
        · omega
        · exact h'.2 hkE
      have c2 : n < 2 * (n - k) ∧ n - (n - k) ∈ E := by
        rw [hnk]; exact ⟨by omega, hkE⟩
      have e2 := hχ2 (n - k) c1 c2
      rw [hnk] at e2
      rw [e2, ← e1, hk1] at hk1'
      omega
    · have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h') <;> omega
      have c2 : ¬ (n < 2 * k ∧ n - k ∈ E) := by
        rintro ⟨h', _⟩; omega
      rw [hχ3 k c1 c2] at hk1
      omega
    · have e1 : χ (n - k) = ε (n - k) := hχ1 (n - k) (Or.inl (by omega))
      have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h')
        · omega
        · exact h'.2 hkE'
      have e2 := hχ2 k c1 ⟨h, hkE'⟩
      rw [e2, ← e1, hk1'] at hk1
      omega
  · intro l h q r hlh hhn hq hr
    obtain ⟨⟨hX1, _⟩, hp1⟩ := hb l h q r hlh hhn hq hr
    obtain ⟨⟨_, hY2⟩, hp2⟩ := hb (n - h) (n - l) q ((n + (q - r)) % q) (by omega) (by omega) hq
      (Nat.mod_lt _ hq)
    set P := prog l h q r with hP
    set P' := prog (n - h) (n - l) q ((n + (q - r)) % q) with hP'
    set T := ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E)) with hT
    have hTcard : T.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb'
      simp only [hT, Finset.mem_filter, Finset.mem_inter] at ha hb'
      have ha1 := hEn a ha.1.1.1
      have hb1 := hEn b hb'.1.1.1
      have ha2 : 2 * a = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact ha.1.2 (Or.inl h')
        · by_cases hmem : n - a ∈ E
          · exact ha.2 ⟨h', hmem⟩
          · exact ha.1.2 (Or.inr ⟨h', hmem⟩)
      have hb2 : 2 * b = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hb'.1.2 (Or.inl h')
        · by_cases hmem : n - b ∈ E
          · exact hb'.2 ⟨h', hmem⟩
          · exact hb'.1.2 (Or.inr ⟨h', hmem⟩)
      omega
    have hsum : (∑ k ∈ E ∩ P, χ k) = (∑ k ∈ X ∩ P, ε k) - (∑ k ∈ Y ∩ P', ε k) - (T.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (E ∩ P)
        (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
        (fun k => n < 2 * k ∧ n - k ∈ E)]
      have s1 : (∑ k ∈ (E ∩ P).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), χ k)
          = ∑ k ∈ X ∩ P, ε k := by
        rw [hX, Finset.filter_inter]
        apply Finset.sum_congr rfl
        intro k hk
        exact hχ1 k (Finset.mem_filter.mp hk).2
      have s2 : (∑ k ∈ ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
          (fun k => n < 2 * k ∧ n - k ∈ E), χ k) = - ∑ k ∈ Y ∩ P', ε k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1
          simp only [hY, Finset.mem_inter, Finset.mem_filter]
          refine ⟨⟨hk.2.2, by omega, ?_⟩, ?_⟩
          · have : n - (n - k) = k := by omega
            rw [this]; exact hk.1.1.1
          · rw [hP', mem_prog_refl hkn hlh hhn hr]; exact hk.1.1.2
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1
          have hnj : n - (n - j) = j := by omega
          simp only [Finset.mem_filter, Finset.mem_inter]
          refine ⟨⟨⟨hj.1.2.2, ?_⟩, ?_⟩, ?_⟩
          · have := (mem_prog_refl (k := n - j) (n := n) (l := l) (h := h) (q := q) (r := r)
              (by omega) hlh hhn hr).mp
            apply this
            rw [hnj]; exact hj.2
          · rintro (h' | h')
            · omega
            · apply h'.2; rw [hnj]; exact hj.1.1
          · refine ⟨by omega, ?_⟩
            rw [hnj]; exact hj.1.1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1
          omega
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1
          omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          exact hχ2 k hk.1.2 hk.2
      have s3 : (∑ k ∈ T, χ k) = - (T.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun k hk => by
          simp only [hT, Finset.mem_filter] at hk
          exact hχ3 k hk.1.2 hk.2)]
        simp
      rw [s1, s2, s3]; ring
    have hcard : (2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℤ) - ((E ∩ P).card : ℤ))
        = ∑ k ∈ E ∩ P, χ k := by
      rw [Finset.filter_inter]
      exact two_card_sub (E ∩ P) χ (fun k hk => hχpm k (Finset.mem_inter.mp hk).1)
    have hreal : (2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℝ) - ((E ∩ P).card : ℝ))
        = ((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ) - ((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ) - (T.card : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hcard.trans hsum)
      push_cast at this ⊢
      exact this
    have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hTcard
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have habs : ∀ B : ℝ, |((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ)| ≤ B → |((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ)| ≤ B →
        |(2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℝ) - ((E ∩ P).card : ℝ))| ≤ 2 * B + 1 := by
      intro B h1 h2
      rw [hreal, abs_le]
      have := abs_le.mp h1
      have := abs_le.mp h2
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · refine (habs _ hX1 hY2).trans ?_
      nlinarith
    · intro hprime
      have hXp : ∀ p ∈ X, Nat.Prime p := fun p hp => hprime p (Finset.mem_filter.mp hp).1
      obtain ⟨hX3, _⟩ := hp1 hXp
      obtain ⟨_, hY4⟩ := hp2 hXp
      refine (habs _ hX3 hY4).trans ?_
      have hlogpos : 0 < Real.log n := Real.log_pos (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3])
      have hLpos : 0 < (Real.log n) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
      have hL1 : (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow hlogpos.le (Real.log_le_self (by linarith)) (by norm_num)
          _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
        rw [le_div_iff₀ hLpos]; linarith
      have e : (2 * C + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          = 2 * (C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
            + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
      rw [e]; linarith

theorem result :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ k ∈ U, n-k ∉ U) ∧
          ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
            |2 * ((U ∩ prog l h q r).card:ℝ) - ((E ∩ prog l h q r).card:ℝ)|
                ≤ C'*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                |2 * ((U ∩ prog l h q r).card:ℝ) - ((E ∩ prog l h q r).card:ℝ)|
                  ≤ C'*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ)) := by
  obtain ⟨K, hK, hE⟩ := entropy_coloring
  obtain ⟨C₁, N₁, hC₁, hS⟩ := sieve_occupancy
  obtain ⟨N₂, hCh⟩ := cheb_card
  obtain ⟨C, c, N, hC, hc, hR⟩ := round_assembly hK hE hC₁ hS dyadic_blocks count_rich
  obtain ⟨C', N', hC', hcore⟩ := core_of_round hC hc hR hCh
  exact main_of_core hC' hcore

end Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux

theorem Conjectures.Goldbach.RedTeamAGeometryProgressionShadow : (by
  classical
  exact
    let prog := fun (l h q r : ℕ) => (Finset.Icc l h).filter (fun k => k % q = r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ k ∈ U, n-k ∉ U) ∧
          ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
            let d := |2 * ((U ∩ prog l h q r).card:ℝ) - ((E ∩ prog l h q r).card:ℝ)|
            d ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) → d ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))) :=
  Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.result
