import Mathlib
import New.Main
import Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8

namespace GoldbachLinnikTriple

open scoped Classical BigOperators Topology Interval ComplexConjugate ENNReal

abbrev GRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

open Finset Filter MeasureTheory

/-!
Section 1: Unconditional first-moment lower bound and Parseval reduction.
Adapted from the verified reduction in Discussion 6763 using Mathlib PNT
and Conjectures.Goldbach.ContinuousParseval.
-/

section Reduction

noncomputable def pw (x : ℕ) : ℝ :=
  if Nat.Prime x then Real.log (x : ℝ) else 0

theorem pw_nonneg (x : ℕ) : 0 ≤ pw x := by
  unfold pw
  split_ifs
  · exact Real.log_natCast_nonneg x
  · exact le_refl 0

noncomputable def rr (N m : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (Nat.log 2 N), ∑ b ∈ Icc 1 (Nat.log 2 N), ∑ c ∈ Icc 1 (Nat.log 2 N),
    pw (m - (2 ^ a + 2 ^ b + 2 ^ c))

theorem card_odd_range (n : ℕ) : ((range (2 * n + 1)).filter Odd).card = n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    have h1 : ¬ Odd (2 * k + 1 + 1) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨k + 1, by ring⟩
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [e, range_add_one, range_add_one, filter_insert, filter_insert, ite_eq_right h1,
      ite_eq_left h2, card_insert_of_notMem, ih]
    simp

theorem theta_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have hev : ∀ᶠ x in Filter.atTop, 1 - η < Chebyshev.theta x / x :=
    h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X 1, by positivity, fun x hx => ?_⟩
  have hm1 := le_max_right X 1
  have hmX := le_max_left X 1
  by_cases hxX : max X 1 ≤ x
  · have hx1 : 0 < x := by linarith
    have h1 := hX x (le_trans hmX hxX)
    rw [lt_div_iff₀ hx1] at h1
    linarith
  · rw [not_le] at hxX
    have h0 := Chebyshev.theta_nonneg x
    have h2 : (1 - η) * x ≤ x := by nlinarith
    linarith

theorem theta_sub_le (N s : ℕ) (hs : Even s) :
    Chebyshev.theta ((N - s : ℕ) : ℝ) - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have hθ : Chebyshev.theta ((N - s : ℕ) : ℝ) =
      ∑ p ∈ (Ioc 0 (N - s)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  rw [hθ, ← sum_filter_add_sum_filter_not ((Ioc 0 (N - s)).filter Nat.Prime) (fun p => p = 2)]
  have hA : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2), Real.log (p : ℝ)
      ≤ Real.log 2 := by
    have hsub : ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2) ⊆ {2} := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_singleton]
      exact hp.2
    have := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
    simpa using this
  have hB : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2), Real.log (p : ℝ)
      ≤ ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
    set T := ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2) with hT
    have himg : ∑ p ∈ T, Real.log (p : ℝ) = ∑ m ∈ T.image (fun p => p + s), pw (m - s) := by
      rw [sum_image (fun x _ y _ hxy => by simpa using hxy)]
      refine sum_congr rfl (fun p hp => ?_)
      rw [hT, mem_filter, mem_filter] at hp
      rw [Nat.add_sub_cancel]
      unfold pw
      rw [ite_eq_left hp.1.2]
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      rw [hT, mem_filter, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hp0, hpN⟩, hpp⟩, hp2⟩ := hp
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      exact (hpp.eq_two_or_odd'.resolve_left hp2).add_even hs
    · intro m _ _
      exact pw_nonneg _
  linarith

theorem triple_lower (η C : ℝ) (hη1 : η ≤ 1)
    (hC : ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x) (N s : ℕ) (hs : Even s) :
    (1 - η) * ((N : ℝ) - s) - C - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have h1 := theta_sub_le N s hs
  have h2 := hC ((N - s : ℕ) : ℝ) (Nat.cast_nonneg _)
  have h3 : ((N : ℝ) - s) ≤ ((N - s : ℕ) : ℝ) := by
    rcases le_total s N with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : (N : ℝ) ≤ s := by exact_mod_cast h
      linarith
  have h4 : (1 - η) * ((N : ℝ) - s) ≤ (1 - η) * ((N - s : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

theorem triple_sum_eq (I : Finset ℕ) (K B : ℝ) (f : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (K - B * (f a + f b + f c)) =
      (I.card : ℝ) ^ 3 * K - 3 * B * (I.card : ℝ) ^ 2 * ∑ a ∈ I, f a := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  ring

theorem geom_le (L : ℕ) : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ (2 : ℝ) (k + 1)]
    linarith

theorem first_moment_lower (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε₁) * ((Nat.log 2 N : ℕ) : ℝ) ^ 3 * (N : ℝ) ≤
        ∑ m ∈ (range (N + 1)).filter Odd, rr N m := by
  set η : ℝ := min (ε₁ / 3) 1 with hη
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη3 : η ≤ ε₁ / 3 := min_le_left _ _
  obtain ⟨C, hC0, hC⟩ := theta_lower η hη0
  set C' : ℝ := C + Real.log 2 with hC'
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC'0 : 0 ≤ C' := by linarith
  obtain ⟨K1, hK1⟩ := exists_nat_ge (3 * C' / ε₁)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (18 / ε₁)
  refine ⟨max (max K1 (2 ^ K2)) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNK1 : K1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNK2 : 2 ^ K2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set L := Nat.log 2 N with hL
  have hLK2 : K2 ≤ L := by
    rw [hL]
    exact Nat.le_log_of_pow_le (by norm_num) hNK2
  have h2L : (2 : ℝ) ^ L ≤ N := by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    exact_mod_cast this
  have hswap : ∑ m ∈ (range (N + 1)).filter Odd, rr N m =
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    unfold rr
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    rw [sum_comm]
  have hlow : ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        (((1 - η) * (N : ℝ) - C') - (1 - η) * ((2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c)) ≤
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro c hc
    rw [mem_Icc] at ha hb hc
    have hev : Even (2 ^ a + 2 ^ b + 2 ^ c) :=
      ((Nat.even_pow.mpr ⟨even_two, by omega⟩).add (Nat.even_pow.mpr ⟨even_two, by omega⟩)).add
        (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have := triple_lower η C hη1 hC N (2 ^ a + 2 ^ b + 2 ^ c) hev
    push_cast at this
    linarith
  rw [triple_sum_eq] at hlow
  rw [hswap]
  have hcard : ((Icc 1 L).card : ℝ) = L := by simp
  rw [hcard] at hlow
  have hG := geom_le L
  have hG0 : 0 ≤ ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a := sum_nonneg (fun a _ => by positivity)
  have hG2 : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 * N := by
    rw [pow_succ] at hG
    linarith
  have hNr : (K1 : ℝ) ≤ N := by exact_mod_cast hNK1
  have hLr : (K2 : ℝ) ≤ L := by exact_mod_cast hLK2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNC : C' ≤ ε₁ / 3 * N := by
    have : 3 * C' / ε₁ ≤ N := le_trans hK1 hNr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have hL18 : 6 ≤ ε₁ / 3 * L := by
    have : 18 / ε₁ ≤ L := le_trans hK2 hLr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have e1 : C' * (L : ℝ) ^ 3 ≤ ε₁ / 3 * N * (L : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hNC (by positivity)
  have e2 : 6 * ((L : ℝ) ^ 2 * N) ≤ ε₁ / 3 * L * ((L : ℝ) ^ 2 * N) :=
    mul_le_mul_of_nonneg_right hL18 (by positivity)
  have e3 : 3 * (1 - η) * (L : ℝ) ^ 2 * ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤
      3 * 1 * (L : ℝ) ^ 2 * (2 * N) := by
    apply mul_le_mul _ hG2 hG0 (by positivity)
    have : (1 - η) ≤ 1 := by linarith
    have : 0 ≤ (L : ℝ) ^ 2 := by positivity
    nlinarith
  have e4 : (1 - ε₁ / 3) * (L : ℝ) ^ 3 * N ≤ (1 - η) * (L : ℝ) ^ 3 * N := by
    apply mul_le_mul_of_nonneg_right _ hN0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  nlinarith

theorem sq_expand (M : Finset ℕ) (r : ℕ → ℝ) (μ : ℝ) :
    ∑ m ∈ M, (r m - μ) ^ 2 =
      ∑ m ∈ M, r m ^ 2 - 2 * μ * ∑ m ∈ M, r m + (M.card : ℝ) * μ ^ 2 := by
  have h : ∀ m ∈ M, (r m - μ) ^ 2 = r m ^ 2 - 2 * μ * r m + μ ^ 2 := fun m _ => by ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

noncomputable def ph (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def Sp (N : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ range (N + 1), (pw p : ℂ) * ph ((p : ℝ) * t)

noncomputable def G2 (N : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Icc 1 (Nat.log 2 N), ph (((2 ^ a : ℕ) : ℝ) * t)

noncomputable def coef (N k : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (Nat.log 2 N), ∑ b ∈ Icc 1 (Nat.log 2 N), ∑ c ∈ Icc 1 (Nat.log 2 N),
    ∑ p ∈ range (N + 1), if p + (2 ^ a + 2 ^ b + 2 ^ c) = k then pw p else 0

def degB (N : ℕ) : ℕ := N + 3 * 2 ^ Nat.log 2 N

theorem inner_eq (N m s : ℕ) (hm : m ≤ N) :
    ∑ p ∈ range (N + 1), (if p + s = m then pw p else 0) = pw (m - s) := by
  rw [sum_eq_single (m - s)]
  · by_cases h : m - s + s = m
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have h0 : m - s = 0 := by omega
      rw [h0]
      unfold pw
      rw [ite_eq_right Nat.not_prime_zero]
  · intro p _ hp
    have h : ¬ p + s = m := by omega
    rw [ite_eq_right h]
  · intro h
    exfalso
    apply h
    rw [mem_range]
    omega

theorem coef_eq (N m : ℕ) (hm : m ≤ N) : coef N m = rr N m := by
  unfold coef rr
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => sum_congr rfl (fun c _ => ?_)))
  exact inner_eq N m _ hm

theorem cube_sum (I : Finset ℕ) (g : ℕ → ℂ) :
    (∑ a ∈ I, g a) ^ 3 = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, g a * g b * g c := by
  rw [pow_three', sum_mul_sum, sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]

theorem SG_eq (N : ℕ) (t : ℝ) :
    Sp N t * G2 N t ^ 3 = ∑ k ∈ range (degB N + 1), (coef N k : ℂ) * ph ((k : ℝ) * t) := by
  have hX : ∑ k ∈ range (degB N + 1), (coef N k : ℂ) * ph ((k : ℝ) * t) =
      ∑ a ∈ Icc 1 (Nat.log 2 N), ∑ b ∈ Icc 1 (Nat.log 2 N), ∑ c ∈ Icc 1 (Nat.log 2 N),
        ∑ p ∈ range (N + 1), (pw p : ℂ) * ph (((p + (2 ^ a + 2 ^ b + 2 ^ c) : ℕ) : ℝ) * t) := by
    unfold coef
    simp only [Complex.ofReal_sum, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, sum_mul,
      ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun a ha => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b hb => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun c hc => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    rw [sum_ite_eq, ite_eq_left]
    rw [mem_Icc] at ha hb hc
    rw [mem_range] at hp ⊢
    have h1 : 2 ^ a ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) ha.2
    have h2 : 2 ^ b ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) hb.2
    have h3 : 2 ^ c ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) hc.2
    unfold degB
    omega
  unfold G2
  rw [hX, cube_sum, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun c _ => ?_)
  unfold Sp
  rw [sum_mul]
  refine sum_congr rfl (fun p _ => ?_)
  have e : (((p + (2 ^ a + 2 ^ b + 2 ^ c) : ℕ) : ℝ) * t) =
      (p : ℝ) * t + ((2 ^ a : ℕ) : ℝ) * t + ((2 ^ b : ℕ) : ℝ) * t + ((2 ^ c : ℕ) : ℝ) * t := by
    push_cast
    ring
  rw [e, ph_add, ph_add, ph_add]
  ring

theorem parseval_bridge (N : ℕ) :
    ∑ m ∈ (range (N + 1)).filter Odd, rr N m ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 N t ^ 3‖ ^ 2 := by
  have hP : ∀ (n : ℕ) (w : ℕ → ℝ),
      ∫ t in (0 : ℝ)..1, ‖∑ k ∈ range (n + 1), (w k : ℂ) * ph ((k : ℝ) * t)‖ ^ 2 =
        ∑ k ∈ range (n + 1), (w k) ^ 2 := Conjectures.Goldbach.ContinuousParseval
  have hI : ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 N t ^ 3‖ ^ 2 =
      ∑ k ∈ range (degB N + 1), (coef N k) ^ 2 := by
    rw [← hP]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [SG_eq]
  rw [hI]
  have hc : ∑ m ∈ (range (N + 1)).filter Odd, rr N m ^ 2 =
      ∑ m ∈ (range (N + 1)).filter Odd, coef N m ^ 2 := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [mem_filter, mem_range] at hm
    rw [coef_eq N m (by omega)]
  rw [hc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [mem_filter, mem_range] at hm
    rw [mem_range]
    unfold degB
    omega
  · intro k _ _
    exact sq_nonneg _

theorem reduction_of_H2int
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 2)
    (hH2 : ∀ᶠ N : ℕ in atTop,
      ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 N t ^ 3‖ ^ 2 ≤
        (2 - ε₀) * 2 * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 6) :
    let L := fun N : ℕ => Nat.log 2 N
    let r := fun N m : ℕ =>
      ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N), ∑ c ∈ Finset.Icc 1 (L N),
        let p := m - (2 ^ a + 2 ^ b + 2 ^ c)
        if Nat.Prime p then Real.log (p : ℝ) else 0
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ m ∈ (Finset.range (N + 1)).filter (fun m => Odd m), (r N m - 2 * (L N : ℝ) ^ 3) ^ 2) ≤
        (1 - δ) * 2 * (N : ℝ) * (L N : ℝ) ^ 6 := by
  dsimp only
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hH2
  obtain ⟨N₂, hN₂⟩ := first_moment_lower (ε₀ / 4) (by linarith)
  refine ⟨ε₀ / 2, by linarith, by linarith, max N₁ N₂, fun N hN hev => ?_⟩
  have h2 : ∑ m ∈ (range (N + 1)).filter Odd, (rr N m) ^ 2 ≤
      (2 - ε₀) * 2 * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 6 :=
    (parseval_bridge N).trans (hN₁ N (le_trans (le_max_left _ _) hN))
  have h1 := hN₂ N (le_trans (le_max_right _ _) hN)
  obtain ⟨n, hn⟩ := hev
  change ∑ m ∈ (range (N + 1)).filter Odd, (rr N m - 2 * ((Nat.log 2 N : ℕ) : ℝ) ^ 3) ^ 2 ≤ _
  rw [sq_expand]
  have hcard : (((range (N + 1)).filter Odd).card : ℝ) = n := by
    have e : N = 2 * n := by omega
    rw [e, card_odd_range]
  rw [hcard]
  have hNn : (N : ℝ) = 2 * n := by rw [hn]; push_cast; ring
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : 2 * (2 * ((Nat.log 2 N : ℕ) : ℝ) ^ 3) *
        ((1 - ε₀ / 4) * ((Nat.log 2 N : ℕ) : ℝ) ^ 3 * N) ≤
      2 * (2 * ((Nat.log 2 N : ℕ) : ℝ) ^ 3) * ∑ m ∈ (range (N + 1)).filter Odd, rr N m :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [hNn] at h2 h3 ⊢
  linarith

end Reduction

/-!
Section 2: Intermediate even dyadic length midLen and L2 bridge from (Sp, G2/L)
to (clippedCircleWave, dyadic (midLen N) / midLen N).
-/

section MidLenBridge

open GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuWeightedCongruence

def midLen (N : ℕ) : ℕ :=
  2 * ((Nat.log 2 N - Nat.log 2 (Nat.log 2 N + 4)) / 2)

theorem midLen_even (N : ℕ) : Even (midLen N) :=
  even_two.mul_right _

theorem midLen_le_log (N : ℕ) : midLen N ≤ Nat.log 2 N := by
  unfold midLen
  omega

theorem natLog_tendsto : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k)] with N hN
  exact Nat.le_log_of_pow_le (by decide) hN

theorem natLog_real_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) / Real.log 2 - 1 < (Nat.log 2 N : ℝ) ∧
      (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hN0 : N ≠ 0 := by omega
  have hlo : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN0
  have hhi : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have h1 := Real.log_le_log (by positivity) hlo
  have h2' := Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hhi
  rw [Real.log_pow] at h1 h2'
  push_cast at h2'
  constructor
  · have hlt := (div_lt_iff₀ h2).mpr (by linarith : Real.log (N : ℝ) < ((Nat.log 2 N : ℝ) + 1) * Real.log 2)
    linarith
  · exact (le_div_iff₀ h2).mpr h1

theorem midLen_gap_le (N : ℕ) :
    Nat.log 2 N - midLen N ≤ Nat.log 2 (Nat.log 2 N + 4) + 1 := by
  unfold midLen
  omega

theorem midLen_gap_div_tendsto :
    Tendsto (fun N : ℕ => ((Nat.log 2 N - midLen N : ℕ) : ℝ) / (Nat.log 2 N : ℝ))
      atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hnat : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp natLog_tendsto
  have hshift : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hnat
  have h1 : Tendsto (fun N : ℕ => Real.log (((Nat.log 2 N : ℕ) : ℝ) + 4) /
      (((Nat.log 2 N : ℕ) : ℝ) + 4)) atTop (𝓝 0) := hlog.comp hshift
  have hinv : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hupper : Tendsto (fun N : ℕ =>
      (2 / Real.log 2) * (Real.log (((Nat.log 2 N : ℕ) : ℝ) + 4) / (((Nat.log 2 N : ℕ) : ℝ) + 4)) +
        ((Nat.log 2 N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2 / Real.log 2)).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [natLog_tendsto.eventually_ge_atTop 4] with N hL
    have hL4 : (4 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hL
    have hLpos : 0 < (Nat.log 2 N : ℝ) := by linarith
    have hgap : ((Nat.log 2 N - midLen N : ℕ) : ℝ) ≤
        ((Nat.log 2 (Nat.log 2 N + 4) : ℕ) : ℝ) + 1 := by
      exact_mod_cast midLen_gap_le N
    have hlogb := (natLog_real_bounds (N := Nat.log 2 N + 4) (by omega)).2
    have hcast : ((Nat.log 2 N + 4 : ℕ) : ℝ) = (Nat.log 2 N : ℝ) + 4 := by push_cast; rfl
    rw [hcast] at hlogb
    have hratio : ((Nat.log 2 N : ℝ) + 4) / (Nat.log 2 N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hLpos]
      linarith
    have hlognn : 0 ≤ Real.log ((Nat.log 2 N : ℝ) + 4) := Real.log_nonneg (by linarith)
    calc
      ((Nat.log 2 N - midLen N : ℕ) : ℝ) / (Nat.log 2 N : ℝ)
          ≤ (Real.log ((Nat.log 2 N : ℝ) + 4) / Real.log 2 + 1) / (Nat.log 2 N : ℝ) := by
            gcongr
            linarith
      _ = (Real.log ((Nat.log 2 N : ℝ) + 4) / ((Nat.log 2 N : ℝ) + 4)) *
            (((Nat.log 2 N : ℝ) + 4) / (Nat.log 2 N : ℝ)) / Real.log 2 +
            ((Nat.log 2 N : ℝ))⁻¹ := by
            field_simp [hLpos.ne', hlog2.ne', (show (Nat.log 2 N : ℝ) + 4 ≠ 0 by linarith)]
      _ ≤ (Real.log ((Nat.log 2 N : ℝ) + 4) / ((Nat.log 2 N : ℝ) + 4)) * 2 / Real.log 2 +
            ((Nat.log 2 N : ℝ))⁻¹ := by
            gcongr
      _ = _ := by ring

theorem midLen_tendsto : Tendsto midLen atTop atTop := by
  have h1 := midLen_gap_div_tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  apply tendsto_atTop.2
  intro k
  filter_upwards [h1, natLog_tendsto.eventually_ge_atTop (max 2 (2 * k))] with N hgap hL
  have hLpos : 0 < (Nat.log 2 N : ℝ) := by
    have : 2 ≤ Nat.log 2 N := le_trans (le_max_left _ _) hL
    exact_mod_cast (show 0 < Nat.log 2 N by omega)
  have hle := (div_lt_iff₀ hLpos).mp hgap
  have hsub : ((Nat.log 2 N - midLen N : ℕ) : ℝ) = (Nat.log 2 N : ℝ) - (midLen N : ℝ) := by
    exact_mod_cast Nat.cast_sub (midLen_le_log N)
  rw [hsub] at hle
  have hk : (2 * k : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) hL)
  have hm : (k : ℝ) ≤ (midLen N : ℝ) := by linarith
  exact_mod_cast hm

theorem midLen_pow_div_tendsto :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ (midLen N) / (N : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp natLog_tendsto)
  have hupper : Tendsto (fun N : ℕ => (2 : ℝ) / (((Nat.log 2 N : ℕ) : ℝ) + 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hnat).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [natLog_tendsto.eventually_ge_atTop 16, eventually_ge_atTop 2] with N hL hN
    set L := Nat.log 2 N
    set k := Nat.log 2 (L + 4)
    have hkL : k ≤ L := by
      have h1 : k ≤ L + 4 := Nat.log_le_self 2 (L + 4)
      have h2 : L + 4 < 2 ^ L := by
        have : 16 ≤ L := hL
        have hpow : 2 ^ 4 ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have hlin : L + 4 < 2 ^ L := by
          have hsub : ∀ n : ℕ, 16 ≤ n → n + 4 < 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => decide
            | succ m hm ih => rw [pow_succ]; omega
          exact hsub L hL
        exact hlin
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by rw [pow_succ]; omega))
    have hsum : midLen N + k ≤ L := by
      unfold midLen
      change 2 * ((L - k) / 2) + k ≤ L
      omega
    have hpowN : 2 ^ midLen N * 2 ^ k ≤ N := by
      calc
        2 ^ midLen N * 2 ^ k = 2 ^ (midLen N + k) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hsum
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2k : L + 4 < 2 * 2 ^ k := by
      simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 4)
    have hpowR : (2 : ℝ) ^ midLen N * ((L : ℝ) + 4) ≤ 2 * (N : ℝ) := by
      have h1 : (2 : ℝ) ^ midLen N * (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hpowN
      have h2 : ((L : ℝ) + 4) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast h2k.le
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (midLen N)]
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL4 : 0 < (L : ℝ) + 4 := by positivity
    rw [div_le_div_iff₀ hN0 hL4]
    exact hpowR

theorem midLen_log_lower_eventually :
    ∀ᶠ N : ℕ in atTop,
      (9999 / 10000 : ℝ) * (Real.log (N : ℝ) / Real.log 2) ≤ (midLen N : ℝ) := by
  have h1 := midLen_gap_div_tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 20000 by norm_num)
  have h2 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (30000 * Real.log 2)
  filter_upwards [h1, h2, eventually_ge_atTop 2, natLog_tendsto.eventually_ge_atTop 1] with N hgap hlog hN hL1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLpos : 0 < (Nat.log 2 N : ℝ) := by exact_mod_cast hL1
  have hlt := (div_lt_iff₀ hLpos).mp hgap
  have hsub : ((Nat.log 2 N - midLen N : ℕ) : ℝ) = (Nat.log 2 N : ℝ) - (midLen N : ℝ) := by
    exact_mod_cast Nat.cast_sub (midLen_le_log N)
  rw [hsub] at hlt
  have hnb := (natLog_real_bounds (show 1 ≤ N by omega)).1
  have hbig : (30000 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
  linarith

theorem G2_eq_dyadic (N : ℕ) (t : ℝ) :
    G2 N t = GoldbachLiLiuFourier.dyadic (Nat.log 2 N) t := by
  unfold G2 GoldbachLiLiuFourier.dyadic
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => GoldbachLiLiuFourier.phase (((2 ^ (k + 1) : ℕ) : ℝ) * t))]
  have hIcc : Icc 1 (Nat.log 2 N) = (range (Nat.log 2 N)).image (fun k => k + 1) := by
    ext x
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hIcc, sum_image (fun a _ b _ h => by omega)]
  rfl

theorem norm_sq_add_le_weighted (η : ℝ) (hη : 0 < η) (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
      (η * ‖u‖ - ‖v‖) ^ 2 / η := by
    field_simp [hη.ne']
    ring
  have hnn : 0 ≤ (η * ‖u‖ - ‖v‖) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  linarith

theorem norm_cube_sub_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ 3 - b ^ 3‖ ≤ 3 * ‖a - b‖ := by
  have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hfac, norm_mul]
  have h1 : ‖a ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by norm_num)
  have h2 : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h3 : ‖b ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)
  have hsum : ‖a ^ 2 + a * b + b ^ 2‖ ≤ 3 := by
    have h12 : ‖a ^ 2 + a * b‖ ≤ ‖a ^ 2‖ + ‖a * b‖ := norm_add_le (a ^ 2) (a * b)
    have h123 : ‖a ^ 2 + a * b + b ^ 2‖ ≤ ‖a ^ 2 + a * b‖ + ‖b ^ 2‖ := norm_add_le (a ^ 2 + a * b) (b ^ 2)
    linarith
  calc
    ‖a - b‖ * ‖a ^ 2 + a * b + b ^ 2‖ ≤ ‖a - b‖ * 3 :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 3 * ‖a - b‖ := by ring

theorem norm_dyadic_div_le {L : ℕ} (hL : 0 < L) (t : ℝ) :
    ‖GoldbachLiLiuFourier.dyadic L t / (L : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  apply (div_le_one hL0).mpr
  unfold GoldbachLiLiuFourier.dyadic
  refine (norm_sum_le _ _).trans_eq ?_
  calc
    ∑ k : Fin L, ‖GoldbachLiLiuFourier.phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * t)‖
        = ∑ _k : Fin L, (1 : ℝ) := by
          apply sum_congr rfl
          intro k _
          unfold GoldbachLiLiuFourier.phase
          rw [Complex.norm_exp_ofReal_mul_I]
    _ = (L : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem wave_continuous (N : ℕ) (w : ℕ → ℝ) :
    Continuous (GoldbachLiLiuFourier.wave N w) := by
  unfold GoldbachLiLiuFourier.wave GoldbachLiLiuFourier.phase
  fun_prop

theorem dyadic_continuous (L : ℕ) :
    Continuous (GoldbachLiLiuFourier.dyadic L) := by
  unfold GoldbachLiLiuFourier.dyadic GoldbachLiLiuFourier.phase
  fun_prop

theorem dyadic_diff_shift {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (t : ℝ) :
    GoldbachLiLiuFourier.dyadic L₂ t - GoldbachLiLiuFourier.dyadic L₁ t =
      GoldbachLiLiuFourier.dyadic (L₂ - L₁) ((2 : ℝ) ^ L₁ * t) := by
  unfold GoldbachLiLiuFourier.dyadic
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => GoldbachLiLiuFourier.phase (((2 ^ (k + 1) : ℕ) : ℝ) * t)),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => GoldbachLiLiuFourier.phase (((2 ^ (k + 1) : ℕ) : ℝ) * t)),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => GoldbachLiLiuFourier.phase (((2 ^ (k + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ L₁ * t)))]
  have hsplit : L₂ = L₁ + (L₂ - L₁) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  apply sum_congr rfl
  intro k _
  congr 1
  rw [show L₁ + k + 1 = L₁ + (k + 1) by omega, pow_add]
  push_cast
  ring

theorem averageOn_one_one_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      Binary13.Products.dO * averageOn M 1 1 (Iic (4 * 2 ^ M)) ≤ C := by
  have hconv := GoldbachLiLiuFourier.binaryGram_tendsto
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hconv.eventually_lt_const (lt_add_one _))
  let S : Finset ℕ := range (M₀ + 1)
  let B : ℝ := max (GoldbachLiLiuFourier.binaryGramLimit + 1)
    (S.sup' ⟨0, mem_range.mpr (by omega)⟩
      (fun M => Binary13.Products.dO * averageOn M 1 1 (Iic (4 * 2 ^ M))))
  refine ⟨max B 1, by positivity, fun M => ?_⟩
  by_cases hM : M₀ ≤ M
  · exact (hM₀ M hM).le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hmem : M ∈ S := mem_range.mpr (by omega)
    exact (Finset.le_sup' (f := fun m => Binary13.Products.dO * averageOn m 1 1 (Iic (4 * 2 ^ m))) hmem).trans
      ((le_max_right _ _).trans (le_max_left _ _))

theorem shifted_dyadic_energy_le {N B L₁ L₂ : ℕ} (hN : 0 < N) (hL : L₁ ≤ L₂)
    (hP : ∀ h : ℤ, h ≠ 0 →
      primeDifferenceWeight N B h ≤
        (8008 / 1000 : ℝ) * Binary13.Products.dO * Binary13.Products.singular h.natAbs * N) :
    ∫ t in Set.Ioc (0 : ℝ) 1,
        ‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 *
          ‖dyadic L₂ t - dyadic L₁ t‖ ^ 2 ≤
      ((L₂ - L₁ : ℕ) : ℝ) * primeDifferenceWeight N B 0 +
        (8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ) *
          (((L₂ - L₁ : ℕ) : ℝ) ^ 2 * averageOn (L₂ - L₁) 1 1 (Iic (4 * 2 ^ (L₂ - L₁)))) := by
  set M := L₂ - L₁
  let F : ℝ → ℝ := fun t => ‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2
  have hFcont : Continuous F := (wave_continuous N _).norm.pow 2
  have hF : IntegrableOn F (Set.Ioc 0 1) := hFcont.integrableOn_Ioc
  have hexp (t : ℝ) :
      ‖dyadic L₂ t - dyadic L₁ t‖ ^ 2 =
        ∑ a : TuplePair M 1 1,
          (GoldbachLiLiuFourier.phase (-((((2 ^ L₁ : ℕ) : ℤ) * gap a : ℤ) : ℝ) * t)).re := by
    rw [dyadic_diff_shift hL t]
    have hnorm : ‖dyadic M ((2 : ℝ) ^ L₁ * t)‖ ^ 2 =
        (dyadic M ((2 : ℝ) ^ L₁ * t) * conj (dyadic M ((2 : ℝ) ^ L₁ * t))).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm]
    have hmul : dyadic M ((2 : ℝ) ^ L₁ * t) * conj (dyadic M ((2 : ℝ) ^ L₁ * t)) =
        ∑ a : TuplePair M 1 1,
          GoldbachLiLiuFourier.phase (-((((2 ^ L₁ : ℕ) : ℤ) * gap a : ℤ) : ℝ) * t) := by
      unfold dyadic
      rw [map_sum, sum_mul_sum, ← Fintype.sum_prod_type']
      apply Finset.sum_bij (fun (p : Fin M × Fin M) _ => (fun _ : Fin 1 => p.1, fun _ : Fin 1 => p.2))
      · intro _ _; exact mem_univ _
      · intro p₁ _ p₂ _ heq
        have h1 := congrArg (fun x => x.1 0) heq
        have h2 := congrArg (fun x => x.2 0) heq
        exact Prod.ext h1 h2
      · intro a _
        exact ⟨(a.1 0, a.2 0), mem_univ _, Prod.ext (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; rfl)⟩
      · intro p _
        unfold GoldbachLiLiuFourier.phase gap GoldbachLiLiuZeroGap.total
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1
        simp only [Fin.sum_univ_one]
        push_cast
        ring
    rw [hmul, Complex.re_sum]
  have hint_eq : (∫ t in Set.Ioc (0 : ℝ) 1, F t * ‖dyadic L₂ t - dyadic L₁ t‖ ^ 2) =
      ∑ a : TuplePair M 1 1, primeDifferenceWeight N B (((2 ^ L₁ : ℕ) : ℤ) * gap a) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro a _
      have hr := realCorrelation_eq_primeDifferenceWeight N B (((2 ^ L₁ : ℕ) : ℤ) * gap a)
      rw [← hr]
      unfold realCorrelation
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only [F]
      congr 2
    · intro a _
      exact (hFcont.mul (Complex.continuous_re.comp (by unfold GoldbachLiLiuFourier.phase; fun_prop))).integrableOn_Ioc
  change (∫ t in Set.Ioc (0 : ℝ) 1, F t * ‖dyadic L₂ t - dyadic L₁ t‖ ^ 2) ≤ _
  rw [hint_eq]
  rw [← sum_filter_add_sum_filter_not (univ : Finset (TuplePair M 1 1)) (fun a => gap a = 0)]
  have hzero : (∑ a ∈ (univ : Finset (TuplePair M 1 1)).filter (fun a => gap a = 0),
      primeDifferenceWeight N B (((2 ^ L₁ : ℕ) : ℤ) * gap a)) =
      (M : ℝ) * primeDifferenceWeight N B 0 := by
    have hcongr : ∀ a ∈ (univ : Finset (TuplePair M 1 1)).filter (fun a => gap a = 0),
        primeDifferenceWeight N B (((2 ^ L₁ : ℕ) : ℤ) * gap a) = primeDifferenceWeight N B 0 := by
      intro a ha
      rw [(mem_filter.mp ha).2, mul_zero]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
    have hfilt : (univ : Finset (TuplePair M 1 1)).filter (fun a => gap a = 0) =
        GoldbachLiLiuZeroGap.zeroPairs M 1 1 := by
      ext a
      simp only [mem_filter, mem_univ, true_and, GoldbachLiLiuZeroGap.zeroPairs]
      unfold gap
      rw [sub_eq_zero, Int.natCast_inj, eq_comm]
    rw [hfilt, GoldbachLiLiuZeroGap.zeroPairs_one_one M]
  rw [hzero]
  apply add_le_add le_rfl
  let T := (univ : Finset (TuplePair M 1 1)).filter (fun a => gap a ≠ 0)
  have hT_eq : (univ : Finset (TuplePair M 1 1)).filter (fun a => ¬ gap a = 0) = T := rfl
  rw [hT_eq]
  by_cases hM : M = 0
  · have hTempty : T = ∅ := by
      ext a
      simp only [T, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hlt := (a.1 0).isLt
      omega
    rw [hTempty, hM]
    simp
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hsing_pow (k n : ℕ) (hn : n ≠ 0) :
        Binary13.Products.singular (2 ^ k * n) = Binary13.Products.singular n := by
      unfold Binary13.Products.singular
      congr 1
      ext p
      simp only [mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, pow_eq_zero_iff',
        OfNat.ofNat_ne_zero, false_and, false_or]
      constructor
      · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
        refine ⟨⟨hp, ?_, hn⟩, hp2⟩
        have hcop : Nat.Coprime p (2 ^ k) :=
          (hp.coprime_iff_not_dvd.mpr (fun h2 => by
            have := Nat.le_of_dvd (by decide) h2; omega)).pow_right k
        exact hcop.dvd_of_dvd_mul_left hdvd
      · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
        exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd _, hn⟩, hp2⟩
    calc
      ∑ a ∈ T, primeDifferenceWeight N B (((2 ^ L₁ : ℕ) : ℤ) * gap a)
          ≤ ∑ a ∈ T, (8008 / 1000 : ℝ) * Binary13.Products.dO *
              Binary13.Products.singular ((((2 ^ L₁ : ℕ) : ℤ) * gap a).natAbs) * (N : ℝ) := by
            apply sum_le_sum
            intro a ha
            have hne : (((2 ^ L₁ : ℕ) : ℤ) * gap a) ≠ 0 :=
              mul_ne_zero (by positivity) (mem_filter.mp ha).2
            exact hP _ hne
      _ = (8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ) *
            ∑ a ∈ T, Binary13.Products.singular (gap a).natAbs := by
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro a ha
            have hne : (gap a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mem_filter.mp ha).2
            rw [Int.natAbs_mul, Int.natAbs_natCast, hsing_pow L₁ _ hne]
            ring
      _ = (8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ) *
            ((M : ℝ) ^ 2 * averageOn M 1 1 (Iic (4 * 2 ^ M))) := by
            rw [averageOn_eq_singular (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)]
            congr 1
            dsimp only [T]
            field_simp [hMpos.ne']

theorem small_prime_energy_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∫ t in (0 : ℝ)..1,
        ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (Nat.log 2 N : ℂ)‖ ^ 2 ≤
          (1 / 10000000 : ℝ) * (2 * (N : ℝ)) := by
  have hB_tend : Tendsto (fun N : ℕ => endpoint N 30) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    have hjw_pos : (0 : ℝ) < Goldbach.eW.jw := by norm_num [Goldbach.eW.jw]
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ Goldbach.eW.jw) atTop atTop :=
      (tendsto_rpow_atTop hjw_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [endpoint_thirty_eventually, hpow.eventually_ge_atTop (k : ℝ)] with N hEnd hBig
    have hk : (k : ℝ) ≤ (endpoint N 30 : ℝ) := hBig.trans hEnd.1
    exact_mod_cast hk
  have hjw_lt : Goldbach.eW.jw < 1 := by
    norm_num [Goldbach.eW.jw]
  have hsmall_pow : Tendsto (fun N : ℕ => (N : ℝ) ^ Goldbach.eW.jw * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 0) := by
    have hs : 0 < (1 - Goldbach.eW.jw : ℝ) := by linarith
    have hlo := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply hlo.congr'
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [Function.comp_apply, Real.rpow_two]
    rw [Real.rpow_sub hN0, Real.rpow_one]
    field_simp [hN0.ne', (Real.rpow_pos_of_pos hN0 Goldbach.eW.jw).ne']
  have htheta : Tendsto (fun N : ℕ => Chebyshev.theta (N : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have hGram2 : ∀ᶠ L : ℕ in atTop,
      Binary13.Products.dO * averageOn L 1 1 (Iic (4 * 2 ^ L)) < 2 := by
    have hcap : GoldbachLiLiuFourier.binaryGramLimit < 2 := by
      have hb := GoldbachLiLiuFourier.binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
      linarith
    exact GoldbachLiLiuFourier.binaryGram_tendsto.eventually_lt_const hcap
  filter_upwards [endpoint_thirty_eventually, hB_tend.eventually eventual_primeDifferenceWeight_le_for_cutoff_eight008,
    hB_tend.eventually (htheta.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)),
    natLog_tendsto.eventually hGram2,
    hsmall_pow.eventually_lt_const (show (0 : ℝ) < 1 / 100000000 by norm_num),
    eventually_ge_atTop 16, natLog_tendsto.eventually_ge_atTop 10,
    hB_tend.eventually (eventually_ge_atTop 4)]
    with N hEnd hP_B hθ_B hAvL hsp hN hL10 hB4
  set B := endpoint N 30
  set B₀ := ⌊(B : ℝ) ^ Goldbach.eW.jw⌋₊
  set L := Nat.log 2 N
  have hBN : B ≤ N := endpoint_le (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB0pos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hLpos : 0 < L := by omega
  have hB₀B : B₀ ≤ B := by
    apply Nat.floor_le_of_le
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    exact (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)).trans_eq (Real.rpow_one _)
  let w₁ (k : ℕ) : ℝ := if k ≤ B₀ then pw k else 0
  let w₂ := LinnikFirstInput.clippedWeight B₀
  have hdiff (t : ℝ) : Sp N t - clippedCircleWave N t = wave B w₁ t + wave B w₂ t := by
    unfold Sp clippedCircleWave wave LinnikFirstInput.clippedWeight w₁ w₂
    have hsplit : ∑ p ∈ range (N + 1), (pw p : ℂ) * ph ((p : ℝ) * t) -
        ∑ p ∈ range (N + 1), ((if B < p ∧ Nat.Prime p then Real.log (p : ℝ) else 0 : ℝ) : ℂ) *
          GoldbachLiLiuFourier.phase ((p : ℝ) * t) =
        ∑ p ∈ range (B + 1), (pw p : ℂ) * GoldbachLiLiuFourier.phase ((p : ℝ) * t) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_rng : range (B + 1) ⊆ range (N + 1) := Finset.range_mono (by omega)
      rw [← sum_subset hsub_rng]
      · apply sum_congr rfl
        intro p hp
        have hpB : p ≤ B := Nat.lt_succ_iff.mp (mem_range.mp hp)
        have hnot : ¬ (B < p ∧ Nat.Prime p) := by omega
        simp [hnot, ph, GoldbachLiLiuFourier.phase]
      · intro p hp hnot
        have hpB : B < p := by
          simp only [mem_range] at hnot
          omega
        by_cases hpr : Nat.Prime p <;> simp [pw, hpB, hpr, ph, GoldbachLiLiuFourier.phase]
    rw [hsplit, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro p _
    dsimp only [w₁, w₂, LinnikFirstInput.clippedWeight]
    by_cases hle : p ≤ B₀
    · have hgt : ¬ B₀ < p := by omega
      simp only [hle, hgt, ↓reduceIte, false_and, Complex.ofReal_zero, zero_mul, add_zero]
    · have hgt : B₀ < p := by omega
      by_cases hpr : Nat.Prime p
      · simp only [pw, hle, hgt, hpr, ↓reduceIte, and_self, Complex.ofReal_zero, zero_mul, zero_add]
      · simp only [pw, hle, hgt, hpr, ↓reduceIte, and_false, Complex.ofReal_zero, zero_mul, zero_add]
  have hI1 : ∫ t in (0 : ℝ)..1, ‖wave B w₁ t‖ ^ 2 ≤ (2 / 100000000 : ℝ) * (N : ℝ) := by
    have hP := Conjectures.Goldbach.ContinuousParseval B w₁
    change ∫ t in (0 : ℝ)..1, ‖wave B w₁ t‖ ^ 2 = ∑ k ∈ range (B + 1), (w₁ k) ^ 2 at hP
    rw [hP]
    have hsum : ∑ k ∈ range (B + 1), (w₁ k) ^ 2 ≤ ((B₀ : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by
      have hsub : (range (B + 1)).filter (fun k => k ≤ B₀) ⊆ range (B₀ + 1) := by
        intro k hk; rw [mem_range]; have := (mem_filter.mp hk).2; omega
      calc
        ∑ k ∈ range (B + 1), (w₁ k) ^ 2
            = ∑ k ∈ (range (B + 1)).filter (fun k => k ≤ B₀), (pw k) ^ 2 := by
              rw [sum_filter]
              apply sum_congr rfl
              intro k _; unfold w₁; split_ifs <;> simp
        _ ≤ ∑ k ∈ range (B₀ + 1), (Real.log (N : ℝ)) ^ 2 := by
              apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
              apply sum_le_sum
              intro k hk
              have hkN : k ≤ N := by
                have := Nat.lt_succ_iff.mp (mem_range.mp hk); omega
              unfold pw
              split_ifs with hpr
              · exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
                  (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hkN)) 2
              · simpa using sq_nonneg (Real.log (N : ℝ))
        _ = ((B₀ : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by
              simp [sum_const, nsmul_eq_mul]
    have hB₀le : (B₀ : ℝ) ≤ (N : ℝ) ^ Goldbach.eW.jw := by
      refine (Nat.floor_le (by positivity)).trans ?_
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBN) (by norm_num [Goldbach.eW.jw])
    have hB₀1 : (1 : ℝ) ≤ (N : ℝ) ^ Goldbach.eW.jw :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [Goldbach.eW.jw])
    have hlog2 : (Real.log (N : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
    have hsp' : (N : ℝ) ^ Goldbach.eW.jw * (Real.log (N : ℝ)) ^ 2 < (1 / 100000000 : ℝ) * (N : ℝ) :=
      (div_lt_iff₀ hN0).mp hsp
    have hle2 : ((B₀ : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 ≤
        2 * ((N : ℝ) ^ Goldbach.eW.jw * (Real.log (N : ℝ)) ^ 2) := by nlinarith
    linarith [hsum, hle2, hsp']
  have hI2 : ∫ t in (0 : ℝ)..1,
      ‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2 ≤
        (5 / 100000000 : ℝ) * (N : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hfull := full_binary_energy_le_of_average_eight008 (N := B) (L := L) (B := B₀)
      (by omega) hLpos (hP_B B₀ le_rfl)
    have hB2 : 0 < 2 * (B : ℝ) := by positivity
    have hmul := (div_le_iff₀ hB2).mp hfull
    have hdiag : primeDifferenceWeight B B₀ 0 / (2 * (B : ℝ) * (L : ℝ)) ≤ 1 := by
      have h0 := primeDifference_zero_le B B₀
      have hθ' : Chebyshev.theta (B : ℝ) < 2 * (B : ℝ) := (div_lt_iff₀ hB0pos).mp hθ_B
      have hlogB : Real.log (B : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hB0pos (by exact_mod_cast hBN)
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
      have hLlb : Real.log (N : ℝ) / Real.log 2 - 1 < (L : ℝ) :=
        (natLog_real_bounds (by omega : 1 ≤ N)).1
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlogN_le : Real.log (N : ℝ) ≤ (L : ℝ) := by
        have h1 : Real.log (N : ℝ) / Real.log 2 < (L : ℝ) + 1 := by linarith
        have h2 : Real.log (N : ℝ) < ((L : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
        have h3 : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
        have hL10R : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
        nlinarith
      rw [div_le_one (by positivity)]
      have h1 : primeDifferenceWeight B B₀ 0 ≤ 2 * (B : ℝ) * Real.log (B : ℝ) :=
        h0.trans (mul_le_mul_of_nonneg_right hθ'.le hlogB_nn)
      have h2 : 2 * (B : ℝ) * Real.log (B : ℝ) ≤ 2 * (B : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left (hlogB.trans hlogN_le) (by positivity)
      linarith
    have hav : (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn L 1 1 (Iic (4 * 2 ^ L)) ≤ 9 := by
      have : Binary13.Products.dO * averageOn L 1 1 (Iic (4 * 2 ^ L)) ≤ 2 := hAvL.le
      nlinarith
    have hBsmall : (B : ℝ) ≤ (N : ℝ) / (2 ^ 29 : ℝ) := hEnd.2
    calc
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2
          ≤ (primeDifferenceWeight B B₀ 0 / (2 * (B : ℝ) * (L : ℝ)) +
              (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn L 1 1 (Iic (4 * 2 ^ L))) * (2 * (B : ℝ)) := hmul
      _ ≤ 10 * (2 * (B : ℝ)) := by nlinarith
      _ ≤ 20 * ((N : ℝ) / (2 ^ 29 : ℝ)) := by linarith
      _ ≤ (5 / 100000000 : ℝ) * (N : ℝ) := by linarith [hN0]
  have hpt (t : ℝ) :
      ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2 ≤
        2 * ‖wave B w₁ t‖ ^ 2 + 2 * (‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2) := by
    rw [hdiff t, G2_eq_dyadic]
    have hsq : ‖wave B w₁ t + wave B w₂ t‖ ^ 2 ≤ 2 * ‖wave B w₁ t‖ ^ 2 + 2 * ‖wave B w₂ t‖ ^ 2 := by
      have h1 := norm_sq_add_le_weighted 1 zero_lt_one (wave B w₁ t) (wave B w₂ t)
      norm_num at h1; exact h1
    have hdy : ‖dyadic L t / (L : ℂ)‖ ^ 2 ≤ 1 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_dyadic_div_le hLpos t) 2).trans_eq (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖dyadic L t / (L : ℂ)‖)
    nlinarith [sq_nonneg ‖wave B w₁ t‖, sq_nonneg ‖wave B w₂ t‖]
  have hcontL : Continuous (fun t => ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) := by
    have hSp : Continuous (Sp N) := by unfold Sp ph; fun_prop
    have hG2 : Continuous (G2 N) := by unfold G2 ph; fun_prop
    have hC : Continuous (clippedCircleWave N) := wave_continuous N _
    exact ((hSp.sub hC).norm.pow 2).mul ((hG2.div_const _).norm.pow 2)
  have hcont1 : Continuous (fun t => ‖wave B w₁ t‖ ^ 2) := (wave_continuous B w₁).norm.pow 2
  have hcont2 : Continuous (fun t => ‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2) :=
    ((wave_continuous B w₂).norm.pow 2).mul (((dyadic_continuous L).div_const _).norm.pow 2)
  have hI1' : IntervalIntegrable (fun t => 2 * ‖wave B w₁ t‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hcont1).intervalIntegrable 0 1
  have hI2' : IntervalIntegrable (fun t => 2 * (‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2)) volume 0 1 :=
    (continuous_const.mul hcont2).intervalIntegrable 0 1
  have hI12 : IntervalIntegrable (fun t => 2 * ‖wave B w₁ t‖ ^ 2 +
      2 * (‖wave B w₂ t‖ ^ 2 * ‖dyadic L t / (L : ℂ)‖ ^ 2)) volume 0 1 :=
    hI1'.add hI2'
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hcontL.intervalIntegrable 0 1) hI12 (fun t _ => hpt t)
  rw [intervalIntegral.integral_add hI1' hI2',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith [hmono, hI1, hI2]

private theorem Sp_continuous (N : ℕ) : Continuous (Sp N) := by
  unfold Sp ph
  exact continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        continuous_const)))

private theorem G2_continuous (N : ℕ) : Continuous (G2 N) := by
  unfold G2 ph
  exact continuous_finsetSum _ (fun k _ =>
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        continuous_const))

set_option maxHeartbeats 800000 in

theorem full_to_clipped_midLen_bridge :
    ∀ᶠ N : ℕ in atTop,
      ∫ t in (0 : ℝ)..1, ‖Sp N t * (G2 N t / (Nat.log 2 N : ℂ)) ^ 3‖ ^ 2 ≤
        (1 + 1 / 500 : ℝ) * (∫ t in (0 : ℝ)..1,
          ‖clippedCircleWave N t‖ ^ 2 * ‖dyadic (midLen N) t / (midLen N : ℂ)‖ ^ 6) +
          (1 / 500 : ℝ) * (2 * (N : ℝ)) := by
  let ε : ℝ := 1 / 500
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨C_av, hCav, hAv⟩ := averageOn_one_one_bounded
  let η : ℝ := 1 / 1000
  have hη : 0 < η := by norm_num [η]
  have hηε : η ≤ ε / 2 := by norm_num [η, ε]
  let K : ℝ := 1 + 1 / η
  have hK : 0 < K := by norm_num [K, η]
  have hgap0 : Tendsto (fun N : ℕ => ((Nat.log 2 N - midLen N : ℕ) : ℝ) / (Nat.log 2 N : ℝ))
      atTop (𝓝 0) := midLen_gap_div_tendsto
  have htheta : Tendsto (fun N : ℕ => Chebyshev.theta (N : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have hGram2 : ∀ᶠ L : ℕ in atTop,
      Binary13.Products.dO * averageOn L 1 1 (Iic (4 * 2 ^ L)) < 2 := by
    have hcap : GoldbachLiLiuFourier.binaryGramLimit < 2 := by
      have hb := GoldbachLiLiuFourier.binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
      linarith
    exact GoldbachLiLiuFourier.binaryGram_tendsto.eventually_lt_const hcap
  let δ_gap : ℝ := min (1 / 2) (ε / (1000 * K * (12 + C_av)))
  have hδgap : 0 < δ_gap := lt_min (by norm_num) (by positivity)
  filter_upwards [small_prime_energy_eventually, endpoint_thirty_eventually,
    eventual_primeDifferenceWeight_le_for_cutoff_eight008,
    htheta.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    midLen_tendsto.eventually hGram2,
    hgap0.eventually_lt_const hδgap,
    eventually_ge_atTop 16, natLog_tendsto.eventually_ge_atTop 10,
    midLen_tendsto.eventually_ge_atTop 1]
    with N hSmall hEnd hP_N hθ_N hAvM hGap hN hL10 hM1
  set L := Nat.log 2 N
  set Lm := midLen N
  set B := endpoint N 30
  have hLmL : Lm ≤ L := midLen_le_log N
  have hLpos : 0 < L := by omega
  have hLmpos : 0 < Lm := hM1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLmR : (0 : ℝ) < Lm := by exact_mod_cast hLmpos
  have hB_ge : ⌊(N : ℝ) ^ Goldbach.eW.jw⌋₊ ≤ B := by
    apply Nat.floor_le_of_le
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) ?_).trans hEnd.1
    norm_num [Goldbach.eW.jw]
  have hdiagN : primeDifferenceWeight N B 0 / (2 * (N : ℝ) * (L : ℝ)) ≤ 1 := by
    have h0 := primeDifference_zero_le N B
    have hθ' : Chebyshev.theta (N : ℝ) < 2 * (N : ℝ) := (div_lt_iff₀ hN0).mp hθ_N
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    have hLlb : Real.log (N : ℝ) / Real.log 2 - 1 < (L : ℝ) :=
      (natLog_real_bounds (by omega : 1 ≤ N)).1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogN_le : Real.log (N : ℝ) ≤ (L : ℝ) := by
      have h1 : Real.log (N : ℝ) / Real.log 2 < (L : ℝ) + 1 := by linarith
      have h2 : Real.log (N : ℝ) < ((L : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
      have h3 : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hL10R : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
      nlinarith
    rw [div_le_one (by positivity)]
    have h1 : primeDifferenceWeight N B 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) :=
      h0.trans (mul_le_mul_of_nonneg_right hθ'.le hlogN_nn)
    have h2 : 2 * (N : ℝ) * Real.log (N : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN_le (by positivity)
    linarith
  have hdiagLm : primeDifferenceWeight N B 0 / (2 * (N : ℝ) * (Lm : ℝ)) ≤ 2 := by
    have hgap_half : ((L - Lm : ℕ) : ℝ) / (L : ℝ) < 1 / 2 := hGap.trans_le (min_le_left _ _)
    have hsub : ((L - Lm : ℕ) : ℝ) = (L : ℝ) - (Lm : ℝ) := Nat.cast_sub hLmL
    rw [hsub, div_lt_iff₀ hLR] at hgap_half
    have hLm_half : (L : ℝ) / 2 < (Lm : ℝ) := by linarith
    have h1 := (div_le_one (show 0 < 2 * (N : ℝ) * (L : ℝ) by positivity)).mp hdiagN
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hBinLm : ∫ t in (0 : ℝ)..1,
      ‖clippedCircleWave N t‖ ^ 2 * ‖dyadic Lm t / (Lm : ℂ)‖ ^ 2 ≤ 12 * (2 * (N : ℝ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hfull := full_binary_energy_le_of_average_eight008 (N := N) (L := Lm) (B := B)
      (by omega) hLmpos (hP_N B hB_ge)
    have hmul := (div_le_iff₀ (show 0 < 2 * (N : ℝ) by positivity)).mp hfull
    have hav : (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn Lm 1 1 (Iic (4 * 2 ^ Lm)) ≤ 9 := by
      have : Binary13.Products.dO * averageOn Lm 1 1 (Iic (4 * 2 ^ Lm)) ≤ 2 := hAvM.le
      nlinarith
    have h12 : primeDifferenceWeight N B 0 / (2 * (N : ℝ) * (Lm : ℝ)) +
        (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn Lm 1 1 (Iic (4 * 2 ^ Lm)) ≤ 12 := by
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right h12 (by positivity))
  have hDiffDy : ∫ t in (0 : ℝ)..1,
      ‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2 ≤
        (((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (1 + 5 * C_av) * (2 * (N : ℝ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hsh := shifted_dyadic_energy_le (N := N) (B := B) (L₁ := Lm) (L₂ := L) (by omega) hLmL (hP_N B hB_ge)
    have hrew : (∫ t in Set.Ioc (0 : ℝ) 1,
        ‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) =
        (∫ t in Set.Ioc (0 : ℝ) 1,
          ‖clippedCircleWave N t‖ ^ 2 * ‖dyadic L t - dyadic Lm t‖ ^ 2) / (L : ℝ) ^ 2 := by
      rw [← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      rw [norm_div, Complex.norm_natCast, div_pow, mul_div_assoc]
    rw [hrew]
    apply (div_le_div_of_nonneg_right hsh (sq_nonneg (L : ℝ))).trans
    have hgap_le1 : ((L - Lm : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one hLR]
      exact_mod_cast Nat.sub_le L Lm
    have hgap_nn : 0 ≤ ((L - Lm : ℕ) : ℝ) / (L : ℝ) := by positivity
    have h0le : primeDifferenceWeight N B 0 ≤ 2 * (N : ℝ) * (L : ℝ) :=
      (div_le_one (by positivity)).mp hdiagN
    have h1 : ((L - Lm : ℕ) : ℝ) * primeDifferenceWeight N B 0 / (L : ℝ) ^ 2 ≤
        (((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (2 * (N : ℝ)) := by
      have hstep := mul_le_mul_of_nonneg_left h0le (Nat.cast_nonneg (L - Lm))
      calc
        ((L - Lm : ℕ) : ℝ) * primeDifferenceWeight N B 0 / (L : ℝ) ^ 2
            ≤ ((L - Lm : ℕ) : ℝ) * (2 * (N : ℝ) * (L : ℝ)) / (L : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hstep (sq_nonneg _)
        _ = (((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (2 * (N : ℝ)) := by
              field_simp [hLR.ne']
    have h2 : (8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ) *
          (((L - Lm : ℕ) : ℝ) ^ 2 * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm)))) / (L : ℝ) ^ 2 ≤
        (((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (5 * C_av) * (2 * (N : ℝ)) := by
      have hAvM' : Binary13.Products.dO * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm))) ≤ C_av :=
        hAv (L - Lm)
      have hsq_le : (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 ≤ ((L - Lm : ℕ) : ℝ) / (L : ℝ) := by
        nlinarith
      calc
        _ = (4004 / 1000 : ℝ) * (Binary13.Products.dO * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm)))) *
              (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 * (2 * (N : ℝ)) := by
              field_simp [hLR.ne']; ring
        _ ≤ (5 : ℝ) * C_av * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (2 * (N : ℝ)) := by
              have h4 : (4004 / 1000 : ℝ) * (Binary13.Products.dO * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm)))) ≤
                  5 * C_av := by nlinarith
              have h4nn : 0 ≤ (4004 / 1000 : ℝ) * (Binary13.Products.dO * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm)))) := by
                have hdo := Binary13.Products.qQ.le
                have hav_nn : 0 ≤ averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm))) := by
                  rw [averageOn_eq_singular (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)]
                  exact div_nonneg (sum_nonneg (fun _ _ => (Binary13.Products.Qy _).le)) (by positivity)
                positivity
              have hmul1 : (4004 / 1000 : ℝ) * (Binary13.Products.dO * averageOn (L - Lm) 1 1 (Iic (4 * 2 ^ (L - Lm)))) *
                    (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 ≤
                  (5 * C_av) * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) :=
                mul_le_mul h4 hsq_le (sq_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
        _ = _ := by ring
    rw [add_div]
    linarith
  -- Pointwise decomposition: Sp * z_L^3 = S_clip * z_Lm^3 + [(Sp - S_clip) * z_L^3 + S_clip * (z_L^3 - z_Lm^3)]
  let zL (t : ℝ) : ℂ := dyadic L t / (L : ℂ)
  let zM (t : ℝ) : ℂ := dyadic Lm t / (Lm : ℂ)
  have hpt (t : ℝ) :
      ‖Sp N t * (G2 N t / (L : ℂ)) ^ 3‖ ^ 2 ≤
        (1 + η) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) +
        (2 * K) * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) +
        (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) +
        (36 * K) * (‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) := by
    have hsplit : Sp N t * (G2 N t / (L : ℂ)) ^ 3 =
        clippedCircleWave N t * (zM t) ^ 3 +
          ((Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3 +
            clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3)) := by
      rw [G2_eq_dyadic]; dsimp only [zL]; ring
    rw [hsplit]
    have hw := norm_sq_add_le_weighted η hη (clippedCircleWave N t * (zM t) ^ 3)
      ((Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3 +
        clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3))
    have hmain_norm : ‖clippedCircleWave N t * (zM t) ^ 3‖ ^ 2 =
        ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6 := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
    have hrem : ‖(Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3 +
          clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3)‖ ^ 2 ≤
        2 * ‖(Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3‖ ^ 2 +
        2 * ‖clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3)‖ ^ 2 := by
      have h1 := norm_sq_add_le_weighted 1 zero_lt_one
        ((Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3)
        (clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3))
      linarith
    have hrem1 : ‖(Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3‖ ^ 2 ≤
        ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2 := by
      rw [norm_mul, norm_pow, mul_pow, G2_eq_dyadic]
      have hd : ‖dyadic L t / (L : ℂ)‖ ≤ 1 := norm_dyadic_div_le hLpos t
      have hpow6 : (‖dyadic L t / (L : ℂ)‖ ^ 3) ^ 2 ≤ ‖dyadic L t / (L : ℂ)‖ ^ 2 := by
        have h4 : ‖dyadic L t / (L : ℂ)‖ ^ 4 ≤ 1 :=
          (pow_le_pow_left₀ (norm_nonneg _) hd 4).trans_eq (by norm_num)
        have : (‖dyadic L t / (L : ℂ)‖ ^ 3) ^ 2 = ‖dyadic L t / (L : ℂ)‖ ^ 4 * ‖dyadic L t / (L : ℂ)‖ ^ 2 := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans_eq (one_mul _)
      exact mul_le_mul_of_nonneg_left hpow6 (sq_nonneg _)
    have hsubz : zL t - zM t =
        (dyadic L t - dyadic Lm t) / (L : ℂ) -
          ((((L - Lm : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) * zM t := by
      dsimp only [zL, zM]
      have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      have hLmne : (Lm : ℂ) ≠ 0 := by exact_mod_cast hLmpos.ne'
      have hcast : (((L - Lm : ℕ) : ℝ) : ℂ) = (L : ℂ) - (Lm : ℂ) := by
        rw [Nat.cast_sub hLmL, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [Complex.ofReal_div, hcast, Complex.ofReal_natCast]
      field_simp [hLne, hLmne]
      ring
    have hcube : ‖(zL t) ^ 3 - (zM t) ^ 3‖ ^ 2 ≤
        18 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2 +
        18 * ((((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 * ‖zM t‖ ^ 2) := by
      have hc := norm_cube_sub_le (norm_dyadic_div_le hLpos t) (norm_dyadic_div_le hLmpos t)
      have hc2 : ‖(zL t) ^ 3 - (zM t) ^ 3‖ ^ 2 ≤ 9 * ‖zL t - zM t‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hc 2
        linarith
      have h2 := norm_sq_add_le_weighted 1 zero_lt_one ((dyadic L t - dyadic Lm t) / (L : ℂ))
        (-(((((L - Lm : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) * zM t))
      rw [← sub_eq_add_neg, ← hsubz, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ((L - Lm : ℕ) : ℝ) / (L : ℝ)), mul_pow] at h2
      linarith
    have hrem2 : ‖clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3)‖ ^ 2 ≤
        18 * (‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) +
        18 * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) := by
      rw [norm_mul, mul_pow]
      have := mul_le_mul_of_nonneg_left hcube (sq_nonneg ‖clippedCircleWave N t‖)
      linarith
    rw [hmain_norm] at hw
    have hrem_tot : ‖(Sp N t - clippedCircleWave N t) * (G2 N t / (L : ℂ)) ^ 3 +
          clippedCircleWave N t * ((zL t) ^ 3 - (zM t) ^ 3)‖ ^ 2 ≤
        2 * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) +
        36 * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) +
        36 * (‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) := by
      linarith
    have hKmul := mul_le_mul_of_nonneg_left hrem_tot hK.le
    change ‖clippedCircleWave N t * zM t ^ 3 + _‖ ^ 2 ≤ _
    have hKeq : 1 + 1 / η = K := rfl
    rw [hKeq] at hw
    linarith [hw, hKmul]
  -- Integrate hpt over 0..1
  have hSpC : Continuous (Sp N) := Sp_continuous N
  have hG2C : Continuous (G2 N) := G2_continuous N
  have hClipC : Continuous (clippedCircleWave N) := wave_continuous N _
  have hDyLC : Continuous (dyadic L) := dyadic_continuous L
  have hDyMC : Continuous (dyadic Lm) := dyadic_continuous Lm
  have hcL : Continuous (fun t => ‖Sp N t * (G2 N t / (L : ℂ)) ^ 3‖ ^ 2) :=
    (hSpC.mul ((hG2C.div_const _).pow 3)).norm.pow 2
  have hc1 : Continuous (fun t => ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) :=
    (hClipC.norm.pow 2).mul ((hDyMC.div_const _).norm.pow 6)
  have hc2 : Continuous (fun t => ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) :=
    ((hSpC.sub hClipC).norm.pow 2).mul ((hG2C.div_const _).norm.pow 2)
  have hc3 : Continuous (fun t => ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) :=
    (hClipC.norm.pow 2).mul ((hDyMC.div_const _).norm.pow 2)
  have hc4 : Continuous (fun t => ‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) :=
    (hClipC.norm.pow 2).mul (((hDyLC.sub hDyMC).div_const _).norm.pow 2)
  have hi1 : IntervalIntegrable (fun t => (1 + η) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6)) volume 0 1 :=
    (continuous_const.mul hc1).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => (2 * K) * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2)) volume 0 1 :=
    (continuous_const.mul hc2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t => (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2)) volume 0 1 :=
    (continuous_const.mul hc3).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun t => (36 * K) * (‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2)) volume 0 1 :=
    (continuous_const.mul hc4).intervalIntegrable 0 1
  have hi12 : IntervalIntegrable (fun t => (1 + η) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) +
      (2 * K) * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2)) volume 0 1 := hi1.add hi2
  have hi123 : IntervalIntegrable (fun t => (1 + η) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) +
      (2 * K) * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) +
      (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2)) volume 0 1 := hi12.add hi3
  have hi1234 : IntervalIntegrable (fun t => (1 + η) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) +
      (2 * K) * (‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) +
      (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) +
      (36 * K) * (‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2)) volume 0 1 := hi123.add hi4
  have hmono := intervalIntegral.integral_mono_on zero_le_one (hcL.intervalIntegrable 0 1) hi1234
    (fun t _ => hpt t)
  rw [intervalIntegral.integral_add hi123 hi4, intervalIntegral.integral_add hi12 hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hη_bound : 1 + η ≤ 1 + ε := by norm_num [η, ε]
  have hMain_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity)
  have hT1 : (1 + η) * (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) ≤
      (1 + ε) * (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 6) :=
    mul_le_mul_of_nonneg_right hη_bound hMain_nn
  have hT2 : (2 * K) * (∫ t in (0 : ℝ)..1, ‖Sp N t - clippedCircleWave N t‖ ^ 2 * ‖G2 N t / (L : ℂ)‖ ^ 2) ≤
      (ε / 3) * (2 * (N : ℝ)) := by
    have hKε : 2 * K * (1 / 10000000 : ℝ) ≤ ε / 3 := by
      norm_num [K, η, ε]
    calc
      _ ≤ (2 * K) * ((1 / 10000000 : ℝ) * (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = (2 * K * (1 / 10000000 : ℝ)) * (2 * (N : ℝ)) := by ring
      _ ≤ (ε / 3) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_right hKε (by positivity)
  have hgap_bound : ((L - Lm : ℕ) : ℝ) / (L : ℝ) ≤ ε / (1000 * K * (12 + C_av)) :=
    hGap.le.trans (min_le_right _ _)
  have hgap_le1 : ((L - Lm : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLR]; exact_mod_cast Nat.sub_le L Lm
  have hgap_sq : (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2 ≤ ((L - Lm : ℕ) : ℝ) / (L : ℝ) := by
    nlinarith [show 0 ≤ ((L - Lm : ℕ) : ℝ) / (L : ℝ) by positivity]
  have hT34 : (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) *
        (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) +
      (36 * K) * (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) ≤
      (2 * ε / 3) * (2 * (N : ℝ)) := by
    have h3 : (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) *
        (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖zM t‖ ^ 2) ≤
        (432 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := by
      calc
        _ ≤ (36 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (12 * (2 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hBinLm (by positivity)
        _ = (432 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ^ 2) * (2 * (N : ℝ)) := by ring
        _ ≤ (432 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := by
              gcongr
    have h4 : (36 * K) * (∫ t in (0 : ℝ)..1, ‖clippedCircleWave N t‖ ^ 2 * ‖(dyadic L t - dyadic Lm t) / (L : ℂ)‖ ^ 2) ≤
        (36 * K * (1 + 5 * C_av) * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := by
      calc
        _ ≤ (36 * K) * ((((L - Lm : ℕ) : ℝ) / (L : ℝ)) * (1 + 5 * C_av) * (2 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hDiffDy (by positivity)
        _ = _ := by ring
    have hcoeff : (432 * K + 36 * K * (1 + 5 * C_av)) * (((L - Lm : ℕ) : ℝ) / (L : ℝ)) ≤ 2 * ε / 3 := by
      have hposD : 0 < 1000 * K * (12 + C_av) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hgap_bound (show 0 ≤ 432 * K + 36 * K * (1 + 5 * C_av) by positivity)
      have h2 : (432 * K + 36 * K * (1 + 5 * C_av)) * (ε / (1000 * K * (12 + C_av))) ≤ 2 * ε / 3 := by
        rw [mul_div_assoc', div_le_iff₀ hposD]
        nlinarith [hK, hCav, hε]
      exact h1.trans h2
    have hsum34 : (432 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) +
        (36 * K * (1 + 5 * C_av) * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) =
        ((432 * K + 36 * K * (1 + 5 * C_av)) * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := by ring
    calc
      _ ≤ (432 * K * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) +
            (36 * K * (1 + 5 * C_av) * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := by
            exact add_le_add h3 h4
      _ = ((432 * K + 36 * K * (1 + 5 * C_av)) * (((L - Lm : ℕ) : ℝ) / (L : ℝ))) * (2 * (N : ℝ)) := hsum34
      _ ≤ (2 * ε / 3) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith [hmono, hT1, hT2, hT34]

end MidLenBridge

/-!
Section 3: Ten certified GRH transfer-matrix tilts and measure bound on the
complement of the mod-3 orbit body.
-/

section GrhTransferBody

open GoldbachLiLiuTransferArithmetic GoldbachLiLiuFourier


def grhTilt01 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨8978, 10000, 0, 1, 71322, 100000⟩
def grhGrid01 : Array ℤ := #[
  9223372036854775808, 9209382588309156864, 9179086768102694912, 9126680217667416064,
  9058851329391739904, 8967818300527839232, 8863099516391150592, 8740313502207090688,
  8606212251843392512, 8453658239090929664, 8292805770950239232, 8120919653835393024,
  7943963503411966976, 7757952405056683008, 7570345624356226048, 7379926611877045248,
  7191239642180620288, 7000675577344356352, 6815160360805063680, 6634735270189241344,
  6462192307031605248, 6296753669354490880, 6141746316745659392, 5998067217844963328,
  5866855570969862144, 5747575591351052288, 5642465377562595328, 5552903114562452480,
  5478688110850177024, 5420440910746389504, 5378350582504690688, 5353862274719036416,
  5345917321603792896, 5353862274719035392, 5378350582504690688, 5420440910746388480,
  5478688110850176000, 5552903114562453504, 5642465377562595328, 5747575591351052288,
  5866855570969863168, 5998067217844963328, 6141746316745659392, 6296753669354490880,
  6462192307031604224, 6634735270189240320, 6815160360805063680, 7000675577344356352,
  7191239642180618240, 7379926611877043200, 7570345624356225024, 7757952405056683008,
  7943963503411966976, 8120919653835393024, 8292805770950239232, 8453658239090929664,
  8606212251843392512, 8740313502207088640, 8863099516391150592, 8967818300527839232,
  9058851329391739904, 9126680217667416064, 9179086768102694912, 9209382588309156864]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid01_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt01 grhGrid01 = true := by decide +kernel

def grhTilt02 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨9000, 10000, 1105, 10000, 71705, 100000⟩
def grhGrid02 : Array ℤ := #[
  9118332877240468480, 9171701707827209216, 9208891469211398144, 9223372036854775808,
  9221177696525200384, 9193361764313779200, 9149288158806001664, 9083215818438974464,
  9002146797911842816, 8897023549143136256, 8779036237106129920, 8643758625103650816,
  8498281535074240512, 8336467286072088576, 8167666619911887872, 7988942931947710464,
  7806582534857272320, 7614679341298566144, 7422751339947472896, 7229315466214347776,
  7039144301420475392, 6849637381364447232, 6666564449337275392, 6489625685231678464,
  6321805192296301568, 6161109173382596608, 6011972718745510912, 5875002126058403840,
  5751426288223251456, 5641101879027383296, 5545670246928804864, 5466288023628374016,
  5402781992209110016, 5354428783992686592, 5322625415378194432, 5308712623124330496,
  5311532736136200192, 5331587893511796736, 5368211035039101952, 5422467342699071488,
  5492717927344199680, 5578269817560029184, 5678824943995347968, 5794665497166202880,
  5924116022999738368, 6065918442329127936, 6219465905593848832, 6383771612341273600,
  6557565986232545280, 6736590082078486528, 6922310489061588992, 7112088600856960000,
  7305531956386802688, 7497531808083637248, 7689816487351533568, 7878043625367441408,
  8063129272422734848, 8236898021160854528, 8404012095849174016, 8558699304528823296,
  8703569786432256000, 8830008494768350208, 8943823257610177536, 9038458011758145536]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid02_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt02 grhGrid02 = true := by decide +kernel

def grhTilt03 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨9102, 10000, 2610, 10000, 73416, 100000⟩
def grhGrid03 : Array ℤ := #[
  8640958871026979840, 8777064631076367360, 8899755579582531584, 9002711552080331776,
  9089958170131544064, 9152563490430087168, 9197960192408416256, 9219549492802457600,
  9223372036854775808, 9199227061416701952, 9157768345684697088, 9092897038465442816,
  9012062156380624896, 8906979840436967424, 8788190420524883968, 8650654708177698816,
  8502250768214467584, 8334414046750256128, 8159210846180092928, 7972970469652809728,
  7782923101089433600, 7583804820632531968, 7384633634403851264, 7183103507683343360,
  6984971903869005824, 6785740240417240064, 6593297538135027712, 6406604661204766720,
  6229471394836449280, 6059863800388998144, 5902302712276962304, 5756784674522503168,
  5625173384446173184, 5505544794984213504, 5401430650254281728, 5313645864137742336,
  5242328612881155072, 5187693980132993024, 5150184838394850304, 5131069899549706240,
  5129240945999644672, 5144820676217108480, 5177563392568038400, 5228775061560723456,
  5296542519535405056, 5381381284923039744, 5481811748701130752, 5598627095985307648,
  5729602270228248576, 5873493000673275904, 6029647038562615296, 6197770566225713152,
  6375807601920732160, 6561860744922328064, 6755009168971560960, 6953398184564737024,
  7155697584522940416, 7357225950143788032, 7559104681167975424, 7757695872741257216,
  7952993990721986560, 8138921683077274624, 8317873350730414080, 8484603765980427264]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid03_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt03 grhGrid03 = true := by decide +kernel

def grhTilt04 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨9431, 10000, 5015, 10000, 78675, 100000⟩
def grhGrid04 : Array ℤ := #[
  7379499557445994496, 7603944732010115072, 7823350697490358272, 8033980945963581440,
  8235288359754318848, 8421651115304020992, 8594693958783080448, 8748897011159571456,
  8886382521607012352, 8998985854611539968, 9092302737407426560, 9159709576441541632,
  9206323864290668544, 9223372036854775808, 9219309968271006720, 9187252942812637184,
  9134941748685844480, 9052360849859746816, 8951602331039034368, 8826293073646306304,
  8685742032402046976, 8521598841580530688, 8345992445404544000, 8153552152676464640,
  7953741065841784832, 7738622536444849152, 7520614416593085440, 7295613197624887296,
  7071886209130669056, 6843808951664537600, 6621075871610518528, 6400898972977049600,
  6189474564290659328, 5981859048196036608, 5786161014143741952, 5600934568950310912,
  5429916158402732032, 5270877093818134528, 5127993650236772352, 5001044607788869632,
  4891474089495539712, 4798167581643762688, 4723240837935407104, 4667560585297395712,
  4630610441167694848, 4613062250104585216, 4614388891980375040, 4636178999110713344,
  4676459985588435968, 4736226337795587072, 4813887343581046784, 4911270406248290304,
  5025363993297556480, 5157729729837027328, 5305263080472488960, 5469295902571860992,
  5646335983005986816, 5836858881203241984, 6037759568445616128, 6249159584734017536,
  6467684846502193152, 6692397907919735808, 6920525655621304320, 7150364560006316032]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid04_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt04 grhGrid04 = true := by decide +kernel

def grhTilt05 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨10929, 10000, 10929, 10000, 100401, 100000⟩
def grhGrid05 : Array ℤ := #[
  4095470946710284288, 4333226491011236352, 4585765315466179584, 4857916832431860736,
  5140896768644854784, 5441933147496173568, 5749031288215021568, 6065258049636646912,
  6381415270339339264, 6704622148027666432, 7021162507216173056, 7331387352566638592,
  7627626157785954304, 7912209325656284160, 8175806425774628864, 8415510904283998208,
  8627959559285680128, 8815386523488875520, 8970738513785168896, 9088531301327371264,
  9171394807345465344, 9215150298634156032, 9223372036854775808, 9188812744130202624,
  9120584324521759744, 9014128584868887552, 8877832243627835392, 8703776073290738688,
  8505654462458814464, 8275557091131908096, 8028308872781480960, 7756033056092409856,
  7474046929496715264, 7176532237345947648, 6876398798985776128, 6566373560440380416,
  6260412940016365568, 5950554663550679040, 5650599062094035968, 5354360566537419776,
  5072516997065939968, 4798857689163975680, 4543008358505177600, 4300389141179099136,
  4077752184627195904, 3870372830784693760, 3684472491871192576, 3517503813074344448,
  3372551217526499840, 3248030019787986944, 3145815405355462144, 3065685169485477376,
  3007653268426715136, 2972532677124192256, 2959417487567299072, 2970345561317592064,
  3002775744487958528, 3060717099424071168, 3139856046618468352, 3244164051178840064,
  3368750952966760448, 3519618523006324736, 3689722006204742656, 3883998916414179840]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid05_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt05 grhGrid05 = true := by decide +kernel

def grhTilt06 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨12790, 10000, 35141, 10000, 193145, 100000⟩
def grhGrid06 : Array ℤ := #[
  464329679766287168, 456571579183372480, 451815756311945344, 450315139123525120,
  451737806763299264, 456732539471587520, 464640087788523904, 476161682737983360,
  490658691995800832, 509488221960481280, 531444544409186688, 557731517935669184,
  587349223505838720, 622196053073159168, 660681777260396032, 704611220061817984,
  752486756462712704, 807499169225736192, 866906948480716544, 933255304646275072,
  1004352697208223360, 1084224969671630336, 1169296984565272320, 1263000384950987776,
  1362175009058583040, 1472881944988822016, 1589442930242529792, 1716391401740571648,
  1849218257601340928, 1995417751543631872, 2147523480203453184, 2311254462263507968,
  2480442825718316544, 2666583721792686592, 2857790836188330496, 3061243402548236288,
  3268632588472641536, 3492363081471189504, 3718761567585630720, 3956299318560698368,
  4194543164009094656, 4450775328483788800, 4705667609070511104, 4969104233386137600,
  5228414400375137280, 5501408619396528128, 5767345352055250944, 6037018010638234624,
  6296277042236477440, 6570051845888652288, 6830016184850531328, 7087937389753020416,
  7328537403018920960, 7573980028998980608, 7798666735193448448, 8014379343910771712,
  8206357593122103296, 8402704583833105408, 8572353036997458944, 8726938457695374336,
  8852944440507500544, 8973387269934988288, 9063593001680884736, 9134021581936822272,
  9173965819220320256, 9214288788266118144, 9223372036854775808, 9210590625552702464,
  9168004195460933632, 9115801821965212672, 9035090717240628224, 8933121974707190784,
  8805653577815463936, 8675599116149586944, 8521985360096311296, 8350078567860060160,
  8158656928478065664, 7961519425849344000, 7748061723418982400, 7521237550755007488,
  7282524117850591232, 7048765669491402752, 6805557876958161920, 6554083100039555072,
  6297387831411308544, 6042692286027687936, 5785661668338821120, 5525770238535675904,
  5267038968948131840, 5017236791211899904, 4770220579585863680, 4524371877021443072,
  4283891396280925184, 4050931730183257088, 3824674484385820160, 3602766356212294656,
  3389123199194336768, 3187719123340482048, 2994557885026493952, 2807065862101543424,
  2628615422797528576, 2458919437352273920, 2298246375032627456, 2144044479308628224,
  1998992223498371840, 1863531287627069696, 1736561038615729920, 1615802737042720000,
  1503288505336181248, 1398015466531236352, 1300368383514875392, 1208457253546188544,
  1123694218938385792, 1046142004718852864, 974886701549428480, 908477479764271232,
  847868645912584320, 792318280882139776, 741962876029371520, 695802608426554880,
  654364786620154752, 617540400334278528, 584881664000130816, 555817413396446208,
  530557076780768704, 508948289507548416, 490797084711201408, 475954342784941504]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid06_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt06 grhGrid06 = true := by decide +kernel

def grhTilt07 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨0, 1, 38601, 10000, 181700, 100000⟩
def grhGrid07 : Array ℤ := #[
  1027425266902449792, 967801123536595200, 913625409803165312, 864168122800866560,
  819775043611547392, 780359958283965568, 745519514252631296, 714876675280667904,
  688470633602510080, 666752011257462016, 648859271230880384, 634802433270710400,
  624340627741748224, 617909401721294080, 614838310740766976, 615573856492824064,
  619552153842128640, 627979248734055424, 639563831298497664, 655197334555671040,
  674005684417577472, 697317084991463936, 723865990443799680, 755076057435832576,
  789658051468056064, 829785211703357824, 873491797801770880, 922768665835072256,
  975855884522828160, 1035525496511966336, 1099309251664039680, 1169879275461419264,
  1244833737777582848, 1328569920362998272, 1417096668061421056, 1513831339476421376,
  1615577002897780480, 1727359793864620032, 1844419733592949248, 1971058265953756160,
  2102990673824837632, 2247128084193362688, 2396610380963727872, 2556698429945384960,
  2721757641613902848, 2900234010572227072, 3083261580469432320, 3277175255664953856,
  3474681384640694272, 3687433072510405632, 3902789853452794368, 4128280843744246784,
  4354685502573975040, 4594932812028631552, 4834270608576838656, 5081425629256706048,
  5325224310385079296, 5582338065935385600, 5833574930685474816, 6088959546729913344,
  6335415906201396224, 6590905716186866688, 6834375380261359616, 7076931747930046464,
  7304186089943091200, 7540229305151448064, 7757736119103896576, 7969080858523338752,
  8158845040171910144, 8349127906894374912, 8514970632467303424, 8669259255296003072,
  8796927484120771584, 8924152132641956864, 9022686122972327936, 9105737368741530624,
  9159213508317319168, 9206422429673757696, 9223372036854775808, 9222674355746731008,
  9192419359286222848, 9159355434760415232, 9097113774418788352, 9017499146050356224,
  8910878734213279744, 8797832672617326592, 8659703736559350784, 8506527962374076416,
  8331611426860358656, 8156596223513030656, 7962176698960431104, 7756572908955577344,
  7535517381756481536, 7313823069532402688, 7079731379288227840, 6839167427554176000,
  6590197144378861568, 6348439703020364800, 6100576759188047872, 5850635192023246848,
  5598156495949209600, 5351626657742590976, 5104900314085492736, 4860062735980684288,
  4617824937920944128, 4386198032815378432, 4158406695898296320, 3935162119917176320,
  3717706814499914240, 3509572953805453824, 3308112952518205952, 3112961653513481728,
  2925592529893069824, 2749719604484747264, 2581560275844779520, 2420199747838489088,
  2267037216945310976, 2122912380514573312, 1986798225111890176, 1857489461392768512,
  1736184416650904576, 1623958974861009664, 1519108259695404032, 1420444197334238720,
  1328893670043875584, 1244325088609559296, 1166297268746035200, 1093791223426022784]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid07_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt07 grhGrid07 = true := by decide +kernel

def grhTilt08 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨-21122, 10000, 30165, 10000, 160248, 100000⟩
def grhGrid08 : Array ℤ := #[
  4382228897877005312, 4175195041711689728, 3971804622585786368, 3774039489612732416,
  3581326138604299776, 3398276435129170432, 3220861252437711872, 3050196940607244288,
  2885999105086644736, 2732008108876172800, 2584565799498058752, 2444205410356387840,
  2310774252289677312, 2186406733612547584, 2068827539541700864, 1958178436545084160,
  1854369614118842112, 1759381387793410560, 1670849779141656832, 1588758657739058432,
  1512992964348677376, 1444506311141438208, 1381960629231813632, 1325329396203324160,
  1274409032077230848, 1230349289421135360, 1191592602993712640, 1158248374302415872,
  1129963835033137920, 1107491099241071232, 1089737700962225152, 1077077991253586304,
  1068912154032564480, 1066710976583316992, 1068743214010432384, 1075731342266460672,
  1086782611731497216, 1103125057350493184, 1123332222221652352, 1148615121399929856,
  1177637492394962688, 1212524237305650176, 1251052298781300480, 1294984959453013760,
  1342481311179117312, 1395824621228747008, 1452649785861249792, 1515436189503360768,
  1581653349675835392, 1655116693683633920, 1732054768391810560, 1815687993968002048,
  1902754355004861696, 1997183088470692096, 2095001979390284288, 2200353930028477952,
  2309013513885666816, 2426622254637440000, 2547515599647579136, 2676719615650729984,
  2809014957123942912, 2950615802540644864, 3095092139600446976, 3248463951868704768,
  3404313555324641792, 3571809404530345984, 3741492422370225664, 3920244973999634944,
  4100465883384793088, 4291114974996062208, 4482442525558699520, 4682197827725489152,
  4881481970388491264, 5091478666603738112, 5299818022004262912, 5514845857746423808,
  5726566203499101184, 5946957996509273088, 6162333125135309824, 6381573524538483712,
  6593696789320216576, 6814012553489561600, 7025166269198382080, 7236407648943657984,
  7436088521778941952, 7639008709912574976, 7828050445037522944, 8012688089017997312,
  8181074271083495424, 8349826006574704640, 8500132645486923776, 8641487450222553088,
  8762433682451503104, 8879961712053808128, 8975370130426812416, 9058098308793498624,
  9117544747447681024, 9173960169289228288, 9206084191342089216, 9223372036854775808,
  9216241418583873536, 9202375858516970496, 9164130053579871232, 9110549564824860672,
  9033620319203174400, 8951177402451283968, 8846348479891073024, 8727556364074052608,
  8588431341788256256, 8445176041215143936, 8283352172105864192, 8110492140207728640,
  7921832635022790656, 7733662536170114048, 7531734320412259328, 7322636347632675840,
  7102852475296916480, 6885040732412326912, 6658834406960718848, 6429564678895166464,
  6194890998644669440, 5966024784149676032, 5733724407595392000, 5502099495921127424,
  5269637319200702464, 5044675431338199040, 4820486204421617664, 4599962134647342080]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid08_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt08 grhGrid08 = true := by decide +kernel

def grhTilt09 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨-28447, 10000, 16424, 10000, 141766, 100000⟩
def grhGrid09 : Array ℤ := #[
  7994543468084361216, 7827656137992570880, 7649033190635395072, 7464403900101743616,
  7270294332397946880, 7076261131813948416, 6874630211816263680, 6669894708322074624,
  6459868400416028672, 6252749653895203840, 6042112103996909568, 5831254714365038592,
  5619000592789856256, 5411923965945709568, 5204940627530925056, 5000322911809733632,
  4797560490631304192, 4602610560176011264, 4410528033684955648, 4222788908606221824,
  4039244390168421376, 3863815933519878656, 3693281760567783424, 3528440788519142912,
  3369381119877604352, 3219112240229933056, 3074963130320456704, 2937242030638646784,
  2806148490971487744, 2683771032051331584, 2568063600225056768, 2459046871769198592,
  2356914218271297536, 2263711597475527424, 2177217218457480192, 2097342950992349952,
  2024202190108682752, 1958933945348705280, 1900155051713509376, 1847792528077338112,
  1801825163649044992, 1763467074248505088, 1731248964177685248, 1705215916979896576,
  1685171950339648768, 1672040171102352384, 1664606403529113344, 1663179345611065600,
  1667270223411530752, 1678434270342559488, 1694878845536678400, 1717254683409470464,
  1744720452557842688, 1778589033098051584, 1817273064665046528, 1861925240618576896,
  1911174900724680192, 1967370948677819648, 2027954261391895040, 2094637336507010048,
  2165450694533026048, 2242688980703273472, 2323724509777786880, 2411052413219894272,
  2501854981713999360, 2600348559234429952, 2702060897875302912, 2810293824919000064,
  2921345843906194432, 3039117624116120576, 3159229258347278336, 3286065524974454784,
  3414741041070036992, 3551358713934787584, 3689362689007491072, 3834184129328316416,
  3979772871271769600, 4132257000391339520, 4284811497967834624, 4444154763460739584,
  4602820008937000960, 4769954106852139008, 4935741497228761088, 5108046277584581632,
  5278101736679304192, 5454651510540621824, 5627976995628220416, 5807182716795184128,
  5982095283243127808, 6164279775016926208, 6341134228691974144, 6522617772422414336,
  6697510861954124800, 6877081576126594048, 7048763869553575936, 7223349962953101312,
  7388641368244116480, 7559495194843314176, 7719737951468632064, 7880576471346593792,
  8029303201927245824, 8179087331122434048, 8315317634474622976, 8449419907197202432,
  8568540054881915904, 8687598524071309312, 8790382062128223232, 8888019010166551552,
  8968207044897166336, 9045013719771891712, 9103396336210214912, 9154060995275905024,
  9185610077489990656, 9214306832662952960, 9223372036854775808, 9222871405348346880,
  9202679903704411136, 9176534367859323904, 9130856698488216576, 9074809140747188224,
  8999914939643991040, 8919757849585380352, 8821547389994468352, 8713280149184989184,
  8588356893616002048, 8458921306235835392, 8314209752841480192, 8161038665851401216]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid09_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt09 grhGrid09 = true := by decide +kernel

def grhTilt10 : GoldbachLiLiuTransferArithmetic.Tilt := ⟨-26397, 10000, 0, 1, 116317, 100000⟩
def grhGrid10 : Array ℤ := #[
  9223372036854775808, 9222543714425123840, 9207561093234735104, 9189136160124527616,
  9156689069155238912, 9120586659273575424, 9070741118076813312, 9017668633206573056,
  8951264217150536704, 8882984348758949888, 8801886494844134400, 8717986711513489408,
  8621929925862093824, 8523280282720167936, 8413265351178660864, 8301113519483265024,
  8178486583619411968, 8055630122683228160, 7923217232684187648, 7789528384313435136,
  7647342244811471872, 7504599095946986496, 7354483860155280384, 7204146309026362368,
  7047607664253067264, 6892706454222137344, 6732724200887525376, 6573652275185067008,
  6410701742636973056, 6249777778736454656, 6086144763683807232, 5924606366270061568,
  5761517879854316544, 5602759138473765888, 5443440681055368192, 5287304859210762240,
  5131658963997163520, 4980429245424238592, 4830627312383993856, 4684980473187672064,
  4541654697070992896, 4404123513141863936, 4269630031358436352, 4140051278401467904,
  4014226678943315968, 3894472934691169792, 3779053667583529472, 3669126952953994240,
  3564071080372615168, 3466037607597261824, 3373246048765321216, 3286320399397410304,
  3205014603909667328, 3130582819335373824, 3062042032114189824, 2999603148292905984,
  2943295936709766144, 2894218250974694400, 2851416886744967680, 2814835218764622336,
  2784662190076888576, 2761618698766357504, 2745054506414520832, 2734761293975692288,
  2730987095125459456, 2734761293975692288, 2745054506414519808, 2761618698766356480,
  2784662190076887040, 2814835218764621824, 2851416886744968192, 2894218250974693376,
  2943295936709764608, 2999603148292904448, 3062042032114187776, 3130582819335373824,
  3205014603909667840, 3286320399397410304, 3373246048765319168, 3466037607597262336,
  3564071080372615680, 3669126952953994240, 3779053667583526400, 3894472934691169792,
  4014226678943314944, 4140051278401467392, 4269630031358435840, 4404123513141862400,
  4541654697070989824, 4684980473187670016, 4830627312383990784, 4980429245424237568,
  5131658963997164544, 5287304859210759168, 5443440681055367168, 5602759138473765888,
  5761517879854313472, 5924606366270056448, 6086144763683802112, 6249777778736456704,
  6410701742636974080, 6573652275185068032, 6732724200887526400, 6892706454222134272,
  7047607664253066240, 7204146309026360320, 7354483860155275264, 7504599095946984448,
  7647342244811470848, 7789528384313435136, 7923217232684189696, 8055630122683231232,
  8178486583619415040, 8301113519483266048, 8413265351178654720, 8523280282720164864,
  8621929925862090752, 8717986711513485312, 8801886494844132352, 8882984348758945792,
  8951264217150538752, 9017668633206575104, 9070741118076815360, 9120586659273577472,
  9156689069155232768, 9189136160124527616, 9207561093234739200, 9222543714425123840]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid10_check : GoldbachLiLiuTransferArithmetic.checkGrid grhTilt10 grhGrid10 = true := by decide +kernel

def grhTilts : List Tilt :=
  [grhTilt01, grhTilt02, grhTilt03, grhTilt04, grhTilt05,
   grhTilt06, grhTilt07, grhTilt08, grhTilt09, grhTilt10]

def tiltNegY (a : Tilt) : Tilt :=
  ⟨a.xNumerator, a.xDenominator, -a.yNumerator, a.yDenominator,
   a.thresholdNumerator, a.thresholdDenominator⟩

theorem potential_tiltNegY_dyadic (a : Tilt) (j : ℕ) (t : ℝ) :
    potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t) =
      potential a ((2 : ℝ) ^ (j + 1) * (1 - t)) := by
  unfold potential GoldbachLiLiuTransferInterpolation.project Tilt.x Tilt.y tiltNegY
  push_cast
  have harg : 2 * Real.pi * ((2 : ℝ) ^ (j + 1) * (1 - t)) =
      -(2 * Real.pi * ((2 : ℝ) ^ (j + 1) * t)) + ((2 ^ (j + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_neg, Real.sin_neg]
  ring

theorem grid_exponential_moment_neg (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ t in (0 : ℝ)..1, Real.exp (∑ j ∈ range n, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t))) ≤
        C * Real.exp ((n : ℝ) * (a.t - 416 / 1000)) := by
  obtain ⟨C, hC, hM⟩ := grid_exponential_moment a h hc
  refine ⟨C, hC, fun n => ?_⟩
  let g : ℝ → ℝ := fun u => Real.exp (∑ j ∈ range n, potential a ((2 : ℝ) ^ (j + 1) * u))
  have hpt : (fun t : ℝ => Real.exp (∑ j ∈ range n, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t))) =
      fun t => g (1 - t) :=
    funext (fun t => congrArg Real.exp (Finset.sum_congr rfl (fun j _ => potential_tiltNegY_dyadic a j t)))
  have heq : (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ u in (0 : ℝ)..1, g u := by
    have hsub := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    have h10 : (1 : ℝ) - 0 = 1 := by norm_num
    have h11 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [h10, h11] at hsub
    exact hsub
  rw [hpt, heq]
  exact hM n

theorem volume_of_exponential_moment_grh (f : ℝ → ℝ) (T : ℝ)
    (hf : Continuous f) (C : ℝ) (hC : 0 < C) (n : ℕ)
    (hMom : (∫ t in (0 : ℝ)..1, Real.exp (∑ j ∈ range n, f ((2 : ℝ) ^ (j + 1) * t))) ≤
      C * Real.exp ((n : ℝ) * (T - 347 / 1000))) :
    volume (Set.Ioc (0 : ℝ) 1 ∩ {x | (n : ℝ) * T ≤ ∑ j ∈ range n, f ((2 : ℝ) ^ (j + 1) * x)}) ≤
      ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (n : ℝ))) := by
  let I := Set.Ioc (0 : ℝ) 1
  let μ := volume.restrict I
  let F (x : ℝ) := ∑ j ∈ range n, f ((2 : ℝ) ^ (j + 1) * x)
  let A := {x | (n : ℝ) * T ≤ F x}
  let G x := ENNReal.ofReal (Real.exp (F x))
  let thr := ENNReal.ofReal (Real.exp ((n : ℝ) * T))
  have hF : Continuous F :=
    continuous_finsetSum _ (fun j _ => hf.comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun x => Real.exp (F x)) := Real.continuous_exp.comp hF
  have hA : MeasurableSet A := measurableSet_le measurable_const hF.measurable
  have hI : Integrable (fun x => Real.exp (F x)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hG.intervalIntegrable 0 1)
  have hnum : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal (C * Real.exp ((n : ℝ) * (T - 347 / 1000))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (F x)).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact hMom
  have hsub : A ⊆ {x | thr ≤ G x} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  change volume (I ∩ A) ≤ _
  rw [Set.inter_comm, ← Measure.restrict_apply hA]
  calc
    μ A ≤ μ {x | thr ≤ G x} := measure_mono hsub
    _ ≤ (∫⁻ x, G x ∂μ) / thr :=
      meas_ge_le_lintegral_div hG.measurable.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp ((n : ℝ) * (T - 347 / 1000))) / thr := by gcongr
    _ = ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (n : ℝ))) := by
      unfold thr
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      congr 1
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring

theorem grid_directional_volume_grh (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      volume (Set.Ioc (0 : ℝ) 1 ∩ {x | (n : ℝ) * (a.t - 69 / 1000) ≤
        ∑ j ∈ range n, potential a ((2 : ℝ) ^ (j + 1) * x)}) ≤
        ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (n : ℝ))) := by
  obtain ⟨C, hC, hM⟩ := grid_exponential_moment a h hc
  refine ⟨C, hC, fun n => volume_of_exponential_moment_grh (potential a) (a.t - 69 / 1000)
    (potential_continuous a) C hC n ?_⟩
  have heq : (n : ℝ) * (a.t - 69 / 1000 - 347 / 1000) = (n : ℝ) * (a.t - 416 / 1000) := by ring
  rw [heq]
  exact hM n

theorem grid_directional_volume_grh_neg (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      volume (Set.Ioc (0 : ℝ) 1 ∩ {x | (n : ℝ) * (a.t - 69 / 1000) ≤
        ∑ j ∈ range n, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * x)}) ≤
        ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (n : ℝ))) := by
  obtain ⟨C, hC, hM⟩ := grid_exponential_moment_neg a h hc
  refine ⟨C, hC, fun n => volume_of_exponential_moment_grh (potential (tiltNegY a)) (a.t - 69 / 1000)
    (potential_continuous (tiltNegY a)) C hC n ?_⟩
  have heq : (n : ℝ) * (a.t - 69 / 1000 - 347 / 1000) = (n : ℝ) * (a.t - 416 / 1000) := by ring
  rw [heq]
  exact hM n

theorem sum_potential_eq_dyadic (a : Tilt) (n : ℕ) (t : ℝ) :
    ∑ j ∈ range n, potential a ((2 : ℝ) ^ (j + 1) * t) =
      a.x * (dyadic n t).re + a.y * (dyadic n t).im := by
  unfold dyadic GoldbachLiLiuFourier.phase potential GoldbachLiLiuTransferInterpolation.project
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Complex.exp (((2 * Real.pi * (((2 ^ (k + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I)),
    Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have harg : (2 * Real.pi * (((2 ^ (j + 1) : ℕ) : ℝ) * t)) =
      2 * Real.pi * ((2 : ℝ) ^ (j + 1) * t) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

def inTiltBoth (a : Tilt) (z : ℂ) : Prop :=
  a.x * z.re + a.y * z.im ≤ a.t - 69 / 1000 ∧
    a.x * z.re - a.y * z.im ≤ a.t - 69 / 1000

def InGrhBody (z : ℂ) : Prop :=
  ∀ a ∈ grhTilts, inTiltBoth a z

noncomputable def grhBody (L : ℕ) : Set ℝ :=
  {t | InGrhBody (dyadic L t / (L : ℂ))}

noncomputable def grhOrbitBody (L : ℕ) : Set ℝ :=
  grhBody L ∩ ((fun t : ℝ => t + 1 / 3) ⁻¹' grhBody L) ∩
    ((fun t : ℝ => t + 2 / 3) ⁻¹' grhBody L)

theorem dyadic_periodic (L : ℕ) : Function.Periodic (dyadic L) 1 := by
  intro t
  unfold dyadic GoldbachLiLiuFourier.phase
  apply sum_congr rfl
  intro k _
  have harg : ((2 * Real.pi * (((2 ^ (k.val + 1) : ℕ) : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (((2 ^ (k.val + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I +
        ((2 ^ (k.val + 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem grhBody_periodic (L : ℕ) : Function.Periodic (fun t : ℝ => t ∈ grhBody L) 1 := by
  intro t
  change InGrhBody (dyadic L (t + 1) / (L : ℂ)) = InGrhBody (dyadic L t / (L : ℂ))
  rw [dyadic_periodic L t]

theorem grhOrbitBody_periodic (L : ℕ) :
    Function.Periodic (fun t : ℝ => t ∈ grhOrbitBody L) (1 / 3) := by
  intro t
  have h1 : t + 1 / 3 + 2 / 3 = t + 1 := by ring
  have h2 : t + 1 / 3 + 1 / 3 = t + 2 / 3 := by ring
  have hper : (t + 1 ∈ grhBody L) = (t ∈ grhBody L) := grhBody_periodic L t
  change ((t + 1 / 3 ∈ grhBody L ∧ t + 1 / 3 + 1 / 3 ∈ grhBody L) ∧
      t + 1 / 3 + 2 / 3 ∈ grhBody L) =
    ((t ∈ grhBody L ∧ t + 1 / 3 ∈ grhBody L) ∧ t + 2 / 3 ∈ grhBody L)
  rw [h1, h2, hper]
  exact propext ⟨fun ⟨⟨hq, hr⟩, hp⟩ => ⟨⟨hp, hq⟩, hr⟩, fun ⟨⟨hp, hq⟩, hr⟩ => ⟨⟨hq, hr⟩, hp⟩⟩

theorem grhBody_measurable (L : ℕ) : MeasurableSet (grhBody L) := by
  have hz : Continuous (fun t : ℝ => dyadic L t / (L : ℂ)) :=
    (dyadic_continuous L).div_const _
  have hre : Continuous (fun t : ℝ => (dyadic L t / (L : ℂ)).re) := Complex.continuous_re.comp hz
  have him : Continuous (fun t : ℝ => (dyadic L t / (L : ℂ)).im) := Complex.continuous_im.comp hz
  have hset : grhBody L = ⋂ a ∈ ({a : Tilt | a ∈ grhTilts} : Set Tilt),
      ({t | a.x * (dyadic L t / (L : ℂ)).re + a.y * (dyadic L t / (L : ℂ)).im ≤ a.t - 69 / 1000} ∩
       {t | a.x * (dyadic L t / (L : ℂ)).re - a.y * (dyadic L t / (L : ℂ)).im ≤ a.t - 69 / 1000}) := by
    ext t
    simp [grhBody, InGrhBody, inTiltBoth]
  rw [hset]
  apply MeasurableSet.biInter (List.finite_toSet grhTilts).countable
  intro a _
  exact (measurableSet_le ((continuous_const.mul hre).add (continuous_const.mul him)).measurable
    measurable_const).inter
    (measurableSet_le ((continuous_const.mul hre).sub (continuous_const.mul him)).measurable
      measurable_const)

theorem grhOrbitBody_measurable (L : ℕ) : MeasurableSet (grhOrbitBody L) :=
  ((grhBody_measurable L).inter ((grhBody_measurable L).preimage (measurable_id.add_const _))).inter
    ((grhBody_measurable L).preimage (measurable_id.add_const _))

theorem volume_Ioc_shift_periodic {S : Set ℝ} (hS : MeasurableSet S)
    (hP : Function.Periodic (fun t : ℝ => t ∈ S) 1) (c : ℝ) :
    volume (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + c) ⁻¹' S)) =
      volume (Set.Ioc (0 : ℝ) 1 ∩ S) := by
  let f : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hfP : Function.Periodic f 1 := by
    intro t
    simp only [f, Set.indicator_apply, hP t]
  have hEq : (∫ t in (0 : ℝ)..1, f (t + c)) = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_add_right f c, zero_add]
    have hper := (hfP.intervalIntegral_add_eq (0 : ℝ) c).symm
    simpa only [zero_add, add_comm c (1 : ℝ)] using hper
  have hm : Measurable (fun t : ℝ => t + c) := measurable_id.add_const c
  have hL : (∫ t in (0 : ℝ)..1, f (t + c)) =
      (volume (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + c) ⁻¹' S))).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcomp : (fun t : ℝ => f (t + c)) = ((fun t : ℝ => t + c) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
      ext t; simp [f, Set.indicator_apply]
    rw [hcomp, setIntegral_indicator (hS.preimage hm),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hR : (∫ t in (0 : ℝ)..1, f t) = (volume (Set.Ioc (0 : ℝ) 1 ∩ S)).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hS,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hL, hR] at hEq
  have hfinL : volume (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + c) ⁻¹' S)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
  have hfinR : volume (Set.Ioc (0 : ℝ) 1 ∩ S) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
  exact (ENNReal.toReal_eq_toReal_iff' hfinL hfinR).mp hEq

theorem tilt_bad_volume (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      volume (Set.Ioc (0 : ℝ) 1 ∩ {t | ¬ inTiltBoth a (dyadic L t / (L : ℂ))}) ≤
        ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) := by
  obtain ⟨C₁, hC₁, hV₁⟩ := grid_directional_volume_grh a h hc
  obtain ⟨C₂, hC₂, hV₂⟩ := grid_directional_volume_grh_neg a h hc
  refine ⟨C₁ + C₂, by positivity, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let S₁ := {x : ℝ | (L : ℝ) * (a.t - 69 / 1000) ≤ ∑ j ∈ range L, potential a ((2 : ℝ) ^ (j + 1) * x)}
  let S₂ := {x : ℝ | (L : ℝ) * (a.t - 69 / 1000) ≤ ∑ j ∈ range L, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * x)}
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ {t | ¬ inTiltBoth a (dyadic L t / (L : ℂ))} ⊆
      (Set.Ioc (0 : ℝ) 1 ∩ S₁) ∪ (Set.Ioc (0 : ℝ) 1 ∩ S₂) := by
    intro t ⟨htI, htBad⟩
    unfold inTiltBoth at htBad
    push_neg at htBad
    have hre : (dyadic L t / (L : ℂ)).re = (dyadic L t).re / (L : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    have him : (dyadic L t / (L : ℂ)).im = (dyadic L t).im / (L : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    by_cases h1 : a.t - 69 / 1000 < a.x * (dyadic L t / (L : ℂ)).re + a.y * (dyadic L t / (L : ℂ)).im
    · left
      refine ⟨htI, ?_⟩
      change (L : ℝ) * (a.t - 69 / 1000) ≤ ∑ j ∈ range L, potential a ((2 : ℝ) ^ (j + 1) * t)
      rw [sum_potential_eq_dyadic]
      rw [hre, him] at h1
      have hm := (mul_lt_mul_iff_right₀ hL0).mpr h1
      have heq : (L : ℝ) * (a.x * ((dyadic L t).re / (L : ℝ)) + a.y * ((dyadic L t).im / (L : ℝ))) =
          a.x * (dyadic L t).re + a.y * (dyadic L t).im := by field_simp [hL0.ne']
      linarith
    · right
      have h2 : a.t - 69 / 1000 < a.x * (dyadic L t / (L : ℂ)).re - a.y * (dyadic L t / (L : ℂ)).im :=
        htBad (le_of_not_gt h1)
      refine ⟨htI, ?_⟩
      change (L : ℝ) * (a.t - 69 / 1000) ≤ ∑ j ∈ range L, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t)
      rw [sum_potential_eq_dyadic]
      have hx : (tiltNegY a).x = a.x := rfl
      have hy : (tiltNegY a).y = -a.y := by unfold tiltNegY Tilt.y; push_cast; ring
      rw [hx, hy]
      rw [hre, him] at h2
      have hm := (mul_lt_mul_iff_right₀ hL0).mpr h2
      have heq : (L : ℝ) * (a.x * ((dyadic L t).re / (L : ℝ)) - a.y * ((dyadic L t).im / (L : ℝ))) =
          a.x * (dyadic L t).re + -a.y * (dyadic L t).im := by field_simp [hL0.ne']; ring
      linarith
  calc
    volume (Set.Ioc (0 : ℝ) 1 ∩ {t | ¬ inTiltBoth a (dyadic L t / (L : ℂ))})
        ≤ volume ((Set.Ioc (0 : ℝ) 1 ∩ S₁) ∪ (Set.Ioc (0 : ℝ) 1 ∩ S₂)) := measure_mono hsub
    _ ≤ volume (Set.Ioc (0 : ℝ) 1 ∩ S₁) + volume (Set.Ioc (0 : ℝ) 1 ∩ S₂) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-(347 / 1000) * (L : ℝ))) +
        ENNReal.ofReal (C₂ * Real.exp (-(347 / 1000) * (L : ℝ))) := add_le_add (hV₁ L) (hV₂ L)
    _ = ENNReal.ofReal ((C₁ + C₂) * Real.exp (-(347 / 1000) * (L : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

theorem grhBody_bad_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      volume (Set.Ioc (0 : ℝ) 1 ∩ (grhBody L)ᶜ) ≤
        ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) := by
  obtain ⟨C1, hC1, h1⟩ := tilt_bad_volume grhTilt01 grhGrid01 grhGrid01_check
  obtain ⟨C2, hC2, h2⟩ := tilt_bad_volume grhTilt02 grhGrid02 grhGrid02_check
  obtain ⟨C3, hC3, h3⟩ := tilt_bad_volume grhTilt03 grhGrid03 grhGrid03_check
  obtain ⟨C4, hC4, h4⟩ := tilt_bad_volume grhTilt04 grhGrid04 grhGrid04_check
  obtain ⟨C5, hC5, h5⟩ := tilt_bad_volume grhTilt05 grhGrid05 grhGrid05_check
  obtain ⟨C6, hC6, h6⟩ := tilt_bad_volume grhTilt06 grhGrid06 grhGrid06_check
  obtain ⟨C7, hC7, h7⟩ := tilt_bad_volume grhTilt07 grhGrid07 grhGrid07_check
  obtain ⟨C8, hC8, h8⟩ := tilt_bad_volume grhTilt08 grhGrid08 grhGrid08_check
  obtain ⟨C9, hC9, h9⟩ := tilt_bad_volume grhTilt09 grhGrid09 grhGrid09_check
  obtain ⟨C10, hC10, h10⟩ := tilt_bad_volume grhTilt10 grhGrid10 grhGrid10_check
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10, by positivity, fun L hL => ?_⟩
  let E (a : Tilt) : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ {t | ¬ inTiltBoth a (dyadic L t / (L : ℂ))}
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ (grhBody L)ᶜ ⊆
      E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
      E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08 ∪ E grhTilt09 ∪ E grhTilt10 := by
    intro t ⟨htI, htC⟩
    change ¬ InGrhBody (dyadic L t / (L : ℂ)) at htC
    unfold InGrhBody grhTilts at htC
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at htC
    by_cases b1 : inTiltBoth grhTilt01 (dyadic L t / (L : ℂ))
    · by_cases b2 : inTiltBoth grhTilt02 (dyadic L t / (L : ℂ))
      · by_cases b3 : inTiltBoth grhTilt03 (dyadic L t / (L : ℂ))
        · by_cases b4 : inTiltBoth grhTilt04 (dyadic L t / (L : ℂ))
          · by_cases b5 : inTiltBoth grhTilt05 (dyadic L t / (L : ℂ))
            · by_cases b6 : inTiltBoth grhTilt06 (dyadic L t / (L : ℂ))
              · by_cases b7 : inTiltBoth grhTilt07 (dyadic L t / (L : ℂ))
                · by_cases b8 : inTiltBoth grhTilt08 (dyadic L t / (L : ℂ))
                  · by_cases b9 : inTiltBoth grhTilt09 (dyadic L t / (L : ℂ))
                    · right; exact ⟨htI, fun b10 => htC ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩⟩
                    · left; right; exact ⟨htI, b9⟩
                  · left; left; right; exact ⟨htI, b8⟩
                · left; left; left; right; exact ⟨htI, b7⟩
              · left; left; left; left; right; exact ⟨htI, b6⟩
            · left; left; left; left; left; right; exact ⟨htI, b5⟩
          · left; left; left; left; left; left; right; exact ⟨htI, b4⟩
        · left; left; left; left; left; left; left; right; exact ⟨htI, b3⟩
      · left; left; left; left; left; left; left; left; right; exact ⟨htI, b2⟩
    · left; left; left; left; left; left; left; left; left; exact ⟨htI, b1⟩
  have he : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal (x * Real.exp (-(347 / 1000) * (L : ℝ))) +
      ENNReal.ofReal (y * Real.exp (-(347 / 1000) * (L : ℝ))) =
      ENNReal.ofReal ((x + y) * Real.exp (-(347 / 1000) * (L : ℝ))) := fun x y hx hy => by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hu2 (S T : Set ℝ) : volume (S ∪ T) ≤ volume S + volume T := measure_union_le S T
  have h10union : volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
          E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08 ∪ E grhTilt09 ∪ E grhTilt10) ≤
        volume (E grhTilt01) + volume (E grhTilt02) + volume (E grhTilt03) + volume (E grhTilt04) +
        volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
        volume (E grhTilt09) + volume (E grhTilt10) := by
    calc
      volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
          E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08 ∪ E grhTilt09 ∪ E grhTilt10)
          ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
              E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08 ∪ E grhTilt09) + volume (E grhTilt10) := hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
              E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08) + volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
              E grhTilt06 ∪ E grhTilt07) + volume (E grhTilt08) + volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
              E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) + volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05) +
              volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) + volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04) +
              volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
              volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03) + volume (E grhTilt04) +
              volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
              volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01 ∪ E grhTilt02) + volume (E grhTilt03) + volume (E grhTilt04) +
              volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
              volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
      _ ≤ volume (E grhTilt01) + volume (E grhTilt02) + volume (E grhTilt03) + volume (E grhTilt04) +
              volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
              volume (E grhTilt09) + volume (E grhTilt10) := by
            gcongr; exact hu2 _ _
  calc
    volume (Set.Ioc (0 : ℝ) 1 ∩ (grhBody L)ᶜ)
        ≤ volume (E grhTilt01 ∪ E grhTilt02 ∪ E grhTilt03 ∪ E grhTilt04 ∪ E grhTilt05 ∪
          E grhTilt06 ∪ E grhTilt07 ∪ E grhTilt08 ∪ E grhTilt09 ∪ E grhTilt10) := measure_mono hsub
    _ ≤ volume (E grhTilt01) + volume (E grhTilt02) + volume (E grhTilt03) + volume (E grhTilt04) +
        volume (E grhTilt05) + volume (E grhTilt06) + volume (E grhTilt07) + volume (E grhTilt08) +
        volume (E grhTilt09) + volume (E grhTilt10) := h10union
    _ ≤ ENNReal.ofReal ((C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10) *
          Real.exp (-(347 / 1000) * (L : ℝ))) := by
          have hb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add (add_le_add (add_le_add (h1 L hL) (h2 L hL)) (h3 L hL)) (h4 L hL))
            (h5 L hL)) (h6 L hL)) (h7 L hL)) (h8 L hL)) (h9 L hL)) (h10 L hL)
          refine hb.trans_eq ?_
          repeat rw [he _ _ (by positivity) (by positivity)]

theorem grhOrbitBody_bad_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      volume (Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody L)ᶜ) ≤
        ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) := by
  obtain ⟨C, hC, hV⟩ := grhBody_bad_volume
  refine ⟨3 * C, by positivity, fun L hL => ?_⟩
  let S := (grhBody L)ᶜ
  have hS : MeasurableSet S := (grhBody_measurable L).compl
  have hP : Function.Periodic (fun t : ℝ => t ∈ S) 1 := fun t => congrArg Not (grhBody_periodic L t)
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody L)ᶜ ⊆
      (Set.Ioc (0 : ℝ) 1 ∩ S) ∪
      (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + 1 / 3) ⁻¹' S)) ∪
      (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + 2 / 3) ⁻¹' S)) := by
    intro t ⟨htI, htC⟩
    simp only [grhOrbitBody, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage] at htC
    by_cases h0 : t ∈ grhBody L
    · by_cases h1 : t + 1 / 3 ∈ grhBody L
      · right; exact ⟨htI, fun h2 => htC ⟨⟨h0, h1⟩, h2⟩⟩
      · left; right; exact ⟨htI, h1⟩
    · left; left; exact ⟨htI, h0⟩
  calc
    volume (Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody L)ᶜ)
        ≤ volume (Set.Ioc (0 : ℝ) 1 ∩ S) +
          volume (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + 1 / 3) ⁻¹' S)) +
          volume (Set.Ioc (0 : ℝ) 1 ∩ ((fun t : ℝ => t + 2 / 3) ⁻¹' S)) := by
            exact (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl))
    _ = volume (Set.Ioc (0 : ℝ) 1 ∩ S) + volume (Set.Ioc (0 : ℝ) 1 ∩ S) +
          volume (Set.Ioc (0 : ℝ) 1 ∩ S) := by
            rw [volume_Ioc_shift_periodic hS hP (1 / 3), volume_Ioc_shift_periodic hS hP (2 / 3)]
    _ ≤ ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) +
          ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) +
          ENNReal.ofReal (C * Real.exp (-(347 / 1000) * (L : ℝ))) := by
            exact add_le_add (add_le_add (hV L hL) (hV L hL)) (hV L hL)
    _ = ENNReal.ofReal (3 * C * Real.exp (-(347 / 1000) * (L : ℝ))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring

end GrhTransferBody

/-!
Section 4: Pure-integer strip certificate and mod-3 orbit PSD inequality
for tripleRes z = ‖z‖^6 - (148/1000) ‖z‖^2 - (98/1000) Re(z^2) on grhOrbitBody.
-/

section Mod3PSD

open GoldbachLiLiuFourier GoldbachLiLiuTransferArithmetic GoldbachLiLiuCanonicalPrefix

noncomputable def aW : ℝ := 148 / 1000
noncomputable def bW : ℝ := 98 / 1000

noncomputable def tripleRes (z : ℂ) : ℝ :=
  ‖z‖ ^ 6 - aW * ‖z‖ ^ 2 - bW * (z ^ 2).re

theorem tripleRes_eq_xy (z : ℂ) :
    tripleRes z =
      (z.re ^ 2 + z.im ^ 2) ^ 3 - (246 / 1000 : ℝ) * z.re ^ 2 - (50 / 1000 : ℝ) * z.im ^ 2 := by
  unfold tripleRes aW bW
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h6 : ‖z‖ ^ 6 = (‖z‖ ^ 2) ^ 3 := by ring
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [h6, hn, hre]
  ring

theorem tripleRes_abs_le (z : ℂ) (hz : ‖z‖ ≤ 1) : |tripleRes z| ≤ 2 := by
  have h2 : ‖z‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by norm_num)
  have h6 : ‖z‖ ^ 6 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hz 6).trans_eq (by norm_num)
  have hre : |(z ^ 2).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    exact h2
  have hre' := abs_le.mp hre
  unfold tripleRes aW bW
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖z‖, pow_nonneg (norm_nonneg z) 6]

theorem tripleRes_pos_imp_gt_third {z : ℂ} (h : 0 < tripleRes z) : (1 / 3 : ℝ) < ‖z‖ := by
  unfold tripleRes aW bW at h
  have hre : -(‖z‖ ^ 2) ≤ (z ^ 2).re := by
    have ha := (abs_le.mp (Complex.abs_re_le_norm (z ^ 2))).1
    rw [norm_pow] at ha
    exact ha
  have h1 : 0 < ‖z‖ ^ 6 - (50 / 1000 : ℝ) * ‖z‖ ^ 2 := by linarith
  by_contra hle
  push_neg at hle
  have h4 : ‖z‖ ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
  have h6 : ‖z‖ ^ 6 = ‖z‖ ^ 4 * ‖z‖ ^ 2 := by ring
  rw [h6] at h1
  nlinarith [sq_nonneg ‖z‖]

def intHalfspaces : List (ℤ × ℤ × ℤ) :=
  [(9000,   1105,  64805000),
   (9102,   2610,  66516000),
   (9431,   5015,  71775000),
   (10929,  10929, 93501000),
   (12790,  35141, 186245000),
   (0,      38601, 174800000),
   (-21122, 30165, 153348000),
   (-28447, 16424, 134866000)]

def intDivCeil (a b : ℤ) : ℤ := -((-a) / b)

def ymBoundOne (xlo xhi : ℤ) (hs : ℤ × ℤ × ℤ) : ℤ :=
  let cx := hs.1
  let cy := hs.2.1
  let rhs := hs.2.2
  let xref := if 0 ≤ cx then xlo else xhi
  max 0 (intDivCeil (rhs - cx * xref) cy)

def ymInt (xlo xhi : ℤ) : ℤ :=
  intHalfspaces.foldl (fun acc hs => min acc (ymBoundOne xlo xhi hs)) 1000000000

def gInt (u v : ℤ) : ℤ :=
  (u + v) ^ 3 - 2460000000000000 * u - 500000000000000 * v

def stripG (xlo xhi : ℤ) : ℤ :=
  let ym := ymInt xlo xhi
  let ulo := if 0 < xlo * xhi then min (xlo * xlo) (xhi * xhi) else 0
  let uhi := max (xlo * xlo) (xhi * xhi)
  let vhi := ym * ym
  max (max (gInt ulo 0) (gInt uhi 0)) (max (gInt ulo vhi) (gInt uhi vhi))

def leftStripNodes : List ℤ :=
  [-4146, -2500, 0, 2500, 3500, 4300, 5000, 5400]

def rightStripNodes : List ℤ :=
  (List.range 36).map (fun i => (5400 : ℤ) + 50 * (i : ℤ)) ++ [7176]

def checkAdj (xs : List ℤ) (p : ℤ → ℤ → Bool) : Bool :=
  match xs with
  | a :: b :: rest => p a b && checkAdj (b :: rest) p
  | _ => true

def leftStripsOk : Bool :=
  checkAdj leftStripNodes (fun xlo xhi => decide (stripG xlo xhi ≤ 0))

def checkRightPair (xlo xhi : ℤ) : Bool :=
  let mg0 := stripG xlo xhi
  if mg0 ≤ 0 then true
  else
    let x1hi := (-xlo) / 2 + 1
    let cuts := (List.range 6).map (fun j => (-4146 : ℤ) + (x1hi - (-4146)) * (j : ℤ) / 5)
    checkAdj cuts (fun a1 b1 =>
      let a2 := max a1 (-xhi - b1)
      let b2 := -xlo - a1
      if b2 < a2 then true
      else
        let al1 := -stripG a1 b1
        let al2 := -stripG a2 b2
        decide (0 < al1 ∧ 0 < al2 ∧ mg0 * (al1 + al2) ≤ al1 * al2))

def rightStripsOk : Bool :=
  checkAdj rightStripNodes checkRightPair

set_option maxHeartbeats 4000000 in
theorem leftStripsOk_true : leftStripsOk = true := by decide

set_option maxHeartbeats 8000000 in
theorem rightStripsOk_true : rightStripsOk = true := by decide

theorem inGrhBody_x_bounds {z : ℂ} (hB : InGrhBody z) :
    (-4146 / 10000 : ℝ) ≤ z.re ∧ z.re ≤ (7176 / 10000 : ℝ) := by
  have h0 := (hB grhTilt01 (by simp [grhTilts])).1
  have h10 := (hB grhTilt10 (by simp [grhTilts])).1
  norm_num [grhTilt01, grhTilt10, Tilt.x, Tilt.y, Tilt.t] at h0 h10
  constructor <;> linarith

theorem inGrhBody_intHalfspaces {z : ℂ} (hB : InGrhBody z) :
    ∀ hs ∈ intHalfspaces,
      (hs.1 : ℝ) * (10000 * z.re) + (hs.2.1 : ℝ) * (10000 * |z.im|) ≤ (hs.2.2 : ℝ) := by
  have hcheck (a : Tilt) (ha : a ∈ grhTilts) :
      a.x * z.re + a.y * |z.im| ≤ a.t - 69 / 1000 := by
    obtain ⟨hp, hn⟩ := hB a ha
    rcases le_total 0 z.im with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  intro hs hmem
  simp only [intHalfspaces, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hcheck grhTilt02 (by simp [grhTilts])
    norm_num [grhTilt02, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt03 (by simp [grhTilts])
    norm_num [grhTilt03, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt04 (by simp [grhTilts])
    norm_num [grhTilt04, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt05 (by simp [grhTilts])
    norm_num [grhTilt05, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt06 (by simp [grhTilts])
    norm_num [grhTilt06, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt07 (by simp [grhTilts])
    norm_num [grhTilt07, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt08 (by simp [grhTilts])
    norm_num [grhTilt08, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith
  · have h := hcheck grhTilt09 (by simp [grhTilts])
    norm_num [grhTilt09, Tilt.x, Tilt.y, Tilt.t] at h ⊢; linarith

theorem intDivCeil_le_real {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (intDivCeil a b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold intDivCeil
  have hmod : a ≤ b * (-((-a) / b)) := by
    have h := Int.ediv_mul_le (-a) hb.ne'
    linarith
  have hcast : (a : ℝ) ≤ (b : ℝ) * ((-((-a) / b) : ℤ) : ℝ) := by exact_mod_cast hmod
  linarith

theorem min_div_of_nonneg_local {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · push_neg at h
    rw [min_eq_right h.le, min_eq_right (div_le_div_of_nonneg_right h.le hc)]

theorem max_div_of_nonneg_local {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · push_neg at h
    rw [max_eq_left h.le, max_eq_left (div_le_div_of_nonneg_right h.le hc)]

theorem ymInt_sound {z : ℂ} (hB : InGrhBody z) {xlo xhi : ℤ}
    (hlo : (xlo : ℝ) / 10000 ≤ z.re) (hhi : z.re ≤ (xhi : ℝ) / 10000) :
    |z.im| ≤ (ymInt xlo xhi : ℝ) / 10000 ∧ 0 ≤ ymInt xlo xhi := by
  have h0 : |z.im| ≤ (1000000000 : ℝ) / 10000 := by
    have h7 := inGrhBody_intHalfspaces hB (0, 38601, 174800000) (by simp [intHalfspaces])
    norm_num at h7
    linarith
  have hfold : ∀ (l : List (ℤ × ℤ × ℤ)) (acc : ℤ),
      (∀ hs ∈ l, hs ∈ intHalfspaces) →
      (10000 * |z.im| ≤ (acc : ℝ) ∧ 0 ≤ acc) →
      10000 * |z.im| ≤ ((l.foldl (fun a hs => min a (ymBoundOne xlo xhi hs)) acc : ℤ) : ℝ) ∧
        0 ≤ l.foldl (fun a hs => min a (ymBoundOne xlo xhi hs)) acc := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons hs rest ih =>
      intro acc hl hacc
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hsmem : hs ∈ intHalfspaces := hl hs List.mem_cons_self
      have hcy : 0 < hs.2.1 := by
        simp only [intHalfspaces, List.mem_cons, List.not_mem_nil, or_false] at hsmem
        rcases hsmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hineq := inGrhBody_intHalfspaces hB hs hsmem
      have hbound : 10000 * |z.im| ≤ (ymBoundOne xlo xhi hs : ℝ) := by
        have hcyR : (0 : ℝ) < hs.2.1 := by exact_mod_cast hcy
        have hcx : (hs.1 : ℝ) * ((if 0 ≤ hs.1 then xlo else xhi : ℤ) : ℝ) ≤
            (hs.1 : ℝ) * (10000 * z.re) := by
          split_ifs with hc
          · have hcR : (0 : ℝ) ≤ hs.1 := by exact_mod_cast hc
            exact mul_le_mul_of_nonneg_left (by linarith) hcR
          · have hcR : (hs.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
            nlinarith
        have hnum : (hs.2.1 : ℝ) * (10000 * |z.im|) ≤
            ((hs.2.2 - hs.1 * (if 0 ≤ hs.1 then xlo else xhi) : ℤ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_mul]; linarith
        have hdiv : 10000 * |z.im| ≤
            ((hs.2.2 - hs.1 * (if 0 ≤ hs.1 then xlo else xhi) : ℤ) : ℝ) / (hs.2.1 : ℝ) :=
          (le_div_iff₀ hcyR).mpr (by linarith)
        have hceil := intDivCeil_le_real (a := hs.2.2 - hs.1 * (if 0 ≤ hs.1 then xlo else xhi)) hcy
        have hmax : (intDivCeil (hs.2.2 - hs.1 * (if 0 ≤ hs.1 then xlo else xhi)) hs.2.1 : ℝ) ≤
            (ymBoundOne xlo xhi hs : ℝ) := by
          exact_mod_cast le_max_right (0 : ℤ) _
        linarith
      constructor
      · rw [Int.cast_min]
        exact le_min hacc.1 hbound
      · exact le_min hacc.2 (le_max_left _ _)
  have hres := hfold intHalfspaces 1000000000 (fun _ h => h) ⟨by norm_num; linarith, by decide⟩
  exact ⟨by unfold ymInt; linarith [hres.1], hres.2⟩

theorem convex_cube_corner_le {A B ulo uhi vhi u v : ℝ}
    (hulo : 0 ≤ ulo) (hu1 : ulo ≤ u) (hu2 : u ≤ uhi) (hv1 : 0 ≤ v) (hv2 : v ≤ vhi) :
    (u + v) ^ 3 - A * u - B * v ≤
      max (max ((ulo + 0) ^ 3 - A * ulo - B * 0) ((uhi + 0) ^ 3 - A * uhi - B * 0))
        (max ((ulo + vhi) ^ 3 - A * ulo - B * vhi) ((uhi + vhi) ^ 3 - A * uhi - B * vhi)) := by
  have h1d : ∀ (a t b c k : ℝ), 0 ≤ a → a ≤ t → t ≤ b → 0 ≤ c →
      (t + c) ^ 3 - k * t ≤ max ((a + c) ^ 3 - k * a) ((b + c) ^ 3 - k * b) := by
    intro a t b c k ha hat htb hc
    by_cases hab : a = b
    · subst hab; have hte : t = a := le_antisymm htb hat; subst hte; exact le_max_left _ _
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hat.trans htb) hab)
      have hdiff : (b - a) * ((t + c) ^ 3 - k * t) -
          ((b - t) * ((a + c) ^ 3 - k * a) + (t - a) * ((b + c) ^ 3 - k * b)) =
          -(b - t) * (t - a) * (b - a) * (a + b + t + 3 * c) := by ring
      have hnonpos : (b - a) * ((t + c) ^ 3 - k * t) ≤
          (b - t) * ((a + c) ^ 3 - k * a) + (t - a) * ((b + c) ^ 3 - k * b) := by
        have hpos : 0 ≤ (b - t) * (t - a) * (b - a) * (a + b + t + 3 * c) := by
          have : 0 ≤ a + b + t + 3 * c := by linarith
          positivity
        linarith
      let M := max ((a + c) ^ 3 - k * a) ((b + c) ^ 3 - k * b)
      have hM : (b - t) * ((a + c) ^ 3 - k * a) + (t - a) * ((b + c) ^ 3 - k * b) ≤ (b - a) * M := by
        have h1 := mul_le_mul_of_nonneg_left (le_max_left ((a + c) ^ 3 - k * a) ((b + c) ^ 3 - k * b))
          (show 0 ≤ b - t by linarith)
        have h2 := mul_le_mul_of_nonneg_left (le_max_right ((a + c) ^ 3 - k * a) ((b + c) ^ 3 - k * b))
          (show 0 ≤ t - a by linarith)
        linarith
      exact (mul_le_mul_iff_right₀ hba).mp (hnonpos.trans hM)
  have step_v : (u + v) ^ 3 - A * u - B * v ≤
      max ((u + 0) ^ 3 - A * u - B * 0) ((u + vhi) ^ 3 - A * u - B * vhi) := by
    have h := h1d 0 v vhi u B le_rfl hv1 hv2 (hulo.trans hu1)
    have he1 : (v + u) ^ 3 - B * v - A * u = (u + v) ^ 3 - A * u - B * v := by ring
    have he2 : (0 + u) ^ 3 - B * 0 - A * u = (u + 0) ^ 3 - A * u - B * 0 := by ring
    have he3 : (vhi + u) ^ 3 - B * vhi - A * u = (u + vhi) ^ 3 - A * u - B * vhi := by ring
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have step_u0 : (u + 0) ^ 3 - A * u - B * 0 ≤
      max ((ulo + 0) ^ 3 - A * ulo - B * 0) ((uhi + 0) ^ 3 - A * uhi - B * 0) := by
    simpa only [mul_zero, sub_zero] using h1d ulo u uhi 0 A hulo hu1 hu2 le_rfl
  have step_u1 : (u + vhi) ^ 3 - A * u - B * vhi ≤
      max ((ulo + vhi) ^ 3 - A * ulo - B * vhi) ((uhi + vhi) ^ 3 - A * uhi - B * vhi) := by
    have h := h1d ulo u uhi vhi A hulo hu1 hu2 (hv1.trans hv2)
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  rcases le_max_iff.mp step_v with h | h
  · exact le_max_of_le_left (h.trans step_u0)
  · exact le_max_of_le_right (h.trans step_u1)

theorem stripG_sound {z : ℂ} (hB : InGrhBody z) {xlo xhi : ℤ}
    (hlo : (xlo : ℝ) / 10000 ≤ z.re) (hhi : z.re ≤ (xhi : ℝ) / 10000) :
    tripleRes z ≤ (stripG xlo xhi : ℝ) / (10 ^ 24 : ℝ) := by
  obtain ⟨hym, hym0⟩ := ymInt_sound hB hlo hhi
  let ym := ymInt xlo xhi
  let ulo : ℤ := if 0 < xlo * xhi then min (xlo * xlo) (xhi * xhi) else 0
  let uhi : ℤ := max (xlo * xlo) (xhi * xhi)
  let vhi : ℤ := ym * ym
  have hulo0 : (0 : ℝ) ≤ (ulo : ℝ) / 10 ^ 8 := by
    dsimp only [ulo]
    split_ifs
    · have : (0 : ℤ) ≤ min (xlo * xlo) (xhi * xhi) := le_min (mul_self_nonneg xlo) (mul_self_nonneg xhi)
      exact div_nonneg (by exact_mod_cast this) (by positivity)
    · simp
  have hu1 : (ulo : ℝ) / 10 ^ 8 ≤ z.re ^ 2 := by
    dsimp only [ulo]
    split_ifs with hpos
    · have hcases : (0 < xlo ∧ 0 < xhi) ∨ (xlo < 0 ∧ xhi < 0) := by
        rcases lt_trichotomy xlo 0 with h1 | rfl | h1
        · right; exact ⟨h1, by nlinarith⟩
        · simp at hpos
        · left; exact ⟨h1, by nlinarith⟩
      rw [Int.cast_min, min_div_of_nonneg_local (by positivity)]
      rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · apply min_le_of_left_le
        have h1 : (0 : ℝ) ≤ (xlo : ℝ) / 10000 := by
          have : (0 : ℝ) < xlo := by exact_mod_cast hx1
          positivity
        have hsq := pow_le_pow_left₀ h1 hlo 2
        push_cast; linarith
      · apply min_le_of_right_le
        have h1 : (0 : ℝ) ≤ -(xhi : ℝ) / 10000 := by
          have : (xhi : ℝ) < 0 := by exact_mod_cast hx2
          linarith
        have hsq := pow_le_pow_left₀ h1 (show -(xhi : ℝ) / 10000 ≤ -z.re by linarith) 2
        push_cast; linarith
    · simpa using sq_nonneg z.re
  have hu2 : z.re ^ 2 ≤ (uhi : ℝ) / 10 ^ 8 := by
    dsimp only [uhi]
    rw [Int.cast_max, max_div_of_nonneg_local (by positivity)]
    rcases le_total 0 z.re with h | h
    · apply le_max_of_le_right
      have hsq := pow_le_pow_left₀ h hhi 2
      push_cast; linarith
    · apply le_max_of_le_left
      have hsq := pow_le_pow_left₀ (show 0 ≤ -z.re by linarith) (show -z.re ≤ -(xlo : ℝ) / 10000 by linarith) 2
      push_cast; linarith
  have hv2 : z.im ^ 2 ≤ (vhi : ℝ) / 10 ^ 8 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hym 2
    rw [sq_abs] at hsq
    dsimp only [vhi]
    push_cast
    linarith
  have hconv := convex_cube_corner_le (A := 246 / 1000) (B := 50 / 1000)
    hulo0 hu1 hu2 (sq_nonneg z.im) hv2
  rw [tripleRes_eq_xy]
  refine hconv.trans ?_
  have hgcast (a b : ℤ) :
      ((a : ℝ) / 10 ^ 8 + (b : ℝ) / 10 ^ 8) ^ 3 -
        (246 / 1000 : ℝ) * ((a : ℝ) / 10 ^ 8) - (50 / 1000 : ℝ) * ((b : ℝ) / 10 ^ 8) =
        (gInt a b : ℝ) / (10 ^ 24 : ℝ) := by
    unfold gInt
    push_cast
    ring
  have hg0 (a : ℤ) : ((a : ℝ) / 10 ^ 8 + 0) ^ 3 -
      (246 / 1000 : ℝ) * ((a : ℝ) / 10 ^ 8) - (50 / 1000 : ℝ) * 0 =
      (gInt a 0 : ℝ) / (10 ^ 24 : ℝ) := by
    simpa only [Int.cast_zero, zero_div] using hgcast a 0
  rw [hg0 ulo, hg0 uhi, hgcast ulo vhi, hgcast uhi vhi]
  unfold stripG
  dsimp only [ym, ulo, uhi, vhi]
  simp only [Int.cast_max, max_div_of_nonneg_local (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
  exact le_rfl

theorem mem_adj_cons_cons {u v : ℤ} {tail : List ℤ} {b : ℤ} (x : ℝ)
    (hlast : (u :: v :: tail).getLast? = some b)
    (hlo : (u : ℝ) / 10000 ≤ x) (hhi : x ≤ (b : ℝ) / 10000)
    {p : ℤ → ℤ → Bool} (hok : checkAdj (u :: v :: tail) p = true) :
    ∃ c d : ℤ, (c : ℝ) / 10000 ≤ x ∧ x ≤ (d : ℝ) / 10000 ∧ p c d = true := by
  induction tail generalizing u v with
  | nil =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simp only [checkAdj, Bool.and_eq_true] at hok
    exact ⟨u, v, hlo, hhi, hok.1⟩
  | cons w rest ih =>
    change (p u v && checkAdj (v :: w :: rest) p) = true at hok
    rw [Bool.and_eq_true] at hok
    by_cases hx : x ≤ (v : ℝ) / 10000
    · exact ⟨u, v, hlo, hx, hok.1⟩
    · exact ih (by simpa [List.getLast?_cons_cons] using hlast) (le_of_not_ge hx) hok.2

theorem tripleRes_le_zero_of_left {z : ℂ} (hB : InGrhBody z) (hx : z.re ≤ (5400 / 10000 : ℝ)) :
    tripleRes z ≤ 0 := by
  have hxmin := (inGrhBody_x_bounds hB).1
  obtain ⟨c, d, hc, hd, hok⟩ := mem_adj_cons_cons z.re (u := -4146) (v := -2500)
    (tail := [0, 2500, 3500, 4300, 5000, 5400]) (b := 5400)
    (by decide) (by norm_num; linarith) (by norm_num; linarith) leftStripsOk_true
  have hsg : stripG c d ≤ 0 := of_decide_eq_true hok
  have hst := stripG_sound hB hc hd
  have h0 : (stripG c d : ℝ) / (10 ^ 24 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsg) (by positivity)
  exact hst.trans h0

theorem psd_three_of_sum_zero {α₀ α₁ α₂ : ℝ} {u₀ u₁ u₂ : ℂ}
    (hu : u₀ + u₁ + u₂ = 0)
    (h01 : 0 ≤ α₀ + α₁) (h12 : 0 ≤ α₁ + α₂) (h20 : 0 ≤ α₂ + α₀)
    (hdet : 0 ≤ α₀ * α₁ + α₁ * α₂ + α₂ * α₀) :
    0 ≤ α₀ * ‖u₀‖ ^ 2 + α₁ * ‖u₁‖ ^ 2 + α₂ * ‖u₂‖ ^ 2 := by
  have hu0 : u₀ = -(u₁ + u₂) := eq_neg_of_add_eq_zero_left (by linear_combination hu)
  rw [hu0, norm_neg]
  by_cases hsum : α₁ + α₂ = 0
  · have h2 : α₂ = -α₁ := by linarith
    rw [h2] at hdet h20 ⊢
    have hsq : α₁ ^ 2 ≤ 0 := by nlinarith
    have h10 : α₁ = 0 := by nlinarith
    have h0nn : 0 ≤ α₀ := by linarith
    simp [h10]
    positivity
  · have hpos : 0 < α₁ + α₂ := lt_of_le_of_ne h12 (Ne.symm hsum)
    have hid : (α₁ + α₂) * (α₀ * ‖u₁ + u₂‖ ^ 2 + α₁ * ‖u₁‖ ^ 2 + α₂ * ‖u₂‖ ^ 2) =
        (α₀ * α₁ + α₁ * α₂ + α₂ * α₀) * ‖u₁ + u₂‖ ^ 2 +
          ‖((α₁ : ℂ) * u₁ - (α₂ : ℂ) * u₂)‖ ^ 2 := by
      have hns (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [hns, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hrhs : 0 ≤ (α₀ * α₁ + α₁ * α₂ + α₂ * α₀) * ‖u₁ + u₂‖ ^ 2 +
        ‖((α₁ : ℂ) * u₁ - (α₂ : ℂ) * u₂)‖ ^ 2 := by positivity
    nlinarith

theorem tripleRes_orbit_psd_ordered {z₀ z₁ z₂ u₀ u₁ u₂ : ℂ}
    (hB0 : InGrhBody z₀) (hB1 : InGrhBody z₁) (hB2 : InGrhBody z₂)
    (hz : z₀ + z₁ + z₂ = 0) (hu : u₀ + u₁ + u₂ = 0)
    (h0big : (5400 / 10000 : ℝ) ≤ z₀.re) (h12 : z₁.re ≤ z₂.re) :
    tripleRes z₀ * ‖u₀‖ ^ 2 + tripleRes z₁ * ‖u₁‖ ^ 2 + tripleRes z₂ * ‖u₂‖ ^ 2 ≤ 0 := by
  have hx0max := (inGrhBody_x_bounds hB0).2
  have hx1min := (inGrhBody_x_bounds hB1).1
  have hx2min := (inGrhBody_x_bounds hB2).1
  have hxsum : z₀.re + z₁.re + z₂.re = 0 := by
    have h := congrArg Complex.re hz
    simpa only [Complex.add_re, Complex.zero_re] using h
  have hrnodes : rightStripNodes =
      (5400 : ℤ) :: (5450 : ℤ) ::
        (((List.range 36).drop 2).map (fun i => (5400 : ℤ) + 50 * (i : ℤ)) ++ [7176]) := by
    decide
  have hrlast : rightStripNodes.getLast? = some 7176 := by decide
  rw [hrnodes] at hrlast
  have hrok : checkAdj ((5400 : ℤ) :: (5450 : ℤ) ::
        (((List.range 36).drop 2).map (fun i => (5400 : ℤ) + 50 * (i : ℤ)) ++ [7176]))
      checkRightPair = true := by
    rw [← hrnodes]; exact rightStripsOk_true
  obtain ⟨xlo, xhi, hxlo, hxhi, hpair⟩ := mem_adj_cons_cons z₀.re hrlast (by norm_num; linarith)
    (by norm_num; linarith) hrok
  unfold checkRightPair at hpair
  dsimp only at hpair
  by_cases hmg : stripG xlo xhi ≤ 0
  · have hr0 : tripleRes z₀ ≤ 0 := (stripG_sound hB0 hxlo hxhi).trans
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hmg) (by positivity))
    have hr1 : tripleRes z₁ ≤ 0 := tripleRes_le_zero_of_left hB1 (by linarith)
    have hr2 : tripleRes z₂ ≤ 0 := tripleRes_le_zero_of_left hB2 (by linarith)
    nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖]
  · rw [if_neg hmg] at hpair
    set x1hi : ℤ := (-xlo) / 2 + 1
    let cuts := (List.range 6).map (fun j => (-4146 : ℤ) + (x1hi - (-4146)) * (j : ℤ) / 5)
    have hcuts_eq : cuts = (-4146 : ℤ) :: ((-4146 : ℤ) + (x1hi - (-4146)) * 1 / 5) ::
        [(-4146 : ℤ) + (x1hi - (-4146)) * 2 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 3 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 4 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 5 / 5] := by
      simp [cuts, List.range_succ]
    have hlast_val : (-4146 : ℤ) + (x1hi - (-4146)) * 5 / 5 = x1hi := by
      rw [Int.mul_ediv_cancel _ (by decide : (5 : ℤ) ≠ 0)]
      omega
    have hcuts_last : ((-4146 : ℤ) :: ((-4146 : ℤ) + (x1hi - (-4146)) * 1 / 5) ::
        [(-4146 : ℤ) + (x1hi - (-4146)) * 2 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 3 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 4 / 5,
         (-4146 : ℤ) + (x1hi - (-4146)) * 5 / 5]).getLast? = some x1hi := by
      simp [hlast_val]
    have hx1_le : z₁.re ≤ (x1hi : ℝ) / 10000 := by
      have h2x1 : 2 * z₁.re ≤ -(xlo : ℝ) / 10000 := by linarith
      have hint : (-xlo : ℤ) ≤ 2 * ((-xlo) / 2 + 1) := by omega
      have hcast : (-(xlo : ℝ)) ≤ 2 * (x1hi : ℝ) := by exact_mod_cast hint
      linarith
    have hpair' : checkAdj cuts (fun a1 b1 =>
        let a2 := max a1 (-xhi - b1)
        let b2 := -xlo - a1
        if b2 < a2 then true
        else decide (0 < -stripG a1 b1 ∧ 0 < -stripG a2 b2 ∧
          stripG xlo xhi * (-stripG a1 b1 + -stripG a2 b2) ≤ (-stripG a1 b1) * (-stripG a2 b2))) = true := hpair
    rw [hcuts_eq] at hpair'
    obtain ⟨a1, b1, ha1, hb1, hsub_ok⟩ := mem_adj_cons_cons z₁.re hcuts_last (by norm_num; linarith) hx1_le hpair'
    set a2 : ℤ := max a1 (-xhi - b1)
    set b2 : ℤ := -xlo - a1
    have ha2 : (a2 : ℝ) / 10000 ≤ z₂.re := by
      dsimp only [a2]
      rw [Int.cast_max, max_div_of_nonneg_local (by norm_num)]
      refine max_le (ha1.trans h12) ?_
      push_cast; linarith
    have hb2 : z₂.re ≤ (b2 : ℝ) / 10000 := by
      dsimp only [b2]
      push_cast; linarith
    have hab2 : ¬ b2 < a2 := by
      intro hlt
      have hltR : (b2 : ℝ) / 10000 < (a2 : ℝ) / 10000 :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num)
      linarith
    rw [if_neg hab2] at hsub_ok
    obtain ⟨hal1_pos, hal2_pos, hharm⟩ := of_decide_eq_true hsub_ok
    let S : ℝ := 10 ^ 24
    have hS : 0 < S := by positivity
    let α₀ : ℝ := -tripleRes z₀
    let α₁ : ℝ := -tripleRes z₁
    let α₂ : ℝ := -tripleRes z₂
    let m0 : ℝ := (stripG xlo xhi : ℝ) / S
    let l1 : ℝ := ((-stripG a1 b1 : ℤ) : ℝ) / S
    let l2 : ℝ := ((-stripG a2 b2 : ℤ) : ℝ) / S
    have hα₀ : -m0 ≤ α₀ := by
      have := stripG_sound hB0 hxlo hxhi
      dsimp only [α₀, m0, S]; linarith
    have hα₁ : l1 ≤ α₁ := by
      have := stripG_sound hB1 ha1 hb1
      dsimp only [α₁, l1, S]; push_cast; linarith
    have hα₂ : l2 ≤ α₂ := by
      have := stripG_sound hB2 ha2 hb2
      dsimp only [α₂, l2, S]; push_cast; linarith
    have hl1 : 0 < l1 := div_pos (by exact_mod_cast hal1_pos) hS
    have hl2 : 0 < l2 := div_pos (by exact_mod_cast hal2_pos) hS
    have hm0 : 0 < m0 := div_pos (by exact_mod_cast (lt_of_not_ge hmg)) hS
    have hharmR : m0 * (l1 + l2) ≤ l1 * l2 := by
      dsimp only [m0, l1, l2]
      have hcast : (stripG xlo xhi : ℝ) * (((-stripG a1 b1 : ℤ) : ℝ) + ((-stripG a2 b2 : ℤ) : ℝ)) ≤
          ((-stripG a1 b1 : ℤ) : ℝ) * ((-stripG a2 b2 : ℤ) : ℝ) := by exact_mod_cast hharm
      have hdiv := div_le_div_of_nonneg_right hcast (sq_nonneg S)
      convert hdiv using 1 <;> field_simp [hS.ne']
    have h01 : 0 ≤ α₀ + α₁ := by nlinarith
    have h20 : 0 ≤ α₂ + α₀ := by nlinarith
    have h12' : 0 ≤ α₁ + α₂ := by linarith
    have hdet : 0 ≤ α₀ * α₁ + α₁ * α₂ + α₂ * α₀ := by
      have h1 : (-m0) * (α₁ + α₂) + α₁ * α₂ ≤ α₀ * (α₁ + α₂) + α₁ * α₂ := by nlinarith
      have h2 : 0 ≤ (-m0) * (α₁ + α₂) + α₁ * α₂ := by
        have h1m : m0 < l1 := by nlinarith
        have h2m : m0 < l2 := by nlinarith
        have hmono : (l1 - m0) * (l2 - m0) ≤ (α₁ - m0) * (α₂ - m0) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith
      linarith
    have hpsd := psd_three_of_sum_zero hu h01 h12' h20 hdet
    dsimp only [α₀, α₁, α₂] at hpsd
    linarith

theorem tripleRes_orbit_psd {z₀ z₁ z₂ u₀ u₁ u₂ : ℂ}
    (hB0 : InGrhBody z₀) (hB1 : InGrhBody z₁) (hB2 : InGrhBody z₂)
    (hz : z₀ + z₁ + z₂ = 0) (hu : u₀ + u₁ + u₂ = 0) :
    tripleRes z₀ * ‖u₀‖ ^ 2 + tripleRes z₁ * ‖u₁‖ ^ 2 + tripleRes z₂ * ‖u₂‖ ^ 2 ≤ 0 := by
  by_cases h0 : (5400 / 10000 : ℝ) ≤ z₀.re
  · rcases le_total z₁.re z₂.re with h12 | h21
    · exact tripleRes_orbit_psd_ordered hB0 hB1 hB2 hz hu h0 h12
    · have h := tripleRes_orbit_psd_ordered (u₀ := u₀) (u₁ := u₂) (u₂ := u₁) hB0 hB2 hB1
        (by linear_combination hz) (by linear_combination hu) h0 h21
      linarith
  · by_cases h1 : (5400 / 10000 : ℝ) ≤ z₁.re
    · rcases le_total z₀.re z₂.re with h02 | h20
      · have h := tripleRes_orbit_psd_ordered (u₀ := u₁) (u₁ := u₀) (u₂ := u₂) hB1 hB0 hB2
          (by linear_combination hz) (by linear_combination hu) h1 h02
        linarith
      · have h := tripleRes_orbit_psd_ordered (u₀ := u₁) (u₁ := u₂) (u₂ := u₀) hB1 hB2 hB0
          (by linear_combination hz) (by linear_combination hu) h1 h20
        linarith
    · by_cases h2 : (5400 / 10000 : ℝ) ≤ z₂.re
      · rcases le_total z₀.re z₁.re with h01 | h10
        · have h := tripleRes_orbit_psd_ordered (u₀ := u₂) (u₁ := u₀) (u₂ := u₁) hB2 hB0 hB1
            (by linear_combination hz) (by linear_combination hu) h2 h01
          linarith
        · have h := tripleRes_orbit_psd_ordered (u₀ := u₂) (u₁ := u₁) (u₂ := u₀) hB2 hB1 hB0
            (by linear_combination hz) (by linear_combination hu) h2 h10
          linarith
      · have r0 := tripleRes_le_zero_of_left hB0 (le_of_not_ge h0)
        have r1 := tripleRes_le_zero_of_left hB1 (le_of_not_ge h1)
        have r2 := tripleRes_le_zero_of_left hB2 (le_of_not_ge h2)
        nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖]

theorem phase_third_sum_zero {k : ℕ} (hk : ¬ 3 ∣ k) :
    GoldbachLiLiuFourier.phase ((k : ℝ) * (0 : ℝ)) +
      GoldbachLiLiuFourier.phase ((k : ℝ) * (1 / 3 : ℝ)) +
      GoldbachLiLiuFourier.phase ((k : ℝ) * (2 / 3 : ℝ)) = 0 := by
  let ω : ℂ := GoldbachLiLiuFourier.phase ((k : ℝ) / 3)
  have hcube : ω ^ 3 = 1 := by
    unfold ω GoldbachLiLiuFourier.phase
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (((2 * Real.pi * ((k : ℝ) / 3) : ℝ) : ℂ) * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hne : ω ≠ 1 := by
    intro h1
    unfold ω GoldbachLiLiuFourier.phase at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hrat : ((((k : ℝ) / 3 : ℝ) : ℂ)) = (m : ℂ) := by
      apply mul_right_cancel₀ h2pi
      calc
        ((((k : ℝ) / 3 : ℝ) : ℂ)) * (2 * Real.pi * Complex.I)
            = ((2 * Real.pi * ((k : ℝ) / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hre : (k : ℝ) / 3 = (m : ℝ) := by simpa using congrArg Complex.re hrat
    have hk3 : (k : ℤ) = 3 * m := by
      have : (k : ℝ) = 3 * (m : ℝ) := by linarith
      exact_mod_cast this
    apply hk
    exact ⟨m.natAbs, by omega⟩
  have h0 : GoldbachLiLiuFourier.phase ((k : ℝ) * (0 : ℝ)) = 1 := by
    simp [GoldbachLiLiuFourier.phase]
  have h1 : GoldbachLiLiuFourier.phase ((k : ℝ) * (1 / 3 : ℝ)) = ω := by
    unfold ω; congr 1; ring
  have h2 : GoldbachLiLiuFourier.phase ((k : ℝ) * (2 / 3 : ℝ)) = ω ^ 2 := by
    unfold ω GoldbachLiLiuFourier.phase
    rw [sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h0, h1, h2]
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
  rw [hcube, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

theorem dyadic_orbit_sum_zero (L : ℕ) (t : ℝ) :
    dyadic L t + dyadic L (t + 1 / 3) + dyadic L (t + 2 / 3) = 0 := by
  unfold dyadic
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_eq_zero
  intro k _
  have hnot3 : ¬ 3 ∣ 2 ^ (k.val + 1) := by
    intro hd
    have hp := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
    omega
  have hstep (c : ℝ) :
      GoldbachLiLiuFourier.phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * (t + c)) =
        GoldbachLiLiuFourier.phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * t) *
          GoldbachLiLiuFourier.phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * c) := by
    unfold GoldbachLiLiuFourier.phase
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have h0 := hstep 0
  simp only [add_zero] at h0
  rw [h0, hstep (1 / 3), hstep (2 / 3), ← mul_add, ← mul_add, phase_third_sum_zero hnot3, mul_zero]

theorem clippedWave_orbit_sum_zero {N B : ℕ} (hB : 3 ≤ B) (t : ℝ) :
    wave N (LinnikFirstInput.clippedWeight B) t +
      wave N (LinnikFirstInput.clippedWeight B) (t + 1 / 3) +
      wave N (LinnikFirstInput.clippedWeight B) (t + 2 / 3) = 0 := by
  unfold wave
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_eq_zero
  intro k _
  by_cases hk : 3 ∣ k
  · have hzero : LinnikFirstInput.clippedWeight B k = 0 := by
      unfold LinnikFirstInput.clippedWeight
      split_ifs with hp
      · exfalso
        have h3 := (Nat.dvd_prime hp.2).mp hk
        omega
      · rfl
    simp [hzero]
  · have hstep (c : ℝ) :
        GoldbachLiLiuFourier.phase ((k : ℝ) * (t + c)) =
          GoldbachLiLiuFourier.phase ((k : ℝ) * t) *
            GoldbachLiLiuFourier.phase ((k : ℝ) * c) := by
      unfold GoldbachLiLiuFourier.phase
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have h0 := hstep 0
    simp only [add_zero] at h0
    rw [h0, hstep (1 / 3), hstep (2 / 3)]
    have hfac : (LinnikFirstInput.clippedWeight B k : ℂ) *
          (GoldbachLiLiuFourier.phase ((k : ℝ) * t) * GoldbachLiLiuFourier.phase ((k : ℝ) * 0)) +
        (LinnikFirstInput.clippedWeight B k : ℂ) *
          (GoldbachLiLiuFourier.phase ((k : ℝ) * t) * GoldbachLiLiuFourier.phase ((k : ℝ) * (1 / 3))) +
        (LinnikFirstInput.clippedWeight B k : ℂ) *
          (GoldbachLiLiuFourier.phase ((k : ℝ) * t) * GoldbachLiLiuFourier.phase ((k : ℝ) * (2 / 3))) =
        (LinnikFirstInput.clippedWeight B k : ℂ) * GoldbachLiLiuFourier.phase ((k : ℝ) * t) *
          (GoldbachLiLiuFourier.phase ((k : ℝ) * 0) +
            GoldbachLiLiuFourier.phase ((k : ℝ) * (1 / 3)) +
            GoldbachLiLiuFourier.phase ((k : ℝ) * (2 / 3))) := by ring
    rw [hfac, phase_third_sum_zero hk, mul_zero]

theorem minor_good_orbit_le_zero {N L : ℕ} (hB : 3 ≤ GoldbachLiLiuCanonicalPrefix.endpoint N 30) :
    ∫ t in Set.Ioc (0 : ℝ) 1 ∩ ((stableMajorSet N)ᶜ ∩ grhOrbitBody L),
      ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic L t / (L : ℂ)) ≤ 0 := by
  let A : Set ℝ := (stableMajorSet N)ᶜ ∩ grhOrbitBody L
  have hAm : MeasurableSet A := (stableMajorSet_measurable N).compl.inter (grhOrbitBody_measurable L)
  have hAper3 : Function.Periodic (fun t : ℝ => t ∈ A) (1 / 3) := by
    intro t
    simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, stableMajorSet_periodic N t,
      grhOrbitBody_periodic L t]
  have hAper1 : Function.Periodic (fun t : ℝ => t ∈ A) 1 := by
    convert hAper3.nat_mul 3 using 1; norm_num
  let F₀ (t : ℝ) : ℝ := ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic L t / (L : ℂ))
  have hF₀cont : Continuous F₀ := by
    have hS : Continuous (clippedCircleWave N) := wave_continuous N _
    have hZ : Continuous (fun t => dyadic L t / (L : ℂ)) := (dyadic_continuous L).div_const _
    have hR : Continuous (fun z : ℂ => tripleRes z) := by
      unfold tripleRes; fun_prop
    exact (hS.norm.pow 2).mul (hR.comp hZ)
  have hF₀per : Function.Periodic F₀ 1 := by
    intro t
    unfold F₀ clippedCircleWave wave
    have hW : ∀ k : ℕ, GoldbachLiLiuFourier.phase ((k : ℝ) * (t + 1)) =
        GoldbachLiLiuFourier.phase ((k : ℝ) * t) := by
      intro k
      unfold GoldbachLiLiuFourier.phase
      have harg : ((2 * Real.pi * ((k : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    simp_rw [hW, dyadic_periodic L t]
  let F := A.indicator F₀
  have hFper : Function.Periodic F 1 := by
    intro t; simp only [F, Set.indicator_apply, hAper1 t, hF₀per t]
  have hFint (a b : ℝ) : IntervalIntegrable F volume a b :=
    ⟨(hF₀cont.intervalIntegrable a b).1.indicator hAm,
     (hF₀cont.intervalIntegrable a b).2.indicator hAm⟩
  have hGint (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  have hbound := GoldbachLiLiuThreeTranslate.integral_orbit_energy_le hFint hGint hFper
    (fun _ => rfl) (c := (1 : ℝ)) (fun t _ => ?_)
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hAm,
      intervalIntegral.integral_zero, mul_zero] at hbound
    exact hbound
  · simp only [add_zero, mul_zero]
    have h13 : (t + 1 / 3 ∈ A) = (t ∈ A) := hAper3 t
    have h23 : (t + 2 / 3 ∈ A) = (t ∈ A) := by
      convert (hAper3.nat_mul 2) t using 2; norm_num
    by_cases ht : t ∈ A
    · have ht1 : t + 1 / 3 ∈ A := h13.mpr ht
      have ht2 : t + 2 / 3 ∈ A := h23.mpr ht
      simp only [F, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, F₀]
      have hzsum : dyadic L t / (L : ℂ) + dyadic L (t + 1 / 3) / (L : ℂ) +
          dyadic L (t + 2 / 3) / (L : ℂ) = 0 := by
        rw [← add_div, ← add_div, dyadic_orbit_sum_zero L t, zero_div]
      have husum : clippedCircleWave N t + clippedCircleWave N (t + 1 / 3) +
          clippedCircleWave N (t + 2 / 3) = 0 :=
        clippedWave_orbit_sum_zero hB t
      have hB0 : InGrhBody (dyadic L t / (L : ℂ)) := ht.2.1.1
      have hB1 : InGrhBody (dyadic L (t + 1 / 3) / (L : ℂ)) := ht.2.1.2
      have hB2 : InGrhBody (dyadic L (t + 2 / 3) / (L : ℂ)) := ht.2.2
      have hpsd := tripleRes_orbit_psd hB0 hB1 hB2 hzsum husum
      linarith
    · have ht1 : t + 1 / 3 ∉ A := fun h => ht (h13.mp h)
      have ht2 : t + 2 / 3 ∉ A := fun h => ht (h23.mp h)
      simp only [F, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht1,
        Set.indicator_of_notMem ht2, add_zero, le_refl]

end Mod3PSD

/-!
Section 6: Full-circle Re(z^2) energy bound via sieve_pair_bound_eight008
and explicit upper bound K20 <= binaryGramLimit - 16/100 via 25 excluded odd squarefree d.
-/

section ReSqAndK20

open GoldbachLiLiuFourier GoldbachLiLiuWeightedCongruence GoldbachLiLiuResidueLimits
open GoldbachLiLiuCanonicalPrefix GoldbachLiLiuZeroGap GoldbachLiLiuDivisorPrefix

noncomputable def K20 : ℝ :=
  Binary13.Products.dO * ∑' d, limitTerm 2 0 d

theorem zeroPairs_two_zero (L : ℕ) : zeroPairs L 2 0 = ∅ := by
  ext a
  simp only [zeroPairs, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  unfold GoldbachLiLiuZeroGap.total
  simp only [Fin.sum_univ_zero, Fin.sum_univ_two]
  have h1 : 0 < 2 ^ ((a.1 0).val + 1) := by positivity
  have h2 : 0 < 2 ^ ((a.1 1).val + 1) := by positivity
  omega

theorem full_reSq_energy_le_of_average_eight008 {N L B : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hP : ∀ h : ℤ, h ≠ 0 →
      primeDifferenceWeight N B h ≤
        (8008 / 1000 : ℝ) * Binary13.Products.dO * Binary13.Products.singular h.natAbs * N) :
    (∫ t in Set.Ioc (0 : ℝ) 1, ‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 *
      ((dyadic L t / (L : ℂ)) ^ 2).re) / (2 * (N : ℝ)) ≤
      (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn L 2 0 (Iic (4 * 2 ^ L)) := by
  let F := fun t => ‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2
  have hF : IntegrableOn F (Set.Ioc (0 : ℝ) 1) := ((wave_continuous N _).norm.pow 2).integrableOn_Ioc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let T := (univ : Finset (TuplePair L 2 0)).filter (fun a => gap a ≠ 0)
  have hSum : (∑ a ∈ T, primeDifferenceWeight N B (gap a)) ≤
      ((8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ)) *
        (∑ a ∈ T, Binary13.Products.singular (gap a).natAbs) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    have h := hP (gap a) (mem_filter.mp ha).2
    convert h using 1 <;> ring
  have hmom (z : ℂ) : (z ^ 2).re = GoldbachLiLiuMixedResidual.moment 2 0 z := by
    simp [GoldbachLiLiuMixedResidual.moment]
  simp_rw [hmom]
  change (∫ t in Set.Ioc (0 : ℝ) 1, F t * GoldbachLiLiuMixedResidual.moment 2 0 (dyadic L t / (L : ℂ))) /
    (2 * (N : ℝ)) ≤ _
  rw [integrate_normalized_moment hF, zeroPairs_two_zero]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  simp_rw [F, realCorrelation_eq_primeDifferenceWeight]
  rw [averageOn_eq_singular (by decide : 2 ≤ 4) (by decide : 0 ≤ 4)]
  have hpow : 0 ≤ (L : ℝ) ^ (2 + 0 : ℕ) := by positivity
  calc
    _ ≤ (((8008 / 1000 : ℝ) * Binary13.Products.dO * (N : ℝ)) *
          (∑ a ∈ T, Binary13.Products.singular (gap a).natAbs) / (L : ℝ) ^ (2 + 0 : ℕ)) /
          (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hSum hpow) (by positivity)
    _ = _ := by field_simp [hN'.ne', hL'.ne']; ring

theorem clippedReSqEnergy_eventually_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1, ‖clippedCircleWave N t‖ ^ 2 *
        ((dyadic (midLen N) t / (midLen N : ℂ)) ^ 2).re) / (2 * (N : ℝ)) ≤
        (1001 / 250 : ℝ) * K20 + ε := by
  have hconv : Tendsto (fun L : ℕ =>
      (1001 / 250 : ℝ) * Binary13.Products.dO * averageOn L 2 0 (Iic (4 * 2 ^ L)))
      atTop (𝓝 ((1001 / 250 : ℝ) * K20)) := by
    have h1 := (weighted_coincidence_tendsto 1 0 (by decide) (by decide)).const_mul
      ((1001 / 250 : ℝ) * Binary13.Products.dO)
    simpa only [K20, mul_assoc] using h1
  have hM := hconv.eventually_lt_const (show (1001 / 250 : ℝ) * K20 < (1001 / 250 : ℝ) * K20 + ε by linarith)
  filter_upwards [eventual_primeDifferenceWeight_le_for_cutoff_eight008, endpoint_thirty_eventually,
    midLen_tendsto.eventually hM, eventually_ge_atTop (1 : ℕ),
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ))]
    with N hP hB hMass hN hL
  have hB' : ⌊(N : ℝ) ^ Goldbach.eW.jw⌋₊ ≤ endpoint N 30 := by
    apply Nat.floor_le_of_le
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_).trans hB.1
    norm_num [Goldbach.eW.jw]
  have h := full_reSq_energy_le_of_average_eight008 (N := N) (L := midLen N) (B := endpoint N 30)
    hN hL (hP _ hB')
  unfold clippedCircleWave
  exact h.trans hMass.le

theorem periodAverage_neg_eq_conj {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d) (a : ZMod d) :
    periodAverage hcop (-a) = conj (periodAverage hcop a) := by
  have hd : 0 < d := NeZero.pos d
  have h1 := dyadic_at_rational_tendsto d (-a).val hcop
  have h2 := (Complex.continuous_conj.tendsto _).comp (dyadic_at_rational_tendsto d a.val hcop)
  rw [ZMod.natCast_zmod_val] at h1 h2
  apply tendsto_nhds_unique h1
  apply h2.congr
  intro L
  simp only [Function.comp_apply, map_div₀, map_natCast]
  congr 1
  unfold dyadic GoldbachLiLiuFourier.phase
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hmod : (((-a).val + a.val : ℕ) : ZMod d) = 0 := by
    push_cast; simp [ZMod.natCast_zmod_val]
  have hdvd : d ∣ ((-a).val + a.val) := (ZMod.natCast_eq_zero_iff _ d).mp hmod
  obtain ⟨m, hm⟩ := hdvd
  have harg : ((2 * Real.pi * (((2 ^ (k.val + 1) : ℕ) : ℝ) * (((-a).val : ℝ) / d)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (((2 ^ (k.val + 1) : ℕ) : ℝ) * ((a.val : ℝ) / d)) : ℝ) : ℂ) * (-Complex.I) +
        ((m * 2 ^ (k.val + 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmR : ((-a).val : ℝ) + (a.val : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hm
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have he : (((-a).val : ℝ) / (d : ℝ)) = -(a.val : ℝ) / (d : ℝ) + (m : ℝ) := by
      field_simp [hdR]; linarith
    rw [he]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem limitTerm_two_zero_le_one_one (d : ℕ) :
    limitTerm 2 0 d ≤ limitTerm 1 1 d := by
  unfold limitTerm
  split_ifs with h
  · letI : NeZero d := ⟨h.1.ne_zero⟩
    let hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr
      (Nat.not_even_iff_odd.mp (fun he => h.2 (even_iff_two_dvd.mp he)))
    have hw : 0 ≤ weight d := by
      unfold weight
      rw [if_pos h]
      unfold GoldbachLiLiuUniformDivisorTail.divisorWeight
      apply Finset.prod_nonneg
      intro p hp
      unfold GoldbachLiLiuUniformDivisorTail.primeWeight
      have hp2 : 2 < p := by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := fun h2 => h.2 (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
        exact lt_of_le_of_ne hpr.two_le (Ne.symm hne2)
      rw [if_pos hp2]
      have : (0 : ℝ) < (p : ℝ) - 2 := by
        have h2p : (2 : ℝ) < p := by exact_mod_cast hp2
        linarith
      positivity
    apply mul_le_mul_of_nonneg_left _ hw
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hre1 : (((d : ℂ)⁻¹ * ∑ a : ZMod d, periodAverage hcop a ^ 2 * periodAverage hcop (-a) ^ 0)).re =
        (d : ℝ)⁻¹ * ∑ a : ZMod d, (periodAverage hcop a ^ 2).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      simp only [pow_zero, mul_one]
    have hre2 : (((d : ℂ)⁻¹ * ∑ a : ZMod d, periodAverage hcop a ^ 1 * periodAverage hcop (-a) ^ 1)).re =
        (d : ℝ)⁻¹ * ∑ a : ZMod d, ‖periodAverage hcop a‖ ^ 2 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      apply sum_congr rfl
      intro a _
      simp only [pow_one]
      rw [periodAverage_neg_eq_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre1, hre2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro a _
    have hsq (z : ℂ) : (z ^ 2).re ≤ ‖z‖ ^ 2 := by
      rw [sq, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg z.im]
    exact hsq (periodAverage hcop a)
  · exact le_rfl

theorem limitTerm_two_zero_eq_zero_of_no_neg_one {d t : ℕ}
    (hSq : Squarefree d) (hOdd : ¬ 2 ∣ d) (ht : 0 < t)
    (hpow1 : 2 ^ t % d = 1) (hno : ∀ k < t, (2 ^ k + 1) % d ≠ 0) :
    limitTerm 2 0 d = 0 := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hSq.ne_zero
  have hdgt1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    subst hd1
    have := hno 0 ht
    simp at this
  have hlim := term_limit 1 0 (by decide) (by decide) d
  apply tendsto_nhds_unique hlim
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr
  intro L
  symm
  unfold term
  have hempty : goodPairs L 2 0 d = ∅ := by
    ext a
    simp only [goodPairs, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨_, hdvd⟩
    unfold gap GoldbachLiLiuZeroGap.total at hdvd
    simp only [Fin.sum_univ_zero, Fin.sum_univ_two, Nat.cast_zero, zero_sub, Int.natAbs_neg] at hdvd
    set u := (a.1 0).val + 1
    set v := (a.1 1).val + 1
    have hnat : d ∣ (2 ^ u + 2 ^ v) := by
      simpa only [Int.natAbs_natCast] using hdvd
    have hcop2 : Nat.Coprime 2 d :=
      Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp (fun he => hOdd (even_iff_two_dvd.mp he)))
    have hdiv_diff : ∀ x y : ℕ, x ≤ y → d ∣ (2 ^ x + 2 ^ y) → False := by
      intro x y hxy hdxy
      have hfac : 2 ^ x + 2 ^ y = 2 ^ x * (2 ^ (y - x) + 1) := by
        rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hxy]
        ring
      rw [hfac] at hdxy
      have hdvd' : d ∣ 2 ^ (y - x) + 1 := (hcop2.pow_left x).symm.dvd_of_dvd_mul_left hdxy
      let k := (y - x) % t
      have hk : k < t := Nat.mod_lt _ ht
      have hpow_mod : 2 ^ (y - x) % d = 2 ^ k % d := by
        have hdecomp : y - x = t * ((y - x) / t) + k := (Nat.div_add_mod (y - x) t).symm
        rw [hdecomp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow1, one_pow,
          Nat.one_mod_eq_one.mpr hdgt1.ne', one_mul, Nat.mod_mod]
      have hzero : (2 ^ k + 1) % d = 0 := by
        have h0 : (2 ^ (y - x) + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd'
        rw [Nat.add_mod, hpow_mod, ← Nat.add_mod] at h0
        exact h0
      exact hno k hk hzero
    rcases le_total u v with huv | hvu
    · exact hdiv_diff u v huv hnat
    · exact hdiv_diff v u hvu (by rwa [add_comm])
  simp [hempty, GoldbachLiLiuWeightedCongruence.term]

theorem limitTerm_one_one_ge_order {d t : ℕ}
    (hSq : Squarefree d) (hOdd : ¬ 2 ∣ d) (ht : 0 < t) (hpow1 : 2 ^ t % d = 1) :
    weight d / (t : ℝ) ≤ limitTerm 1 1 d := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hSq.ne_zero
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hw_nn : 0 ≤ weight d := by
    unfold weight
    rw [if_pos ⟨hSq, hOdd⟩]
    unfold GoldbachLiLiuUniformDivisorTail.divisorWeight
    apply Finset.prod_nonneg
    intro p hp
    unfold GoldbachLiLiuUniformDivisorTail.primeWeight
    have hp2 : 2 < p := by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun h2 => hOdd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
      exact lt_of_le_of_ne hpr.two_le (Ne.symm hne2)
    rw [if_pos hp2]
    have : (0 : ℝ) < (p : ℝ) - 2 := by
      have h2p : (2 : ℝ) < p := by exact_mod_cast hp2
      linarith
    positivity
  have hlim := term_limit 0 1 (by decide) (by decide) d
  have hlow_lim : Tendsto (fun L : ℕ => weight d * (1 / (t : ℝ) - 3 / (L : ℝ))) atTop
      (𝓝 (weight d / (t : ℝ))) := by
    have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun L : ℕ => 3 / (L : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (3 : ℝ)
    have hsub := (tendsto_const_nhds (x := 1 / (t : ℝ))).sub h3
    simpa only [sub_zero, mul_one_div] using hsub.const_mul (weight d)
  apply le_of_tendsto_of_tendsto hlow_lim hlim
  filter_upwards [eventually_ge_atTop (max 1 t)] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hL)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  let q := L / t
  -- Every pair (i, j) with i = r + a*t, j = r + b*t (r < t, a, b < q, a ≠ b) is in goodPairs L 1 1 d!
  let S : Finset (Fin t × Fin q × Fin q) :=
    (univ : Finset (Fin t × Fin q × Fin q)).filter (fun x => x.2.1 ≠ x.2.2)
  let f : Fin t × Fin q × Fin q → TuplePair L 1 1 := fun x =>
    (fun _ => ⟨x.1.val + x.2.1.val * t, by
        have hqt : q * t ≤ L := Nat.div_mul_le_self L t
        have ha : x.2.1.val + 1 ≤ q := x.2.1.isLt
        have : x.1.val + x.2.1.val * t < (x.2.1.val + 1) * t := by nlinarith [x.1.isLt]
        exact lt_of_lt_of_le this ((Nat.mul_le_mul_right t ha).trans hqt)⟩,
     fun _ => ⟨x.1.val + x.2.2.val * t, by
        have hqt : q * t ≤ L := Nat.div_mul_le_self L t
        have hb : x.2.2.val + 1 ≤ q := x.2.2.isLt
        have : x.1.val + x.2.2.val * t < (x.2.2.val + 1) * t := by nlinarith [x.1.isLt]
        exact lt_of_lt_of_le this ((Nat.mul_le_mul_right t hb).trans hqt)⟩)
  have hinj : Set.InjOn f S := by
    intro x _ y _ hxy
    have h1 := congrArg (fun p : TuplePair L 1 1 => (p.1 0).val) hxy
    have h2 := congrArg (fun p : TuplePair L 1 1 => (p.2 0).val) hxy
    dsimp only [f] at h1 h2
    have hr : x.1 = y.1 := Fin.ext (by
      have hm1 := congrArg (fun n => n % t) h1
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.1.isLt,
        Nat.mod_eq_of_lt y.1.isLt] at hm1
      exact hm1)
    have ha : x.2.1 = y.2.1 := Fin.ext (by
      rw [hr] at h1; exact Nat.eq_of_mul_eq_mul_right ht (by omega))
    have hb : x.2.2 = y.2.2 := Fin.ext (by
      rw [hr] at h2; exact Nat.eq_of_mul_eq_mul_right ht (by omega))
    exact Prod.ext hr (Prod.ext ha hb)
  have hsub : S.image f ⊆ goodPairs L 1 1 d := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have hne : x.2.1 ≠ x.2.2 := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · unfold gap GoldbachLiLiuZeroGap.total
      simp only [Fin.sum_univ_one, f]
      intro h0
      have heq : (2 : ℕ) ^ (x.1.val + x.2.2.val * t + 1) = 2 ^ (x.1.val + x.2.1.val * t + 1) := by
        exact_mod_cast sub_eq_zero.mp h0
      have hexp := Nat.pow_right_injective (by decide : 1 < 2) heq
      have hmul : x.2.1.val * t = x.2.2.val * t := by omega
      exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right ht hmul))
    · unfold gap GoldbachLiLiuZeroGap.total
      simp only [Fin.sum_univ_one, f]
      have hdiv_sub : ∀ a b : ℕ, a ≤ b →
          d ∣ (2 ^ (x.1.val + b * t + 1) - 2 ^ (x.1.val + a * t + 1)) := by
        intro a b hab
        have hfac : 2 ^ (x.1.val + b * t + 1) - 2 ^ (x.1.val + a * t + 1) =
            2 ^ (x.1.val + a * t + 1) * (2 ^ ((b - a) * t) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
          congr 2
          have : (b - a) * t = b * t - a * t := Nat.sub_mul b a t
          have hle : a * t ≤ b * t := Nat.mul_le_mul_right t hab
          omega
        rw [hfac]
        apply dvd_mul_of_dvd_right
        by_cases hd1 : d = 1
        · simp [hd1]
        · have hdgt1 : 1 < d := by omega
          apply Nat.dvd_of_mod_eq_zero
          have h1 : 2 ^ ((b - a) * t) % d = 1 := by
            rw [mul_comm, pow_mul, Nat.pow_mod, hpow1, one_pow, Nat.one_mod_eq_one.mpr hdgt1.ne']
          have hpos : 1 ≤ 2 ^ ((b - a) * t) := Nat.one_le_pow _ _ (by decide)
          have := Nat.div_add_mod (2 ^ ((b - a) * t)) d
          rw [h1] at this
          have hsub1 : 2 ^ ((b - a) * t) - 1 = d * (2 ^ ((b - a) * t) / d) := by omega
          rw [hsub1, Nat.mul_mod_right]
      rcases le_total x.2.1.val x.2.2.val with h12 | h21
      · have hle : (2 : ℕ) ^ (x.1.val + x.2.1.val * t + 1) ≤ 2 ^ (x.1.val + x.2.2.val * t + 1) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
        have hna : (((2 ^ (x.1.val + x.2.2.val * t + 1) : ℕ) : ℤ) -
            ((2 ^ (x.1.val + x.2.1.val * t + 1) : ℕ) : ℤ)).natAbs =
            2 ^ (x.1.val + x.2.2.val * t + 1) - 2 ^ (x.1.val + x.2.1.val * t + 1) := by
          rw [← Nat.cast_sub hle, Int.natAbs_natCast]
        rw [hna]; exact hdiv_sub x.2.1.val x.2.2.val h12
      · have hle : (2 : ℕ) ^ (x.1.val + x.2.2.val * t + 1) ≤ 2 ^ (x.1.val + x.2.1.val * t + 1) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
        have hna : (((2 ^ (x.1.val + x.2.2.val * t + 1) : ℕ) : ℤ) -
            ((2 ^ (x.1.val + x.2.1.val * t + 1) : ℕ) : ℤ)).natAbs =
            2 ^ (x.1.val + x.2.1.val * t + 1) - 2 ^ (x.1.val + x.2.2.val * t + 1) := by
          rw [← Int.natAbs_neg, neg_sub, ← Nat.cast_sub hle, Int.natAbs_natCast]
        rw [hna]; exact hdiv_sub x.2.2.val x.2.1.val h21
  have hScard : S.card + t * q = t * (q * q) := by
    have hcomp : S.card + ((univ : Finset (Fin t × Fin q × Fin q)).filter (fun x => x.2.1 = x.2.2)).card =
        (univ : Finset (Fin t × Fin q × Fin q)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin t × Fin q × Fin q))) (p := fun x => x.2.1 = x.2.2)
      simpa only [S, add_comm] using h
    have hdiag : ((univ : Finset (Fin t × Fin q × Fin q)).filter (fun x => x.2.1 = x.2.2)).card = t * q := by
      have heq : (univ : Finset (Fin t × Fin q × Fin q)).filter (fun x => x.2.1 = x.2.2) =
          (univ : Finset (Fin t × Fin q)).image (fun p => (p.1, p.2, p.2)) := by
        ext ⟨r, a, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
        constructor
        · intro hab; exact ⟨(r, a), by simp [hab]⟩
        · rintro ⟨⟨r', a'⟩, rfl, rfl, rfl⟩; rfl
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      simp [Fintype.card_prod]
    have huniv : (univ : Finset (Fin t × Fin q × Fin q)).card = t * (q * q) := by
      simp [Fintype.card_prod]
    omega
  have hcard_le : S.card ≤ (goodPairs L 1 1 d).card := by
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (goodPairs L 1 1 d).card := Finset.card_le_card hsub
  have hqL : (L : ℝ) - (t : ℝ) ≤ (q : ℝ) * (t : ℝ) := by
    have hm : L < (q + 1) * t := by
      simpa only [mul_comm, q] using Nat.lt_mul_div_succ L ht
    have hmR : (L : ℝ) ≤ ((q : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hm.le
    linarith
  have hqt_le : (q : ℝ) * (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_mul_le_self L t
  have hcardR : (L : ℝ) ^ 2 / (t : ℝ) - 3 * (L : ℝ) ≤ ((goodPairs L 1 1 d).card : ℝ) := by
    have hS_R : ((S.card : ℕ) : ℝ) = (t : ℝ) * ((q : ℝ) * (q : ℝ)) - (t : ℝ) * (q : ℝ) := by
      have : (S.card : ℝ) + (t : ℝ) * (q : ℝ) = (t : ℝ) * ((q : ℝ) * (q : ℝ)) := by exact_mod_cast hScard
      linarith
    have hcard_R : (S.card : ℝ) ≤ ((goodPairs L 1 1 d).card : ℝ) := by exact_mod_cast hcard_le
    have hsq : ((L : ℝ) - (t : ℝ)) ^ 2 ≤ ((q : ℝ) * (t : ℝ)) ^ 2 := by
      have hLt : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hL)
      exact pow_le_pow_left₀ (by linarith) hqL 2
    have hdiv : ((L : ℝ) - (t : ℝ)) ^ 2 / (t : ℝ) ≤ (t : ℝ) * ((q : ℝ) * (q : ℝ)) := by
      rw [div_le_iff₀ htR]
      nlinarith
    have hexp : ((L : ℝ) - (t : ℝ)) ^ 2 / (t : ℝ) = (L : ℝ) ^ 2 / (t : ℝ) - 2 * (L : ℝ) + (t : ℝ) := by
      field_simp [htR.ne']; ring
    linarith
  unfold term
  have hdiv2 : 1 / (t : ℝ) - 3 / (L : ℝ) ≤ ((goodPairs L 1 1 d).card : ℝ) / (L : ℝ) ^ (1 + 1 : ℕ) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, le_div_iff₀ (sq_pos_of_pos hLR)]
    have : (1 / (t : ℝ) - 3 / (L : ℝ)) * (L : ℝ) ^ 2 = (L : ℝ) ^ 2 / (t : ℝ) - 3 * (L : ℝ) := by
      field_simp [htR.ne', hLR.ne']
    linarith
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv2 hw_nn

-- 25 explicit odd squarefree d with -1 not in <2> mod d, giving sum w(d)/ord_d(2) > 250/1000!
def excludedK20Rows : List (ℕ × ℕ × List ℕ) :=
  [(15, 4, [3, 5]), (7, 3, [7]), (21, 6, [3, 7]), (51, 8, [3, 17]), (39, 12, [3, 13]),
   (31, 5, [31]), (105, 12, [3, 5, 7]), (35, 12, [5, 7]), (23, 11, [23]), (93, 10, [3, 31]),
   (255, 8, [3, 5, 17]), (85, 8, [5, 17]), (195, 12, [3, 5, 13]), (69, 22, [3, 23]),
   (165, 20, [3, 5, 11]), (55, 20, [5, 11]), (73, 9, [73]), (273, 12, [3, 7, 13]),
   (91, 12, [7, 13]), (87, 28, [3, 29]), (123, 20, [3, 41]), (127, 7, [127]),
   (89, 11, [89]), (47, 23, [47]), (111, 36, [3, 37])]

def validExcludedRow (r : ℕ × ℕ × List ℕ) : Bool :=
  let d := r.1
  let t := r.2.1
  let ps := r.2.2
  decide (1 < d ∧ d % 2 = 1 ∧ 0 < t ∧ d = ps.prod ∧ ps.Nodup ∧ 2 ^ t % d = 1) &&
    ps.all (fun p => decide (Nat.Prime p ∧ 2 < p)) &&
    (List.range t).all (fun k => decide ((2 ^ k + 1) % d ≠ 0))

def excludedRowDenom (r : ℕ × ℕ × List ℕ) : ℕ :=
  r.2.1 * (r.2.2.map (fun p => p - 2)).prod

def excludedSumQ : ℚ :=
  (excludedK20Rows.map (fun r => (1 : ℚ) / (excludedRowDenom r : ℚ))).sum

set_option maxHeartbeats 8000000 in
theorem excludedK20Rows_valid :
    excludedK20Rows.all validExcludedRow = true ∧
      (excludedK20Rows.map Prod.fst).Nodup ∧
      (250 / 1000 : ℚ) ≤ excludedSumQ := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num [excludedSumQ, excludedK20Rows, excludedRowDenom]

theorem weight_eq_of_factors {d : ℕ} {ps : List ℕ}
    (hd : d = ps.prod) (hnod : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p) :
    Squarefree d ∧ ¬ 2 ∣ d ∧
      weight d = 1 / (((ps.map (fun p : ℕ => p - 2)).prod : ℕ) : ℝ) := by
  have hsq_odd_list : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, Nat.Prime p ∧ 2 < p) →
      Squarefree l.prod ∧ ¬ 2 ∣ l.prod := by
    intro l
    induction l with
    | nil => intros; simp
    | cons p rest ih =>
      intro hnodl hprl
      rw [List.nodup_cons] at hnodl
      have hp := hprl p List.mem_cons_self
      have hrest := ih hnodl.2 (fun q hq => hprl q (List.mem_cons_of_mem _ hq))
      rw [List.prod_cons]
      have hcop : Nat.Coprime p rest.prod := by
        have hpf_r : rest.prod = ∏ q ∈ rest.toFinset, q := by
          simpa using (List.prod_toFinset (f := id) hnodl.2).symm
        rw [hpf_r]
        apply Nat.Coprime.prod_right
        intro q hq
        rw [List.mem_toFinset] at hq
        have hqp := hprl q (List.mem_cons_of_mem _ hq)
        have hne : p ≠ q := fun he => hnodl.1 (he ▸ hq)
        exact (Nat.coprime_primes hp.1 hqp.1).mpr hne
      refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp.1.squarefree, hrest.1⟩, ?_⟩
      intro h2
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h2p | h2r
      · have := (Nat.dvd_prime hp.1).mp h2p
        omega
      · exact hrest.2 h2r
  have hsq_odd : Squarefree d ∧ ¬ 2 ∣ d := by
    rw [hd]; exact hsq_odd_list ps hnod hpr
  refine ⟨hsq_odd.1, hsq_odd.2, ?_⟩
  unfold weight
  rw [if_pos hsq_odd]
  unfold GoldbachLiLiuUniformDivisorTail.divisorWeight
  have hdvd_mem : ∀ (l : List ℕ) (q : ℕ), Nat.Prime q → (∀ p ∈ l, Nat.Prime p) → q ∣ l.prod → q ∈ l := by
    intro l
    induction l with
    | nil => intro q hq _ hd1; exact False.elim (hq.not_dvd_one hd1)
    | cons p rest ih =>
      intro q hq hpl hd1
      rw [List.prod_cons] at hd1
      rcases hq.dvd_mul.mp hd1 with hqp | hqr
      · have hprp := hpl p List.mem_cons_self
        have : q = p := ((Nat.dvd_prime hprp).mp hqp).resolve_left hq.ne_one
        exact this ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih q hq (fun r hr => hpl r (List.mem_cons_of_mem _ hr)) hqr)
  have hpf : d.primeFactors = ps.toFinset := by
    ext q
    rw [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hq, hqd, _⟩
      rw [hd] at hqd
      exact hdvd_mem ps q hq (fun p hp => (hpr p hp).1) hqd
    · intro hq
      have hprq := (hpr q hq).1
      refine ⟨hprq, ?_, hsq_odd.1.ne_zero⟩
      rw [hd]
      exact List.dvd_prod hq
  rw [hpf, List.prod_toFinset _ hnod]
  have hprod : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ 2 < p) →
      (l.map (fun p => GoldbachLiLiuUniformDivisorTail.primeWeight p)).prod =
        1 / (((l.map (fun p : ℕ => p - 2)).prod : ℕ) : ℝ) := by
    intro l
    induction l with
    | nil => intros; simp
    | cons p rest ih =>
      intro hprl
      have hp := hprl p List.mem_cons_self
      have ihr := ih (fun q hq => hprl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [ihr]
      unfold GoldbachLiLiuUniformDivisorTail.primeWeight
      rw [if_pos hp.2]
      have hp2 : 2 ≤ p := by omega
      rw [Nat.cast_sub hp2, Nat.cast_ofNat]
      simp only [one_div]
      rw [← mul_inv]
  exact hprod ps hpr

theorem K20_le_binaryGramLimit_sub :
    K20 ≤ GoldbachLiLiuFourier.binaryGramLimit - 1625 / 10000 := by
  have hsum11 : Summable (limitTerm 1 1) :=
    GoldbachLiLiuWeightedCongruence.limitTerm_summable 0 1 (by decide) (by decide)
  have hsum20 : Summable (limitTerm 2 0) :=
    GoldbachLiLiuWeightedCongruence.limitTerm_summable 1 0 (by decide) (by decide)
  let S : Finset ℕ := (excludedK20Rows.map Prod.fst).toFinset
  have hdiff_nn (d : ℕ) : 0 ≤ limitTerm 1 1 d - limitTerm 2 0 d :=
    sub_nonneg.mpr (limitTerm_two_zero_le_one_one d)
  have hsum_diff : Summable (fun d => limitTerm 1 1 d - limitTerm 2 0 d) := hsum11.sub hsum20
  have hfin_le : (∑ d ∈ S, (limitTerm 1 1 d - limitTerm 2 0 d)) ≤
      (∑' d, limitTerm 1 1 d) - (∑' d, limitTerm 2 0 d) := by
    rw [← hsum11.tsum_sub hsum20]
    exact Summable.sum_le_tsum S (fun d _ => hdiff_nn d) hsum_diff
  have hrow_ge : (250 / 1000 : ℝ) ≤ ∑ d ∈ S, (limitTerm 1 1 d - limitTerm 2 0 d) := by
    obtain ⟨hall, hnod, hQ⟩ := excludedK20Rows_valid
    have hQR : ((250 / 1000 : ℚ) : ℝ) ≤ (excludedSumQ : ℝ) := by exact_mod_cast hQ
    push_cast at hQR
    refine hQR.trans ?_
    rw [show S = (excludedK20Rows.map Prod.fst).toFinset from rfl,
      List.sum_toFinset _ hnod, List.map_map]
    unfold excludedSumQ
    rw [Rat.cast_list_sum, List.map_map]
    have hlist_le : ∀ (l : List (ℕ × ℕ × List ℕ)),
        (∀ r ∈ l, validExcludedRow r = true) →
        (l.map (fun r => (((1 : ℚ) / (excludedRowDenom r : ℚ) : ℚ) : ℝ))).sum ≤
          (l.map (fun r => limitTerm 1 1 r.1 - limitTerm 2 0 r.1)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hr := hl r List.mem_cons_self
        have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        apply add_le_add _ hih
        unfold validExcludedRow at hr
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨⟨hd1, hdodd, htpos, hdprod, hpsnod, hpow1⟩, hpr⟩, hno⟩ := hr
        obtain ⟨hSq, hOdd, hw⟩ := weight_eq_of_factors hdprod hpsnod hpr
        have h20 := limitTerm_two_zero_eq_zero_of_no_neg_one hSq hOdd htpos hpow1
          (fun k hk => hno k (List.mem_range.mpr hk))
        have h11 := limitTerm_one_one_ge_order hSq hOdd htpos hpow1
        rw [h20, sub_zero]
        refine le_trans ?_ h11
        rw [hw]
        unfold excludedRowDenom
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_mul, div_div,
          mul_comm (r.2.1 : ℝ)]
    exact hlist_le excludedK20Rows (fun r hr => List.all_eq_true.mp hall r hr)
  have h1 : (250 / 1000 : ℝ) ≤ (∑' d, limitTerm 1 1 d) - (∑' d, limitTerm 2 0 d) :=
    hrow_ge.trans hfin_le
  have hYb : (13 / 20 : ℝ) ≤ Binary13.Products.dO := Binary13.Products.Yb
  have h2 := mul_le_mul_of_nonneg_left h1 Binary13.Products.qQ.le
  unfold K20 GoldbachLiLiuFourier.binaryGramLimit
  nlinarith

end ReSqAndK20

/-!
Section 7: Major-arc bound for tripleRes via stable_actual_model_eventually_le,
midLen principal head limit, and explicit upper bound on oddSixthGram.
-/

section MajorArcAndSixthGram

open GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuWeightedCongruence
open GoldbachLiLiuMixedResidual GoldbachLiLiuMixedGauss
open PacketResidualPrincipal (poleLog poleOddPart)

def triplePowers : Fin 3 → ℕ × ℕ
  | 0 => (3, 3)
  | 1 => (1, 1)
  | 2 => (2, 0)

noncomputable def tripleWeights : Fin 3 → ℝ
  | 0 => 1
  | 1 => -aW
  | 2 => -bW

theorem tripleRes_eq_moments (z : ℂ) :
    tripleRes z = ∑ k : Fin 3, tripleWeights k * moment (triplePowers k).1 (triplePowers k).2 z := by
  rw [Fin.sum_univ_three]
  unfold tripleRes tripleWeights triplePowers moment
  have h1 : (z ^ 3 * conj z ^ 3).re = ‖z‖ ^ 6 := by
    have : z ^ 3 * conj z ^ 3 = (z * conj z) ^ 3 := by ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have h2 : (z ^ 1 * conj z ^ 1).re = ‖z‖ ^ 2 := by
    rw [pow_one, pow_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : (z ^ 2 * conj z ^ 0).re = (z ^ 2).re := by simp
  rw [h1, h2, h3]
  ring

-- Parameterized frequency index type for arbitrary L:
abbrev TripleFreq (L : ℕ) := Σ k : Fin 3, TuplePair L (triplePowers k).1 (triplePowers k).2 × Fin 2

def tripleFreqVal {L : ℕ} (z : TripleFreq L) : ℤ :=
  if z.2.2 = 0 then -(gap z.2.1) else gap z.2.1

noncomputable def tripleFreqWeight {L : ℕ} (z : TripleFreq L) : ℂ :=
  ((tripleWeights z.1 / (2 * (L : ℝ) ^ ((triplePowers z.1).1 + (triplePowers z.1).2)) : ℝ) : ℂ)

noncomputable def tripleFreqMass {L : ℕ} (z : TripleFreq L) : ℝ :=
  if tripleFreqVal z = 0 then 0 else 32 * (2 * Binary13.Products.dO * Binary13.Products.singular (tripleFreqVal z).natAbs)

theorem tripleFreqVal_even {L : ℕ} (z : TripleFreq L) : Even (tripleFreqVal z).natAbs := by
  have hgap_even : ∀ {i j : ℕ} (a : TuplePair L i j), Even (gap a).natAbs := by
    intro i j a
    unfold gap GoldbachLiLiuZeroGap.total
    have hsum_even : ∀ {r : ℕ} (x : Fin r → Fin L), Even (∑ m : Fin r, (2 : ℤ) ^ ((x m).val + 1)) := by
      intro r x
      have hdvd : (2 : ℤ) ∣ ∑ m : Fin r, (2 : ℤ) ^ ((x m).val + 1) := by
        apply Finset.dvd_sum
        intro m _
        rw [pow_succ']
        exact dvd_mul_right _ _
      exact even_iff_two_dvd.mpr hdvd
    have he := (hsum_even a.2).sub (hsum_even a.1)
    have h2 : (2 : ℤ) ∣ (∑ m : Fin j, (2 : ℤ) ^ ((a.2 m).val + 1)) - ∑ m : Fin i, (2 : ℤ) ^ ((a.1 m).val + 1) :=
      even_iff_two_dvd.mp he
    have hcast : ((∑ m : Fin j, 2 ^ ((a.2 m).val + 1) : ℕ) : ℤ) - ((∑ m : Fin i, 2 ^ ((a.1 m).val + 1) : ℕ) : ℤ) =
        (∑ m : Fin j, (2 : ℤ) ^ ((a.2 m).val + 1)) - ∑ m : Fin i, (2 : ℤ) ^ ((a.1 m).val + 1) := by
      push_cast; rfl
    rw [hcast]
    exact even_iff_two_dvd.mpr (Int.natCast_dvd.mp (by simpa using h2))
  unfold tripleFreqVal
  split_ifs
  · rw [Int.natAbs_neg]; exact hgap_even z.2.1
  · exact hgap_even z.2.1

theorem crossFourier_tripleRes_eq (L : ℕ) (t : ℝ) :
    crossFourier (univ : Finset (TripleFreq L)) tripleFreqVal tripleFreqWeight t =
      (tripleRes (dyadic L t / (L : ℂ)) : ℂ) := by
  unfold crossFourier
  rw [Fintype.sum_sigma, tripleRes_eq_moments, Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, GoldbachLiLiuFourier.normalized_moment_expansion, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro a _
  rw [Fin.sum_univ_two]
  let d : ℝ := (L : ℝ) ^ ((triplePowers k).1 + (triplePowers k).2)
  let x : ℝ := (gap a : ℝ) * t
  let w : ℝ := tripleWeights k
  have h1 : tripleFreqVal (⟨k, a, 0⟩ : TripleFreq L) = -(gap a) := by simp [tripleFreqVal]
  have h2 : tripleFreqVal (⟨k, a, 1⟩ : TripleFreq L) = gap a := by simp [tripleFreqVal]
  have hw1 : tripleFreqWeight (⟨k, a, 0⟩ : TripleFreq L) = ((w / (2 * d) : ℝ) : ℂ) := rfl
  have hw2 : tripleFreqWeight (⟨k, a, 1⟩ : TripleFreq L) = ((w / (2 * d) : ℝ) : ℂ) := rfl
  rw [h1, h2, hw1, hw2]
  have hph : crossPhase (((-(gap a) : ℤ) : ℝ) * t) + crossPhase ((gap a : ℝ) * t) =
      2 * ((GoldbachLiLiuFourier.phase (-x)).re : ℂ) := by
    unfold crossPhase GoldbachLiLiuFourier.phase
    have he1 : (((-(gap a) : ℤ) : ℝ) * t) = -x := by dsimp [x]; push_cast; ring
    rw [he1]
    have hconj : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        conj (Complex.exp (((2 * Real.pi * (-x) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    rw [hconj, Complex.add_conj]
    push_cast; ring
  have hsum : ((w / (2 * d) : ℝ) : ℂ) * crossPhase (((-(gap a) : ℤ) : ℝ) * t) +
      ((w / (2 * d) : ℝ) : ℂ) * crossPhase ((gap a : ℝ) * t) =
      ((w / (2 * d) : ℝ) : ℂ) * (crossPhase (((-(gap a) : ℤ) : ℝ) * t) +
        crossPhase ((gap a : ℝ) * t)) := by ring
  rw [hsum, hph]
  change ((w / (2 * d) : ℝ) : ℂ) * (2 * ((GoldbachLiLiuFourier.phase (-x)).re : ℂ)) =
    (w : ℂ) * ((GoldbachLiLiuFourier.phase (-x)).re : ℂ) / (d : ℂ)
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    push_cast
    field_simp [hdC]

theorem tripleFreqMass_nonneg {L : ℕ} (z : TripleFreq L) : 0 ≤ tripleFreqMass z := by
  unfold tripleFreqMass
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) Binary13.Products.qQ.le) (Binary13.Products.Qy _).le)

theorem tripleFreqMass_controls_gauss {L r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hr : 1 < r)
    (Q : Finset ℕ) (z : TripleFreq L) :
    (∑ q ∈ Q, ‖primitivePrincipalAverage χ (tripleFreqVal z) q‖) ≤
      tripleFreqMass z / Real.sqrt (r : ℝ) := by
  unfold tripleFreqMass
  split_ifs with hh
  · simp [hh, primitivePrincipalAverage_at_zero χ hχ hr]
  · let m := (tripleFreqVal z).natAbs
    have hm : 0 < m := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh)
    have he : Even m := tripleFreqVal_even z
    refine (sum_le_sum (fun q _ => primitivePrincipalAverage_norm_le_coefficient χ _)).trans ?_
    have hb := GoldbachLiLiuMixedGauss.sum_primitive_principal_abs_le χ hχ m hm he Q
    rw [GoldbachLiLiuMixedGauss.ordinary_norm_eq_singular m hm he] at hb
    exact hb

theorem tripleFreqMass_sum_bounded :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℕ in atTop,
      (∑ z : TripleFreq L, ‖tripleFreqWeight z‖ * tripleFreqMass z) ≤ A := by
  have hlim (k : Fin 3) : ∃ B : ℝ, ∀ᶠ L : ℕ in atTop,
      averageOn L (triplePowers k).1 (triplePowers k).2 (Iic (4 * 2 ^ L)) ≤ B := by
    fin_cases k
    · have h := weighted_coincidence_tendsto 2 3 (by decide) (by decide)
      exact ⟨(∑' d, limitTerm 3 3 d) + 1, (h.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)⟩
    · have h := weighted_coincidence_tendsto 0 1 (by decide) (by decide)
      exact ⟨(∑' d, limitTerm 1 1 d) + 1, (h.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)⟩
    · have h := weighted_coincidence_tendsto 1 0 (by decide) (by decide)
      exact ⟨(∑' d, limitTerm 2 0 d) + 1, (h.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)⟩
  obtain ⟨B0, hB0⟩ := hlim 0
  obtain ⟨B1, hB1⟩ := hlim 1
  obtain ⟨B2, hB2⟩ := hlim 2
  let B := max (max B0 B1) (max B2 1)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨320 * Binary13.Products.dO * B, by have := Binary13.Products.qQ; positivity, ?_⟩
  filter_upwards [hB0, hB1, hB2, eventually_ge_atTop 1] with L h0 h1 h2 hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Fintype.sum_sigma]
  have hterm (k : Fin 3) :
      (∑ p : TuplePair L (triplePowers k).1 (triplePowers k).2 × Fin 2,
        ‖tripleFreqWeight (⟨k, p⟩ : TripleFreq L)‖ * tripleFreqMass (⟨k, p⟩ : TripleFreq L)) ≤
        |tripleWeights k| * (64 * Binary13.Products.dO *
          averageOn L (triplePowers k).1 (triplePowers k).2 (Iic (4 * 2 ^ L))) := by
    rw [Fintype.sum_prod_type]
    have hi : (triplePowers k).1 ≤ 4 := by fin_cases k <;> decide
    have hj : (triplePowers k).2 ≤ 4 := by fin_cases k <;> decide
    rw [averageOn_eq_singular hi hj]
    let d : ℝ := (L : ℝ) ^ ((triplePowers k).1 + (triplePowers k).2)
    have hdpos : 0 < d := by positivity
    have hinner (a : TuplePair L (triplePowers k).1 (triplePowers k).2) :
        (∑ s : Fin 2, ‖tripleFreqWeight (⟨k, a, s⟩ : TripleFreq L)‖ *
          tripleFreqMass (⟨k, a, s⟩ : TripleFreq L)) =
        if gap a = 0 then 0 else
          (|tripleWeights k| / d) * (64 * Binary13.Products.dO * Binary13.Products.singular (gap a).natAbs) := by
      rw [Fin.sum_univ_two]
      unfold tripleFreqWeight tripleFreqMass tripleFreqVal
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        neg_eq_zero, Int.natAbs_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos (mul_pos (by norm_num) hdpos)]
      by_cases hg : gap a = 0
      · simp [hg]
      · simp only [hg, ↓reduceIte]
        ring
    simp_rw [hinner]
    have hfilt : (∑ a : TuplePair L (triplePowers k).1 (triplePowers k).2,
        if gap a = 0 then (0 : ℝ) else
          (|tripleWeights k| / d) * (64 * Binary13.Products.dO * Binary13.Products.singular (gap a).natAbs)) =
        ∑ a ∈ (univ : Finset (TuplePair L (triplePowers k).1 (triplePowers k).2)).filter (fun a => gap a ≠ 0),
          (|tripleWeights k| / d) * (64 * Binary13.Products.dO * Binary13.Products.singular (gap a).natAbs) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases hg : gap a = 0 <;> simp [hg]
    rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum]
    have heq : (|tripleWeights k| / d) * (64 * Binary13.Products.dO *
        ∑ a ∈ (univ : Finset (TuplePair L (triplePowers k).1 (triplePowers k).2)).filter (fun a => gap a ≠ 0),
          Binary13.Products.singular (gap a).natAbs) =
        |tripleWeights k| * (64 * Binary13.Products.dO *
          ((∑ a ∈ (univ : Finset (TuplePair L (triplePowers k).1 (triplePowers k).2)).filter (fun a => gap a ≠ 0),
            Binary13.Products.singular (gap a).natAbs) / d)) := by ring
    exact le_of_eq heq
  calc
    _ ≤ ∑ k : Fin 3, |tripleWeights k| * (64 * Binary13.Products.dO *
          averageOn L (triplePowers k).1 (triplePowers k).2 (Iic (4 * 2 ^ L))) :=
          sum_le_sum (fun k _ => hterm k)
    _ ≤ ∑ k : Fin 3, |tripleWeights k| * (64 * Binary13.Products.dO * B) := by
          apply sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by have := Binary13.Products.qQ; positivity)
          fin_cases k
          · exact h0.trans ((le_max_left _ _).trans (le_max_left _ _))
          · exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
          · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    _ = (∑ k : Fin 3, |tripleWeights k|) * (64 * Binary13.Products.dO * B) := (Finset.sum_mul ..).symm
    _ ≤ 320 * Binary13.Products.dO * B := by
          have hw : ∑ k : Fin 3, |tripleWeights k| ≤ 5 := by
            rw [Fin.sum_univ_three]
            norm_num [tripleWeights, aW, bW]
          have hDB : 0 < Binary13.Products.dO * B := mul_pos Binary13.Products.qQ hB
          nlinarith only [hw, hDB]

abbrev TripleFreqIdx := Σ L : ℕ, TripleFreq L

def tripleFreqEmb (L : ℕ) : TripleFreq L ↪ TripleFreqIdx :=
  ⟨fun z => ⟨L, z⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

def tripleFreqSet (L : ℕ) : Finset TripleFreqIdx :=
  (univ : Finset (TripleFreq L)).map (tripleFreqEmb L)

def tripleFreqIdxVal (z : TripleFreqIdx) : ℤ := tripleFreqVal z.2

noncomputable def tripleFreqIdxWeight (z : TripleFreqIdx) : ℂ := tripleFreqWeight z.2

noncomputable def tripleFreqIdxMass (z : TripleFreqIdx) : ℝ := tripleFreqMass z.2

theorem tripleRes_major_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ stableMajorSet n,
        ‖clippedCircleWave n t‖ ^ 2 * tripleRes (dyadic (midLen n) t / (midLen n : ℂ))) ≤
        (∫ t in Set.Ioc (0 : ℝ) 1,
          arcEnergyDensity (stableArcDenominators (stableWidthParameter n))
            (stableArcRadius n (stableWidthParameter n)) (stablePole n) t *
            tripleRes (dyadic (midLen n) t / (midLen n : ℂ))) + ε * (n : ℝ) := by
  let D (n : ℕ) (t : ℝ) : ℝ := tripleRes (dyadic (midLen n) t / (midLen n : ℂ))
  let E (n : ℕ) : Set ℝ := {t | 0 < D n t}
  have hDcont (n : ℕ) : Continuous (D n) := by
    have hZ : Continuous (fun t => dyadic (midLen n) t / (midLen n : ℂ)) :=
      (dyadic_continuous (midLen n)).div_const _
    have hR : Continuous (fun z : ℂ => tripleRes z) := by unfold tripleRes; fun_prop
    exact hR.comp hZ
  have hRemoval : ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖clippedCircleWave n t - stableMangoldtWave n t‖ ^ 2) ≤
        (n : ℝ) / (1 + Real.log n) ^ 5 := by
    have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [primePowerRemoval_L2_eventually (1 / 32) (by norm_num),
      hLog.eventually_ge_atTop (1 : ℝ)] with n hPP hLog
    have hBound := hPP (endpoint n 30)
    change (∫ t in (0 : ℝ)..1, ‖stableMangoldtWave n t - clippedCircleWave n t‖ ^ 2) ≤ _ at hBound
    have hp (t : ℝ) : ‖clippedCircleWave n t - stableMangoldtWave n t‖ =
        ‖stableMangoldtWave n t - clippedCircleWave n t‖ := norm_sub_rev _ _
    simp_rw [hp]
    refine hBound.trans ?_
    have hpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hLog
    have hU : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    calc
      (1 / 32 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 5
          = (n : ℝ) / (2 * Real.log (n : ℝ)) ^ 5 := by rw [mul_pow]; norm_num; ring
      _ ≤ (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 5 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (pow_le_pow_left₀ (by positivity) hU 5)
  have hParams : ∀ᶠ n : ℕ in atTop,
      (stableWidthParameter n : ℝ) ≤ (n : ℝ) ^ (414 / 1000 : ℝ) ∧
      2 * (stableWidthParameter n : ℝ) ^ 2 < n ∧ midLen n ≤ poleLog n ∧
      (∀ q ∈ stableArcDenominators (stableWidthParameter n),
        8 * (Nat.log 2 (poleOddPart q) / 10) ≤ midLen n) ∧
      (∫ t in (0 : ℝ)..1, ‖clippedCircleWave n t‖ ^ 2) ≤ (n : ℝ) * (1 + Real.log n) ^ 2 := by
    filter_upwards [stableWidthParameters_eventually, eventually_ge_atTop (4 : ℕ),
      midLen_log_lower_eventually, natLog_tendsto.eventually_ge_atTop 10] with n hP hn hMlog hL10
    have hN0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    refine ⟨hP.2.2.2, by linarith [hP.2.2.1],
      (midLen_le_log n).trans (Nat.log_mono_right (by omega)), ?_, ?_⟩
    · intro q hq
      have hqP : q ≤ stableWidthParameter n := (mem_Icc.mp (mem_filter.mp hq).1).2
      have hqR : (q : ℝ) ≤ (n : ℝ) ^ (414 / 1000 : ℝ) :=
        (by exact_mod_cast hqP : (q : ℝ) ≤ stableWidthParameter n).trans hP.2.2.2
      have hodd : poleOddPart q ≤ q := by
        unfold poleOddPart
        exact Nat.div_le_self _ _
      have hlogq : (Nat.log 2 (poleOddPart q) : ℝ) ≤ (414 / 1000 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
        by_cases h0 : poleOddPart q = 0
        · simp [h0]; positivity
        · have h1 := (natLog_real_bounds (N := poleOddPart q) (by omega)).2
          have h2 : Real.log (poleOddPart q : ℝ) ≤ Real.log ((n : ℝ) ^ (414 / 1000 : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < poleOddPart q by omega))
              ((by exact_mod_cast hodd : (poleOddPart q : ℝ) ≤ q).trans hqR)
          rw [Real.log_rpow hN0] at h2
          exact h1.trans (by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h2 hL2.le)
      have h810 : ((8 * (Nat.log 2 (poleOddPart q) / 10) : ℕ) : ℝ) ≤ (midLen n : ℝ) := by
        have hdiv : ((Nat.log 2 (poleOddPart q) / 10 : ℕ) : ℝ) ≤ (Nat.log 2 (poleOddPart q) : ℝ) / 10 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self _ 10
        push_cast
        have hpos : 0 ≤ Real.log (n : ℝ) / Real.log 2 := by
          exact div_nonneg (Real.log_natCast_nonneg n) hL2.le
        nlinarith
      exact_mod_cast h810
    · let B := endpoint n 30
      let W := LinnikFirstInput.clippedWeight B
      have hParse := Conjectures.Goldbach.ContinuousParseval n W
      change (∫ t in (0 : ℝ)..1, ‖clippedCircleWave n t‖ ^ 2) = ∑ k ∈ range (n + 1), (W k) ^ 2 at hParse
      rw [hParse]
      have hl0 := Real.log_natCast_nonneg n
      calc
        ∑ k ∈ range (n + 1), (W k) ^ 2 ≤ ∑ _k ∈ range (n + 1), (Real.log (n : ℝ)) ^ 2 := by
          apply sum_le_sum
          intro k hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          unfold W LinnikFirstInput.clippedWeight
          split_ifs with hp
          · exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
              (Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hkn)) 2
          · simpa using sq_nonneg (Real.log (n : ℝ))
        _ = ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
          simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
          have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
          nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hlogn), mul_nonneg hN0.le hl0]
  have hSel : ∀ᶠ n : ℕ in atTop,
      MeasurableSet (stableMajorSet n) ∧ MeasurableSet (E n) ∧ Continuous (D n) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ stableMajorSet n ↔ t ∈ stableArcUnion n (stableWidthParameter n)) ∧
      (∀ t, |D n t| ≤ (2 : ℝ)) ∧ (∀ t ∉ E n, D n t ≤ 0) ∧
      (∀ t ∈ E n, (midLen n : ℝ) / 3 < ‖GoldbachLiLiuGrid.dyadic (midLen n) t‖) := by
    filter_upwards [eventually_ge_atTop (4 : ℕ), stableWidthParameters_eventually,
      midLen_tendsto.eventually_ge_atTop (1 : ℕ)] with n hn hP hL
    have hEmeas : MeasurableSet (E n) := by
      change MeasurableSet (D n ⁻¹' Set.Ioi (0 : ℝ))
      exact measurableSet_Ioi.preimage (hDcont n).measurable
    refine ⟨stableMajorSet_measurable n, hEmeas,
      hDcont n, fun t ht => stableMajorSet_eq_arcSet hn hP.2.1 hP.2.2.2 hP.2.2.1 ht,
      fun t => tripleRes_abs_le _ (norm_dyadic_div_le hL t),
      fun t ht => le_of_not_gt ht, ?_⟩
    intro t ht
    have hgt := tripleRes_pos_imp_gt_third ht
    rw [norm_div, Complex.norm_natCast] at hgt
    have hLR : (0 : ℝ) < midLen n := by exact_mod_cast hL
    have hmul := (lt_div_iff₀ hLR).mp hgt
    have hEq : GoldbachLiLiuGrid.dyadic (midLen n) t = GoldbachLiLiuFourier.dyadic (midLen n) t := rfl
    rw [hEq]
    linarith
  obtain ⟨A, hA, hMass⟩ := tripleFreqMass_sum_bounded
  have hArith : ∀ᶠ n : ℕ in atTop,
      (∀ t, crossFourier (tripleFreqSet (midLen n)) tripleFreqIdxVal tripleFreqIdxWeight t =
        (D n t : ℂ)) ∧
      (∀ z ∈ tripleFreqSet (midLen n), 0 ≤ tripleFreqIdxMass z) ∧
      ((∑ z ∈ tripleFreqSet (midLen n), ‖tripleFreqIdxWeight z‖ * tripleFreqIdxMass z) ≤
        A * (poleLog n : ℝ) ^ 0) ∧
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → 1 < r →
        ∀ z ∈ tripleFreqSet (midLen n),
          (∑ q ∈ stableArcDenominators (stableWidthParameter n),
            ‖primitivePrincipalAverage χ (tripleFreqIdxVal z) q‖) ≤
            tripleFreqIdxMass z / Real.sqrt (r : ℝ)) := by
    filter_upwards [midLen_tendsto.eventually hMass] with n hM
    refine ⟨?_, fun z _ => tripleFreqMass_nonneg z.2, ?_,
      fun r _ χ hχ hr z _ => tripleFreqMass_controls_gauss χ hχ hr _ z.2⟩
    · intro t
      unfold crossFourier tripleFreqSet
      rw [Finset.sum_map]
      exact crossFourier_tripleRes_eq (midLen n) t
    · unfold tripleFreqSet
      rw [Finset.sum_map]
      have hsum_eq : (∑ x : TripleFreq (midLen n),
          ‖tripleFreqIdxWeight (tripleFreqEmb (midLen n) x)‖ *
            tripleFreqIdxMass (tripleFreqEmb (midLen n) x)) =
          ∑ z : TripleFreq (midLen n), ‖tripleFreqWeight z‖ * tripleFreqMass z :=
        sum_congr rfl (fun _ _ => rfl)
      rw [hsum_eq, pow_zero, mul_one]
      exact hM
  have hMain := stable_actual_model_eventually_le stableWidthParameter midLen stableMajorSet E
    clippedCircleWave D (fun n => tripleFreqSet (midLen n))
    (fun _ => tripleFreqIdxVal) (fun _ => tripleFreqIdxWeight) (fun _ => tripleFreqIdxMass)
    0 A 2 hA.le (by norm_num) (fun n => wave_continuous n _) hRemoval hParams hSel hArith hε
  filter_upwards [hMain] with n hn
  rw [Set.inter_comm] at hn
  unfold stableWeightedPrincipal at hn
  rw [intervalIntegral.integral_of_le zero_le_one] at hn
  have hEq (t : ℝ) : arcSum (stableArcRows (stableWidthParameter n))
      (stableRowMask n (stableWidthParameter n)) (fun i u => ‖stablePoleRow n i u‖ ^ 2 * D n u) t =
      arcEnergyDensity (stableArcDenominators (stableWidthParameter n))
        (stableArcRadius n (stableWidthParameter n)) (stablePole n) t * D n t := by
    unfold arcSum arcEnergyDensity
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    change (stableRowMask n (stableWidthParameter n) i).indicator
      (fun u => ‖stablePoleRow n i u‖ ^ 2 * D n u) t =
      (stableRowMask n (stableWidthParameter n) i).indicator
        (fun u => ‖stablePoleRow n i u‖ ^ 2) t * D n t
    by_cases hi : t ∈ stableRowMask n (stableWidthParameter n) i
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, zero_mul]
  simp_rw [hEq] at hn
  exact hn

theorem maxDenominator_bounds_local (q : ℕ) :
    q ≤ GoldbachLiLiuThirdArc.maxDenominator q ∧
      GoldbachLiLiuThirdArc.maxDenominator q ≤ 3 * q := by
  unfold GoldbachLiLiuThirdArc.maxDenominator
  split_ifs <;> omega

private theorem crossPhase_norm_local (t : ℝ) : ‖crossPhase t‖ = 1 := by
  unfold crossPhase
  rw [Complex.norm_exp]
  simp

private theorem openNumerators_card_local (q : ℕ) : (openNumerators q).card = q.totient := by
  unfold openNumerators
  simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm

theorem ramanujanCoefficient_norm_le_one_local {q : ℕ} (hSq : Squarefree q) (h : ℤ) :
    ‖ramanujanCoefficient q h‖ ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hSq.ne_zero)
  have hR : ‖reducedTwist q h‖ ≤ (q.totient : ℝ) := by
    unfold reducedTwist
    refine (norm_sum_le _ _).trans ?_
    simp only [crossPhase_norm_local, Finset.sum_const, nsmul_eq_mul, mul_one,
      openNumerators_card_local, le_refl]
  unfold ramanujanCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    principalBase_norm_sq hSq]
  have hp : 0 < (q.totient : ℝ) := zero_lt_one.trans_le hφ
  calc
    _ ≤ (1 / (q.totient : ℝ) ^ 2) * (q.totient : ℝ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_one (sq_pos_of_pos hp)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hφ) hp.le])

theorem midLen_twistedPole_eventually_close {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop, ∀ B ≤ N, ∀ h : ℤ,
      |(h : ℝ)| ≤ 4 * ((2 ^ midLen N : ℕ) : ℝ) →
      ‖twistedPole (windowWeightedSum B N (fun _ => 1)) h
          (stableArcRadius N (stableWidthParameter N) q) / (N : ℂ) -
          ((((N : ℝ) - B) / (N : ℝ) : ℝ) : ℂ)‖ ≤ ε := by
  let U : ℝ := 6 / ε
  let d := GoldbachLiLiuThirdArc.maxDenominator q
  have hU : 0 < U := by unfold U; positivity
  have hd : 0 < d := hq.trans_le (maxDenominator_bounds_local q).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hP : Tendsto (fun N : ℕ => (N : ℝ) ^ (4135 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4135 / 10000)).comp tendsto_natCast_atTop_atTop
  have hRateLim : Tendsto (fun N : ℕ => (8 * Real.pi * U) * (((2 ^ midLen N : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 0) := by
    have h1 := midLen_pow_div_tendsto.const_mul (8 * Real.pi * U)
    simp only [mul_zero] at h1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  filter_upwards [eventually_ge_atTop (4 : ℕ), stableWidthParameters_eventually,
    hP.eventually_ge_atTop (U * (d : ℝ) + 1),
    hRateLim.eventually (gt_mem_nhds (half_pos hε))] with N hN hSW hPbig hRate B hBN h hh
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hRad := stableArcRadius_bounds hN hq hSW.2.2.2
  have hUR : U / (N : ℝ) ≤ stableArcRadius N (stableWidthParameter N) q := by
    unfold stableArcRadius stableWidthParameter
    have hfl : U * (d : ℝ) ≤ (⌊(N : ℝ) ^ (4135 / 10000 : ℝ)⌋₊ : ℝ) := by
      have h1 := Nat.sub_one_lt_floor ((N : ℝ) ^ (4135 / 10000 : ℝ))
      linarith
    rw [div_le_div_iff₀ hNR (mul_pos hd' hNR)]
    have : U * ((d : ℝ) * (N : ℝ)) = (U * (d : ℝ)) * (N : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hfl hNR.le
  have hRateH : (2 * Real.pi * |(h : ℝ)|) * U / (N : ℝ) ≤ ε / 2 := by
    calc
      (2 * Real.pi * |(h : ℝ)|) * U / (N : ℝ)
          ≤ (2 * Real.pi * (4 * ((2 ^ midLen N : ℕ) : ℝ))) * U / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hNR.le
            apply mul_le_mul_of_nonneg_right _ hU.le
            exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (8 * Real.pi * U) * (((2 ^ midLen N : ℕ) : ℝ) / (N : ℝ)) := by ring
      _ ≤ ε / 2 := hRate.le
  have hTail : 3 / (2 * U) ≤ ε / 2 := by
    unfold U
    have : 3 / (2 * (6 / ε)) = ε / 4 := by field_simp; ring
    linarith
  exact twistedPole_relative_close hε hU hN0 hBN hUR hRad.2.2 hRateH hTail

theorem midLen_principal_head_eventually (i j : ℕ) (hi : i + 1 ≤ 4) (hj : j ≤ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ (Q : Finset ℕ), (∀ q ∈ Q, Squarefree q) → (∀ q ≤ H, Squarefree q → q ∈ Q) →
      ∀ᶠ N : ℕ in atTop,
        |offDiagonalMoment (midLen N) (i + 1) j (fun h => stablePrincipalCorrelation N h / (N : ℝ)) -
          retainedFraction N * offDiagonalMoment (midLen N) (i + 1) j
            (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re)| ≤ ε := by
  obtain ⟨H, hTail⟩ := averaged_ramanujan_tail_eventually i j hi hj (half_pos hε)
  refine ⟨H, ?_⟩
  intro Q hQ hCover
  let η : ℝ := ε / (2 * ((Q.card : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  have hFixed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ Q, ∀ h : ℤ,
        |(h : ℝ)| ≤ 4 * ((2 ^ midLen N : ℕ) : ℝ) →
        ‖stableNormalizedTwist N q h - (retainedFraction N : ℂ)‖ ≤ η := by
    have hQ' (q : ℕ) (hq : q ∈ Q) := midLen_twistedPole_eventually_close hη
      (Nat.pos_of_ne_zero (hQ q hq).ne_zero)
    filter_upwards [(Filter.eventually_all_finset Q).mpr hQ', endpoint_thirty_eventually]
      with N hw hB q hq h hh
    have hBN : endpoint N 30 ≤ N := by
      have h1 := hB.2.trans (div_le_self (Nat.cast_nonneg N) (by norm_num))
      exact_mod_cast h1
    exact hw q hq (endpoint N 30) hBN h hh
  have hHead : ∀ᶠ N : ℕ in atTop,
      Q ⊆ (stableArcDenominators (stableWidthParameter N)).filter Squarefree := by
    have hPow : Tendsto (fun N : ℕ => (N : ℝ) ^ (4132 / 10000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4132 / 10000)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hPow.eventually_ge_atTop ((Q.sup (id : ℕ → ℕ) : ℕ) : ℝ),
      stable_diagonal_truncation_eventually] with N hS hT
    intro q hq
    have hq0 : 0 < q := Nat.pos_of_ne_zero (hQ q hq).ne_zero
    have hqR : (q : ℝ) ≤ ((Q.sup (id : ℕ → ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := id) hq
    have hqF := Nat.le_floor (hqR.trans hS)
    have ht : GoldbachLiLiuThirdArc.maxDenominator q ≤ stableWidthParameter N := by
      have h1 := (maxDenominator_bounds_local q).2
      have h2 : 3 * q ≤ 3 * ⌊(N : ℝ) ^ (4132 / 10000 : ℝ)⌋₊ := Nat.mul_le_mul_left _ hqF
      exact h1.trans (h2.trans ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 300000)).trans hT))
    have hqP := (maxDenominator_bounds_local q).1.trans ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq0, hqP⟩, ht⟩, hQ q hq⟩
  filter_upwards [midLen_tendsto.eventually hTail, hFixed, hHead,
    stableWidthParameters_eventually, eventually_ge_atTop (4 : ℕ),
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with N hTail hFixed hHead hP hN hL
  let L := midLen N
  let P := stableWidthParameter N
  let A := (stableArcDenominators P).filter Squarefree
  let R := A \ Q
  have hR : R ⊆ (Ioc H P).filter Squarefree := by
    intro q hq
    obtain ⟨ha, hNot⟩ := mem_sdiff.mp hq
    obtain ⟨hqa, hSq⟩ := mem_filter.mp ha
    have hHigh : H < q := lt_of_not_ge (fun h => hNot (hCover q h hSq))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hHigh, (mem_Icc.mp (mem_filter.mp hqa).1).2⟩, hSq⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNorm (q : ℕ) (hq : q ∈ R) (a : TuplePair L (i + 1) j) (_ : gap a ≠ 0) :
      ‖stableNormalizedTwist N q (-gap a)‖ ≤ 1 := by
    have hq0 := Nat.pos_of_ne_zero (mem_filter.mp (hR hq)).2.ne_zero
    have hQR := stableArcRadius_bounds hN hq0 hP.2.2.2
    unfold stableNormalizedTwist
    rw [norm_div, Complex.norm_natCast, div_le_one hN']
    exact twistedPole_norm_le _ _ _ hQR.1 hQR.2.2
  have hMinor := hTail P R hR (stableNormalizedTwist N) hNorm
  have hMain :
      |offDiagonalMoment L (i + 1) j (fun h => (∑ q ∈ Q,
        ramanujanCoefficient q h * stableNormalizedTwist N q h).re) -
        retainedFraction N * offDiagonalMoment L (i + 1) j (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re)| ≤ ε / 2 := by
    have hmul : retainedFraction N * offDiagonalMoment L (i + 1) j
        (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re) =
        offDiagonalMoment L (i + 1) j (fun h => retainedFraction N * (∑ q ∈ Q, ramanujanCoefficient q h).re) := by
      unfold offDiagonalMoment
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hmul]
    apply offDiagonalMoment_uniform_bound (by omega) (half_pos hε).le
    intro a _
    have habs : |((-gap a : ℤ) : ℝ)| ≤ 4 * ((2 ^ L : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg]
      have he : |((gap a : ℤ) : ℝ)| = ((gap a).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [he]
      exact_mod_cast gap_le hi hj a
    have Hre (h : ℤ) :
        (∑ q ∈ Q, ramanujanCoefficient q h * stableNormalizedTwist N q h).re -
          retainedFraction N * (∑ q ∈ Q, ramanujanCoefficient q h).re =
          (∑ q ∈ Q, ramanujanCoefficient q h * (stableNormalizedTwist N q h - (retainedFraction N : ℂ))).re := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm (retainedFraction N)]
    rw [Hre]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ _q ∈ Q, η := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact (mul_le_mul (ramanujanCoefficient_norm_le_one_local (hQ q hq) _) (hFixed q hq _ habs)
          (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ ≤ ε / 2 := by
        rw [sum_const, nsmul_eq_mul]
        unfold η
        apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * ((Q.card : ℝ) + 1) by positivity)).mp
        field_simp
        nlinarith [hε]
  have hAll (h : ℤ) :
      stablePrincipalCorrelation N h / (N : ℝ) =
        (∑ q ∈ Q, ramanujanCoefficient q h * stableNormalizedTwist N q h).re +
        (∑ q ∈ R, ramanujanCoefficient q h * stableNormalizedTwist N q h).re := by
    rw [stable_normalized_correlation_eq hN hP.2.2.2]
    rw [← sum_sdiff hHead, Complex.add_re, add_comm]
  have hDecomp :
      offDiagonalMoment L (i + 1) j (fun h => stablePrincipalCorrelation N h / (N : ℝ)) =
        offDiagonalMoment L (i + 1) j (fun h =>
          (∑ q ∈ Q, ramanujanCoefficient q h * stableNormalizedTwist N q h).re) +
        offDiagonalMoment L (i + 1) j (fun h =>
          (∑ q ∈ R, ramanujanCoefficient q h * stableNormalizedTwist N q h).re) := by
    unfold offDiagonalMoment
    simp_rw [hAll, Finset.sum_add_distrib, add_div]
  rw [hDecomp, add_sub_right_comm]
  have hTotal := add_le_add hMain hMinor
  exact (abs_add_le _ _).trans (hTotal.trans_eq (by ring))

noncomputable def modulusSixthGram (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q, (1 / (q.totient : ℝ) ^ 2) * ‖oddOrbitLimit q a‖ ^ 6

noncomputable def oddTripleResGram (H : ℕ) : ℝ :=
  ∑ k : Fin 3, tripleWeights k * oddGramMoment H (triplePowers k).1 (triplePowers k).2

theorem oddTripleResGram_eq (H : ℕ) :
    oddTripleResGram H =
      (∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q) -
        aW * (∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q) -
        bW * oddGramMoment H 2 0 := by
  unfold oddTripleResGram
  rw [Fin.sum_univ_three]
  simp only [tripleWeights, triplePowers]
  have h33 : oddGramMoment H 3 3 = ∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q := by
    unfold oddGramMoment modulusSixthGram
    apply sum_congr rfl; intro q _
    apply sum_congr rfl; intro a _
    have hm : moment 3 3 (oddOrbitLimit q a) = ‖oddOrbitLimit q a‖ ^ 6 := by
      unfold moment
      have : oddOrbitLimit q a ^ 3 * conj (oddOrbitLimit q a) ^ 3 =
          (oddOrbitLimit q a * conj (oddOrbitLimit q a)) ^ 3 := by ring
      rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
      ring
    rw [hm]
  rw [h33, oddGramMoment_one_one]
  ring

theorem integrate_tripleRes_moments {F : ℝ → ℝ} {A : Set ℝ} (hF : IntegrableOn F A)
    (L : ℕ) (hUnit : ∀ t, ‖dyadic L t / (L : ℂ)‖ ≤ 1) :
    (∫ t in A, F t * tripleRes (dyadic L t / (L : ℂ))) =
      ∑ k : Fin 3, tripleWeights k *
        ((((GoldbachLiLiuZeroGap.zeroPairs L (triplePowers k).1 (triplePowers k).2).card : ℝ) /
          (L : ℝ) ^ ((triplePowers k).1 + (triplePowers k).2)) * realCorrelation F A 0 +
          offDiagonalMoment L (triplePowers k).1 (triplePowers k).2 (realCorrelation F A)) := by
  let g (k : Fin 3) (t : ℝ) :=
    F t * moment (triplePowers k).1 (triplePowers k).2 (dyadic L t / (L : ℂ))
  have hC (k : Fin 3) : Continuous (fun t : ℝ =>
      moment (triplePowers k).1 (triplePowers k).2 (dyadic L t / (L : ℂ))) := by
    have hZ : Continuous (fun t => dyadic L t / (L : ℂ)) := (dyadic_continuous L).div_const _
    unfold moment
    fun_prop
  have hG (k : Fin 3) : IntegrableOn (g k) A := by
    refine hF.mul_bdd (hC k).aestronglyMeasurable (c := 1) ?_
    exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs]
      exact abs_moment_le_one _ _ (hUnit t))
  simp_rw [tripleRes_eq_moments, Finset.mul_sum, show ∀ t k,
    F t * (tripleWeights k * moment (triplePowers k).1 (triplePowers k).2 (dyadic L t / (L : ℂ))) =
      tripleWeights k * g k t by intro t k; unfold g; ring]
  rw [integral_finsetSum _ (fun k _ => (hG k).const_mul _)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul]
  unfold g
  rw [integrate_normalized_moment hF]
  unfold offDiagonalMoment
  rw [add_div]
  ring

theorem midLen_high_diagonal_small_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → 2 ≤ max i j →
      (((GoldbachLiLiuZeroGap.zeroPairs (midLen N) i j).card : ℝ) /
        (midLen N : ℝ) ^ (i + j)) *
        (stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ))) ≤ ε := by
  have hInf : Tendsto (fun N : ℕ => (midLen N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp midLen_tendsto
  have hLog2 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ 2 * (midLen N : ℝ) := by
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hc : Real.log (2 : ℝ) ≤ 2 * (9999 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
    filter_upwards [midLen_log_lower_eventually] with N hM
    have h1 : (9999 / 10000 : ℝ) * Real.log (N : ℝ) ≤ (midLen N : ℝ) * Real.log 2 := by
      rw [← div_le_iff₀ hl2, mul_div_assoc]
      exact hM
    nlinarith [Nat.cast_nonneg (α := ℝ) (midLen N)]
  filter_upwards [stable_diagonal_upper_eventually, hLog2,
    hInf.eventually_ge_atTop (1152 / ε), eventually_ge_atTop (1 : ℕ),
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with N hD hLog hHuge hN hL i j hi hj hm
  have hN0 : (0 : ℝ) < 2 * (N : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hN)
  have hL0 : (0 : ℝ) < midLen N := by exact_mod_cast hL
  have hD0 := stable_diagonal_nonneg N
  have hDl : stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ)) ≤ Real.log N :=
    (div_le_iff₀ hN0).mpr (by simpa only [mul_comm (Real.log (N : ℝ))] using hD)
  have h := GoldbachLiLiuFourier.normalized_diagonal_higher (show 0 < midLen N from hL) hi hj hm
  calc
    _ ≤ (576 / (midLen N : ℝ) ^ 2) *
        (stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_right h (div_nonneg hD0 hN0.le)
    _ ≤ (576 / (midLen N : ℝ) ^ 2) * (2 * (midLen N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hDl.trans hLog) (by positivity)
    _ = 1152 / (midLen N : ℝ) := by field_simp [hL0.ne']; ring
    _ ≤ _ := (div_le_iff₀ hL0).mpr (by
      have h1 := (div_le_iff₀ hε).mp hHuge
      simpa only [mul_comm] using h1)

theorem stable_tripleRes_principal_bound {ε : ℝ} (hε : 0 < ε) (H₀ : ℕ) :
    ∃ H ≥ H₀, ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1,
        arcEnergyDensity (stableArcDenominators (stableWidthParameter N))
          (stableArcRadius N (stableWidthParameter N)) (stablePole N) t *
          tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) / (2 * (N : ℝ)) ≤
        -aW * (stablePrincipalDiagonal N (stableWidthParameter N) /
          (2 * (N : ℝ) * (midLen N : ℝ))) + retainedFraction N * oddTripleResGram H + ε := by
  let η := ε / 16
  have hη : 0 < η := by unfold η; positivity
  have hRanges (k : Fin 3) : 0 < (triplePowers k).1 ∧ (triplePowers k).1 ≤ 4 ∧
      (triplePowers k).2 ≤ 4 ∧ (k ≠ 1 → 2 ≤ max (triplePowers k).1 (triplePowers k).2) := by
    fin_cases k <;> decide
  have hHeadFor (k : Fin 3) :
      ∃ H : ℕ, ∀ (Q : Finset ℕ), (∀ q ∈ Q, Squarefree q) → (∀ q ≤ H, Squarefree q → q ∈ Q) →
        ∀ᶠ N : ℕ in atTop,
          |offDiagonalMoment (midLen N) (triplePowers k).1 (triplePowers k).2
              (fun h => stablePrincipalCorrelation N h / (N : ℝ)) -
          retainedFraction N * offDiagonalMoment (midLen N) (triplePowers k).1 (triplePowers k).2
            (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re)| ≤ η := by
    obtain ⟨hi0, hi, hj, _⟩ := hRanges k
    let i := (triplePowers k).1 - 1
    have hi' : i + 1 = (triplePowers k).1 := by omega
    simpa only [hi'] using midLen_principal_head_eventually i (triplePowers k).2
      (hi' ▸ hi) hj hη
  choose threshold ht using hHeadFor
  let H := max H₀ ((univ : Finset (Fin 3)).sup threshold)
  let Q := pairedDenominators H
  have hT (k : Fin 3) : threshold k ≤ H :=
    (Finset.le_sup (f := threshold) (mem_univ k)).trans (le_max_right _ _)
  refine ⟨H, le_max_left _ _, ?_⟩
  have hMoment (k : Fin 3) :
      ∀ᶠ N : ℕ in atTop,
        |offDiagonalMoment (midLen N) (triplePowers k).1 (triplePowers k).2
          (fun h => stablePrincipalCorrelation N h / (N : ℝ)) / 2 -
          retainedFraction N * oddGramMoment H (triplePowers k).1 (triplePowers k).2| ≤ η := by
    obtain ⟨hi0, hi, hj, _⟩ := hRanges k
    have hA := ht k Q (fun q hq => pairedDenominators_squarefree hq)
      (fun q hq hs => pairedDenominators_cover (hq.trans (hT k)) hs)
    have hB := (pairedGramMoment_tendsto H hi hj hi0).comp midLen_tendsto
    have hB' := (tendsto_iff_norm_sub_tendsto_zero.mp hB).eventually (gt_mem_nhds hη)
    filter_upwards [hA, hB', endpoint_thirty_eventually, eventually_ge_atTop (1 : ℕ)]
      with N hA hB hEnd hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hr : 0 ≤ retainedFraction N ∧ retainedFraction N ≤ 1 := by
      unfold retainedFraction
      have h1 := hEnd.2.trans (div_le_self hN0.le (by norm_num))
      exact ⟨div_nonneg (sub_nonneg.mpr h1) hN0.le,
        (div_le_one hN0).mpr (sub_le_self _ (Nat.cast_nonneg _))⟩
    let X := offDiagonalMoment (midLen N) (triplePowers k).1 (triplePowers k).2
      (fun h => stablePrincipalCorrelation N h / (N : ℝ))
    let Y := offDiagonalMoment (midLen N) (triplePowers k).1 (triplePowers k).2
      (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re)
    let Z := oddGramMoment H (triplePowers k).1 (triplePowers k).2
    let r := retainedFraction N
    have hB1 : |Y - 2 * Z| ≤ η := by simpa only [Function.comp_apply, Real.norm_eq_abs] using hB.le
    change |X / 2 - r * Z| ≤ η
    rw [show X / 2 - r * Z = ((X - r * Y) + r * (Y - 2 * Z)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hx : |r * (Y - 2 * Z)| ≤ η := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans hB1
    exact (abs_add_le _ _).trans (by linarith [hA, hx])
  have hMom := (Filter.eventually_all_finset (univ : Finset (Fin 3))).mpr (fun k _ => hMoment k)
  filter_upwards [hMom, midLen_high_diagonal_small_eventually hη,
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ)), eventually_ge_atTop (1 : ℕ)]
    with N hM hD hL hN
  let L := midLen N
  let Qarc := stableArcDenominators (stableWidthParameter N)
  let Rarc := stableArcRadius N (stableWidthParameter N)
  let F := arcEnergyDensity Qarc Rarc (stablePole N)
  have hF : IntegrableOn F (Set.Ioc (0 : ℝ) 1) :=
    arcEnergyDensity_integrable Qarc Rarc (stablePole N) (centeredPole_continuous _ _)
  have hMomEq :
      (∫ t in Set.Ioc (0 : ℝ) 1, F t * tripleRes (dyadic L t / (L : ℂ))) / (2 * (N : ℝ)) =
        ∑ k : Fin 3, tripleWeights k *
          ((((GoldbachLiLiuZeroGap.zeroPairs L (triplePowers k).1 (triplePowers k).2).card : ℝ) /
            (L : ℝ) ^ ((triplePowers k).1 + (triplePowers k).2)) *
            (stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ))) +
            offDiagonalMoment L (triplePowers k).1 (triplePowers k).2
              (fun h => stablePrincipalCorrelation N h / (N : ℝ)) / 2) := by
    rw [integrate_tripleRes_moments hF L (norm_dyadic_div_le hL), Finset.sum_div]
    refine sum_congr rfl (fun k _ => ?_)
    have hR0 : realCorrelation F (Set.Ioc (0 : ℝ) 1) 0 =
        stablePrincipalDiagonal N (stableWidthParameter N) :=
      realCorrelation_arcEnergyDensity_zero Qarc Rarc (stablePole N)
    have hC (h : ℤ) : realCorrelation F (Set.Ioc (0 : ℝ) 1) h = stablePrincipalCorrelation N h :=
      realCorrelation_arcEnergyDensity Qarc Rarc (stablePole N) h
    rw [hR0, show realCorrelation F (Set.Ioc (0 : ℝ) 1) = stablePrincipalCorrelation N from funext hC]
    have hEq :
        offDiagonalMoment L (triplePowers k).1 (triplePowers k).2
            (fun h => stablePrincipalCorrelation N h / (N : ℝ)) =
          offDiagonalMoment L (triplePowers k).1 (triplePowers k).2
            (stablePrincipalCorrelation N) / (N : ℝ) := by
      unfold offDiagonalMoment
      simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
      ring
    rw [hEq]; ring
  rw [hMomEq]
  let J := stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ))
  let Z (k : Fin 3) := oddGramMoment H (triplePowers k).1 (triplePowers k).2
  let X (k : Fin 3) := offDiagonalMoment L (triplePowers k).1 (triplePowers k).2
        (fun h => stablePrincipalCorrelation N h / (N : ℝ)) / 2
  let A (k : Fin 3) := (((GoldbachLiLiuZeroGap.zeroPairs L (triplePowers k).1 (triplePowers k).2).card : ℝ) /
          (L : ℝ) ^ ((triplePowers k).1 + (triplePowers k).2)) * J
  let r := retainedFraction N
  have hA1 : A 1 = stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ) * (L : ℝ)) := by
    have h := GoldbachLiLiuFourier.normalized_diagonal_one L (show 0 < L from hL)
    change (((GoldbachLiLiuZeroGap.zeroPairs L 1 1).card : ℝ) / (L : ℝ) ^ (1 + 1)) * J = _
    rw [h]; unfold J; ring
  have hA (k : Fin 3) : |A k - (if k = 1 then A 1 else 0)| ≤ η := by
    by_cases h : k = 1
    · simp [h, hη.le]
    have ak : 0 ≤ A k := mul_nonneg (by positivity)
      (div_nonneg (stable_diagonal_nonneg N) (by positivity))
    simp only [if_neg h, sub_zero, abs_of_nonneg ak]
    obtain ⟨_, h1, h2, h3⟩ := hRanges k
    exact hD _ _ h1 h2 (h3 h)
  have hX (k : Fin 3) : |X k - r * Z k| ≤ η := hM k (mem_univ _)
  have hbnd (k : Fin 3) :
      tripleWeights k * (A k + X k) ≤ tripleWeights k * (if k = 1 then A 1 else 0) +
        r * (tripleWeights k * Z k) + |tripleWeights k| * (2 * η) := by
    let Y := (if k = 1 then A 1 else 0) + r * Z k
    have hh : |A k + X k - Y| ≤ 2 * η := by
      rw [show A k + X k - Y = (A k - (if k = 1 then A 1 else 0)) + (X k - r * Z k) by unfold Y; ring]
      exact (abs_add_le _ _).trans (by linarith [hA k, hX k])
    have hx : tripleWeights k * (A k + X k - Y) ≤ |tripleWeights k| * (2 * η) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _)))
    unfold Y at hx
    nlinarith [hx]
  have hb := sum_le_sum (s := (univ : Finset (Fin 3))) (fun k _ => hbnd k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hb
  have hdiag : (∑ k : Fin 3, tripleWeights k * (if k = 1 then A 1 else 0)) = -aW * A 1 := by
    simp [mul_ite, Finset.sum_ite_eq', tripleWeights]
  rw [hdiag, hA1] at hb
  have hw : ∑ k : Fin 3, |tripleWeights k| ≤ 4 := by
    rw [Fin.sum_univ_three]
    norm_num [tripleWeights, aW, bW]
  have hErr : (∑ k : Fin 3, |tripleWeights k|) * (2 * η) ≤ ε := by
    have := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2 * η)
    unfold η at this ⊢; linarith
  change (∑ k : Fin 3, tripleWeights k * (A k + X k)) ≤ _
  apply hb.trans
  change -aW * (stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ) * (L : ℝ))) +
    r * oddTripleResGram H + (∑ k : Fin 3, |tripleWeights k|) * (2 * η) ≤ _
  linarith [hErr]

theorem oddGram_two_zero_head_close {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, |oddGramMoment H 2 0 - K20| ≤ ε := by
  obtain ⟨H₀, hTail⟩ := averaged_euler_head_eventually 1 0 (by decide) (by decide) hε
  refine ⟨H₀, ?_⟩
  intro H hH
  let Q := pairedDenominators H
  have hL := pairedGramMoment_tendsto H (i := 2) (j := 0) (by decide) (by decide) (by decide)
  have hL2 : Tendsto (fun L : ℕ => 2 * (Binary13.Products.dO * averageOn L 2 0 (Iic (4 * 2 ^ L))))
      atTop (𝓝 (2 * K20)) := by
    have h1 := (weighted_coincidence_tendsto 1 0 (by decide) (by decide)).const_mul Binary13.Products.dO
    exact h1.const_mul 2
  have hLim := (hL.sub hL2).abs
  have hEv : ∀ᶠ L : ℕ in atTop,
      |offDiagonalMoment L 2 0 (fun h => (∑ q ∈ Q, ramanujanCoefficient q h).re) -
        2 * (Binary13.Products.dO * averageOn L 2 0 (Iic (4 * 2 ^ L)))| ≤ ε := by
    filter_upwards [hTail] with L ht
    have h := ht Q (fun q hq => pairedDenominators_squarefree hq)
      (fun q hq hs => pairedDenominators_cover (hq.trans hH) hs)
    simpa only [mul_assoc] using h
  have h := le_of_tendsto_of_tendsto hLim tendsto_const_nhds hEv
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

theorem sixth_le_binary_add_cubic (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖ ^ 6 ≤ (3 / 20 : ℝ) * ‖z‖ ^ 2 + ‖cubic z‖ ^ 2 := by
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  by_cases hsmall : r ≤ 3 / 5
  · have h4 : r ^ 4 ≤ 3 / 20 := by
      have h1 : r ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hr0 hsmall 4
      linarith [show ((3 / 5 : ℝ) ^ 4) ≤ 3 / 20 by norm_num]
    have h6 : r ^ 6 ≤ (3 / 20 : ℝ) * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
      nlinarith
    nlinarith [sq_nonneg ‖cubic z‖]
  · push_neg at hsmall
    have hlb : (15621 / 10000 : ℝ) * r ^ 3 - (3878 / 10000 : ℝ) * r ^ 2 -
        (1743 / 10000 : ℝ) * r ≤ ‖cubic z‖ := by
      have htri : ‖(15621 / 10000 : ℂ) * z ^ 3‖ -
          ‖(3878 / 10000 : ℂ) * z ^ 2 + (1355 / 10000 : ℂ) * z + (388 / 10000 : ℂ) * conj z‖ ≤
          ‖cubic z‖ := by
        have hdecomp : cubic z = (15621 / 10000 : ℂ) * z ^ 3 -
            ((3878 / 10000 : ℂ) * z ^ 2 + (1355 / 10000 : ℂ) * z + (388 / 10000 : ℂ) * conj z) := by
          unfold cubic; ring
        rw [hdecomp]
        exact norm_sub_norm_le _ _
      have h1 : ‖(15621 / 10000 : ℂ) * z ^ 3‖ = (15621 / 10000 : ℝ) * r ^ 3 := by
        rw [norm_mul, norm_pow]; norm_num [r]
      have h2 : ‖(3878 / 10000 : ℂ) * z ^ 2 + (1355 / 10000 : ℂ) * z +
          (388 / 10000 : ℂ) * conj z‖ ≤
          (3878 / 10000 : ℝ) * r ^ 2 + (1743 / 10000 : ℝ) * r := by
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        have ha : ‖(3878 / 10000 : ℂ) * z ^ 2‖ = (3878 / 10000 : ℝ) * r ^ 2 := by
          rw [norm_mul, norm_pow]; norm_num [r]
        have hb : ‖(1355 / 10000 : ℂ) * z‖ = (1355 / 10000 : ℝ) * r := by
          rw [norm_mul]; norm_num [r]
        have hc : ‖(388 / 10000 : ℂ) * conj z‖ = (388 / 10000 : ℝ) * r := by
          rw [norm_mul, Complex.norm_conj]; norm_num [r]
        rw [ha, hb, hc]; ring_nf; exact le_rfl
      linarith
    have hlb_nn : 0 ≤ (15621 / 10000 : ℝ) * r ^ 3 - (3878 / 10000 : ℝ) * r ^ 2 -
        (1743 / 10000 : ℝ) * r := by
      have hq : 0 ≤ (15621 / 10000 : ℝ) * r ^ 2 - (3878 / 10000 : ℝ) * r - (1743 / 10000 : ℝ) := by
        nlinarith [sq_nonneg (r - 3 / 5)]
      nlinarith
    have hsq : ((15621 / 10000 : ℝ) * r ^ 3 - (3878 / 10000 : ℝ) * r ^ 2 -
        (1743 / 10000 : ℝ) * r) ^ 2 ≤ ‖cubic z‖ ^ 2 :=
      pow_le_pow_left₀ hlb_nn hlb 2
    -- Polynomial inequality: (3/20) + (1.5621 r^2 - 0.3878 r - 0.1743)^2 - r^4 >= 0 via SOS in s = r - 77/100
    have hpoly : r ^ 4 ≤ (3 / 20 : ℝ) + ((15621 / 10000 : ℝ) * r ^ 2 - (3878 / 10000 : ℝ) * r -
        (1743 / 10000 : ℝ)) ^ 2 := by
      set s := r - 77 / 100
      have hr : r = s + 77 / 100 := by dsimp only [s]; ring
      rw [hr]
      have h1 : 0 ≤ ((144015641 / 100000000 : ℝ) * s ^ 2 + (8060292457 / 5000000000 : ℝ) * s) ^ 2 :=
        sq_nonneg _
      have h2 : 0 ≤ (s + 1 / 50 : ℝ) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ s ^ 2 := sq_nonneg _
      ring_nf at h1 h2 ⊢
      linarith only [h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg r)
    nlinarith [hsq, hmul]

theorem oddOrbitLimit_norm_le_one (q a : ℕ) : ‖oddOrbitLimit q a‖ ≤ 1 := by
  unfold oddOrbitLimit
  split_ifs with h
  · let : NeZero q := ⟨h.1.ne'⟩
    have hlim := GoldbachLiLiuResidueLimits.dyadic_at_rational_tendsto q a h.2
    have hnorm := hlim.norm
    apply le_of_tendsto hnorm
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact norm_dyadic_div_le hL ((a : ℝ) / q)
  · simp

theorem modulusSixthGram_le_binary (q : ℕ) : modulusSixthGram q ≤ modulusBinaryGram q := by
  unfold modulusSixthGram modulusBinaryGram
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := oddOrbitLimit_norm_le_one q a
  have h0 := norm_nonneg (oddOrbitLimit q a)
  have h4 : ‖oddOrbitLimit q a‖ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  nlinarith [sq_nonneg ‖oddOrbitLimit q a‖]

theorem modulusSixthGram_le_binary_add_cubic (q : ℕ) :
    modulusSixthGram q ≤ (3 / 20 : ℝ) * modulusBinaryGram q + modulusCubicGram q := by
  unfold modulusSixthGram modulusBinaryGram modulusCubicGram
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro a _
  have h := sixth_le_binary_add_cubic (oddOrbitLimit q a) (oddOrbitLimit_norm_le_one q a)
  have hc : (0 : ℝ) ≤ 1 / (q.totient : ℝ) ^ 2 := by positivity
  nlinarith

-- Root-of-unity algebra for exact oddOrbitLimit on q in {3, 5, 7, 15, 31}
theorem headCharacter_nat_pow (q a n : ℕ) :
    GoldbachLiLiuPackedHead.headCharacter q a (n : ℤ) =
      (GoldbachLiLiuPackedHead.headCharacter q a 1) ^ n := by
  induction n with
  | zero =>
    unfold GoldbachLiLiuPackedHead.headCharacter crossPhase
    simp
  | succ n ih =>
    rw [Nat.cast_succ, GoldbachLiLiuPackedHead.character_add, ih, pow_succ]

theorem headCharacter_pow_mod (q a : ℕ) (hq : 0 < q) :
    (GoldbachLiLiuPackedHead.headCharacter q a 1) ^ q = 1 := by
  rw [← headCharacter_nat_pow]
  unfold GoldbachLiLiuPackedHead.headCharacter crossPhase
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (((q : ℕ) : ℤ) : ℝ) * ((a : ℝ) / q) = (a : ℝ) := by
    push_cast; field_simp [hqR]
  rw [h1]
  have harg : ((2 * Real.pi * (a : ℝ) : ℝ) : ℂ) * Complex.I = (a : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I a

theorem headCharacter_norm_one (q a : ℕ) (h : ℤ) :
    ‖GoldbachLiLiuPackedHead.headCharacter q a h‖ = 1 := by
  unfold GoldbachLiLiuPackedHead.headCharacter
  exact crossPhase_norm_local _

theorem headCharacter_conj_eq_pow (q a : ℕ) (hq : 0 < q) :
    conj (GoldbachLiLiuPackedHead.headCharacter q a 1) =
      (GoldbachLiLiuPackedHead.headCharacter q a 1) ^ (q - 1) := by
  set z := GoldbachLiLiuPackedHead.headCharacter q a 1
  have hz : z ≠ 0 := by
    intro h0
    have h1 : ‖z‖ = 1 := headCharacter_norm_one q a 1
    rw [h0, norm_zero] at h1
    norm_num at h1
  apply mul_left_cancel₀ hz
  have h1 : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, headCharacter_norm_one]; norm_num
  have h2 : z * z ^ (q - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hq]
    exact headCharacter_pow_mod q a hq
  rw [h1, h2]

theorem headCharacter_pow_ne_one {q a m : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    (hm0 : 0 < m) (hmq : m < q) :
    (GoldbachLiLiuPackedHead.headCharacter q a 1) ^ m ≠ 1 := by
  rw [← headCharacter_nat_pow]
  unfold GoldbachLiLiuPackedHead.headCharacter crossPhase
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hrat : ((((m : ℕ) : ℤ) : ℝ) * ((a : ℝ) / q) : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ h2pi
    calc
      ((((m : ℕ) : ℤ) : ℝ) * ((a : ℝ) / q) : ℂ) * (2 * Real.pi * Complex.I)
          = ((2 * Real.pi * (((m : ℕ) : ℤ) * ((a : ℝ) / q)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hreal : (m : ℝ) * ((a : ℝ) / q) = (k : ℝ) := by
    have := congrArg Complex.re hrat
    simpa using this
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hint : ((m * a : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) := by
    push_cast; field_simp [hqR] at hreal; linarith
  have hZ : ((m * a : ℕ) : ℤ) = k * (q : ℤ) := by exact_mod_cast hint
  have hdvdZ : (q : ℤ) ∣ ((m * a : ℕ) : ℤ) := ⟨k, by linarith⟩
  have hdvd : q ∣ m * a := Int.natCast_dvd_natCast.mp hdvdZ
  have hdvd_m : q ∣ m := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hle : q ≤ m := Nat.le_of_dvd hm0 hdvd_m
  omega

theorem geom_sum_root_zero {z : ℂ} {d : ℕ} (hz : z ≠ 1) (hd : z ^ d = 1) :
    ∑ k ∈ range d, z ^ k = 0 := by
  rw [geom_sum_eq hz, hd, sub_self, zero_div]

theorem dual_orbitMean_eq {q k : ℕ} {ps : List ℕ}
    (hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨q, k, ps⟩ = true) (a : ℕ) :
    oddOrbitLimit q a = GoldbachLiLiuPackedHead.orbitMean ⟨q, k, ps⟩ a :=
  (GoldbachLiLiuFourier.orbitMean_eq_oddOrbitLimit ⟨q, k, ps⟩
    (GoldbachLiLiuPackedHead.headIndexFacts_of_validRow hval) a).symm

theorem oddOrbitLimit_three_norm_sq {a : ℕ} (ha : a ∈ openNumerators 3) :
    ‖oddOrbitLimit 3 a‖ ^ 2 = 1 / 4 := by
  have hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨3, 2, [3]⟩ = true := by decide +kernel
  rw [dual_orbitMean_eq hval]
  have hcop : a.Coprime 3 := (mem_filter.mp ha).2
  set ζ := GoldbachLiLiuPackedHead.headCharacter 3 a 1
  have hζ3 : ζ ^ 3 = 1 := headCharacter_pow_mod 3 a (by decide)
  have hζne : ζ ≠ 1 := by simpa using headCharacter_pow_ne_one (by decide : 0 < 3) hcop (by decide : 0 < 1) (by decide : 1 < 3)
  have hsum : 1 + ζ + ζ ^ 2 = 0 := by
    have h := geom_sum_root_zero hζne hζ3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at h
    exact h
  have horb : GoldbachLiLiuPackedHead.orbitMean ⟨3, 2, [3]⟩ a = -(1 / 2 : ℂ) := by
    unfold GoldbachLiLiuPackedHead.orbitMean GoldbachLiLiuPackedHead.orbitSpectrum
      GoldbachLiLiuPackedHead.orbitResidues
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, zero_add, add_zero, List.nil_append]
    change (GoldbachLiLiuPackedHead.headCharacter 3 a (2 : ℕ) +
      GoldbachLiLiuPackedHead.headCharacter 3 a (1 : ℕ)) / (2 : ℂ) = _
    rw [headCharacter_nat_pow, headCharacter_nat_pow, pow_one]
    have h1 : ζ ^ 2 + ζ = -1 := by linear_combination hsum
    rw [h1]; ring
  rw [horb]; norm_num

theorem oddOrbitLimit_five_norm_sq {a : ℕ} (ha : a ∈ openNumerators 5) :
    ‖oddOrbitLimit 5 a‖ ^ 2 = 1 / 16 := by
  have hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨5, 4, [5]⟩ = true := by decide +kernel
  rw [dual_orbitMean_eq hval]
  have hcop : a.Coprime 5 := (mem_filter.mp ha).2
  set ζ := GoldbachLiLiuPackedHead.headCharacter 5 a 1
  have hζ5 : ζ ^ 5 = 1 := headCharacter_pow_mod 5 a (by decide)
  have hζne : ζ ≠ 1 := by simpa using headCharacter_pow_ne_one (by decide : 0 < 5) hcop (by decide : 0 < 1) (by decide : 1 < 5)
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h := geom_sum_root_zero hζne hζ5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at h
    exact h
  have horb : GoldbachLiLiuPackedHead.orbitMean ⟨5, 4, [5]⟩ a = -(1 / 4 : ℂ) := by
    unfold GoldbachLiLiuPackedHead.orbitMean GoldbachLiLiuPackedHead.orbitSpectrum
      GoldbachLiLiuPackedHead.orbitResidues
    have hres : ((List.range 4).map fun j => 2 ^ (j + 1) % 5) = [2, 4, 3, 1] := by decide
    rw [hres]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (GoldbachLiLiuPackedHead.headCharacter 5 a (2 : ℕ) +
      (GoldbachLiLiuPackedHead.headCharacter 5 a (4 : ℕ) +
      (GoldbachLiLiuPackedHead.headCharacter 5 a (3 : ℕ) +
      GoldbachLiLiuPackedHead.headCharacter 5 a (1 : ℕ)))) / (4 : ℂ) = _
    simp only [headCharacter_nat_pow, pow_one]
    have h1 : ζ ^ 2 + (ζ ^ 4 + (ζ ^ 3 + ζ)) = -1 := by linear_combination hsum
    rw [h1]; ring
  rw [horb]; norm_num

theorem pow_mod_of_pow_eq_one {z : ℂ} {q : ℕ} (_hq : 0 < q) (hz : z ^ q = 1) (n : ℕ) :
    z ^ n = z ^ (n % q) := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

theorem norm_sq_of_mul_conj_eq_nat {z : ℂ} {c : ℝ} (h : z * conj z = (c : ℂ)) :
    ‖z‖ ^ 2 = c := by
  have h1 : (z * conj z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h1, h, Complex.ofReal_re]

theorem oddOrbitLimit_seven_norm_sq {a : ℕ} (ha : a ∈ openNumerators 7) :
    ‖oddOrbitLimit 7 a‖ ^ 2 = 2 / 9 := by
  have hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨7, 3, [7]⟩ = true := by decide +kernel
  rw [dual_orbitMean_eq hval]
  have hcop : a.Coprime 7 := (mem_filter.mp ha).2
  set ζ := GoldbachLiLiuPackedHead.headCharacter 7 a 1
  have hζ7 : ζ ^ 7 = 1 := headCharacter_pow_mod 7 a (by decide)
  have hζne : ζ ≠ 1 := by simpa using headCharacter_pow_ne_one (by decide : 0 < 7) hcop (by decide : 0 < 1) (by decide : 1 < 7)
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have h := geom_sum_root_zero hζne hζ7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at h
    exact h
  have hconj : conj ζ = ζ ^ 6 := headCharacter_conj_eq_pow 7 a (by decide)
  have hpm (n : ℕ) : ζ ^ n = ζ ^ (n % 7) := pow_mod_of_pow_eq_one (by decide) hζ7 n
  have horb : GoldbachLiLiuPackedHead.orbitMean ⟨7, 3, [7]⟩ a = (ζ + ζ ^ 2 + ζ ^ 4) / 3 := by
    unfold GoldbachLiLiuPackedHead.orbitMean GoldbachLiLiuPackedHead.orbitSpectrum
      GoldbachLiLiuPackedHead.orbitResidues
    have hres : ((List.range 3).map fun j => 2 ^ (j + 1) % 7) = [2, 4, 1] := by decide
    rw [hres]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (GoldbachLiLiuPackedHead.headCharacter 7 a (2 : ℕ) +
      (GoldbachLiLiuPackedHead.headCharacter 7 a (4 : ℕ) +
      GoldbachLiLiuPackedHead.headCharacter 7 a (1 : ℕ))) / (3 : ℂ) = _
    simp only [headCharacter_nat_pow, pow_one]
    ring
  rw [horb, norm_div, div_pow]
  have hS : ‖ζ + ζ ^ 2 + ζ ^ 4‖ ^ 2 = 2 := by
    apply norm_sq_of_mul_conj_eq_nat
    have hc1 : conj (ζ + ζ ^ 2 + ζ ^ 4) = ζ ^ 6 + ζ ^ 5 + ζ ^ 3 := by
      simp only [map_add, map_pow, hconj, ← pow_mul]
      rw [hpm 12, hpm 24]
    rw [hc1]
    have hexp : (ζ + ζ ^ 2 + ζ ^ 4) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 3) =
        ζ ^ 7 + ζ ^ 6 + ζ ^ 4 + ζ ^ 8 + ζ ^ 7 + ζ ^ 5 + ζ ^ 10 + ζ ^ 9 + ζ ^ 7 := by ring
    rw [hexp, hpm 7, hpm 8, hpm 9, hpm 10]
    norm_num
    linear_combination hsum
  rw [hS]; norm_num

theorem oddOrbitLimit_fifteen_norm_sq {a : ℕ} (ha : a ∈ openNumerators 15) :
    ‖oddOrbitLimit 15 a‖ ^ 2 = 1 / 4 := by
  have hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨15, 4, [3, 5]⟩ = true := by decide +kernel
  rw [dual_orbitMean_eq hval]
  have hcop : a.Coprime 15 := (mem_filter.mp ha).2
  set ζ := GoldbachLiLiuPackedHead.headCharacter 15 a 1
  have hζ15 : ζ ^ 15 = 1 := headCharacter_pow_mod 15 a (by decide)
  have hζne : ζ ≠ 1 := by simpa using headCharacter_pow_ne_one (by decide : 0 < 15) hcop (by decide : 0 < 1) (by decide : 1 < 15)
  have hζ5ne : ζ ^ 5 ≠ 1 := headCharacter_pow_ne_one (by decide : 0 < 15) hcop (by decide : 0 < 5) (by decide : 5 < 15)
  have hsum15 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 +
      ζ ^ 9 + ζ ^ 10 + ζ ^ 11 + ζ ^ 12 + ζ ^ 13 + ζ ^ 14 = 0 := by
    have h := geom_sum_root_zero hζne hζ15
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at h
    exact h
  have hsum3 : 1 + ζ ^ 5 + ζ ^ 10 = 0 := by
    have h15' : (ζ ^ 5) ^ 3 = 1 := by rw [← pow_mul]; exact hζ15
    have h := geom_sum_root_zero hζ5ne h15'
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ← pow_mul] at h
    exact h
  have hconj : conj ζ = ζ ^ 14 := headCharacter_conj_eq_pow 15 a (by decide)
  have hpm (n : ℕ) : ζ ^ n = ζ ^ (n % 15) := pow_mod_of_pow_eq_one (by decide) hζ15 n
  have horb : GoldbachLiLiuPackedHead.orbitMean ⟨15, 4, [3, 5]⟩ a = (ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8) / 4 := by
    unfold GoldbachLiLiuPackedHead.orbitMean GoldbachLiLiuPackedHead.orbitSpectrum
      GoldbachLiLiuPackedHead.orbitResidues
    have hres : ((List.range 4).map fun j => 2 ^ (j + 1) % 15) = [2, 4, 8, 1] := by decide
    rw [hres]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (GoldbachLiLiuPackedHead.headCharacter 15 a (2 : ℕ) +
      (GoldbachLiLiuPackedHead.headCharacter 15 a (4 : ℕ) +
      (GoldbachLiLiuPackedHead.headCharacter 15 a (8 : ℕ) +
      GoldbachLiLiuPackedHead.headCharacter 15 a (1 : ℕ)))) / (4 : ℂ) = _
    simp only [headCharacter_nat_pow, pow_one]
    ring
  rw [horb, norm_div, div_pow]
  have hS : ‖ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8‖ ^ 2 = 4 := by
    apply norm_sq_of_mul_conj_eq_nat
    have hc1 : conj (ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8) = ζ ^ 14 + ζ ^ 13 + ζ ^ 11 + ζ ^ 7 := by
      simp only [map_add, map_pow, hconj, ← pow_mul]
      rw [hpm 28, hpm 56, hpm 112]
    rw [hc1]
    have hexp : (ζ + ζ ^ 2 + ζ ^ 4 + ζ ^ 8) * (ζ ^ 14 + ζ ^ 13 + ζ ^ 11 + ζ ^ 7) =
        ζ ^ 15 + ζ ^ 14 + ζ ^ 12 + ζ ^ 8 +
        ζ ^ 16 + ζ ^ 15 + ζ ^ 13 + ζ ^ 9 +
        ζ ^ 18 + ζ ^ 17 + ζ ^ 15 + ζ ^ 11 +
        ζ ^ 22 + ζ ^ 21 + ζ ^ 19 + ζ ^ 15 := by ring
    rw [hexp, hpm 15, hpm 16, hpm 17, hpm 18, hpm 19, hpm 21, hpm 22]
    norm_num
    linear_combination hsum15 - hsum3
  rw [hS]; norm_num

theorem crossPhase_conj_eq (x : ℝ) : conj (crossPhase x) = crossPhase (-x) := by
  unfold crossPhase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

theorem crossPhase_add_eq (x y : ℝ) : crossPhase (x + y) = crossPhase x * crossPhase y := by
  unfold crossPhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem crossPhase_nat_mul_eq (n : ℕ) (x : ℝ) : crossPhase ((n : ℝ) * x) = (crossPhase x) ^ n := by
  induction n with
  | zero => unfold crossPhase; simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, crossPhase_add_eq, ih, pow_succ]

theorem crossPhase_int_div_ne_one {q : ℕ} {h : ℤ} (hq : 0 < q) (hnd : ¬ (q : ℤ) ∣ h) :
    crossPhase ((h : ℝ) / q) ≠ 1 := by
  unfold crossPhase
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hrat : (((h : ℝ) / q : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ h2pi
    calc
      (((h : ℝ) / q : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = ((2 * Real.pi * ((h : ℝ) / q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hreal : (h : ℝ) / q = (k : ℝ) := by simpa using congrArg Complex.re hrat
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hint : (h : ℝ) = (k : ℝ) * (q : ℝ) := by field_simp [hqR] at hreal; linarith
  have hZ : h = k * (q : ℤ) := by exact_mod_cast hint
  exact hnd ⟨k, by linarith⟩

theorem modulusBinaryGram_thirtyone : modulusBinaryGram 31 = 13 / 2250 := by
  have hval : GoldbachLiLiuStationaryHeadArithmetic.validRow ⟨31, 5, [31]⟩ = true := by decide +kernel
  let O : Finset ℕ := {2, 4, 8, 16, 1}
  let S (a : ℕ) : ℂ := ∑ x ∈ O, GoldbachLiLiuPackedHead.headCharacter 31 a (x : ℤ)
  have horb (a : ℕ) : oddOrbitLimit 31 a = S a / 5 := by
    rw [dual_orbitMean_eq hval]
    unfold GoldbachLiLiuPackedHead.orbitMean GoldbachLiLiuPackedHead.orbitSpectrum
      GoldbachLiLiuPackedHead.orbitResidues
    have hres : ((List.range 5).map fun j => 2 ^ (j + 1) % 31) = [2, 4, 8, 16, 1] := by decide
    dsimp only
    rw [hres]
    have hO : (([2, 4, 8, 16, 1] : List ℕ).map (fun j : ℕ =>
        GoldbachLiLiuPackedHead.headCharacter 31 a (j : ℤ))).sum = S a := by
      unfold S O
      have h1 : (2 : ℕ) ∉ ({4, 8, 16, 1} : Finset ℕ) := by decide
      have h2 : (4 : ℕ) ∉ ({8, 16, 1} : Finset ℕ) := by decide
      have h3 : (8 : ℕ) ∉ ({16, 1} : Finset ℕ) := by decide
      have h4 : (16 : ℕ) ∉ ({1} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_singleton]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hO]; norm_num
  -- Discrete Parseval on ZMod 31: sum_{a in range 31} ||S a||^2 = 31 * 5 = 155
  have hParsC : (∑ a ∈ range 31, S a * conj (S a)) = (155 : ℂ) := by
    have hexp (a : ℕ) : S a * conj (S a) =
        ∑ x ∈ O, ∑ y ∈ O, (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ a := by
      unfold S
      rw [map_sum, Finset.sum_mul]
      apply sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro y _
      unfold GoldbachLiLiuPackedHead.headCharacter
      rw [crossPhase_conj_eq, ← crossPhase_add_eq, ← crossPhase_nat_mul_eq]
      congr 1; push_cast; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap (x : ℕ) : (∑ a ∈ range 31, ∑ y ∈ O, (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ a) =
        ∑ y ∈ O, ∑ a ∈ range 31, (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ a :=
      Finset.sum_comm
    simp_rw [hswap]
    have hinner (x y : ℕ) (hx : x ∈ O) (hy : y ∈ O) :
        (∑ a ∈ range 31, (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ a) =
          if x = y then (31 : ℂ) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp [crossPhase]
      · rw [if_neg hxy]
        have hnd : ¬ ((31 : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
          have hxlt : x ≤ 16 := by simp only [O, mem_insert, mem_singleton] at hx; omega
          have hylt : y ≤ 16 := by simp only [O, mem_insert, mem_singleton] at hy; omega
          intro ⟨k, hk⟩
          omega
        have hne : crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31) ≠ 1 := by
          have h := crossPhase_int_div_ne_one (by decide : 0 < 31) hnd
          simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat] using h
        have hpow : (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ 31 = 1 := by
          rw [← crossPhase_nat_mul_eq]
          have harg : ((31 : ℕ) : ℝ) * ((((x : ℤ) - (y : ℤ)) : ℝ) / 31) = (((x : ℤ) - (y : ℤ)) : ℝ) := by
            push_cast; ring
          rw [harg]
          unfold crossPhase
          have harg2 : ((2 * Real.pi * (((x : ℤ) - (y : ℤ)) : ℝ) : ℝ) : ℂ) * Complex.I =
              ((((x : ℤ) - (y : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg2]
          exact Complex.exp_int_mul_two_pi_mul_I ((x : ℤ) - (y : ℤ))
        exact geom_sum_root_zero hne hpow
    have hOsum : (∑ x ∈ O, ∑ y ∈ O, ∑ a ∈ range 31, (crossPhase ((((x : ℤ) - (y : ℤ)) : ℝ) / 31)) ^ a) =
        ∑ x ∈ O, ∑ y ∈ O, if x = y then (31 : ℂ) else 0 := by
      apply sum_congr rfl; intro x hx
      apply sum_congr rfl; intro y hy
      exact hinner x y hx hy
    rw [hOsum]
    have hdiag (x : ℕ) (hx : x ∈ O) : (∑ y ∈ O, if x = y then (31 : ℂ) else 0) = (31 : ℂ) := by
      simp [hx]
    rw [sum_congr rfl hdiag, sum_const]
    have hcard : O.card = 5 := by decide
    rw [hcard]; norm_num
  have hParsR : (∑ a ∈ range 31, ‖S a‖ ^ 2) = 155 := by
    have hre := congrArg Complex.re hParsC
    rw [Complex.re_sum] at hre
    have hpt (a : ℕ) : (S a * conj (S a)).re = ‖S a‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hpt] at hre
    simpa using hre
  have hsplit : range 31 = insert 0 (openNumerators 31) := by decide +kernel
  have h0not : (0 : ℕ) ∉ openNumerators 31 := by decide
  rw [hsplit, Finset.sum_insert h0not] at hParsR
  have hS0 : ‖S 0‖ ^ 2 = 25 := by
    have h0 : S 0 = 5 := by
      unfold S GoldbachLiLiuPackedHead.headCharacter crossPhase
      have hcard : O.card = 5 := by decide
      simp [hcard]
    rw [h0]; norm_num
  have hOpen : (∑ a ∈ openNumerators 31, ‖S a‖ ^ 2) = 130 := by linarith
  unfold modulusBinaryGram
  simp_rw [horb, norm_div, div_pow, Complex.norm_ofNat]
  rw [← Finset.mul_sum, ← Finset.sum_div, hOpen]
  have hphi : Nat.totient 31 = 30 := by decide
  rw [hphi]; norm_num

theorem dual_exact_binary_and_sixth :
    (∑ q ∈ GoldbachLiLiuDiscreteTest.dualModuli, modulusBinaryGram q) = 46373 / 216000 ∧
    (∑ q ∈ GoldbachLiLiuDiscreteTest.dualModuli, modulusSixthGram q) ≤
      1 / 128 + 1 / 16384 + 4 / 2187 + 1 / 512 + 13 / 2250 := by
  have hB3 : modulusBinaryGram 3 = 1 / 8 := by
    unfold modulusBinaryGram
    have hc : (openNumerators 3).card = 2 := by decide
    have hp : Nat.totient 3 = 2 := by decide
    rw [sum_congr rfl (fun a ha => by rw [oddOrbitLimit_three_norm_sq ha]), sum_const, hc, hp]
    norm_num
  have hS3 : modulusSixthGram 3 = 1 / 128 := by
    unfold modulusSixthGram
    have hc : (openNumerators 3).card = 2 := by decide
    have hp : Nat.totient 3 = 2 := by decide
    have h6 (a : ℕ) (ha : a ∈ openNumerators 3) : ‖oddOrbitLimit 3 a‖ ^ 6 = 1 / 64 := by
      have h2 := oddOrbitLimit_three_norm_sq ha
      calc ‖oddOrbitLimit 3 a‖ ^ 6 = (‖oddOrbitLimit 3 a‖ ^ 2) ^ 3 := by ring
        _ = (1 / 4 : ℝ) ^ 3 := by rw [h2]
        _ = 1 / 64 := by norm_num
    rw [sum_congr rfl (fun a ha => by rw [h6 a ha]), sum_const, hc, hp]
    norm_num
  have hB5 : modulusBinaryGram 5 = 1 / 64 := by
    unfold modulusBinaryGram
    have hc : (openNumerators 5).card = 4 := by decide
    have hp : Nat.totient 5 = 4 := by decide
    rw [sum_congr rfl (fun a ha => by rw [oddOrbitLimit_five_norm_sq ha]), sum_const, hc, hp]
    norm_num
  have hS5 : modulusSixthGram 5 = 1 / 16384 := by
    unfold modulusSixthGram
    have hc : (openNumerators 5).card = 4 := by decide
    have hp : Nat.totient 5 = 4 := by decide
    have h6 (a : ℕ) (ha : a ∈ openNumerators 5) : ‖oddOrbitLimit 5 a‖ ^ 6 = 1 / 4096 := by
      have h2 := oddOrbitLimit_five_norm_sq ha
      calc ‖oddOrbitLimit 5 a‖ ^ 6 = (‖oddOrbitLimit 5 a‖ ^ 2) ^ 3 := by ring
        _ = (1 / 16 : ℝ) ^ 3 := by rw [h2]
        _ = 1 / 4096 := by norm_num
    rw [sum_congr rfl (fun a ha => by rw [h6 a ha]), sum_const, hc, hp]
    norm_num
  have hB7 : modulusBinaryGram 7 = 1 / 27 := by
    unfold modulusBinaryGram
    have hc : (openNumerators 7).card = 6 := by decide
    have hp : Nat.totient 7 = 6 := by decide
    rw [sum_congr rfl (fun a ha => by rw [oddOrbitLimit_seven_norm_sq ha]), sum_const, hc, hp]
    norm_num
  have hS7 : modulusSixthGram 7 = 4 / 2187 := by
    unfold modulusSixthGram
    have hc : (openNumerators 7).card = 6 := by decide
    have hp : Nat.totient 7 = 6 := by decide
    have h6 (a : ℕ) (ha : a ∈ openNumerators 7) : ‖oddOrbitLimit 7 a‖ ^ 6 = 8 / 729 := by
      have h2 := oddOrbitLimit_seven_norm_sq ha
      calc ‖oddOrbitLimit 7 a‖ ^ 6 = (‖oddOrbitLimit 7 a‖ ^ 2) ^ 3 := by ring
        _ = (2 / 9 : ℝ) ^ 3 := by rw [h2]
        _ = 8 / 729 := by norm_num
    rw [sum_congr rfl (fun a ha => by rw [h6 a ha]), sum_const, hc, hp]
    norm_num
  have hB15 : modulusBinaryGram 15 = 1 / 32 := by
    unfold modulusBinaryGram
    have hc : (openNumerators 15).card = 8 := by decide
    have hp : Nat.totient 15 = 8 := by decide
    rw [sum_congr rfl (fun a ha => by rw [oddOrbitLimit_fifteen_norm_sq ha]), sum_const, hc, hp]
    norm_num
  have hS15 : modulusSixthGram 15 = 1 / 512 := by
    unfold modulusSixthGram
    have hc : (openNumerators 15).card = 8 := by decide
    have hp : Nat.totient 15 = 8 := by decide
    have h6 (a : ℕ) (ha : a ∈ openNumerators 15) : ‖oddOrbitLimit 15 a‖ ^ 6 = 1 / 64 := by
      have h2 := oddOrbitLimit_fifteen_norm_sq ha
      calc ‖oddOrbitLimit 15 a‖ ^ 6 = (‖oddOrbitLimit 15 a‖ ^ 2) ^ 3 := by ring
        _ = (1 / 4 : ℝ) ^ 3 := by rw [h2]
        _ = 1 / 64 := by norm_num
    rw [sum_congr rfl (fun a ha => by rw [h6 a ha]), sum_const, hc, hp]
    norm_num
  have hS31 : modulusSixthGram 31 ≤ 13 / 2250 :=
    (modulusSixthGram_le_binary 31).trans_eq modulusBinaryGram_thirtyone
  have hdual : GoldbachLiLiuDiscreteTest.dualModuli = {3, 5, 7, 15, 31} := rfl
  rw [hdual]
  have hm1 : (3 : ℕ) ∉ ({5, 7, 15, 31} : Finset ℕ) := by decide
  have hm2 : (5 : ℕ) ∉ ({7, 15, 31} : Finset ℕ) := by decide
  have hm3 : (7 : ℕ) ∉ ({15, 31} : Finset ℕ) := by decide
  have hm4 : (15 : ℕ) ∉ ({31} : Finset ℕ) := by decide
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_insert hm4,
    Finset.sum_singleton, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_insert hm4, Finset.sum_singleton]
  constructor
  · rw [hB3, hB5, hB7, hB15, modulusBinaryGram_thirtyone]; norm_num
  · rw [hS3, hS5, hS7, hS15]; linarith [hS31]

theorem modulusSixthGram_one : modulusSixthGram 1 = 1 := by
  have he : openNumerators 1 = {0} := by decide
  simp [modulusSixthGram, he, oddOrbitLimit_one]

theorem oddSixthGram_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ ≥ 1000, ∀ H ≥ H₀,
      (∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q) ≤ 1048576 / 1000000 + ε := by
  obtain ⟨H₁, hH₁⟩ := oddGram_head_close hε
  refine ⟨max 1000 H₁, le_max_left _ _, ?_⟩
  intro H hH
  have hH1000 : 1000 ≤ H := (le_max_left _ _).trans hH
  have hH1 : H₁ ≤ H := (le_max_right _ _).trans hH
  let R := oddSquarefreeDenominators H
  let K := certificateModuli
  let D := GoldbachLiLiuDiscreteTest.dualModuli
  have h1R : 1 ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, odd_one⟩
  have hKR : K ⊆ R := by
    intro q hq
    have hq1000 := certificateModuli_sub hq
    obtain ⟨hIcc, hSq, hOdd⟩ := mem_filter.mp hq1000
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hIcc).1, (mem_Icc.mp hIcc).2.trans hH1000⟩, hSq, hOdd⟩
  have hDK : D ⊆ K := selected_moduli_sub
  have h1K : 1 ∉ K := certificateModuli_one_not
  have h1sK : insert 1 K ⊆ R := insert_subset h1R hKR
  have hsplitR (f : ℕ → ℝ) :
      ∑ q ∈ R, f q = f 1 + (∑ q ∈ D, f q) + (∑ q ∈ K \ D, f q) + (∑ q ∈ R \ insert 1 K, f q) := by
    have h1 := (Finset.sum_sdiff h1sK (f := f)).symm
    rw [Finset.sum_insert h1K] at h1
    have h2 := (Finset.sum_sdiff hDK (f := f)).symm
    linarith
  have htail : (∑ q ∈ R \ insert 1 K, modulusSixthGram q) ≤ ∑ q ∈ R \ insert 1 K, modulusBinaryGram q :=
    sum_le_sum (fun q _ => modulusSixthGram_le_binary q)
  have hmid : (∑ q ∈ K \ D, modulusSixthGram q) ≤
      (3 / 20 : ℝ) * (∑ q ∈ K \ D, modulusBinaryGram q) + ∑ q ∈ K \ D, modulusCubicGram q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum (fun q _ => modulusSixthGram_le_binary_add_cubic q)
  have hKD_bin : (∑ q ∈ K \ D, modulusBinaryGram q) =
      (∑ q ∈ K, modulusBinaryGram q) - ∑ q ∈ D, modulusBinaryGram q := by
    have := Finset.sum_sdiff hDK (f := modulusBinaryGram)
    linarith
  have hOut_bin : (∑ q ∈ R \ insert 1 K, modulusBinaryGram q) =
      (∑ q ∈ R, modulusBinaryGram q) - 1 - ∑ q ∈ K, modulusBinaryGram q := by
    have h1 := Finset.sum_sdiff h1sK (f := modulusBinaryGram)
    rw [Finset.sum_insert h1K, modulus_Grams_one.1] at h1
    linarith
  have hbin_ub : (∑ q ∈ R, modulusBinaryGram q) ≤ 5147 / 4000 + ε := by
    have hclose := (abs_le.mp (hH₁ H hH1)).2
    have hB11 : binaryGramLimit ≤ 5147 / 4000 :=
      binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
    linarith
  obtain ⟨hcert_bin, hcert_cub⟩ := certificate_Gram_bounds
  obtain ⟨hdual_bin, hdual_six⟩ := dual_exact_binary_and_sixth
  have hS := hsplitR modulusSixthGram
  rw [modulusSixthGram_one] at hS
  linarith

theorem oddTripleResGram_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ ≥ 1000, ∀ H ≥ H₀,
      oddTripleResGram H ≤ 1048576 / 1000000 - aW * binaryGramLimit - bW * K20 + ε := by
  obtain ⟨H1, hH1ge, hH1⟩ := oddSixthGram_eventually_le (show 0 < ε / 3 by positivity)
  obtain ⟨H2, hH2⟩ := oddGram_head_close (show 0 < ε / 3 by positivity)
  obtain ⟨H3, hH3⟩ := oddGram_two_zero_head_close (show 0 < ε / 3 by positivity)
  refine ⟨max H1 (max H2 H3), le_trans hH1ge (le_max_left _ _), ?_⟩
  intro H hH
  have h1 := hH1 H ((le_max_left _ _).trans hH)
  have h2 := (abs_le.mp (hH2 H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)))).1
  have h3 := (abs_le.mp (hH3 H ((le_max_right _ _).trans ((le_max_right _ _).trans hH)))).1
  rw [oddTripleResGram_eq]
  have ha0 : 0 ≤ aW := by norm_num [aW]
  have ha1 : aW ≤ 1 := by norm_num [aW]
  have hb0 : 0 ≤ bW := by norm_num [bW]
  have hb1 : bW ≤ 1 := by norm_num [bW]
  nlinarith

theorem abs_oddTripleResGram_le {H : ℕ}
    (hbin : (∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q) ≤ 2) :
    |oddTripleResGram H| ≤ 4 := by
  rw [oddTripleResGram_eq]
  have hsix_nn : 0 ≤ ∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q :=
    sum_nonneg (fun q _ => sum_nonneg (fun a _ => by positivity))
  have hbin_nn : 0 ≤ ∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q :=
    sum_nonneg (fun q _ => sum_nonneg (fun a _ => by positivity))
  have hsix_le : (∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q) ≤ 2 :=
    (sum_le_sum (fun q _ => modulusSixthGram_le_binary q)).trans hbin
  have h20_abs : |oddGramMoment H 2 0| ≤ 2 := by
    unfold oddGramMoment
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun q _ => ?_)).trans hbin
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold modulusBinaryGram
    apply sum_le_sum; intro a _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ) ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold moment
    refine (Complex.abs_re_le_norm _).trans ?_
    simp [norm_pow]
  have h20_lo := (abs_le.mp h20_abs).1
  have h20_hi := (abs_le.mp h20_abs).2
  rw [abs_le]
  constructor <;> nlinarith [show aW = 148 / 1000 from rfl, show bW = 98 / 1000 from rfl]

theorem tripleRes_major_budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ stableMajorSet N,
        ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) / (2 * (N : ℝ)) ≤
        1048577 / 1000000 - aW * (binaryGramLimit + 1431 / 10000) - bW * K20 + ε := by
  obtain ⟨H1, hH1ge, hH1⟩ := oddTripleResGram_eventually_le (show 0 < ε / 3 by positivity)
  obtain ⟨H2, hH2⟩ := oddGram_head_close (show 0 < (1 / 10 : ℝ) by norm_num)
  obtain ⟨H, hHge, hPrinc⟩ := stable_tripleRes_principal_bound (show 0 < ε / 3 by positivity) (max H1 H2)
  have hGram : oddTripleResGram H ≤ 1048576 / 1000000 - aW * binaryGramLimit - bW * K20 + ε / 3 :=
    hH1 H ((le_max_left _ _).trans hHge)
  have hBin2 : (∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q) ≤ 2 := by
    have h1 := (abs_le.mp (hH2 H ((le_max_right _ _).trans hHge))).2
    have h2 : binaryGramLimit ≤ 5147 / 4000 :=
      binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
    linarith
  have hAbsG : |oddTripleResGram H| ≤ 4 := abs_oddTripleResGram_le hBin2
  filter_upwards [tripleRes_major_eventually_le (show 0 < 2 * (ε / 3) by positivity), hPrinc,
    stablePrincipalDiagonal_ratio_eventually_ge, endpoint_thirty_eventually,
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ)), eventually_ge_atTop (1 : ℕ)]
    with N hMaj hP hDiag hEnd hL hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hMajDiv :
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ stableMajorSet N,
        ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) / (2 * (N : ℝ)) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        arcEnergyDensity (stableArcDenominators (stableWidthParameter N))
          (stableArcRadius N (stableWidthParameter N)) (stablePole N) t *
          tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) / (2 * (N : ℝ)) + ε / 3 := by
    rw [div_le_iff₀ h2N]
    have h1 : ((∫ t in Set.Ioc (0 : ℝ) 1,
        arcEnergyDensity (stableArcDenominators (stableWidthParameter N))
          (stableArcRadius N (stableWidthParameter N)) (stablePole N) t *
          tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) / (2 * (N : ℝ)) + ε / 3) * (2 * (N : ℝ)) =
        (∫ t in Set.Ioc (0 : ℝ) 1,
          arcEnergyDensity (stableArcDenominators (stableWidthParameter N))
            (stableArcRadius N (stableWidthParameter N)) (stablePole N) t *
            tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) + (2 * (ε / 3)) * (N : ℝ) := by
      field_simp [h2N.ne']
    rw [h1]
    exact hMaj
  have hLlog : (midLen N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : (midLen N : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast midLen_le_log N
    have h2 := (natLog_real_bounds (N := N) hN).2
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 hl2.le).trans ((le_div_iff₀ hl2).mp h2)
  have hDge : (1431 / 10000 : ℝ) ≤
      stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ) * (midLen N : ℝ)) :=
    hDiag (midLen N) hL hLlog
  have hrClose : |retainedFraction N - 1| ≤ 1 / (2 ^ 29 : ℝ) := by
    unfold retainedFraction
    have heq : ((N : ℝ) - (endpoint N 30 : ℝ)) / (N : ℝ) - 1 = -((endpoint N 30 : ℝ) / (N : ℝ)) := by
      field_simp [hN0.ne']; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN0.le)]
    rw [div_le_iff₀ hN0]
    have := hEnd.2
    linarith [show (1 / (2 ^ 29 : ℝ)) * (N : ℝ) = (N : ℝ) / (2 ^ 29 : ℝ) by ring]
  have hrMul : retainedFraction N * oddTripleResGram H ≤ oddTripleResGram H + 1 / 1000000 := by
    have h1 : (retainedFraction N - 1) * oddTripleResGram H ≤ 4 / (2 ^ 29 : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |retainedFraction N - 1| * |oddTripleResGram H|
          ≤ (1 / (2 ^ 29 : ℝ)) * 4 := mul_le_mul hrClose hAbsG (abs_nonneg _) (by positivity)
        _ = 4 / (2 ^ 29 : ℝ) := by ring
    have h2 : (4 / (2 ^ 29 : ℝ)) ≤ 1 / 1000000 := by norm_num
    linarith
  have ha0 : 0 ≤ aW := by norm_num [aW]
  have haD : -aW * (stablePrincipalDiagonal N (stableWidthParameter N) / (2 * (N : ℝ) * (midLen N : ℝ))) ≤
      -aW * (1431 / 10000) := by nlinarith
  linarith

end MajorArcAndSixthGram

/-!
Section 5: GRH minor-arc bound on (Ioc 0 1 \ stableMajorSet N) via smoothed
von Mangoldt convolution with geometric kernel K_N, splitting into:
  (a) GRH uniform error E_N (O(N^{3/4+eta}) pointwise, L1 kernel O(log N)),
  (b) major-arc tail V_tail (|b| > N^{1/100}/N, Bessel L2 bound O(N^{0.9901})),
  (c) major-arc core V_core (|b| <= N^{1/100}/N, Farey separation + Vaughan-stable
      separation gives O(N^{3/4+eta} log N) pointwise off stableMajorSet N),
combined with Section 3's exponential volume bound (N^{-0.5004}) and
Section 4's mod-3 orbit PSD inequality on grhOrbitBody.
-/

section MinorBadGrhConvolution

open GoldbachLiLiu GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuThirdArc
open GoldbachDensity GoldbachDensityCircle AddCircle MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem haarAddCircle_integral_eq_interval (f : AddCircle (1 : ℝ) → ℂ) (a : ℝ) :
    (∫ x, f x ∂haarAddCircle) = ∫ t : ℝ in a..(a + 1), f (t : AddCircle (1 : ℝ)) := by
  have h := fourierCoeff_eq_intervalIntegral f 0 a
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, div_one] at h
  exact h

theorem haarAddCircle_integral_real_eq_interval (f : AddCircle (1 : ℝ) → ℝ) (a : ℝ) :
    (∫ x, f x ∂haarAddCircle) = ∫ t : ℝ in a..(a + 1), f (t : AddCircle (1 : ℝ)) := by
  have h := congrArg Complex.re (haarAddCircle_integral_eq_interval (fun x => (f x : ℂ)) a)
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

theorem integral_arcCoordinate_indicator_complex (i : ℕ × ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 1 / 2)
    (f : ℝ → ℂ) :
    (∫ x, (if |arcCoordinate i x| ≤ w then f (arcCoordinate i x) else 0) ∂haarAddCircle) =
      ∫ b : ℝ in (-w)..w, f b := by
  let C (b : ℝ) : ℂ := (Set.Icc (-w) w).indicator f b
  let g : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIoc (1 : ℝ) (-1 / 2) C
  have heq : (fun x : AddCircle (1 : ℝ) => if |arcCoordinate i x| ≤ w then f (arcCoordinate i x) else 0) =
      fun x => g (x - (arcCenter i : AddCircle (1 : ℝ))) := by
    funext x
    let b := arcCoordinate i x
    change (if |b| ≤ w then f b else 0) = C b
    by_cases h : |b| ≤ w
    · simp [C, h, abs_le.mp h]
    · simp [C, h, show b ∉ Set.Icc (-w) w from fun hb => h (abs_le.mpr hb)]
  rw [heq, integral_sub_right_eq_self (μ := haarAddCircle) g (arcCenter i : AddCircle (1 : ℝ)),
    haarAddCircle_integral_eq_interval g (-1 / 2)]
  have heqI : (∫ b : ℝ in (-1 / 2 : ℝ)..(-1 / 2 + 1), g (b : AddCircle (1 : ℝ))) =
      ∫ b : ℝ in (-1 / 2 : ℝ)..(-1 / 2 + 1), C b := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with b hb
    rw [Set.uIoc_of_le (by norm_num)] at hb
    exact AddCircle.liftIoc_coe_apply hb
  rw [heqI, intervalIntegral.integral_of_le (by norm_num),
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le (by linarith)]
  have hsub : Set.Icc (-w) w ⊆ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    fun b hb => ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [Set.inter_eq_left.mpr hsub]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

theorem integral_arcCoordinate_indicator_real (i : ℕ × ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 1 / 2)
    (f : ℝ → ℝ) :
    (∫ x, (if |arcCoordinate i x| ≤ w then f (arcCoordinate i x) else 0) ∂haarAddCircle) =
      ∫ b : ℝ in (-w)..w, f b := by
  have h := congrArg Complex.re
    (integral_arcCoordinate_indicator_complex i hw0 hw (fun b => (f b : ℂ)))
  have hite (x : AddCircle (1 : ℝ)) :
      (if |arcCoordinate i x| ≤ w then (f (arcCoordinate i x) : ℂ) else 0) =
        (((if |arcCoordinate i x| ≤ w then f (arcCoordinate i x) else 0) : ℝ) : ℂ) := by
    split_ifs <;> simp
  simp_rw [hite] at h
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

theorem fourier_nat_coe_eq (k : ℕ) (t : ℝ) :
    fourier (k : ℤ) (t : AddCircle (1 : ℝ)) =
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1; push_cast; ring

theorem fourier_sub_eq (k : ℤ) (a b : AddCircle (1 : ℝ)) :
    fourier k (a - b) = fourier k a * fourier (-k) b := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, zsmul_add, toCircle_add,
    Circle.coe_mul, zsmul_neg, neg_smul]

noncomputable def kernelK (N B : ℕ) (u : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Ioc B N, ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * fourier (k : ℤ) u

theorem kernelK_continuous (N B : ℕ) : Continuous (kernelK N B) := by
  unfold kernelK
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (fourier (k : ℤ)).continuous)

theorem kernelK_conv_eq_sum {N B : ℕ} {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g haarAddCircle) (t : ℝ) :
    (∫ u, g u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle) =
      ∑ k ∈ Ioc B N, ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        fourierCoeff g (k : ℤ) * fourier (k : ℤ) (t : AddCircle (1 : ℝ)) := by
  have hexp (u : AddCircle (1 : ℝ)) :
      g u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) =
        ∑ k ∈ Ioc B N, (((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          fourier (k : ℤ) (t : AddCircle (1 : ℝ))) * (fourier (-k : ℤ) u * g u) := by
    unfold kernelK
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [fourier_sub_eq]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul]
    have hcoeff : (∫ u, fourier (-k : ℤ) u * g u ∂haarAddCircle) = fourierCoeff g (k : ℤ) := by
      simp [fourierCoeff, smul_eq_mul]
    rw [hcoeff]; ring
  · intro k _
    apply Integrable.const_mul
    exact hg.bdd_mul (fourier (-k : ℤ)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by rw [fourier_apply, Circle.norm_coe]))

theorem kernelK_conv_mangoldt_eq {N B : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∫ u, positiveFrequencySeries (mangoldtWeight (N : ℝ)) u *
        kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle) =
      windowWeightedSum B N ArithmeticFunction.vonMangoldt t := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsum := mangoldtWeight_summable hN1
  have hcont := series_continuous hsum
  have hint : Integrable (positiveFrequencySeries (mangoldtWeight (N : ℝ))) haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [kernelK_conv_eq_sum hint t]
  unfold windowWeightedSum
  apply sum_congr rfl
  intro k _
  rw [series_coefficient_nat hsum k, fourier_nat_coe_eq]
  unfold mangoldtWeight
  have hexp : ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
      ((Real.exp (-(k : ℝ) / (N : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hreord : ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
      ((ArithmeticFunction.vonMangoldt k : ℂ) * ((Real.exp (-(k : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
      (ArithmeticFunction.vonMangoldt k : ℂ) *
        (((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * ((Real.exp (-(k : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by ring
  rw [Complex.ofReal_mul, hreord, hexp, mul_one]

theorem fourier_finset_L2 (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in Set.Ioc (0 : ℝ) 1, ‖∑ k ∈ S, c k * fourier (k : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hcircle : (∫ t in Set.Ioc (0 : ℝ) 1, ‖∑ k ∈ S, c k * fourier (k : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ u : AddCircle (1 : ℝ), ‖∑ k ∈ S, c k * fourier (k : ℤ) u‖ ^ 2 ∂haarAddCircle := by
    rw [haarAddCircle_integral_real_eq_interval _ 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hcircle]
  have hnorm_sq (u : AddCircle (1 : ℝ)) :
      ((‖∑ k ∈ S, c k * fourier (k : ℤ) u‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ j ∈ S, c k * conj (c j) * fourier ((k : ℤ) - (j : ℤ)) u := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro j _
    have hfmul : fourier (k : ℤ) u * conj (fourier (j : ℤ) u) = fourier ((k : ℤ) - (j : ℤ)) u := by
      have hadd : fourier (k : ℤ) u = fourier ((k : ℤ) - (j : ℤ)) u * fourier (j : ℤ) u := by
        rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul, ← toCircle_add,
          ← add_smul, sub_add_cancel]
      have hunit : fourier (j : ℤ) u * conj (fourier (j : ℤ) u) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, fourier_apply, Circle.norm_coe]; norm_num
      calc
        fourier (k : ℤ) u * conj (fourier (j : ℤ) u)
            = fourier ((k : ℤ) - (j : ℤ)) u * (fourier (j : ℤ) u * conj (fourier (j : ℤ) u)) := by
              rw [hadd]; ring
        _ = fourier ((k : ℤ) - (j : ℤ)) u := by rw [hunit, mul_one]
    rw [map_mul]
    calc
      c k * fourier (k : ℤ) u * (conj (c j) * conj (fourier (j : ℤ) u))
          = c k * conj (c j) * (fourier (k : ℤ) u * conj (fourier (j : ℤ) u)) := by ring
      _ = c k * conj (c j) * fourier ((k : ℤ) - (j : ℤ)) u := by rw [hfmul]
  have hC : (∫ u : AddCircle (1 : ℝ), ((‖∑ k ∈ S, c k * fourier (k : ℤ) u‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle) =
      ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm_sq]
    rw [integral_finsetSum]
    · apply sum_congr rfl; intro k hk
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single k]
        · simp only [sub_self, fourier_zero, mul_one, integral_const, Measure.real,
            measure_univ, ENNReal.toReal_one, one_smul]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro j _ hjk
          rw [integral_const_mul]
          have hne : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
          have hzero : (∫ u : AddCircle (1 : ℝ), fourier ((k : ℤ) - (j : ℤ)) u ∂haarAddCircle) = 0 := by
            let m : ℤ := (k : ℤ) - (j : ℤ)
            let a : AddCircle (1 : ℝ) := ((1 / (2 * (m : ℝ)) : ℝ) : AddCircle (1 : ℝ))
            have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
            have hfa : fourier (-m) a = -1 := by
              change fourier (-m) ((1 / (2 * (m : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = -1
              rw [fourier_coe_apply]
              trans Complex.exp (-((Real.pi : ℂ) * Complex.I))
              · congr 1; push_cast; field_simp [hmC]
              · rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
            have hshift : (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle) =
                (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle) * (-1) := by
              calc
                (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle)
                    = ∫ u : AddCircle (1 : ℝ), fourier m (u - a) ∂haarAddCircle :=
                      (integral_sub_right_eq_self (μ := haarAddCircle) (fourier m) a).symm
                _ = ∫ u : AddCircle (1 : ℝ), fourier m u * fourier (-m) a ∂haarAddCircle := by
                      simp_rw [fourier_sub_eq]
                _ = (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle) * fourier (-m) a :=
                      integral_mul_const _ _
                _ = (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle) * (-1) := by rw [hfa]
            have h2 : (2 : ℂ) * (∫ u : AddCircle (1 : ℝ), fourier m u ∂haarAddCircle) = 0 := by
              linear_combination hshift
            exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
          rw [hzero, mul_zero]
        · intro hk'; exact False.elim (hk' hk)
      · intro j _
        exact (continuous_const.mul (fourier ((k : ℤ) - (j : ℤ))).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro k _
      have hcont : Continuous (fun u : AddCircle (1 : ℝ) =>
          ∑ j ∈ S, c k * conj (c j) * fourier ((k : ℤ) - (j : ℤ)) u) :=
        continuous_finsetSum S (fun j _ =>
          continuous_const.mul (fourier ((k : ℤ) - (j : ℤ))).continuous)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := congrArg Complex.re hC
  rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
  simpa only [Complex.ofReal_re] using hre

theorem kernelK_conv_L2_le {N B : ℕ} (hN : 1 ≤ N) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MemLp g 2 haarAddCircle) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
        ‖∫ u, g u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle‖ ^ 2) ≤
      Real.exp 2 * ∫ u, ‖g u‖ ^ 2 ∂haarAddCircle := by
  have hint : Integrable g haarAddCircle := memLp_one_iff_integrable.mp (hg.mono_exponent one_le_two)
  have hcongr (t : ℝ) :
      (∫ u, g u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle) =
        ∑ k ∈ Ioc B N, (((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * fourierCoeff g (k : ℤ)) *
          fourier (k : ℤ) (t : AddCircle (1 : ℝ)) :=
    kernelK_conv_eq_sum hint t
  simp_rw [hcongr]
  rw [fourier_finset_L2]
  have hterm (k : ℕ) (hk : k ∈ Ioc B N) :
      ‖((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * fourierCoeff g (k : ℤ)‖ ^ 2 ≤
        Real.exp 2 * ‖fourierCoeff g (k : ℤ)‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hkn : (k : ℝ) / (N : ℝ) ≤ 1 := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      exact (div_le_one hNpos).mpr (by exact_mod_cast (mem_Ioc.mp hk).2)
    calc
      (Real.exp ((k : ℝ) / (N : ℝ))) ^ 2 = Real.exp (2 * ((k : ℝ) / (N : ℝ))) := by
        rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ k ∈ Ioc B N, Real.exp 2 * ‖fourierCoeff g (k : ℤ)‖ ^ 2 := sum_le_sum hterm
    _ = Real.exp 2 * ∑ k ∈ Ioc B N, ‖fourierCoeff g (k : ℤ)‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ Real.exp 2 * ∫ u, ‖g u‖ ^ 2 ∂haarAddCircle :=
      mul_le_mul_of_nonneg_left (nat_fourier_bessel (Ioc B N) g hg) (Real.exp_pos _).le

theorem kernelK_norm_le_triv {N B : ℕ} (hN : 1 ≤ N) (u : AddCircle (1 : ℝ)) :
    ‖kernelK N B u‖ ≤ Real.exp 1 * (N : ℝ) := by
  unfold kernelK
  refine (norm_sum_le _ _).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    ∑ k ∈ Ioc B N, ‖((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * fourier (k : ℤ) u‖
        ≤ ∑ _k ∈ Ioc B N, Real.exp 1 := by
          apply sum_le_sum; intro k hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            fourier_apply, Circle.norm_coe, mul_one]
          exact Real.exp_le_exp.mpr ((div_le_one hNpos).mpr (by exact_mod_cast (mem_Ioc.mp hk).2))
    _ = ((Ioc B N).card : ℝ) * Real.exp 1 := by simp [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * Real.exp 1 := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hc : (Ioc B N).card ≤ N := by rw [Nat.card_Ioc]; omega
          exact_mod_cast hc
    _ = Real.exp 1 * (N : ℝ) := by ring

theorem kernelK_norm_le_inv {N B : ℕ} (hN : 1 ≤ N) (hBN : B ≤ N)
    {x : ℝ} (hx : |x| ≤ 1 / 2) (hx0 : x ≠ 0) :
    ‖kernelK N B (x : AddCircle (1 : ℝ))‖ ≤ 3 / |x| := by
  set c : ℝ := Real.exp (1 / (N : ℝ))
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  set r : ℂ := (c : ℂ) * fourier (1 : ℤ) (x : AddCircle (1 : ℝ))
  have hrpow (k : ℕ) : r ^ k =
      ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * fourier (k : ℤ) (x : AddCircle (1 : ℝ)) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 1
    · congr 1; ring
    · rw [fourier_nat_coe_eq, fourier_coe_apply, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hKeq : kernelK N B (x : AddCircle (1 : ℝ)) =
      r ^ (B + 1) * ∑ j ∈ range (N - B), r ^ j := by
    unfold kernelK
    rw [Finset.mul_sum]
    have hbij : Ioc B N = (range (N - B)).image (fun j => B + 1 + j) := by
      ext k; simp only [mem_Ioc, mem_image, mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - (B + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega)]
    apply sum_congr rfl
    intro j _
    rw [← pow_add, hrpow]
  have hden : 4 * |x| ≤ ‖r - 1‖ := by
    have hsin : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
      have h1 : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg x)
      have h2 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h3 := Real.mul_le_sin h1 h2
      have h4 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_ne_zero]
      have h5 : Real.sin (Real.pi * |x|) = |Real.sin (Real.pi * x)| := by
        by_cases hxpos : 0 ≤ x
        · rw [abs_of_nonneg hxpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le hxpos) (by nlinarith [Real.pi_pos, abs_le.mp hx]))]
        · push_neg at hxpos
          rw [abs_of_neg hxpos, mul_neg, Real.sin_neg]
          have hsin_nn : 0 ≤ Real.sin (-(Real.pi * x)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, abs_le.mp hx])
          have hsin_np : Real.sin (Real.pi * x) ≤ 0 := by
            have := Real.sin_neg (Real.pi * x)
            linarith
          rw [abs_of_nonpos hsin_np]
      linarith
    have hr_sq : 16 * |x| ^ 2 ≤ ‖r - 1‖ ^ 2 := by
      have hr_re : (r - 1).re = c * Real.cos (2 * Real.pi * x) - 1 := by
        unfold r
        rw [fourier_coe_apply]
        have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
            ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, harg, Complex.exp_ofReal_mul_I_re]
      have hr_im : (r - 1).im = c * Real.sin (2 * Real.pi * x) := by
        unfold r
        rw [fourier_coe_apply]
        have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
            ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, harg, Complex.exp_ofReal_mul_I_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr_re, hr_im]
      have hcs : Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hhalf : 1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
        have := Real.cos_two_mul (Real.pi * x)
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring]
        linarith
      have hid : (c * Real.cos (2 * Real.pi * x) - 1) * (c * Real.cos (2 * Real.pi * x) - 1) +
          (c * Real.sin (2 * Real.pi * x)) * (c * Real.sin (2 * Real.pi * x)) =
          (c - 1) ^ 2 + 4 * c * Real.sin (Real.pi * x) ^ 2 := by
        nlinarith [hcs, hhalf]
      rw [hid]
      have hsin_sq : 4 * |x| ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hsin 2
        rw [sq_abs] at this
        nlinarith
      nlinarith [sq_nonneg (c - 1), sq_nonneg (Real.sin (Real.pi * x))]
    have h4x : 0 ≤ 4 * |x| := by positivity
    nlinarith [norm_nonneg (r - 1)]
  have hrne : r ≠ 1 := by
    intro heq
    have hpos : 0 < 4 * |x| := mul_pos (by norm_num) (abs_pos.mpr hx0)
    rw [heq, sub_self, norm_zero] at hden
    linarith
  rw [hKeq, geom_sum_eq hrne, ← mul_div_assoc, norm_div, norm_mul]
  have hnum : ‖r ^ (B + 1)‖ * ‖r ^ (N - B) - 1‖ ≤ 12 := by
    have hrn (k : ℕ) : ‖r ^ k‖ = Real.exp ((k : ℝ) / (N : ℝ)) := by
      rw [hrpow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        fourier_apply, Circle.norm_coe, mul_one]
    have h1 : ‖r ^ (B + 1)‖ * ‖r ^ (N - B) - 1‖ ≤
        Real.exp (((B + 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.exp (((N - B : ℕ) : ℝ) / (N : ℝ)) + 1) := by
      rw [hrn (B + 1)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine (norm_sub_le _ _).trans ?_
      rw [hrn (N - B), norm_one]
    have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_cases hBeq : B = N
    · subst hBeq
      simp
    · have hBlt : B + 1 ≤ N := by omega
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hb1 : ((B + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hBlt)
      have ha1 : ((B + 1 : ℕ) : ℝ) / (N : ℝ) + ((N - B : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
        rw [← add_div, div_le_iff₀ hNpos]
        have : B + 1 + (N - B) ≤ 2 * N := by omega
        exact_mod_cast this
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have h3 : Real.exp (((B + 1 : ℕ) : ℝ) / (N : ℝ)) *
          (Real.exp (((N - B : ℕ) : ℝ) / (N : ℝ)) + 1) ≤ (Real.exp 1) ^ 2 + Real.exp 1 := by
        rw [mul_add, mul_one, ← Real.exp_add, ← he2]
        exact add_le_add (Real.exp_le_exp.mpr ha1) (Real.exp_le_exp.mpr hb1)
      have h12 : (Real.exp 1) ^ 2 + Real.exp 1 ≤ 12 := by nlinarith [Real.exp_pos 1]
      exact h1.trans (h3.trans h12)
  have h4x_pos : 0 < 4 * |x| := mul_pos (by norm_num) (abs_pos.mpr hx0)
  calc
    ‖r ^ (B + 1)‖ * ‖r ^ (N - B) - 1‖ / ‖r - 1‖
        ≤ 12 / (4 * |x|) := div_le_div₀ (by norm_num) hnum h4x_pos hden
    _ = 3 / |x| := by ring

theorem kernelK_L1_le {N B : ℕ} (hN : 2 ≤ N) (hBN : B ≤ N) :
    (∫ u, ‖kernelK N B u‖ ∂haarAddCircle) ≤ 6 + 6 * Real.log (N : ℝ) := by
  rw [haarAddCircle_integral_real_eq_interval _ (-1 / 2)]
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf]
  let f (x : ℝ) : ℝ := ‖kernelK N B (x : AddCircle (1 : ℝ))‖
  have hfcont : Continuous f := (kernelK_continuous N B).norm.comp (AddCircle.continuous_mk' 1)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsplit1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2), f x) =
      (∫ x in (-1 / 2 : ℝ)..(-(1 / (N : ℝ))), f x) +
      (∫ x in (-(1 / (N : ℝ)))..(1 / (N : ℝ)), f x) +
      (∫ x in (1 / (N : ℝ))..(1 / 2), f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hfcont.intervalIntegrable _ _)
      (hfcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hfcont.intervalIntegrable _ _)
      (hfcont.intervalIntegrable _ _)]
  rw [hsplit1]
  have hmid : (∫ x in (-(1 / (N : ℝ)))..(1 / (N : ℝ)), f x) ≤ 6 := by
    have hle : (∫ x in (-(1 / (N : ℝ)))..(1 / (N : ℝ)), f x) ≤
        ∫ _x in (-(1 / (N : ℝ)))..(1 / (N : ℝ)), Real.exp 1 * (N : ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [div_pos one_pos hNpos])
        (hfcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro x _
      exact kernelK_norm_le_triv (by omega) _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 : (1 / (N : ℝ) - -(1 / (N : ℝ))) * (Real.exp 1 * (N : ℝ)) = 2 * Real.exp 1 := by
      field_simp [hNpos.ne']; ring
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hpos_int : (∫ x in (1 / (N : ℝ))..(1 / 2), f x) ≤ 3 * Real.log (N : ℝ) := by
    have hcont_inv : ContinuousOn (fun x : ℝ => 3 / x) (Set.uIcc (1 / (N : ℝ)) (1 / 2)) := by
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le hinv_le] at hx
      dsimp only [id]
      linarith [hx.1, div_pos one_pos hNpos]
    have hle : (∫ x in (1 / (N : ℝ))..(1 / 2), f x) ≤ ∫ x in (1 / (N : ℝ))..(1 / 2), 3 / x := by
      apply intervalIntegral.integral_mono_on hinv_le (hfcont.intervalIntegrable _ _)
        hcont_inv.intervalIntegrable
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le (div_pos one_pos hNpos) hx.1
      have h := kernelK_norm_le_inv (by omega) hBN (abs_le.mpr ⟨by linarith, hx.2⟩) hxpos.ne'
      rwa [abs_of_pos hxpos] at h
    have hlog : (∫ x in (1 / (N : ℝ))..(1 / 2), (3 : ℝ) / x) =
        3 * (Real.log (1 / 2) - Real.log (1 / (N : ℝ))) := by
      simp_rw [show ∀ x : ℝ, (3 : ℝ) / x = 3 * x⁻¹ from fun x => div_eq_mul_inv 3 x]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (div_pos one_pos hNpos) (by norm_num),
        Real.log_div (by norm_num) (div_pos one_pos hNpos).ne']
    have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hlogN : -Real.log (1 / (N : ℝ)) = Real.log (N : ℝ) := by
      rw [one_div, Real.log_inv, neg_neg]
    linarith
  have hneg_int : (∫ x in (-1 / 2 : ℝ)..(-(1 / (N : ℝ))), f x) ≤ 3 * Real.log (N : ℝ) := by
    have hcont_inv : ContinuousOn (fun x : ℝ => 3 / (-x)) (Set.uIcc (-1 / 2 : ℝ) (-(1 / (N : ℝ)))) := by
      apply ContinuousOn.div continuousOn_const continuousOn_neg
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.2, div_pos one_pos hNpos]
    have hle : (∫ x in (-1 / 2 : ℝ)..(-(1 / (N : ℝ))), f x) ≤
        ∫ x in (-1 / 2 : ℝ)..(-(1 / (N : ℝ))), 3 / (-x) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hfcont.intervalIntegrable _ _)
        hcont_inv.intervalIntegrable
      intro x hx
      have hxneg : x < 0 := lt_of_le_of_lt hx.2 (neg_lt_zero.mpr (div_pos one_pos hNpos))
      have h := kernelK_norm_le_inv (by omega) hBN (abs_le.mpr ⟨by linarith [hx.1], by linarith⟩) hxneg.ne
      rwa [abs_of_neg hxneg] at h
    have hsub := intervalIntegral.integral_comp_neg (f := fun x : ℝ => 3 / x)
      (a := (-1 / 2 : ℝ)) (b := -(1 / (N : ℝ)))
    simp only [neg_neg] at hsub
    have hlog : (∫ x in (1 / (N : ℝ))..(1 / 2), (3 : ℝ) / x) ≤ 3 * Real.log (N : ℝ) := by
      simp_rw [show ∀ x : ℝ, (3 : ℝ) / x = 3 * x⁻¹ from fun x => div_eq_mul_inv 3 x]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (div_pos one_pos hNpos) (by norm_num),
        Real.log_div (by norm_num) (div_pos one_pos hNpos).ne']
      have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      have hlogN : -Real.log (1 / (N : ℝ)) = Real.log (N : ℝ) := by
        rw [one_div, Real.log_inv, neg_neg]
      linarith
    have hneg_eq : (∫ x in (-1 / 2 : ℝ)..(-(1 / (N : ℝ))), (3 : ℝ) / (-x)) =
        ∫ x in (1 / (N : ℝ))..(1 / 2), (3 : ℝ) / x := by
      convert hsub using 1; norm_num
    linarith
  linarith

theorem majorProfile_norm_le_inv_b {X : ℝ} (hX : 0 < X) {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : b ≠ 0) :
    ‖majorProfile X q b‖ ≤ 1 / ((q.totient : ℝ) * |b|) := by
  let z : ℂ := ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I
  have hzi : z.im = -(2 * Real.pi * b) := by simp [z, Complex.mul_re, Complex.mul_im]
  have hz2 : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hzi, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
    exact (le_mul_of_one_le_left (abs_nonneg b) (by linarith [Real.pi_gt_three])).trans h
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hbpos : 0 < |b| := abs_pos.mpr hb
  change ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) / z‖ ≤ _
  rw [norm_div, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.totient : ℝ)) / |b| :=
      div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (norm_moebius_le q) hφ.le) hbpos hz2
    _ = 1 / ((q.totient : ℝ) * |b|) := by rw [div_div]

theorem majorProfile_norm_le_X {X : ℝ} (hX : 0 < X) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖majorProfile X q b‖ ≤ X / (q.totient : ℝ) := by
  let z : ℂ := ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I
  have hzr : z.re = X⁻¹ := by simp [z, Complex.mul_re, Complex.mul_im]
  have hz1 : X⁻¹ ≤ ‖z‖ := hzr ▸ Complex.re_le_norm z
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  change ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) / z‖ ≤ _
  rw [norm_div, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.totient : ℝ)) / X⁻¹ :=
      div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (norm_moebius_le q) hφ.le)
        (inv_pos.mpr hX) hz1
    _ = X / (q.totient : ℝ) := by field_simp [hX.ne', hφ.ne']

theorem majorProfile_L1_core {X K : ℝ} (hX : 1 ≤ X) (hK : 1 ≤ K) {q : ℕ} (hq : 0 < q) :
    (∫ b : ℝ in (-(K / X))..(K / X), ‖majorProfile X q b‖) ≤
      (2 + 2 * Real.log K) / (q.totient : ℝ) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hfcont : Continuous (fun b => ‖majorProfile X q b‖) := (majorProfile_continuous hXpos q).norm
  have h1K : 1 / X ≤ K / X := div_le_div_of_nonneg_right hK hXpos.le
  have hsplit : (∫ b in (-(K / X))..(K / X), ‖majorProfile X q b‖) =
      (∫ b in (-(K / X))..(-(1 / X)), ‖majorProfile X q b‖) +
      (∫ b in (-(1 / X))..(1 / X), ‖majorProfile X q b‖) +
      (∫ b in (1 / X)..(K / X), ‖majorProfile X q b‖) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hfcont.intervalIntegrable _ _)
      (hfcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hfcont.intervalIntegrable _ _)
      (hfcont.intervalIntegrable _ _)]
  rw [hsplit]
  have hmid : (∫ b in (-(1 / X))..(1 / X), ‖majorProfile X q b‖) ≤ 2 / (q.totient : ℝ) := by
    have hle := intervalIntegral.integral_mono_on (a := -(1 / X)) (b := 1 / X)
      (by linarith [div_pos one_pos hXpos]) (hfcont.intervalIntegrable _ _)
      ((continuous_const : Continuous (fun _ : ℝ => X / (q.totient : ℝ))).intervalIntegrable (μ := volume) _ _)
      (fun b _ => majorProfile_norm_le_X hXpos hq b)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans_eq (by field_simp [hXpos.ne', hφ.ne']; ring)
  have hpos_int : (∫ b in (1 / X)..(K / X), ‖majorProfile X q b‖) ≤ Real.log K / (q.totient : ℝ) := by
    have hcont_inv : ContinuousOn (fun b : ℝ => (q.totient : ℝ)⁻¹ * b⁻¹) (Set.uIcc (1 / X) (K / X)) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro b hb; rw [Set.uIcc_of_le h1K] at hb; dsimp only [id]; linarith [hb.1, div_pos one_pos hXpos]
    have hle := intervalIntegral.integral_mono_on h1K (hfcont.intervalIntegrable _ _)
      (hcont_inv.intervalIntegrable (μ := volume)) (fun b hb => by
        have hbpos : 0 < b := lt_of_lt_of_le (div_pos one_pos hXpos) hb.1
        have h := majorProfile_norm_le_inv_b hXpos hq hbpos.ne'
        rw [abs_of_pos hbpos] at h
        exact h.trans_eq (by field_simp [hφ.ne', hbpos.ne']))
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (div_pos one_pos hXpos) (div_pos (zero_lt_one.trans_le hK) hXpos)] at hle
    have hdiv : (K / X) / (1 / X) = K := by field_simp [hXpos.ne']
    rw [hdiv] at hle
    exact hle.trans_eq (by field_simp [hφ.ne'])
  have hneg_int : (∫ b in (-(K / X))..(-(1 / X)), ‖majorProfile X q b‖) ≤ Real.log K / (q.totient : ℝ) := by
    have hcont_inv : ContinuousOn (fun b : ℝ => (q.totient : ℝ)⁻¹ * (-b)⁻¹)
        (Set.uIcc (-(K / X)) (-(1 / X))) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_neg
      intro b hb; rw [Set.uIcc_of_le (by linarith)] at hb; linarith [hb.2, div_pos one_pos hXpos]
    have hle := intervalIntegral.integral_mono_on (by linarith) (hfcont.intervalIntegrable _ _)
      (hcont_inv.intervalIntegrable (μ := volume)) (fun b hb => by
        have hbneg : b < 0 := lt_of_le_of_lt hb.2 (neg_lt_zero.mpr (div_pos one_pos hXpos))
        have h := majorProfile_norm_le_inv_b hXpos hq hbneg.ne
        rw [abs_of_neg hbneg] at h
        exact h.trans_eq (by field_simp [hφ.ne', neg_ne_zero.mpr hbneg.ne]))
    have hsub := intervalIntegral.integral_comp_neg (f := fun b : ℝ => (q.totient : ℝ)⁻¹ * b⁻¹)
      (a := -(K / X)) (b := -(1 / X))
    simp only [neg_neg] at hsub
    rw [hsub, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (div_pos one_pos hXpos) (div_pos (zero_lt_one.trans_le hK) hXpos)] at hle
    have hdiv : (K / X) / (1 / X) = K := by field_simp [hXpos.ne']
    rw [hdiv] at hle
    exact hle.trans_eq (by field_simp [hφ.ne'])
  have : 2 / (q.totient : ℝ) + Real.log K / (q.totient : ℝ) + Real.log K / (q.totient : ℝ) =
      (2 + 2 * Real.log K) / (q.totient : ℝ) := by ring
  linarith

theorem integral_inv_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    have h1 : HasDerivAt (-fun y : ℝ => y⁻¹) (x ^ 2)⁻¹ x := by
      simpa [neg_neg] using (hasDerivAt_inv hx0).neg
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro x hx; rw [Set.uIcc_of_le hab] at hx
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

theorem majorProfile_L2_tail {X K w : ℝ} (hX : 0 < X) (hK : 0 < K) (hw : 0 ≤ w) {q : ℕ} (hq : 0 < q) :
    (∫ b : ℝ in (-w)..w, (if |b| ≤ K / X then (0 : ℝ) else ‖majorProfile X q b‖ ^ 2)) ≤
      2 * X / ((q.totient : ℝ) ^ 2 * K) := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hKX : 0 < K / X := div_pos hK hX
  by_cases hwk : w ≤ K / X
  · have hzero : (∫ b : ℝ in (-w)..w, (if |b| ≤ K / X then (0 : ℝ) else ‖majorProfile X q b‖ ^ 2)) = 0 := by
      have h1 : ∀ b ∈ Set.uIcc (-w) w,
          (if |b| ≤ K / X then (0 : ℝ) else ‖majorProfile X q b‖ ^ 2) = 0 := by
        intro b hb
        rw [Set.uIcc_of_le (by linarith)] at hb
        have : |b| ≤ K / X := (abs_le.mpr hb).trans hwk
        simp [this]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
    rw [hzero]; positivity
  · push_neg at hwk
    let g (b : ℝ) : ℝ := if |b| ≤ K / X then 0 else ‖majorProfile X q b‖ ^ 2
    have hcontM : Continuous (fun b => ‖majorProfile X q b‖ ^ 2) := (majorProfile_continuous hX q).norm.pow 2
    have hg_int (a c : ℝ) : IntervalIntegrable g volume a c := by
      have hmeas : Measurable g :=
        Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
          measurable_const hcontM.measurable
      exact IntervalIntegrable.mono_fun'
        ((continuous_const : Continuous (fun _ : ℝ => (X / (q.totient : ℝ)) ^ 2)).intervalIntegrable a c)
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun b => by
          dsimp only [g]
          split_ifs
          · simp; positivity
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (majorProfile_norm_le_X hX hq b) 2))
    have hsplit : (∫ b in (-w)..w, g b) =
        (∫ b in (-w)..(-(K / X)), g b) + (∫ b in (-(K / X))..(K / X), g b) +
        (∫ b in (K / X)..w, g b) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _),
        intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)]
    rw [hsplit]
    have hmid : (∫ b in (-(K / X))..(K / X), g b) = 0 := by
      have h1 : ∀ b ∈ Set.uIcc (-(K / X)) (K / X), g b = 0 := by
        intro b hb
        rw [Set.uIcc_of_le (by linarith)] at hb
        simp [g, abs_le.mpr hb]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
    have hpos_int : (∫ b in (K / X)..w, g b) ≤ X / ((q.totient : ℝ) ^ 2 * K) := by
      have hcont_inv : ContinuousOn (fun b : ℝ => ((q.totient : ℝ) ^ 2)⁻¹ * (b ^ 2)⁻¹)
          (Set.uIcc (K / X) w) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
        intro b hb; rw [Set.uIcc_of_le hwk.le] at hb
        exact pow_ne_zero 2 (lt_of_lt_of_le hKX hb.1).ne'
      have hle := intervalIntegral.integral_mono_on hwk.le (hg_int _ _)
        hcont_inv.intervalIntegrable (fun b hb => by
          have hbpos : 0 < b := lt_of_lt_of_le hKX hb.1
          unfold g; split_ifs
          · positivity
          · have h := pow_le_pow_left₀ (norm_nonneg _) (majorProfile_norm_le_inv_b hX hq hbpos.ne') 2
            rw [abs_of_pos hbpos] at h
            exact h.trans_eq (by field_simp [hφ.ne', hbpos.ne']))
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_pos hKX hwk.le] at hle
      have h1 : ((q.totient : ℝ) ^ 2)⁻¹ * ((K / X)⁻¹ - w⁻¹) ≤ X / ((q.totient : ℝ) ^ 2 * K) := by
        have hwpos : 0 ≤ w⁻¹ := inv_nonneg.mpr hw
        have : (K / X)⁻¹ - w⁻¹ ≤ (K / X)⁻¹ := by linarith
        calc
          ((q.totient : ℝ) ^ 2)⁻¹ * ((K / X)⁻¹ - w⁻¹)
              ≤ ((q.totient : ℝ) ^ 2)⁻¹ * (K / X)⁻¹ :=
                mul_le_mul_of_nonneg_left this (by positivity)
          _ = X / ((q.totient : ℝ) ^ 2 * K) := by field_simp [hφ.ne', hK.ne', hX.ne']
      exact hle.trans h1
    have hneg_int : (∫ b in (-w)..(-(K / X)), g b) ≤ X / ((q.totient : ℝ) ^ 2 * K) := by
      have hcont_inv : ContinuousOn (fun b : ℝ => ((q.totient : ℝ) ^ 2)⁻¹ * ((-b) ^ 2)⁻¹)
          (Set.uIcc (-w) (-(K / X))) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.inv₀ (continuousOn_neg.pow 2)
        intro b hb; rw [Set.uIcc_of_le (by linarith)] at hb
        exact pow_ne_zero 2 (by linarith [hb.2, hKX])
      have hle := intervalIntegral.integral_mono_on (by linarith) (hg_int _ _)
        hcont_inv.intervalIntegrable (fun b hb => by
          have hbneg : b < 0 := lt_of_le_of_lt hb.2 (neg_lt_zero.mpr hKX)
          unfold g; split_ifs
          · positivity
          · have h := pow_le_pow_left₀ (norm_nonneg _) (majorProfile_norm_le_inv_b hX hq hbneg.ne) 2
            rw [abs_of_neg hbneg] at h
            exact h.trans_eq (by field_simp [hφ.ne', neg_ne_zero.mpr hbneg.ne]))
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun b : ℝ => ((q.totient : ℝ) ^ 2)⁻¹ * (b ^ 2)⁻¹) (a := -w) (b := -(K / X))
      simp only [neg_neg] at hsub
      rw [hsub, intervalIntegral.integral_const_mul, integral_inv_sq_pos hKX hwk.le] at hle
      have h1 : ((q.totient : ℝ) ^ 2)⁻¹ * ((K / X)⁻¹ - w⁻¹) ≤ X / ((q.totient : ℝ) ^ 2 * K) := by
        have hwpos : 0 ≤ w⁻¹ := inv_nonneg.mpr hw
        calc
          ((q.totient : ℝ) ^ 2)⁻¹ * ((K / X)⁻¹ - w⁻¹)
              ≤ ((q.totient : ℝ) ^ 2)⁻¹ * (K / X)⁻¹ :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = X / ((q.totient : ℝ) ^ 2 * K) := by field_simp [hφ.ne', hK.ne', hX.ne']
      exact hle.trans h1
    rw [hmid]
    linarith [show X / ((q.totient : ℝ) ^ 2 * K) + 0 + X / ((q.totient : ℝ) ^ 2 * K) =
      2 * X / ((q.totient : ℝ) ^ 2 * K) by ring]

theorem sum_inv_totient_le {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Q : ℕ} {X : ℝ}, 1 ≤ X → (Q : ℝ) ≤ X →
      (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) ≤ D * X ^ η := by
  let e := η / 2
  have he : 0 < e := half_pos hη
  obtain ⟨C, hC, H⟩ := totient_ratio_bound he
  let w := fun q : ℕ => (q : ℝ) ^ (-1 - e)
  have hw : Summable w := Real.summable_nat_rpow.mpr (by linarith [he])
  have hw0 (q : ℕ) : 0 ≤ w q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : 0 ≤ ∑' q, w q := tsum_nonneg hw0
  refine ⟨C * ((∑' q, w q) + 1), by positivity, ?_⟩
  intro Q X hx hQ
  have hb (q : ℕ) (hq : q ∈ Icc 1 Q) : (q.totient : ℝ)⁻¹ ≤ (C * X ^ η) * w q := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq0
    have hqx : (q : ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ
    have hφ := H q hq0
    have hd : (q.totient : ℝ)⁻¹ ≤ C * (q : ℝ) ^ e / q := by
      apply (le_div_iff₀ hqr).mpr
      simpa only [div_eq_mul_inv, mul_comm (q : ℝ)] using hφ
    have hi : C * (q : ℝ) ^ e / q = C * (q : ℝ) ^ η * w q := by
      dsimp [w]
      rw [mul_assoc, ← Real.rpow_add hqr, mul_div_assoc, ← Real.rpow_sub_one hqr.ne']
      congr 2; dsimp [e]; ring
    rw [hi] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqr.le hqx hη.le) hC.le) (hw0 _))
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (C * X ^ η) * w q := sum_le_sum hb
    _ = (C * X ^ η) * (∑ q ∈ Icc 1 Q, w q) := (Finset.mul_sum ..).symm
    _ ≤ (C * X ^ η) * ((∑' q, w q) + 1) := mul_le_mul_of_nonneg_left
      ((hw.sum_le_tsum _ (fun i _ => hw0 i)).trans (by linarith)) (by positivity)
    _ = _ := by ring

theorem circle_shift_dist_ge {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb1 : |b| ≤ |a| / 2) (hb2 : |b| ≤ 1 / 8) :
    let x : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) ((a - b : ℝ) : AddCircle (1 : ℝ)) : ℝ)
    |x| ≤ 1 / 2 ∧ |a| / 2 ≤ |x| ∧ (x : AddCircle (1 : ℝ)) = ((a - b : ℝ) : AddCircle (1 : ℝ)) := by
  dsimp only
  set x : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) ((a - b : ℝ) : AddCircle (1 : ℝ)) : ℝ)
  have hxIoc : x ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) _).2
  have hxabs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hxIoc.1], by linarith [hxIoc.2]⟩
  have hxcoe : (x : AddCircle (1 : ℝ)) = ((a - b : ℝ) : AddCircle (1 : ℝ)) := by
    simp [x]
  refine ⟨hxabs, ?_, hxcoe⟩
  have hsub0 : (((x - (a - b) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    rw [AddCircle.coe_sub, hxcoe, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub0
  obtain ⟨k, hk⟩ := hsub0
  simp only [zsmul_eq_mul, mul_one] at hk
  have hx_eq : x = a - b + (k : ℝ) := by linarith
  have hab : |a - b| ≤ 5 / 8 := by
    have := abs_sub a b; linarith [abs_le.mp ha, abs_le.mp hb2]
  have hk_lt : |(k : ℝ)| < 2 := by
    have : |(k : ℝ)| = |x - (a - b)| := by rw [hk]
    rw [this]
    exact (abs_sub x (a - b)).trans_lt (by linarith)
  have hkZ : |k| < 2 := by exact_mod_cast hk_lt
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by rw [abs_lt] at hkZ; omega
  rcases hcases with rfl | rfl | rfl
  · have hle : x ≤ -3 / 8 := by
      have := (abs_le.mp ha).2; have := (abs_le.mp hb2).1; push_cast at hx_eq; linarith
    have : 3 / 8 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
    linarith
  · push_cast at hx_eq
    rw [hx_eq, add_zero]
    have h1 := abs_sub_abs_le_abs_sub a b
    linarith
  · have hge : 3 / 8 ≤ x := by
      have := (abs_le.mp ha).1; have := (abs_le.mp hb2).2; push_cast at hx_eq; linarith
    have : 3 / 8 ≤ |x| := by rw [abs_of_pos (by linarith)]; linarith
    linarith

theorem arcCoordinate_gt_vaughan {N Q : ℕ} {P : ℝ} {t : ℝ} {i : ℕ × ℕ}
    (ht : t ∉ vaughanMajor N P) (hi : i ∈ majorArcIndices Q) (hqp : (i.1 : ℝ) ≤ P) :
    P / ((i.1 : ℝ) * (N : ℝ)) < |arcCoordinate i (t : AddCircle (1 : ℝ))| := by
  obtain ⟨hq, _, _, hcop⟩ := mem_majorArcIndices.mp hi
  by_contra! hle
  apply ht
  have hlift := lift_arcCoordinate i (t : AddCircle (1 : ℝ))
  have hsub : (((arcCoordinate i (t : AddCircle (1 : ℝ)) + arcCenter i - t : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    rw [AddCircle.coe_sub, hlift, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  simp only [zsmul_eq_mul, mul_one] at hk
  refine ⟨i.1, (i.2 : ℤ) - k * (i.1 : ℤ), hq, hqp, ?_, ?_⟩
  · have hc1 : IsCoprime (i.2 : ℤ) (i.1 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨u, v, huv⟩ := hc1
    exact ⟨u, v + u * k, by linear_combination huv⟩
  · have hqR : (i.1 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hdiff : t - (((i.2 : ℤ) - k * (i.1 : ℤ) : ℤ) : ℝ) / (i.1 : ℝ) =
        arcCoordinate i (t : AddCircle (1 : ℝ)) := by
      unfold arcCenter at hk
      push_cast
      field_simp [hqR]
      have : (arcCoordinate i (t : AddCircle (1 : ℝ)) + (i.2 : ℝ) / (i.1 : ℝ) - t) * (i.1 : ℝ) =
          (k : ℝ) * (i.1 : ℝ) := by rw [hk]
      field_simp [hqR] at this
      linarith
    rw [hdiff]
    exact hle

theorem midLen_sharp_log_lower_eventually :
    ∀ᶠ N : ℕ in atTop,
      (9998 / 10000 : ℝ) * (Real.log (N : ℝ) / Real.log 2) ≤ (midLen N : ℝ) := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl2
  filter_upwards [midLen_gap_div_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10000 by norm_num)),
    hlog.eventually_ge_atTop (20000 : ℝ), eventually_ge_atTop (4 : ℕ)] with N hgap hLbig hN
  have hLpos : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have hLR : (0 : ℝ) < Nat.log 2 N := by exact_mod_cast hLpos
  have hbd := natLog_real_bounds (N := N) (by omega)
  have hsub : ((Nat.log 2 N - midLen N : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) * (Nat.log 2 N : ℝ) :=
    (div_le_iff₀ hLR).mp hgap.le
  rw [Nat.cast_sub (midLen_le_log N)] at hsub
  have hmid : (9999 / 10000 : ℝ) * (Nat.log 2 N : ℝ) ≤ (midLen N : ℝ) := by linarith
  linarith [hbd.1]

theorem grhOrbitBody_bad_volume_pow :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      volume (Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody (midLen N))ᶜ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(5004 / 10000 : ℝ))) := by
  obtain ⟨C, hC, hVol⟩ := grhOrbitBody_bad_volume
  refine ⟨C, hC, ?_⟩
  filter_upwards [midLen_sharp_log_lower_eventually, midLen_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with N hM hLpos hN
  refine (hVol (midLen N) hLpos).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  have hl2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl2lt : Real.log (2 : ℝ) < 69315 / 100000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h1 : (5004 / 10000 : ℝ) * Real.log (N : ℝ) ≤ (347 / 1000 : ℝ) * (midLen N : ℝ) := by
    have hmul : (347 / 1000 : ℝ) * ((9998 / 10000 : ℝ) * (Real.log (N : ℝ) / Real.log 2)) ≤
        (347 / 1000 : ℝ) * (midLen N : ℝ) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    have hcoeff : (5004 / 10000 : ℝ) * Real.log 2 ≤ (347 / 1000 : ℝ) * (9998 / 10000 : ℝ) := by
      nlinarith
    have h2 : (5004 / 10000 : ℝ) * Real.log (N : ℝ) ≤
        (347 / 1000 : ℝ) * ((9998 / 10000 : ℝ) * (Real.log (N : ℝ) / Real.log 2)) := by
      rw [show (347 / 1000 : ℝ) * ((9998 / 10000 : ℝ) * (Real.log (N : ℝ) / Real.log 2)) =
          ((347 / 1000 : ℝ) * (9998 / 10000 : ℝ) * Real.log (N : ℝ)) / Real.log 2 by ring]
      rw [le_div_iff₀ hl2pos]
      nlinarith
    exact h2.trans hmul
  linarith

private theorem conv_Vcore_pointwise_bound {N B Q : ℕ} {η C_phi : ℝ}
    (hN100 : 100000 ≤ N) (hBN : B ≤ N)
    (hSW1 : (stableWidthParameter N : ℝ) < (N : ℝ))
    (hSW2 : 18 * (stableWidthParameter N : ℝ) ^ 2 < (N : ℝ))
    (hKbig : 100 ≤ (N : ℝ) ^ (1 / 100 : ℝ))
    (hQ_pos : 0 < Q) (hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ)) (hQx : (Q : ℝ) ≤ (N : ℝ))
    (hN4 : (10 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hN14_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ))
    (hN12_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ))
    (hη : 0 < η) (hC_phi : 0 < C_phi)
    (Hphi : ∀ q : ℕ, 0 < q → (q : ℝ) / (q.totient : ℝ) ≤ C_phi * (q : ℝ) ^ η)
    (hLog_rpow : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η)
    {t : ℝ} (htI : t ∈ Set.Ioc (0 : ℝ) 1) (htM : t ∉ stableMajorSet N) :
    let K : ℝ := (N : ℝ) ^ (1 / 100 : ℝ)
    let W_core : ℕ → ℝ → ℂ := fun q b => if |b| ≤ K / (N : ℝ) then majorProfile (N : ℝ) q b else 0
    ‖∫ u, arcModel (N : ℝ) (Q : ℝ) Q W_core u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle‖ ≤
      ((6 * (2 + 1 / η)) * (12 * C_phi + 32)) * (N : ℝ) ^ (3 / 4 + 2 * η) := by
  intro K W_core
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_eta_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
  let Pst : ℝ := (stableWidthParameter N : ℝ)
  have hPst_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (4135 / 10000 : ℝ) ≤ Pst := by
    unfold Pst stableWidthParameter
    have h1 := Nat.sub_one_lt_floor ((N : ℝ) ^ (4135 / 10000 : ℝ))
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (4135 / 10000 : ℝ) := by
      calc (2 : ℝ) ≤ (10 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hN4
        _ ≤ (N : ℝ) ^ (4135 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith only [h1, h2]
  have hnotV : t ∉ vaughanMajor N (Pst / 3) := by
    intro hv
    apply htM
    exact inner_vaughanMajor_subset_stable (by omega) (Nat.cast_nonneg _)
      (by nlinarith only [hSW2, hSW1]) (by nlinarith only [hSW2]) htI.1.le hv
  have hPst3_gt_Q : (Q : ℝ) ≤ Pst / 3 := by
    have h1 : (N : ℝ) ^ (1635 / 10000 : ℝ) ≥ 100 :=
      hKbig.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have h2 : (N : ℝ) ^ (4135 / 10000 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1635 / 10000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    nlinarith only [hQ_le, hPst_ge, h1, h2, Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]
  have hK_le_eighth : K / (N : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hNpos]
    have hKN : K ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hN12_ge : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith only [hN4, hN14_sq]
    nlinarith only [hKN, hN12_ge, hN12_sq]
  have hsum_core : (∫ u, arcModel (N : ℝ) (Q : ℝ) Q W_core u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle) =
      ∑ i ∈ majorArcIndices Q, ∫ u, arcTerm (N : ℝ) (Q : ℝ) W_core i u *
        kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle := by
    unfold arcModel
    simp_rw [Finset.sum_mul]
    apply integral_finsetSum
    intro i hi
    have hc := measurable_arcCoordinate i
    have hcont := majorProfile_continuous hNpos i.1
    have hmeas : Measurable (arcTerm (N : ℝ) (Q : ℝ) W_core i) :=
      Measurable.ite (measurableSet_le hc.abs measurable_const)
        (Measurable.ite (measurableSet_le hc.abs measurable_const)
          (hcont.measurable.comp hc) measurable_const) measurable_const
    have hint1 : Integrable (arcTerm (N : ℝ) (Q : ℝ) W_core i) haarAddCircle :=
      memLp_one_iff_integrable.mp (MemLp.of_bound hmeas.aestronglyMeasurable
        ((N : ℝ) / (i.1.totient : ℝ)) (Filter.Eventually.of_forall (fun x => by
          unfold arcTerm W_core; split_ifs
          · exact majorProfile_norm_le_X hNpos (mem_majorArcIndices.mp hi).1 _
          · simp; positivity
          · simp; positivity)))
    exact hint1.mul_bdd
      ((kernelK_continuous N B).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => kernelK_norm_le_triv (by omega) _))
  rw [hsum_core]
  refine (norm_sum_le _ _).trans ?_
  have hterm_core (i : ℕ × ℕ) (hi : i ∈ majorArcIndices Q) :
      ‖∫ u, arcTerm (N : ℝ) (Q : ℝ) W_core i u *
          kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle‖ ≤
        (6 * (2 + 2 * Real.log K)) / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) := by
    obtain ⟨hq, hqQ, _, _⟩ := mem_majorArcIndices.mp hi
    have hqP : (i.1 : ℝ) ≤ Pst / 3 := (by exact_mod_cast hqQ : (i.1 : ℝ) ≤ Q).trans hPst3_gt_Q
    have hdist_gt : (Pst / 3) / ((i.1 : ℝ) * (N : ℝ)) < |arcCoordinate i (t : AddCircle (1 : ℝ))| :=
      arcCoordinate_gt_vaughan hnotV hi hqP
    have h2K_le : 2 * (K / (N : ℝ)) ≤ |arcCoordinate i (t : AddCircle (1 : ℝ))| := by
      have h1 : 2 * K * (i.1 : ℝ) ≤ Pst / 3 := by
        have h15 : (N : ℝ) ^ (1535 / 10000 : ℝ) ≥ 100 :=
          hKbig.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
        have hprod : (N : ℝ) ^ (4135 / 10000 : ℝ) =
            K * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1535 / 10000 : ℝ) := by
          unfold K; rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
        have hiQ : (i.1 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
          (by exact_mod_cast hqQ : (i.1 : ℝ) ≤ Q).trans hQ_le
        have hKnn : 0 ≤ K := Real.rpow_nonneg hNpos.le _
        have h2Ki : 2 * K * (i.1 : ℝ) ≤ 4 * (K * (N : ℝ) ^ (1 / 4 : ℝ)) := by nlinarith only [hiQ, hKnn]
        have hP4 : 4 * (K * (N : ℝ) ^ (1 / 4 : ℝ)) ≤ Pst / 3 := by
          have hK14 : 0 ≤ K * (N : ℝ) ^ (1 / 4 : ℝ) := mul_nonneg hKnn (Real.rpow_nonneg hNpos.le _)
          nlinarith only [hPst_ge, h15, hprod, hK14]
        exact h2Ki.trans hP4
      have hqposR : (0 : ℝ) < i.1 := by exact_mod_cast hq
      have h2 : 2 * (K / (N : ℝ)) ≤ (Pst / 3) / ((i.1 : ℝ) * (N : ℝ)) := by
        have hdiv : 2 * (K / (N : ℝ)) = (2 * K * (i.1 : ℝ)) / ((i.1 : ℝ) * (N : ℝ)) := by
          field_simp [hqposR.ne', hNpos.ne']
        rw [hdiv]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      exact h2.trans hdist_gt.le
    have hdist_pos : 0 < |arcCoordinate i (t : AddCircle (1 : ℝ))| :=
      lt_of_lt_of_le (by positivity : 0 < 2 * (K / (N : ℝ))) h2K_le
    have hw0 : 0 ≤ min (K / (N : ℝ)) (arcWidth (N : ℝ) (Q : ℝ) i.1) :=
      le_min (by positivity) (by unfold arcWidth; positivity)
    have hwh : min (K / (N : ℝ)) (arcWidth (N : ℝ) (Q : ℝ) i.1) < 1 / 2 :=
      (min_le_left _ _).trans_lt (by linarith only [hK_le_eighth])
    set w := min (K / (N : ℝ)) (arcWidth (N : ℝ) (Q : ℝ) i.1)
    have hrewrite (u : AddCircle (1 : ℝ)) :
        arcTerm (N : ℝ) (Q : ℝ) W_core i u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) =
          if |arcCoordinate i u| ≤ w then
            majorProfile (N : ℝ) i.1 (arcCoordinate i u) *
              kernelK N B ((arcCoordinate i (t : AddCircle (1 : ℝ)) - arcCoordinate i u : ℝ) : AddCircle (1 : ℝ))
          else 0 := by
      have hdiff : (t : AddCircle (1 : ℝ)) - u =
          ((arcCoordinate i (t : AddCircle (1 : ℝ)) - arcCoordinate i u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_sub]
        have h1 := lift_arcCoordinate i (t : AddCircle (1 : ℝ))
        have h2 := lift_arcCoordinate i u
        rw [AddCircle.coe_add] at h1 h2
        conv_lhs => rw [← h1, ← h2]
        abel
      unfold arcTerm W_core
      by_cases h1 : |arcCoordinate i u| ≤ arcWidth (N : ℝ) (Q : ℝ) i.1
      · by_cases h2 : |arcCoordinate i u| ≤ K / (N : ℝ)
        · have hw' : |arcCoordinate i u| ≤ w := le_min h2 h1
          simp [h1, h2, hw', hdiff]
        · have hw' : ¬ |arcCoordinate i u| ≤ w := fun hm => h2 (hm.trans (min_le_left _ _))
          simp [h1, h2, hw']
      · have hw' : ¬ |arcCoordinate i u| ≤ w := fun hm => h1 (hm.trans (min_le_right _ _))
        simp [h1, hw']
    simp_rw [hrewrite]
    rw [integral_arcCoordinate_indicator_complex i hw0 hwh
      (f := fun b => majorProfile (N : ℝ) i.1 b *
        kernelK N B ((arcCoordinate i (t : AddCircle (1 : ℝ)) - b : ℝ) : AddCircle (1 : ℝ)))]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith only [hw0])).trans ?_
    have hcont_mp : Continuous (fun b => ‖majorProfile (N : ℝ) i.1 b‖) :=
      (majorProfile_continuous hNpos i.1).norm
    have hcont_k : Continuous (fun b : ℝ =>
        ‖majorProfile (N : ℝ) i.1 b *
          kernelK N B ((arcCoordinate i (t : AddCircle (1 : ℝ)) - b : ℝ) : AddCircle (1 : ℝ))‖) :=
      ((majorProfile_continuous hNpos i.1).mul ((kernelK_continuous N B).comp
        ((AddCircle.continuous_mk' 1).comp (continuous_const.sub continuous_id)))).norm
    have hle1 : (∫ b in (-w)..w,
        ‖majorProfile (N : ℝ) i.1 b *
          kernelK N B ((arcCoordinate i (t : AddCircle (1 : ℝ)) - b : ℝ) : AddCircle (1 : ℝ))‖) ≤
        ∫ b in (-w)..w, (6 / |arcCoordinate i (t : AddCircle (1 : ℝ))|) * ‖majorProfile (N : ℝ) i.1 b‖ := by
      apply intervalIntegral.integral_mono_on (by linarith only [hw0]) (hcont_k.intervalIntegrable _ _)
        ((continuous_const.mul hcont_mp).intervalIntegrable _ _)
      intro b hb
      rw [norm_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hbK : |b| ≤ K / (N : ℝ) := (abs_le.mpr hb).trans (min_le_left _ _)
      have ha12 : |arcCoordinate i (t : AddCircle (1 : ℝ))| ≤ 1 / 2 := by
        have hm := (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
          ((t : AddCircle (1 : ℝ)) - (arcCenter i : AddCircle (1 : ℝ)))).2
        change arcCoordinate i (t : AddCircle (1 : ℝ)) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) at hm
        exact abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
      obtain ⟨hx12, hxge, hxcoe⟩ := circle_shift_dist_ge ha12 (by linarith only [hbK, h2K_le]) (hbK.trans hK_le_eighth)
      rw [← hxcoe]
      have hx0 : ((AddCircle.equivIoc (1 : ℝ) (-1 / 2)
          ((arcCoordinate i (t : AddCircle (1 : ℝ)) - b : ℝ) : AddCircle (1 : ℝ)) : ℝ)) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hxge; linarith only [hxge, hdist_pos]
      refine (kernelK_norm_le_inv (by omega) hBN hx12 hx0).trans ?_
      calc
        3 / |(AddCircle.equivIoc (1 : ℝ) (-1 / 2)
              ((arcCoordinate i (t : AddCircle (1 : ℝ)) - b : ℝ) : AddCircle (1 : ℝ)) : ℝ)|
            ≤ 3 / (|arcCoordinate i (t : AddCircle (1 : ℝ))| / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hxge
        _ = 6 / |arcCoordinate i (t : AddCircle (1 : ℝ))| := by ring
    rw [intervalIntegral.integral_const_mul] at hle1
    have hle2 : (∫ b in (-w)..w, ‖majorProfile (N : ℝ) i.1 b‖) ≤
        ∫ b in (-(K / (N : ℝ)))..(K / (N : ℝ)), ‖majorProfile (N : ℝ) i.1 b‖ := by
      have hKN_pos : 0 < K / (N : ℝ) := div_pos (Real.rpow_pos_of_pos hNpos (1 / 100 : ℝ)) hNpos
      rw [intervalIntegral.integral_of_le (by linarith only [hw0]),
        intervalIntegral.integral_of_le (by linarith only [hKN_pos])]
      apply setIntegral_mono_set hcont_mp.integrableOn_Ioc
        (Filter.Eventually.of_forall (fun b => norm_nonneg _))
      have hsub : Set.Ioc (-w) w ⊆ Set.Ioc (-(K / (N : ℝ))) (K / (N : ℝ)) := by
        intro b hb
        have hwK : w ≤ K / (N : ℝ) := min_le_left _ _
        exact ⟨by linarith only [hb.1, hwK], hb.2.trans hwK⟩
      exact Filter.Eventually.of_forall hsub
    have hcoreL1 := majorProfile_L1_core hN1 (by linarith only [hKbig]) hq
    refine hle1.trans ((mul_le_mul_of_nonneg_left (hle2.trans hcoreL1) (by positivity)).trans_eq ?_)
    ring
  refine (sum_le_sum hterm_core).trans ?_
  let S_near := (majorArcIndices Q).filter (fun i => |arcCoordinate i (t : AddCircle (1 : ℝ))| ≤ 1 / (4 * (Q : ℝ) ^ 2))
  let S_far := (majorArcIndices Q).filter (fun i => ¬ |arcCoordinate i (t : AddCircle (1 : ℝ))| ≤ 1 / (4 * (Q : ℝ) ^ 2))
  have hsplit_sum :
      (∑ i ∈ majorArcIndices Q, (6 * (2 + 2 * Real.log K)) /
          ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) =
        (∑ i ∈ S_near, (6 * (2 + 2 * Real.log K)) /
          ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) +
        (∑ i ∈ S_far, (6 * (2 + 2 * Real.log K)) /
          ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit_sum]
  have hK_log_le : 6 * (2 + 2 * Real.log K) ≤ (6 * (2 + 1 / η)) * (N : ℝ) ^ η := by
    have hlogK : Real.log K = (1 / 100 : ℝ) * Real.log (N : ℝ) := by
      unfold K; rw [Real.log_rpow hNpos]
    rw [hlogK]
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    nlinarith only [hLog_rpow, hN_eta_ge1, hlog_nn, hη]
  have hlogK_nn : 0 ≤ 6 * (2 + 2 * Real.log K) := by
    have h1 : 0 ≤ Real.log K := Real.log_nonneg (by linarith only [hKbig])
    linarith only [h1]
  have hnear_card : S_near.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    obtain ⟨hiM, hiD⟩ := mem_filter.mp hi
    obtain ⟨hjM, hjD⟩ := mem_filter.mp hj
    have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hiW : |arcCoordinate i (t : AddCircle (1 : ℝ))| ≤ arcWidth (2 * (Q : ℝ)) (1 / 2) i.1 := by
      refine hiD.trans ?_
      unfold arcWidth
      have hiq : (i.1 : ℝ) ≤ Q := by exact_mod_cast (mem_majorArcIndices.mp hiM).2.1
      have hiq0 : (0 : ℝ) < i.1 := by exact_mod_cast (mem_majorArcIndices.mp hiM).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hiq, hQposR]
    have hjW : |arcCoordinate j (t : AddCircle (1 : ℝ))| ≤ arcWidth (2 * (Q : ℝ)) (1 / 2) j.1 := by
      refine hjD.trans ?_
      unfold arcWidth
      have hjq : (j.1 : ℝ) ≤ Q := by exact_mod_cast (mem_majorArcIndices.mp hjM).2.1
      have hjq0 : (0 : ℝ) < j.1 := by exact_mod_cast (mem_majorArcIndices.mp hjM).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hjq, hQposR]
    exact unique_arc_of_equal_lifts (X := 2 * (Q : ℝ)) (P := 1 / 2) (Q := Q)
      (by positivity) (by norm_num) (by linarith only [hQposR]) hiM hjM hiW hjW
      ((lift_arcCoordinate i _).trans (lift_arcCoordinate j _).symm)
  have hnear_le :
      (∑ i ∈ S_near, (6 * (2 + 2 * Real.log K)) /
          ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) ≤
        (6 * (2 + 2 * Real.log K)) * (12 * C_phi * (N : ℝ) ^ (3 / 4 + η)) := by
    have hpt (i : ℕ × ℕ) (hi : i ∈ S_near) :
        (6 * (2 + 2 * Real.log K)) /
            ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) ≤
          (6 * (2 + 2 * Real.log K)) * (12 * C_phi * (N : ℝ) ^ (3 / 4 + η)) := by
      have hiM := (mem_filter.mp hi).1
      obtain ⟨hq, hqQ, _, _⟩ := mem_majorArcIndices.mp hiM
      have hqP : (i.1 : ℝ) ≤ Pst / 3 := (by exact_mod_cast hqQ : (i.1 : ℝ) ≤ Q).trans hPst3_gt_Q
      have hdist_gt := arcCoordinate_gt_vaughan hnotV hiM hqP
      have hφ : 0 < (i.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
      have hPst_pos : 0 < Pst := by linarith only [hPst_ge, Real.rpow_pos_of_pos hNpos (4135 / 10000 : ℝ)]
      have hinv : 1 / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) ≤
          ((i.1 : ℝ) / (i.1.totient : ℝ)) * (3 * (N : ℝ) / Pst) := by
        have h1 : (i.1.totient : ℝ) * ((Pst / 3) / ((i.1 : ℝ) * (N : ℝ))) ≤
            (i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))| :=
          mul_le_mul_of_nonneg_left hdist_gt.le hφ.le
        have h2 := one_div_le_one_div_of_le (by positivity) h1
        exact h2.trans_eq (by
          have hqR : (i.1 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
          field_simp [hφ.ne', hPst_pos.ne', hqR, hNpos.ne'])
      have hphi_i : (i.1 : ℝ) / (i.1.totient : ℝ) ≤ C_phi * (N : ℝ) ^ η :=
        (Hphi i.1 hq).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) ((by exact_mod_cast hqQ : (i.1 : ℝ) ≤ Q).trans hQx) hη.le)
          hC_phi.le)
      have h3NP : 3 * (N : ℝ) / Pst ≤ 12 * (N : ℝ) ^ (3 / 4 : ℝ) := by
        calc
          3 * (N : ℝ) / Pst ≤ 3 * (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ (4135 / 10000 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPst_ge
          _ = 6 * (N : ℝ) ^ (5865 / 10000 : ℝ) := by
            rw [show (5865 / 10000 : ℝ) = 1 - 4135 / 10000 by norm_num, Real.rpow_sub hNpos,
              Real.rpow_one]; ring
          _ ≤ 12 * (N : ℝ) ^ (3 / 4 : ℝ) := by
            have hle := Real.rpow_le_rpow_of_exponent_le hN1 (show (5865 / 10000 : ℝ) ≤ 3 / 4 by norm_num)
            nlinarith only [hle, Real.rpow_nonneg hNpos.le (3 / 4 : ℝ)]
      have hcomb : 1 / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) ≤
          12 * C_phi * (N : ℝ) ^ (3 / 4 + η) := by
        refine hinv.trans ((mul_le_mul hphi_i h3NP (by positivity) (by positivity)).trans_eq ?_)
        rw [Real.rpow_add hNpos]; ring
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hcomb hlogK_nn
    calc
      _ ≤ ∑ _i ∈ S_near, (6 * (2 + 2 * Real.log K)) * (12 * C_phi * (N : ℝ) ^ (3 / 4 + η)) :=
        sum_le_sum hpt
      _ = (S_near.card : ℝ) * ((6 * (2 + 2 * Real.log K)) * (12 * C_phi * (N : ℝ) ^ (3 / 4 + η))) := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((6 * (2 + 2 * Real.log K)) * (12 * C_phi * (N : ℝ) ^ (3 / 4 + η))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) (by positivity)
      _ = _ := one_mul _
  have hfar_le :
      (∑ i ∈ S_far, (6 * (2 + 2 * Real.log K)) /
          ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) ≤
        (6 * (2 + 2 * Real.log K)) * (32 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
    have hpt (i : ℕ × ℕ) (hi : i ∈ S_far) :
        (6 * (2 + 2 * Real.log K)) /
            ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) ≤
          (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹ := by
      have hgt : 1 / (4 * (Q : ℝ) ^ 2) < |arcCoordinate i (t : AddCircle (1 : ℝ))| :=
        lt_of_not_ge (mem_filter.mp hi).2
      have hq := (mem_majorArcIndices.mp (mem_filter.mp hi).1).1
      have hφ : 0 < (i.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
      have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
      have hinv : 1 / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|) ≤
          (4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹ := by
        have h1 : (i.1.totient : ℝ) * (1 / (4 * (Q : ℝ) ^ 2)) ≤
            (i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))| :=
          mul_le_mul_of_nonneg_left hgt.le hφ.le
        exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by field_simp [hφ.ne', hQposR.ne'])
      calc
        6 * (2 + 2 * Real.log K) / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)
            = 6 * (2 + 2 * Real.log K) *
                (1 / ((i.1.totient : ℝ) * |arcCoordinate i (t : AddCircle (1 : ℝ))|)) := by ring
        _ ≤ 6 * (2 + 2 * Real.log K) * ((4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv hlogK_nn
        _ = (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹ := by ring
    calc
      _ ≤ ∑ i ∈ S_far, (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹ :=
        sum_le_sum hpt
      _ ≤ ∑ i ∈ majorArcIndices Q, (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) * (i.1.totient : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) *
            ∑ i ∈ majorArcIndices Q, (i.1.totient : ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ = (6 * (2 + 2 * Real.log K)) * (4 * (Q : ℝ) ^ 2) * (Q : ℝ) := by
            congr 1
            rw [sum_arcIndices]
            have hq1 (q : ℕ) (hq : q ∈ Icc 1 Q) :
                (∑ _a ∈ (range q).filter (fun a => a.Coprime q), (q.totient : ℝ)⁻¹) = 1 := by
              have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
                simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
              have hφ : (q.totient : ℝ) ≠ 0 :=
                (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)).ne'
              rw [sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hφ]
            rw [sum_congr rfl hq1, sum_const, Nat.card_Icc]
            simp
      _ ≤ (6 * (2 + 2 * Real.log K)) * (32 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ hlogK_nn
            have hQ3 : (Q : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by
              calc
                (Q : ℝ) ^ 3 ≤ (2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
                _ = 8 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by ring
                _ = 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
            linarith only [hQ3, show 4 * (Q : ℝ) ^ 2 * (Q : ℝ) = 4 * (Q : ℝ) ^ 3 by ring]
  have hfar_le' : (6 * (2 + 2 * Real.log K)) * (32 * (N : ℝ) ^ (3 / 4 : ℝ)) ≤
      (6 * (2 + 2 * Real.log K)) * (32 * (N : ℝ) ^ (3 / 4 + η)) := by
    apply mul_le_mul_of_nonneg_left _ hlogK_nn
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hη])
  calc
    _ ≤ (6 * (2 + 2 * Real.log K)) * ((12 * C_phi + 32) * (N : ℝ) ^ (3 / 4 + η)) := by
      have hadd := add_le_add hnear_le (hfar_le.trans hfar_le')
      linarith only [hadd]
    _ ≤ ((6 * (2 + 1 / η)) * (N : ℝ) ^ η) * ((12 * C_phi + 32) * (N : ℝ) ^ (3 / 4 + η)) :=
      mul_le_mul_of_nonneg_right hK_log_le (by positivity)
    _ = ((6 * (2 + 1 / η)) * (12 * C_phi + 32)) * ((N : ℝ) ^ (3 / 4 + η) * (N : ℝ) ^ η) := by ring
    _ = ((6 * (2 + 1 / η)) * (12 * C_phi + 32)) * (N : ℝ) ^ (3 / 4 + 2 * η) := by
      rw [← Real.rpow_add hNpos]; congr 2; ring

set_option maxHeartbeats 800000 in
theorem minor_bad_mangoldt_L2_eventually (hGRH : GRHProp) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in (Set.Ioc (0 : ℝ) 1 \ stableMajorSet N) ∩ (grhOrbitBody (midLen N))ᶜ,
        ‖stableMangoldtWave N t‖ ^ 2) ≤ ε * (N : ℝ) := by
  let η : ℝ := 1 / 20000
  have hη : 0 < η := by norm_num [η]
  obtain ⟨L_grh, hL_grh, Hloc⟩ := GoldbachDensity.rational_arc_error hGRH hη
  obtain ⟨B_min, hB_min, Hmin⟩ := GoldbachDensity.minor_profile_bound hη
  obtain ⟨D_tot, hD_tot, Htot⟩ := sum_inv_totient_le hη
  obtain ⟨C_phi, hC_phi, Hphi⟩ := GoldbachDensity.totient_ratio_bound hη
  obtain ⟨C_vol, hC_vol, Hvol⟩ := grhOrbitBody_bad_volume_pow
  have hRpow_inf (α : ℝ) (hα : 0 < α) : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hRpow_zero (α : ℝ) (hα : 0 < α) : Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  -- Choose final constant C_all for the N^(1 - 1/10000) bound
  let C_log : ℝ := 6 + 6 / η
  let C_E : ℝ := (L_grh + B_min) * C_log
  let C_V : ℝ := (6 * (2 + 1 / η)) * (12 * C_phi + 32)
  let C_T : ℝ := Real.exp 2 * (2 * D_tot)
  let C_all : ℝ := 3 * C_vol * (C_E ^ 2 + C_V ^ 2) + 3 * C_T
  have hCall_pos : 0 < C_all := by
    have : 0 < C_log := by unfold C_log; positivity
    have : 0 < C_E := by unfold C_E; positivity
    have : 0 < C_V := by unfold C_V; positivity
    have : 0 < C_T := by unfold C_T; positivity
    unfold C_all; positivity
  filter_upwards [eventually_ge_atTop (100000 : ℕ), endpoint_thirty_eventually,
    stableWidthParameters_eventually, Hvol,
    (hRpow_zero (1 / 10000) (by norm_num)).eventually (gt_mem_nhds (show 0 < ε / C_all by positivity)),
    (hRpow_inf (1 / 100) (by norm_num)).eventually_ge_atTop (100 : ℝ)]
    with N hN100 hEnd hSW hVol hSmallPow hKbig
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN256 : (256 : ℝ) ≤ N := by exact_mod_cast (show 256 ≤ N by omega)
  have hBN : endpoint N 30 ≤ N := by
    have h1 := hEnd.2.trans (div_le_self hNpos.le (by norm_num))
    exact_mod_cast h1
  let B := endpoint N 30
  let Q : ℕ := ⌈(N : ℝ) ^ (1 / 4 : ℝ)⌉₊
  let M : ℕ := ⌊Real.sqrt (N : ℝ)⌋₊
  let K : ℝ := (N : ℝ) ^ (1 / 100 : ℝ)
  have hN4 : (10 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
      have : (10000 : ℝ) ≤ N := by exact_mod_cast (show 10000 ≤ N by omega)
      norm_num; linarith
    calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ_ge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hNpos _)
  have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Q : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hNpos.le _)
    linarith
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
  have hN14_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hN12_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hQ_le_M : Q ≤ M := by
    apply Nat.le_floor
    rw [hsqrt]
    nlinarith only [hN4, hQ_le, hN14_sq]
  have hM_pos : 0 < M := lt_of_lt_of_le hQ_pos hQ_le_M
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsmallQ : 2 * (Q : ℝ) * (Q : ℝ) < (N : ℝ) := by
    have h1 : (Q : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hQnn : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      nlinarith only [hQ_le, hQnn, hN14_sq]
    have h2 : 8 < (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith only [hN4, hN14_sq]
    nlinarith only [h1, h2, hN12_sq]
  have hdir : 1 / ((M : ℝ) + 1) ≤ 2 / Real.sqrt (N : ℝ) := by
    have hlt : Real.sqrt (N : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [div_le_div_iff₀ (by positivity) hspos]
    linarith only [hlt, hspos]
  have hwidth : (Q : ℝ) / (N : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
    have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [div_le_div_iff₀ hNpos hspos, hsqrt]
    have h1 : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith only [hQ_le, hN4, hN14_sq]
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
    nlinarith only [h1, h2, hN12_sq]
  have hQx : (Q : ℝ) ≤ (N : ℝ) := by
    have h1 : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith only [hQ_le, hN4, hN14_sq]
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith only [hN4, hN14_sq]
    nlinarith only [h1, h2, hN12_sq]
  have hNdivQ : (N : ℝ) / (Q : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    rw [div_le_iff₀ hQposR]
    calc
      (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (Q : ℝ) :=
        mul_le_mul_of_nonneg_left hQ_ge (Real.rpow_nonneg hNpos.le _)
  -- Step 1: Decompose F_N = E_N + V_core + V_tail on AddCircle 1
  let F : AddCircle (1 : ℝ) → ℂ := positiveFrequencySeries (mangoldtWeight (N : ℝ))
  let W_full : ℕ → ℝ → ℂ := majorProfile (N : ℝ)
  let W_core (q : ℕ) (b : ℝ) : ℂ := if |b| ≤ K / (N : ℝ) then majorProfile (N : ℝ) q b else 0
  let W_tail (q : ℕ) (b : ℝ) : ℂ := if |b| ≤ K / (N : ℝ) then 0 else majorProfile (N : ℝ) q b
  let V_full : AddCircle (1 : ℝ) → ℂ := arcModel (N : ℝ) (Q : ℝ) Q W_full
  let V_core : AddCircle (1 : ℝ) → ℂ := arcModel (N : ℝ) (Q : ℝ) Q W_core
  let V_tail : AddCircle (1 : ℝ) → ℂ := arcModel (N : ℝ) (Q : ℝ) Q W_tail
  let E_fn : AddCircle (1 : ℝ) → ℂ := fun x => F x - V_full x
  have hF_mem : MemLp F 2 haarAddCircle :=
    (series_continuous (mangoldtWeight_summable hN1)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hVfull_mem : MemLp V_full 2 haarAddCircle :=
    arcModel_memLp (N : ℝ) (Q : ℝ) Q W_full (majorProfile_continuous hNpos) 2
  have hVcore_mem : MemLp V_core 2 haarAddCircle := by
    apply memLp_finsetSum (majorArcIndices Q)
    intro i _
    have hc := measurable_arcCoordinate i
    have hcont := majorProfile_continuous hNpos i.1
    have hmeas : Measurable (arcTerm (N : ℝ) (Q : ℝ) W_core i) :=
      Measurable.ite (measurableSet_le hc.abs measurable_const)
        (Measurable.ite (measurableSet_le hc.abs measurable_const)
          (hcont.measurable.comp hc) measurable_const) measurable_const
    refine MemLp.of_bound hmeas.aestronglyMeasurable ((N : ℝ) / (i.1.totient : ℝ))
      (Filter.Eventually.of_forall (fun x => ?_))
    unfold arcTerm W_core
    split_ifs
    · exact majorProfile_norm_le_X hNpos (mem_majorArcIndices.mp ‹_›).1 _
    · simp; positivity
    · simp; positivity
  have hVsplit (x : AddCircle (1 : ℝ)) : V_full x = V_core x + V_tail x := by
    unfold V_full V_core V_tail arcModel
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro i _
    unfold arcTerm W_full W_core W_tail
    split_ifs <;> ring
  have hVtail_mem : MemLp V_tail 2 haarAddCircle := by
    have heq : V_tail = fun x => V_full x - V_core x := funext (fun x => by rw [hVsplit x]; ring)
    rw [heq]; exact hVfull_mem.sub hVcore_mem
  have hE_mem : MemLp E_fn 2 haarAddCircle := hF_mem.sub hVfull_mem
  -- Step 2: Uniform GRH bound on E_fn
  have hE_sup : ∀ x : AddCircle (1 : ℝ), ‖E_fn x‖ ≤ (L_grh + B_min) * (N : ℝ) ^ (3 / 4 + η) := by
    have h := global_error_of_rational_approximations F W_full hNpos (Nat.cast_nonneg Q)
      hsmallQ hM_pos hQ_le_M hdir hwidth
      (mul_nonneg hB_min.le (Real.rpow_nonneg hNpos.le _))
      (A := L_grh * (N : ℝ) ^ (3 / 4 + η))
      (fun i hi b hb => by
        obtain ⟨hq, hqM, _, ha⟩ := mem_majorArcIndices.mp hi
        exact Hloc (N : ℝ) i b hN256 hq ha ((Nat.cast_le.mpr hqM).trans hM_le_sqrt) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq, hqM, _, _⟩ := mem_majorArcIndices.mp hi
        exact Hmin hNpos hq hQ_pos (((Nat.cast_le.mpr hqM).trans hM_le_sqrt).trans
          (Real.sqrt_le_self_iff.mpr (Or.inr hN1))) hNdivQ hminor)
    intro x
    exact (h x).trans_eq (by ring)
  -- Step 3: Convolution decomposition of stableMangoldtWave N t
  let conv (g : AddCircle (1 : ℝ) → ℂ) (t : ℝ) : ℂ :=
    ∫ u, g u * kernelK N B ((t : AddCircle (1 : ℝ)) - u) ∂haarAddCircle
  have hconv_add (g1 g2 : AddCircle (1 : ℝ) → ℂ) (h1 : MemLp g1 2 haarAddCircle)
      (h2 : MemLp g2 2 haarAddCircle) (t : ℝ) :
      conv (fun u => g1 u + g2 u) t = conv g1 t + conv g2 t := by
    unfold conv
    have hi1 : Integrable (fun u => g1 u * kernelK N B ((t : AddCircle (1 : ℝ)) - u)) haarAddCircle :=
      (memLp_one_iff_integrable.mp (h1.mono_exponent one_le_two)).mul_bdd
        ((kernelK_continuous N B).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun u => kernelK_norm_le_triv (by omega) _))
    have hi2 : Integrable (fun u => g2 u * kernelK N B ((t : AddCircle (1 : ℝ)) - u)) haarAddCircle :=
      (memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two)).mul_bdd
        ((kernelK_continuous N B).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun u => kernelK_norm_le_triv (by omega) _))
    simp_rw [add_mul]
    exact integral_add hi1 hi2
  have hWave_decomp (t : ℝ) :
      stableMangoldtWave N t = conv E_fn t + conv V_core t + conv V_tail t := by
    unfold stableMangoldtWave
    rw [← kernelK_conv_mangoldt_eq (by omega) t]
    have hF_eq : F = fun u => (E_fn u + V_core u) + V_tail u :=
      funext (fun u => by dsimp [E_fn]; rw [hVsplit u]; ring)
    change conv F t = _
    rw [hF_eq, hconv_add (fun u => E_fn u + V_core u) V_tail (hE_mem.add hVcore_mem) hVtail_mem t,
      hconv_add E_fn V_core hE_mem hVcore_mem t]
  -- Step 4: Bound conv E_fn t pointwise for all t
  have hLog_rpow : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have := Real.log_le_rpow_div hNpos.le hη
    linarith [show (N : ℝ) ^ η / η = (1 / η) * (N : ℝ) ^ η by ring]
  have hN_eta_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
  have hConvE_pt (t : ℝ) : ‖conv E_fn t‖ ≤ C_E * (N : ℝ) ^ (3 / 4 + 2 * η) := by
    unfold conv
    refine (norm_integral_le_integral_norm _).trans ?_
    have hKint : Integrable (fun u => ‖kernelK N B ((t : AddCircle (1 : ℝ)) - u)‖) haarAddCircle :=
      ((kernelK_continuous N B).norm.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle : (∫ u, ‖E_fn u * kernelK N B ((t : AddCircle (1 : ℝ)) - u)‖ ∂haarAddCircle) ≤
        ∫ u, ((L_grh + B_min) * (N : ℝ) ^ (3 / 4 + η)) *
          ‖kernelK N B ((t : AddCircle (1 : ℝ)) - u)‖ ∂haarAddCircle := by
      apply integral_mono _ (hKint.const_mul _)
      · intro u; dsimp only; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hE_sup u) (norm_nonneg _)
      · exact ((memLp_one_iff_integrable.mp (hE_mem.mono_exponent one_le_two)).mul_bdd
          ((kernelK_continuous N B).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun u => kernelK_norm_le_triv (by omega) _))).norm
    rw [integral_const_mul] at hle
    have hshift : (∫ u, ‖kernelK N B ((t : AddCircle (1 : ℝ)) - u)‖ ∂haarAddCircle) =
        ∫ u, ‖kernelK N B u‖ ∂haarAddCircle := by
      have h1 := integral_sub_left_eq_self (μ := haarAddCircle) (fun u => ‖kernelK N B u‖)
        (t : AddCircle (1 : ℝ))
      exact h1
    rw [hshift] at hle
    have hKL1 := kernelK_L1_le (by omega) hBN
    have hlogB : 6 + 6 * Real.log (N : ℝ) ≤ C_log * (N : ℝ) ^ η := by
      unfold C_log; nlinarith only [hLog_rpow, hN_eta_ge1, hη]
    calc
      _ ≤ ((L_grh + B_min) * (N : ℝ) ^ (3 / 4 + η)) * (C_log * (N : ℝ) ^ η) :=
        hle.trans (mul_le_mul_of_nonneg_left (hKL1.trans hlogB) (by positivity))
      _ = C_E * ((N : ℝ) ^ (3 / 4 + η) * (N : ℝ) ^ η) := by unfold C_E; ring
      _ = C_E * (N : ℝ) ^ (3 / 4 + 2 * η) := by rw [← Real.rpow_add hNpos]; congr 2; ring
  -- Step 5: Bound L2 norm of conv V_tail on Ioc 0 1
  have hVtail_L2 : (∫ t in Set.Ioc (0 : ℝ) 1, ‖conv V_tail t‖ ^ 2) ≤
      C_T * (N : ℝ) ^ (1 + η - 1 / 100) := by
    refine (kernelK_conv_L2_le (by omega) hVtail_mem).trans ?_
    have hnorm_sum (x : AddCircle (1 : ℝ)) :
        ‖V_tail x‖ ^ 2 = ∑ i ∈ majorArcIndices Q, ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2 := by
      unfold V_tail
      by_cases h : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth (N : ℝ) (Q : ℝ) i.1
      · obtain ⟨i, hi, hw⟩ := h
        rw [arcModel_eq_of_mem W_tail hNpos (Nat.cast_nonneg Q) hsmallQ x hi hw,
          Finset.sum_eq_single_of_mem i hi]
        · simp [arcTerm, hw]
        · intro j hj hne
          have hnot : ¬ |arcCoordinate j x| ≤ arcWidth (N : ℝ) (Q : ℝ) j.1 := fun hs =>
            hne (unique_arc_of_equal_lifts hNpos (Nat.cast_nonneg Q) hsmallQ hj hi hs hw
              ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
          simp [arcTerm, hnot]
      · push_neg at h
        rw [arcModel_eq_zero_of_not_mem W_tail x h, norm_zero, zero_pow (by decide)]
        symm
        apply sum_eq_zero; intro i hi
        simp [arcTerm, not_le.mpr (h i hi)]
    simp_rw [hnorm_sum]
    rw [integral_finsetSum]
    · have hterm (i : ℕ × ℕ) (hi : i ∈ majorArcIndices Q) :
          (∫ x, ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2 ∂haarAddCircle) ≤
            2 * (N : ℝ) / ((i.1.totient : ℝ) ^ 2 * K) := by
        obtain ⟨hq, hqQ, _, _⟩ := mem_majorArcIndices.mp hi
        have hw0 : 0 ≤ arcWidth (N : ℝ) (Q : ℝ) i.1 := by unfold arcWidth; positivity
        have hwh : arcWidth (N : ℝ) (Q : ℝ) i.1 < 1 / 2 := by
          unfold arcWidth
          have hq1 : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
          have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (hq.trans_le hqQ)
          rw [div_lt_iff₀ (mul_pos (by linarith only [hq1]) hNpos)]
          nlinarith only [hsmallQ, mul_le_mul_of_nonneg_left hQ1 (Nat.cast_nonneg Q),
            mul_le_mul_of_nonneg_right hq1 hNpos.le]
        have heq (x : AddCircle (1 : ℝ)) :
            ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2 =
              if |arcCoordinate i x| ≤ arcWidth (N : ℝ) (Q : ℝ) i.1 then
                (if |arcCoordinate i x| ≤ K / (N : ℝ) then (0 : ℝ) else ‖majorProfile (N : ℝ) i.1 (arcCoordinate i x)‖ ^ 2)
              else 0 := by
          unfold arcTerm W_tail; split_ifs <;> simp
        simp_rw [heq]
        rw [integral_arcCoordinate_indicator_real i hw0 hwh
          (f := fun b => if |b| ≤ K / (N : ℝ) then (0 : ℝ) else ‖majorProfile (N : ℝ) i.1 b‖ ^ 2)]
        exact majorProfile_L2_tail hNpos (Real.rpow_pos_of_pos hNpos _) hw0 hq
      have hsum_le : (∑ i ∈ majorArcIndices Q, ∫ x, ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2 ∂haarAddCircle) ≤
          2 * D_tot * (N : ℝ) ^ (1 + η - 1 / 100) := by
        calc
          _ ≤ ∑ i ∈ majorArcIndices Q, 2 * (N : ℝ) / ((i.1.totient : ℝ) ^ 2 * K) :=
            sum_le_sum hterm
          _ = ∑ q ∈ Icc 1 Q, ∑ _a ∈ (range q).filter (fun a => a.Coprime q),
                2 * (N : ℝ) / ((q.totient : ℝ) ^ 2 * K) := sum_arcIndices Q _
          _ = ∑ q ∈ Icc 1 Q, (2 * (N : ℝ) / K) * (q.totient : ℝ)⁻¹ := by
                apply sum_congr rfl; intro q hq
                have hq0 : 0 < q := (mem_Icc.mp hq).1
                have hφ : (q.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)).ne'
                have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
                  simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
                rw [sum_const, hcard, nsmul_eq_mul]
                field_simp [hφ]
          _ = (2 * (N : ℝ) / K) * ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ (2 * (N : ℝ) / K) * (D_tot * (N : ℝ) ^ η) :=
                mul_le_mul_of_nonneg_left (Htot hN1 hQx) (by positivity)
          _ = 2 * D_tot * (N : ℝ) ^ (1 + η - 1 / 100) := by
                unfold K
                rw [show 1 + η - 1 / 100 = (1 + η) - 1 / 100 by ring, Real.rpow_sub hNpos,
                  Real.rpow_add hNpos, Real.rpow_one]
                ring
      calc
        Real.exp 2 * (∑ i ∈ majorArcIndices Q, ∫ x, ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2 ∂haarAddCircle)
            ≤ Real.exp 2 * (2 * D_tot * (N : ℝ) ^ (1 + η - 1 / 100)) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
        _ = C_T * (N : ℝ) ^ (1 + η - 1 / 100) := by unfold C_T; ring
    · intro i hi
      have hc := measurable_arcCoordinate i
      have hcont := majorProfile_continuous hNpos i.1
      have hmeas : Measurable (fun x => ‖arcTerm (N : ℝ) (Q : ℝ) W_tail i x‖ ^ 2) :=
        ((Measurable.ite (measurableSet_le hc.abs measurable_const)
          (Measurable.ite (measurableSet_le hc.abs measurable_const)
            measurable_const (hcont.measurable.comp hc)) measurable_const).norm.pow_const 2)
      refine memLp_one_iff_integrable.mp (MemLp.of_bound hmeas.aestronglyMeasurable
        (((N : ℝ) / (i.1.totient : ℝ)) ^ 2) (Filter.Eventually.of_forall (fun x => ?_)))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold arcTerm W_tail; split_ifs
      · simp; positivity
      · exact pow_le_pow_left₀ (norm_nonneg _) (majorProfile_norm_le_X hNpos (mem_majorArcIndices.mp hi).1 _) 2
      · simp; positivity
  -- Step 6: Pointwise bound on conv V_core t for t in Ioc 0 1 \ stableMajorSet N
  have hConvCore_pt (t : ℝ) (htI : t ∈ Set.Ioc (0 : ℝ) 1) (htM : t ∉ stableMajorSet N) :
      ‖conv V_core t‖ ≤ C_V * (N : ℝ) ^ (3 / 4 + 2 * η) :=
    conv_Vcore_pointwise_bound hN100 hBN hSW.2.1 hSW.2.2.1 hKbig hQ_pos hQ_le hQx
      hN4 hN14_sq hN12_sq hη hC_phi Hphi hLog_rpow htI htM
  -- Step 7: Combine all three terms on BadMinor = (Ioc 0 1 \ stableMajorSet N) ∩ (grhOrbitBody (midLen N))ᶜ
  let BadMinor : Set ℝ := (Set.Ioc (0 : ℝ) 1 \ stableMajorSet N) ∩ (grhOrbitBody (midLen N))ᶜ
  have hBM_meas : MeasurableSet BadMinor :=
    (measurableSet_Ioc.diff (stableMajorSet_measurable N)).inter (grhOrbitBody_measurable (midLen N)).compl
  have hWave_cont : Continuous (stableMangoldtWave N) := by
    unfold stableMangoldtWave windowWeightedSum
    fun_prop
  have hTail_int : IntegrableOn (fun t => ‖conv V_tail t‖ ^ 2) (Set.Ioc (0 : ℝ) 1) := by
    have hcont : Continuous (fun t => conv V_tail t) := by
      have hint := memLp_one_iff_integrable.mp (hVtail_mem.mono_exponent one_le_two)
      have heq : (fun t : ℝ => conv V_tail t) = fun t : ℝ =>
          ∑ k ∈ Ioc B N, ((Real.exp ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            fourierCoeff V_tail (k : ℤ) * fourier (k : ℤ) (t : AddCircle (1 : ℝ)) :=
        funext (fun t => kernelK_conv_eq_sum hint t)
      rw [heq]
      exact continuous_finsetSum _ (fun k _ =>
        continuous_const.mul ((fourier (k : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)))
    exact (hcont.norm.pow 2).integrableOn_Ioc
  have hpw (t : ℝ) (ht : t ∈ BadMinor) :
      ‖stableMangoldtWave N t‖ ^ 2 ≤
        3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η) + 3 * ‖conv V_tail t‖ ^ 2 := by
    rw [hWave_decomp t]
    have htri : ‖conv E_fn t + conv V_core t + conv V_tail t‖ ^ 2 ≤
        3 * (‖conv E_fn t‖ ^ 2 + ‖conv V_core t‖ ^ 2 + ‖conv V_tail t‖ ^ 2) := by
      have h1 : ‖conv E_fn t + conv V_core t + conv V_tail t‖ ≤
          ‖conv E_fn t‖ + ‖conv V_core t‖ + ‖conv V_tail t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖conv E_fn t‖ - ‖conv V_core t‖),
        sq_nonneg (‖conv E_fn t‖ - ‖conv V_tail t‖),
        sq_nonneg (‖conv V_core t‖ - ‖conv V_tail t‖)]
    have hpow : ((N : ℝ) ^ (3 / 4 + 2 * η)) ^ (2 : ℕ) = (N : ℝ) ^ (3 / 2 + 4 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1; push_cast; ring
    have hE2 : ‖conv E_fn t‖ ^ 2 ≤ C_E ^ 2 * (N : ℝ) ^ (3 / 2 + 4 * η) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hConvE_pt t) 2
      rw [mul_pow, hpow] at h
      exact h
    have hC2 : ‖conv V_core t‖ ^ 2 ≤ C_V ^ 2 * (N : ℝ) ^ (3 / 2 + 4 * η) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hConvCore_pt t ht.1.1 ht.1.2) 2
      rw [mul_pow, hpow] at h
      exact h
    linarith
  have hBM_sub_Ioc : BadMinor ⊆ Set.Ioc (0 : ℝ) 1 := fun _ ht => ht.1.1
  have hBM_sub_bad : BadMinor ⊆ Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody (midLen N))ᶜ :=
    fun _ ht => ⟨ht.1.1, ht.2⟩
  have hInt1 : (∫ t in BadMinor, ‖stableMangoldtWave N t‖ ^ 2) ≤
      (∫ _t in BadMinor, 3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η)) +
      (∫ t in BadMinor, 3 * ‖conv V_tail t‖ ^ 2) := by
    have hconst_int : IntegrableOn (fun _ : ℝ => 3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η)) BadMinor :=
      integrableOn_const (hs := ((measure_mono hBM_sub_Ioc).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
    have htail_bm : IntegrableOn (fun t => 3 * ‖conv V_tail t‖ ^ 2) BadMinor :=
      (hTail_int.mono_set hBM_sub_Ioc).const_mul 3
    rw [← integral_add hconst_int htail_bm]
    apply setIntegral_mono_on ((hWave_cont.norm.pow 2).integrableOn_Ioc.mono_set hBM_sub_Ioc)
      (hconst_int.add htail_bm) hBM_meas hpw
  have hVol_real : (volume BadMinor).toReal ≤ C_vol * (N : ℝ) ^ (-(5004 / 10000 : ℝ)) := by
    have h1 := (measure_mono hBM_sub_bad).trans hVol
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  have hPart1 : (∫ _t in BadMinor, 3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η)) ≤
      3 * C_vol * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    have h1 : (volume BadMinor).toReal * (3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η)) ≤
        (C_vol * (N : ℝ) ^ (-(5004 / 10000 : ℝ))) *
          (3 * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (3 / 2 + 4 * η)) :=
      mul_le_mul_of_nonneg_right hVol_real (by positivity)
    refine h1.trans ?_
    have hexp : (N : ℝ) ^ (-(5004 / 10000 : ℝ)) * (N : ℝ) ^ (3 / 2 + 4 * η) ≤
        (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by unfold η; norm_num)
    have : 3 * C_vol * (C_E ^ 2 + C_V ^ 2) * ((N : ℝ) ^ (-(5004 / 10000 : ℝ)) * (N : ℝ) ^ (3 / 2 + 4 * η)) ≤
        3 * C_vol * (C_E ^ 2 + C_V ^ 2) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  have hPart2 : (∫ t in BadMinor, 3 * ‖conv V_tail t‖ ^ 2) ≤
      3 * C_T * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    rw [integral_const_mul]
    have hmono : (∫ t in BadMinor, ‖conv V_tail t‖ ^ 2) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖conv V_tail t‖ ^ 2 :=
      setIntegral_mono_set hTail_int (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hBM_sub_Ioc)
    have hexp : (N : ℝ) ^ (1 + η - 1 / 100) ≤ (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by unfold η; norm_num)
    have hle := (hmono.trans hVtail_L2).trans (mul_le_mul_of_nonneg_left hexp (by unfold C_T; positivity))
    linarith
  calc
    (∫ t in BadMinor, ‖stableMangoldtWave N t‖ ^ 2)
        ≤ C_all * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
          unfold C_all; linarith [hInt1, hPart1, hPart2]
    _ = C_all * (N : ℝ) ^ (-(1 / 10000 : ℝ)) * (N : ℝ) := by
          rw [show (1 - 1 / 10000 : ℝ) = -(1 / 10000 : ℝ) + 1 by norm_num,
            Real.rpow_add hNpos, Real.rpow_one]; ring
    _ ≤ ε * (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          have := (lt_div_iff₀' hCall_pos).mp hSmallPow
          linarith

theorem tripleRes_minor_eventually_le (hGRH : GRHProp) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1 \ stableMajorSet N,
        ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic (midLen N) t / (midLen N : ℂ))) ≤
        ε * (N : ℝ) := by
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [minor_bad_mangoldt_L2_eventually hGRH (show 0 < ε / 8 by positivity),
    primePowerRemoval_L2_eventually (1 / 32) (by norm_num),
    endpoint_thirty_eventually,
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ)),
    hLog.eventually_ge_atTop (max 1 ((1 / ε) ^ (1 / 5 : ℝ) + 1)),
    ((tendsto_rpow_atTop (show (0 : ℝ) < Goldbach.eW.jw by norm_num [Goldbach.eW.jw])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ),
    eventually_ge_atTop (4 : ℕ)] with N hBad hPP hEnd hL hLogBig hEnd3 hN
  have hB3 : 3 ≤ endpoint N 30 := by
    have h1 : (3 : ℝ) ≤ (endpoint N 30 : ℝ) := hEnd3.trans hEnd.1
    exact_mod_cast h1
  let A : Set ℝ := Set.Ioc (0 : ℝ) 1 \ stableMajorSet N
  let G : Set ℝ := grhOrbitBody (midLen N)
  let F (t : ℝ) : ℝ := ‖clippedCircleWave N t‖ ^ 2 * tripleRes (dyadic (midLen N) t / (midLen N : ℂ))
  have hFcont : Continuous F := by
    have hS : Continuous (clippedCircleWave N) := wave_continuous N _
    have hZ : Continuous (fun t => dyadic (midLen N) t / (midLen N : ℂ)) := (dyadic_continuous _).div_const _
    have hR : Continuous (fun z : ℂ => tripleRes z) := by unfold tripleRes; fun_prop
    exact (hS.norm.pow 2).mul (hR.comp hZ)
  have hAm : MeasurableSet A := measurableSet_Ioc.diff (stableMajorSet_measurable N)
  have hGm : MeasurableSet G := grhOrbitBody_measurable (midLen N)
  have hsplit : (∫ t in A, F t) = (∫ t in A ∩ G, F t) + (∫ t in A ∩ Gᶜ, F t) := by
    have hu : (A ∩ G) ∪ (A ∩ Gᶜ) = A := by ext t; by_cases ht : t ∈ G <;> simp [ht]
    have hd : Disjoint (A ∩ G) (A ∩ Gᶜ) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; exact ht2.2 ht1.2
    rw [← setIntegral_union hd (hAm.inter hGm.compl)
      (hFcont.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans Set.diff_subset))
      (hFcont.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans Set.diff_subset)), hu]
  rw [hsplit]
  have hgood : (∫ t in A ∩ G, F t) ≤ 0 := by
    have heq : A ∩ G = Set.Ioc (0 : ℝ) 1 ∩ ((stableMajorSet N)ᶜ ∩ grhOrbitBody (midLen N)) := by
      ext t; simp [A, G, Set.diff_eq, and_assoc]
    rw [heq]
    exact minor_good_orbit_le_zero hB3
  have hbad_le : (∫ t in A ∩ Gᶜ, F t) ≤ ε * (N : ℝ) := by
    have hWcont : Continuous (stableMangoldtWave N) := by
      unfold stableMangoldtWave windowWeightedSum; fun_prop
    have hScont : Continuous (clippedCircleWave N) := wave_continuous N _
    have hDiffInt : IntegrableOn (fun t => ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2)
        (Set.Ioc (0 : ℝ) 1) := ((hWcont.sub hScont).norm.pow 2).integrableOn_Ioc
    have hWInt : IntegrableOn (fun t => ‖stableMangoldtWave N t‖ ^ 2) (A ∩ Gᶜ) :=
      (hWcont.norm.pow 2).integrableOn_Ioc.mono_set (Set.inter_subset_left.trans Set.diff_subset)
    have hDInt : IntegrableOn (fun t => ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2) (A ∩ Gᶜ) :=
      hDiffInt.mono_set (Set.inter_subset_left.trans Set.diff_subset)
    have hpw (t : ℝ) (_ : t ∈ A ∩ Gᶜ) :
        F t ≤ 4 * ‖stableMangoldtWave N t‖ ^ 2 +
          4 * ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2 := by
      unfold F
      have htr : tripleRes (dyadic (midLen N) t / (midLen N : ℂ)) ≤ 2 :=
        (abs_le.mp (tripleRes_abs_le _ (norm_dyadic_div_le hL t))).2
      have htri : ‖clippedCircleWave N t‖ ^ 2 ≤
          2 * ‖stableMangoldtWave N t‖ ^ 2 + 2 * ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2 := by
        have h1 : ‖clippedCircleWave N t‖ ≤
            ‖stableMangoldtWave N t‖ + ‖stableMangoldtWave N t - clippedCircleWave N t‖ := by
          have : clippedCircleWave N t = stableMangoldtWave N t - (stableMangoldtWave N t - clippedCircleWave N t) := by ring
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖stableMangoldtWave N t‖ - ‖stableMangoldtWave N t - clippedCircleWave N t‖)]
      nlinarith [sq_nonneg ‖clippedCircleWave N t‖]
    have hSumInt : IntegrableOn (fun t => 4 * ‖stableMangoldtWave N t‖ ^ 2 +
        4 * ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2) (A ∩ Gᶜ) :=
      (hWInt.const_mul 4).add (hDInt.const_mul 4)
    have hmono := setIntegral_mono_on
      (hFcont.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans Set.sdiff_subset))
      hSumInt (hAm.inter hGm.compl) hpw
    rw [integral_add (hWInt.const_mul 4) (hDInt.const_mul 4), integral_const_mul, integral_const_mul] at hmono
    have hD_le : (∫ t in A ∩ Gᶜ, ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2) ≤
        (1 / 32 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
      have h1 : (∫ t in A ∩ Gᶜ, ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2) ≤
          ∫ t in Set.Ioc (0 : ℝ) 1, ‖stableMangoldtWave N t - clippedCircleWave N t‖ ^ 2 :=
        setIntegral_mono_set hDiffInt (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall (Set.inter_subset_left.trans Set.diff_subset))
      rw [← intervalIntegral.integral_of_le zero_le_one] at h1
      exact h1.trans (hPP (endpoint N 30))
    have hD_small : 4 * ((1 / 32 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) ≤ (ε / 2) * (N : ℝ) := by
      have hl1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hLogBig
      have hl2 : (1 / ε) ^ (1 / 5 : ℝ) ≤ Real.log (N : ℝ) := by linarith [(le_max_right _ _).trans hLogBig]
      have hlpow : 1 / ε ≤ (Real.log (N : ℝ)) ^ 5 := by
        calc
          1 / ε = ((1 / ε) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hl2 5
      have hl5pos : 0 < (Real.log (N : ℝ)) ^ 5 := by positivity
      have hinv : 1 / (Real.log (N : ℝ)) ^ 5 ≤ ε := by
        rw [div_le_iff₀ hl5pos]
        have := (div_le_iff₀ hε).mp hlpow
        linarith
      calc
        4 * ((1 / 32 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5)
            = (1 / 8 : ℝ) * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 5) := by ring
        _ ≤ (1 / 8 : ℝ) * (N : ℝ) * ε := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (ε / 2) * (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [hmono, hBad, hD_le, hD_small]
  linarith

end MinorBadGrhConvolution

/-!
Section 8: Final assembly combining Sections 1 through 7 to prove the
exact Linnik triple centered energy theorem under GRH.
-/

section FinalAssembly

open GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuEvenLength

theorem exponentCount_le_midLen_eventually :
    ∀ᶠ N : ℕ in atTop, exponentCount N ≤ midLen N := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl2
  filter_upwards [midLen_gap_div_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 40000 by norm_num)),
    hlog.eventually_ge_atTop (40000 : ℝ), eventually_ge_atTop (4 : ℕ)] with N hgap hLbig hN
  have hLpos : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have hLR : (0 : ℝ) < Nat.log 2 N := by exact_mod_cast hLpos
  have hbd := natLog_real_bounds (N := N) (by omega)
  have hsub : ((Nat.log 2 N - midLen N : ℕ) : ℝ) ≤ (1 / 40000 : ℝ) * (Nat.log 2 N : ℝ) :=
    (div_le_iff₀ hLR).mp hgap.le
  rw [Nat.cast_sub (midLen_le_log N)] at hsub
  have hmid : (39999 / 40000 : ℝ) * (Nat.log 2 N : ℝ) ≤ (midLen N : ℝ) := by linarith
  have hexp := (exponentCount_bounds (by omega : 1 ≤ N)).2
  have hR : (exponentCount N : ℝ) ≤ (midLen N : ℝ) := by linarith [hbd.1]
  exact_mod_cast hR

theorem clippedBinaryEnergy_midLen_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1, ‖clippedCircleWave N t‖ ^ 2 *
        ‖dyadic (midLen N) t / (midLen N : ℂ)‖ ^ 2) / (2 * (N : ℝ)) ≤
        17331 / 50000 + (1001 / 250 : ℝ) * binaryGramLimit + ε := by
  have hMass := (binaryGram_tendsto.comp midLen_tendsto).const_mul (1001 / 250 : ℝ)
  have hM := hMass.eventually_lt_const (show (1001 / 250 : ℝ) * binaryGramLimit <
    (1001 / 250 : ℝ) * binaryGramLimit + ε by linarith)
  filter_upwards [eventual_primeDifferenceWeight_le_for_cutoff_eight008, endpoint_thirty_eventually,
    hM, full_diagonal_tight_eventual, exponentCount_le_midLen_eventually,
    exponentCount_tendsto.eventually (eventually_ge_atTop (1 : ℕ)),
    midLen_tendsto.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with N hP hB hMass hDiag hLE hEL hML hN
  have hB' : ⌊(N : ℝ) ^ Goldbach.eW.jw⌋₊ ≤ endpoint N 30 := Nat.floor_le_of_le hB.1
  have h := full_binary_energy_le_of_average_eight008 (B := endpoint N 30) (L := midLen N) hN hML (hP _ hB')
  have hDiag_nn : 0 ≤ primeDifferenceWeight N (endpoint N 30) 0 := by
    rw [← realCorrelation_eq_primeDifferenceWeight]
    unfold realCorrelation
    apply setIntegral_nonneg measurableSet_Ioc
    intro t _
    simp [GoldbachLiLiuFourier.phase]
  have hDiag_mid :
      primeDifferenceWeight N (endpoint N 30) 0 / (2 * (N : ℝ) * (midLen N : ℝ)) ≤ 17331 / 50000 := by
    have hELpos : (0 : ℝ) < exponentCount N := by exact_mod_cast hEL
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : primeDifferenceWeight N (endpoint N 30) 0 / (2 * (N : ℝ) * (midLen N : ℝ)) ≤
        primeDifferenceWeight N (endpoint N 30) 0 / (2 * (N : ℝ) * (exponentCount N : ℝ)) :=
      div_le_div_of_nonneg_left hDiag_nn (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hLE) (by positivity))
    exact h1.trans (hDiag (endpoint N 30))
  unfold clippedCircleWave
  simp only [Function.comp_apply] at hMass
  linarith

theorem clipped_midLen_sixth_energy_eventually (hGRH : GRHProp) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in (0 : ℝ)..1,
        ‖clippedCircleWave N t‖ ^ 2 * ‖dyadic (midLen N) t / (midLen N : ℂ)‖ ^ 6) ≤
        (1985 / 1000 : ℝ) * (2 * (N : ℝ)) := by
  filter_upwards [clippedBinaryEnergy_midLen_eventually (show (0 : ℝ) < 1 / 1000 by norm_num),
    clippedReSqEnergy_eventually_bound (show (0 : ℝ) < 1 / 1000 by norm_num),
    tripleRes_major_budget_eventually (show (0 : ℝ) < 1 / 1000 by norm_num),
    tripleRes_minor_eventually_le hGRH (show (0 : ℝ) < 2 / 1000 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with N hBin hRe hMaj hMin hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let S := clippedCircleWave N
  let Z (t : ℝ) : ℂ := dyadic (midLen N) t / (midLen N : ℂ)
  let A : Set ℝ := Set.Ioc 0 1
  let M := stableMajorSet N
  have hScont : Continuous S := wave_continuous N _
  have hZcont : Continuous Z := (dyadic_continuous (midLen N)).div_const _
  have hI2 : IntegrableOn (fun t => ‖S t‖ ^ 2 * ‖Z t‖ ^ 2) A :=
    ((hScont.norm.pow 2).mul (hZcont.norm.pow 2)).integrableOn_Ioc
  have hIre : IntegrableOn (fun t => ‖S t‖ ^ 2 * ((Z t) ^ 2).re) A := by
    have hrc : Continuous (fun t => ((Z t) ^ 2).re) := by fun_prop
    exact ((hScont.norm.pow 2).mul hrc).integrableOn_Ioc
  have hItr : IntegrableOn (fun t => ‖S t‖ ^ 2 * tripleRes (Z t)) A := by
    have htrc : Continuous (fun z : ℂ => tripleRes z) := by unfold tripleRes; fun_prop
    exact ((hScont.norm.pow 2).mul (htrc.comp hZcont)).integrableOn_Ioc
  have hDecomp :
      (∫ t in A, ‖S t‖ ^ 2 * ‖Z t‖ ^ 6) =
        aW * (∫ t in A, ‖S t‖ ^ 2 * ‖Z t‖ ^ 2) +
        bW * (∫ t in A, ‖S t‖ ^ 2 * ((Z t) ^ 2).re) +
        (∫ t in A, ‖S t‖ ^ 2 * tripleRes (Z t)) := by
    have h12 : IntegrableOn (fun t => aW * (‖S t‖ ^ 2 * ‖Z t‖ ^ 2) + bW * (‖S t‖ ^ 2 * ((Z t) ^ 2).re)) A :=
      (hI2.const_mul aW).add (hIre.const_mul bW)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI2.const_mul aW) (hIre.const_mul bW),
      ← integral_add h12 hItr]
    apply integral_congr_ae
    filter_upwards with t
    unfold tripleRes; ring
  have hSplit :
      (∫ t in A, ‖S t‖ ^ 2 * tripleRes (Z t)) =
        (∫ t in A ∩ M, ‖S t‖ ^ 2 * tripleRes (Z t)) +
        (∫ t in A \ M, ‖S t‖ ^ 2 * tripleRes (Z t)) := by
    have hMm := stableMajorSet_measurable N
    have hu : (A ∩ M) ∪ (A \ M) = A := by ext t; by_cases ht : t ∈ M <;> simp [ht]
    have hd : Disjoint (A ∩ M) (A \ M) := by
      rw [Set.disjoint_left]; exact fun _ h1 h2 => h2.2 h1.2
    rw [← setIntegral_union hd (measurableSet_Ioc.diff hMm)
      (hItr.mono_set Set.inter_subset_left) (hItr.mono_set Set.sdiff_subset), hu]
  have hMinDiv : (∫ t in A \ M, ‖S t‖ ^ 2 * tripleRes (Z t)) / (2 * (N : ℝ)) ≤ 1 / 1000 := by
    rw [div_le_iff₀ h2N]
    linarith [hMin]
  have hDiv : (∫ t in A, ‖S t‖ ^ 2 * ‖Z t‖ ^ 6) / (2 * (N : ℝ)) ≤ 1985 / 1000 := by
    rw [hDecomp, hSplit, add_div, add_div, add_div, mul_div_assoc, mul_div_assoc]
    have hK20 := K20_le_binaryGramLimit_sub
    have hB11 : binaryGramLimit ≤ 5147 / 4000 :=
      binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
    have ha : aW = 148 / 1000 := rfl
    have hb : bW = 98 / 1000 := rfl
    nlinarith [hBin, hRe, hMaj, hMinDiv, hK20, hB11]
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (div_le_iff₀ h2N).mp hDiv

theorem main_of_grh (hGRH : GRHProp) :
    let L := fun N : ℕ => Nat.log 2 N
    let r := fun N m : ℕ =>
      ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N), ∑ c ∈ Finset.Icc 1 (L N),
        let p := m - (2 ^ a + 2 ^ b + 2 ^ c)
        if Nat.Prime p then Real.log (p : ℝ) else 0
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ m ∈ (Finset.range (N + 1)).filter (fun m => Odd m), (r N m - 2 * (L N : ℝ) ^ 3) ^ 2) ≤
        (1 - δ) * 2 * (N : ℝ) * (L N : ℝ) ^ 6 := by
  apply reduction_of_H2int (1 / 200) (by norm_num) (by norm_num)
  filter_upwards [full_to_clipped_midLen_bridge, clipped_midLen_sixth_energy_eventually hGRH,
    eventually_ge_atTop (4 : ℕ)] with N hBridge hSixth hN
  have hLpos : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have hLR : (0 : ℝ) < (Nat.log 2 N : ℕ) := by exact_mod_cast hLpos
  have hcomb :
      ∫ t in (0 : ℝ)..1, ‖Sp N t * (G2 N t / (Nat.log 2 N : ℂ)) ^ 3‖ ^ 2 ≤
        (2 - 1 / 200 : ℝ) * (2 * (N : ℝ)) := by
    have h1 : (1 + 1 / 500 : ℝ) * ((1985 / 1000 : ℝ) * (2 * (N : ℝ))) + (1 / 500 : ℝ) * (2 * (N : ℝ)) ≤
        (2 - 1 / 200 : ℝ) * (2 * (N : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [hBridge, hSixth]
  have hscale (t : ℝ) :
      ‖Sp N t * G2 N t ^ 3‖ ^ 2 =
        ((Nat.log 2 N : ℕ) : ℝ) ^ 6 * ‖Sp N t * (G2 N t / (Nat.log 2 N : ℂ)) ^ 3‖ ^ 2 := by
    rw [div_pow, ← mul_div_assoc, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul]
    have h6 : (((Nat.log 2 N : ℕ) : ℝ) ^ (3 * 2)) ≠ 0 := pow_ne_zero _ hLR.ne'
    have h32 : 3 * 2 = 6 := by decide
    rw [h32] at h6 ⊢
    field_simp [h6]
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg hLR.le 6)
  linarith [show ((Nat.log 2 N : ℕ) : ℝ) ^ 6 * ((2 - 1 / 200 : ℝ) * (2 * (N : ℝ))) =
    (2 - 1 / 200 : ℝ) * 2 * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 6 by ring]

end FinalAssembly

end GoldbachLinnikTriple

theorem Conjectures.Goldbach.LinnikTripleCenteredEnergy :
    let L := fun N : ℕ => Nat.log 2 N; let r := fun N m : ℕ => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N), ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c); if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (∑ m ∈ (Finset.range (N+1)).filter (fun m => Odd m), (r N m - 2*(L N : ℝ)^3)^2) ≤ (1-δ)*2*(N : ℝ)*(L N : ℝ)^6 :=
  GoldbachLinnikTriple.main_of_grh (New.zeros_on_line New.grh)
